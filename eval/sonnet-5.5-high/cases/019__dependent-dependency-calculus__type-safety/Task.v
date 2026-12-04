Require Import Qual.typing.

Set Implicit Arguments.
Open Scope grade_scope.

(* ======================= Defs ======================= *)


(** Free variables *)
Fixpoint fv_tm (t : tm) : vars :=
  match t with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi _ A B => fv_tm A \u fv_tm B
  | a_Abs _ A a => fv_tm A \u fv_tm a
  | a_App a _ b => fv_tm a \u fv_tm b
  | a_Type _ => {}
  | a_Var_b _ => {}
  | a_Var_f x => {{x}}
  | a_Sum A1 A2 => fv_tm A1 \u fv_tm A2
  | a_Inj1 a => fv_tm a
  | a_Inj2 a => fv_tm a
  | a_Case _ a b1 b2 => fv_tm a \u fv_tm b1 \u fv_tm b2
  | a_WSigma _ A B => fv_tm A \u fv_tm B
  | a_WPair a _ b => fv_tm a \u fv_tm b
  | a_LetPair _ a b => fv_tm a \u fv_tm b
  | a_SSigma _ A B => fv_tm A \u fv_tm B
  | a_SPair a _ b => fv_tm a \u fv_tm b
  | a_Proj1 _ a => fv_tm a
  | a_Proj2 _ a => fv_tm a
  end.

(** Substitution [subst_tm a x t] = t[a/x] *)
Fixpoint subst_tm (a : tm) (x : tmvar) (t : tm) {struct t} : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm a x A) (subst_tm a x B)
  | a_Abs psi A b => a_Abs psi (subst_tm a x A) (subst_tm a x b)
  | a_App b psi c => a_App (subst_tm a x b) psi (subst_tm a x c)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if (y == x) then a else a_Var_f y
  | a_Sum A1 A2 => a_Sum (subst_tm a x A1) (subst_tm a x A2)
  | a_Inj1 b => a_Inj1 (subst_tm a x b)
  | a_Inj2 b => a_Inj2 (subst_tm a x b)
  | a_Case psi b b1 b2 => a_Case psi (subst_tm a x b) (subst_tm a x b1) (subst_tm a x b2)
  | a_WSigma psi A B => a_WSigma psi (subst_tm a x A) (subst_tm a x B)
  | a_WPair b psi c => a_WPair (subst_tm a x b) psi (subst_tm a x c)
  | a_LetPair psi b c => a_LetPair psi (subst_tm a x b) (subst_tm a x c)
  | a_SSigma psi A B => a_SSigma psi (subst_tm a x A) (subst_tm a x B)
  | a_SPair b psi c => a_SPair (subst_tm a x b) psi (subst_tm a x c)
  | a_Proj1 psi b => a_Proj1 psi (subst_tm a x b)
  | a_Proj2 psi b => a_Proj2 psi (subst_tm a x b)
  end.

(** Context operations *)

(** substitute in all the types of a context *)
Definition subst_ctx (a : tm) (x : tmvar) : context -> context :=
  map (fun '(g, A) => (g, subst_tm a x A)).

(** join every grade of the context with [h] *)
Definition join_ctx_l (h : grade) : context -> context :=
  map (fun '(g, A) => (g * h, A)).

(** free variables of the types of a context *)
Fixpoint fv_ctx (W : context) : vars :=
  match W with
  | nil => {}
  | (_, (_, A)) :: W' => fv_tm A \u fv_ctx W'
  end.

(** [ctx_le W W']: [W'] is a (possibly extended) version of [W] in which
    every grade may only have been lowered (so every variable is at least as usable). *)
Definition ctx_le (W W' : context) : Prop :=
  uniq W' /\
  forall x g A, binds x (g, A) W -> exists g', g' <= g /\ binds x (g', A) W'.

(** same for grade contexts *)
Definition egle (P P' : econtext) : Prop :=
  uniq P' /\
  forall x g, binds x g P -> exists g', g' <= g /\ binds x g' P'.

(** weaker version used for definitional equality: only usability at grade [phi] matters *)
Definition egle_at (phi : grade) (P P' : econtext) : Prop :=
  uniq P' /\
  forall x g, binds x g P -> exists g', binds x g' P' /\ (g <= phi -> g' <= phi).

(** head classes of types *)
Definition hcls (a : tm) : nat :=
  match a with
  | a_Type _ => 1
  | a_TyUnit => 2
  | a_Pi _ _ _ => 3
  | a_WSigma _ _ _ => 4
  | a_SSigma _ _ _ => 5
  | a_Sum _ _ => 6
  | _ => 0
  end.

(* ======================= Infra ======================= *)


(** ------------------------------------------------------------------ *)
(** * Lattice facts about grades *)
From Stdlib Require Import Lia.
Lemma leq_refl : forall a : grade, a <= a.
Proof. intros a. apply leq_meet. apply meet_idem. Qed.
Lemma leq_trans : forall a b c : grade, a <= b -> b <= c -> a <= c.
Proof.
  intros a b c H1 H2. apply leq_meet.
  apply meet_leq in H1. apply meet_leq in H2.
  transitivity ((a + b) + c); [rewrite H1; reflexivity | rewrite <- meet_assoc, H2; exact H1].
Qed.
Lemma leq_antisym : forall a b : grade, a <= b -> b <= a -> a = b.
Proof.
  intros a b H1 H2. apply meet_leq in H1. apply meet_leq in H2.
  rewrite meet_comm in H2. congruence.
Qed.
Lemma Bot_leq : forall a : grade, q_Bot <= a.
Proof. intros a. apply leq_meet. rewrite meet_comm. apply meet_Bot_r. Qed.
Lemma leq_Top : forall a : grade, a <= q_Top.
Proof. intros a. apply leq_join. apply join_Top_r. Qed.
Lemma join_le_l : forall a b : grade, a <= a * b.
Proof. intros a b. apply leq_meet. apply absorb_join. Qed.
Lemma join_le_r : forall a b : grade, b <= a * b.
Proof. intros a b. rewrite join_comm. apply join_le_l. Qed.
Lemma join_lub : forall a b c : grade, a <= c -> b <= c -> a * b <= c.
Proof.
  intros a b c H1 H2. apply leq_join.
  rewrite <- join_assoc. rewrite (join_leq _ _ H2). exact (join_leq _ _ H1).
Qed.
Lemma meet_le_l : forall a b : grade, a + b <= a.
Proof.
  intros a b. apply leq_meet. rewrite meet_comm. rewrite meet_assoc.
  rewrite meet_idem. reflexivity.
Qed.
Lemma meet_le_r : forall a b : grade, a + b <= b.
Proof. intros a b. rewrite meet_comm. apply meet_le_l. Qed.
Lemma meet_glb : forall a b c : grade, c <= a -> c <= b -> c <= a + b.
Proof.
  intros a b c H1 H2. apply leq_meet.
  rewrite (meet_assoc c a b). rewrite (meet_leq _ _ H1). exact (meet_leq _ _ H2).
Qed.
Lemma join_mono : forall a a' b b' : grade, a <= a' -> b <= b' -> a * b <= a' * b'.
Proof.
  intros. apply join_lub.
  - eapply leq_trans; [eassumption | apply join_le_l].
  - eapply leq_trans; [eassumption | apply join_le_r].
Qed.
Lemma meet_mono : forall a a' b b' : grade, a <= a' -> b <= b' -> a + b <= a' + b'.
Proof.
  intros. apply meet_glb.
  - eapply leq_trans; [apply meet_le_l | eassumption].
  - eapply leq_trans; [apply meet_le_r | eassumption].
Qed.
Lemma leq_dec : forall a b : grade, {a <= b} + {~ (a <= b)}.
Proof.
  intros a b. destruct (q_leb a b) eqn:E.
  - left. reflexivity.
  - right. intro H. discriminate H.
Qed.
Lemma join_Bot_l : forall a : grade, q_Bot * a = a.
Proof. intros a. apply join_leq. apply Bot_leq. Qed.
Lemma meet_Top_l : forall a : grade, q_Top + a = a.
Proof. intros a. rewrite meet_comm. apply meet_leq. apply leq_Top. Qed.
(** [(a + b) * a = a] and [a + (b * a) = a] *)
Lemma join_meet_absorb : forall a b : grade, (a + b) * a = a.
Proof. intros a b. apply join_leq. apply meet_le_l. Qed.
Lemma meet_join_absorb : forall a b : grade, a + (b * a) = a.
Proof. intros a b. apply meet_leq. apply join_le_r. Qed.
Lemma meet_assoc' : forall a b c : grade, (a + b) + c = a + (b + c).
Proof. intros. symmetry. apply meet_assoc. Qed.
Lemma join_assoc' : forall a b c : grade, (a * b) * c = a * (b * c).
Proof. intros. symmetry. apply join_assoc. Qed.
(** if [a <= q_C] then [a * q_C = q_C] etc. are instances of [join_leq]. *)

(** ------------------------------------------------------------------ *)
(** * Locally nameless infrastructure *)

(** helper: de Bruijn closedness at level [n] *)
Fixpoint inf_lca (n : nat) (t : tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => inf_lca n A /\ inf_lca (S n) B
  | a_Abs _ A b => inf_lca n A /\ inf_lca (S n) b
  | a_App a _ b => inf_lca n a /\ inf_lca n b
  | a_Type _ => True
  | a_Var_b m => (m < n)%nat
  | a_Var_f _ => True
  | a_Sum A B => inf_lca n A /\ inf_lca n B
  | a_Inj1 a => inf_lca n a
  | a_Inj2 a => inf_lca n a
  | a_Case _ a b1 b2 => inf_lca n a /\ inf_lca n b1 /\ inf_lca n b2
  | a_WSigma _ A B => inf_lca n A /\ inf_lca (S n) B
  | a_WPair a _ b => inf_lca n a /\ inf_lca n b
  | a_LetPair _ a b => inf_lca n a /\ inf_lca (S n) b
  | a_SSigma _ A B => inf_lca n A /\ inf_lca (S n) B
  | a_SPair a _ b => inf_lca n a /\ inf_lca n b
  | a_Proj1 _ a => inf_lca n a
  | a_Proj2 _ a => inf_lca n a
  end.

Fixpoint inf_size (t : tm) : nat :=
  match t with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_Pi _ A B => S (inf_size A + inf_size B)
  | a_Abs _ A b => S (inf_size A + inf_size b)
  | a_App a _ b => S (inf_size a + inf_size b)
  | a_Type _ => 1
  | a_Var_b _ => 1
  | a_Var_f _ => 1
  | a_Sum A B => S (inf_size A + inf_size B)
  | a_Inj1 a => S (inf_size a)
  | a_Inj2 a => S (inf_size a)
  | a_Case _ a b1 b2 => S (inf_size a + inf_size b1 + inf_size b2)
  | a_WSigma _ A B => S (inf_size A + inf_size B)
  | a_WPair a _ b => S (inf_size a + inf_size b)
  | a_LetPair _ a b => S (inf_size a + inf_size b)
  | a_SSigma _ A B => S (inf_size A + inf_size B)
  | a_SPair a _ b => S (inf_size a + inf_size b)
  | a_Proj1 _ a => S (inf_size a)
  | a_Proj2 _ a => S (inf_size a)
  end.

Ltac inf_destr :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma inf_size_open : forall t k x,
  inf_size (open_tm_wrt_tm_rec k (a_Var_f x) t) = inf_size t.
Proof.
  intro t; induction t; intros kk xx; simpl; try reflexivity;
  try (destruct (lt_eq_lt_dec n kk) as [[|]|]; reflexivity);
  try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4;
  try rewrite IHt; reflexivity.
Qed.

Lemma inf_lca_mono : forall t n m, (n <= m)%nat -> inf_lca n t -> inf_lca m t.
Proof.
  intro t; induction t; intros nn mm Hnm H; simpl in *; inf_destr; try tauto; try lia;
  repeat split;
  first [ solve [eapply IHt1; [|eassumption]; lia]
        | solve [eapply IHt2; [|eassumption]; lia]
        | solve [eapply IHt3; [|eassumption]; lia]
        | solve [eapply IHt; [|eassumption]; lia] ].
Qed.

Lemma inf_lca_open_inv : forall t n k x, (k <= n)%nat ->
  inf_lca n (open_tm_wrt_tm_rec k (a_Var_f x) t) -> inf_lca (S n) t.
Proof.
  intro t; induction t; intros nn kk xx Hk H; simpl in *; inf_destr; try tauto;
  try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl in H; lia);
  repeat split;
  first [ solve [eapply IHt1; [|eassumption]; lia]
        | solve [eapply IHt2; [|eassumption]; lia]
        | solve [eapply IHt3; [|eassumption]; lia]
        | solve [eapply IHt; [|eassumption]; lia] ].
Qed.

Lemma inf_lc_lca : forall t, lc_tm t -> inf_lca 0 t.
Proof.
  intros t H. induction H; simpl; repeat split; auto;
  try (destruct (atom_fresh empty) as [x _];
    eapply inf_lca_open_inv; [| apply (H1 x)]; lia).
Qed.

Lemma inf_lca_open : forall t n k u, (k <= n)%nat -> inf_lca (S n) t -> inf_lca n u ->
  inf_lca n (open_tm_wrt_tm_rec k u t).
Proof.
  intro t; induction t; intros nn kk uu Hk H Hu; simpl in *; inf_destr; try tauto;
  try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl; try lia; assumption);
  repeat split;
  first [ solve [eapply IHt1; [|eassumption|]; try lia; eapply inf_lca_mono; [|eassumption]; lia]
        | solve [eapply IHt1; [|eassumption|eassumption]; lia]
        | solve [eapply IHt2; [|eassumption|]; try lia; eapply inf_lca_mono; [|eassumption]; lia]
        | solve [eapply IHt3; [|eassumption|eassumption]; lia]
        | solve [eapply IHt; [|eassumption|eassumption]; lia] ].
Qed.
Lemma inf_open_rec_lca : forall t n k u, inf_lca n t -> (n <= k)%nat ->
  open_tm_wrt_tm_rec k u t = t.
Proof.
  intro t; induction t; intros nn kk uu H Hk; simpl in *; inf_destr;
  try reflexivity;
  try (destruct (lt_eq_lt_dec n kk) as [[|]|]; [reflexivity | lia | lia]);
  f_equal;
  first [ solve [eapply IHt1; [eassumption|lia]]
        | solve [eapply IHt2; [eassumption|lia]]
        | solve [eapply IHt3; [eassumption|lia]]
        | solve [eapply IHt; [eassumption|lia]] ].
Qed.

Lemma lc_tm_open_rec : forall t k u, lc_tm t -> open_tm_wrt_tm_rec k u t = t.
Proof.
  intros t k u H. apply inf_lc_lca in H.
  apply inf_open_rec_lca with (n:=0%nat); [exact H | lia].
Qed.

Lemma inf_lca_lc_aux : forall s t, (inf_size t < s)%nat -> inf_lca 0 t -> lc_tm t.
Proof.
  induction s; intros t Hs H; [lia|].
  destruct t; simpl in Hs, H; inf_destr; try (exfalso; lia);
  constructor;
  try (apply IHs; [lia | assumption]);
  try (intros x; unfold open_tm_wrt_tm; apply IHs;
    [ rewrite inf_size_open; lia
    | apply inf_lca_open; [lia | assumption | simpl; auto] ]).
Qed.

Lemma inf_lca_lc : forall t, inf_lca 0 t -> lc_tm t.
Proof. intros t H. apply inf_lca_lc_aux with (s := S (inf_size t)); [lia | assumption]. Qed.

Lemma inf_subst_lca : forall t n a x, inf_lca n a -> inf_lca n t -> inf_lca n (subst_tm a x t).
Proof.
  intro t; induction t; intros nn a xx Ha H; simpl in *; inf_destr; try tauto;
  try (destruct (x == xx); simpl; tauto);
  repeat split;
  first [ solve [eapply IHt1; [|eassumption]; try eassumption; eapply inf_lca_mono; [|eassumption]; lia]
        | solve [eapply IHt1; eassumption]
        | solve [eapply IHt2; [|eassumption]; try eassumption; eapply inf_lca_mono; [|eassumption]; lia]
        | solve [eapply IHt2; eassumption]
        | solve [eapply IHt3; eassumption]
        | solve [eapply IHt; eassumption] ].
Qed.
Lemma subst_fresh : forall t a x, x `notin` fv_tm t -> subst_tm a x t = t.
Proof.
  intro t; induction t; intros a xx H; simpl in *;
  try reflexivity.
  all: try (destruct (x == xx); [exfalso; fsetdec | reflexivity]).
  all: f_equal;
  first [ solve [apply IHt1; fsetdec] | solve [apply IHt2; fsetdec]
        | solve [apply IHt3; fsetdec] | solve [apply IHt; fsetdec] ].
Qed.

Lemma inf_subst_open_rec : forall t a x k u, lc_tm a ->
  subst_tm a x (open_tm_wrt_tm_rec k u t)
  = open_tm_wrt_tm_rec k (subst_tm a x u) (subst_tm a x t).
Proof.
  intro t; induction t; intros a xx kk uu Ha; simpl; try reflexivity.
  all: try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl; reflexivity).
  all: try (destruct (x == xx); simpl; [symmetry; apply lc_tm_open_rec; assumption | reflexivity]).
  all: f_equal; auto.
Qed.

Lemma subst_open_distrib : forall a x t u, lc_tm a ->
  subst_tm a x (open_tm_wrt_tm t u) = open_tm_wrt_tm (subst_tm a x t) (subst_tm a x u).
Proof. intros. unfold open_tm_wrt_tm. apply inf_subst_open_rec; assumption. Qed.

Lemma subst_open_var : forall a x y t, y <> x -> lc_tm a ->
  open_tm_wrt_tm (subst_tm a x t) (a_Var_f y) = subst_tm a x (open_tm_wrt_tm t (a_Var_f y)).
Proof.
  intros a x y t Hne Ha. rewrite subst_open_distrib by assumption.
  simpl. destruct (y == x); [congruence | reflexivity].
Qed.

Lemma inf_subst_intro_rec : forall t (x : tmvar) k u, x `notin` fv_tm t ->
  open_tm_wrt_tm_rec k u t = subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t).
Proof.
  intro t; induction t; intros xx kk uu H; simpl in *; try reflexivity.
  all: try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl; try reflexivity;
       destruct (xx == xx); [reflexivity | congruence]).
  all: try (destruct (x == xx); [exfalso; fsetdec | reflexivity]).
  all: f_equal;
  first [ solve [apply IHt1; fsetdec] | solve [apply IHt2; fsetdec]
        | solve [apply IHt3; fsetdec] | solve [apply IHt; fsetdec] ].
Qed.

Lemma subst_intro : forall x t u, x `notin` fv_tm t ->
  open_tm_wrt_tm t u = subst_tm u x (open_tm_wrt_tm t (a_Var_f x)).
Proof. intros. unfold open_tm_wrt_tm. apply inf_subst_intro_rec; assumption. Qed.

Lemma lc_subst : forall a x t, lc_tm a -> lc_tm t -> lc_tm (subst_tm a x t).
Proof.
  intros a x t Ha Ht. apply inf_lca_lc. apply inf_subst_lca;
  apply inf_lc_lca; assumption.
Qed.

(** cofinite body lemma *)
Lemma lc_open_cofinite : forall L t,
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm t (a_Var_f x))) ->
  forall u, lc_tm u -> lc_tm (open_tm_wrt_tm t u).
Proof.
  intros L t H u Hu.
  pick fresh x for (L \u fv_tm t).
  rewrite (@subst_intro x t u) by fsetdec.
  apply lc_subst; [assumption | apply H; fsetdec].
Qed.

Lemma lc_open_one : forall x t u, x `notin` fv_tm t ->
  lc_tm (open_tm_wrt_tm t (a_Var_f x)) -> lc_tm u -> lc_tm (open_tm_wrt_tm t u).
Proof.
  intros x t u Hx H Hu. rewrite (@subst_intro x t u) by assumption.
  apply lc_subst; assumption.
Qed.

Ltac inf_inst_ih kk :=
  repeat match goal with
  | IH : forall k : nat, _ |- _ =>
      let H1 := fresh "IHa" in pose proof (IH kk) as H1;
      let H2 := fresh "IHb" in pose proof (IH (S kk)) as H2;
      clear IH
  end.

Lemma inf_fv_open_upper : forall t u k,
  fv_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm t \u fv_tm u.
Proof.
  intros t u; induction t; intros kk; simpl; try fsetdec.
  all: try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl; fsetdec);
  inf_inst_ih kk; fsetdec.
Qed.
Lemma fv_open_upper : forall t u, fv_tm (open_tm_wrt_tm t u) [<=] fv_tm t \u fv_tm u.
Proof. intros. apply inf_fv_open_upper. Qed.

Lemma inf_fv_open_lower : forall t u k,
  fv_tm t [<=] fv_tm (open_tm_wrt_tm_rec k u t).
Proof.
  intros t u; induction t; intros kk; simpl; try fsetdec.
  all: try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl; fsetdec);
  inf_inst_ih kk; fsetdec.
Qed.
Lemma fv_open_lower : forall t u, fv_tm t [<=] fv_tm (open_tm_wrt_tm t u).
Proof. intros. apply inf_fv_open_lower. Qed.

Lemma fv_subst_upper : forall a x t, fv_tm (subst_tm a x t) [<=] fv_tm a \u remove x (fv_tm t).
Proof.
  intros a x t; induction t; simpl; try fsetdec.
  destruct (x0 == x); simpl; fsetdec.
Qed.

Lemma inf_subst_self : forall t x, subst_tm (a_Var_f x) x t = t.
Proof.
  intro t; induction t; intros xx; simpl; try reflexivity.
  all: try (destruct (x == xx); [subst; reflexivity | reflexivity]).
  all: f_equal; auto.
Qed.

Lemma inf_open_close_subst : forall t y u k, inf_lca k t ->
  open_tm_wrt_tm_rec k u (close_tm_wrt_tm_rec k y t) = subst_tm u y t.
Proof.
  intro t; induction t; intros yy uu kk H; simpl in *; inf_destr; try reflexivity.
  all: try (destruct (lt_ge_dec n kk); [simpl; destruct (lt_eq_lt_dec n kk) as [[|]|]; try reflexivity; lia | lia]).
  all: try (destruct (yy == x); destruct (x == yy); simpl; try (exfalso; congruence);
       [destruct (lt_eq_lt_dec kk kk) as [[|]|]; [lia | reflexivity | lia] | reflexivity]).
  all: f_equal;
  first [ solve [eapply IHt1; eassumption] | solve [eapply IHt2; eassumption]
        | solve [eapply IHt3; eassumption] | solve [eapply IHt; eassumption] ].
Qed.

Lemma open_close_subst : forall y t u, lc_tm t ->
  open_tm_wrt_tm (close_tm_wrt_tm y t) u = subst_tm u y t.
Proof.
  intros y t u H. apply inf_lc_lca in H.
  unfold open_tm_wrt_tm, close_tm_wrt_tm. apply inf_open_close_subst; assumption.
Qed.

Lemma open_close : forall x t, lc_tm t ->
  open_tm_wrt_tm (close_tm_wrt_tm x t) (a_Var_f x) = t.
Proof. intros. rewrite open_close_subst by assumption. apply inf_subst_self. Qed.

Lemma inf_close_open : forall t (x : tmvar) k, x `notin` fv_tm t ->
  close_tm_wrt_tm_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) t) = t.
Proof.
  intro t; induction t; intros xx kk H; simpl in *; try reflexivity.
  all: try (destruct (lt_eq_lt_dec n kk) as [[|]|]; simpl;
       [ destruct (lt_ge_dec n kk); [reflexivity | lia]
       | destruct (xx == xx); [subst; reflexivity | congruence]
       | destruct (lt_ge_dec (n - 1) kk); [lia | f_equal; lia] ]).
  all: try (destruct (xx == x); [exfalso; fsetdec | reflexivity]).
  all: f_equal;
  first [ solve [apply IHt1; fsetdec] | solve [apply IHt2; fsetdec]
        | solve [apply IHt3; fsetdec] | solve [apply IHt; fsetdec] ].
Qed.

Lemma close_open : forall x t, x `notin` fv_tm t ->
  close_tm_wrt_tm x (open_tm_wrt_tm t (a_Var_f x)) = t.
Proof. intros. apply inf_close_open; assumption. Qed.

Lemma inf_fv_close : forall t x k, fv_tm (close_tm_wrt_tm_rec k x t) [<=] remove x (fv_tm t).
Proof.
  intros t x; induction t; intros kk; simpl; try fsetdec.
  all: try (destruct (lt_ge_dec n kk); simpl; fsetdec).
  all: try (destruct (x == x0); simpl; fsetdec);
  inf_inst_ih kk; fsetdec.
Qed.
Lemma fv_close : forall x t, fv_tm (close_tm_wrt_tm x t) [<=] remove x (fv_tm t).
Proof. intros. apply inf_fv_close. Qed.

Lemma inf_close_fresh : forall t (y : tmvar) k, inf_lca k t -> y `notin` fv_tm t ->
  close_tm_wrt_tm_rec k y t = t.
Proof.
  intro t; induction t; intros yy kk H Hy; simpl in *; inf_destr; try reflexivity.
  all: try (destruct (lt_ge_dec n kk); [reflexivity | lia]).
  all: try (destruct (yy == x); [exfalso; fsetdec | reflexivity]).
  all: f_equal;
  first [ solve [eapply IHt1; [eassumption | fsetdec]]
        | solve [eapply IHt2; [eassumption | fsetdec]]
        | solve [eapply IHt3; [eassumption | fsetdec]]
        | solve [eapply IHt; [eassumption | fsetdec]] ].
Qed.

Lemma inf_subst_close : forall a (x y : tmvar) t, y `notin` fv_tm a -> y <> x -> lc_tm a -> forall k,
  close_tm_wrt_tm_rec k y (subst_tm a x t) = subst_tm a x (close_tm_wrt_tm_rec k y t).
Proof.
  intros a x y t Hy Hyx Ha. induction t; intros kk; simpl; try reflexivity.
  all: try (destruct (lt_ge_dec n kk); simpl; reflexivity).
  all: try (
    destruct (x0 == x) as [e|ne]; destruct (y == x0) as [e1|n1];
    [ exfalso; congruence
    | simpl; destruct (x0 == x); [|congruence];
      apply inf_close_fresh; [apply inf_lc_lca in Ha; eapply inf_lca_mono; [|eassumption]; lia | assumption]
    | simpl; destruct (y == x0); [|congruence]; simpl; reflexivity
    | simpl; destruct (y == x0); [congruence|]; destruct (x0 == x); [congruence|]; reflexivity ]).
  all: f_equal; auto.
Qed.

Lemma subst_close : forall a x y t, y `notin` fv_tm a -> y <> x -> lc_tm a ->
  close_tm_wrt_tm y (subst_tm a x t) = subst_tm a x (close_tm_wrt_tm y t).
Proof. intros. apply inf_subst_close; assumption. Qed.

Lemma open_inj_var : forall x t t', x `notin` fv_tm t -> x `notin` fv_tm t' ->
  open_tm_wrt_tm t (a_Var_f x) = open_tm_wrt_tm t' (a_Var_f x) -> t = t'.
Proof.
  intros x t t' H1 H2 H.
  rewrite <- (@close_open x t H1). rewrite <- (@close_open x t' H2). rewrite H. reflexivity.
Qed.

(** if [x] does not occur in [t^x] then the result of opening does not depend on the argument *)
Lemma open_indep : forall x t, x `notin` fv_tm (open_tm_wrt_tm t (a_Var_f x)) ->
  forall u1 u2, open_tm_wrt_tm t u1 = open_tm_wrt_tm t u2.
Proof.
  intros x t H u1 u2.
  assert (Hx : x `notin` fv_tm t).
  { pose proof (fv_open_lower t (a_Var_f x)). fsetdec. }
  rewrite (@subst_intro x t u1 Hx), (@subst_intro x t u2 Hx).
  rewrite (@subst_fresh _ u1 x H), (@subst_fresh _ u2 x H). reflexivity.
Qed.

Lemma subst_var_same : forall a x, subst_tm a x (a_Var_f x) = a.
Proof. intros. simpl. destruct (x == x); [reflexivity | congruence]. Qed.

(** double substitution *)
Lemma subst_subst : forall a b x y t, lc_tm a -> x <> y -> y `notin` fv_tm a ->
  subst_tm a x (subst_tm b y t) = subst_tm (subst_tm a x b) y (subst_tm a x t).
Proof.
  intros a b x y t Ha Hxy Hy. induction t; simpl; try reflexivity.
  all: try (destruct (x0 == y); simpl;
       [ destruct (x0 == x); [congruence|]; simpl; destruct (x0 == y); [reflexivity|congruence]
       | destruct (x0 == x);
         [ symmetry; apply subst_fresh; assumption
         | simpl; destruct (x0 == y); [congruence | reflexivity] ] ]).
  all: f_equal; auto.
Qed.
(** reduction *)
Lemma Step_lc_l : forall a b, Step a b -> lc_tm a.
Proof.
  intros a b H. induction H; eauto using lc_tm.
Qed.
Lemma Step_lc_r : forall a b, Step a b -> lc_tm b.
Proof.
  intros a b H. induction H; try (constructor; assumption);
  try assumption.
  - match goal with H : lc_tm (a_Abs _ _ _) |- _ => inversion H; subst end.
    apply lc_open_cofinite with (L := empty); [intros; auto | assumption].
  - match goal with H : lc_tm (a_LetPair _ _ _) |- _ => inversion H; subst end.
    constructor; assumption.
  - match goal with H : lc_tm (a_LetPair _ _ _) |- _ => inversion H; subst end.
    constructor; [|assumption].
    apply lc_open_cofinite with (L := empty); [intros; auto | assumption].
Qed.
Lemma Step_subst : forall a b c x, Step a b -> lc_tm c ->
  Step (subst_tm c x a) (subst_tm c x b).
Proof.
  intros a b c x H Hc. induction H.
  - simpl. apply S_AppCong; [|assumption]. exact (@lc_subst c x _ Hc H).
  - rewrite subst_open_distrib by assumption. simpl.
    apply S_Beta; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0) | exact (@lc_subst c x _ Hc H1)].
  - simpl. apply S_CaseCong; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0) | assumption].
  - simpl. apply S_Case1Beta; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0) | exact (@lc_subst c x _ Hc H1)].
  - simpl. apply S_Case2Beta; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0) | exact (@lc_subst c x _ Hc H1)].
  - simpl. apply S_Proj1Cong; assumption.
  - simpl. apply S_Proj2Cong; assumption.
  - simpl. apply S_Proj1Beta; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0)].
  - simpl. apply S_Proj2Beta; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0)].
  - simpl. apply S_LetPairCong; [exact (@lc_subst c x _ Hc H) | assumption].
  - cbn [subst_tm]. rewrite subst_open_distrib by assumption.
    apply S_LetPairBeta; [exact (@lc_subst c x _ Hc H) | exact (@lc_subst c x _ Hc H0) | exact (@lc_subst c x _ Hc H1)].
Qed.
(** ------------------------------------------------------------------ *)
(** * Context facts *)

Lemma labels_app : forall W1 W2, labels (W1 ++ W2) = labels W1 ++ labels W2.
Proof. intros. unfold labels. apply map_app. Qed.
Lemma meet_ctx_l_app : forall q W1 W2, meet_ctx_l q (W1 ++ W2) = meet_ctx_l q W1 ++ meet_ctx_l q W2.
Proof. intros. unfold meet_ctx_l. apply map_app. Qed.
Lemma join_ctx_l_app : forall h W1 W2, join_ctx_l h (W1 ++ W2) = join_ctx_l h W1 ++ join_ctx_l h W2.
Proof. intros. unfold join_ctx_l. apply map_app. Qed.
Lemma subst_ctx_app : forall a x W1 W2, subst_ctx a x (W1 ++ W2) = subst_ctx a x W1 ++ subst_ctx a x W2.
Proof. intros. unfold subst_ctx. apply map_app. Qed.

Lemma labels_cons : forall x g A W, labels (x ~ (g, A) ++ W) = x ~ g ++ labels W.
Proof. intros. reflexivity. Qed.
Lemma meet_ctx_l_cons : forall q x g A W,
  meet_ctx_l q (x ~ (g, A) ++ W) = x ~ (q + g, A) ++ meet_ctx_l q W.
Proof. intros. reflexivity. Qed.
Lemma join_ctx_l_cons : forall h x g A W,
  join_ctx_l h (x ~ (g, A) ++ W) = x ~ (g * h, A) ++ join_ctx_l h W.
Proof. intros. reflexivity. Qed.
Lemma subst_ctx_cons : forall a y x g A W,
  subst_ctx a y (x ~ (g, A) ++ W) = x ~ (g, subst_tm a y A) ++ subst_ctx a y W.
Proof. intros. reflexivity. Qed.

Lemma inf_dom_map : forall (A B : Type) (f : A -> B) (E : list (atom * A)%type),
  dom (map f E) = dom E.
Proof.
  intros A B f E. induction E as [|[x a] E IH]; [reflexivity|].
  simpl. rewrite IH. reflexivity.
Qed.

Lemma dom_labels : forall W, dom (labels W) = dom W.
Proof. intros. apply inf_dom_map. Qed.
Lemma dom_meet_ctx_l : forall q W, dom (meet_ctx_l q W) = dom W.
Proof. intros. apply inf_dom_map. Qed.
Lemma dom_join_ctx_l : forall h W, dom (join_ctx_l h W) = dom W.
Proof. intros. apply inf_dom_map. Qed.
Lemma dom_subst_ctx : forall a x W, dom (subst_ctx a x W) = dom W.
Proof. intros. apply inf_dom_map. Qed.

Lemma uniq_labels : forall W, uniq W -> uniq (labels W).
Proof. intros. apply uniq_map_2. assumption. Qed.
Lemma uniq_meet_ctx_l : forall q W, uniq W -> uniq (meet_ctx_l q W).
Proof. intros. apply uniq_map_2. assumption. Qed.
Lemma uniq_join_ctx_l : forall h W, uniq W -> uniq (join_ctx_l h W).
Proof. intros. apply uniq_map_2. assumption. Qed.
Lemma uniq_subst_ctx : forall a x W, uniq W -> uniq (subst_ctx a x W).
Proof. intros. apply uniq_map_2. assumption. Qed.
Lemma uniq_labels_inv : forall W, uniq (labels W) -> uniq W.
Proof. intros. eapply uniq_map_1. eassumption. Qed.
Lemma uniq_meet_ctx_l_inv : forall q W, uniq (meet_ctx_l q W) -> uniq W.
Proof. intros. eapply uniq_map_1. eassumption. Qed.

Lemma labels_meet_ctx_l_subst : forall a x q W, labels (meet_ctx_l q (subst_ctx a x W)) = labels (meet_ctx_l q W).
Proof.
  intros. induction W as [|[y [g A]] W IH]; [reflexivity|].
  simpl. f_equal. exact IH.
Qed.
Lemma meet_ctx_l_subst_ctx : forall a x q W, meet_ctx_l q (subst_ctx a x W) = subst_ctx a x (meet_ctx_l q W).
Proof.
  intros. induction W as [|[y [g A]] W IH]; [reflexivity|].
  simpl. f_equal. exact IH.
Qed.
Lemma meet_ctx_l_meet_ctx_l : forall q W, meet_ctx_l q (meet_ctx_l q W) = meet_ctx_l q W.
Proof.
  intros. induction W as [|[y [g A]] W IH]; [reflexivity|].
  simpl. f_equal; [|exact IH]. 
  rewrite meet_assoc, meet_idem. reflexivity.
Qed.

(** NOTE: the statement of [fv_ctx_app] had to be changed from Leibniz equality [=]
    to set equality [[=]] : [AtomSetImpl.t] is an abstract module type, so
    [{} \u S = S] is not provable. *)
Lemma fv_ctx_app : forall W1 W2, fv_ctx (W1 ++ W2) [=] fv_ctx W1 \u fv_ctx W2.
Proof.
  intros W1 W2. induction W1 as [|[y [g A]] W1 IH]; simpl; [fsetdec|].
  rewrite IH. fsetdec.
Qed.
Lemma fv_ctx_cons : forall x g A W, fv_ctx (x ~ (g, A) ++ W) = fv_tm A \u fv_ctx W.
Proof. intros. reflexivity. Qed.
Lemma fv_ctx_meet_ctx_l : forall q W, fv_ctx (meet_ctx_l q W) = fv_ctx W.
Proof.
  intros. induction W as [|[y [g A]] W IH]; [reflexivity|].
  simpl. rewrite IH. reflexivity.
Qed.
Lemma fv_ctx_join_ctx_l : forall h W, fv_ctx (join_ctx_l h W) = fv_ctx W.
Proof.
  intros. induction W as [|[y [g A]] W IH]; [reflexivity|].
  simpl. rewrite IH. reflexivity.
Qed.

Lemma binds_labels : forall x g A W, binds x (g, A) W -> binds x g (labels W).
Proof.
  intros. exact (binds_map_2 _ _ (fun '(u, s) => u) _ _ _ H).
Qed.
Lemma binds_labels_inv : forall x g W, binds x g (labels W) -> exists A, binds x (g, A) W.
Proof.
  intros x g W H. destruct (binds_map_3 _ _ _ _ _ _ H) as [[g0 A] [E Hb]].
  simpl in E. subst. eauto.
Qed.
Lemma binds_meet_ctx_l : forall q x g A W, binds x (g, A) W -> binds x (q + g, A) (meet_ctx_l q W).
Proof.
  intros. exact (binds_map_2 _ _ (fun '(g, A) => (q + g, A)) _ _ _ H).
Qed.
Lemma binds_meet_ctx_l_inv : forall q x g A W, binds x (g, A) (meet_ctx_l q W) ->
  exists g0, g = q + g0 /\ binds x (g0, A) W.
Proof.
  intros q x g A W H. destruct (binds_map_3 _ _ _ _ _ _ H) as [[g0 A0] [E Hb]].
  simpl in E. injection E as E1 E2. subst. eauto.
Qed.
Lemma binds_join_ctx_l : forall h x g A W, binds x (g, A) W -> binds x (g * h, A) (join_ctx_l h W).
Proof.
  intros. exact (binds_map_2 _ _ (fun '(g, A) => (g * h, A)) _ _ _ H).
Qed.
Lemma binds_join_ctx_l_inv : forall h x g A W, binds x (g, A) (join_ctx_l h W) ->
  exists g0, g = g0 * h /\ binds x (g0, A) W.
Proof.
  intros h x g A W H. destruct (binds_map_3 _ _ _ _ _ _ H) as [[g0 A0] [E Hb]].
  simpl in E. injection E as E1 E2. subst. eauto.
Qed.
Lemma binds_subst_ctx : forall a y x g A W, binds x (g, A) W -> binds x (g, subst_tm a y A) (subst_ctx a y W).
Proof.
  intros. exact (binds_map_2 _ _ (fun '(g, A) => (g, subst_tm a y A)) _ _ _ H).
Qed.
Lemma binds_subst_ctx_inv : forall a y x g B W, binds x (g, B) (subst_ctx a y W) ->
  exists A, B = subst_tm a y A /\ binds x (g, A) W.
Proof.
  intros a y x g B W H. destruct (binds_map_3 _ _ _ _ _ _ H) as [[g0 A0] [E Hb]].
  simpl in E. injection E as E1 E2. subst. eauto.
Qed.

(** relations between contexts *)
Lemma ctx_le_refl : forall W, uniq W -> ctx_le W W.
Proof.
  intros W H. split; [assumption|].
  intros x g A Hb. exists g. split; [apply leq_refl | assumption].
Qed.
Lemma ctx_le_trans : forall W1 W2 W3, ctx_le W1 W2 -> ctx_le W2 W3 -> ctx_le W1 W3.
Proof.
  intros W1 W2 W3 [U2 H12] [U3 H23]. split; [assumption|].
  intros x g A Hb. destruct (H12 _ _ _ Hb) as [g2 [L2 B2]].
  destruct (H23 _ _ _ B2) as [g3 [L3 B3]].
  exists g3. split; [eapply leq_trans; eassumption | assumption].
Qed.
Lemma ctx_le_cons : forall W W' x g A, ctx_le W W' -> x `notin` dom W' ->
  ctx_le (x ~ (g, A) ++ W) (x ~ (g, A) ++ W').
Proof.
  intros W W' x g A [U H] Hx. split.
  - apply uniq_push; assumption.
  - intros y g1 B Hb. apply binds_cons_iff in Hb.
    destruct Hb as [[E1 E2] | Hb].
    + subst. injection E2 as E3 E4. subst. exists g. split; [apply leq_refl | apply binds_cons_iff; left; auto].
    + destruct (H _ _ _ Hb) as [g' [L B']]. exists g'. split; [assumption|].
      apply binds_cons_iff; right; assumption.
Qed.
Lemma ctx_le_meet_ctx_l : forall q W W', ctx_le W W' -> ctx_le (meet_ctx_l q W) (meet_ctx_l q W').
Proof.
  intros q W W' [U H]. split; [apply uniq_meet_ctx_l; assumption|].
  intros x g A Hb. apply binds_meet_ctx_l_inv in Hb. destruct Hb as [g0 [E Hb]].
  subst. destruct (H _ _ _ Hb) as [g' [L B']].
  exists (q + g'). split.
  - apply meet_mono; [apply leq_refl | assumption].
  - apply binds_meet_ctx_l. assumption.
Qed.
Lemma ctx_le_labels_egle_at : forall phi W W', ctx_le W W' -> egle_at phi (labels W) (labels W').
Proof.
  intros phi W W' [U H]. split; [apply uniq_labels; assumption|].
  intros x g Hb. apply binds_labels_inv in Hb. destruct Hb as [A Hb].
  destruct (H _ _ _ Hb) as [g' [L B']]. exists g'. split.
  - eapply binds_labels. eassumption.
  - intro Hg. eapply leq_trans; eassumption.
Qed.
Lemma egle_at_of_egle : forall phi P P', egle P P' -> egle_at phi P P'.
Proof.
  intros phi P P' [U H]. split; [assumption|].
  intros x g Hb. destruct (H _ _ Hb) as [g' [L B']]. exists g'. split; [assumption|].
  intro Hg. eapply leq_trans; eassumption.
Qed.
Lemma egle_at_cons : forall phi P P' x g, egle_at phi P P' -> x `notin` dom P' ->
  egle_at phi (x ~ g ++ P) (x ~ g ++ P').
Proof.
  intros phi P P' x g [U H] Hx. split.
  - apply uniq_push; assumption.
  - intros y g1 Hb. apply binds_cons_iff in Hb.
    destruct Hb as [[E1 E2] | Hb].
    + subst. exists g. split; [apply binds_cons_iff; left; auto | auto].
    + destruct (H _ _ Hb) as [g' [B' L]]. exists g'. split; [|assumption].
      apply binds_cons_iff; right; assumption.
Qed.
(** both contexts only contain grades [<= phi], same domain *)
Lemma egle_at_all_le : forall phi P P', uniq P' -> dom P = dom P' ->
  (forall x g, binds x g P -> g <= phi) -> (forall x g, binds x g P' -> g <= phi) ->
  egle_at phi P P'.
Proof.
  intros phi P P' U Hd H1 H2. split; [assumption|].
  intros x g Hb. apply binds_In in Hb.
  pose proof (eq_rect _ (fun s => AtomSetImpl.In x s) Hb _ Hd) as Hb2.
  destruct (binds_In_inv _ _ _ Hb2) as [g' B']. exists g'. split; [assumption|].
  intro. eapply H2. eassumption.
Qed.
(** all grades of a meet-context are below [q_C] *)
Lemma binds_meet_le : forall x g A W, binds x (g, A) (meet_ctx_l q_C W) -> g <= q_C.
Proof.
  intros x g A W H. apply binds_meet_ctx_l_inv in H. destruct H as [g0 [E _]].
  subst. apply meet_le_l.
Qed.
(** a context with every grade joined with [h] can be lowered to the original one *)
Lemma ctx_le_join_ctx_l : forall h W, uniq W -> ctx_le (join_ctx_l h W) W.
Proof.
  intros h W U. split; [assumption|].
  intros x g A Hb. apply binds_join_ctx_l_inv in Hb. destruct Hb as [g0 [E Hb]].
  subst. exists g0. split; [apply join_le_l | assumption].
Qed.
Lemma ctx_le_meet_join : forall h W, uniq W -> ctx_le (join_ctx_l q_C (meet_ctx_l q_C W)) (meet_ctx_l q_C (join_ctx_l h W)).
Proof.
  intros h W U. split.
  - apply uniq_meet_ctx_l. apply uniq_join_ctx_l. assumption.
  - intros x g A Hb. apply binds_join_ctx_l_inv in Hb. destruct Hb as [g1 [E Hb]].
    apply binds_meet_ctx_l_inv in Hb. destruct Hb as [g0 [E1 Hb]]. subst.
    exists (q_C + (g0 * h)). split.
    + rewrite (join_leq _ _ (meet_le_l q_C g0)). apply meet_le_l.
    + apply binds_meet_ctx_l. apply binds_join_ctx_l. assumption.
Qed.
Lemma ctx_le_meet_of_join : forall W, uniq W -> ctx_le (join_ctx_l q_C W) (meet_ctx_l q_C W).
Proof.
  intros W U. split; [apply uniq_meet_ctx_l; assumption|].
  intros x g A Hb. apply binds_join_ctx_l_inv in Hb. destruct Hb as [g0 [E Hb]].
  subst. exists (q_C + g0). split.
  - eapply leq_trans; [apply meet_le_r | apply join_le_l].
  - apply binds_meet_ctx_l. assumption.
Qed.

(* ======================= GradeL ======================= *)


(** Grade (dependency) judgement: basic metatheory.  [Grade] and [CGrade] are mutually inductive. *)

Scheme gr_CGrade_ind := Induction for CGrade Sort Prop
  with gr_Grade_ind := Induction for Grade Sort Prop.
Combined Scheme gr_mutind from gr_CGrade_ind, gr_Grade_ind.

Lemma gr_lc_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a -> lc_tm a) /\
  (forall P psi a, Grade P psi a -> lc_tm a).
Proof.
  apply gr_mutind; intros; try (eauto; fail);
  try (constructor; [ eauto | intros y; eapply lc_open_cofinite with (L := L); [ eauto | constructor ] ]; fail).
  all: constructor; eauto.
Qed.

Lemma Grade_lc : forall P psi a, Grade P psi a -> lc_tm a.
Proof. intros. eapply (proj2 gr_lc_mut); eauto. Qed.
Lemma CGrade_lc : forall P phi phi0 a, CGrade P phi phi0 a -> lc_tm a.
Proof. intros. eapply (proj1 gr_lc_mut); eauto. Qed.

Lemma gr_uniq_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a -> uniq P) /\
  (forall P psi a, Grade P psi a -> uniq P).
Proof.
  apply gr_mutind; intros; eauto.
Qed.
Lemma Grade_uniq : forall P psi a, Grade P psi a -> uniq P.
Proof. intros. eapply (proj2 gr_uniq_mut); eauto. Qed.
Lemma CGrade_uniq : forall P phi phi0 a, CGrade P phi phi0 a -> uniq P.
Proof. intros. eapply (proj1 gr_uniq_mut); eauto. Qed.


(** Context change: only usability at grade [psi] matters. *)
Lemma gr_mono_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a ->
     forall P', egle_at phi P P' -> CGrade P' phi phi0 a) /\
  (forall P psi a, Grade P psi a -> forall P', egle_at psi P P' -> Grade P' psi a).
Proof.
  apply gr_mutind; intros;
  try match goal with H : egle_at _ _ _ |- _ => pose proof H as Heg; destruct H as [Hu Hb] end.
  - apply CG_Leq; eauto.
  - apply CG_Nleq; auto.
  - constructor; auto.
  - destruct (Hb _ _ b) as [g' [Hg' Hle]].
    apply G_Var with (psi0 := g'); auto.
  - apply G_Pi with (L := L \u dom P'); eauto.
    intros x Hx. apply H0; [ fsetdec | ].
    apply egle_at_cons; auto.
  - apply G_Abs with (L := L \u dom P'); eauto.
    intros x Hx. apply H; [ fsetdec | ].
    apply egle_at_cons; auto.
  - econstructor; eauto.
  - apply G_WSigma with (L := L \u dom P'); eauto.
    intros x Hx. apply H0; [ fsetdec | ].
    apply egle_at_cons; auto.
  - econstructor; eauto.
  - apply G_LetPair with (L := L \u dom P'); eauto.
    intros x Hx. apply H0; [ fsetdec | ].
    apply egle_at_cons; auto.
  - apply G_SSigma with (L := L \u dom P'); eauto.
    intros x Hx. apply H0; [ fsetdec | ].
    apply egle_at_cons; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma Grade_mono : forall P psi a, Grade P psi a -> forall P', egle_at psi P P' -> Grade P' psi a.
Proof. intros. eapply (proj2 gr_mono_mut); eauto. Qed.
Lemma CGrade_mono : forall P phi phi0 a, CGrade P phi phi0 a ->
  forall P', egle_at phi P P' -> CGrade P' phi phi0 a.
Proof. intros. eapply (proj1 gr_mono_mut); eauto. Qed.

Lemma Grade_weaken_uniq : forall P P' psi a, Grade P psi a -> uniq P' ->
  (forall x g, binds x g P -> binds x g P') -> Grade P' psi a.
Proof.
  intros. eapply Grade_mono; eauto.
  split; auto. intros x g Hb. exists g. split; auto.
Qed.

Ltac gr_bnd H psib Q :=
  intros y Hy; rewrite subst_open_var; [ | fsetdec | eapply CGrade_lc; eassumption ];
  pose proof (H y ltac:(fsetdec) (y ~ psib ++ Q) ltac:(simpl_env; reflexivity) ltac:(assumption)) as T;
  simpl_env in T; simpl_env; exact T.

Lemma gr_subst_mut : forall x g P a,
  (forall Q' phi phi0 c, CGrade Q' phi phi0 c -> forall Q, Q' = Q ++ x ~ g ++ P -> CGrade P phi g a ->
     CGrade (Q ++ P) phi phi0 (subst_tm a x c)) /\
  (forall Q' psi c, Grade Q' psi c -> forall Q, Q' = Q ++ x ~ g ++ P -> CGrade P psi g a ->
     Grade (Q ++ P) psi (subst_tm a x c)).
Proof.
  intros x g P a.
  apply gr_mutind; intros; subst.
  - apply CG_Leq; eauto.
  - apply CG_Nleq; auto.
    + apply lc_subst; eauto. eapply CGrade_lc; eauto.
    + eapply uniq_remove_mid; eauto.
  - simpl. constructor. eapply uniq_remove_mid; eauto.
  - simpl. destruct (x0 == x).
    + subst x0.
      assert (psi0 = g) as ->.
      { eapply binds_mid_eq; eauto. }
      inversion H0; subst.
      * eapply Grade_mono; eauto.
        split.
        { eapply uniq_remove_mid; eauto. }
        { intros y gy Hy. exists gy. split; auto using binds_app_r. }
      * exfalso. match goal with Hn : ~ _ |- _ => apply Hn end. auto.
    + eapply G_Var; [ eapply uniq_remove_mid; eauto | eauto | eapply binds_remove_mid; eauto ].
  - (* Pi *) simpl. apply G_Pi with (L := L \u {{x}}); [ eauto | gr_bnd H0 psi Q ].
  - (* Abs *) simpl. apply G_Abs with (L := L \u {{x}}); [ gr_bnd H psi0 Q | eauto ].
  - simpl. econstructor; eauto.
  - (* WSigma *) simpl. apply G_WSigma with (L := L \u {{x}}); [ eauto | gr_bnd H0 psi Q ].
  - simpl. econstructor; eauto.
  - (* LetPair *) simpl. apply G_LetPair with (L := L \u {{x}}); [ eauto | gr_bnd H0 psi0 Q ].
  - (* SSigma *) simpl. apply G_SSigma with (L := L \u {{x}}); [ eauto | gr_bnd H0 psi Q ].
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. constructor. eapply uniq_remove_mid; eauto.
  - simpl. constructor. eapply uniq_remove_mid; eauto.
Qed.

Lemma Grade_subst : forall Q x g P psi c a,
  Grade (Q ++ x ~ g ++ P) psi c -> CGrade P psi g a ->
  Grade (Q ++ P) psi (subst_tm a x c).
Proof. intros. eapply (proj2 (gr_subst_mut x g P a)); eauto. Qed.

Lemma CGrade_subst : forall Q x g P phi phi0 c a,
  CGrade (Q ++ x ~ g ++ P) phi phi0 c -> CGrade P phi g a ->
  CGrade (Q ++ P) phi phi0 (subst_tm a x c).
Proof. intros. eapply (proj1 (gr_subst_mut x g P a)); eauto. Qed.

(** Opening a body with a graded argument. *)
Lemma Grade_open : forall P psi x B a, x `notin` fv_tm B ->
  Grade (x ~ psi ++ P) psi (open_tm_wrt_tm B (a_Var_f x)) -> Grade P psi a ->
  Grade P psi (open_tm_wrt_tm B a).
Proof.
  intros. rewrite (@subst_intro x B a H).
  pose proof (@Grade_subst nil x psi P psi _ a H0 (@CG_Leq P psi psi a (leq_refl psi) H1)) as T.
  simpl in T. exact T.
Qed.

(* ======================= DefEqA ======================= *)


(** Basic metatheory of definitional equality. *)

Scheme de_DefEq_ind' := Induction for DefEq Sort Prop
  with de_CDefEq_ind' := Induction for CDefEq Sort Prop.
Combined Scheme de_DefEq_mutind from de_DefEq_ind', de_CDefEq_ind'.

(** Inversion for graded binders, opening with a graded argument. *)
Lemma de_open_grade : forall L P psi B a,
  (forall x, x `notin` L -> Grade (x ~ psi ++ P) psi (open_tm_wrt_tm B (a_Var_f x))) ->
  Grade P psi a -> Grade P psi (open_tm_wrt_tm B a).
Proof.
  intros L P psi B a H Ha.
  pick fresh x for (L \u fv_tm B).
  apply Grade_open with (x := x); auto.
Qed.

Lemma de_Grade_Pi_inv : forall P psi q A B, Grade P psi (a_Pi q A B) ->
  Grade P psi A /\ exists L, forall x, x `notin` L ->
    Grade (x ~ psi ++ P) psi (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. split; auto. eauto. Qed.

Lemma de_Grade_WSigma_inv : forall P psi q A B, Grade P psi (a_WSigma q A B) ->
  Grade P psi A /\ exists L, forall x, x `notin` L ->
    Grade (x ~ psi ++ P) psi (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. split; auto. eauto. Qed.

Lemma de_Grade_SSigma_inv : forall P psi q A B, Grade P psi (a_SSigma q A B) ->
  Grade P psi A /\ exists L, forall x, x `notin` L ->
    Grade (x ~ psi ++ P) psi (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. split; auto. eauto. Qed.

Lemma de_Grade_Sum_inv : forall P psi A B, Grade P psi (a_Sum A B) ->
  Grade P psi A /\ Grade P psi B.
Proof. intros. inversion H; subst. split; auto. Qed.

Lemma de_Grade_irrel : forall L P phi psi b a,
  lc_tm a -> ~ psi <= phi ->
  (forall x, x `notin` L -> Grade (x ~ psi ++ P) phi (open_tm_wrt_tm b (a_Var_f x))) ->
  Grade P phi (open_tm_wrt_tm b a).
Proof.
  intros L P phi psi b a Hlc Hn H.
  pick fresh x for (L \u fv_tm b).
  assert (Hx := H x ltac:(auto)).
  pose proof (Grade_uniq Hx) as Hu.
  assert (Hu' : uniq P) by (inversion Hu; auto).
  rewrite (@subst_intro x b a) by auto.
  eapply (@Grade_subst nil x psi P phi); simpl; auto.
  apply CG_Nleq; auto.
Qed.

Lemma DefEq_Grade : forall P psi a b, DefEq P psi a b -> Grade P psi a /\ Grade P psi b.
Proof.
  assert (H : (forall P psi a b, DefEq P psi a b -> Grade P psi a /\ Grade P psi b) /\
    (forall P phi phi0 a b, CDefEq P phi phi0 a b -> CGrade P phi phi0 a /\ CGrade P phi phi0 b)).
  { apply de_DefEq_mutind; intros.
    - auto.
    - destruct H, H0; auto.
    - destruct H; auto.
    - auto.
    - destruct H as [HA1 HA2]. split; eapply G_Pi; eauto; intros y Hy; destruct (H0 y Hy); auto.
    - destruct H as [HA1 HA2]. split; eapply G_Abs; eauto; intros y Hy; destruct (H0 y Hy); auto.
    - destruct H, H0. split; constructor; auto.
    - destruct H as [H1 H2]. apply de_Grade_Pi_inv in H1. apply de_Grade_Pi_inv in H2. tauto.
    - destruct H as [H1 H2]. destruct H0 as [Ha1 Ha2].
      apply de_Grade_Pi_inv in H1 as [? [L1 ?]]. apply de_Grade_Pi_inv in H2 as [? [L2 ?]].
      split; eapply de_open_grade; eauto.
    - destruct H as [HA1 HA2]. split; eapply G_WSigma; eauto; intros y Hy; destruct (H0 y Hy); auto.
    - destruct H as [H1 H2]. apply de_Grade_WSigma_inv in H1. apply de_Grade_WSigma_inv in H2. tauto.
    - destruct H as [H1 H2].
      apply de_Grade_WSigma_inv in H1 as [? [L1 ?]]. apply de_Grade_WSigma_inv in H2 as [? [L2 ?]].
      split; eapply de_open_grade; eauto.
    - destruct H, H0. split; constructor; auto.
    - destruct H as [HA1 HA2]. split; eapply G_LetPair; eauto; intros y Hy; destruct (H0 y Hy); auto.
    - destruct H as [HA1 HA2]. split; eapply G_SSigma; eauto; intros y Hy; destruct (H0 y Hy); auto.
    - destruct H as [H1 H2]. apply de_Grade_SSigma_inv in H1. apply de_Grade_SSigma_inv in H2. tauto.
    - destruct H as [H1 H2]. destruct H0 as [Ha1 Ha2].
      apply de_Grade_SSigma_inv in H1 as [? [L1 ?]]. apply de_Grade_SSigma_inv in H2 as [? [L2 ?]].
      split; eapply de_open_grade; eauto.
    - destruct H, H0. split; constructor; auto.
    - destruct H. split; constructor; auto.
    - destruct H. split; constructor; auto.
    - destruct H, H0. split; constructor; auto.
    - destruct H as [H1 H2]. apply de_Grade_Sum_inv in H1. apply de_Grade_Sum_inv in H2. tauto.
    - destruct H as [H1 H2]. apply de_Grade_Sum_inv in H1. apply de_Grade_Sum_inv in H2. tauto.
    - destruct H. split; constructor; auto.
    - destruct H. split; constructor; auto.
    - destruct H, H0, H1. split; constructor; auto.
    - split; constructor; auto.
    - split; constructor; auto.
    - split; eapply de_Grade_irrel; eauto; intros y Hy; destruct (H y Hy); auto.
    - destruct H. split; apply CG_Leq; auto.
    - split; apply CG_Nleq; auto. }
  destruct H as [H _]. exact H.
Qed.

Lemma CDefEq_Grade : forall P phi phi0 a b, CDefEq P phi phi0 a b ->
  CGrade P phi phi0 a /\ CGrade P phi phi0 b.
Proof.
  intros. inversion H; subst.
  - apply DefEq_Grade in H1. destruct H1; split; apply CG_Leq; auto.
  - split; apply CG_Nleq; auto.
Qed.

Lemma DefEq_mono : forall P psi a b, DefEq P psi a b ->
  forall P', egle_at psi P P' -> DefEq P' psi a b.
Proof.
  assert (H : (forall P psi a b, DefEq P psi a b -> forall P', egle_at psi P P' -> DefEq P' psi a b) /\
    (forall P phi phi0 a b, CDefEq P phi phi0 a b -> forall P', egle_at phi P P' -> CDefEq P' phi phi0 a b)).
  { apply de_DefEq_mutind; intros.
    - apply Eq_Refl. eapply Grade_mono; eauto.
    - eauto using Eq_Trans.
    - eauto using Eq_Sym.
    - apply Eq_Beta; eauto using Grade_mono.
    - eapply Eq_Pi with (L := L \u dom P'); auto. intros. apply H0; auto. apply egle_at_cons; auto.
    - eapply Eq_Abs with (L := L \u dom P'); auto. intros. apply H0; auto. apply egle_at_cons; auto.
    - eauto using Eq_App.
    - eauto using Eq_PiFst.
    - eauto using Eq_PiSnd.
    - eapply Eq_WSigma with (L := L \u dom P'); auto. intros. apply H0; auto. apply egle_at_cons; auto.
    - eauto using Eq_WSigmaFst.
    - eapply Eq_WSigmaSnd; eauto using Grade_mono.
    - eauto using Eq_WPair.
    - eapply Eq_LetPair with (L := L \u dom P'); auto. intros. apply H0; auto. apply egle_at_cons; auto.
    - eapply Eq_SSigma with (L := L \u dom P'); auto. intros. apply H0; auto. apply egle_at_cons; auto.
    - eauto using Eq_SSigmaFst.
    - eauto using Eq_SSigmaSnd.
    - eauto using Eq_SPair.
    - eauto using Eq_Proj1.
    - eauto using Eq_Proj2.
    - eauto using Eq_Sum.
    - eauto using Eq_SumFst.
    - eauto using Eq_SumSnd.
    - eauto using Eq_Inj1.
    - eauto using Eq_Inj2.
    - eauto using Eq_Case.
    - apply Eq_TyUnit. destruct H; auto.
    - apply Eq_TmUnit. destruct H; auto.
    - eapply Eq_SubstIrrel with (L := L \u dom P') (psi := psi); auto. intros. apply H; auto.
      apply egle_at_cons; auto.
    - apply CDefEq_Leq; auto.
    - apply CDefEq_Nleq; auto. destruct H; auto. }
  destruct H as [H _]. exact H.
Qed.

Lemma CDefEq_mono : forall P phi phi0 a b, CDefEq P phi phi0 a b ->
  forall P', egle_at phi P P' -> CDefEq P' phi phi0 a b.
Proof.
  intros. inversion H; subst.
  - apply CDefEq_Leq; auto. eapply DefEq_mono; eauto.
  - apply CDefEq_Nleq; auto. destruct H0; auto.
Qed.

(** Substitution of a (graded / locally closed) term for a variable. *)
Ltac de_lc := match goal with H : CGrade _ _ _ _ |- _ => let h := fresh "Hlc" in pose proof (CGrade_lc H) as h end.

Lemma de_subst_aux :
  (forall P psi a b, DefEq P psi a b -> forall Q x g P1, P = Q ++ x ~ g ++ P1 ->
    forall c, CGrade P1 psi g c ->
    DefEq (Q ++ P1) psi (subst_tm c x a) (subst_tm c x b)) /\
  (forall P phi phi0 a b, CDefEq P phi phi0 a b -> forall Q x g P1, P = Q ++ x ~ g ++ P1 ->
    forall c, CGrade P1 phi g c ->
    CDefEq (Q ++ P1) phi phi0 (subst_tm c x a) (subst_tm c x b)).
Proof.
  apply de_DefEq_mutind; intros; subst.
  - apply Eq_Refl. eapply Grade_subst; eauto.
  - eauto using Eq_Trans.
  - eauto using Eq_Sym.
  - de_lc. apply Eq_Beta; eauto using Grade_subst, Step_subst.
  - simpl. de_lc.
    eapply Eq_Pi with (L := L \u {{x}}); eauto. intros.
    rewrite !subst_open_var by auto.
    apply (H0 x0 ltac:(auto) (x0 ~ psi ++ Q) x g P1); auto.
  - simpl. de_lc.
    eapply Eq_Abs with (L := L \u {{x}}); eauto. intros.
    rewrite !subst_open_var by auto.
    apply (H0 x0 ltac:(auto) (x0 ~ psi0 ++ Q) x g P1); auto.
  - simpl. eauto using Eq_App.
  - simpl in *. eauto using Eq_PiFst.
  - de_lc. rewrite !subst_open_distrib by auto.
    simpl in H. eapply Eq_PiSnd; eauto.
  - simpl. de_lc.
    eapply Eq_WSigma with (L := L \u {{x}}); eauto. intros.
    rewrite !subst_open_var by auto.
    apply (H0 x0 ltac:(auto) (x0 ~ psi ++ Q) x g P1); auto.
  - simpl in *. eauto using Eq_WSigmaFst.
  - de_lc. rewrite !subst_open_distrib by auto.
    simpl in H. eapply Eq_WSigmaSnd; eauto using Grade_subst.
  - simpl. eauto using Eq_WPair.
  - simpl. de_lc.
    eapply Eq_LetPair with (L := L \u {{x}}); eauto. intros.
    rewrite !subst_open_var by auto.
    apply (H0 x0 ltac:(auto) (x0 ~ psi0 ++ Q) x g P1); auto.
  - simpl. de_lc.
    eapply Eq_SSigma with (L := L \u {{x}}); eauto. intros.
    rewrite !subst_open_var by auto.
    apply (H0 x0 ltac:(auto) (x0 ~ psi ++ Q) x g P1); auto.
  - simpl in *. eauto using Eq_SSigmaFst.
  - de_lc. rewrite !subst_open_distrib by auto.
    simpl in H. eapply Eq_SSigmaSnd; eauto.
  - simpl. eauto using Eq_SPair.
  - simpl. eauto using Eq_Proj1.
  - simpl. eauto using Eq_Proj2.
  - simpl. eauto using Eq_Sum.
  - simpl in *. eauto using Eq_SumFst.
  - simpl in *. eauto using Eq_SumSnd.
  - simpl. eauto using Eq_Inj1.
  - simpl. eauto using Eq_Inj2.
  - simpl. eauto using Eq_Case.
  - simpl. apply Eq_TyUnit. eapply uniq_remove_mid; eauto.
  - simpl. apply Eq_TmUnit. eapply uniq_remove_mid; eauto.
  - de_lc.
    rewrite !subst_open_distrib by auto.
    eapply Eq_SubstIrrel with (L := L \u {{x}}) (psi := psi); eauto using lc_subst.
    intros. rewrite !subst_open_var by auto.
    apply (H x0 ltac:(auto) (x0 ~ psi ++ Q) x g P1); auto.
  - apply CDefEq_Leq; eauto.
  - de_lc.
    apply CDefEq_Nleq; eauto using lc_subst.
Qed.

Lemma DefEq_subst : forall Q x g P psi a b c,
  DefEq (Q ++ x ~ g ++ P) psi a b -> CGrade P psi g c ->
  DefEq (Q ++ P) psi (subst_tm c x a) (subst_tm c x b).
Proof.
  intros. destruct de_subst_aux as [H1 _]. eapply H1; eauto.
Qed.

(** Equal arguments give equal instances of a graded body (uses [Eq_PiSnd]). *)
Lemma DefEq_open_congr : forall L P phi C a a',
  uniq P ->
  (forall x, x `notin` L -> Grade (x ~ phi ++ P) phi (open_tm_wrt_tm C (a_Var_f x))) ->
  DefEq P phi a a' ->
  DefEq P phi (open_tm_wrt_tm C a) (open_tm_wrt_tm C a').
Proof.
  intros L P phi C a a' Hu HC Ha.
  eapply Eq_PiSnd with (psi0 := q_Top) (A1 := a_TyUnit) (A2 := a_TyUnit); [|exact Ha].
  apply Eq_Refl. eapply G_Pi with (L := L); auto.
  apply G_TyUnit; auto.
Qed.

(* ======================= ParCR ======================= *)


(** Parallel reduction on (erased, untyped) terms and the induced conversion.
    The agent proving this file may change the definition of [Par]/[ParStar]
    (e.g. add side conditions), but must keep [Conv] and the statements below. *)

Inductive Par : tm -> tm -> Prop :=
 | Par_Var : forall x, Par (a_Var_f x) (a_Var_f x)
 | Par_Type : forall s, Par (a_Type s) (a_Type s)
 | Par_TyUnit : Par a_TyUnit a_TyUnit
 | Par_TmUnit : Par a_TmUnit a_TmUnit
 | Par_Pi : forall L psi A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Pi psi A B) (a_Pi psi A' B')
 | Par_Abs : forall L psi A A' b b', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par (a_Abs psi A b) (a_Abs psi A' b')
 | Par_App : forall b b' psi c c', Par b b' -> Par c c' -> Par (a_App b psi c) (a_App b' psi c')
 | Par_Beta : forall L psi A A' b b' c c', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par c c' ->
     Par (a_App (a_Abs psi A b) psi c) (open_tm_wrt_tm b' c')
 | Par_Sum : forall A A' B B', Par A A' -> Par B B' -> Par (a_Sum A B) (a_Sum A' B')
 | Par_Inj1 : forall a a', Par a a' -> Par (a_Inj1 a) (a_Inj1 a')
 | Par_Inj2 : forall a a', Par a a' -> Par (a_Inj2 a) (a_Inj2 a')
 | Par_Case : forall psi a a' b1 b1' b2 b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi a b1 b2) (a_Case psi a' b1' b2')
 | Par_Case1 : forall psi a a' b1 b1' b2 b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi (a_Inj1 a) b1 b2) (a_App b1' psi a')
 | Par_Case2 : forall psi a a' b1 b1' b2 b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi (a_Inj2 a) b1 b2) (a_App b2' psi a')
 | Par_WSigma : forall L psi A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_WSigma psi A B) (a_WSigma psi A' B')
 | Par_WPair : forall a a' psi b b', Par a a' -> Par b b' -> Par (a_WPair a psi b) (a_WPair a' psi b')
 | Par_LetPair : forall L psi a a' b b', Par a a' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par (a_LetPair psi a b) (a_LetPair psi a' b')
 | Par_LetPairBeta : forall L psi a1 a1' a2 a2' b b', Par a1 a1' -> Par a2 a2' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par (a_LetPair psi (a_WPair a1 psi a2) b) (a_App (open_tm_wrt_tm b' a1') q_Bot a2')
 | Par_SSigma : forall L psi A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_SSigma psi A B) (a_SSigma psi A' B')
 | Par_SPair : forall a a' psi b b', Par a a' -> Par b b' -> Par (a_SPair a psi b) (a_SPair a' psi b')
 | Par_Proj1 : forall psi a a', Par a a' -> Par (a_Proj1 psi a) (a_Proj1 psi a')
 | Par_Proj2 : forall psi a a', Par a a' -> Par (a_Proj2 psi a) (a_Proj2 psi a')
 | Par_Proj1Beta : forall psi a1 a1' a2 a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj1 psi (a_SPair a1 psi a2)) a1'
 | Par_Proj2Beta : forall psi a1 a1' a2 a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj2 psi (a_SPair a1 psi a2)) a2'.

Inductive ParStar : tm -> tm -> Prop :=
 | ParStar_refl : forall a, ParStar a a
 | ParStar_step : forall a b c, Par a b -> ParStar b c -> ParStar a c.

Definition Conv (a b : tm) : Prop := exists c, ParStar a c /\ ParStar b c.

Lemma par_lc_open : forall L B u,
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof.
  intros L B u H Hu. eapply lc_open_cofinite; eauto.
Qed.
Lemma par_lc_open_var : forall L B,
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof.
  intros L B H x. eapply par_lc_open; eauto. constructor.
Qed.
Hint Resolve par_lc_open par_lc_open_var : par.
Hint Constructors lc_tm : par.

Lemma par_lc_l : forall a b, Par a b -> lc_tm a.
Proof.
  induction 1; eauto 7 with par.
Qed.

Lemma par_lc_r : forall a b, Par a b -> lc_tm b.
Proof.
  induction 1; eauto 7 with par.
Qed.

Lemma par_lc : forall a b, Par a b -> lc_tm a /\ lc_tm b.
Proof.
  intros; split; [eapply par_lc_l | eapply par_lc_r]; eauto.
Qed.

Lemma par_refl : forall a, lc_tm a -> Par a a.
Proof.
  induction 1;
  first [ apply Par_Pi with (L := empty) | apply Par_Abs with (L := empty)
        | apply Par_WSigma with (L := empty) | apply Par_SSigma with (L := empty)
        | apply Par_LetPair with (L := empty) | constructor ]; auto.
Qed.

Lemma par_subst_open : forall c c' x y B B', lc_tm c -> lc_tm c' -> y <> x ->
  Par (subst_tm c x (open_tm_wrt_tm B (a_Var_f y))) (subst_tm c' x (open_tm_wrt_tm B' (a_Var_f y))) ->
  Par (open_tm_wrt_tm (subst_tm c x B) (a_Var_f y)) (open_tm_wrt_tm (subst_tm c' x B') (a_Var_f y)).
Proof.
  intros. rewrite !subst_open_var; auto.
Qed.


Ltac psub_body L zz :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  assert (y `notin` L) by fsetdec; assert (y <> zz) by fsetdec;
  apply par_subst_open; auto; eauto.

Lemma par_subst : forall a a', Par a a' -> forall c c' x, Par c c' ->
  Par (subst_tm c x a) (subst_tm c' x a').
Proof.
  induction 1; intros cc cc' zz Hc; simpl;
  destruct (par_lc Hc) as [Hlc Hlc'];
  try (econstructor; eauto; fail).
  - destruct (x == zz); auto. constructor.
  - apply Par_Pi with (L := L \u {{zz}}); auto. psub_body L zz.
  - apply Par_Abs with (L := L \u {{zz}}); auto. psub_body L zz.
  - rewrite subst_open_distrib by auto.
    eapply Par_Beta with (L := L \u {{zz}}); [eauto|psub_body L zz|eauto].
  - apply Par_WSigma with (L := L \u {{zz}}); auto. psub_body L zz.
  - apply Par_LetPair with (L := L \u {{zz}}); auto. psub_body L zz.
  - rewrite subst_open_distrib by auto.
    eapply Par_LetPairBeta with (L := L \u {{zz}}); [eauto|eauto|psub_body L zz].
  - apply Par_SSigma with (L := L \u {{zz}}); auto. psub_body L zz.
Qed.

Lemma par_intro : forall y B u, y `notin` fv_tm B ->
  open_tm_wrt_tm B u = subst_tm u y (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. apply subst_intro. auto. Qed.
Arguments par_intro : clear implicits.

(** Body relation: related for every variable. *)
Definition par_B (B B' : tm) : Prop :=
  forall x, Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).

Lemma par_B_of_cof : forall L B B',
  (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  par_B B B'.
Proof.
  intros L B B' H x.
  pick fresh y for (L \u fv_tm B \u fv_tm B').
  rewrite (par_intro y B (a_Var_f x)) by auto.
  rewrite (par_intro y B' (a_Var_f x)) by auto.
  apply par_subst; auto. constructor.
Qed.

Lemma par_B_to_cof : forall B B', par_B B B' ->
  forall x, x `notin` empty -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof. intros B B' H x _. apply H. Qed.

Lemma par_open : forall B B' c c', par_B B B' -> Par c c' ->
  Par (open_tm_wrt_tm B c) (open_tm_wrt_tm B' c').
Proof.
  intros B B' c c' H Hc.
  pick fresh y for (fv_tm B \u fv_tm B').
  rewrite (par_intro y B c) by auto.
  rewrite (par_intro y B' c') by auto.
  apply par_subst; auto.
Qed.

Lemma par_B_close : forall y B d, y `notin` fv_tm B ->
  Par (open_tm_wrt_tm B (a_Var_f y)) d -> par_B B (close_tm_wrt_tm y d).
Proof.
  intros y B d Hy H x.
  destruct (par_lc H) as [_ Hd].
  rewrite open_close_subst by auto.
  rewrite (par_intro y B (a_Var_f x)) by auto.
  apply par_subst; auto. constructor.
Qed.

Lemma par_B_refl : forall B, (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> par_B B B.
Proof. intros B H x. apply par_refl, H. Qed.

Lemma par_B_lc : forall B B', par_B B B' ->
  (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) /\ (forall x, lc_tm (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros B B' H. split; intros x; destruct (par_lc (H x)); auto.
Qed.

Lemma par_open_var_lc : forall B x, x `notin` fv_tm B -> lc_tm (open_tm_wrt_tm B (a_Var_f x)) ->
  forall u, lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof. intros. eapply lc_open_one; eauto. Qed.
Arguments par_B_close : clear implicits.

(** Inversion lemmas for [Par] *)
Lemma par_inv_Pi : forall psi A B e, Par (a_Pi psi A B) e ->
  exists A' B', e = a_Pi psi A' B' /\ Par A A' /\ par_B B B'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto using par_B_of_cof. Qed.
Lemma par_inv_Abs : forall psi A B e, Par (a_Abs psi A B) e ->
  exists A' B', e = a_Abs psi A' B' /\ Par A A' /\ par_B B B'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto using par_B_of_cof. Qed.
Lemma par_inv_WSigma : forall psi A B e, Par (a_WSigma psi A B) e ->
  exists A' B', e = a_WSigma psi A' B' /\ Par A A' /\ par_B B B'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto using par_B_of_cof. Qed.
Lemma par_inv_SSigma : forall psi A B e, Par (a_SSigma psi A B) e ->
  exists A' B', e = a_SSigma psi A' B' /\ Par A A' /\ par_B B B'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto using par_B_of_cof. Qed.
Lemma par_inv_Sum : forall A B e, Par (a_Sum A B) e ->
  exists A' B', e = a_Sum A' B' /\ Par A A' /\ Par B B'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto. Qed.
Lemma par_inv_Inj1 : forall a e, Par (a_Inj1 a) e -> exists a', e = a_Inj1 a' /\ Par a a'.
Proof. intros. inversion H; subst. eexists; eauto. Qed.
Lemma par_inv_Inj2 : forall a e, Par (a_Inj2 a) e -> exists a', e = a_Inj2 a' /\ Par a a'.
Proof. intros. inversion H; subst. eexists; eauto. Qed.
Lemma par_inv_WPair : forall a psi b e, Par (a_WPair a psi b) e ->
  exists a' b', e = a_WPair a' psi b' /\ Par a a' /\ Par b b'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto. Qed.
Lemma par_inv_SPair : forall a psi b e, Par (a_SPair a psi b) e ->
  exists a' b', e = a_SPair a' psi b' /\ Par a a' /\ Par b b'.
Proof. intros. inversion H; subst. do 2 eexists; repeat split; eauto. Qed.

Lemma par_inv_App : forall b psi c e, Par (a_App b psi c) e ->
  (exists b' c', e = a_App b' psi c' /\ Par b b' /\ Par c c') \/
  (exists A A' b0 b0' c', b = a_Abs psi A b0 /\ Par A A' /\ par_B b0 b0' /\ Par c c' /\
     e = open_tm_wrt_tm b0' c').
Proof.
  intros. inversion H; subst.
  - left. do 2 eexists; repeat split; eauto.
  - right. do 5 eexists; repeat split; eauto using par_B_of_cof.
Qed.

Lemma par_inv_Case : forall psi a b1 b2 e, Par (a_Case psi a b1 b2) e ->
  (exists a' b1' b2', e = a_Case psi a' b1' b2' /\ Par a a' /\ Par b1 b1' /\ Par b2 b2') \/
  (exists a0 a' b1' b2', a = a_Inj1 a0 /\ Par a0 a' /\ Par b1 b1' /\ Par b2 b2' /\ e = a_App b1' psi a') \/
  (exists a0 a' b1' b2', a = a_Inj2 a0 /\ Par a0 a' /\ Par b1 b1' /\ Par b2 b2' /\ e = a_App b2' psi a').
Proof.
  intros. inversion H; subst.
  - left. do 3 eexists; repeat split; eauto.
  - right; left. do 4 eexists; repeat split; eauto.
  - right; right. do 4 eexists; repeat split; eauto.
Qed.

Lemma par_inv_LetPair : forall psi a b e, Par (a_LetPair psi a b) e ->
  (exists a' b', e = a_LetPair psi a' b' /\ Par a a' /\ par_B b b') \/
  (exists a1 a2 a1' a2' b', a = a_WPair a1 psi a2 /\ Par a1 a1' /\ Par a2 a2' /\ par_B b b' /\
     e = a_App (open_tm_wrt_tm b' a1') q_Bot a2').
Proof.
  intros. inversion H; subst.
  - left. do 2 eexists; repeat split; eauto using par_B_of_cof.
  - right. do 5 eexists; repeat split; eauto using par_B_of_cof.
Qed.

Lemma par_inv_Proj1 : forall psi a e, Par (a_Proj1 psi a) e ->
  (exists a', e = a_Proj1 psi a' /\ Par a a') \/
  (exists a1 a2 a1' a2', a = a_SPair a1 psi a2 /\ Par a1 a1' /\ Par a2 a2' /\ e = a1').
Proof.
  intros. inversion H; subst.
  - left. eexists; eauto.
  - right. do 4 eexists; repeat split; eauto.
Qed.
Lemma par_inv_Proj2 : forall psi a e, Par (a_Proj2 psi a) e ->
  (exists a', e = a_Proj2 psi a' /\ Par a a') \/
  (exists a1 a2 a1' a2', a = a_SPair a1 psi a2 /\ Par a1 a1' /\ Par a2 a2' /\ e = a2').
Proof.
  intros. inversion H; subst.
  - left. eexists; eauto.
  - right. do 4 eexists; repeat split; eauto.
Qed.

(** Primed rules with [par_B] premises *)
Lemma Par_Pi' : forall psi A A' B B', Par A A' -> par_B B B' -> Par (a_Pi psi A B) (a_Pi psi A' B').
Proof. intros. apply Par_Pi with (L := empty); auto. Qed.
Lemma Par_Abs' : forall psi A A' B B', Par A A' -> par_B B B' -> Par (a_Abs psi A B) (a_Abs psi A' B').
Proof. intros. apply Par_Abs with (L := empty); auto. Qed.
Lemma Par_WSigma' : forall psi A A' B B', Par A A' -> par_B B B' -> Par (a_WSigma psi A B) (a_WSigma psi A' B').
Proof. intros. apply Par_WSigma with (L := empty); auto. Qed.
Lemma Par_SSigma' : forall psi A A' B B', Par A A' -> par_B B B' -> Par (a_SSigma psi A B) (a_SSigma psi A' B').
Proof. intros. apply Par_SSigma with (L := empty); auto. Qed.
Lemma Par_LetPair' : forall psi a a' B B', Par a a' -> par_B B B' -> Par (a_LetPair psi a B) (a_LetPair psi a' B').
Proof. intros. apply Par_LetPair with (L := empty); auto. Qed.
Lemma Par_Beta' : forall psi A A' b b' c c', Par A A' -> par_B b b' -> Par c c' ->
  Par (a_App (a_Abs psi A b) psi c) (open_tm_wrt_tm b' c').
Proof. intros. apply Par_Beta with (L := empty) (A' := A'); auto. Qed.
Lemma Par_LetPairBeta' : forall psi a1 a1' a2 a2' b b', Par a1 a1' -> Par a2 a2' -> par_B b b' ->
  Par (a_LetPair psi (a_WPair a1 psi a2) b) (a_App (open_tm_wrt_tm b' a1') q_Bot a2').
Proof. intros. apply Par_LetPairBeta with (L := empty); auto. Qed.

Hint Resolve Par_Var Par_Type Par_TyUnit Par_TmUnit Par_App Par_Sum Par_Inj1 Par_Inj2 Par_Case
  Par_WPair Par_SPair Par_Proj1 Par_Proj2 Par_Proj1Beta Par_Proj2Beta
  Par_Pi' Par_Abs' Par_WSigma' Par_SSigma' Par_LetPair' Par_Beta' Par_LetPairBeta' : par.

Lemma par_B_join : forall L B B1 B2,
  (forall x, x `notin` L -> forall c, Par (open_tm_wrt_tm B (a_Var_f x)) c ->
     exists d, Par (open_tm_wrt_tm B1 (a_Var_f x)) d /\ Par c d) ->
  par_B B B2 -> exists D, par_B B1 D /\ par_B B2 D.
Proof.
  intros L B B1 B2 IH H2.
  pick fresh y for (L \u fv_tm B1 \u fv_tm B2).
  destruct (IH y ltac:(auto) _ (H2 y)) as (d & h1 & h2).
  exists (close_tm_wrt_tm y d). split; apply par_B_close; auto.
Qed.

Lemma par_inj1_join : forall a0 a0' a2,
  (forall c, Par (a_Inj1 a0) c -> exists d, Par (a_Inj1 a0') d /\ Par c d) ->
  Par a0 a2 -> exists da, Par a0' da /\ Par a2 da.
Proof.
  intros a0 a0' a2 IH H. destruct (IH (a_Inj1 a2) (Par_Inj1 H)) as (d & h1 & h2).
  destruct (par_inv_Inj1 h1) as (x & -> & hx). destruct (par_inv_Inj1 h2) as (y & Hy & hy).
  inversion Hy; subst. eauto.
Qed.
Lemma par_inj2_join : forall a0 a0' a2,
  (forall c, Par (a_Inj2 a0) c -> exists d, Par (a_Inj2 a0') d /\ Par c d) ->
  Par a0 a2 -> exists da, Par a0' da /\ Par a2 da.
Proof.
  intros a0 a0' a2 IH H. destruct (IH (a_Inj2 a2) (Par_Inj2 H)) as (d & h1 & h2).
  destruct (par_inv_Inj2 h1) as (x & -> & hx). destruct (par_inv_Inj2 h2) as (y & Hy & hy).
  inversion Hy; subst. eauto.
Qed.
Lemma par_wpair_join : forall a1 a2 psi a1' a2',
  (forall c, Par (a_WPair a1 psi a2) c -> exists d, Par (a_WPair a1' psi a2') d /\ Par c d) ->
  forall a1'' a2'', Par a1 a1'' -> Par a2 a2'' ->
  exists d1 d2, Par a1' d1 /\ Par a2' d2 /\ Par a1'' d1 /\ Par a2'' d2.
Proof.
  intros a1 a2 psi a1' a2' IH a1'' a2'' H1 H2.
  destruct (IH (a_WPair a1'' psi a2'') (Par_WPair psi H1 H2)) as (d & h1 & h2).
  destruct (par_inv_WPair h2) as (x & y & -> & hx & hy).
  destruct (par_inv_WPair h1) as (x' & y' & Hq & hx' & hy').
  inversion Hq; subst. eauto 10.
Qed.
Lemma par_spair_join : forall a1 a2 psi a1' a2',
  (forall c, Par (a_SPair a1 psi a2) c -> exists d, Par (a_SPair a1' psi a2') d /\ Par c d) ->
  forall a1'' a2'', Par a1 a1'' -> Par a2 a2'' ->
  exists d1 d2, Par a1' d1 /\ Par a2' d2 /\ Par a1'' d1 /\ Par a2'' d2.
Proof.
  intros a1 a2 psi a1' a2' IH a1'' a2'' H1 H2.
  destruct (IH (a_SPair a1'' psi a2'') (Par_SPair psi H1 H2)) as (d & h1 & h2).
  destruct (par_inv_SPair h2) as (x & y & -> & hx & hy).
  destruct (par_inv_SPair h1) as (x' & y' & Hq & hx' & hy').
  inversion Hq; subst. eauto 10.
Qed.
Arguments par_B_join {L B B1 B2} _ _.
Arguments par_inj1_join : clear implicits.
Arguments par_inj2_join : clear implicits.
Arguments par_wpair_join : clear implicits.
Arguments par_spair_join : clear implicits.

Lemma par_diamond : forall a b, Par a b -> forall c, Par a c -> exists d, Par b d /\ Par c d.
Proof.
  induction 1 as
   [ x | s | | 
   | L psi A A' B B' HA IHA HB IHB
   | L psi A A' b b' HA IHA Hb IHb
   | b b' psi c c' Hb IHb Hc IHc
   | L psi A A' b b' c c' HA IHA Hb IHb Hc IHc
   | A A' B B' HA IHA HB IHB
   | a a' H IH | a a' H IH
   | psi a a' b1 b1' b2 b2' Ha IHa H1 IH1 H2 IH2
   | psi a a' b1 b1' b2 b2' Ha IHa H1 IH1 H2 IH2
   | psi a a' b1 b1' b2 b2' Ha IHa H1 IH1 H2 IH2
   | L psi A A' B B' HA IHA HB IHB
   | a a' psi b b' Ha IHa Hb IHb
   | L psi a a' b b' Ha IHa Hb IHb
   | L psi a1 a1' a2 a2' b b' H1 IH1 H2 IH2 Hb IHb
   | L psi A A' B B' HA IHA HB IHB
   | a a' psi b b' Ha IHa Hb IHb
   | psi a a' H IH | psi a a' H IH
   | psi a1 a1' a2 a2' H1 IH1 H2 IH2
   | psi a1 a1' a2 a2' H1 IH1 H2 IH2 ]; intros e He.
  - inversion He; subst. exists (a_Var_f x); eauto with par.
  - inversion He; subst. exists (a_Type s); eauto with par.
  - inversion He; subst. exists a_TyUnit; eauto with par.
  - inversion He; subst. exists a_TmUnit; eauto with par.
  - (* Pi *)
    destruct (par_inv_Pi He) as (A2 & B2 & -> & HA2 & HB2).
    destruct (IHA _ HA2) as (dA & hA1 & hA2).
    destruct (par_B_join IHB HB2) as (D & hD1 & hD2).
    exists (a_Pi psi dA D). eauto with par.
  - (* Abs *)
    destruct (par_inv_Abs He) as (A2 & B2 & -> & HA2 & HB2).
    destruct (IHA _ HA2) as (dA & hA1 & hA2).
    destruct (par_B_join IHb HB2) as (D & hD1 & hD2).
    exists (a_Abs psi dA D). eauto with par.
  - (* App *)
    destruct (par_inv_App He) as [(b2 & c2 & -> & Hb2 & Hc2) | (A2 & A2' & b0 & b0' & c2 & Hbeq & HA2 & Hb0 & Hc2 & ->)].
    + destruct (IHb _ Hb2) as (db & hb1 & hb2).
      destruct (IHc _ Hc2) as (dc & hc1 & hc2).
      exists (a_App db psi dc). eauto with par.
    + subst b.
      destruct (par_inv_Abs Hb) as (A3 & b1 & -> & HA3 & Hb1).
      destruct (IHb (a_Abs psi A2' b0') (Par_Abs' psi HA2 Hb0)) as (d & h1 & h2).
      destruct (par_inv_Abs h2) as (dA & d0 & -> & hdA & hd0).
      destruct (par_inv_Abs h1) as (dA' & d0' & Heq & hdA' & hd0').
      injection Heq as E1 E2; rewrite <- E1 in hdA'; rewrite <- E2 in hd0'.
      destruct (IHc _ Hc2) as (dc & hc1 & hc2).
      exists (open_tm_wrt_tm d0 dc). split.
      * eauto with par.
      * apply par_open; auto.
  - (* Beta *)
    destruct (par_inv_App He) as [(f2 & c2 & -> & Hf2 & Hc2) | (A2 & A2' & b0 & b0' & c2 & Heq & HA2 & Hb0 & Hc2 & ->)].
    + destruct (par_inv_Abs Hf2) as (A2 & b2 & -> & HA2 & Hb2).
      destruct (IHA _ HA2) as (dA & hA1 & hA2).
      destruct (par_B_join IHb Hb2) as (D & hD1 & hD2).
      destruct (IHc _ Hc2) as (dc & hc1 & hc2).
      exists (open_tm_wrt_tm D dc). split.
      * apply par_open; auto.
      * eauto with par.
    + inversion Heq; subst.
      destruct (par_B_join IHb Hb0) as (D & hD1 & hD2).
      destruct (IHc _ Hc2) as (dc & hc1 & hc2).
      exists (open_tm_wrt_tm D dc). split; apply par_open; auto.
  - (* Sum *)
    destruct (par_inv_Sum He) as (A2 & B2 & -> & HA2 & HB2).
    destruct (IHA _ HA2) as (dA & hA1 & hA2).
    destruct (IHB _ HB2) as (dB & hB1 & hB2).
    exists (a_Sum dA dB). eauto with par.
  - destruct (par_inv_Inj1 He) as (a2 & -> & Ha2).
    destruct (IH _ Ha2) as (d & h1 & h2). exists (a_Inj1 d). eauto with par.
  - destruct (par_inv_Inj2 He) as (a2 & -> & Ha2).
    destruct (IH _ Ha2) as (d & h1 & h2). exists (a_Inj2 d). eauto with par.
  - (* Case *)
    destruct (par_inv_Case He) as [(a2 & b12 & b22 & -> & Ha2 & H12 & H22)
      | [(a0 & a2 & b12 & b22 & Heq & Ha02 & H12 & H22 & ->)
      | (a0 & a2 & b12 & b22 & Heq & Ha02 & H12 & H22 & ->)]].
    + destruct (IHa _ Ha2) as (da & ha1 & ha2).
      destruct (IH1 _ H12) as (d1 & h11 & h12).
      destruct (IH2 _ H22) as (d2 & h21 & h22).
      exists (a_Case psi da d1 d2). eauto with par.
    + subst a.
      destruct (par_inv_Inj1 Ha) as (a0' & -> & Ha0').
      destruct (par_inj1_join _ _ _ IHa Ha02) as (da & ha1 & ha2).
      destruct (IH1 _ H12) as (d1 & h11 & h12).
      destruct (IH2 _ H22) as (d2 & h21 & h22).
      exists (a_App d1 psi da). split.
      * eapply Par_Case1; eauto.
      * eauto with par.
    + subst a.
      destruct (par_inv_Inj2 Ha) as (a0' & -> & Ha0').
      destruct (par_inj2_join _ _ _ IHa Ha02) as (da & ha1 & ha2).
      destruct (IH1 _ H12) as (d1 & h11 & h12).
      destruct (IH2 _ H22) as (d2 & h21 & h22).
      exists (a_App d2 psi da). split.
      * eapply Par_Case2; eauto.
      * eauto with par.
  - (* Case1 *)
    destruct (par_inv_Case He) as [(a2 & b12 & b22 & -> & Ha2 & H12 & H22)
      | [(a0 & a2 & b12 & b22 & Heq & Ha02 & H12 & H22 & ->)
      | (a0 & a2 & b12 & b22 & Heq & Ha02 & H12 & H22 & ->)]].
    + destruct (par_inv_Inj1 Ha2) as (a3 & -> & Ha3).
      destruct (IHa _ Ha3) as (da & ha1 & ha2).
      destruct (IH1 _ H12) as (d1 & h11 & h12).
      destruct (IH2 _ H22) as (d2 & h21 & h22).
      exists (a_App d1 psi da). split.
      * eauto with par.
      * eapply Par_Case1; eauto.
    + inversion Heq; subst.
      destruct (IHa _ Ha02) as (da & ha1 & ha2).
      destruct (IH1 _ H12) as (d1 & h11 & h12).
      exists (a_App d1 psi da). eauto with par.
    + discriminate.
  - (* Case2 *)
    destruct (par_inv_Case He) as [(a2 & b12 & b22 & -> & Ha2 & H12 & H22)
      | [(a0 & a2 & b12 & b22 & Heq & Ha02 & H12 & H22 & ->)
      | (a0 & a2 & b12 & b22 & Heq & Ha02 & H12 & H22 & ->)]].
    + destruct (par_inv_Inj2 Ha2) as (a3 & -> & Ha3).
      destruct (IHa _ Ha3) as (da & ha1 & ha2).
      destruct (IH1 _ H12) as (d1 & h11 & h12).
      destruct (IH2 _ H22) as (d2 & h21 & h22).
      exists (a_App d2 psi da). split.
      * eauto with par.
      * eapply Par_Case2; eauto.
    + discriminate.
    + inversion Heq; subst.
      destruct (IHa _ Ha02) as (da & ha1 & ha2).
      destruct (IH2 _ H22) as (d2 & h21 & h22).
      exists (a_App d2 psi da). eauto with par.
  - (* WSigma *)
    destruct (par_inv_WSigma He) as (A2 & B2 & -> & HA2 & HB2).
    destruct (IHA _ HA2) as (dA & hA1 & hA2).
    destruct (par_B_join IHB HB2) as (D & hD1 & hD2).
    exists (a_WSigma psi dA D). eauto with par.
  - (* WPair *)
    destruct (par_inv_WPair He) as (a2 & b2 & -> & Ha2 & Hb2).
    destruct (IHa _ Ha2) as (da & ha1 & ha2).
    destruct (IHb _ Hb2) as (db & hb1 & hb2).
    exists (a_WPair da psi db). eauto with par.
  - (* LetPair *)
    destruct (par_inv_LetPair He) as [(a2 & b2 & -> & Ha2 & Hb2)
      | (a1 & a2 & a1' & a2' & b2 & Heq & H1 & H2 & Hb2 & ->)].
    + destruct (IHa _ Ha2) as (da & ha1 & ha2).
      destruct (par_B_join IHb Hb2) as (D & hD1 & hD2).
      exists (a_LetPair psi da D). eauto with par.
    + subst a.
      destruct (par_inv_WPair Ha) as (x & y & -> & hx & hy).
      destruct (par_wpair_join _ _ _ _ _ IHa _ _ H1 H2) as (d1 & d2 & e1 & e2 & e3 & e4).
      destruct (par_B_join IHb Hb2) as (D & hD1 & hD2).
      exists (a_App (open_tm_wrt_tm D d1) q_Bot d2). split.
      * eauto with par.
      * apply Par_App; auto. apply par_open; auto.
  - (* LetPairBeta *)
    destruct (par_inv_LetPair He) as [(a2x & b2 & -> & Ha2 & Hb2)
      | (a1x & a2x & a1x' & a2x' & b2 & Heq & H1x & H2x & Hb2 & ->)].
    + destruct (par_inv_WPair Ha2) as (x & y & -> & hx & hy).
      destruct (IH1 _ hx) as (d1 & e1 & e2).
      destruct (IH2 _ hy) as (d2 & f1 & f2).
      destruct (par_B_join IHb Hb2) as (D & hD1 & hD2).
      exists (a_App (open_tm_wrt_tm D d1) q_Bot d2). split.
      * apply Par_App; auto. apply par_open; auto.
      * eauto with par.
    + inversion Heq; subst.
      destruct (IH1 _ H1x) as (d1 & e1 & e2).
      destruct (IH2 _ H2x) as (d2 & f1 & f2).
      destruct (par_B_join IHb Hb2) as (D & hD1 & hD2).
      exists (a_App (open_tm_wrt_tm D d1) q_Bot d2). split;
      (apply Par_App; auto; apply par_open; auto).
  - (* SSigma *)
    destruct (par_inv_SSigma He) as (A2 & B2 & -> & HA2 & HB2).
    destruct (IHA _ HA2) as (dA & hA1 & hA2).
    destruct (par_B_join IHB HB2) as (D & hD1 & hD2).
    exists (a_SSigma psi dA D). eauto with par.
  - (* SPair *)
    destruct (par_inv_SPair He) as (a2 & b2 & -> & Ha2 & Hb2).
    destruct (IHa _ Ha2) as (da & ha1 & ha2).
    destruct (IHb _ Hb2) as (db & hb1 & hb2).
    exists (a_SPair da psi db). eauto with par.
  - (* Proj1 *)
    destruct (par_inv_Proj1 He) as [(a2 & -> & Ha2) | (a1 & a2 & a1' & a2' & Heq & H1 & H2 & ->)].
    + destruct (IH _ Ha2) as (d & h1 & h2). exists (a_Proj1 psi d). eauto with par.
    + subst a.
      destruct (par_inv_SPair H) as (x & y & -> & hx & hy).
      destruct (par_spair_join _ _ _ _ _ IH _ _ H1 H2) as (d1 & d2 & e1 & e2 & e3 & e4).
      exists d1. split; eauto with par.
  - (* Proj2 *)
    destruct (par_inv_Proj2 He) as [(a2 & -> & Ha2) | (a1 & a2 & a1' & a2' & Heq & H1 & H2 & ->)].
    + destruct (IH _ Ha2) as (d & h1 & h2). exists (a_Proj2 psi d). eauto with par.
    + subst a.
      destruct (par_inv_SPair H) as (x & y & -> & hx & hy).
      destruct (par_spair_join _ _ _ _ _ IH _ _ H1 H2) as (d1 & d2 & e1 & e2 & e3 & e4).
      exists d2. split; eauto with par.
  - (* Proj1Beta *)
    destruct (par_inv_Proj1 He) as [(a3 & -> & Ha2) | (b1 & b2 & b1' & b2' & Heq & H1b & H2b & ->)].
    + destruct (par_inv_SPair Ha2) as (x & y & -> & hx & hy).
      destruct (IH1 _ hx) as (d1 & e1 & e2).
      destruct (IH2 _ hy) as (d2 & f1 & f2).
      exists d1. eauto with par.
    + inversion Heq; subst.
      destruct (IH1 _ H1b) as (d1 & e1 & e2). exists d1. auto.
  - (* Proj2Beta *)
    destruct (par_inv_Proj2 He) as [(a3 & -> & Ha2) | (b1 & b2 & b1' & b2' & Heq & H1b & H2b & ->)].
    + destruct (par_inv_SPair Ha2) as (x & y & -> & hx & hy).
      destruct (IH1 _ hx) as (d1 & e1 & e2).
      destruct (IH2 _ hy) as (d2 & f1 & f2).
      exists d2. eauto with par.
    + inversion Heq; subst.
      destruct (IH2 _ H2b) as (d2 & e1 & e2). exists d2. auto.
Qed.

(** ------------------------------------------------------------------ *)
(** * Multi-step parallel reduction *)

Lemma ParStar_one : forall a b, Par a b -> ParStar a b.
Proof. intros. eapply ParStar_step; eauto. apply ParStar_refl. Qed.

Lemma ParStar_trans : forall a b c, ParStar a b -> ParStar b c -> ParStar a c.
Proof.
  intros a b c H. induction H; intros; auto.
  eapply ParStar_step; eauto.
Qed.

Lemma parstar_lc : forall a b, ParStar a b -> lc_tm a -> lc_tm b.
Proof.
  intros a b H. induction H; intros; auto.
  apply IHParStar. eapply par_lc_r; eauto.
Qed.

Lemma par_strip : forall a b, Par a b -> forall c, ParStar a c ->
  exists d, ParStar b d /\ Par c d.
Proof.
  intros a b Hab c H. revert b Hab. induction H as [|a a1 c0 Ha1 H IH]; intros b0 Hab.
  - exists b0. split; auto using ParStar_refl.
  - destruct (par_diamond Hab Ha1) as (e & h1 & h2).
    destruct (IH _ h2) as (d & h3 & h4).
    exists d. split; auto. eapply ParStar_step; eauto.
Qed.

Lemma parstar_confluence : forall a b, ParStar a b -> forall c, ParStar a c ->
  exists d, ParStar b d /\ ParStar c d.
Proof.
  intros a b H. induction H as [|a a1 b0 Ha1 H IH]; intros c Hc.
  - exists c. split; auto using ParStar_refl.
  - destruct (par_strip Ha1 Hc) as (e & h1 & h2).
    destruct (IH _ h1) as (d & h3 & h4).
    exists d. split; auto. eapply ParStar_step; eauto.
Qed.
Lemma ParStar_cong1 : forall (f : tm -> tm),
  (forall a b, Par a b -> Par (f a) (f b)) ->
  forall a b, ParStar a b -> ParStar (f a) (f b).
Proof.
  intros f hf a b H. induction H.
  - apply ParStar_refl.
  - eapply ParStar_step; eauto.
Qed.

Lemma ParStar_cong2 : forall (f : tm -> tm -> tm),
  (forall a a' b b', Par a a' -> Par b b' -> Par (f a b) (f a' b')) ->
  forall a a' b b', lc_tm a -> lc_tm b -> ParStar a a' -> ParStar b b' ->
  ParStar (f a b) (f a' b').
Proof.
  intros f hf a a' b b' la lb Ha Hb.
  eapply ParStar_trans.
  - apply (ParStar_cong1 (fun x => f x b)); [|exact Ha]. intros. apply hf; auto using par_refl.
  - apply (ParStar_cong1 (fun y => f a' y)); [|exact Hb]. intros. apply hf; auto.
    apply par_refl. eapply parstar_lc; eauto.
Qed.

Lemma ParStar_cong3 : forall (f : tm -> tm -> tm -> tm),
  (forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (f a b c) (f a' b' c')) ->
  forall a a' b b' c c', lc_tm a -> lc_tm b -> lc_tm c -> ParStar a a' -> ParStar b b' -> ParStar c c' ->
  ParStar (f a b c) (f a' b' c').
Proof.
  intros f hf a a' b b' c c' la lb lc Ha Hb Hc.
  apply (ParStar_trans (b := f a' b c)).
  - apply (ParStar_cong1 (fun x => f x b c)); [|exact Ha]. intros. apply hf; auto using par_refl.
  - apply (ParStar_trans (b := f a' b' c)).
    + apply (ParStar_cong1 (fun y => f a' y c)); [|exact Hb]. intros. apply hf; auto using par_refl.
      apply par_refl. eapply parstar_lc; eauto.
    + apply (ParStar_cong1 (fun z => f a' b' z)); [|exact Hc]. intros. apply hf; auto.
      * apply par_refl. eapply parstar_lc; eauto.
      * apply par_refl. eapply parstar_lc; eauto.
Qed.

(** Multi-step on bodies *)
Inductive ParBS : tm -> tm -> Prop :=
 | ParBS_refl : forall B, ParBS B B
 | ParBS_step : forall B B1 B2, par_B B B1 -> ParBS B1 B2 -> ParBS B B2.

Lemma ParBS_star : forall B B', ParBS B B' -> forall x,
  ParStar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros B B' H. induction H; intros x.
  - apply ParStar_refl.
  - eapply ParStar_step; [apply H | apply IHParBS].
Qed.

Lemma ParBS_trans : forall B B1 B2, ParBS B B1 -> ParBS B1 B2 -> ParBS B B2.
Proof.
  intros B B1 B2 H. induction H; intros; auto.
  eapply ParBS_step; eauto.
Qed.

Lemma ParBS_lc : forall B B', ParBS B B' -> (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall x, lc_tm (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros B B' H. induction H; intros; auto.
  apply IHParBS; auto. exact (proj2 (par_B_lc H)).
Qed.

(** a one-step body reduction seen from a single fresh variable *)
Lemma par_star_body : forall y e b, ParStar b e -> forall B, y `notin` fv_tm B ->
  b = open_tm_wrt_tm B (a_Var_f y) -> ParBS B (close_tm_wrt_tm y e).
Proof.
  intros y e b H. induction H; intros B Hy Hb; subst.
  - rewrite close_open by auto. apply ParBS_refl.
  - assert (lc_tm b) by (eapply par_lc_r; eauto).
    set (B1 := close_tm_wrt_tm y b).
    assert (Hb1 : b = open_tm_wrt_tm B1 (a_Var_f y)) by (unfold B1; rewrite open_close; auto).
    assert (y `notin` fv_tm B1).
    { pose proof (fv_close y b) as Hfv. unfold B1. intro Hin. apply Hfv in Hin. apply remove_iff in Hin. tauto. }
    eapply ParBS_step.
    + exact (par_B_close y B b Hy H).
    + apply IHParStar; auto.
Qed.
Arguments par_star_body : clear implicits.

(** ------------------------------------------------------------------ *)
(** * Conversion *)

Lemma step_par : forall a b, Step a b -> Par a b.
Proof.
  induction 1.
  - apply Par_App; auto using par_refl.
  - inversion H0; subst. eapply Par_Beta'; eauto using par_refl, par_B_refl.
  - apply Par_Case; auto using par_refl.
  - eapply Par_Case1; eauto using par_refl.
  - eapply Par_Case2; eauto using par_refl.
  - apply Par_Proj1; auto.
  - apply Par_Proj2; auto.
  - eapply Par_Proj1Beta; eauto using par_refl.
  - eapply Par_Proj2Beta; eauto using par_refl.
  - inversion H; subst. apply Par_LetPair'; auto using par_B_refl.
  - inversion H; subst. apply Par_LetPairBeta'; auto using par_refl, par_B_refl.
Qed.

Lemma Conv_refl : forall a, lc_tm a -> Conv a a.
Proof. intros. exists a. split; apply ParStar_refl. Qed.
Lemma Conv_sym : forall a b, Conv a b -> Conv b a.
Proof. intros a b (c & h1 & h2). exists c; auto. Qed.
Lemma Conv_trans : forall a b c, Conv a b -> Conv b c -> Conv a c.
Proof.
  intros a b c (d1 & h1 & h2) (d2 & h3 & h4).
  destruct (parstar_confluence h2 h3) as (e & h5 & h6).
  exists e. split; eapply ParStar_trans; eauto.
Qed.

Lemma Conv_Step : forall a b, Step a b -> Conv a b.
Proof.
  intros. exists b. split; [apply ParStar_one, step_par; auto | apply ParStar_refl].
Qed.

Lemma Conv_ParStar : forall a b, ParStar a b -> Conv a b.
Proof. intros. exists b. split; auto using ParStar_refl. Qed.

Lemma conv_cong1 : forall (f : tm -> tm), (forall a b, Par a b -> Par (f a) (f b)) ->
  forall a a', Conv a a' -> Conv (f a) (f a').
Proof.
  intros f hf a a' (c & h1 & h2). exists (f c). split; apply ParStar_cong1; auto.
Qed.

Lemma conv_cong2 : forall (f : tm -> tm -> tm),
  (forall a a' b b', Par a a' -> Par b b' -> Par (f a b) (f a' b')) ->
  forall a a' b b', lc_tm a -> lc_tm a' -> lc_tm b -> lc_tm b' -> Conv a a' -> Conv b b' ->
  Conv (f a b) (f a' b').
Proof.
  intros f hf a a' b b' la la' lb lb' (c & h1 & h2) (d & h3 & h4).
  exists (f c d). split; apply ParStar_cong2; auto.
Qed.

Lemma conv_cong3 : forall (f : tm -> tm -> tm -> tm),
  (forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (f a b c) (f a' b' c')) ->
  forall a a' b b' c c', lc_tm a -> lc_tm a' -> lc_tm b -> lc_tm b' -> lc_tm c -> lc_tm c' ->
  Conv a a' -> Conv b b' -> Conv c c' -> Conv (f a b c) (f a' b' c').
Proof.
  intros f hf a a' b b' c c' la la' lb lb' lc lc' (c1 & h1 & h2) (d & h3 & h4) (e & h5 & h6).
  exists (f c1 d e). split; apply ParStar_cong3; auto.
Qed.

Lemma ParStar_cong_body : forall (f : tm -> tm -> tm),
  (forall a a' B B', Par a a' -> par_B B B' -> Par (f a B) (f a' B')) ->
  forall a a' B B', lc_tm a -> (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  ParStar a a' -> ParBS B B' -> ParStar (f a B) (f a' B').
Proof.
  intros f hf a a' B B' la lB Ha HB.
  eapply ParStar_trans.
  - apply (ParStar_cong1 (fun x => f x B)); [|exact Ha]. intros. apply hf; auto using par_B_refl.
  - assert (la' : lc_tm a') by (eapply parstar_lc; eauto).
    clear Ha la. induction HB.
    + apply ParStar_refl.
    + eapply ParStar_step.
      * apply hf; [apply par_refl; auto | exact H].
      * apply IHHB. intros x. exact (proj2 (par_B_lc H) x).
Qed.

Lemma conv_binder : forall (f : tm -> tm -> tm),
  (forall a a' B B', Par a a' -> par_B B B' -> Par (f a B) (f a' B')) ->
  forall L A A' B B', lc_tm A -> lc_tm A' ->
  (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  (forall x, lc_tm (open_tm_wrt_tm B' (a_Var_f x))) ->
  Conv A A' ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Conv (f A B) (f A' B').
Proof.
  intros f hf L A A' B B' lA lA' lB lB' (c & h1 & h2) H.
  pick fresh y for (L \u fv_tm B \u fv_tm B').
  destruct (H y ltac:(auto)) as (e & h3 & h4).
  pose proof (par_star_body y _ _ h3 B ltac:(auto) ltac:(reflexivity)) as hb1.
  pose proof (par_star_body y _ _ h4 B' ltac:(auto) ltac:(reflexivity)) as hb2.
  exists (f c (close_tm_wrt_tm y e)). split; apply ParStar_cong_body; auto.
Qed.
Arguments conv_binder : clear implicits.

(** lc inversions *)
Lemma par_lc_Pi_inv : forall psi A B, lc_tm (a_Pi psi A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.
Lemma par_lc_Abs_inv : forall psi A B, lc_tm (a_Abs psi A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.
Lemma par_lc_WSigma_inv : forall psi A B, lc_tm (a_WSigma psi A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.
Lemma par_lc_SSigma_inv : forall psi A B, lc_tm (a_SSigma psi A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.
Lemma par_lc_LetPair_inv : forall psi A B, lc_tm (a_LetPair psi A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.

Lemma Conv_Pi : forall L psi A A' B B',
  lc_tm (a_Pi psi A B) -> lc_tm (a_Pi psi A' B') ->
  Conv A A' ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Conv (a_Pi psi A B) (a_Pi psi A' B').
Proof.
  intros L psi A A' B B' H1 H2 HA HB.
  destruct (par_lc_Pi_inv H1), (par_lc_Pi_inv H2).
  apply (conv_binder (fun a B => a_Pi psi a B) (fun a a' B B' h1 h2 => Par_Pi' psi h1 h2) L); auto.
Qed.
Lemma Conv_Abs : forall L psi A A' b b',
  lc_tm (a_Abs psi A b) -> lc_tm (a_Abs psi A' b') ->
  Conv A A' ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Conv (a_Abs psi A b) (a_Abs psi A' b').
Proof.
  intros L psi A A' B B' H1 H2 HA HB.
  destruct (par_lc_Abs_inv H1), (par_lc_Abs_inv H2).
  apply (conv_binder (fun a B => a_Abs psi a B) (fun a a' B B' h1 h2 => Par_Abs' psi h1 h2) L); auto.
Qed.
Lemma Conv_WSigma : forall L psi A A' B B',
  lc_tm (a_WSigma psi A B) -> lc_tm (a_WSigma psi A' B') ->
  Conv A A' ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Conv (a_WSigma psi A B) (a_WSigma psi A' B').
Proof.
  intros L psi A A' B B' H1 H2 HA HB.
  destruct (par_lc_WSigma_inv H1), (par_lc_WSigma_inv H2).
  apply (conv_binder (fun a B => a_WSigma psi a B) (fun a a' B B' h1 h2 => Par_WSigma' psi h1 h2) L); auto.
Qed.
Lemma Conv_SSigma : forall L psi A A' B B',
  lc_tm (a_SSigma psi A B) -> lc_tm (a_SSigma psi A' B') ->
  Conv A A' ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Conv (a_SSigma psi A B) (a_SSigma psi A' B').
Proof.
  intros L psi A A' B B' H1 H2 HA HB.
  destruct (par_lc_SSigma_inv H1), (par_lc_SSigma_inv H2).
  apply (conv_binder (fun a B => a_SSigma psi a B) (fun a a' B B' h1 h2 => Par_SSigma' psi h1 h2) L); auto.
Qed.
Lemma Conv_LetPair : forall L psi a a' b b',
  lc_tm (a_LetPair psi a b) -> lc_tm (a_LetPair psi a' b') ->
  Conv a a' ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Conv (a_LetPair psi a b) (a_LetPair psi a' b').
Proof.
  intros L psi A A' B B' H1 H2 HA HB.
  destruct (par_lc_LetPair_inv H1), (par_lc_LetPair_inv H2).
  apply (conv_binder (fun a B => a_LetPair psi a B) (fun a a' B B' h1 h2 => Par_LetPair' psi h1 h2) L); auto.
Qed.

Lemma Conv_App : forall b b' psi c c',
  lc_tm (a_App b psi c) -> lc_tm (a_App b' psi c') -> Conv b b' -> Conv c c' ->
  Conv (a_App b psi c) (a_App b' psi c').
Proof.
  intros b b' psi c c' H1 H2 Hb Hc. inversion H1; subst. inversion H2; subst.
  apply (conv_cong2 (fun b c => a_App b psi c) (fun a a' b b' h1 h2 => Par_App psi h1 h2)); auto.
Qed.
Lemma Conv_Sum : forall A A' B B', lc_tm (a_Sum A B) -> lc_tm (a_Sum A' B') ->
  Conv A A' -> Conv B B' -> Conv (a_Sum A B) (a_Sum A' B').
Proof.
  intros A A' B B' H1 H2 Hb Hc. inversion H1; subst. inversion H2; subst.
  apply (conv_cong2 (fun b c => a_Sum b c) (fun a a' b b' h1 h2 => Par_Sum h1 h2)); auto.
Qed.
Lemma Conv_Inj1 : forall a a', Conv a a' -> Conv (a_Inj1 a) (a_Inj1 a').
Proof. intros. apply (conv_cong1 a_Inj1); auto. intros. apply Par_Inj1; auto. Qed.
Lemma Conv_Inj2 : forall a a', Conv a a' -> Conv (a_Inj2 a) (a_Inj2 a').
Proof. intros. apply (conv_cong1 a_Inj2); auto. intros. apply Par_Inj2; auto. Qed.
Lemma Conv_Case : forall psi a a' b1 b1' b2 b2',
  lc_tm (a_Case psi a b1 b2) -> lc_tm (a_Case psi a' b1' b2') ->
  Conv a a' -> Conv b1 b1' -> Conv b2 b2' ->
  Conv (a_Case psi a b1 b2) (a_Case psi a' b1' b2').
Proof.
  intros psi a a' b1 b1' b2 b2' H1 H2 Ha Hb Hc. inversion H1; subst. inversion H2; subst.
  apply (conv_cong3 (fun a b c => a_Case psi a b c) (fun a a' b b' c c' h1 h2 h3 => Par_Case psi h1 h2 h3)); auto.
Qed.
Lemma Conv_WPair : forall a a' psi b b',
  lc_tm (a_WPair a psi b) -> lc_tm (a_WPair a' psi b') -> Conv a a' -> Conv b b' ->
  Conv (a_WPair a psi b) (a_WPair a' psi b').
Proof.
  intros a a' psi b b' H1 H2 Hb Hc. inversion H1; subst. inversion H2; subst.
  apply (conv_cong2 (fun a b => a_WPair a psi b) (fun a a' b b' h1 h2 => Par_WPair psi h1 h2)); auto.
Qed.
Lemma Conv_SPair : forall a a' psi b b',
  lc_tm (a_SPair a psi b) -> lc_tm (a_SPair a' psi b') -> Conv a a' -> Conv b b' ->
  Conv (a_SPair a psi b) (a_SPair a' psi b').
Proof.
  intros a a' psi b b' H1 H2 Hb Hc. inversion H1; subst. inversion H2; subst.
  apply (conv_cong2 (fun a b => a_SPair a psi b) (fun a a' b b' h1 h2 => Par_SPair psi h1 h2)); auto.
Qed.
Lemma Conv_Proj1 : forall psi a a', Conv a a' -> Conv (a_Proj1 psi a) (a_Proj1 psi a').
Proof. intros. apply (conv_cong1 (a_Proj1 psi)); auto. intros. apply Par_Proj1; auto. Qed.
Lemma Conv_Proj2 : forall psi a a', Conv a a' -> Conv (a_Proj2 psi a) (a_Proj2 psi a').
Proof. intros. apply (conv_cong1 (a_Proj2 psi)); auto. intros. apply Par_Proj2; auto. Qed.

Lemma parstar_open_arg : forall B, (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall a a', ParStar a a' -> ParStar (open_tm_wrt_tm B a) (open_tm_wrt_tm B a').
Proof.
  intros B hB a a' H. induction H.
  - apply ParStar_refl.
  - eapply ParStar_step; [|exact IHParStar]. apply par_open; auto using par_B_refl.
Qed.

Lemma parBS_open : forall B E, ParBS B E -> forall a, lc_tm a ->
  ParStar (open_tm_wrt_tm B a) (open_tm_wrt_tm E a).
Proof.
  intros B E H. induction H; intros a la.
  - apply ParStar_refl.
  - eapply ParStar_step; [|apply IHParBS; auto]. apply par_open; auto using par_refl.
Qed.

Lemma Conv_open : forall x B1 B2 a1 a2,
  x `notin` fv_tm B1 -> x `notin` fv_tm B2 ->
  lc_tm (open_tm_wrt_tm B1 (a_Var_f x)) -> lc_tm (open_tm_wrt_tm B2 (a_Var_f x)) ->
  Conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) ->
  lc_tm a1 -> lc_tm a2 -> Conv a1 a2 ->
  Conv (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2).
Proof.
  intros x B1 B2 a1 a2 Hx1 Hx2 l1 l2 (e & h1 & h2) la1 la2 (c & g1 & g2).
  pose proof (par_star_body x e _ h1 B1 Hx1 ltac:(reflexivity)) as hb1.
  pose proof (par_star_body x e _ h2 B2 Hx2 ltac:(reflexivity)) as hb2.
  assert (le : lc_tm e) by (eapply parstar_lc; eauto).
  assert (Hxe : x `notin` fv_tm (close_tm_wrt_tm x e)).
  { pose proof (fv_close x e) as Hfv. intro Hin. apply Hfv in Hin. apply remove_iff in Hin. tauto. }
  assert (lE : forall y, lc_tm (open_tm_wrt_tm (close_tm_wrt_tm x e) (a_Var_f y))).
  { intros y. apply lc_open_one with (x := x); auto.
    - rewrite open_close; auto.
    - constructor. }
  exists (open_tm_wrt_tm (close_tm_wrt_tm x e) c). split.
  - eapply ParStar_trans; [apply parBS_open; eauto|].
    apply parstar_open_arg; auto.
  - eapply ParStar_trans; [apply parBS_open; eauto|].
    apply parstar_open_arg; auto.
Qed.

(** Head classes *)
Lemma par_hcls : forall a b, Par a b -> hcls a <> 0 -> hcls b = hcls a.
Proof.
  intros a b H. destruct H; simpl; intros Hn; first [reflexivity | exfalso; apply Hn; reflexivity].
Qed.

Lemma parstar_hcls : forall a b, ParStar a b -> hcls a <> 0 -> hcls b = hcls a /\ hcls b <> 0.
Proof.
  intros a b H. induction H; intros Hn.
  - auto.
  - pose proof (par_hcls H Hn) as E. destruct (IHParStar ltac:(congruence)) as [E1 E2].
    split; congruence.
Qed.

Lemma Conv_hcls : forall a b, Conv a b -> hcls a <> 0 -> hcls b <> 0 -> hcls a = hcls b.
Proof.
  intros a b (c & h1 & h2) Ha Hb.
  destruct (parstar_hcls h1 Ha) as [E1 _]. destruct (parstar_hcls h2 Hb) as [E2 _].
  congruence.
Qed.

(** Multi-step inversions *)
Lemma parstar_inv_Pi : forall psi A B c, ParStar (a_Pi psi A B) c ->
  exists A' B', c = a_Pi psi A' B' /\ ParStar A A' /\ ParBS B B'.
Proof.
  intros psi A B c H. remember (a_Pi psi A B) as t eqn:Hqt. revert psi A B Hqt. induction H as [|a b c Hab H IH]; intros psi A B Heq; subst.
  - exists A, B. repeat split; constructor.
  - destruct (par_inv_Pi Hab) as (A1 & B1 & -> & hA & hB).
    destruct (IH psi A1 B1 ltac:(reflexivity)) as (A' & B' & -> & hA' & hB').
    exists A', B'. repeat split; auto.
    + eapply ParStar_step; eauto.
    + eapply ParBS_step; eauto.
Qed.
Lemma parstar_inv_WSigma : forall psi A B c, ParStar (a_WSigma psi A B) c ->
  exists A' B', c = a_WSigma psi A' B' /\ ParStar A A' /\ ParBS B B'.
Proof.
  intros psi A B c H. remember (a_WSigma psi A B) as t eqn:Hqt. revert psi A B Hqt. induction H as [|a b c Hab H IH]; intros psi A B Heq; subst.
  - exists A, B. repeat split; constructor.
  - destruct (par_inv_WSigma Hab) as (A1 & B1 & -> & hA & hB).
    destruct (IH psi A1 B1 ltac:(reflexivity)) as (A' & B' & -> & hA' & hB').
    exists A', B'. repeat split; auto.
    + eapply ParStar_step; eauto.
    + eapply ParBS_step; eauto.
Qed.
Lemma parstar_inv_SSigma : forall psi A B c, ParStar (a_SSigma psi A B) c ->
  exists A' B', c = a_SSigma psi A' B' /\ ParStar A A' /\ ParBS B B'.
Proof.
  intros psi A B c H. remember (a_SSigma psi A B) as t eqn:Hqt. revert psi A B Hqt. induction H as [|a b c Hab H IH]; intros psi A B Heq; subst.
  - exists A, B. repeat split; constructor.
  - destruct (par_inv_SSigma Hab) as (A1 & B1 & -> & hA & hB).
    destruct (IH psi A1 B1 ltac:(reflexivity)) as (A' & B' & -> & hA' & hB').
    exists A', B'. repeat split; auto.
    + eapply ParStar_step; eauto.
    + eapply ParBS_step; eauto.
Qed.
Lemma parstar_inv_Sum : forall A B c, ParStar (a_Sum A B) c ->
  exists A' B', c = a_Sum A' B' /\ ParStar A A' /\ ParStar B B'.
Proof.
  intros A B c H. remember (a_Sum A B) as t eqn:Hqt. revert A B Hqt. induction H as [|a b c Hab H IH]; intros A B Heq; subst.
  - exists A, B. repeat split; constructor.
  - destruct (par_inv_Sum Hab) as (A1 & B1 & -> & hA & hB).
    destruct (IH A1 B1 ltac:(reflexivity)) as (A' & B' & -> & hA' & hB').
    exists A', B'. repeat split; auto; eapply ParStar_step; eauto.
Qed.

Lemma Conv_Pi_inv : forall psi psi' A B A' B', Conv (a_Pi psi A B) (a_Pi psi' A' B') ->
  psi = psi' /\ Conv A A' /\
  (exists L, forall x, x `notin` L ->
     Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi psi' A B A' B' (c & h1 & h2).
  destruct (parstar_inv_Pi h1) as (A1 & B1 & -> & hA1 & hB1).
  destruct (parstar_inv_Pi h2) as (A2 & B2 & Heq & hA2 & hB2).
  injection Heq as E1 E2 E3. subst.
  repeat split.
  - eexists; split; eauto.
  - exists empty. intros x _. eexists; split; apply ParBS_star; eauto.
Qed.
Lemma Conv_WSigma_inv : forall psi psi' A B A' B', Conv (a_WSigma psi A B) (a_WSigma psi' A' B') ->
  psi = psi' /\ Conv A A' /\
  (exists L, forall x, x `notin` L ->
     Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi psi' A B A' B' (c & h1 & h2).
  destruct (parstar_inv_WSigma h1) as (A1 & B1 & -> & hA1 & hB1).
  destruct (parstar_inv_WSigma h2) as (A2 & B2 & Heq & hA2 & hB2).
  injection Heq as E1 E2 E3. subst.
  repeat split.
  - eexists; split; eauto.
  - exists empty. intros x _. eexists; split; apply ParBS_star; eauto.
Qed.
Lemma Conv_SSigma_inv : forall psi psi' A B A' B', Conv (a_SSigma psi A B) (a_SSigma psi' A' B') ->
  psi = psi' /\ Conv A A' /\
  (exists L, forall x, x `notin` L ->
     Conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi psi' A B A' B' (c & h1 & h2).
  destruct (parstar_inv_SSigma h1) as (A1 & B1 & -> & hA1 & hB1).
  destruct (parstar_inv_SSigma h2) as (A2 & B2 & Heq & hA2 & hB2).
  injection Heq as E1 E2 E3. subst.
  repeat split.
  - eexists; split; eauto.
  - exists empty. intros x _. eexists; split; apply ParBS_star; eauto.
Qed.
Lemma Conv_Sum_inv : forall A B A' B', Conv (a_Sum A B) (a_Sum A' B') -> Conv A A' /\ Conv B B'.
Proof.
  intros A B A' B' (c & h1 & h2).
  destruct (parstar_inv_Sum h1) as (A1 & B1 & -> & hA1 & hB1).
  destruct (parstar_inv_Sum h2) as (A2 & B2 & Heq & hA2 & hB2).
  injection Heq as E1 E2. subst.
  split; eexists; split; eauto.
Qed.

(* ======================= DiscDE ======================= *)


(** ------------------------------------------------------------------ *)
(** * Erasure *)

Definition er_sel (p phi : grade) (e : tm) : tm :=
  if q_leb p phi then e else a_TmUnit.
Arguments er_sel : simpl never.

Fixpoint er (phi : grade) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi p A B => a_Pi p (er phi A) (er phi B)
  | a_Abs p A b => a_Abs p (er_sel q_Top phi (er phi A)) (er phi b)
  | a_App n p c => a_App (er phi n) p (er_sel p phi (er phi c))
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => a_Var_f x
  | a_Sum A1 A2 => a_Sum (er phi A1) (er phi A2)
  | a_Inj1 a => a_Inj1 (er phi a)
  | a_Inj2 a => a_Inj2 (er phi a)
  | a_Case p a b1 b2 => a_Case p (er phi a) (er phi b1) (er phi b2)
  | a_WSigma p A B => a_WSigma p (er phi A) (er phi B)
  | a_WPair a p b => a_WPair (er_sel p phi (er phi a)) p (er phi b)
  | a_LetPair p a b => a_LetPair p (er phi a) (er phi b)
  | a_SSigma p A B => a_SSigma p (er phi A) (er phi B)
  | a_SPair a p b => a_SPair (er_sel p phi (er phi a)) p (er phi b)
  | a_Proj1 p a => a_Proj1 p (er phi a)
  | a_Proj2 p a => a_Proj2 p (er phi a)
  end.

Lemma er_sel_true : forall p phi e, p <= phi -> er_sel p phi e = e.
Proof. intros p phi e H. unfold er_sel. rewrite H. reflexivity. Qed.

Lemma er_sel_false : forall p phi e, ~ p <= phi -> er_sel p phi e = a_TmUnit.
Proof.
  intros p phi e H. unfold er_sel.
  destruct (q_leb p phi) eqn:E; [exfalso; apply H; reflexivity | reflexivity].
Qed.

Lemma er_sel_open : forall p phi e k u,
  open_tm_wrt_tm_rec k u (er_sel p phi e) = er_sel p phi (open_tm_wrt_tm_rec k u e).
Proof.
  intros. unfold er_sel. destruct (q_leb p phi); reflexivity.
Qed.

Lemma er_sel_lc : forall p phi e, lc_tm e -> lc_tm (er_sel p phi e).
Proof.
  intros. unfold er_sel. destruct (q_leb p phi); auto using lc_a_TmUnit.
Qed.

Lemma er_sel_fv : forall p phi e, fv_tm (er_sel p phi e) [<=] fv_tm e.
Proof.
  intros. unfold er_sel. destruct (q_leb p phi); simpl; fsetdec.
Qed.

Lemma er_open_rec : forall phi t k u,
  er phi (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (er phi u) (er phi t).
Proof.
  intros phi t. induction t; intros k u; simpl; rewrite ?er_sel_open, ?IHt1, ?IHt2, ?IHt3, ?IHt; try reflexivity.
  destruct (lt_eq_lt_dec n k) as [[|]|]; reflexivity.
Qed.

Lemma er_open : forall phi t u,
  er phi (open_tm_wrt_tm t u) = open_tm_wrt_tm (er phi t) (er phi u).
Proof. intros. unfold open_tm_wrt_tm. apply er_open_rec. Qed.

Lemma er_open_var : forall phi t x,
  er phi (open_tm_wrt_tm t (a_Var_f x)) = open_tm_wrt_tm (er phi t) (a_Var_f x).
Proof. intros. rewrite er_open. reflexivity. Qed.

Lemma er_lc : forall t, lc_tm t -> forall phi, lc_tm (er phi t).
Proof.
  intros t H. induction H; intros phi; simpl;
    try (constructor; auto; fail).
  - constructor; auto. intros x. rewrite <- er_open_var. auto.
  - constructor; auto using er_sel_lc. intros x. rewrite <- er_open_var. auto.
  - constructor; auto using er_sel_lc.
  - constructor; auto. intros x. rewrite <- er_open_var. auto.
  - constructor; auto using er_sel_lc.
  - constructor; auto. intros x. rewrite <- er_open_var. auto.
  - constructor; auto. intros x. rewrite <- er_open_var. auto.
  - constructor; auto using er_sel_lc.
Qed.

Lemma er_fv_open : forall phi B x,
  fv_tm (er phi B) [<=] fv_tm (er phi (open_tm_wrt_tm B (a_Var_f x))).
Proof. intros. rewrite er_open_var. apply fv_open_lower. Qed.

Lemma er_hcls : forall phi a, hcls (er phi a) = hcls a.
Proof. intros. destruct a; reflexivity. Qed.

(** ------------------------------------------------------------------ *)
(** * Freshness *)

Scheme er_Grade_ind' := Induction for Grade Sort Prop
  with er_CGrade_ind' := Induction for CGrade Sort Prop.
Combined Scheme er_Grade_mutind from er_Grade_ind', er_CGrade_ind'.

Lemma er_fresh_mut :
  (forall P phi c, Grade P phi c -> forall xx gg, binds xx gg P -> ~ gg <= phi ->
      xx `notin` fv_tm (er phi c)) /\
  (forall P phi phi0 c, CGrade P phi phi0 c -> forall xx gg, binds xx gg P -> ~ gg <= phi ->
      xx `notin` fv_tm (er_sel phi0 phi (er phi c))).
Proof.
  apply er_Grade_mutind; intros; simpl.
  - fsetdec.
  - destruct (xx == x) as [->|Hne].
    + assert (psi0 = gg) by (eapply binds_unique; eauto). subst. contradiction.
    + fsetdec.
  - pick fresh y for L.
    assert (Hy : y `notin` L) by fsetdec.
    specialize (H0 y Hy xx gg (ltac:(apply binds_cons; exact H1)) H2).
    pose proof (er_fv_open psi B y). 
    assert (xx `notin` fv_tm (er psi B)) by fsetdec.
    assert (xx `notin` fv_tm (er psi A)) by (eapply H; eauto). fsetdec.
  - pick fresh y for L.
    assert (Hy : y `notin` L) by fsetdec.
    specialize (H y Hy xx gg (ltac:(apply binds_cons; exact H1)) H2).
    pose proof (er_fv_open psi b y).
    assert (xx `notin` fv_tm (er_sel q_Top psi (er psi A))) by (eapply H0; eauto).
    fsetdec.
  - assert (xx `notin` fv_tm (er psi b)) by (eapply H; eauto).
    assert (xx `notin` fv_tm (er_sel psi0 psi (er psi a))) by (eapply H0; eauto).
    fsetdec.
  - pick fresh y for L.
    assert (Hy : y `notin` L) by fsetdec.
    specialize (H0 y Hy xx gg (ltac:(apply binds_cons; exact H1)) H2).
    pose proof (er_fv_open psi B y). 
    assert (xx `notin` fv_tm (er psi B)) by fsetdec.
    assert (xx `notin` fv_tm (er psi A)) by (eapply H; eauto). fsetdec.
  - assert (xx `notin` fv_tm (er_sel psi0 psi (er psi a))) by (eapply H; eauto).
    assert (xx `notin` fv_tm (er psi b)) by (eapply H0; eauto). fsetdec.
  - pick fresh y for L.
    assert (Hy : y `notin` L) by fsetdec.
    specialize (H0 y Hy xx gg (ltac:(apply binds_cons; exact H1)) H2).
    pose proof (er_fv_open psi c y).
    assert (xx `notin` fv_tm (er psi c)) by fsetdec.
    assert (xx `notin` fv_tm (er psi a)) by (eapply H; eauto). fsetdec.
  - pick fresh y for L.
    assert (Hy : y `notin` L) by fsetdec.
    specialize (H0 y Hy xx gg (ltac:(apply binds_cons; exact H1)) H2).
    pose proof (er_fv_open psi B y). 
    assert (xx `notin` fv_tm (er psi B)) by fsetdec.
    assert (xx `notin` fv_tm (er psi A)) by (eapply H; eauto). fsetdec.
  - assert (xx `notin` fv_tm (er_sel psi0 psi (er psi a))) by (eapply H; eauto).
    assert (xx `notin` fv_tm (er psi b)) by (eapply H0; eauto). fsetdec.
  - eapply H; eauto.
  - eapply H; eauto.
  - assert (xx `notin` fv_tm (er psi A)) by (eapply H; eauto).
    assert (xx `notin` fv_tm (er psi B)) by (eapply H0; eauto). fsetdec.
  - eapply H; eauto.
  - eapply H; eauto.
  - assert (xx `notin` fv_tm (er psi a)) by (eapply H; eauto).
    assert (xx `notin` fv_tm (er psi b1)) by (eapply H0; eauto).
    assert (xx `notin` fv_tm (er psi b2)) by (eapply H1; eauto). fsetdec.
  - fsetdec.
  - fsetdec.
  - rewrite er_sel_true by auto. eapply H; eauto.
  - rewrite er_sel_false by auto. simpl. fsetdec.
Qed.

Lemma er_fresh : forall Q x g P phi c,
  Grade (Q ++ x ~ g ++ P) phi c -> ~ g <= phi -> x `notin` fv_tm (er phi c).
Proof.
  intros. eapply (proj1 er_fresh_mut); eauto.
Qed.

(** ------------------------------------------------------------------ *)
(** * Erasure of reduction *)

Lemma er_open_irrel : forall L P phi a psi,
  (forall x, x `notin` L -> Grade (x ~ psi ++ P) phi (open_tm_wrt_tm a (a_Var_f x))) ->
  ~ psi <= phi ->
  forall u1 u2, open_tm_wrt_tm (er phi a) u1 = open_tm_wrt_tm (er phi a) u2.
Proof.
  intros L P phi a psi H Hn u1 u2.
  pick fresh x for L.
  assert (Hx : x `notin` L) by fsetdec.
  pose proof (@er_fresh nil x psi P phi _ (H x Hx) Hn) as Hf.
  rewrite er_open_var in Hf.
  eapply open_indep; eauto.
Qed.

Lemma er_sel_irrel : forall L P phi a psi,
  (forall x, x `notin` L -> Grade (x ~ psi ++ P) phi (open_tm_wrt_tm a (a_Var_f x))) ->
  forall e, open_tm_wrt_tm (er phi a) (er_sel psi phi e) = open_tm_wrt_tm (er phi a) e.
Proof.
  intros L P phi a psi H e.
  destruct (q_leb psi phi) eqn:E.
  - rewrite er_sel_true by exact E. reflexivity.
  - assert (Hn : ~ psi <= phi) by (intro Hc; rewrite Hc in E; discriminate).
    rewrite er_sel_false by exact Hn.
    eapply er_open_irrel; eauto.
Qed.

Lemma er_lc_inv_Pi : forall p A B, lc_tm (a_Pi p A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.
Lemma er_lc_inv_WSigma : forall p A B, lc_tm (a_WSigma p A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.
Lemma er_lc_inv_SSigma : forall p A B, lc_tm (a_SSigma p A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. auto. Qed.

Lemma er_step : forall a b, Step a b -> forall P phi,
  Grade P phi a -> Grade P phi b -> Conv (er phi a) (er phi b).
Proof.
  intros a b Hs. induction Hs; intros P phi Ga Gb; simpl.
  - (* AppCong *)
    inversion Ga; subst.
    inversion Gb; subst.
    apply Conv_App.
    + pose proof (er_lc (lc_a_App a psi b (Step_lc_l Hs) H) phi) as X. exact X.
    + pose proof (er_lc (lc_a_App a' psi b (Step_lc_r Hs) H) phi) as X. exact X.
    + eapply IHHs; eauto.
    + apply Conv_refl. apply er_sel_lc. apply er_lc. auto.
  - (* Beta *)
    inversion Ga; subst.
    match goal with Hb : Grade _ _ (a_Abs _ _ _) |- _ => inversion Hb; subst end.
    rewrite er_open.
    erewrite <- er_sel_irrel by eauto.
    apply Conv_Step. apply S_Beta.
    + apply er_sel_lc. apply er_lc. auto.
    + pose proof (er_lc H0 phi) as X. exact X.
    + apply er_sel_lc. apply er_lc. auto.
  - (* CaseCong *)
    inversion Ga; subst. inversion Gb; subst.
    apply Conv_Case.
    + pose proof (er_lc (lc_a_Case psi a b1 b2 (Step_lc_l Hs) H H0) phi) as X. exact X.
    + pose proof (er_lc (lc_a_Case psi a' b1 b2 (Step_lc_r Hs) H H0) phi) as X. exact X.
    + eapply IHHs; eauto.
    + apply Conv_refl. apply er_lc. auto.
    + apply Conv_refl. apply er_lc. auto.
  - (* Case1Beta *)
    inversion Ga; subst.
    rewrite er_sel_true by auto.
    apply Conv_Step. apply S_Case1Beta; apply er_lc; auto.
  - (* Case2Beta *)
    inversion Ga; subst.
    rewrite er_sel_true by auto.
    apply Conv_Step. apply S_Case2Beta; apply er_lc; auto.
  - (* Proj1Cong *)
    inversion Ga; subst. inversion Gb; subst.
    apply Conv_Proj1. eapply IHHs; eauto.
  - (* Proj2Cong *)
    inversion Ga; subst. inversion Gb; subst.
    apply Conv_Proj2. eapply IHHs; eauto.
  - (* Proj1Beta *)
    inversion Ga; subst.
    rewrite er_sel_true by auto.
    apply Conv_Step. apply S_Proj1Beta; apply er_lc; auto.
  - (* Proj2Beta *)
    apply Conv_Step. apply S_Proj2Beta.
    + apply er_sel_lc. apply er_lc. auto.
    + apply er_lc. auto.
  - (* LetPairCong *)
    inversion H; subst.
    assert (Hl' : lc_tm (a_LetPair psi a' b)) by (constructor; auto; eapply Step_lc_r; eauto).
    inversion Ga; subst. inversion Gb; subst.
    apply Conv_LetPair with (L := empty).
    + pose proof (er_lc H phi) as X. exact X.
    + pose proof (er_lc Hl' phi) as X. exact X.
    + eapply IHHs; eauto.
    + intros x Hx. apply Conv_refl. rewrite <- er_open_var. apply er_lc. auto.
  - (* LetPairBeta *)
    inversion Ga; subst.
    rewrite er_open.
    rewrite (@er_sel_true q_Bot phi _ (Bot_leq phi)).
    erewrite <- er_sel_irrel by eauto.
    apply Conv_Step. apply S_LetPairBeta.
    + pose proof (er_lc H phi) as X. exact X.
    + apply er_sel_lc. apply er_lc. auto.
    + apply er_lc. auto.
Qed.

(** ------------------------------------------------------------------ *)
(** * Main lemma *)

Lemma er_DefEq_lc : forall P phi a b, DefEq P phi a b -> lc_tm (er phi a) /\ lc_tm (er phi b).
Proof.
  intros. apply DefEq_Grade in H. destruct H.
  split; apply er_lc; eapply Grade_lc; eauto.
Qed.

Lemma er_CDefEq_lc : forall P phi phi0 a b, CDefEq P phi phi0 a b ->
  lc_tm (er_sel phi0 phi (er phi a)) /\ lc_tm (er_sel phi0 phi (er phi b)).
Proof.
  intros. apply CDefEq_Grade in H. destruct H.
  split; apply er_sel_lc; apply er_lc; eapply CGrade_lc; eauto.
Qed.

Lemma er_conv_open : forall L B1 B2 a1 a2,
  (forall x, lc_tm (open_tm_wrt_tm B1 (a_Var_f x))) ->
  (forall x, lc_tm (open_tm_wrt_tm B2 (a_Var_f x))) ->
  (forall x, x `notin` L -> Conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  lc_tm a1 -> lc_tm a2 -> Conv a1 a2 ->
  Conv (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2).
Proof.
  intros L B1 B2 a1 a2 H1 H2 H3 H4 H5 H6.
  pick fresh x for (L \u fv_tm B1 \u fv_tm B2).
  apply Conv_open with (x := x); auto.
Qed.

Scheme er_DefEq_ind' := Induction for DefEq Sort Prop
  with er_CDefEq_ind' := Induction for CDefEq Sort Prop.
Combined Scheme er_DefEq_mutind from er_DefEq_ind', er_CDefEq_ind'.

Ltac er_cb :=
  intros ?x ?Hx; rewrite <- ?er_open_var; auto.

Lemma er_main :
  (forall P phi a b, DefEq P phi a b -> Conv (er phi a) (er phi b)) /\
  (forall P phi phi0 a b, CDefEq P phi phi0 a b ->
     Conv (er_sel phi0 phi (er phi a)) (er_sel phi0 phi (er phi b))).
Proof.
  apply er_DefEq_mutind; intros.
  - (* Refl *) apply Conv_refl. apply er_lc. eapply Grade_lc; eauto.
  - (* Trans *) eapply Conv_trans; eauto.
  - (* Sym *) apply Conv_sym; auto.
  - (* Beta *) eapply er_step; eauto.
  - (* Pi *)
    pose proof (er_DefEq_lc (Eq_Pi L P psi psi0 A1 B1 A2 B2 d d0)) as [X Y]. simpl in X, Y.
    apply Conv_Pi with (L := L); auto. er_cb.
  - (* Abs *)
    pose proof (er_DefEq_lc (Eq_Abs L P psi psi0 A1 b1 A2 b2 c d)) as [X Y]. simpl in X, Y.
    apply Conv_Abs with (L := L); auto. er_cb.
  - (* App *)
    pose proof (er_DefEq_lc (Eq_App P psi b1 psi0 a1 b2 a2 d c)) as [X Y]. simpl in X, Y.
    apply Conv_App; auto.
  - (* PiFst *)
    simpl in H. apply Conv_Pi_inv in H. tauto.
  - (* PiSnd *)
    pose proof (er_DefEq_lc d) as [X Y]. simpl in X, Y.
    pose proof (er_DefEq_lc d0) as [X1 Y1].
    simpl in H. apply Conv_Pi_inv in H. destruct H as [_ [HA [L HL]]].
    apply er_lc_inv_Pi in X. apply er_lc_inv_Pi in Y.
    rewrite !er_open.
    apply (@er_conv_open L); try tauto.
  - (* WSigma *)
    pose proof (er_DefEq_lc (Eq_WSigma L P psi psi0 A1 B1 A2 B2 d d0)) as [X Y]. simpl in X, Y.
    apply Conv_WSigma with (L := L); auto. er_cb.
  - (* WSigmaFst *)
    simpl in H. apply Conv_WSigma_inv in H. tauto.
  - (* WSigmaSnd *)
    pose proof (er_DefEq_lc d) as [X Y]. simpl in X, Y.
    pose proof (er_lc (Grade_lc g) psi) as X1.
    simpl in H. apply Conv_WSigma_inv in H. destruct H as [_ [HA [L HL]]].
    apply er_lc_inv_WSigma in X. apply er_lc_inv_WSigma in Y.
    rewrite !er_open.
    apply (@er_conv_open L); try tauto. apply Conv_refl; auto.
  - (* WPair *)
    pose proof (er_DefEq_lc (Eq_WPair P psi a1 psi0 b1 a2 b2 c d)) as [X Y]. simpl in X, Y.
    apply Conv_WPair; auto.
  - (* LetPair *)
    pose proof (er_DefEq_lc (Eq_LetPair L P psi psi0 a1 b1 a2 b2 d d0)) as [X Y]. simpl in X, Y.
    apply Conv_LetPair with (L := L); auto. er_cb.
  - (* SSigma *)
    pose proof (er_DefEq_lc (Eq_SSigma L P psi psi0 A1 B1 A2 B2 d d0)) as [X Y]. simpl in X, Y.
    apply Conv_SSigma with (L := L); auto. er_cb.
  - (* SSigmaFst *)
    simpl in H. apply Conv_SSigma_inv in H. tauto.
  - (* SSigmaSnd *)
    pose proof (er_DefEq_lc d) as [X Y]. simpl in X, Y.
    pose proof (er_DefEq_lc d0) as [X1 Y1].
    simpl in H. apply Conv_SSigma_inv in H. destruct H as [_ [HA [L HL]]].
    apply er_lc_inv_SSigma in X. apply er_lc_inv_SSigma in Y.
    rewrite !er_open.
    apply (@er_conv_open L); try tauto.
  - (* SPair *)
    pose proof (er_DefEq_lc (Eq_SPair P psi a1 psi0 b1 a2 b2 c d)) as [X Y]. simpl in X, Y.
    apply Conv_SPair; auto.
  - (* Proj1 *) apply Conv_Proj1; auto.
  - (* Proj2 *) apply Conv_Proj2; auto.
  - (* Sum *)
    pose proof (er_DefEq_lc (Eq_Sum P psi A1 A2 A1' A2' d d0)) as [X Y]. simpl in X, Y.
    apply Conv_Sum; auto.
  - (* SumFst *)
    simpl in H. apply Conv_Sum_inv in H. tauto.
  - (* SumSnd *)
    simpl in H. apply Conv_Sum_inv in H. tauto.
  - apply Conv_Inj1; auto.
  - apply Conv_Inj2; auto.
  - (* Case *)
    pose proof (er_DefEq_lc (Eq_Case P psi psi0 a b1 b2 a' b1' b2' d d0 d1 i)) as [X Y]. simpl in X, Y.
    apply Conv_Case; auto.
  - apply Conv_refl. constructor.
  - apply Conv_refl. constructor.
  - (* SubstIrrel *)
    pick fresh x for L.
    assert (Hx : x `notin` L) by fsetdec.
    destruct (DefEq_Grade (d x Hx)) as [G1 G2].
    pose proof (@er_fresh nil x psi P phi _ G1 n) as F1.
    pose proof (@er_fresh nil x psi P phi _ G2 n) as F2.
    rewrite er_open_var in F1, F2.
    rewrite !er_open.
    rewrite (open_indep (er phi b1) F1 (er phi a1) (a_Var_f x)).
    rewrite (open_indep (er phi b2) F2 (er phi a2) (a_Var_f x)).
    rewrite <- !er_open_var. apply H; auto.
  - (* CDefEq_Leq *)
    rewrite !er_sel_true by auto. auto.
  - (* CDefEq_Nleq *)
    rewrite !er_sel_false by auto. apply Conv_refl. constructor.
Qed.

(** ------------------------------------------------------------------ *)
(** * Exported lemmas *)

Lemma er_DefEq_Conv : forall P psi a b, DefEq P psi a b -> Conv (er psi a) (er psi b).
Proof. exact (proj1 er_main). Qed.

Lemma DefEq_hcls : forall P psi a b, DefEq P psi a b ->
  hcls a <> 0 -> hcls b <> 0 -> hcls a = hcls b.
Proof.
  intros P psi a b H Ha Hb.
  apply er_DefEq_Conv in H.
  rewrite <- (er_hcls psi a), <- (er_hcls psi b).
  apply Conv_hcls; auto; rewrite er_hcls; auto.
Qed.

Lemma DefEq_Pi_grade : forall P psi p p' A B A' B',
  DefEq P psi (a_Pi p A B) (a_Pi p' A' B') -> p = p'.
Proof.
  intros. apply er_DefEq_Conv in H. simpl in H. apply Conv_Pi_inv in H. tauto.
Qed.

Lemma DefEq_WSigma_grade : forall P psi p p' A B A' B',
  DefEq P psi (a_WSigma p A B) (a_WSigma p' A' B') -> p = p'.
Proof.
  intros. apply er_DefEq_Conv in H. simpl in H. apply Conv_WSigma_inv in H. tauto.
Qed.

Lemma DefEq_SSigma_grade : forall P psi p p' A B A' B',
  DefEq P psi (a_SSigma p A B) (a_SSigma p' A' B') -> p = p'.
Proof.
  intros. apply er_DefEq_Conv in H. simpl in H. apply Conv_SSigma_inv in H. tauto.
Qed.

(* ======================= TyA ======================= *)


(** Basic properties of the typing judgement. *)

Lemma ta_lc_body : forall L t,
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm t (a_Var_f x))) ->
  forall x, lc_tm (open_tm_wrt_tm t (a_Var_f x)).
Proof.
  intros L t H x. apply (@lc_open_cofinite L t H). constructor.
Qed.
Arguments ta_lc_body : clear implicits.


Lemma ta_uniq_pop : forall (x:atom) (g:grade) (A:tm) (W:context), uniq (x ~ (g, A) ++ W) -> uniq W.
Proof.
  intros x g A W H. exact (@uniq_cons_1 _ x (g,A) W H).
Qed.

Arguments ta_uniq_pop : clear implicits.

Lemma Typing_lc : forall W psi a A, Typing W psi a A -> lc_tm a.
Proof.
  intros W psi a A H. induction H; try solve [first [assumption | constructor; auto]].
  - constructor; auto. apply (ta_lc_body L); auto.
  - constructor.
    + match goal with H : lc_tm (a_Pi _ _ _) |- _ => inversion H; auto end.
    + apply (ta_lc_body L); auto.
  - constructor; auto. apply (ta_lc_body L); auto.
  - constructor; auto.
    apply (ta_lc_body L). intros x Hx. destruct (atom_fresh (L \u {{x}})) as [y Hy]. match goal with H : forall x, _ -> forall y, _ -> lc_tm _ |- _ => apply (H x Hx y Hy) end.
  - constructor; auto. apply (ta_lc_body L); auto.
Qed.

Lemma Typing_uniq : forall W psi a A, Typing W psi a A -> uniq W.
Proof.
  intros W psi a A H. induction H; try assumption.
  destruct (atom_fresh L) as [x Hx].
  exact (ta_uniq_pop _ _ _ _ (H0 x Hx)).
Qed.

(** Every grade at which something is typed is [<= q_C]. *)
Lemma Typing_le_C : forall W psi a A, Typing W psi a A -> psi <= q_C.
Proof.
  intros W psi a A H. induction H; try assumption.
  destruct (atom_fresh L) as [x Hx]. exact (H0 x Hx).
Qed.

Lemma ta_egle_cons : forall (psi:grade) (P:econtext) (x:atom) (g g':grade),
  uniq P -> x `notin` dom P -> (g <= psi -> g' <= psi) ->
  egle_at psi (x ~ g ++ P) (x ~ g' ++ P).
Proof.
  intros psi P x g g' Hu Hx Hg. split.
  - apply uniq_push; assumption.
  - intros y h Hb.
    destruct (@binds_cons_1 _ y x h g P Hb) as [[-> ->] | Hb'].
    + exists g'. split.
      * apply binds_cons_2; reflexivity.
      * exact Hg.
    + exists h. split.
      * apply binds_cons_3; exact Hb'.
      * auto.
Qed.

Lemma ta_labels_meet_Top : forall W, labels (meet_ctx_l q_Top W) = labels W.
Proof.
  induction W as [| [x [g A]] W IH]; simpl; auto.
  rewrite meet_Top_l. f_equal. exact IH.
Qed.

Lemma ta_not_leq : forall psi psi0, psi <= q_C -> q_C < psi0 -> ~ psi0 <= psi.
Proof.
  intros psi psi0 H1 [H2 H3] H4.
  apply H3. apply leq_antisym; [exact H2 |]. eapply leq_trans; eassumption.
Qed.

Lemma ta_CGrade_join : forall P psi psi0 a, Grade P (psi0 * psi) a -> CGrade P psi psi0 a.
Proof.
  intros P psi psi0 a H.
  destruct (leq_dec psi0 psi) as [Hl | Hn].
  - apply CG_Leq; [exact Hl |]. rewrite (join_leq psi0 psi Hl) in H. exact H.
  - apply CG_Nleq.
    + eapply Grade_lc; eassumption.
    + exact Hn.
    + eapply Grade_uniq; eassumption.
Qed.

Lemma ta_lowering : forall (psi psi0:grade), psi0 * psi <= psi -> psi0 <= psi.
Proof.
  intros psi psi0 H. eapply leq_trans; [apply join_le_l | exact H].
Qed.

Lemma ta_Grade_Pi_inv : forall P psi p A B, Grade P psi (a_Pi p A B) -> Grade P psi A.
Proof. intros P psi p A B H. inversion H; assumption. Qed.

Lemma ta_lc_Pi_inv : forall p A B, lc_tm (a_Pi p A B) -> lc_tm A.
Proof. intros p A B H. inversion H; assumption. Qed.

Lemma Typing_Grade : forall W psi a A, Typing W psi a A -> Grade (labels W) psi a.
Proof.
  intros W psi a A H.
  induction H as
    [ W psi s1 s2 U Hle Hax
    | W psi a B A s Ha IHa Hd Hb IHb
    | W psi x A psi0 U Hle Hb Hc
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | L W psi psi0 A b B s Hb IHb HP IHP
    | W psi b psi0 a B A Hb IHb Ha IHa Hle
    | W psi b psi0 a B A Hb IHb Ha IHa Hlt
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | W psi a psi0 b A B s HS IHS Ha IHa Hb IHb Hle
    | W psi a psi0 b A B s HS IHS Ha IHa Hlt Hb IHb
    | L W psi psi0 a c C B A s HC IHC Ha IHa Hc IHc
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | W psi a psi0 b A B s HS IHS Ha IHa Hb IHb Hle
    | W psi psi0 a A B Ha IHa Hle
    | W psi psi0 a B A Ha IHa Hle
    | W psi A B s HA IHA HB IHB
    | W psi a1 A1 A2 s Ha IHa HS IHS
    | W psi a2 A1 A2 s Ha IHa HS IHS
    | L W psi psi0 a b1 b2 B A1 A2 B1 B2 s HB IHB Ha IHa E1 E2 Hb1 IHb1 Hb2 IHb2 Hle
    | W psi s U Hle
    | W psi U Hle ].
  - apply G_Type. exact (uniq_labels U).
  - exact IHa.
  - eapply G_Var; [exact (uniq_labels U) | exact Hle | eapply binds_labels; exact Hb].
  - apply (G_Pi L); [exact IHA |].
    intros x Hx. specialize (IHB x Hx). rewrite labels_cons in IHB. exact IHB.
  - assert (Hu : uniq W) by exact (uniq_meet_ctx_l_inv _ _ (Typing_uniq HP)).
    assert (Hule : psi <= q_C) by (destruct (atom_fresh L) as [x Hx]; exact (Typing_le_C (Hb x Hx))).
    apply (G_Abs (L \u dom W)).
    + intros x Hx.
      assert (HxL : x `notin` L) by fsetdec.
      assert (HxW : x `notin` dom W) by fsetdec.
      specialize (IHb x HxL). rewrite labels_cons in IHb.
      eapply Grade_mono; [exact IHb |].
      apply ta_egle_cons; [exact (uniq_labels Hu) | rewrite dom_labels; exact HxW | apply ta_lowering].
    + destruct (leq_dec q_Top psi) as [Hl | Hn].
      * assert (HC : q_C = q_Top) by exact (leq_antisym (leq_Top q_C) (leq_trans Hl Hule)).
        assert (Hp : psi = q_Top) by exact (leq_antisym (leq_Top psi) Hl).
        apply CG_Leq; [exact Hl |].
        rewrite HC in IHP. rewrite ta_labels_meet_Top in IHP.
        rewrite Hp. exact (ta_Grade_Pi_inv IHP).
      * apply CG_Nleq.
        -- exact (ta_lc_Pi_inv (Typing_lc HP)).
        -- exact Hn.
        -- exact (uniq_labels Hu).
  - apply G_App; [exact IHb |]. apply ta_CGrade_join. exact IHa.
  - apply G_App; [exact IHb |]. apply CG_Nleq.
    + exact (Typing_lc Ha).
    + exact (ta_not_leq (Typing_le_C Hb) Hlt).
    + exact (uniq_labels (Typing_uniq Hb)).
  - apply (G_WSigma L); [exact IHA |].
    intros x Hx. specialize (IHB x Hx). rewrite labels_cons in IHB. exact IHB.
  - apply G_WPair; [| exact IHb]. apply ta_CGrade_join. exact IHa.
  - apply G_WPair; [| exact IHb]. apply CG_Nleq.
    + exact (Typing_lc Ha).
    + exact (ta_not_leq (Typing_le_C Hb) Hlt).
    + exact (uniq_labels (Typing_uniq Hb)).
  - assert (Hu : uniq W) by exact (Typing_uniq Ha).
    apply (G_LetPair (L \u dom W)); [exact IHa |].
    intros x Hx.
    destruct (atom_fresh (L \u dom W \u {{x}})) as [y Hy].
    specialize (IHc x ltac:(fsetdec) y ltac:(fsetdec)). rewrite labels_cons in IHc.
    eapply Grade_mono; [exact IHc |].
    apply ta_egle_cons; [exact (uniq_labels Hu) | rewrite dom_labels; fsetdec | apply ta_lowering].
  - apply (G_SSigma L); [exact IHA |].
    intros x Hx. specialize (IHB x Hx). rewrite labels_cons in IHB. exact IHB.
  - apply G_SPair; [| exact IHb]. apply ta_CGrade_join. exact IHa.
  - apply G_Proj1; assumption.
  - apply G_Proj2; assumption.
  - apply G_Sum; assumption.
  - apply G_Inj1; assumption.
  - apply G_Inj2; assumption.
  - apply G_Case; assumption.
  - apply G_TyUnit. exact (uniq_labels U).
  - apply G_TmUnit. exact (uniq_labels U).
Qed.

Lemma ta_ctx_le_cons' : forall W W' x g A, ctx_le W W' -> x `notin` dom W' ->
  ctx_le (x ~ (g, A) ++ W) (x ~ (g, A) ++ W').
Proof. intros. apply ctx_le_cons; assumption. Qed.

Lemma ta_ctx_le_cons_meet : forall W W' x g A, ctx_le W W' -> x `notin` dom W' ->
  ctx_le (x ~ (g, A) ++ meet_ctx_l q_C W) (x ~ (g, A) ++ meet_ctx_l q_C W').
Proof.
  intros. apply ctx_le_cons; [apply ctx_le_meet_ctx_l; assumption |].
  rewrite dom_meet_ctx_l. assumption.
Qed.

Lemma Typing_mono : forall W psi a A, Typing W psi a A ->
  forall W', ctx_le W W' -> Typing W' psi a A.
Proof.
  intros W psi a A H.
  induction H as
    [ W psi s1 s2 U Hle Hax
    | W psi a B A s Ha IHa Hd Hb IHb
    | W psi x A psi0 U Hle Hb Hc
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | L W psi psi0 A b B s Hb IHb HP IHP
    | W psi b psi0 a B A Hb IHb Ha IHa Hle
    | W psi b psi0 a B A Hb IHb Ha IHa Hlt
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | W psi a psi0 b A B s HS IHS Ha IHa Hb IHb Hle
    | W psi a psi0 b A B s HS IHS Ha IHa Hlt Hb IHb
    | L W psi psi0 a c C B A s HC IHC Ha IHa Hc IHc
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | W psi a psi0 b A B s HS IHS Ha IHa Hb IHb Hle
    | W psi psi0 a A B Ha IHa Hle
    | W psi psi0 a B A Ha IHa Hle
    | W psi A B s HA IHA HB IHB
    | W psi a1 A1 A2 s Ha IHa HS IHS
    | W psi a2 A1 A2 s Ha IHa HS IHS
    | L W psi psi0 a b1 b2 B A1 A2 B1 B2 s HB IHB Ha IHa E1 E2 Hb1 IHb1 Hb2 IHb2 Hle
    | W psi s U Hle
    | W psi U Hle ]; intros W' Hlew.
  - apply T_Type; [exact (proj1 Hlew) | exact Hle | exact Hax].
  - eapply T_Conv; [apply IHa; exact Hlew | | apply IHb; apply ctx_le_meet_ctx_l; exact Hlew].
    eapply DefEq_mono; [exact Hd |].
    apply ctx_le_labels_egle_at. apply ctx_le_meet_ctx_l. exact Hlew.
  - destruct Hlew as [Hu Hb'].
    destruct (Hb' x _ _ Hb) as [g' [Hg Hb2]].
    eapply T_Var; [exact Hu | exact (leq_trans Hg Hle) | exact Hb2 | exact Hc].
  - eapply (T_Pi (L \u dom W')); [apply IHA; exact Hlew | | exact Hr].
    intros x Hx. apply IHB; [fsetdec |]. apply ta_ctx_le_cons'; [exact Hlew | fsetdec].
  - eapply (T_Abs (L \u dom W')).
    + intros x Hx. apply IHb; [fsetdec |]. apply ta_ctx_le_cons'; [exact Hlew | fsetdec].
    + apply IHP. apply ctx_le_meet_ctx_l. exact Hlew.
  - eapply T_App; [apply IHb; exact Hlew | apply IHa; exact Hlew | exact Hle].
  - eapply T_AppIrrel; [apply IHb; exact Hlew | apply IHa; apply ctx_le_meet_ctx_l; exact Hlew | exact Hlt].
  - eapply (T_WSigma (L \u dom W')); [apply IHA; exact Hlew | | exact Hr].
    intros x Hx. apply IHB; [fsetdec |]. apply ta_ctx_le_cons'; [exact Hlew | fsetdec].
  - eapply T_WPair; [apply IHS; apply ctx_le_meet_ctx_l; exact Hlew | apply IHa; exact Hlew | apply IHb; exact Hlew | exact Hle].
  - eapply T_WPairIrrel; [apply IHS; apply ctx_le_meet_ctx_l; exact Hlew | apply IHa; apply ctx_le_meet_ctx_l; exact Hlew | exact Hlt | apply IHb; exact Hlew].
  - eapply (T_LetPair (L \u dom W')).
    + intros x Hx. apply IHC; [fsetdec |]. apply ta_ctx_le_cons_meet; [exact Hlew | fsetdec].
    + apply IHa; exact Hlew.
    + intros x Hx y Hy. apply IHc; [fsetdec | fsetdec |]. apply ta_ctx_le_cons'; [exact Hlew | fsetdec].
  - eapply (T_SSigma (L \u dom W')); [apply IHA; exact Hlew | | exact Hr].
    intros x Hx. apply IHB; [fsetdec |]. apply ta_ctx_le_cons'; [exact Hlew | fsetdec].
  - eapply T_SPair; [apply IHS; apply ctx_le_meet_ctx_l; exact Hlew | apply IHa; exact Hlew | apply IHb; exact Hlew | exact Hle].
  - eapply T_Proj1; [apply IHa; exact Hlew | exact Hle].
  - eapply T_Proj2; [apply IHa; exact Hlew | exact Hle].
  - eapply T_Sum; [apply IHA; exact Hlew | apply IHB; exact Hlew].
  - eapply T_Inj1; [apply IHa; exact Hlew | apply IHS; apply ctx_le_meet_ctx_l; exact Hlew].
  - eapply T_Inj2; [apply IHa; exact Hlew | apply IHS; apply ctx_le_meet_ctx_l; exact Hlew].
  - eapply (T_Case (L \u dom W')).
    + intros z Hz. apply IHB; [fsetdec |]. apply ta_ctx_le_cons_meet; [exact Hlew | fsetdec].
    + apply IHa; exact Hlew.
    + intros x Hx. apply E1. fsetdec.
    + intros x Hx. apply E2. fsetdec.
    + apply IHb1; exact Hlew.
    + apply IHb2; exact Hlew.
    + exact Hle.
  - apply T_TmUnit; [exact (proj1 Hlew) | exact Hle].
  - apply T_TyUnit; [exact (proj1 Hlew) | exact Hle].
Qed.

(* ======================= TyB ======================= *)


(** ---- helper lemmas ---- *)

Lemma tb_ctx_le_join_mono : forall W h h', uniq W -> h <= h' ->
  ctx_le (join_ctx_l h' W) (join_ctx_l h W).
Proof.
  intros W h h' Hu Hh. split.
  - apply uniq_join_ctx_l; auto.
  - intros x g A Hb.
    apply binds_join_ctx_l_inv in Hb. destruct Hb as [g0 [-> Hb]].
    exists (g0 * h). split.
    + apply join_mono; [apply leq_refl | auto].
    + apply binds_join_ctx_l; auto.
Qed.

Lemma tb_grade_eq : forall p psi h, psi <= h -> (p * psi) * h = p * h.
Proof.
  intros. rewrite <- join_assoc. rewrite (join_leq _ _ H). reflexivity.
Qed.

Lemma tb_meet_fix : forall W h a A, uniq W ->
  Typing (join_ctx_l q_C (meet_ctx_l q_C W)) q_C a A ->
  Typing (meet_ctx_l q_C (join_ctx_l h W)) q_C a A.
Proof.
  intros W h a A Hu H. eapply Typing_mono; [exact H|].
  apply ctx_le_meet_join; auto.
Qed.

Lemma tb_meet_fix_cons : forall W h x S a A,
  Typing (x ~ (q_C, S) ++ meet_ctx_l q_C W) q_C a A ->
  Typing (join_ctx_l q_C (x ~ (q_C, S) ++ meet_ctx_l q_C W)) q_C a A ->
  Typing (x ~ (q_C, S) ++ meet_ctx_l q_C (join_ctx_l h W)) q_C a A.
Proof.
  intros W h x S a A H0 H1.
  pose proof (Typing_uniq H0) as Hu.
  simpl in Hu. inversion Hu; subst.
  rewrite join_ctx_l_cons, join_idem in H1.
  eapply Typing_mono; [exact H1|].
  apply ctx_le_cons.
  - apply ctx_le_meet_join. apply uniq_meet_ctx_l_inv with (q := q_C); auto.
  - rewrite dom_meet_ctx_l, dom_join_ctx_l. rewrite dom_meet_ctx_l in *. auto.
Qed.

Lemma tb_defeq_fix : forall W h A B,
  uniq W ->
  DefEq (labels (meet_ctx_l q_C W)) q_C A B ->
  DefEq (labels (meet_ctx_l q_C (join_ctx_l h W))) q_C A B.
Proof.
  intros W h A B Hu H.
  eapply DefEq_mono; [exact H|].
  apply egle_at_all_le.
  - apply uniq_labels, uniq_meet_ctx_l, uniq_join_ctx_l; auto.
  - rewrite !dom_labels, !dom_meet_ctx_l, dom_join_ctx_l; auto.
  - intros x g Hb. apply binds_labels_inv in Hb. destruct Hb as [A0 Hb].
    eapply binds_meet_le; eauto.
  - intros x g Hb. apply binds_labels_inv in Hb. destruct Hb as [A0 Hb].
    eapply binds_meet_le; eauto.
Qed.

(** Raising the grade of a typing judgement (joining all context grades with [h]). *)
Lemma Typing_raise : forall W psi a A, Typing W psi a A ->
  forall h, psi <= h -> h <= q_C -> Typing (join_ctx_l h W) h a A.
Proof.
  intros W psi a A H.
  induction H; intros h Hl Hu.
  - (* T_Type *)
    apply T_Type; auto. apply uniq_join_ctx_l; auto.
  - (* T_Conv *)
    pose proof (Typing_uniq H) as HuW.
    eapply T_Conv.
    + apply IHTyping1; auto.
    + apply tb_defeq_fix; eauto.
    + apply tb_meet_fix; auto.
      apply IHTyping2; apply leq_refl.
  - (* T_Var *)
    eapply T_Var with (psi0 := psi0 * h).
    + apply uniq_join_ctx_l; auto.
    + apply join_lub; [eapply leq_trans; eauto | apply leq_refl].
    + apply binds_join_ctx_l; auto.
    + auto.
  - (* T_Pi *)
    eapply T_Pi with (L := L); [apply IHTyping; auto | | eauto].
    intros x Hx. specialize (H1 x Hx h Hl Hu).
    rewrite join_ctx_l_cons, (join_leq _ _ Hl) in H1. exact H1.
  - (* T_Abs *)
    pose proof (Typing_uniq H1) as HuW. apply uniq_meet_ctx_l_inv in HuW.
    eapply T_Abs with (L := L).
    + intros x Hx. specialize (H0 x Hx h Hl Hu).
      rewrite join_ctx_l_cons, (tb_grade_eq _ Hl) in H0. exact H0.
    + apply tb_meet_fix; auto. apply IHTyping; apply leq_refl.
  - (* T_App *)
    pose proof (Typing_uniq H) as HuW.
    eapply T_App; eauto.
    assert (Hq : psi0 * h <= q_C) by (apply join_lub; auto).
    assert (Hp : psi0 * psi <= psi0 * h) by (apply join_mono; [apply leq_refl | auto]).
    specialize (IHTyping2 (psi0 * h) Hp Hq).
    eapply Typing_mono; [exact IHTyping2|].
    apply tb_ctx_le_join_mono; auto. apply join_le_r.
  - (* T_AppIrrel *)
    pose proof (Typing_uniq H) as HuW.
    eapply T_AppIrrel; eauto.
    apply tb_meet_fix; auto. apply IHTyping2; apply leq_refl.
  - (* T_WSigma *)
    eapply T_WSigma with (L := L); [apply IHTyping; auto | | eauto].
    intros x Hx. specialize (H1 x Hx h Hl Hu).
    rewrite join_ctx_l_cons, (join_leq _ _ Hl) in H1. exact H1.
  - (* T_WPair *)
    pose proof (Typing_uniq H0) as HuW.
    eapply T_WPair; eauto.
    + apply tb_meet_fix; auto. apply IHTyping1; apply leq_refl.
    + assert (Hq : psi0 * h <= q_C) by (apply join_lub; auto).
      assert (Hp : psi0 * psi <= psi0 * h) by (apply join_mono; [apply leq_refl | auto]).
      specialize (IHTyping2 (psi0 * h) Hp Hq).
      eapply Typing_mono; [exact IHTyping2|].
      apply tb_ctx_le_join_mono; auto. apply join_le_r.
  - (* T_WPairIrrel *)
    pose proof (Typing_uniq H2) as HuW.
    eapply T_WPairIrrel; eauto.
    + apply tb_meet_fix; auto. apply IHTyping1; apply leq_refl.
    + apply tb_meet_fix; auto. apply IHTyping2; apply leq_refl.
  - (* T_LetPair *)
    pose proof (Typing_uniq H1) as HuW.
    eapply T_LetPair with (L := L).
    + intros x Hx. apply tb_meet_fix_cons; [apply H; auto | apply H0; auto; apply leq_refl].
    + apply IHTyping; auto.
    + intros x Hx y Hy. specialize (H3 x Hx y Hy h Hl Hu).
      rewrite join_ctx_l_cons, (tb_grade_eq _ Hl) in H3. exact H3.
  - (* T_SSigma *)
    eapply T_SSigma with (L := L); [apply IHTyping; auto | | eauto].
    intros x Hx. specialize (H1 x Hx h Hl Hu).
    rewrite join_ctx_l_cons, (join_leq _ _ Hl) in H1. exact H1.
  - (* T_SPair *)
    pose proof (Typing_uniq H0) as HuW.
    eapply T_SPair; eauto.
    + apply tb_meet_fix; auto. apply IHTyping1; apply leq_refl.
    + assert (Hq : psi0 * h <= q_C) by (apply join_lub; auto).
      assert (Hp : psi0 * psi <= psi0 * h) by (apply join_mono; [apply leq_refl | auto]).
      specialize (IHTyping2 (psi0 * h) Hp Hq).
      eapply Typing_mono; [exact IHTyping2|].
      apply tb_ctx_le_join_mono; auto. apply join_le_r.
  - (* T_Proj1 *)
    eapply T_Proj1; eauto. eapply leq_trans; eauto.
  - (* T_Proj2 *)
    eapply T_Proj2; eauto.
  - (* T_Sum *)
    eapply T_Sum; eauto.
  - (* T_Inj1 *)
    pose proof (Typing_uniq H) as HuW.
    eapply T_Inj1; eauto.
    apply tb_meet_fix; auto. apply IHTyping2; apply leq_refl.
  - (* T_Inj2 *)
    pose proof (Typing_uniq H) as HuW.
    eapply T_Inj2; eauto.
    apply tb_meet_fix; auto. apply IHTyping2; apply leq_refl.
  - (* T_Case *)
    eapply T_Case with (L := L); eauto.
    + intros z Hz. apply tb_meet_fix_cons; [apply H; auto | apply H0; auto; apply leq_refl].
    + eapply leq_trans; eauto.
  - (* T_TmUnit *)
    apply T_TmUnit; auto. apply uniq_join_ctx_l; auto.
  - (* T_TyUnit *)
    apply T_TyUnit; auto. apply uniq_join_ctx_l; auto.
Qed.

(** Raising the grade, same context. *)
Lemma Typing_up : forall W psi a A h, Typing W psi a A -> psi <= h -> h <= q_C -> Typing W h a A.
Proof.
  intros W psi a A h H Hl Hu.
  pose proof (Typing_uniq H) as HuW.
  eapply Typing_mono; [eapply Typing_raise; eauto|].
  apply ctx_le_join_ctx_l; auto.
Qed.

(** Typing at [q_C] in the meet-context. *)
Lemma Typing_meet : forall W psi a A, Typing W psi a A -> Typing (meet_ctx_l q_C W) q_C a A.
Proof.
  intros W psi a A H.
  pose proof (Typing_uniq H) as HuW.
  pose proof (Typing_le_C H) as Hc.
  eapply Typing_mono; [eapply Typing_raise; eauto; apply leq_refl|].
  apply ctx_le_meet_of_join; auto.
Qed.

(* ======================= TyC ======================= *)


(** ---------------- helpers (prefix tc_) ---------------- *)

Lemma tc_uniq_subst : forall u x Q g A W,
  uniq (Q ++ x ~ (g, A) ++ W) -> uniq (subst_ctx u x Q ++ W).
Proof.
  intros u x Q g A W H.
  apply uniq_remove_mid in H.
  apply uniq_app_iff in H. destruct H as [H1 [H2 H3]].
  apply uniq_app_iff. split; [|split].
  - apply uniq_subst_ctx; auto.
  - auto.
  - unfold disjoint in *. rewrite dom_subst_ctx. auto.
Qed.

Lemma tc_binds_fv : forall y g A W, binds y (g, A) W -> fv_tm A [<=] fv_ctx W.
Proof.
  induction W as [|[z [g' B]] W IH]; intros H.
  - inversion H.
  - simpl. apply binds_cons_iff in H. destruct H as [[E1 E2]|H].
    + inversion E2; subst. fsetdec.
    + apply IH in H. fsetdec.
Qed.

Lemma tc_join_eq : forall g psi : grade, g <= psi -> g * psi = psi.
Proof.
  intros. apply leq_antisym.
  - apply join_lub; auto. apply leq_refl.
  - apply join_le_r.
Qed.

Lemma tc_H1up : forall g psi psi' W u A,
  g <= q_C -> psi <= psi' -> psi' <= q_C ->
  Typing W (g * psi) u A -> Typing W (g * psi') u A.
Proof.
  intros. eapply Typing_up; eauto.
  - apply join_mono; auto. apply leq_refl.
  - apply join_lub; auto.
Qed.

Lemma tc_ctx_le_weak : forall u x Q g A W,
  uniq (Q ++ x ~ (g, A) ++ W) -> ctx_le W (subst_ctx u x Q ++ W).
Proof.
  intros. split.
  - eapply tc_uniq_subst; eauto.
  - intros y g' A' Hb. exists g'. split; [apply leq_refl|].
    apply binds_app_3; auto.
Qed.

Definition tc_stmt (x : tmvar) (u : tm) (Gamma : context) (psi : grade) (c C : tm) : Prop :=
  forall Q g A W, Gamma = Q ++ x ~ (g, A) ++ W ->
  (g <= q_C -> Typing W (g * psi) u A) ->
  Typing (meet_ctx_l q_C W) q_C u A ->
  x `notin` fv_tm A -> x `notin` fv_ctx W ->
  Typing (subst_ctx u x Q ++ W) psi (subst_tm u x c) (subst_tm u x C).

Lemma tc_meet : forall x u Q g A W Pre c C,
  tc_stmt x u (Pre ++ meet_ctx_l q_C (Q ++ x ~ (g, A) ++ W)) q_C c C ->
  Typing (meet_ctx_l q_C W) q_C u A ->
  x `notin` fv_tm A -> x `notin` fv_ctx W ->
  Typing (subst_ctx u x Pre ++ meet_ctx_l q_C (subst_ctx u x Q ++ W)) q_C
    (subst_tm u x c) (subst_tm u x C).
Proof.
  intros x u Q g A W Pre c C IH H2 Hx1 Hx2.
  assert (Hr : subst_ctx u x Pre ++ meet_ctx_l q_C (subst_ctx u x Q ++ W)
             = subst_ctx u x (Pre ++ meet_ctx_l q_C Q) ++ meet_ctx_l q_C W).
  { rewrite subst_ctx_app, meet_ctx_l_app, meet_ctx_l_subst_ctx, app_assoc. reflexivity. }
  rewrite Hr.
  apply (IH (Pre ++ meet_ctx_l q_C Q) (q_C + g) A (meet_ctx_l q_C W)).
  - rewrite meet_ctx_l_app, meet_ctx_l_cons, app_assoc. reflexivity.
  - intros _. rewrite join_meet_absorb. exact H2.
  - rewrite meet_ctx_l_meet_ctx_l. exact H2.
  - exact Hx1.
  - rewrite fv_ctx_meet_ctx_l. exact Hx2.
Qed.

Lemma tc_subst_var_ne : forall (u : tm) (x y : tmvar), y <> x -> subst_tm u x (a_Var_f y) = a_Var_f y.
Proof.
  intros. cbn [subst_tm]. destruct (y == x); [congruence|reflexivity].
Qed.

Lemma tc_subst_var_ne' : forall (u : tm) (x y : tmvar), y <> x -> (if y == x then u else a_Var_f y) = a_Var_f y.
Proof.
  intros. destruct (y == x); [congruence|reflexivity].
Qed.

Lemma tc_subst_letpair : forall u (x x0 y : tmvar) B C psi0,
  lc_tm u -> x0 <> x -> y <> x -> y `notin` fv_tm u ->
  subst_tm u x (a_Pi q_Bot (open_tm_wrt_tm B (a_Var_f x0))
        (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x0) psi0 (a_Var_f y)))))
  = a_Pi q_Bot (open_tm_wrt_tm (subst_tm u x B) (a_Var_f x0))
        (close_tm_wrt_tm y (open_tm_wrt_tm (subst_tm u x C) (a_WPair (a_Var_f x0) psi0 (a_Var_f y)))).
Proof.
  intros. cbn [subst_tm].
  rewrite <- (@subst_open_var u x x0 B) by auto.
  rewrite <- (@subst_close u x y _ H2 H1 H).
  rewrite subst_open_distrib by auto.
  cbn [subst_tm].
  rewrite (tc_subst_var_ne' u H0), (tc_subst_var_ne' u H1). reflexivity.
Qed.

Lemma tc_subst_case1 : forall u (x y : tmvar) B B1,
  lc_tm u -> y <> x ->
  open_tm_wrt_tm B1 (a_Var_f y) = open_tm_wrt_tm B (a_Inj1 (a_Var_f y)) ->
  open_tm_wrt_tm (subst_tm u x B1) (a_Var_f y) = open_tm_wrt_tm (subst_tm u x B) (a_Inj1 (a_Var_f y)).
Proof.
  intros u x y B B1 Hu Hy E.
  rewrite (@subst_open_var u x y B1 Hy Hu). rewrite E.
  rewrite subst_open_distrib by auto. cbn [subst_tm]. rewrite (tc_subst_var_ne' u Hy). reflexivity.
Qed.

Lemma tc_subst_case2 : forall u (x y : tmvar) B B1,
  lc_tm u -> y <> x ->
  open_tm_wrt_tm B1 (a_Var_f y) = open_tm_wrt_tm B (a_Inj2 (a_Var_f y)) ->
  open_tm_wrt_tm (subst_tm u x B1) (a_Var_f y) = open_tm_wrt_tm (subst_tm u x B) (a_Inj2 (a_Var_f y)).
Proof.
  intros u x y B B1 Hu Hy E.
  rewrite (@subst_open_var u x y B1 Hy Hu). rewrite E.
  rewrite subst_open_distrib by auto. cbn [subst_tm]. rewrite (tc_subst_var_ne' u Hy). reflexivity.
Qed.

Lemma tc_bndr : forall x u Q g A0 W0 psi h A' B T y,
  lc_tm u -> y <> x ->
  tc_stmt x u (y ~ (h, A') ++ (Q ++ x ~ (g, A0) ++ W0)) psi (open_tm_wrt_tm B (a_Var_f y)) T ->
  (g <= q_C -> Typing W0 (g * psi) u A0) ->
  Typing (meet_ctx_l q_C W0) q_C u A0 ->
  x `notin` fv_tm A0 -> x `notin` fv_ctx W0 ->
  Typing (y ~ (h, subst_tm u x A') ++ (subst_ctx u x Q ++ W0)) psi
         (open_tm_wrt_tm (subst_tm u x B) (a_Var_f y)) (subst_tm u x T).
Proof.
  intros x u Q g A0 W0 psi h A' B T y Hu Hy IH K1 K2 Kx1 Kx2.
  pose proof (IH (y ~ (h, A') ++ Q) g A0 W0 Logic.eq_refl K1 K2 Kx1 Kx2) as R.
  rewrite subst_ctx_cons in R.
  rewrite <- (@subst_open_var u x y B Hy Hu) in R.
  exact R.
Qed.

Lemma tc_bndr2 : forall x u Q g A0 W0 psi h A' B T y,
  lc_tm u -> y <> x ->
  tc_stmt x u (y ~ (h, A') ++ (Q ++ x ~ (g, A0) ++ W0)) psi (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm T (a_Var_f y)) ->
  (g <= q_C -> Typing W0 (g * psi) u A0) ->
  Typing (meet_ctx_l q_C W0) q_C u A0 ->
  x `notin` fv_tm A0 -> x `notin` fv_ctx W0 ->
  Typing (y ~ (h, subst_tm u x A') ++ (subst_ctx u x Q ++ W0)) psi
         (open_tm_wrt_tm (subst_tm u x B) (a_Var_f y)) (open_tm_wrt_tm (subst_tm u x T) (a_Var_f y)).
Proof.
  intros x u Q g A0 W0 psi h A' B T y Hu Hy IH K1 K2 Kx1 Kx2.
  pose proof (IH (y ~ (h, A') ++ Q) g A0 W0 Logic.eq_refl K1 K2 Kx1 Kx2) as R.
  rewrite subst_ctx_cons in R.
  rewrite <- (@subst_open_var u x y B Hy Hu), <- (@subst_open_var u x y T Hy Hu) in R.
  exact R.
Qed.

Arguments tc_bndr : clear implicits.
Arguments tc_bndr2 : clear implicits.

Ltac tcA IH K := refine (IH _ _ _ _ Logic.eq_refl K _ _ _); assumption.

(** ---------------- main induction ---------------- *)

Lemma tc_main : forall x u Gamma psi c C, Typing Gamma psi c C -> lc_tm u ->
  tc_stmt x u Gamma psi c C.
Proof.
  intros x u Gamma psi c C H Hu.
  induction H as
    [ W psi s1 s2 Hun Hle Hax
    | W psi a B A s Ha IHa Hd Hb IHb
    | W psi y A psi0 Hun Hle Hb Hc
    | L W psi psi0 A B s3 s1 s2 Ha IHa Hb IHb Hr
    | L W psi psi0 A b B s Hb IHb Hp IHp
    | W psi b psi0 a B A Hb IHb Ha IHa Hp
    | W psi b psi0 a B A Hb IHb Hm IHm Hlt
    | L W psi psi0 A B s3 s1 s2 Ha IHa Hb IHb Hr
    | W psi a psi0 b A B s Hm IHm Ha IHa Hb IHb Hp
    | W psi a psi0 b A B s Hm IHm Ha IHa Hlt Hb IHb
    | L W psi psi0 a c C B A s Hc IHc Ha IHa Hd IHd
    | L W psi psi0 A B s3 s1 s2 Ha IHa Hb IHb Hr
    | W psi a psi0 b A B s Hm IHm Ha IHa Hb IHb Hp
    | W psi psi0 a A B Ha IHa Hp
    | W psi psi0 a B A Ha IHa Hp
    | W psi A B s Ha IHa Hb IHb
    | W psi a1 A1 A2 s Ha IHa Hm IHm
    | W psi a2 A1 A2 s Ha IHa Hm IHm
    | L W psi psi0 a b1 b2 B A1 A2 B1 B2 s HB IHB Ha IHa E1 E2 Hb1 IHb1 Hb2 IHb2 Hp
    | W psi s Hun Hle
    | W psi Hun Hle ].
  all: intros Q g A0 W0 EQ K1 K2 Kx1 Kx2; subst.
  - (* T_Type *)
    cbn [subst_tm]. apply T_Type; auto. eapply tc_uniq_subst; eauto.
  - (* T_Conv *)
    cbn [subst_tm].
    eapply T_Conv with (A := subst_tm u x A) (s := s).
    + tcA IHa K1.
    + rewrite meet_ctx_l_app, meet_ctx_l_cons, labels_app, labels_cons in Hd.
      pose proof (DefEq_subst _ x Hd (@CG_Leq _ q_C (q_C + g) u (meet_le_l q_C g) (Typing_Grade K2))) as D.
      rewrite meet_ctx_l_app, labels_app, labels_meet_ctx_l_subst. exact D.
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHb K2 Kx1 Kx2).
  - (* T_Var *)
    cbn [subst_tm].
    destruct (y == x) as [Heq|Hneq].
    + subst y.
      pose proof (binds_mid_eq _ _ _ _ _ _ Hb Hun) as E. inversion E; subst.
      pose proof (K1 (leq_trans Hle Hc)) as T. rewrite (tc_join_eq Hle) in T.
      rewrite (@subst_fresh _ u x Kx1).
      eapply Typing_mono; [exact T|]. eapply tc_ctx_le_weak; eauto.
    + eapply T_Var with (psi0 := psi0); auto.
      * eapply tc_uniq_subst; eauto.
      * destruct (binds_app_1 _ _ _ _ _ Hb) as [Hb1|Hb1].
        -- apply binds_app_2. apply binds_subst_ctx. exact Hb1.
        -- destruct (binds_app_1 _ _ _ _ _ Hb1) as [Hb2|Hb2].
           ++ apply binds_one_iff in Hb2. destruct Hb2 as [Hb2 _]. congruence.
           ++ pose proof (@tc_binds_fv _ _ _ _ Hb2) as Hf.
              rewrite (@subst_fresh _ u x); [apply binds_app_3; exact Hb2|].
              intro Hin. apply Kx2. apply Hf. exact Hin.
  - (* T_Pi *)
    cbn [subst_tm].
    eapply T_Pi with (L := L \u {{x}}) (s1 := s1) (s2 := s2); auto.
    + tcA IHa K1.
    + intros y Hy. 
      pose proof (tc_bndr x u Q g A0 W0 psi psi A B _ y Hu ltac:(fsetdec) (IHb y ltac:(fsetdec)) K1 K2 Kx1 Kx2) as R.
      exact R.
  - (* T_Abs *)
    cbn [subst_tm].
    eapply T_Abs with (L := L \u {{x}}) (s := s).
    + intros y Hy.
      pose proof (tc_bndr2 x u Q g A0 W0 psi (psi0 * psi) A b B y Hu ltac:(fsetdec) (IHb y ltac:(fsetdec)) K1 K2 Kx1 Kx2) as R.
      exact R.
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHp K2 Kx1 Kx2).
  - (* T_App *)
    cbn [subst_tm]. rewrite subst_open_distrib by auto.
    pose proof (Typing_le_C Hb) as Hpsi.
    eapply T_App with (A := subst_tm u x A); [|  | exact Hp].
    + tcA IHb K1.
    + tcA IHa (fun Hg => tc_H1up Hg (join_le_r psi0 psi) (join_lub Hp Hpsi) (K1 Hg)).
  - (* T_AppIrrel *)
    cbn [subst_tm]. rewrite subst_open_distrib by auto.
    eapply T_AppIrrel with (A := subst_tm u x A); [| | exact Hlt].
    + tcA IHb K1.
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHm K2 Kx1 Kx2).
  - (* T_WSigma *)
    cbn [subst_tm].
    eapply T_WSigma with (L := L \u {{x}}) (s1 := s1) (s2 := s2); auto.
    + tcA IHa K1.
    + intros y Hy.
      pose proof (tc_bndr x u Q g A0 W0 psi psi A B _ y Hu ltac:(fsetdec) (IHb y ltac:(fsetdec)) K1 K2 Kx1 Kx2) as R.
      exact R.
  - (* T_WPair *)
    cbn [subst_tm].
    pose proof (Typing_le_C Hb) as Hpsi.
    eapply T_WPair with (s := s); [| | | exact Hp].
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHm K2 Kx1 Kx2).
    + tcA IHa (fun Hg => tc_H1up Hg (join_le_r psi0 psi) (join_lub Hp Hpsi) (K1 Hg)).
    + rewrite <- (@subst_open_distrib u x B a Hu). tcA IHb K1.
  - (* T_WPairIrrel *)
    cbn [subst_tm].
    eapply T_WPairIrrel with (s := s); [| | exact Hlt |].
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHm K2 Kx1 Kx2).
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHa K2 Kx1 Kx2).
    + rewrite <- (@subst_open_distrib u x B a Hu). tcA IHb K1.
  - (* T_LetPair *)
    cbn [subst_tm]. rewrite subst_open_distrib by auto.
    eapply T_LetPair with (L := L \u {{x}} \u fv_tm u) (s := s) (A := subst_tm u x A)
      (B := subst_tm u x B).
    + intros z Hz.
      pose proof (@tc_meet x u Q g A0 W0 (z ~ (q_C, a_WSigma psi0 A B)) _ _ (IHc z ltac:(fsetdec)) K2 Kx1 Kx2) as T.
      rewrite <- (@subst_open_var u x z C ltac:(fsetdec) Hu) in T. exact T.
    + tcA IHa K1.
    + intros z Hz y Hy.
      pose proof (tc_bndr x u Q g A0 W0 psi (psi0 * psi) A c _ z Hu ltac:(fsetdec) (IHd z ltac:(fsetdec) y ltac:(fsetdec)) K1 K2 Kx1 Kx2) as T.
      rewrite (@tc_subst_letpair u x z y B C psi0 Hu ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec)) in T.
      exact T.
  - (* T_SSigma *)
    cbn [subst_tm].
    eapply T_SSigma with (L := L \u {{x}}) (s1 := s1) (s2 := s2); auto.
    + tcA IHa K1.
    + intros y Hy.
      pose proof (tc_bndr x u Q g A0 W0 psi psi A B _ y Hu ltac:(fsetdec) (IHb y ltac:(fsetdec)) K1 K2 Kx1 Kx2) as R.
      exact R.
  - (* T_SPair *)
    cbn [subst_tm].
    pose proof (Typing_le_C Hb) as Hpsi.
    eapply T_SPair with (s := s); [| | | exact Hp].
    + exact (@tc_meet x u Q g A0 W0 nil _ _ IHm K2 Kx1 Kx2).
    + tcA IHa (fun Hg => tc_H1up Hg (join_le_r psi0 psi) (join_lub Hp Hpsi) (K1 Hg)).
    + rewrite <- (@subst_open_distrib u x B a Hu). tcA IHb K1.
  - (* T_Proj1 *)
    cbn [subst_tm].
    eapply T_Proj1; [| exact Hp].
    tcA IHa K1.
  - (* T_Proj2 *)
    rewrite subst_open_distrib by auto. cbn [subst_tm].
    eapply T_Proj2; [| exact Hp].
    tcA IHa K1.
  - (* T_Sum *)
    cbn [subst_tm].
    apply T_Sum; [tcA IHa K1 | tcA IHb K1].
  - (* T_Inj1 *)
    cbn [subst_tm].
    eapply T_Inj1 with (s := s); [tcA IHa K1 | exact (@tc_meet x u Q g A0 W0 nil _ _ IHm K2 Kx1 Kx2)].
  - (* T_Inj2 *)
    cbn [subst_tm].
    eapply T_Inj2 with (s := s); [tcA IHa K1 | exact (@tc_meet x u Q g A0 W0 nil _ _ IHm K2 Kx1 Kx2)].
  - (* T_Case *)
    cbn [subst_tm]. rewrite subst_open_distrib by auto.
    eapply T_Case with (L := L \u {{x}}) (s := s) (A1 := subst_tm u x A1) (A2 := subst_tm u x A2)
      (B1 := subst_tm u x B1) (B2 := subst_tm u x B2).
    + intros z Hz.
      pose proof (@tc_meet x u Q g A0 W0 (z ~ (q_C, a_Sum A1 A2)) _ _ (IHB z ltac:(fsetdec)) K2 Kx1 Kx2) as T.
      rewrite <- (@subst_open_var u x z B ltac:(fsetdec) Hu) in T. exact T.
    + tcA IHa K1.
    + intros y Hy. apply tc_subst_case1; [auto|fsetdec|apply E1; fsetdec].
    + intros y Hy. apply tc_subst_case2; [auto|fsetdec|apply E2; fsetdec].
    + tcA IHb1 K1.
    + tcA IHb2 K1.
    + exact Hp.
  - (* T_TmUnit *)
    cbn [subst_tm]. apply T_TmUnit; auto. eapply tc_uniq_subst; eauto.
  - (* T_TyUnit *)
    cbn [subst_tm]. apply T_TyUnit; auto. eapply tc_uniq_subst; eauto.
Qed.

(** Substitution lemma.  [a] is substituted for the variable [x] (of grade [g] and type [A]).
    If [x] is usable ([g <= q_C]), [a] must be typed at grade [g * psi] in [W]; in all cases
    [a] must be typed at [q_C] in the meet-context. *)
Lemma Typing_subst : forall Q x g A W psi c C a,
  Typing (Q ++ x ~ (g, A) ++ W) psi c C ->
  (g <= q_C -> Typing W (g * psi) a A) ->
  Typing (meet_ctx_l q_C W) q_C a A ->
  x `notin` fv_tm A ->
  x `notin` fv_ctx W ->
  Typing (subst_ctx a x Q ++ W) psi (subst_tm a x c) (subst_tm a x C).
Proof.
  intros Q x g A W psi c C a H K1 K2 Kx1 Kx2.
  exact (@tc_main x a _ _ _ _ H (Typing_lc K2) Q g A W Logic.eq_refl K1 K2 Kx1 Kx2).
Qed.

(** Special case: opening a body. *)
Lemma Typing_open : forall x g A W psi c C a,
  Typing (x ~ (g, A) ++ W) psi (open_tm_wrt_tm c (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x)) ->
  (g <= q_C -> Typing W (g * psi) a A) ->
  Typing (meet_ctx_l q_C W) q_C a A ->
  x `notin` fv_tm A -> x `notin` fv_ctx W -> x `notin` fv_tm c -> x `notin` fv_tm C ->
  Typing W psi (open_tm_wrt_tm c a) (open_tm_wrt_tm C a).
Proof.
  intros x g A W psi c C a H K1 K2 Kx1 Kx2 Hc HC.
  pose proof (@Typing_subst nil x g A W psi _ _ a H K1 K2 Kx1 Kx2) as T.
  rewrite <- (@subst_intro x c a Hc), <- (@subst_intro x C a HC) in T.
  exact T.
Qed.

(* ======================= TyD ======================= *)


(** helpers *)
Lemma td_uniq_meet : forall W psi a A, Typing W psi a A -> uniq (labels (meet_ctx_l q_C W)).
Proof.
  intros. apply uniq_labels. apply uniq_meet_ctx_l. eauto using Typing_uniq.
Qed.

Lemma td_ctx_le_cons_weak : forall W x v, uniq W -> x `notin` dom W -> ctx_le W (x ~ v ++ W).
Proof.
  intros W x v Hu Hx. split.
  - simpl_env. apply uniq_cons_3; auto.
  - intros y g A Hb. exists g. split; [apply leq_refl|].
    simpl_env. apply binds_cons_3. auto.
Qed.

Lemma td_weaken_cons : forall W x v psi a A, uniq W -> x `notin` dom W ->
  Typing W psi a A -> Typing (x ~ v ++ W) psi a A.
Proof.
  intros. eapply Typing_mono; eauto. apply td_ctx_le_cons_weak; auto.
Qed.

Lemma td_Type_refl : forall W s, uniq W ->
  DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s) (a_Type s).
Proof.
  intros. apply Eq_Refl. apply G_Type. apply uniq_labels. apply uniq_meet_ctx_l. auto.
Qed.

(** Inversion lemmas (each includes the conversion from the "natural" type to the given one). *)

Lemma Typing_inv_Type : forall W psi s1 T, Typing W psi (a_Type s1) T ->
  exists s2, axiom s1 s2 /\ DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s2) T.
Proof.
  intros W psi s1 T H. remember (a_Type s1) as t eqn:Ht.
  induction H; try discriminate.
  - inversion Ht; subst. exists s2. split; auto. eapply td_Type_refl; eauto using Typing_uniq.
  - destruct (IHTyping1 Ht) as [s2 [Ha Hd]]. exists s2. split; auto.
    eapply Eq_Trans; eauto.
Qed.

Lemma Typing_inv_TyUnit : forall W psi T, Typing W psi a_TyUnit T ->
  exists s, DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s) T.
Proof.
  intros W psi T H. remember a_TyUnit as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [s2 Hd]. exists s2. eapply Eq_Trans; eauto.
  - exists s. eapply td_Type_refl; auto.
Qed.

Lemma Typing_inv_TmUnit : forall W psi T, Typing W psi a_TmUnit T ->
  DefEq (labels (meet_ctx_l q_C W)) q_C a_TyUnit T.
Proof.
  intros W psi T H. remember a_TmUnit as t eqn:Ht.
  induction H; try discriminate.
  - eapply Eq_Trans; [apply IHTyping1; auto | eauto].
  - apply Eq_Refl. apply G_TyUnit. apply uniq_labels. apply uniq_meet_ctx_l. auto.
Qed.

Lemma Typing_inv_Pi : forall W psi p A B T, Typing W psi (a_Pi p A B) T ->
  exists s1 s2 s3 L,
    Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (psi, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_pi s1 s2 s3 /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s3) T.
Proof.
  intros W psi p A B T H. remember (a_Pi p A B) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [s1 [s2 [s3 [L' [Q1 [Q2 [Q3 Q4]]]]]]].
    exists s1, s2, s3, L'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists s1, s2, s3, L. repeat split; auto.
    eapply td_Type_refl; eauto using Typing_uniq.
Qed.

Lemma Typing_inv_WSigma : forall W psi p A B T, Typing W psi (a_WSigma p A B) T ->
  exists s1 s2 s3 L,
    Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (psi, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_sig s1 s2 s3 /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s3) T.
Proof.
  intros W psi p A B T H. remember (a_WSigma p A B) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [s1 [s2 [s3 [L' [Q1 [Q2 [Q3 Q4]]]]]]].
    exists s1, s2, s3, L'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists s1, s2, s3, L. repeat split; auto.
    eapply td_Type_refl; eauto using Typing_uniq.
Qed.

Lemma Typing_inv_SSigma : forall W psi p A B T, Typing W psi (a_SSigma p A B) T ->
  exists s1 s2 s3 L,
    Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (psi, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_sig s1 s2 s3 /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s3) T.
Proof.
  intros W psi p A B T H. remember (a_SSigma p A B) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [s1 [s2 [s3 [L' [Q1 [Q2 [Q3 Q4]]]]]]].
    exists s1, s2, s3, L'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists s1, s2, s3, L. repeat split; auto.
    eapply td_Type_refl; eauto using Typing_uniq.
Qed.

Lemma Typing_inv_Sum : forall W psi A B T, Typing W psi (a_Sum A B) T ->
  exists s, Typing W psi A (a_Type s) /\ Typing W psi B (a_Type s) /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Type s) T.
Proof.
  intros W psi A B T H. remember (a_Sum A B) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [s' [Q1 [Q2 Q3]]].
    exists s'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists s. repeat split; auto.
    eapply td_Type_refl; eauto using Typing_uniq.
Qed.

Lemma Typing_inv_Abs : forall W psi p A b T, Typing W psi (a_Abs p A b) T ->
  exists B s L,
    (forall x, x `notin` L ->
       Typing (x ~ (p * psi, A) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    Typing (meet_ctx_l q_C W) q_C (a_Pi p A B) (a_Type s) /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Pi p A B) T.
Proof.
  intros W psi p A b T H. remember (a_Abs p A b) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [B' [s' [L' [Q1 [Q2 Q3]]]]].
    exists B', s', L'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists B, s, L. repeat split; auto.
    apply Eq_Refl. eapply Typing_Grade; eauto.
Qed.

Lemma Typing_inv_WPair : forall W psi a p b T, Typing W psi (a_WPair a p b) T ->
  exists A B s,
    Typing (meet_ctx_l q_C W) q_C (a_WSigma p A B) (a_Type s) /\
    ((p <= q_C /\ Typing W (p * psi) a A) \/ (q_C < p /\ Typing (meet_ctx_l q_C W) q_C a A)) /\
    Typing W psi b (open_tm_wrt_tm B a) /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_WSigma p A B) T.
Proof.
  intros W psi a p b T H. remember (a_WPair a p b) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [A' [B' [s' [Q1 [Q2 [Q3 Q4]]]]]].
    exists A', B', s'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists A, B, s. split; [auto|]. split; [left; auto|]. split; [auto|].
    apply Eq_Refl. eapply Typing_Grade; eauto.
  - inversion Ht; subst. exists A, B, s. split; [auto|]. split; [right; auto|]. split; [auto|].
    apply Eq_Refl. eapply Typing_Grade; eauto.
Qed.

Lemma Typing_inv_SPair : forall W psi a p b T, Typing W psi (a_SPair a p b) T ->
  exists A B s,
    Typing (meet_ctx_l q_C W) q_C (a_SSigma p A B) (a_Type s) /\
    p <= q_C /\ Typing W (p * psi) a A /\
    Typing W psi b (open_tm_wrt_tm B a) /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_SSigma p A B) T.
Proof.
  intros W psi a p b T H. remember (a_SPair a p b) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [A' [B' [s' [Q1 [Q2 [Q3 [Q4 Q5]]]]]]].
    exists A', B', s'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists A, B, s. repeat split; auto.
    apply Eq_Refl. eapply Typing_Grade; eauto.
Qed.

Lemma Typing_inv_Inj1 : forall W psi a T, Typing W psi (a_Inj1 a) T ->
  exists A1 A2 s,
    Typing W psi a A1 /\ Typing (meet_ctx_l q_C W) q_C (a_Sum A1 A2) (a_Type s) /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Sum A1 A2) T.
Proof.
  intros W psi a T H. remember (a_Inj1 a) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [A1 [A2 [s' [Q1 [Q2 Q3]]]]].
    exists A1, A2, s'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists A1, A2, s. repeat split; auto.
    apply Eq_Refl. eapply Typing_Grade; eauto.
Qed.

Lemma Typing_inv_Inj2 : forall W psi a T, Typing W psi (a_Inj2 a) T ->
  exists A1 A2 s,
    Typing W psi a A2 /\ Typing (meet_ctx_l q_C W) q_C (a_Sum A1 A2) (a_Type s) /\
    DefEq (labels (meet_ctx_l q_C W)) q_C (a_Sum A1 A2) T.
Proof.
  intros W psi a T H. remember (a_Inj2 a) as t eqn:Ht.
  induction H; try discriminate.
  - destruct (IHTyping1 Ht) as [A1 [A2 [s' [Q1 [Q2 Q3]]]]].
    exists A1, A2, s'. repeat split; auto. eapply Eq_Trans; eauto.
  - inversion Ht; subst. exists A1, A2, s. repeat split; auto.
    apply Eq_Refl. eapply Typing_Grade; eauto.
Qed.

(** Types of variables in a well-formed context are types. *)
Lemma Ctx_uniq : forall W, Ctx W -> uniq W.
Proof.
  intros W H. induction H.
  - constructor.
  - simpl_env. apply uniq_cons_3; auto.
Qed.

Lemma Ctx_binds : forall W x g A, Ctx W -> binds x (g, A) W ->
  exists s, Typing (meet_ctx_l q_C W) q_C A (a_Type s).
Proof.
  intros W x g A H. revert x g A. induction H; intros y g B Hb.
  - inversion Hb.
  - assert (HuW : uniq W) by (apply Ctx_uniq; auto).
    assert (Hxm : x `notin` dom (meet_ctx_l q_C W)) by (rewrite dom_meet_ctx_l; auto).
    assert (Hum : uniq (meet_ctx_l q_C W)) by (apply uniq_meet_ctx_l; auto).
    rewrite meet_ctx_l_cons.
    simpl_env in Hb. apply binds_cons_1 in Hb. destruct Hb as [[E1 E2] | Hb].
    + inversion E2; subst. exists s. apply td_weaken_cons; auto.
    + destruct (IHCtx _ _ _ Hb) as [s' Hs'].
      exists s'. apply td_weaken_cons; auto.
Qed.

(** Regularity. *)
Lemma td_meet_Type : forall W s2, uniq W ->
  exists s, Typing (meet_ctx_l q_C W) q_C (a_Type s2) (a_Type s).
Proof.
  intros. destruct (sort_regularity s2) as [s Hs]. exists s.
  apply T_Type; auto using uniq_meet_ctx_l, leq_refl.
Qed.

(** opening a body typed in the extended meet-context with a term typed at [q_C] *)
Lemma td_open_meet : forall W x A c s a,
  Typing (x ~ (q_C, A) ++ meet_ctx_l q_C W) q_C (open_tm_wrt_tm c (a_Var_f x)) (a_Type s) ->
  Typing (meet_ctx_l q_C W) q_C a A ->
  x `notin` fv_tm A -> x `notin` fv_ctx W -> x `notin` fv_tm c ->
  Typing (meet_ctx_l q_C W) q_C (open_tm_wrt_tm c a) (a_Type s).
Proof.
  intros W x A c s a H Ha H1 H2 H3.
  assert (Hq : q_C * q_C = q_C) by apply join_idem.
  eapply (@Typing_open x q_C A (meet_ctx_l q_C W) q_C c (a_Type s) a); try eassumption.
  - intros _. rewrite Hq. auto.
  - rewrite meet_ctx_l_meet_ctx_l. auto.
  - rewrite fv_ctx_meet_ctx_l. auto.
  - simpl. fsetdec.
Qed.

Lemma Typing_regular : forall W psi a A, Typing W psi a A -> Ctx W ->
  exists s, Typing (meet_ctx_l q_C W) q_C A (a_Type s).
Proof.
  intros W psi a A H. induction H; intros HC.
  - apply td_meet_Type. eauto using Typing_uniq.
  - eauto.
  - eapply Ctx_binds; eauto.
  - apply td_meet_Type. eauto using Typing_uniq.
  - eauto.
  - destruct (IHTyping1 HC) as [s0 Hs0].
    destruct (Typing_inv_Pi Hs0) as [s1 [s2 [s3 [L [Q1 [Q2 [Q3 Q4]]]]]]].
    pick fresh x for (L \u fv_tm A \u fv_tm B \u fv_ctx W).
    exists s2. eapply td_open_meet with (x := x); eauto using Typing_meet.
  - destruct (IHTyping1 HC) as [s0 Hs0].
    destruct (Typing_inv_Pi Hs0) as [s1 [s2 [s3 [L [Q1 [Q2 [Q3 Q4]]]]]]].
    pick fresh x for (L \u fv_tm A \u fv_tm B \u fv_ctx W).
    exists s2. eapply td_open_meet with (x := x); eauto using Typing_meet.
  - apply td_meet_Type. eauto using Typing_uniq.
  - eauto.
  - eauto.
  - pick fresh x for (L \u fv_tm (a_WSigma psi0 A B) \u fv_tm C \u fv_ctx W).
    exists s. eapply td_open_meet with (x := x); eauto using Typing_meet.
  - apply td_meet_Type. eauto using Typing_uniq.
  - eauto.
  - destruct (IHTyping HC) as [s0 Hs0].
    destruct (Typing_inv_SSigma Hs0) as [s1 [s2 [s3 [L [Q1 [Q2 [Q3 Q4]]]]]]].
    eauto.
  - destruct (IHTyping HC) as [s0 Hs0].
    destruct (Typing_inv_SSigma Hs0) as [s1 [s2 [s3 [L [Q1 [Q2 [Q3 Q4]]]]]]].
    pick fresh x for (L \u fv_tm A \u fv_tm B \u fv_ctx W).
    exists s2.
    assert (Hp : Typing (meet_ctx_l q_C W) q_C (a_Proj1 psi0 a) A).
    { eapply T_Proj1; [eapply Typing_meet; eauto | exact H0]. }
    eapply td_open_meet with (x := x); eauto.
  - apply td_meet_Type. eauto using Typing_uniq.
  - eauto.
  - eauto.
  - pick fresh x for (L \u fv_tm (a_Sum A1 A2) \u fv_tm B \u fv_ctx W).
    exists s. eapply td_open_meet with (x := x); eauto using Typing_meet.
  - apply td_meet_Type. eauto using Typing_uniq.
  - exists star. apply T_TmUnit; [apply uniq_meet_ctx_l; eauto using Typing_uniq | apply leq_refl].
Qed.

(* ======================= Final ======================= *)


Lemma fi_hcls_neq : forall P psi a b, DefEq P psi a b ->
  hcls a <> 0 -> hcls b <> 0 -> hcls a <> hcls b -> False.
Proof.
  intros P psi a b H H0 H1 H2. apply H2. exact (DefEq_hcls H H0 H1).
Qed.

Ltac fi_disc H :=
  exfalso; refine (fi_hcls_neq H _ _ _); simpl; let E := fresh "E" in intro E; discriminate E.

(** Canonical forms in the empty context *)
Lemma canon_Pi : forall psi v p A B, Typing nil psi v (a_Pi p A B) -> Value v ->
  exists A' b, v = a_Abs p A' b.
Proof.
  intros psi v p A B H HV.
  destruct HV as [v HVT | | q A0 a0 l1 l2 | a0 q b0 l1 l2 | a0 q b0 l1 l2 | a0 l1 | a0 l1].
  - destruct HVT.
    + destruct (Typing_inv_Type H) as [s2 [_ E]]. fi_disc E.
    + destruct (Typing_inv_TyUnit H) as [s E]. fi_disc E.
    + destruct (Typing_inv_Pi H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_WSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_SSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_Sum H) as (s&_&_&E). fi_disc E.
  - pose proof (Typing_inv_TmUnit H) as E. fi_disc E.
  - destruct (Typing_inv_Abs H) as (B' & s & L & _ & _ & E).
    apply DefEq_Pi_grade in E. subst. eauto.
  - destruct (Typing_inv_WPair H) as (A' & B' & s & _ & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_SPair H) as (A' & B' & s & _ & _ & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_Inj1 H) as (A1 & A2 & s & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_Inj2 H) as (A1 & A2 & s & _ & _ & E). fi_disc E.
Qed.

Lemma canon_Sum : forall psi v A1 A2, Typing nil psi v (a_Sum A1 A2) -> Value v ->
  (exists a, v = a_Inj1 a) \/ (exists a, v = a_Inj2 a).
Proof.
  intros psi v A1 A2 H HV.
  destruct HV as [v HVT | | q A0 a0 l1 l2 | a0 q b0 l1 l2 | a0 q b0 l1 l2 | a0 l1 | a0 l1].
  - destruct HVT.
    + destruct (Typing_inv_Type H) as [s2 [_ E]]. fi_disc E.
    + destruct (Typing_inv_TyUnit H) as [s E]. fi_disc E.
    + destruct (Typing_inv_Pi H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_WSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_SSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_Sum H) as (s&_&_&E). fi_disc E.
  - pose proof (Typing_inv_TmUnit H) as E. fi_disc E.
  - destruct (Typing_inv_Abs H) as (B' & s & L & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_WPair H) as (A' & B' & s & _ & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_SPair H) as (A' & B' & s & _ & _ & _ & _ & E). fi_disc E.
  - left; eauto.
  - right; eauto.
Qed.

Lemma canon_WSigma : forall psi v p A B, Typing nil psi v (a_WSigma p A B) -> Value v ->
  exists a1 a2, v = a_WPair a1 p a2.
Proof.
  intros psi v p A B H HV.
  destruct HV as [v HVT | | q A0 a0 l1 l2 | a0 q b0 l1 l2 | a0 q b0 l1 l2 | a0 l1 | a0 l1].
  - destruct HVT.
    + destruct (Typing_inv_Type H) as [s2 [_ E]]. fi_disc E.
    + destruct (Typing_inv_TyUnit H) as [s E]. fi_disc E.
    + destruct (Typing_inv_Pi H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_WSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_SSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_Sum H) as (s&_&_&E). fi_disc E.
  - pose proof (Typing_inv_TmUnit H) as E. fi_disc E.
  - destruct (Typing_inv_Abs H) as (B' & s & L & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_WPair H) as (A' & B' & s & _ & _ & _ & E).
    apply DefEq_WSigma_grade in E. subst. eauto.
  - destruct (Typing_inv_SPair H) as (A' & B' & s & _ & _ & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_Inj1 H) as (A1 & A2 & s & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_Inj2 H) as (A1 & A2 & s & _ & _ & E). fi_disc E.
Qed.

Lemma canon_SSigma : forall psi v p A B, Typing nil psi v (a_SSigma p A B) -> Value v ->
  exists a1 a2, v = a_SPair a1 p a2.
Proof.
  intros psi v p A B H HV.
  destruct HV as [v HVT | | q A0 a0 l1 l2 | a0 q b0 l1 l2 | a0 q b0 l1 l2 | a0 l1 | a0 l1].
  - destruct HVT.
    + destruct (Typing_inv_Type H) as [s2 [_ E]]. fi_disc E.
    + destruct (Typing_inv_TyUnit H) as [s E]. fi_disc E.
    + destruct (Typing_inv_Pi H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_WSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_SSigma H) as (s1&s2&s3&L&_&_&_&E). fi_disc E.
    + destruct (Typing_inv_Sum H) as (s&_&_&E). fi_disc E.
  - pose proof (Typing_inv_TmUnit H) as E. fi_disc E.
  - destruct (Typing_inv_Abs H) as (B' & s & L & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_WPair H) as (A' & B' & s & _ & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_SPair H) as (A' & B' & s & _ & _ & _ & _ & E).
    apply DefEq_SSigma_grade in E. subst. eauto.
  - destruct (Typing_inv_Inj1 H) as (A1 & A2 & s & _ & _ & E). fi_disc E.
  - destruct (Typing_inv_Inj2 H) as (A1 & A2 & s & _ & _ & E). fi_disc E.
Qed.


(** ------------------------------------------------------------------ *)
(** Helpers for preservation *)

Lemma fi_step_eq : forall W psi a a' A,
  Typing W psi a A -> Typing W psi a' A -> Step a a' ->
  DefEq (labels (meet_ctx_l q_C W)) q_C a a'.
Proof.
  intros W psi a a' A H H' St.
  apply Eq_Beta; [ | exact St | ].
  - exact (Typing_Grade (Typing_meet H)).
  - exact (Typing_Grade (Typing_meet H')).
Qed.

Lemma fi_open_defeq : forall W T C s L a a',
  (forall z, z `notin` L ->
     Typing (z ~ (q_C, T) ++ meet_ctx_l q_C W) q_C (open_tm_wrt_tm C (a_Var_f z)) (a_Type s)) ->
  DefEq (labels (meet_ctx_l q_C W)) q_C a' a ->
  DefEq (labels (meet_ctx_l q_C W)) q_C (open_tm_wrt_tm C a') (open_tm_wrt_tm C a).
Proof.
  intros W T C s L a a' HC Hd.
  refine (DefEq_open_congr (L:=L) C _ _ Hd).
  - exact (Grade_uniq (proj1 (DefEq_Grade Hd))).
  - intros z Hz. exact (Typing_Grade (HC z Hz)).
Qed.

Lemma fi_open_typing : forall W T C s L a,
  (forall z, z `notin` L ->
     Typing (z ~ (q_C, T) ++ meet_ctx_l q_C W) q_C (open_tm_wrt_tm C (a_Var_f z)) (a_Type s)) ->
  Typing (meet_ctx_l q_C W) q_C a T ->
  Typing (meet_ctx_l q_C W) q_C (open_tm_wrt_tm C a) (a_Type s).
Proof.
  intros W T C s L a HC Ha.
  pick fresh x for (L \u fv_tm T \u fv_ctx W \u fv_tm C).
  refine (Typing_open (x:=x) (g:=q_C) (A:=T) (W:=meet_ctx_l q_C W) (psi:=q_C) (a:=a)
    C (a_Type s) _ _ _ _ _ _ _).
  - exact (HC x ltac:(fsetdec)).
  - intros _. rewrite join_idem. exact Ha.
  - exact (Typing_meet Ha).
  - fsetdec.
  - rewrite fv_ctx_meet_ctx_l. fsetdec.
  - fsetdec.
  - simpl. fsetdec.
Qed.

Lemma fi_beta : forall W psi p A B A' body arg s,
  Typing W psi (a_Abs p A' body) (a_Pi p A B) ->
  Typing (meet_ctx_l q_C W) q_C arg A ->
  (p <= q_C -> Typing W (p * psi) arg A) ->
  Typing (meet_ctx_l q_C W) q_C (open_tm_wrt_tm B arg) (a_Type s) ->
  Typing W psi (open_tm_wrt_tm body arg) (open_tm_wrt_tm B arg).
Proof.
  intros W psi p A B A' body arg s Hab Harg Hrel Hreg.
  destruct (Typing_inv_Abs Hab) as (B' & s' & L & Hbody & HPi' & Heq).
  destruct (Typing_inv_Pi HPi') as (s1 & s2 & s3 & L' & HA' & _ & _ & _).
  assert (Heq1 : DefEq (labels (meet_ctx_l q_C W)) q_C A A').
  { apply Eq_Sym. eapply Eq_PiFst. exact Heq. }
  assert (HargA' : Typing (meet_ctx_l q_C W) q_C arg A').
  { eapply T_Conv with (A := A) (s := s1); [exact Harg | | ].
    - rewrite meet_ctx_l_meet_ctx_l. exact Heq1.
    - rewrite meet_ctx_l_meet_ctx_l. exact HA'. }
  assert (HrelA' : p <= q_C -> Typing W (p * psi) arg A').
  { intros Hp. eapply T_Conv with (A := A) (s := s1); [apply Hrel; exact Hp | exact Heq1 | exact HA']. }
  pick fresh x for (L \u fv_tm A' \u fv_ctx W \u fv_tm body \u fv_tm B').
  assert (Hop : Typing W psi (open_tm_wrt_tm body arg) (open_tm_wrt_tm B' arg)).
  { apply (Typing_open (x:=x) (g:=p*psi) (A:=A')).
    - apply Hbody. fsetdec.
    - intros Hg. rewrite <- join_assoc, join_idem. apply HrelA'.
      eapply leq_trans; [apply join_le_l | exact Hg].
    - exact HargA'.
    - fsetdec.
    - fsetdec.
    - fsetdec.
    - fsetdec. }
  eapply T_Conv with (A := open_tm_wrt_tm B' arg) (s := s); [exact Hop | | exact Hreg].
  eapply Eq_PiSnd; [exact Heq | apply Eq_Refl; eapply Typing_Grade; exact Harg].
Qed.

Lemma fi_open_inj1 : forall B1 B a x, x `notin` fv_tm B1 -> x `notin` fv_tm B -> lc_tm a ->
  open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B (a_Inj1 (a_Var_f x)) ->
  open_tm_wrt_tm B1 a = open_tm_wrt_tm B (a_Inj1 a).
Proof.
  intros B1 B a x H1 H2 Hlc E.
  rewrite (subst_intro B1 a H1). rewrite E.
  rewrite subst_open_distrib by auto.
  rewrite (subst_fresh B a H2).
  change (subst_tm a x (a_Inj1 (a_Var_f x))) with (a_Inj1 (subst_tm a x (a_Var_f x))).
  rewrite subst_var_same. reflexivity.
Qed.

Lemma fi_open_inj2 : forall B1 B a x, x `notin` fv_tm B1 -> x `notin` fv_tm B -> lc_tm a ->
  open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B (a_Inj2 (a_Var_f x)) ->
  open_tm_wrt_tm B1 a = open_tm_wrt_tm B (a_Inj2 a).
Proof.
  intros B1 B a x H1 H2 Hlc E.
  rewrite (subst_intro B1 a H1). rewrite E.
  rewrite subst_open_distrib by auto.
  rewrite (subst_fresh B a H2).
  change (subst_tm a x (a_Inj2 (a_Var_f x))) with (a_Inj2 (subst_tm a x (a_Var_f x))).
  rewrite subst_var_same. reflexivity.
Qed.

Lemma fi_subst_wpair1 : forall a x y psi0, y <> x ->
  subst_tm a x (a_WPair (a_Var_f x) psi0 (a_Var_f y)) = a_WPair a psi0 (a_Var_f y).
Proof.
  intros a x y psi0 Hne. simpl.
  destruct (x == x) as [_ | N]; [ | congruence].
  destruct (y == x) as [E | _]; [congruence | reflexivity].
Qed.

Lemma fi_subst_wpair2 : forall a1 a2 y psi0, y `notin` fv_tm a1 ->
  subst_tm a2 y (a_WPair a1 psi0 (a_Var_f y)) = a_WPair a1 psi0 a2.
Proof.
  intros a1 a2 y psi0 Hy.
  change (subst_tm a2 y (a_WPair a1 psi0 (a_Var_f y))) with (a_WPair (subst_tm a2 y a1) psi0 (subst_tm a2 y (a_Var_f y))).
  rewrite subst_var_same, (subst_fresh a1 a2 Hy). reflexivity.
Qed.


Lemma fi_proj2_beta : forall W psi psi0 a1 a2 A B s,
  Ctx W ->
  Typing W psi (a_SPair a1 psi0 a2) (a_SSigma psi0 A B) ->
  Typing (meet_ctx_l q_C W) q_C
    (open_tm_wrt_tm B (a_Proj1 psi0 (a_SPair a1 psi0 a2))) (a_Type s) ->
  Typing W psi a2 (open_tm_wrt_tm B (a_Proj1 psi0 (a_SPair a1 psi0 a2))).
Proof.
  intros W psi psi0 a1 a2 A B s HCtx H Hreg.
  destruct (Typing_inv_SPair H) as (A1 & B1 & s1 & Hsig1 & Hp & Ha1 & Ha2 & Heq).
  destruct (Typing_regular H HCtx) as [s0 Hsig].
  destruct (Typing_inv_SSigma Hsig) as (t1 & t2 & t3 & L & _ & HB & _ & _).
  assert (Ga1 : Grade (labels (meet_ctx_l q_C W)) q_C a1) by exact (Typing_Grade (Typing_meet Ha1)).
  assert (Ga2 : Grade (labels (meet_ctx_l q_C W)) q_C a2) by exact (Typing_Grade (Typing_meet Ha2)).
  assert (Hl1 : lc_tm a1) by (eapply Typing_lc; exact Ha1).
  assert (Hl2 : lc_tm a2) by (eapply Typing_lc; exact Ha2).
  assert (Hd1 : DefEq (labels (meet_ctx_l q_C W)) q_C (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B a1)).
  { eapply Eq_SSigmaSnd; [exact Heq | apply Eq_Refl; exact Ga1]. }
  assert (Hd2 : DefEq (labels (meet_ctx_l q_C W)) q_C (a_Proj1 psi0 (a_SPair a1 psi0 a2)) a1).
  { apply Eq_Beta.
    - apply G_Proj1; [apply G_SPair; [apply CG_Leq; assumption | assumption] | assumption].
    - apply S_Proj1Beta; assumption.
    - assumption. }
  assert (Hd3 : DefEq (labels (meet_ctx_l q_C W)) q_C (open_tm_wrt_tm B a1)
                  (open_tm_wrt_tm B (a_Proj1 psi0 (a_SPair a1 psi0 a2)))).
  { eapply fi_open_defeq; [exact HB | apply Eq_Sym; exact Hd2]. }
  eapply T_Conv with (A := open_tm_wrt_tm B1 a1) (s := s); [exact Ha2 | | exact Hreg].
  eapply Eq_Trans; [exact Hd1 | exact Hd3].
Qed.

Ltac fi_fs H := clear -H; fsetdec.

Lemma fi_letpair_beta : forall L W psi psi0 a1 a2 c C B A s,
  Ctx W ->
  (forall x, x `notin` L ->
     Typing (x ~ (q_C, a_WSigma psi0 A B) ++ meet_ctx_l q_C W) q_C (open_tm_wrt_tm C (a_Var_f x)) (a_Type s)) ->
  Typing W psi (a_WPair a1 psi0 a2) (a_WSigma psi0 A B) ->
  (forall x, x `notin` L -> forall y, y `notin` L \u {{x}} ->
     Typing (x ~ (q_join psi0 psi, A) ++ W) psi (open_tm_wrt_tm c (a_Var_f x))
       (a_Pi q_Bot (open_tm_wrt_tm B (a_Var_f x))
          (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y)))))) ->
  Typing W psi (a_App (open_tm_wrt_tm c a1) q_Bot a2) (open_tm_wrt_tm C (a_WPair a1 psi0 a2)).
Proof.
  intros L W psi psi0 a1 a2 c C B A s HCtx HC Hp H3.
  destruct (Typing_regular Hp HCtx) as [s0 Hsig].
  destruct (Typing_inv_WSigma Hsig) as (t1 & t2 & t3 & L' & HA & HB & _ & _).
  destruct (Typing_inv_WPair Hp) as (A' & B' & s' & Hsig' & Hdisj & Ha2 & Heq).
  assert (HeqA : DefEq (labels (meet_ctx_l q_C W)) q_C A' A) by (eapply Eq_WSigmaFst; exact Heq).
  assert (Ha1 : (psi0 <= q_C -> Typing W (psi0 * psi) a1 A) /\ Typing (meet_ctx_l q_C W) q_C a1 A).
  { destruct Hdisj as [[Hq Ha1'] | [Hq Ha1']].
    - assert (Hc : Typing W (psi0 * psi) a1 A)
        by (eapply T_Conv; [exact Ha1' | exact HeqA | exact HA]).
      split; [intros _; exact Hc | exact (Typing_meet Hc)].
    - split.
      + intros Hq'. exfalso. apply (proj2 Hq). apply leq_antisym; [exact (proj1 Hq) | exact Hq'].
      + eapply T_Conv; [exact Ha1' | | ].
        * rewrite meet_ctx_l_meet_ctx_l. exact HeqA.
        * rewrite meet_ctx_l_meet_ctx_l. exact HA. }
  pose proof (Typing_lc Hp) as Hlc.
  assert (Hl1 : lc_tm a1) by (inversion Hlc; assumption).
  assert (Hl2 : lc_tm a2) by (inversion Hlc; assumption).
  pick fresh x for (L \u L' \u fv_tm A \u fv_ctx W \u fv_tm c \u fv_tm B \u fv_tm C \u fv_tm a1 \u fv_tm a2).
  pick fresh y for (L \u {{x}} \u fv_tm c \u fv_tm B \u fv_tm C \u fv_tm a1 \u fv_tm a2).
  assert (H3xy := H3 x ltac:(fi_fs Fr) y ltac:(fi_fs Fr0)).
  assert (HxB : x `notin` fv_tm B) by fi_fs Fr.
  assert (HxC : x `notin` fv_tm C) by fi_fs Fr.
  assert (Hxc : x `notin` fv_tm c) by fi_fs Fr.
  assert (HyC : y `notin` fv_tm C) by fi_fs Fr0.
  assert (Hya1 : y `notin` fv_tm a1) by fi_fs Fr0.
  assert (Hyx : y <> x) by fi_fs Fr0.
  assert (Hc1 : Typing W psi (open_tm_wrt_tm c a1)
                  (a_Pi q_Bot (open_tm_wrt_tm B a1)
                     (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair a1 psi0 (a_Var_f y)))))).
  { assert (E1 : subst_tm a1 x (open_tm_wrt_tm c (a_Var_f x)) = open_tm_wrt_tm c a1)
      by (symmetry; apply subst_intro; exact Hxc).
    assert (E2 : subst_tm a1 x (a_Pi q_Bot (open_tm_wrt_tm B (a_Var_f x))
                    (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y)))))
                = a_Pi q_Bot (open_tm_wrt_tm B a1)
                    (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair a1 psi0 (a_Var_f y))))).
    { change (subst_tm a1 x (a_Pi q_Bot (open_tm_wrt_tm B (a_Var_f x))
                    (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y))))))
        with (a_Pi q_Bot (subst_tm a1 x (open_tm_wrt_tm B (a_Var_f x)))
                    (subst_tm a1 x (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y)))))).
      rewrite <- (subst_intro B a1 HxB).
      rewrite <- (subst_close (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y))) Hya1 Hyx Hl1).
      rewrite (subst_open_distrib x C (a_WPair (a_Var_f x) psi0 (a_Var_f y)) Hl1).
      rewrite (subst_fresh C a1 HxC).
      rewrite (fi_subst_wpair1 a1 psi0 Hyx).
      reflexivity. }
    rewrite <- E1, <- E2.
    refine (Typing_subst nil H3xy _ _ _ _).
    - intros Hg. rewrite <- join_assoc, join_idem. apply (proj1 Ha1).
      eapply leq_trans; [apply join_le_l | exact Hg].
    - exact (proj2 Ha1).
    - fi_fs Fr.
    - fi_fs Fr. }
  assert (Ha2' : Typing W (q_Bot * psi) a2 (open_tm_wrt_tm B a1)).
  { rewrite join_Bot_l.
    eapply T_Conv with (A := open_tm_wrt_tm B' a1) (s := t2); [exact Ha2 | | ].
    - eapply Eq_WSigmaSnd; [exact Heq | exact (Typing_Grade (proj2 Ha1))].
    - eapply fi_open_typing; [exact HB | exact (proj2 Ha1)]. }
  assert (Happ : Typing W psi (a_App (open_tm_wrt_tm c a1) q_Bot a2)
                   (open_tm_wrt_tm (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair a1 psi0 (a_Var_f y)))) a2))
    by (eapply T_App; [exact Hc1 | exact Ha2' | exact (Bot_leq q_C)]).
  assert (Ety : open_tm_wrt_tm (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair a1 psi0 (a_Var_f y)))) a2
                = open_tm_wrt_tm C (a_WPair a1 psi0 a2)).
  { rewrite open_close_subst.
    - rewrite (subst_open_distrib y C (a_WPair a1 psi0 (a_Var_f y)) Hl2).
      rewrite (subst_fresh C a2 HyC).
      rewrite (fi_subst_wpair2 a1 a2 psi0 Hya1).
      reflexivity.
    - assert (HlcC : lc_tm (open_tm_wrt_tm C (a_Var_f x))) by (eapply Typing_lc; apply HC; fi_fs Fr).
      apply (lc_open_one C HxC HlcC).
      apply lc_a_WPair; [exact Hl1 | apply lc_a_Var_f]. }
  rewrite Ety in Happ. exact Happ.
Qed.


Lemma fi_case1 : forall L W psi psi0 a0 b1 B A1 A2 B1,
  Ctx W ->
  Typing W psi (a_Inj1 a0) (a_Sum A1 A2) ->
  (forall x, x `notin` L ->
     open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B (a_Inj1 (a_Var_f x))) ->
  Typing W psi b1 (a_Pi psi0 A1 B1) ->
  psi0 <= psi ->
  Typing W psi (a_App b1 psi0 a0) (open_tm_wrt_tm B (a_Inj1 a0)).
Proof.
  intros L W psi psi0 a0 b1 B A1 A2 B1 HCtx H2 E1 H5 l.
  destruct (Typing_inv_Inj1 H2) as (A1' & A2' & s' & Ha0 & Hs' & Heq).
  destruct (Typing_regular H2 HCtx) as [s0 Hsum].
  destruct (Typing_inv_Sum Hsum) as (s2 & HA1 & HA2 & _).
  assert (Ha0' : Typing W psi a0 A1)
    by (eapply T_Conv; [exact Ha0 | eapply Eq_SumFst; exact Heq | exact HA1]).
  pose proof (Typing_lc Ha0) as Hlc0.
  pick fresh x for (L \u fv_tm B1 \u fv_tm B).
  assert (Eq1 : open_tm_wrt_tm B1 a0 = open_tm_wrt_tm B (a_Inj1 a0)).
  { refine (fi_open_inj1 (x:=x) B1 B _ _ Hlc0 _); [fi_fs Fr | fi_fs Fr | apply E1; fi_fs Fr]. }
  assert (Happ : Typing W psi (a_App b1 psi0 a0) (open_tm_wrt_tm B1 a0)).
  { eapply T_App; [exact H5 | rewrite (join_leq psi0 psi l); exact Ha0' | ].
    eapply leq_trans; [exact l | eapply Typing_le_C; exact H2]. }
  rewrite Eq1 in Happ. exact Happ.
Qed.

Lemma fi_case2 : forall L W psi psi0 a0 b2 B A1 A2 B2,
  Ctx W ->
  Typing W psi (a_Inj2 a0) (a_Sum A1 A2) ->
  (forall x, x `notin` L ->
     open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm B (a_Inj2 (a_Var_f x))) ->
  Typing W psi b2 (a_Pi psi0 A2 B2) ->
  psi0 <= psi ->
  Typing W psi (a_App b2 psi0 a0) (open_tm_wrt_tm B (a_Inj2 a0)).
Proof.
  intros L W psi psi0 a0 b2 B A1 A2 B2 HCtx H2 E1 H5 l.
  destruct (Typing_inv_Inj2 H2) as (A1' & A2' & s' & Ha0 & Hs' & Heq).
  destruct (Typing_regular H2 HCtx) as [s0 Hsum].
  destruct (Typing_inv_Sum Hsum) as (s2 & HA1 & HA2 & _).
  assert (Ha0' : Typing W psi a0 A2)
    by (eapply T_Conv; [exact Ha0 | eapply Eq_SumSnd; exact Heq | exact HA2]).
  pose proof (Typing_lc Ha0) as Hlc0.
  pick fresh x for (L \u fv_tm B2 \u fv_tm B).
  assert (Eq1 : open_tm_wrt_tm B2 a0 = open_tm_wrt_tm B (a_Inj2 a0)).
  { refine (fi_open_inj2 (x:=x) B2 B _ _ Hlc0 _); [fi_fs Fr | fi_fs Fr | apply E1; fi_fs Fr]. }
  assert (Happ : Typing W psi (a_App b2 psi0 a0) (open_tm_wrt_tm B2 a0)).
  { eapply T_App; [exact H5 | rewrite (join_leq psi0 psi l); exact Ha0' | ].
    eapply leq_trans; [exact l | eapply Typing_le_C; exact H2]. }
  rewrite Eq1 in Happ. exact Happ.
Qed.

Theorem Typing_preservation :
  forall W psi a A, Typing W psi a A -> Ctx W ->
  forall b, Step a b -> Typing W psi b A.
Proof.
  intros W0 psi0' a0 A0 HT. induction HT as
 [ W psi s1 s2 u l ax
 | W psi a B A s H IH Hd H2 IH2
 | W psi x A psi0 u l bnd l2
 | L W psi psi0 A B s3 s1 s2 H1 IH1 H2 IH2 r
 | L W psi psi0 A b B s H1 IH1 H2 IH2
 | W psi b psi0 a B A H1 IH1 H2 IH2 l
 | W psi b psi0 a B A H1 IH1 H2 IH2 l
 | L W psi psi0 A B s3 s1 s2 H1 IH1 H2 IH2 r
 | W psi a psi0 b A B s H1 IH1 H2 IH2 H3 IH3 l
 | W psi a psi0 b A B s H1 IH1 H2 IH2 l H3 IH3
 | L W psi psi0 a c C B A s H1 IH1 H2 IH2 H3 IH3
 | L W psi psi0 A B s3 s1 s2 H1 IH1 H2 IH2 r
 | W psi a psi0 b A B s H1 IH1 H2 IH2 H3 IH3 l
 | W psi psi0 a A B H IH l
 | W psi psi0 a B A H IH l
 | W psi A B s H1 IH1 H2 IH2
 | W psi a1 A1 A2 s H1 IH1 H2 IH2
 | W psi a2 A1 A2 s H1 IH1 H2 IH2
 | L W psi psi0 a b1 b2 B A1 A2 B1 B2 s H1 IH1 H2 IH2 E1 E2 H5 IH5 H6 IH6 l
 | W psi s u l
 | W psi u l ]
  ; intros HCtx b0 St.
  - inversion St.
  - eapply T_Conv with (A := A) (s := s); [apply IH; assumption | exact Hd | exact H2].
  - inversion St.
  - inversion St.
  - inversion St.
  - (* T_App *)
    assert (Horig : Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a))
      by (eapply T_App; [exact H1 | exact H2 | exact l]).
    inversion St; subst.
    + eapply T_App; [eapply IH1; eauto | exact H2 | exact l].
    + destruct (Typing_regular Horig HCtx) as [s0 Hreg].
      eapply fi_beta; [exact H1 | exact (Typing_meet H2) | intros _; exact H2 | exact Hreg].
  - (* T_AppIrrel *)
    assert (Horig : Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a))
      by (eapply T_AppIrrel; [exact H1 | exact H2 | exact l]).
    inversion St; subst.
    + eapply T_AppIrrel; [eapply IH1; eauto | exact H2 | exact l].
    + destruct (Typing_regular Horig HCtx) as [s0 Hreg].
      eapply fi_beta; [exact H1 | exact H2 | | exact Hreg].
      intros Hp. exfalso. apply (proj2 l). apply leq_antisym; [exact (proj1 l) | exact Hp].
  - inversion St.
  - inversion St.
  - inversion St.
  - (* T_LetPair *)
    inversion St; subst.
    + match goal with Hs0 : Step _ _ |- _ => rename Hs0 into HS end.
        assert (Ha' := IH2 HCtx _ HS);
        eapply T_Conv with (s := s);
        [ eapply T_LetPair; [exact H1 | exact Ha' | exact H3]
        | eapply fi_open_defeq; [exact H1 | apply Eq_Sym; eapply fi_step_eq; [exact H2 | exact Ha' | exact HS]]
        | eapply fi_open_typing; [exact H1 | exact (Typing_meet H2)] ].
    + eapply fi_letpair_beta; [exact HCtx | exact H1 | exact H2 | exact H3].
  - inversion St.
  - inversion St.
  - (* T_Proj1 *)
    assert (Horig : Typing W psi (a_Proj1 psi0 a) A) by (eapply T_Proj1; [exact H | exact l]).
    inversion St; subst.
    + eapply T_Proj1; [eapply IH; eauto | exact l].
    + destruct (Typing_inv_SPair H) as (A1 & B1 & s1 & Hsig & Hp & Ha1 & Ha2 & Heq).
      rewrite (join_leq psi0 psi l) in Ha1.
      destruct (Typing_regular Horig HCtx) as [s0 Hreg].
      eapply T_Conv with (A := A1) (s := s0); [exact Ha1 | eapply Eq_SSigmaFst; exact Heq | exact Hreg].
  - (* T_Proj2 *)
    assert (Horig : Typing W psi (a_Proj2 psi0 a) (open_tm_wrt_tm B (a_Proj1 psi0 a)))
      by (eapply T_Proj2; [exact H | exact l]).
    inversion St; subst.
    + match goal with Hs0 : Step _ _ |- _ => rename Hs0 into HS end.
        assert (Ha' := IH HCtx _ HS);
        destruct (Typing_regular H HCtx) as [s0 Hsig];
        destruct (Typing_inv_SSigma Hsig) as (t1 & t2 & t3 & L & _ & HB & _ & _);
        destruct (Typing_regular Horig HCtx) as [s1 Hreg];
        eapply T_Conv with (s := s1);
        [ eapply T_Proj2; [exact Ha' | exact l]
        | eapply fi_open_defeq; [exact HB | apply Eq_Proj1; [apply Eq_Sym; eapply fi_step_eq; [exact H | exact Ha' | exact HS] | exact l]]
        | exact Hreg ].
    + destruct (Typing_regular Horig HCtx) as [s0 Hreg].
      exact (fi_proj2_beta HCtx H Hreg).
  - inversion St.
  - inversion St.
  - inversion St.
  - (* T_Case *)
    inversion St; subst.
    + match goal with Hs0 : Step _ _ |- _ => rename Hs0 into HS end.
        assert (Ha' := IH2 HCtx _ HS);
        eapply T_Conv with (s := s);
        [ eapply T_Case; [exact H1 | exact Ha' | exact E1 | exact E2 | exact H5 | exact H6 | exact l]
        | eapply fi_open_defeq; [exact H1 | apply Eq_Sym; eapply fi_step_eq; [exact H2 | exact Ha' | exact HS]]
        | eapply fi_open_typing; [exact H1 | exact (Typing_meet H2)] ].
    + eapply fi_case1; [exact HCtx | exact H2 | exact E1 | exact H5 | exact l].
    + eapply fi_case2; [exact HCtx | exact H2 | exact E2 | exact H6 | exact l].
  - inversion St.
  - inversion St.
Qed.

Lemma fi_prog : forall W psi a A, Typing W psi a A -> W = nil -> lc_tm a ->
  (exists a', Step a a') \/ Value a.
Proof.
  intros W0 psi0' a0 A0 HT. induction HT as
 [ W psi s1 s2 u l ax
 | W psi a B A s H IH Hd H2 IH2
 | W psi x A psi0 u l bnd l2
 | L W psi psi0 A B s3 s1 s2 H1 IH1 H2 IH2 r
 | L W psi psi0 A b B s H1 IH1 H2 IH2
 | W psi b psi0 a B A H1 IH1 H2 IH2 l
 | W psi b psi0 a B A H1 IH1 H2 IH2 l
 | L W psi psi0 A B s3 s1 s2 H1 IH1 H2 IH2 r
 | W psi a psi0 b A B s H1 IH1 H2 IH2 H3 IH3 l
 | W psi a psi0 b A B s H1 IH1 H2 IH2 l H3 IH3
 | L W psi psi0 a c C B A s H1 IH1 H2 IH2 H3 IH3
 | L W psi psi0 A B s3 s1 s2 H1 IH1 H2 IH2 r
 | W psi a psi0 b A B s H1 IH1 H2 IH2 H3 IH3 l
 | W psi psi0 a A B H IH l
 | W psi psi0 a B A H IH l
 | W psi A B s H1 IH1 H2 IH2
 | W psi a1 A1 A2 s H1 IH1 H2 IH2
 | W psi a2 A1 A2 s H1 IH1 H2 IH2
 | L W psi psi0 a b1 b2 B A1 A2 B1 B2 s H1 IH1 H2 IH2 E1 E2 H5 IH5 H6 IH6 l
 | W psi s u l
 | W psi u l ]
  ; intros HW Hlc; subst.
  - right. apply V_ValueType. constructor.
  - apply IH; auto.
  - exfalso. simpl in bnd. exact bnd.
  - right. apply V_ValueType. apply ValueType_Pi; [inversion Hlc; assumption | assumption].
  - right. apply V_Abs; [inversion Hlc; assumption | assumption].
  - (* App *)
    inversion Hlc; subst.
    destruct (IH1 Logic.eq_refl H3) as [[b' Hs] | Hv].
    + left. exists (a_App b' psi0 a). apply S_AppCong; auto.
    + left. destruct (canon_Pi H1 Hv) as (A' & b' & ->).
      exists (open_tm_wrt_tm b' a). inversion H3; subst.
      apply S_Beta; auto.
  - (* AppIrrel *)
    inversion Hlc; subst.
    destruct (IH1 Logic.eq_refl H3) as [[b' Hs] | Hv].
    + left. exists (a_App b' psi0 a). apply S_AppCong; auto.
    + left. destruct (canon_Pi H1 Hv) as (A' & b' & ->).
      exists (open_tm_wrt_tm b' a). inversion H3; subst.
      apply S_Beta; auto.
  - right. apply V_ValueType. apply ValueType_WSigma; [inversion Hlc; assumption | assumption].
  - right. inversion Hlc; subst. apply V_WPair; auto.
  - right. inversion Hlc; subst. apply V_WPair; auto.
  - (* LetPair *)
    inversion Hlc; subst.
    destruct (IH2 Logic.eq_refl H4) as [[a' Hs] | Hv].
    + left. exists (a_LetPair psi0 a' c). apply S_LetPairCong; auto.
    + left. destruct (canon_WSigma H2 Hv) as (a1 & a2 & ->).
      inversion H4; subst.
      exists (a_App (open_tm_wrt_tm c a1) q_Bot a2).
      apply S_LetPairBeta; auto.
  - right. apply V_ValueType. apply ValueType_SSigma; [inversion Hlc; assumption | assumption].
  - right. inversion Hlc; subst. apply V_SPair; auto.
  - (* Proj1 *)
    assert (Hl : lc_tm a) by (inversion Hlc; assumption).
    destruct (IH Logic.eq_refl Hl) as [[a' Hs] | Hv].
    + left. exists (a_Proj1 psi0 a'). apply S_Proj1Cong; auto.
    + left. destruct (canon_SSigma H Hv) as (a1 & a2 & ->).
      inversion Hl; subst. exists a1. apply S_Proj1Beta; auto.
  - (* Proj2 *)
    assert (Hl : lc_tm a) by (inversion Hlc; assumption).
    destruct (IH Logic.eq_refl Hl) as [[a' Hs] | Hv].
    + left. exists (a_Proj2 psi0 a'). apply S_Proj2Cong; auto.
    + left. destruct (canon_SSigma H Hv) as (a1 & a2 & ->).
      inversion Hl; subst. exists a2. apply S_Proj2Beta; auto.
  - right. apply V_ValueType. inversion Hlc; subst. apply ValueType_Sum; auto.
  - right. inversion Hlc; subst. apply V_Inj1; auto.
  - right. inversion Hlc; subst. apply V_Inj2; auto.
  - (* Case *)
    inversion Hlc; subst.
    destruct (IH2 Logic.eq_refl H4) as [[a' Hs] | Hv].
    + left. exists (a_Case psi0 a' b1 b2). apply S_CaseCong; auto.
    + left. destruct (canon_Sum H2 Hv) as [(a1 & ->) | (a1 & ->)];
        inversion H4; subst.
      * exists (a_App b1 psi0 a1). apply S_Case1Beta; auto.
      * exists (a_App b2 psi0 a1). apply S_Case2Beta; auto.
  - right. apply V_ValueType. constructor.
  - right. apply V_TmUnit.
Qed.

Theorem Typing_progress :
  forall psi a A, Typing nil psi a A -> (exists a', Step a a') \/ Value a.
Proof.
  intros psi a A H. eapply fi_prog; [exact H | reflexivity | eapply Typing_lc; exact H].
Qed.

