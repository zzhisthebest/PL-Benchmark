Require Import Qual.typing.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Open Scope grade_scope.

(** * Auxiliary development for type safety

    Part 1: locally nameless infrastructure, grading and definitional
    equality lemmas, weakening, narrowing, substitution, regularity and
    inversion for typing.  These lead to [Typing_preservation]. *)


(** * Grade lattice facts *)

Lemma q_leq_refl : forall a, a <= a.
Proof. intros. apply leq_join. apply join_idem. Qed.

Lemma q_leq_trans : forall a b c, a <= b -> b <= c -> a <= c.
Proof.
  intros a b c H1 H2. apply join_leq in H1. apply join_leq in H2.
  apply leq_join. rewrite <- H2. rewrite join_assoc. rewrite H1. reflexivity.
Qed.

Lemma q_leq_antisym : forall a b, a <= b -> b <= a -> a = b.
Proof.
  intros a b H1 H2. apply join_leq in H1. apply join_leq in H2.
  rewrite <- H1. rewrite join_comm. rewrite H2. reflexivity.
Qed.

Lemma q_join_upper1 : forall a b, a <= a * b.
Proof. intros. apply leq_join. rewrite join_assoc. rewrite join_idem. auto. Qed.

Lemma q_join_upper2 : forall a b, b <= a * b.
Proof. intros. rewrite join_comm. apply q_join_upper1. Qed.

Lemma q_join_lub : forall a b c, a <= c -> b <= c -> a * b <= c.
Proof.
  intros a b c H1 H2. apply join_leq in H1. apply join_leq in H2.
  apply leq_join. rewrite <- join_assoc. rewrite H2. auto.
Qed.

Lemma q_meet_lower1 : forall a b, a + b <= a.
Proof. intros. apply leq_join. rewrite join_comm. apply absorb_meet. Qed.

Lemma q_meet_lower2 : forall a b, a + b <= b.
Proof. intros. rewrite meet_comm. apply q_meet_lower1. Qed.

Lemma q_meet_glb : forall a b c, c <= a -> c <= b -> c <= a + b.
Proof.
  intros a b c H1 H2. apply meet_leq in H1. apply meet_leq in H2.
  apply leq_meet. rewrite meet_assoc. rewrite H1. auto.
Qed.

Lemma q_Bot_least : forall a, q_Bot <= a.
Proof. intros. apply leq_meet. rewrite meet_comm. apply meet_Bot_r. Qed.

Lemma q_Top_greatest : forall a, a <= q_Top.
Proof. intros. apply leq_join. apply join_Top_r. Qed.

Lemma q_join_leq_eq : forall a b, a <= b -> a * b = b.
Proof. intros. apply join_leq; auto. Qed.

Lemma q_join_mono : forall a b c d, a <= c -> b <= d -> a * b <= c * d.
Proof.
  intros. apply q_join_lub.
  eapply q_leq_trans; eauto using q_join_upper1.
  eapply q_leq_trans; eauto using q_join_upper2.
Qed.

Lemma q_meet_mono : forall a b c d, a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros. apply q_meet_glb.
  eapply q_leq_trans; eauto using q_meet_lower1.
  eapply q_leq_trans; eauto using q_meet_lower2.
Qed.

Lemma q_leq_dec : forall a b, {a <= b} + {~ (a <= b)}.
Proof.
  intros a b. unfold is_true. destruct (q_leb a b); [left|right]; auto.
Qed.

Lemma q_C_nleq : forall q, ~ (q <= q_C) -> q_C <= q.
Proof. intros q H. destruct (order_q_C_dec q) as [h|[h _]]; tauto. Qed.

Lemma q_lt_nleq : forall q, q_C < q -> ~ (q <= q_C).
Proof. intros q [h1 h2] h3. apply h2. apply q_leq_antisym; auto. Qed.

Lemma q_meet_C_leq : forall q, q <= q_C -> q_C + q = q.
Proof. intros. rewrite meet_comm. apply meet_leq; auto. Qed.

Lemma q_meet_C_nleq : forall q, ~ (q <= q_C) -> q_C + q = q_C.
Proof. intros. apply meet_leq. apply q_C_nleq; auto. Qed.

Lemma q_meet_C_idem : forall q, q_C + (q_C + q) = q_C + q.
Proof. intros. rewrite meet_assoc. rewrite meet_idem. auto. Qed.

#[global] Hint Resolve q_leq_refl q_join_upper1 q_join_upper2 q_join_lub q_meet_lower1
  q_meet_lower2 q_meet_glb q_Bot_least q_Top_greatest : grade.

(** * Locally nameless infrastructure *)

Fixpoint fv_tm (t : tm) : atoms :=
  match t with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi _ A B => fv_tm A \u fv_tm B
  | a_Abs _ A b => fv_tm A \u fv_tm b
  | a_App a _ b => fv_tm a \u fv_tm b
  | a_Type _ => {}
  | a_Var_b _ => {}
  | a_Var_f x => {{x}}
  | a_Sum A B => fv_tm A \u fv_tm B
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

Fixpoint subst_tm (u : tm) (y : tmvar) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm u y A) (subst_tm u y B)
  | a_Abs psi A b => a_Abs psi (subst_tm u y A) (subst_tm u y b)
  | a_App a psi b => a_App (subst_tm u y a) psi (subst_tm u y b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => if x == y then u else a_Var_f x
  | a_Sum A B => a_Sum (subst_tm u y A) (subst_tm u y B)
  | a_Inj1 a => a_Inj1 (subst_tm u y a)
  | a_Inj2 a => a_Inj2 (subst_tm u y a)
  | a_Case psi a b1 b2 => a_Case psi (subst_tm u y a) (subst_tm u y b1) (subst_tm u y b2)
  | a_WSigma psi A B => a_WSigma psi (subst_tm u y A) (subst_tm u y B)
  | a_WPair a psi b => a_WPair (subst_tm u y a) psi (subst_tm u y b)
  | a_LetPair psi a b => a_LetPair psi (subst_tm u y a) (subst_tm u y b)
  | a_SSigma psi A B => a_SSigma psi (subst_tm u y A) (subst_tm u y B)
  | a_SPair a psi b => a_SPair (subst_tm u y a) psi (subst_tm u y b)
  | a_Proj1 psi a => a_Proj1 psi (subst_tm u y a)
  | a_Proj2 psi a => a_Proj2 psi (subst_tm u y a)
  end.

Fixpoint deg (k : nat) (t : tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => deg k A /\ deg (S k) B
  | a_Abs _ A b => deg k A /\ deg (S k) b
  | a_App a _ b => deg k a /\ deg k b
  | a_Type _ => True
  | a_Var_b n => (n < k)%nat
  | a_Var_f x => True
  | a_Sum A B => deg k A /\ deg k B
  | a_Inj1 a => deg k a
  | a_Inj2 a => deg k a
  | a_Case _ a b1 b2 => deg k a /\ deg k b1 /\ deg k b2
  | a_WSigma _ A B => deg k A /\ deg (S k) B
  | a_WPair a _ b => deg k a /\ deg k b
  | a_LetPair _ a b => deg k a /\ deg (S k) b
  | a_SSigma _ A B => deg k A /\ deg (S k) B
  | a_SPair a _ b => deg k a /\ deg k b
  | a_Proj1 _ a => deg k a
  | a_Proj2 _ a => deg k a
  end.

Fixpoint size_tm (t : tm) : nat :=
  match t with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_Pi _ A B => S (size_tm A + size_tm B)
  | a_Abs _ A b => S (size_tm A + size_tm b)
  | a_App a _ b => S (size_tm a + size_tm b)
  | a_Type _ => 1
  | a_Var_b n => 1
  | a_Var_f x => 1
  | a_Sum A B => S (size_tm A + size_tm B)
  | a_Inj1 a => S (size_tm a)
  | a_Inj2 a => S (size_tm a)
  | a_Case _ a b1 b2 => S (size_tm a + size_tm b1 + size_tm b2)
  | a_WSigma _ A B => S (size_tm A + size_tm B)
  | a_WPair a _ b => S (size_tm a + size_tm b)
  | a_LetPair _ a b => S (size_tm a + size_tm b)
  | a_SSigma _ A B => S (size_tm A + size_tm B)
  | a_SPair a _ b => S (size_tm a + size_tm b)
  | a_Proj1 _ a => S (size_tm a)
  | a_Proj2 _ a => S (size_tm a)
  end%nat.

Definition fv_ctx (W : context) : atoms :=
  fold_right (fun p s => match p with (x, (g, A)) => fv_tm A \u s end) {} W.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : tm => fv_tm x) in
  let D := gather_atoms_with (fun x : econtext => dom x) in
  let E := gather_atoms_with (fun x : context => dom x) in
  let F := gather_atoms_with (fun x : context => fv_ctx x) in
  constr:(A \u B \u C \u D \u E \u F).

Ltac lnsimp :=
  repeat match goal with
  | [ |- context [lt_eq_lt_dec ?n ?k] ] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl
  | [ H : context [lt_eq_lt_dec ?n ?k] |- _ ] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in H
  | [ |- context [lt_ge_dec ?n ?k] ] => destruct (lt_ge_dec n k); simpl
  | [ |- context [if ?d then _ else _] ] => destruct d; subst; simpl
  end.

Ltac tm_ind t := induction t; simpl in *; intros;
   repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac use_ih := match goal with H : forall _, _ |- _ => solve [eapply H; eauto; try lia; try fsetdec] end.

Lemma open_rec_deg : forall t k u j, deg k t -> (k <= j)%nat -> open_tm_wrt_tm_rec j u t = t.
Proof.
  intros t; tm_ind t; f_equal; auto; try use_ih.
  lnsimp; auto; lia.
Qed.

Lemma deg_mono : forall t k j, deg k t -> (k <= j)%nat -> deg j t.
Proof. intros t; tm_ind t; repeat split; try use_ih; lia. Qed.

Lemma deg_open : forall t k u, deg (S k) t -> deg k u -> deg k (open_tm_wrt_tm_rec k u t).
Proof.
  intros t; tm_ind t; repeat split; eauto using deg_mono; try lia.
  lnsimp; simpl; auto; lia.
Qed.

Lemma deg_open_rev : forall t k u, deg k (open_tm_wrt_tm_rec k u t) -> deg (S k) t.
Proof.
  intros t; tm_ind t; repeat split; eauto; try lia.
  lnsimp; simpl in *; lia.
Qed.

Lemma size_open_var : forall t k x, size_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = size_tm t.
Proof. intros t; tm_ind t; auto; lnsimp; auto. Qed.

Lemma lc_deg : forall t, lc_tm t -> deg 0 t.
Proof.
  intros t H; induction H; simpl; repeat split; auto;
  eapply deg_open_rev; eauto.
  Unshelve. all: exact (fresh nil).
Qed.

Lemma deg_lc_aux : forall n t, (size_tm t < n)%nat -> deg 0 t -> lc_tm t.
Proof.
  induction n; intros t Hs Hd; [lia|].
  destruct t; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try lia; constructor.
  all: try (apply IHn; auto; lia).
  all: intros; apply IHn; [unfold open_tm_wrt_tm; rewrite size_open_var; lia | apply deg_open; simpl; auto].
Qed.

Lemma deg_lc : forall t, deg 0 t -> lc_tm t.
Proof. intros. eapply deg_lc_aux; eauto. Qed.

Lemma subst_fresh : forall t u x, x `notin` fv_tm t -> subst_tm u x t = t.
Proof. intros t; tm_ind t; f_equal; eauto; lnsimp; auto; fsetdec. Qed.

Lemma subst_open_rec : forall t u x v k, deg 0 u ->
  subst_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (subst_tm u x v) (subst_tm u x t).
Proof.
  intros t; tm_ind t; f_equal; eauto; lnsimp; auto.
  rewrite open_rec_deg with (k := 0); auto; lia.
Qed.

Lemma subst_open : forall t u x v, lc_tm u ->
  subst_tm u x (open_tm_wrt_tm t v) = open_tm_wrt_tm (subst_tm u x t) (subst_tm u x v).
Proof. intros. apply subst_open_rec. apply lc_deg; auto. Qed.

Lemma subst_open_var : forall t u x y, lc_tm u -> y <> x ->
  subst_tm u x (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (subst_tm u x t) (a_Var_f y).
Proof. intros. rewrite subst_open; auto. simpl. destruct (y == x); try congruence. Qed.

Lemma subst_intro_rec : forall t u x k, x `notin` fv_tm t ->
  open_tm_wrt_tm_rec k u t = subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t).
Proof.
  intros t; tm_ind t; f_equal; auto; try (match goal with H : forall _, _ |- _ => solve [apply H; fsetdec] end).
  all: lnsimp; auto.
  all: fsetdec.
Qed.

Lemma subst_intro : forall t u x, x `notin` fv_tm t ->
  open_tm_wrt_tm t u = subst_tm u x (open_tm_wrt_tm t (a_Var_f x)).
Proof. intros. apply subst_intro_rec; auto. Qed.

Ltac inst_ih_ku k u := repeat match goal with
  | IH : forall (_:nat) (_:tm), _ |- _ => pose proof (IH k u); pose proof (IH (S k) u); clear IH end.
Ltac inst_ih_ux u x := repeat match goal with
  | IH : forall (_:tm) _, _ |- _ => pose proof (IH u x); clear IH end.

Lemma fv_open_upper : forall t k u, fv_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm u \u fv_tm t.
Proof. intros t; induction t; intros k u; simpl; inst_ih_ku k u; lnsimp; fsetdec. Qed.

Lemma fv_open_lower : forall t k u, fv_tm t [<=] fv_tm (open_tm_wrt_tm_rec k u t).
Proof. intros t; induction t; intros k u; simpl; inst_ih_ku k u; lnsimp; fsetdec. Qed.

Lemma fv_subst_upper : forall t u x, fv_tm (subst_tm u x t) [<=] fv_tm u \u remove x (fv_tm t).
Proof. intros t; induction t; intros u y; simpl; inst_ih_ux u y; lnsimp; fsetdec. Qed.

Lemma fv_subst_lower : forall t u x, remove x (fv_tm t) [<=] fv_tm (subst_tm u x t).
Proof. intros t; induction t; intros u y; simpl; inst_ih_ux u y; lnsimp; fsetdec. Qed.

Lemma deg_subst : forall t k u x, deg k t -> deg 0 u -> deg k (subst_tm u x t).
Proof.
  intros t; tm_ind t; repeat split; eauto; lnsimp; simpl; auto.
  eapply deg_mono; eauto; lia.
Qed.

Lemma lc_subst : forall t u x, lc_tm t -> lc_tm u -> lc_tm (subst_tm u x t).
Proof. intros. apply deg_lc. apply deg_subst; apply lc_deg; auto. Qed.

Lemma lc_open_deg : forall t u, deg 1 t -> lc_tm u -> lc_tm (open_tm_wrt_tm t u).
Proof. intros. apply deg_lc. apply deg_open; auto. apply lc_deg; auto. Qed.

Lemma lc_body_deg : forall t x, lc_tm (open_tm_wrt_tm t (a_Var_f x)) -> deg 1 t.
Proof. intros. eapply deg_open_rev. apply lc_deg. eauto. Qed.

Lemma lc_open_var : forall t x u, lc_tm (open_tm_wrt_tm t (a_Var_f x)) -> lc_tm u -> lc_tm (open_tm_wrt_tm t u).
Proof. intros. apply lc_open_deg; eauto using lc_body_deg. Qed.

Lemma lc_open_all : forall t x, lc_tm (open_tm_wrt_tm t (a_Var_f x)) -> forall y, lc_tm (open_tm_wrt_tm t (a_Var_f y)).
Proof. intros. eapply lc_open_var; eauto. constructor. Qed.

(* closing *)
Lemma open_close_rec : forall t k x u, deg k t ->
  open_tm_wrt_tm_rec k u (close_tm_wrt_tm_rec k x t) = subst_tm u x t.
Proof.
  intros t; tm_ind t; f_equal; auto; try use_ih; lnsimp; auto; try lia. all: congruence.
Qed.

Lemma open_close : forall t x u, lc_tm t ->
  open_tm_wrt_tm (close_tm_wrt_tm x t) u = subst_tm u x t.
Proof. intros. apply open_close_rec. apply lc_deg; auto. Qed.

Lemma fv_close : forall t k x, fv_tm (close_tm_wrt_tm_rec k x t) [<=] remove x (fv_tm t).
Proof.
  intros t; induction t; intros k y; simpl;
  repeat match goal with IH : forall (_:nat) _, _ |- _ => pose proof (IH k y); pose proof (IH (S k) y); clear IH end;
  lnsimp; fsetdec.
Qed.

Lemma deg_close : forall t k x, deg k t -> deg (S k) (close_tm_wrt_tm_rec k x t).
Proof. intros t; tm_ind t; repeat split; try use_ih; lnsimp; simpl; auto; lia. Qed.

Lemma close_fresh : forall t k x, deg k t -> x `notin` fv_tm t -> close_tm_wrt_tm_rec k x t = t.
Proof. intros t; tm_ind t; f_equal; auto; try use_ih; lnsimp; auto; try lia; fsetdec. Qed.

Lemma subst_close : forall t u x y k, x <> y -> y `notin` fv_tm u -> deg 0 u ->
  subst_tm u x (close_tm_wrt_tm_rec k y t) = close_tm_wrt_tm_rec k y (subst_tm u x t).
Proof.
  intros t; tm_ind t; f_equal; auto; try use_ih; lnsimp; auto; try congruence.
  rewrite close_fresh; auto. eapply deg_mono; eauto; lia.
Qed.

Lemma close_open_rec : forall t k x, x `notin` fv_tm t ->
  close_tm_wrt_tm_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) t) = t.
Proof.
  intros t; tm_ind t; f_equal; auto; try use_ih; lnsimp; auto; try lia; try fsetdec.
  f_equal; lia.
Qed.

Lemma lc_close : forall t x, lc_tm t -> deg 1 (close_tm_wrt_tm x t).
Proof. intros. apply deg_close. apply lc_deg; auto. Qed.

Ltac dest_if := match goal with |- context [if ?d then _ else _] => destruct d end.


(** * Contexts *)

Lemma labels_app : forall (F G : context), labels (F ++ G) = labels F ++ labels G.
Proof. intros. unfold labels. simpl_env. auto. Qed.
Lemma labels_one : forall x (g:grade) (A:tm), labels (x ~ (g, A)) = x ~ g.
Proof. intros. reflexivity. Qed.
Lemma labels_nil : labels nil = nil.
Proof. reflexivity. Qed.
Lemma meet_app : forall q (F G : context), meet_ctx_l q (F ++ G) = meet_ctx_l q F ++ meet_ctx_l q G.
Proof. intros. unfold meet_ctx_l. simpl_env. auto. Qed.
Lemma meet_one : forall q x (g:grade) (A:tm), meet_ctx_l q (x ~ (g, A)) = x ~ (q + g, A).
Proof. intros. reflexivity. Qed.
Lemma meet_nil : forall q, meet_ctx_l q nil = nil.
Proof. reflexivity. Qed.
Lemma meet_cons : forall q x (g:grade) (A:tm) (W:context), meet_ctx_l q ((x, (g, A)) :: W) = (x, (q + g, A)) :: meet_ctx_l q W.
Proof. intros. reflexivity. Qed.
Lemma labels_cons : forall x (g:grade) (A:tm) (W:context), labels ((x, (g, A)) :: W) = (x, g) :: labels W.
Proof. intros. reflexivity. Qed.

#[global] Hint Rewrite labels_app labels_one labels_nil meet_app meet_one meet_nil : ctx.

Lemma dom_labels : forall (W:context), dom (labels W) = dom W.
Proof. induction W as [|[x [g A]] W]; simpl; auto. rewrite IHW. auto. Qed.
Lemma dom_meet : forall q (W:context), dom (meet_ctx_l q W) = dom W.
Proof. induction W as [|[x [g A]] W]; simpl; auto. rewrite IHW. auto. Qed.
Lemma fv_ctx_meet : forall q (W:context), fv_ctx (meet_ctx_l q W) = fv_ctx W.
Proof. induction W as [|[x [g A]] W]; simpl; auto. rewrite IHW. auto. Qed.
Lemma fv_ctx_app : forall (F G:context), fv_ctx (F ++ G) [=] fv_ctx F \u fv_ctx G.
Proof. induction F as [|[x [g A]] F]; simpl; intros; try fsetdec. rewrite IHF. fsetdec. Qed.
Lemma fv_ctx_one : forall x g A, fv_ctx (x ~ (g, A)) [=] fv_tm A.
Proof. intros. simpl. fsetdec. Qed.

#[global] Hint Rewrite dom_labels dom_meet fv_ctx_meet : ctx.

Lemma uniq_labels : forall (W:context), uniq W -> uniq (labels W).
Proof. intros. unfold labels. apply uniq_map_2. auto. Qed.
Lemma uniq_labels_inv : forall (W:context), uniq (labels W) -> uniq W.
Proof. intros. unfold labels in H. eapply uniq_map_1; eauto. Qed.
Lemma uniq_meet : forall q (W:context), uniq W -> uniq (meet_ctx_l q W).
Proof. intros. unfold meet_ctx_l. apply uniq_map_2. auto. Qed.
Lemma uniq_meet_inv : forall q (W:context), uniq (meet_ctx_l q W) -> uniq W.
Proof. intros. unfold meet_ctx_l in H. eapply uniq_map_1; eauto. Qed.
#[global] Hint Resolve uniq_labels uniq_meet : core.

Lemma binds_labels : forall x g A (W:context), binds x (g, A) W -> binds x g (labels W).
Proof. intros. unfold labels. eapply binds_map_2 with (f := fun '(u, _) => u) in H. auto. Qed.
Lemma binds_labels_inv : forall x g (W:context), binds x g (labels W) -> exists A, binds x (g, A) W.
Proof.
  intros. unfold labels in H. apply binds_map_3 in H. destruct H as [[g' A] [h1 h2]].
  subst. eauto.
Qed.
Lemma binds_meet : forall q x g A (W:context), binds x (g, A) W -> binds x (q + g, A) (meet_ctx_l q W).
Proof. intros. unfold meet_ctx_l. eapply binds_map_2 with (f := fun '(g, A) => (q + g, A)) in H. auto. Qed.
Lemma binds_meet_inv : forall q x g' A (W:context), binds x (g', A) (meet_ctx_l q W) ->
  exists g, g' = q + g /\ binds x (g, A) W.
Proof.
  intros. unfold meet_ctx_l in H. apply binds_map_3 in H. destruct H as [[g A0] [h1 h2]].
  inversion h1. subst. eauto.
Qed.

Lemma meet_meet_C : forall (W:context), meet_ctx_l q_C (meet_ctx_l q_C W) = meet_ctx_l q_C W.
Proof.
  induction W as [|[x [g A]] W]; simpl; auto. rewrite IHW. rewrite q_meet_C_idem. auto.
Qed.
#[global] Hint Rewrite meet_meet_C : ctx.

Ltac ctx_simpl := autorewrite with ctx in *; simpl_env in *.

(** * Grading *)

Scheme CGrade_mut := Induction for CGrade Sort Prop
  with Grade_mut := Induction for Grade Sort Prop.
Combined Scheme CGrade_Grade_mutind from CGrade_mut, Grade_mut.

Scheme CDefEq_mut := Induction for CDefEq Sort Prop
  with DefEq_mut := Induction for DefEq Sort Prop.
Combined Scheme CDefEq_DefEq_mutind from CDefEq_mut, DefEq_mut.

Lemma Grade_uniq_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a -> uniq P) /\
  (forall P psi a, Grade P psi a -> uniq P).
Proof.
  apply CGrade_Grade_mutind; intros; auto;
  try (pick fresh x; repeat spec x; solve_uniq).
Qed.

Lemma Grade_uniq : forall P psi a, Grade P psi a -> uniq P.
Proof. apply Grade_uniq_mut. Qed.
Lemma CGrade_uniq : forall P psi phi a, CGrade P psi phi a -> uniq P.
Proof. apply Grade_uniq_mut. Qed.

Lemma lc_cofinite : forall (L:atoms) t, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm t (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm t (a_Var_f y)).
Proof. intros. pick fresh x. eapply lc_open_all. eauto. Qed.

Lemma lc_cofinite_deg : forall (L:atoms) t, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm t (a_Var_f x))) ->
  deg 1 t.
Proof. intros. pick fresh x. eapply lc_body_deg. eauto. Qed.

Ltac lc_cof := match goal with
  | [ H : forall x, x `notin` ?L -> lc_tm (open_tm_wrt_tm ?t (a_Var_f x)) |- forall y, lc_tm (open_tm_wrt_tm ?t (a_Var_f y)) ] =>
      apply (lc_cofinite L t H)
  end.

Lemma Grade_lc_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a -> lc_tm a) /\
  (forall P psi a, Grade P psi a -> lc_tm a).
Proof.
  apply CGrade_Grade_mutind; intros; auto; constructor; auto; try (intro; eapply lc_cofinite; eauto).
Qed.

Lemma Grade_lc : forall P psi a, Grade P psi a -> lc_tm a.
Proof. apply Grade_lc_mut. Qed.
Lemma CGrade_lc : forall P psi phi a, CGrade P psi phi a -> lc_tm a.
Proof. apply Grade_lc_mut. Qed.

#[global] Hint Resolve Grade_uniq CGrade_uniq Grade_lc CGrade_lc : core.

Ltac cof_constructor :=
  let L := gather_atoms in
  first [ eapply (G_Pi L) | eapply (G_Abs L) | eapply (G_WSigma L) | eapply (G_LetPair L) | eapply (G_SSigma L)
        | eapply (Eq_Pi L) | eapply (Eq_Abs L) | eapply (Eq_WSigma L) | eapply (Eq_LetPair L) | eapply (Eq_SSigma L) ].
Ltac weaken_binder F E G :=
  intros x Fr; match goal with |- context [x ~ ?g ++ F ++ E ++ G] => rewrite_env ((x ~ g ++ F) ++ E ++ G) end;
  match goal with H : forall x, x `notin` _ -> _ |- _ =>
    eapply H; [auto | simpl_env; reflexivity | simpl_env; solve_uniq] end.

Lemma Grade_weaken_mut :
  (forall P0 phi phi0 a, CGrade P0 phi phi0 a -> forall E F G, P0 = F ++ G -> uniq (F ++ E ++ G) -> CGrade (F ++ E ++ G) phi phi0 a) /\
  (forall P0 psi a, Grade P0 psi a -> forall E F G, P0 = F ++ G -> uniq (F ++ E ++ G) -> Grade (F ++ E ++ G) psi a).
Proof.
  apply CGrade_Grade_mutind; intros; subst;
  first [ cof_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ => weaken_binder F E G
          | _ => eauto
          end
        | solve [econstructor; eauto using binds_weaken] ].
Qed.


Lemma Grade_weaken : forall E F G psi a, Grade (F ++ G) psi a -> uniq (F ++ E ++ G) -> Grade (F ++ E ++ G) psi a.
Proof. intros. eapply Grade_weaken_mut; eauto. Qed.
Lemma CGrade_weaken : forall E F G psi phi a, CGrade (F ++ G) psi phi a -> uniq (F ++ E ++ G) -> CGrade (F ++ E ++ G) psi phi a.
Proof. intros. eapply Grade_weaken_mut; eauto. Qed.
Lemma Grade_weaken_front : forall E G psi a, Grade G psi a -> uniq (E ++ G) -> Grade (E ++ G) psi a.
Proof. intros. eapply Grade_weaken with (F := nil); eauto. Qed.


Definition ctx_sub (phi:grade) (P' P : econtext) :=
  uniq P' /\ forall x g, binds x g P -> g <= phi -> exists g', binds x g' P' /\ g' <= phi.

Lemma ctx_sub_cons : forall phi P' P x g, ctx_sub phi P' P -> x `notin` dom P' ->
  ctx_sub phi (x ~ g ++ P') (x ~ g ++ P).
Proof.
  intros phi P' P x g [h1 h2] Fr. split; auto.
  intros y h B Hle. apply binds_app_1 in B. destruct B as [B|B].
  - apply binds_one_iff in B. destruct B; subst. eexists; split; eauto.
  - destruct (h2 _ _ B Hle) as [g' [B' Le']]. exists g'. auto.
Qed.

Ltac binder_ih :=
  intros ?x ?Fr;
  match goal with H : forall x, x `notin` _ -> _ |- _ => eapply H; eauto end.

Lemma Grade_narrow_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a -> forall P', ctx_sub phi P' P -> CGrade P' phi phi0 a) /\
  (forall P psi a, Grade P psi a -> forall P', ctx_sub psi P' P -> Grade P' psi a).
Proof.
  apply CGrade_Grade_mutind; intros;
  try match goal with H : ctx_sub _ _ _ |- _ => pose proof H as [? ?] end;
  first [ cof_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ => binder_ih; apply ctx_sub_cons; auto
          | _ => eauto
          end
        | solve [econstructor; eauto]
        | idtac ].
match goal with H : forall _ _, binds _ _ _ -> _ -> _, B : binds _ _ _, I : _ <= _ |- _ => destruct (H _ _ B I) as [? [? ?]]; eapply G_Var; eauto end.
Qed.

Lemma Grade_narrow : forall P psi a P', Grade P psi a -> ctx_sub psi P' P -> Grade P' psi a.
Proof. intros. eapply Grade_narrow_mut; eauto. Qed.
Lemma CGrade_narrow : forall P psi phi a P', CGrade P psi phi a -> ctx_sub psi P' P -> CGrade P' psi phi a.
Proof. intros. eapply Grade_narrow_mut; eauto. Qed.

Lemma Grade_subst_mut :
  (forall P0 phi phi0 b, CGrade P0 phi phi0 b -> forall F x g P a, P0 = F ++ x ~ g ++ P -> CGrade P phi g a ->
     CGrade (F ++ P) phi phi0 (subst_tm a x b)) /\
  (forall P0 phi b, Grade P0 phi b -> forall F x g P a, P0 = F ++ x ~ g ++ P -> CGrade P phi g a ->
     Grade (F ++ P) phi (subst_tm a x b)).
Proof.
  apply CGrade_Grade_mutind; intros; subst; simpl;
  try match goal with H : CGrade _ _ _ ?a |- _ => assert (lc_tm a) by eauto end;
  first [ cof_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ =>
              intros y Fr; rewrite <- subst_open_var; auto;
              match goal with |- context [y ~ ?h ++ ?F ++ ?P] => rewrite_env ((y ~ h ++ F) ++ P) end;
              match goal with H : forall x, x `notin` _ -> _ |- _ => eapply H; eauto end
          | _ => eauto
          end
        | idtac ].
  all: try solve [econstructor; eauto].
  all: try solve [eapply CG_Nleq; eauto using lc_subst].
  all: try solve [econstructor; solve_uniq].
  (* var *)

  dest_if; subst.
  - assert (psi0 = g) by (eapply binds_mid_eq; eauto). subst.
    match goal with H : CGrade _ _ _ _ |- _ => inversion H; subst end; try contradiction.
    apply Grade_weaken_front; auto. solve_uniq.
  - eapply G_Var; eauto; try solve_uniq; eapply binds_remove_mid; eauto.
Qed.

Lemma Grade_subst : forall F x g P a phi b, Grade (F ++ x ~ g ++ P) phi b -> CGrade P phi g a ->
  Grade (F ++ P) phi (subst_tm a x b).
Proof. intros. eapply Grade_subst_mut; eauto. Qed.
Lemma CGrade_subst : forall F x g P a phi phi0 b, CGrade (F ++ x ~ g ++ P) phi phi0 b -> CGrade P phi g a ->
  CGrade (F ++ P) phi phi0 (subst_tm a x b).
Proof. intros. eapply Grade_subst_mut; eauto. Qed.

Lemma Grade_open : forall x g P a phi b, x `notin` fv_tm b -> Grade (x ~ g ++ P) phi (open_tm_wrt_tm b (a_Var_f x)) ->
  CGrade P phi g a -> Grade P phi (open_tm_wrt_tm b a).
Proof.
  intros. rewrite (@subst_intro b a x); auto.
  eapply Grade_subst with (F := nil); eauto.
Qed.

Lemma Grade_open_cof : forall (L:atoms) g P a phi b,
  (forall x, x `notin` L -> Grade (x ~ g ++ P) phi (open_tm_wrt_tm b (a_Var_f x))) ->
  CGrade P phi g a -> Grade P phi (open_tm_wrt_tm b a).
Proof. intros. pick fresh x. eapply Grade_open; eauto. Qed.


Ltac split_conj := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma uniq_from_cof : forall (L:atoms) (P:econtext) g phi b,
  (forall x, x `notin` L -> Grade (x ~ g ++ P) phi (open_tm_wrt_tm b (a_Var_f x))) -> uniq P.
Proof. intros. pick fresh x. assert (uniq (x ~ g ++ P)) by eauto. solve_uniq. Qed.

Lemma Grade_Pi_open : forall P phi psi0 A B a, Grade P phi (a_Pi psi0 A B) -> Grade P phi a -> Grade P phi (open_tm_wrt_tm B a).
Proof. intros. inversion H; subst. eapply Grade_open_cof; eauto. eapply CG_Leq; eauto using q_leq_refl. Qed.
Lemma Grade_WSigma_open : forall P phi psi0 A B a, Grade P phi (a_WSigma psi0 A B) -> Grade P phi a -> Grade P phi (open_tm_wrt_tm B a).
Proof. intros. inversion H; subst. eapply Grade_open_cof; eauto. eapply CG_Leq; eauto using q_leq_refl. Qed.
Lemma Grade_SSigma_open : forall P phi psi0 A B a, Grade P phi (a_SSigma psi0 A B) -> Grade P phi a -> Grade P phi (open_tm_wrt_tm B a).
Proof. intros. inversion H; subst. eapply Grade_open_cof; eauto. eapply CG_Leq; eauto using q_leq_refl. Qed.

Lemma DefEq_regular_mut :
  (forall P phi phi0 a b, CDefEq P phi phi0 a b -> CGrade P phi phi0 a /\ CGrade P phi phi0 b) /\
  (forall P phi a b, DefEq P phi a b -> Grade P phi a /\ Grade P phi b).
Proof.
  apply CDefEq_DefEq_mutind; intros; split_conj;
  try solve [split; eauto using CG_Nleq].
  all: try solve [split; econstructor; eauto].
  all: try solve [split; cof_constructor; eauto; intros x Fr;
                  match goal with H : forall x, x `notin` _ -> _ |- _ => edestruct H; eauto end].
  all: try solve [split; match goal with H : Grade _ _ (_ _ _ _) |- _ => solve [inversion H; subst; eauto] end].
  all: try solve [split; match goal with H : Grade _ _ (_ _ _) |- _ => solve [inversion H; subst; eauto] end].
  all: try solve [split; eauto using Grade_Pi_open, Grade_WSigma_open, Grade_SSigma_open].
  all: try solve [split; eapply Grade_open_cof; eauto using CG_Leq, q_leq_refl;
       match goal with H : Grade _ _ ?T |- context [?T] => solve [inversion H; subst; eauto] end].
  all: try solve [split; eapply Grade_open_cof; [ | eapply CG_Leq; eauto using q_leq_refl ];
      match goal with H : Grade _ _ (?f _ ?A ?B) |- context [open_tm_wrt_tm ?B (a_Var_f _)] =>
           solve [inversion H; subst; eauto] end].
  (* SubstIrrel *)
  all: split; eapply Grade_open_cof; try (intros x Fr; edestruct H; eauto; fail);
       eapply CG_Nleq; eauto; eapply uniq_from_cof; intros x Fr; edestruct H; eauto.
  Unshelve. all: exact {}.
Qed.

Lemma DefEq_Grade1 : forall P phi a b, DefEq P phi a b -> Grade P phi a.
Proof. intros. apply DefEq_regular_mut in H. tauto. Qed.
Lemma DefEq_Grade2 : forall P phi a b, DefEq P phi a b -> Grade P phi b.
Proof. intros. apply DefEq_regular_mut in H. tauto. Qed.
Lemma CDefEq_CGrade1 : forall P phi phi0 a b, CDefEq P phi phi0 a b -> CGrade P phi phi0 a.
Proof. intros. apply DefEq_regular_mut in H. tauto. Qed.
Lemma CDefEq_CGrade2 : forall P phi phi0 a b, CDefEq P phi phi0 a b -> CGrade P phi phi0 b.
Proof. intros. apply DefEq_regular_mut in H. tauto. Qed.

Ltac irrel_constructor :=
  match goal with Hn : ~ (?psi <= ?phi) |- DefEq _ ?phi (open_tm_wrt_tm _ _) (open_tm_wrt_tm _ _) =>
    let L := gather_atoms in eapply (Eq_SubstIrrel L) with (psi := psi) end.

Lemma DefEq_weaken_mut :
  (forall P0 phi phi0 a b, CDefEq P0 phi phi0 a b -> forall E F G, P0 = F ++ G -> uniq (F ++ E ++ G) -> CDefEq (F ++ E ++ G) phi phi0 a b) /\
  (forall P0 psi a b, DefEq P0 psi a b -> forall E F G, P0 = F ++ G -> uniq (F ++ E ++ G) -> DefEq (F ++ E ++ G) psi a b).
Proof.
  apply CDefEq_DefEq_mutind; intros; subst;
  first [ cof_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ => weaken_binder F E G
          | _ => eauto using Grade_weaken
          end
        | irrel_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ => weaken_binder F E G
          | _ => eauto
          end
        | solve [econstructor; eauto using Grade_weaken] ].
Qed.

Lemma DefEq_weaken : forall E F G psi a b, DefEq (F ++ G) psi a b -> uniq (F ++ E ++ G) -> DefEq (F ++ E ++ G) psi a b.
Proof. intros. eapply DefEq_weaken_mut; eauto. Qed.
Lemma DefEq_weaken_front : forall E G psi a b, DefEq G psi a b -> uniq (E ++ G) -> DefEq (E ++ G) psi a b.
Proof. intros. eapply DefEq_weaken with (F := nil); eauto. Qed.

Lemma DefEq_narrow_mut :
  (forall P phi phi0 a b, CDefEq P phi phi0 a b -> forall P', ctx_sub phi P' P -> CDefEq P' phi phi0 a b) /\
  (forall P psi a b, DefEq P psi a b -> forall P', ctx_sub psi P' P -> DefEq P' psi a b).
Proof.
  apply CDefEq_DefEq_mutind; intros;
  try match goal with H : ctx_sub _ _ _ |- _ => pose proof H as [? ?] end;
  first [ cof_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ => binder_ih; apply ctx_sub_cons; auto
          | _ => eauto using Grade_narrow
          end
        | irrel_constructor;
          match goal with
          | |- forall x, x `notin` _ -> _ => binder_ih; apply ctx_sub_cons; auto
          | _ => eauto
          end
        | solve [econstructor; eauto using Grade_narrow] ].
Qed.

Lemma DefEq_narrow : forall P psi a b P', DefEq P psi a b -> ctx_sub psi P' P -> DefEq P' psi a b.
Proof. intros. eapply DefEq_narrow_mut; eauto. Qed.


Lemma Step_subst : forall a b u x, Step a b -> lc_tm u -> Step (subst_tm u x a) (subst_tm u x b).
Proof.
  intros a b u x H Hu; induction H;
  repeat match goal with H : lc_tm ?t |- _ =>
     lazymatch t with subst_tm _ _ _ => fail | _ => idtac end;
     lazymatch goal with
     | _ : lc_tm (subst_tm u x t) |- _ => fail
     | _ => assert (lc_tm (subst_tm u x t)) by (apply lc_subst; auto) end end;
  simpl in *;
  try rewrite subst_open; auto; econstructor; eauto.
Qed.

Ltac subst_binder :=
  intros y Fr; rewrite <- subst_open_var; auto;
  try rewrite <- subst_open_var; auto;
  match goal with |- context [y ~ ?h ++ ?F ++ ?P] => rewrite_env ((y ~ h ++ F) ++ P) end;
  match goal with H : forall x, x `notin` _ -> _ |- _ => eapply H; eauto; simpl_env; reflexivity end.

Lemma DefEq_subst_mut :
  (forall P0 phi phi0 b1 b2, CDefEq P0 phi phi0 b1 b2 -> forall F x g P a, P0 = F ++ x ~ g ++ P -> CGrade P phi g a ->
     CDefEq (F ++ P) phi phi0 (subst_tm a x b1) (subst_tm a x b2)) /\
  (forall P0 phi b1 b2, DefEq P0 phi b1 b2 -> forall F x g P a, P0 = F ++ x ~ g ++ P -> CGrade P phi g a ->
     DefEq (F ++ P) phi (subst_tm a x b1) (subst_tm a x b2)).
Proof.
  apply CDefEq_DefEq_mutind; intros; subst;
  match goal with H : CGrade _ _ _ ?a |- _ => assert (lc_tm a) by eauto end.
  - eapply CDefEq_Leq; eauto.
  - eapply CDefEq_Nleq; eauto using lc_subst; solve_uniq.
  - eapply Eq_Refl; eauto using Grade_subst.
  - eapply Eq_Trans; eauto.
  - eapply Eq_Sym; eauto.
  - eapply Eq_Beta; eauto using Grade_subst, Step_subst.
  - simpl. cof_constructor; eauto; subst_binder.
  - simpl. cof_constructor; eauto; subst_binder.
  - simpl. eapply Eq_App; eauto.
  - eapply Eq_PiFst; eauto.
  - rewrite !subst_open; auto. eapply Eq_PiSnd; eauto.
  - simpl. cof_constructor; eauto; subst_binder.
  - eapply Eq_WSigmaFst; eauto.
  - rewrite !subst_open; auto. eapply Eq_WSigmaSnd; eauto using Grade_subst.
  - simpl. eapply Eq_WPair; eauto.
  - simpl. cof_constructor; eauto; subst_binder.
  - simpl. cof_constructor; eauto; subst_binder.
  - eapply Eq_SSigmaFst; eauto.
  - rewrite !subst_open; auto. eapply Eq_SSigmaSnd; eauto.
  - simpl. eapply Eq_SPair; eauto.
  - simpl. eapply Eq_Proj1; eauto.
  - simpl. eapply Eq_Proj2; eauto.
  - simpl. eapply Eq_Sum; eauto.
  - eapply Eq_SumFst; eauto.
  - eapply Eq_SumSnd; eauto.
  - simpl. eapply Eq_Inj1; eauto.
  - simpl. eapply Eq_Inj2; eauto.
  - simpl. eapply Eq_Case; eauto.
  - simpl. eapply Eq_TyUnit; solve_uniq.
  - simpl. eapply Eq_TmUnit; solve_uniq.
  - rewrite !subst_open; auto. irrel_constructor; eauto using lc_subst; subst_binder.
Qed.

Lemma DefEq_subst : forall F x g P a phi b1 b2, DefEq (F ++ x ~ g ++ P) phi b1 b2 -> CGrade P phi g a ->
  DefEq (F ++ P) phi (subst_tm a x b1) (subst_tm a x b2).
Proof. intros. eapply DefEq_subst_mut; eauto. Qed.


(** * Basic typing facts *)

Lemma Typing_uniq : forall W psi a A, Typing W psi a A -> uniq W.
Proof.
  induction 1; auto; try (pick fresh x; repeat spec x; solve_uniq).
  all: eauto using uniq_meet_inv.
Qed.

Lemma Typing_leq_C : forall W psi a A, Typing W psi a A -> psi <= q_C.
Proof. induction 1; auto. pick fresh x; repeat spec x; auto. Qed.

#[global] Hint Resolve Typing_uniq Typing_leq_C : core.

Lemma ctx_sub_refl : forall phi P, uniq P -> ctx_sub phi P P.
Proof. intros. split; auto. intros. eauto. Qed.

Lemma ctx_sub_cons2 : forall phi P' P x g g', ctx_sub phi P' P -> x `notin` dom P' ->
  (g <= phi -> g' <= phi) -> ctx_sub phi (x ~ g' ++ P') (x ~ g ++ P).
Proof.
  intros phi P' P x g g' [h1 h2] Fr Hg. split; auto.
  intros y h B Hle. apply binds_app_1 in B. destruct B as [B|B].
  - apply binds_one_iff in B. destruct B; subst. exists g'. split; auto.
  - destruct (h2 _ _ B Hle) as [g'' [B' Le']]. exists g''. auto.
Qed.

Lemma ctx_sub_top : forall phi q (W:context), q_Top <= phi -> uniq W ->
  ctx_sub phi (labels W) (labels (meet_ctx_l q W)).
Proof.
  intros. split; auto. intros x g B Hle.
  apply binds_labels_inv in B. destruct B as [A B].
  apply binds_meet_inv in B. destruct B as [g0 [-> B]].
  exists g0. split. eapply binds_labels; eauto.
  eapply q_leq_trans; eauto using q_Top_greatest.
Qed.

Lemma Typing_Grade : forall W psi a A, Typing W psi a A -> Grade (labels W) psi a.
Proof.
  induction 1; ctx_simpl; eauto using binds_labels;
  try solve [econstructor; eauto].
  all: try (assert (uniq W) by eauto using uniq_meet_inv).
  (* Pi, WSigma, SSigma *)
  all: try solve [cof_constructor; eauto; intros; ctx_simpl; eauto].
  - eapply G_Var; eauto using binds_labels.
  - (* Abs *)
    eapply (G_Abs (L \u dom W)).
    + intros x Fr. eapply Grade_narrow. eapply H0; auto.
      ctx_simpl. apply ctx_sub_cons2; [apply ctx_sub_refl; auto | rewrite dom_labels; auto | ].
      intros Hle. eapply q_leq_trans; [|apply Hle]. auto with grade.
    + match goal with H : Grade _ _ (a_Pi _ _ _) |- _ => inversion H; subst end.
      destruct (q_leq_dec q_Top psi).
      * assert (psi = q_C).
        { assert (psi <= q_C) by (pick fresh y; eapply Typing_leq_C; eapply H; eauto).
          apply q_leq_antisym; [auto | eapply q_leq_trans; [apply q_Top_greatest | auto]]. }
        subst. eapply CG_Leq; auto. eapply Grade_narrow; eauto. apply ctx_sub_top; auto.
      * eapply CG_Nleq; eauto.
  - (* App *)
    econstructor; eauto. destruct (q_leq_dec psi0 psi).
    + eapply CG_Leq; auto. rewrite q_join_leq_eq in IHTyping2; auto.
    + eapply CG_Nleq; eauto.
  - (* AppIrrel *)
    econstructor; eauto. eapply CG_Nleq; eauto.
    intro h. eapply q_lt_nleq; eauto. eapply q_leq_trans; eauto.
  - (* WPair *)
    econstructor; eauto. destruct (q_leq_dec psi0 psi).
    + eapply CG_Leq; auto. rewrite q_join_leq_eq in IHTyping2; auto.
    + eapply CG_Nleq; eauto.
  - (* WPairIrrel *)
    econstructor; eauto. eapply CG_Nleq; eauto.
    intro h. eapply q_lt_nleq; eauto. eapply q_leq_trans; eauto.
  - (* LetPair *)
    eapply (G_LetPair (L \u dom W)); eauto.
    intros x Fr. pick fresh y. eapply Grade_narrow. eapply H3; auto.
    ctx_simpl. apply ctx_sub_cons2; [apply ctx_sub_refl; auto | rewrite dom_labels; auto | ].
    intros Hle. eapply q_leq_trans; [|apply Hle]. auto with grade.
  - (* SPair *)
    econstructor; eauto. destruct (q_leq_dec psi0 psi).
    + eapply CG_Leq; auto. rewrite q_join_leq_eq in IHTyping2; auto.
    + eapply CG_Nleq; eauto.
Unshelve. all: exact q_C. Qed.

Lemma uniq_meet_app3 : forall q (F E G : context), uniq (F ++ E ++ G) ->
  uniq (meet_ctx_l q F ++ meet_ctx_l q E ++ meet_ctx_l q G).
Proof. intros. rewrite <- !meet_app. apply uniq_meet. auto. Qed.

Lemma uniq_cons_fresh : forall (A : list (atom * (grade * tm))) x b, uniq A -> x `notin` dom A -> uniq (x ~ b ++ A).
Proof. intros. solve_uniq. Qed.

Ltac fresh_solve :=
  match goal with
  | Fr : ?x `notin` _ |- ?x `notin` _ => clear - Fr; simpl_env in *; try rewrite !dom_meet; fsetdec
  end.

Ltac wk_binder :=
  intros ?x ?Fr; try (intros ?y ?Fr2);
  match goal with |- Typing (?z ~ ?b ++ ?F' ++ ?E' ++ ?G') _ _ _ => rewrite_env ((z ~ b ++ F') ++ E' ++ G') end;
  match goal with H : forall x, x `notin` _ -> _ |- Typing _ _ (open_tm_wrt_tm ?c (a_Var_f _)) _ =>
    match type of H with context [open_tm_wrt_tm c] =>
    match type of H with context [uniq] =>
    eapply H;
    [ fresh_solve | .. ];
    try fresh_solve;
    try (simpl_env; reflexivity);
    try (simpl_env; apply uniq_cons_fresh; [auto | fresh_solve]) end end end.


Ltac tcof_constructor :=
  let L := gather_atoms in
  first [ eapply (T_Pi L) | eapply (T_Abs L) | eapply (T_WSigma L) | eapply (T_LetPair L)
        | eapply (T_SSigma L) | eapply (T_Case L) ].

Lemma Typing_weaken_gen : forall W0 psi a A, Typing W0 psi a A -> forall E F G, W0 = F ++ G -> uniq (F ++ E ++ G) ->
  Typing (F ++ E ++ G) psi a A.
Proof.
  induction 1; intros; subst;
  assert (uniq (meet_ctx_l q_C F ++ meet_ctx_l q_C E ++ meet_ctx_l q_C G)) by (apply uniq_meet_app3; auto);
  ctx_simpl.
  - eapply T_Type; ctx_simpl; eauto.
  - eapply T_Conv with (s := s); ctx_simpl; eauto. eapply DefEq_weaken; eauto.
    rewrite <- !labels_app. auto.
  - eapply T_Var; eauto using binds_weaken.
  - tcof_constructor; ctx_simpl; eauto; wk_binder.
  - tcof_constructor; ctx_simpl; eauto; wk_binder.
  - eapply T_App; ctx_simpl; eauto.
  - eapply T_AppIrrel; ctx_simpl; eauto.
  - tcof_constructor; ctx_simpl; eauto; wk_binder.
  - eapply T_WPair; ctx_simpl; eauto.
  - eapply T_WPairIrrel; ctx_simpl; eauto.
  - tcof_constructor; ctx_simpl; eauto.
    + wk_binder.
    + wk_binder.
  - tcof_constructor; ctx_simpl; eauto; wk_binder.
  - eapply T_SPair; ctx_simpl; eauto.
  - eapply T_Proj1; ctx_simpl; eauto.
  - eapply T_Proj2; ctx_simpl; eauto.
  - eapply T_Sum; ctx_simpl; eauto.
  - eapply T_Inj1; ctx_simpl; eauto.
  - eapply T_Inj2; ctx_simpl; eauto.
  - tcof_constructor; ctx_simpl; eauto; wk_binder.
  - eapply T_TmUnit; ctx_simpl; eauto.
  - eapply T_TyUnit; ctx_simpl; eauto.
Qed.
Lemma Typing_weaken : forall E F G psi a A, Typing (F ++ G) psi a A -> uniq (F ++ E ++ G) -> Typing (F ++ E ++ G) psi a A.
Proof. intros. eapply Typing_weaken_gen; eauto. Qed.
Lemma Typing_weaken_front : forall E G psi a A, Typing G psi a A -> uniq (E ++ G) -> Typing (E ++ G) psi a A.
Proof. intros. eapply Typing_weaken with (F := nil); eauto. Qed.


#[global] Hint Resolve q_leq_refl : core.

Inductive ctxR (phi : grade) : context -> context -> Prop :=
 | ctxR_nil : ctxR phi nil nil
 | ctxR_cons : forall W' W x g' g A, ctxR phi W' W -> g' <= g * phi -> x `notin` dom W ->
     ctxR phi (x ~ (g', A) ++ W') (x ~ (g, A) ++ W).

Lemma ctxR_dom : forall phi W' W, ctxR phi W' W -> dom W' = dom W.
Proof. induction 1; simpl; auto. rewrite IHctxR. auto. Qed.

Lemma ctxR_uniq : forall phi W' W, ctxR phi W' W -> uniq W'.
Proof. induction 1; auto. apply uniq_cons_fresh; auto. erewrite ctxR_dom; eauto. Qed.

Lemma ctxR_uniq2 : forall phi W' W, ctxR phi W' W -> uniq W.
Proof. induction 1; auto. Qed.

Lemma ctxR_binds : forall phi W' W x g A, ctxR phi W' W -> binds x (g, A) W ->
  exists g', binds x (g', A) W' /\ g' <= g * phi.
Proof.
  induction 1; intros B. inversion B.
  apply binds_app_1 in B. destruct B as [B|B].
  - apply binds_one_iff in B. destruct B as [-> B]. inversion B; subst. exists g'. auto.
  - destruct IHctxR as [g'' [? ?]]; auto. exists g''. auto.
Qed.

Lemma ctxR_mono : forall phi W' W, ctxR phi W' W -> forall phi', phi <= phi' -> ctxR phi' W' W.
Proof.
  induction 1; intros; constructor; auto.
  eapply q_leq_trans; eauto. apply q_join_mono; auto.
Qed.

Lemma ctxR_meet : forall phi W' W, ctxR phi W' W -> ctxR q_C (meet_ctx_l q_C W') (meet_ctx_l q_C W).
  induction 1. constructor.
  rewrite !meet_app, !meet_one.
  constructor; auto. eapply q_leq_trans. apply q_meet_lower1. apply q_join_upper2.
  rewrite dom_meet. auto.
Qed.

Lemma ctxR_sub_labels : forall phi W' W, ctxR phi W' W -> ctx_sub q_C (labels (meet_ctx_l q_C W')) (labels (meet_ctx_l q_C W)).
Proof.
  intros. split. apply uniq_labels. apply uniq_meet. eapply ctxR_uniq; eauto.
  intros x g B Hle. apply binds_labels_inv in B. destruct B as [A B].
  apply binds_meet_inv in B. destruct B as [g0 [-> B]].
  edestruct ctxR_binds as [g' [B' _]]; eauto.
  exists (q_C + g'). split. eapply binds_labels. eapply binds_meet. eauto. apply q_meet_lower1.
Qed.

Lemma ctxR_refl : forall phi W, uniq W -> ctxR phi W W.
Proof.
  intros phi W; induction W as [|[x [g A]] W]; intros. constructor.
  change ((x, (g, A)) :: W) with (x ~ (g, A) ++ W). inversion H; subst. constructor; auto. apply q_join_upper1.
Qed.

Lemma ctxR_meet_self : forall phi W, uniq W -> ctxR phi (meet_ctx_l q_C W) W.
Proof.
  induction W as [|[x [g A]] W]; intros. constructor.
  rewrite meet_cons. change ((x, (q_C + g, A)) :: meet_ctx_l q_C W) with (x ~ (q_C + g, A) ++ meet_ctx_l q_C W).
  change ((x, (g, A)) :: W) with (x ~ (g, A) ++ W). inversion H; subst. constructor; auto.
  eapply q_leq_trans; [apply q_meet_lower2 | apply q_join_upper1].

Qed.

Ltac ctxR_binder :=
  intros ?x ?Fr; try (intros ?y ?Fr2);
  match goal with H : forall x, x `notin` _ -> _ |- _ =>
    match type of H with context [ctxR] =>
    eapply H; [ fresh_solve | .. ]; try fresh_solve;
    [ constructor; [ eauto using ctxR_meet | | fresh_solve ] | .. ] end end.

Lemma Typing_ctxR : forall W psi a A, Typing W psi a A -> forall W' phi, ctxR phi W' W -> psi <= phi -> phi <= q_C ->
  Typing W' phi a A.
Proof.
  induction 1; intros W' phi HR Hle HC;
  assert (uniq W') by (eapply ctxR_uniq; eauto);
  assert (ctxR q_C (meet_ctx_l q_C W') (meet_ctx_l q_C W)) by (eapply ctxR_meet; eauto).
  - eapply T_Type; eauto.
  - eapply T_Conv with (s := s); eauto using q_leq_refl.
    eapply DefEq_narrow; eauto. eapply ctxR_sub_labels; eauto.
  - destruct (@ctxR_binds _ _ _ _ _ _ HR H1) as [g' [B' Le']].
    eapply T_Var with (psi0 := g'); eauto. eapply q_leq_trans; [apply Le'|]. apply q_join_lub; auto. eapply q_leq_trans; eauto.
  - tcof_constructor; eauto; ctxR_binder; auto. auto with grade.
  - tcof_constructor; eauto using q_leq_refl; ctxR_binder; auto.
    apply q_join_lub. eapply q_leq_trans; [|apply q_join_upper1]. apply q_join_upper1.
    apply q_join_upper2.
  - eapply T_App; eauto. eapply IHTyping2; eauto.
    eapply ctxR_mono; eauto. apply q_join_upper2. apply q_join_mono; auto using q_leq_refl.
    apply q_join_lub; auto.
  - eapply T_AppIrrel; eauto using q_leq_refl.
  - tcof_constructor; eauto; ctxR_binder; auto. auto with grade.
  - eapply T_WPair; eauto using q_leq_refl. eapply IHTyping2; eauto.
    eapply ctxR_mono; eauto. apply q_join_upper2. apply q_join_mono; auto using q_leq_refl.
    apply q_join_lub; auto.
  - eapply T_WPairIrrel; eauto using q_leq_refl.
  - tcof_constructor; eauto using q_leq_refl.
    + ctxR_binder; auto using q_leq_refl. auto with grade.
    + ctxR_binder; auto.
      apply q_join_lub. eapply q_leq_trans; [|apply q_join_upper1]. apply q_join_upper1.
      apply q_join_upper2.
  - tcof_constructor; eauto; ctxR_binder; auto. auto with grade.
  - eapply T_SPair; eauto using q_leq_refl. eapply IHTyping2; eauto.
    eapply ctxR_mono; eauto. apply q_join_upper2. apply q_join_mono; auto using q_leq_refl.
    apply q_join_lub; auto.
  - eapply T_Proj1; eauto. eapply q_leq_trans; eauto.
  - eapply T_Proj2; eauto.
  - eapply T_Sum; eauto.
  - eapply T_Inj1; eauto using q_leq_refl.
  - eapply T_Inj2; eauto using q_leq_refl.
  - tcof_constructor; eauto using q_leq_refl.
    + ctxR_binder; auto using q_leq_refl. auto with grade.
    + eapply q_leq_trans; eauto.
  - eapply T_TmUnit; eauto.
  - eapply T_TyUnit; eauto.
Qed.

Lemma Typing_meet : forall W psi a A, Typing W psi a A -> Typing (meet_ctx_l q_C W) q_C a A.
Proof. intros. eapply Typing_ctxR; eauto using ctxR_meet_self, q_leq_refl. Qed.

Lemma Typing_upgrade : forall W psi a A phi, Typing W psi a A -> psi <= phi -> phi <= q_C -> Typing W phi a A.
Proof. intros. eapply Typing_ctxR; eauto using ctxR_refl. Qed.

Lemma Typing_meet_at : forall W psi a A, Typing W psi a A -> Typing (meet_ctx_l q_C W) psi a A.
Proof. intros. eapply Typing_ctxR; eauto using ctxR_meet_self, q_leq_refl. Qed.


Fixpoint subst_ctx (u:tm) (x:tmvar) (W:context) : context :=
  match W with
  | nil => nil
  | (y, (g, A)) :: W' => (y, (g, subst_tm u x A)) :: subst_ctx u x W'
  end.

Lemma subst_ctx_app : forall u x F G, subst_ctx u x (F ++ G) = subst_ctx u x F ++ subst_ctx u x G.
Proof. induction F as [|[y [g A]] F]; simpl; intros; auto. rewrite IHF. auto. Qed.
Lemma labels_subst_ctx : forall u x F, labels (subst_ctx u x F) = labels F.
Proof. induction F as [|[y [g A]] F]; intros; auto. simpl subst_ctx. rewrite !labels_cons. rewrite IHF. auto. Qed.
Lemma meet_subst_ctx : forall q u x F, meet_ctx_l q (subst_ctx u x F) = subst_ctx u x (meet_ctx_l q F).
Proof. induction F as [|[y [g A]] F]; simpl; intros; auto. rewrite IHF. auto. Qed.
Lemma dom_subst_ctx : forall u x F, dom (subst_ctx u x F) = dom F.
Proof. induction F as [|[y [g A]] F]; simpl; intros; auto. rewrite IHF. auto. Qed.
#[global] Hint Rewrite labels_subst_ctx meet_subst_ctx dom_subst_ctx : ctx.

Lemma uniq_subst_mid : forall u x F b W, uniq (F ++ x ~ b ++ W) -> uniq (subst_ctx u x F ++ W).
Proof.
  induction F as [|[y [g A]] F]; simpl; intros. solve_uniq.
  inversion H; subst. constructor; auto. eapply IHF; eauto.
  simpl_env in *. eauto. simpl_env. rewrite dom_subst_ctx. simpl_env in *. fsetdec.
Qed.

Lemma binds_subst_ctx : forall u x y g A F, binds y (g, A) F -> binds y (g, subst_tm u x A) (subst_ctx u x F).
Proof.
  induction F as [|[z [h B]] F]; unfold binds in *; simpl; intros. inversion H.
  destruct H as [H|H]. inversion H; subst. left; auto. right; apply IHF; auto.
Qed.

Lemma binds_fv_ctx : forall y g A W, binds y (g, A) W -> fv_tm A [<=] fv_ctx W.
Proof.
  induction W as [|[z [h B]] W]; unfold binds in *; simpl; intros. inversion H.
  destruct H. inversion H; subst. fsetdec. specialize (IHW H). fsetdec.
Qed.

Lemma notin_fv_ctx_meet : forall x q W, x `notin` fv_ctx W -> x `notin` fv_ctx (meet_ctx_l q W).
Proof. intros. rewrite fv_ctx_meet. auto. Qed.
#[global] Hint Resolve notin_fv_ctx_meet : core.

Lemma Typing_meet_meet : forall W psi a A, Typing (meet_ctx_l q_C W) psi a A -> Typing (meet_ctx_l q_C (meet_ctx_l q_C W)) psi a A.
Proof. intros. rewrite meet_meet_C. auto. Qed.
#[global] Hint Resolve Typing_meet_meet : core.

Lemma Typing_eq : forall W psi b B b' B', Typing W psi b B -> b = b' -> B = B' -> Typing W psi b' B'.
Proof. intros; subst; auto. Qed.

Lemma subst_close_lc : forall t u x y, x <> y -> y `notin` fv_tm u -> lc_tm u ->
  subst_tm u x (close_tm_wrt_tm y t) = close_tm_wrt_tm y (subst_tm u x t).
Proof. intros. apply subst_close; auto. apply lc_deg; auto. Qed.

Lemma subst_hyp_meet : forall W g a A0, (g <= q_C -> Typing W g a A0) -> Typing (meet_ctx_l q_C W) q_C a A0 ->
  q_C + g <= q_C -> Typing (meet_ctx_l q_C W) (q_C + g) a A0.
Proof.
  intros. destruct (q_leq_dec g q_C).
  - rewrite q_meet_C_leq; auto. apply Typing_meet_at; auto.
  - rewrite q_meet_C_nleq; auto.
Qed.

Ltac fresh_neq :=
  match goal with
  | |- ?x <> ?y => let h := fresh in intro h; subst; fresh_neq
  | Fr : ?x `notin` _ |- False => clear - Fr; simpl_env in *; fsetdec
  | |- False => fail
  end.




Ltac push_subst :=
  repeat (first [ rewrite subst_open by auto
                | rewrite subst_close_lc by auto
                | dest_if; [ exfalso; congruence | ]
                | progress simpl ]).
Ltac sb_core IH' aa xx FF WW :=
  eapply IH' with (F := _ ~ _ ++ FF) (x := xx) (W := WW) (a := aa);
  try solve [simpl_env; reflexivity];
  try solve [auto];
  try solve [apply uniq_cons_fresh; [auto | fresh_solve]].

Ltac sb_binder IH :=
  let y := fresh "y" in let Fr := fresh "Fr" in
  intros y Fr; autorewrite with ctx; simpl_env;
  match goal with |- Typing (_ ~ _ ++ subst_ctx ?aa ?xx _ ++ _) _ _ _ =>
    assert (y <> xx) by (clear - Fr; fsetdec) end;
  match goal with |- Typing (_ ~ _ ++ subst_ctx ?aa ?xx ?FF ++ ?WW) _ _ _ =>
  eapply Typing_eq;
  [ let IH' := fresh "IH" in pose proof (IH y ltac:(fresh_solve)) as IH'; sb_core IH' aa xx FF WW
  | push_subst; reflexivity
  | push_subst; reflexivity ] end.

Ltac sb_binder2 IH :=
  let y := fresh "y" in let Fr := fresh "Fr" in
  let z := fresh "z" in let Fr2 := fresh "Fr" in
  intros y Fr z Fr2; autorewrite with ctx; simpl_env;
  match goal with |- Typing (_ ~ _ ++ subst_ctx ?aa ?xx _ ++ _) _ _ _ =>
    assert (y <> xx) by (clear - Fr; fsetdec);
    assert (z <> xx) by (clear - Fr2; fsetdec);
    assert (xx <> z) by (clear - Fr2; fsetdec);
    assert (z `notin` fv_tm aa) by (clear - Fr2; fsetdec) end;
  match goal with |- Typing (_ ~ _ ++ subst_ctx ?aa ?xx ?FF ++ ?WW) _ _ _ =>
  eapply Typing_eq;
  [ let IH' := fresh "IH" in pose proof (IH y ltac:(fresh_solve) z ltac:(fresh_solve)) as IH'; sb_core IH' aa xx FF WW
  | push_subst; reflexivity
  | push_subst; reflexivity ] end.

Lemma Typing_subst_gen : forall W0 psi b B, Typing W0 psi b B ->
  forall F x g A0 W a, W0 = F ++ x ~ (g, A0) ++ W -> uniq W0 ->
  x `notin` fv_tm A0 -> x `notin` fv_ctx W ->
  (g <= q_C -> Typing W g a A0) -> Typing (meet_ctx_l q_C W) q_C a A0 ->
  forall W1, W1 = subst_ctx a x F ++ W ->
  Typing W1 psi (subst_tm a x b) (subst_tm a x B).
Proof.
  induction 1; intros F x0 g0 A0 W0 a0 Heq Hun Hfa Hfc Hg Hm W1 HW1; subst;
  assert (Hlc : lc_tm a0) by (apply Typing_Grade in Hm; eauto);
  assert (Hg' : q_C + g0 <= q_C -> Typing (meet_ctx_l q_C W0) (q_C + g0) a0 A0) by (apply subst_hyp_meet; auto);
  assert (Hm' : Typing (meet_ctx_l q_C (meet_ctx_l q_C W0)) q_C a0 A0) by (rewrite meet_meet_C; auto);
  assert (Hu : uniq (subst_ctx a0 x0 F ++ W0)) by (eapply uniq_subst_mid; eauto);
  assert (Hun' : uniq (meet_ctx_l q_C (F ++ x0 ~ (g0, A0) ++ W0))) by (apply uniq_meet; auto);
  ctx_simpl.
  - (* Type *) simpl. eapply T_Type; autorewrite with ctx; simpl_env; eauto.
  - (* Conv *)
    eapply T_Conv with (s := s) (A := subst_tm a0 x0 A); ctx_simpl; eauto.
    eapply DefEq_subst; eauto. eapply CG_Leq. apply q_meet_lower1.
    eapply Typing_Grade in Hm. ctx_simpl. auto.
  - (* Var *)
    simpl. dest_if.
    + subst. assert (HE : (psi0, A) = (g0, A0)) by (eapply binds_mid_eq; eauto). inversion HE; subst.
      rewrite subst_fresh; auto. apply Typing_weaken_front; auto.
      eapply Typing_upgrade; [apply Hg; eapply q_leq_trans; eauto | auto | auto].
    + apply binds_remove_mid in H1; auto. apply binds_app_1 in H1. destruct H1.
      * eapply T_Var; autorewrite with ctx; simpl_env; eauto. apply binds_app_2. apply binds_subst_ctx; auto.
      * rewrite subst_fresh. eapply T_Var; autorewrite with ctx; simpl_env; eauto.
        apply binds_fv_ctx in H1. fsetdec.
  - (* Pi *)
    simpl. tcof_constructor; autorewrite with ctx; simpl_env; eauto. sb_binder H1.
  - (* Abs *)
    simpl. tcof_constructor; autorewrite with ctx; simpl_env; eauto. sb_binder H0.
  - (* App *)
    rewrite subst_open; auto. eapply T_App; autorewrite with ctx; simpl_env; eauto.
  - (* AppIrrel *)
    rewrite subst_open; auto. eapply T_AppIrrel; autorewrite with ctx; simpl_env; eauto.
  - (* WSigma *)
    simpl. tcof_constructor; autorewrite with ctx; simpl_env; eauto. sb_binder H1.
  - (* WPair *)
    simpl. eapply T_WPair; autorewrite with ctx; simpl_env; eauto. rewrite <- subst_open; eauto.
  - (* WPairIrrel *)
    simpl. eapply T_WPairIrrel; autorewrite with ctx; simpl_env; eauto. rewrite <- subst_open; eauto.
  - (* LetPair *)
    rewrite subst_open; auto. simpl.
    tcof_constructor.
    + sb_binder H0.
    + eapply IHTyping; eauto.
    + sb_binder2 H3.
  - (* SSigma *)
    simpl. tcof_constructor; autorewrite with ctx; simpl_env; eauto. sb_binder H1.
  - (* SPair *)
    simpl. eapply T_SPair; autorewrite with ctx; simpl_env; eauto. rewrite <- subst_open; eauto.
  - (* Proj1 *)
    simpl. eapply T_Proj1; autorewrite with ctx; simpl_env; eauto.
  - (* Proj2 *)
    rewrite subst_open; auto. simpl. eapply T_Proj2; autorewrite with ctx; simpl_env; eauto.
  - (* Sum *)
    simpl. eapply T_Sum; autorewrite with ctx; simpl_env; eauto.
  - (* Inj1 *)
    simpl. eapply T_Inj1; autorewrite with ctx; simpl_env; eauto.
  - (* Inj2 *)
    simpl. eapply T_Inj2; autorewrite with ctx; simpl_env; eauto.
  - (* Case *)
    rewrite subst_open; auto. simpl.
    tcof_constructor.
    + sb_binder H0.
    + eapply IHTyping1; eauto.
    + intros y Fr. assert (y <> x0) by (clear - Fr; fsetdec).
      rewrite <- (@subst_open_var B1 a0 x0 y); auto.
      rewrite H2; [|fresh_solve]. push_subst. reflexivity.
    + intros y Fr. assert (y <> x0) by (clear - Fr; fsetdec).
      rewrite <- (@subst_open_var B2 a0 x0 y); auto.
      rewrite H3; [|fresh_solve]. push_subst. reflexivity.
    + eapply IHTyping2; eauto.
    + eapply IHTyping3; eauto.
    + auto.
  - simpl. eapply T_TmUnit; autorewrite with ctx; simpl_env; eauto.
  - simpl. eapply T_TyUnit; autorewrite with ctx; simpl_env; eauto.
Qed.


Lemma Typing_subst1 : forall x g A0 W psi b B a, Typing (x ~ (g, A0) ++ W) psi b B ->
  x `notin` fv_tm A0 -> x `notin` fv_ctx W ->
  (g <= q_C -> Typing W g a A0) -> Typing (meet_ctx_l q_C W) q_C a A0 ->
  Typing W psi (subst_tm a x b) (subst_tm a x B).
Proof.
  intros. eapply Typing_subst_gen with (F := nil) (W := W); simpl; eauto. reflexivity.
Qed.

Lemma Typing_open : forall (L:atoms) g A0 W psi b B a,
  (forall x, x `notin` L -> Typing (x ~ (g, A0) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  (g <= q_C -> Typing W g a A0) -> Typing (meet_ctx_l q_C W) q_C a A0 ->
  Typing W psi (open_tm_wrt_tm b a) (open_tm_wrt_tm B a).
Proof.
  intros. pick fresh x.
  rewrite (@subst_intro b a x), (@subst_intro B a x); auto.
  eapply Typing_subst1; eauto.
Qed.


Lemma Typing_open_type : forall (L:atoms) g A0 W psi b s a,
  (forall x, x `notin` L -> Typing (x ~ (g, A0) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (a_Type s)) ->
  (g <= q_C -> Typing W g a A0) -> Typing (meet_ctx_l q_C W) q_C a A0 ->
  Typing W psi (open_tm_wrt_tm b a) (a_Type s).
Proof.
  intros. change (a_Type s) with (open_tm_wrt_tm (a_Type s) a).
  eapply Typing_open; eauto.
Qed.

(** * Contexts *)

Lemma Ctx_uniq : forall W, Ctx W -> uniq W.
Proof. induction 1; auto. Qed.

Lemma Ctx_binds : forall W, Ctx W -> forall x g A, binds x (g, A) W ->
  exists s, Typing (meet_ctx_l q_C W) q_C A (a_Type s).
Proof.
  induction 1; intros y g B Hb. inversion Hb.
  assert (U0 : uniq (x ~ (psi0, A) ++ W)) by (apply uniq_cons_fresh; auto; apply Ctx_uniq; auto).
  assert (U : uniq (meet_ctx_l q_C (x ~ (psi0, A) ++ W))) by (apply uniq_meet; auto).
  rewrite meet_app, meet_one in U.
  rewrite meet_app, meet_one.
  apply binds_app_1 in Hb. destruct Hb as [Hb|Hb].
  - apply binds_one_iff in Hb. destruct Hb as [-> Hb]. inversion Hb; subst.
    exists s. apply Typing_weaken_front; auto.
  - destruct (IHCtx _ _ _ Hb) as [s' Hs]. exists s'. apply Typing_weaken_front; auto.
Qed.

(** * Inversion *)

Ltac inv_ind H := match type of H with Typing _ _ ?t _ =>
  let t' := fresh "t" in let Ht := fresh "Ht" in
  remember t as t' eqn:Ht; induction H; inversion Ht; subst end.

Lemma Typing_Pi_inv : forall W psi psi0 A B T, Typing W psi (a_Pi psi0 A B) T ->
  exists s1 s2 (L:atoms), Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (psi, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)).
Proof. intros. inv_ind H; eauto. Qed.

Lemma Typing_WSigma_inv : forall W psi psi0 A B T, Typing W psi (a_WSigma psi0 A B) T ->
  exists s1 s2 (L:atoms), Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (psi, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)).
Proof. intros. inv_ind H; eauto. Qed.

Lemma Typing_SSigma_inv : forall W psi psi0 A B T, Typing W psi (a_SSigma psi0 A B) T ->
  exists s1 s2 (L:atoms), Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (psi, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)).
Proof. intros. inv_ind H; eauto. Qed.

Lemma Typing_Sum_inv : forall W psi A B T, Typing W psi (a_Sum A B) T ->
  exists s, Typing W psi A (a_Type s) /\ Typing W psi B (a_Type s).
Proof. intros. inv_ind H; eauto. Qed.

Definition PC (W : context) := labels (meet_ctx_l q_C W).

Lemma DefEq_refl_ty : forall W A s, Typing (meet_ctx_l q_C W) q_C A (a_Type s) -> DefEq (PC W) q_C A A.
Proof.
  intros. apply Eq_Refl. apply Typing_Grade in H. unfold PC. auto.
Qed.

Lemma Typing_Abs_inv : forall W psi psi0 A b T, Typing W psi (a_Abs psi0 A b) T ->
  exists B s (L:atoms),
    (forall x, x `notin` L -> Typing (x ~ (psi0 * psi, A) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    Typing (meet_ctx_l q_C W) q_C (a_Pi psi0 A B) (a_Type s) /\
    DefEq (PC W) q_C (a_Pi psi0 A B) T.
Proof.
  intros. inv_ind H.
  - edestruct IHTyping1 as [B' [s' [L [h1 [h2 h3]]]]]; eauto.
    exists B', s', L. repeat split; auto. eapply Eq_Trans; eauto.
  - exists B, s, L. repeat split; auto. eapply DefEq_refl_ty; eauto.
Qed.

Lemma Typing_Inj1_inv : forall W psi a T, Typing W psi (a_Inj1 a) T ->
  exists A1 A2 s, Typing W psi a A1 /\ Typing (meet_ctx_l q_C W) q_C (a_Sum A1 A2) (a_Type s) /\
    DefEq (PC W) q_C (a_Sum A1 A2) T.
Proof.
  intros. inv_ind H.
  - edestruct IHTyping1 as [A1 [A2 [s' [h1 [h2 h3]]]]]; eauto.
    exists A1, A2, s'. repeat split; auto. eapply Eq_Trans; eauto.
  - exists A1, A2, s. repeat split; auto. eapply DefEq_refl_ty; eauto.
Qed.

Lemma Typing_Inj2_inv : forall W psi a T, Typing W psi (a_Inj2 a) T ->
  exists A1 A2 s, Typing W psi a A2 /\ Typing (meet_ctx_l q_C W) q_C (a_Sum A1 A2) (a_Type s) /\
    DefEq (PC W) q_C (a_Sum A1 A2) T.
Proof.
  intros. inv_ind H.
  - edestruct IHTyping1 as [A1 [A2 [s' [h1 [h2 h3]]]]]; eauto.
    exists A1, A2, s'. repeat split; auto. eapply Eq_Trans; eauto.
  - exists A1, A2, s. repeat split; auto. eapply DefEq_refl_ty; eauto.
Qed.

Lemma Typing_SPair_inv : forall W psi a1 psi0 a2 T, Typing W psi (a_SPair a1 psi0 a2) T ->
  exists A B s, Typing (meet_ctx_l q_C W) q_C (a_SSigma psi0 A B) (a_Type s) /\
    Typing W (psi0 * psi) a1 A /\ Typing W psi a2 (open_tm_wrt_tm B a1) /\ psi0 <= q_C /\
    DefEq (PC W) q_C (a_SSigma psi0 A B) T.
Proof.
  intros. inv_ind H.
  - edestruct IHTyping1 as [A' [B' [s' [h1 [h2 [h3 [h4 h5]]]]]]]; eauto.
    exists A', B', s'. repeat split; auto. eapply Eq_Trans; eauto.
  - exists A, B, s. repeat split; auto. eapply DefEq_refl_ty; eauto.
Qed.

Lemma Typing_WPair_inv : forall W psi a1 psi0 a2 T, Typing W psi (a_WPair a1 psi0 a2) T ->
  exists A B s, Typing (meet_ctx_l q_C W) q_C (a_WSigma psi0 A B) (a_Type s) /\
    ((Typing W (psi0 * psi) a1 A /\ psi0 <= q_C) \/ (Typing (meet_ctx_l q_C W) q_C a1 A /\ q_C < psi0)) /\
    Typing W psi a2 (open_tm_wrt_tm B a1) /\
    DefEq (PC W) q_C (a_WSigma psi0 A B) T.
Proof.
  intros. inv_ind H.
  - edestruct IHTyping1 as [A' [B' [s' [h1 [h2 [h3 h4]]]]]]; eauto.
    exists A', B', s'. repeat split; auto. eapply Eq_Trans; eauto.
  - exists A, B, s. repeat split; auto. eapply DefEq_refl_ty; eauto.
  - exists A, B, s. repeat split; auto. eapply DefEq_refl_ty; eauto.
Qed.


Lemma sort_reg_type : forall W s, uniq W -> exists s', Typing (meet_ctx_l q_C W) q_C (a_Type s) (a_Type s').
Proof. intros. destruct (sort_regularity s) as [s' h]. exists s'. apply T_Type; auto. Qed.

Lemma Typing_regularity : forall W psi a A, Typing W psi a A -> Ctx W ->
  exists s, Typing (meet_ctx_l q_C W) q_C A (a_Type s).
Proof.
  induction 1; intros HC; try solve [eapply sort_reg_type; eauto]; try solve [eexists; eauto].
  - eapply Ctx_binds; eauto.
  - destruct (IHTyping1 HC) as [s0 Hs]. apply Typing_Pi_inv in Hs. destruct Hs as [s1 [s2 [L [_ Hb]]]].
    exists s2. eapply Typing_open_type; eauto. intros. eapply Typing_meet; eauto.
    rewrite meet_meet_C. eapply Typing_meet; eauto.
  - destruct (IHTyping1 HC) as [s0 Hs]. apply Typing_Pi_inv in Hs. destruct Hs as [s1 [s2 [L [_ Hb]]]].
    exists s2. eapply Typing_open_type; eauto.
  - exists s. eapply Typing_open_type; eauto. intros. eapply Typing_meet; eauto. rewrite meet_meet_C. eapply Typing_meet; eauto.
  - destruct (IHTyping HC) as [s0 Hs]. apply Typing_SSigma_inv in Hs. destruct Hs as [s1 [s2 [L [Ha _]]]].
    eauto.
  - destruct (IHTyping HC) as [s0 Hs]. apply Typing_SSigma_inv in Hs. destruct Hs as [s1 [s2 [L [Ha Hb]]]].
    exists s2. eapply Typing_open_type; eauto.
    intros. eapply T_Proj1; eauto. eapply Typing_meet; eauto.
    rewrite meet_meet_C. eapply T_Proj1; eauto. eapply Typing_meet; eauto.
  - exists s. eapply Typing_open_type; eauto. intros. eapply Typing_meet; eauto. rewrite meet_meet_C. eapply Typing_meet; eauto.
  - exists star. eapply T_TmUnit; auto.
Qed.

Lemma DefEq_open_cong : forall (L:atoms) P phi B a1 a2,
  (forall x, x `notin` L -> Grade (x ~ phi ++ P) phi (open_tm_wrt_tm B (a_Var_f x))) ->
  DefEq P phi a1 a2 -> DefEq P phi (open_tm_wrt_tm B a1) (open_tm_wrt_tm B a2).
Proof.
  intros. eapply Eq_PiSnd with (psi0 := q_Bot) (A1 := a_TyUnit) (A2 := a_TyUnit); eauto.
  apply Eq_Refl. eapply (G_Pi L); eauto. constructor. eapply Grade_uniq. eapply DefEq_Grade1; eauto.
Qed.

Lemma Typing_Grade_C : forall W psi a A, Typing W psi a A -> Grade (PC W) q_C a.
Proof. intros. unfold PC. eapply Typing_Grade. eapply Typing_meet; eauto. Qed.

Lemma Typing_Grade_PC : forall W a A, Typing (meet_ctx_l q_C W) q_C a A -> Grade (PC W) q_C a.
Proof. intros. unfold PC. eapply Typing_Grade. eauto. Qed.

Lemma Typing_conv_meet : forall W a A B s, Typing (meet_ctx_l q_C W) q_C a A -> DefEq (PC W) q_C A B ->
  Typing (meet_ctx_l q_C W) q_C B (a_Type s) -> Typing (meet_ctx_l q_C W) q_C a B.
Proof. intros. eapply T_Conv; eauto; rewrite meet_meet_C; auto. Qed.

Lemma q_join_C_nleq : forall psi0 psi, q_C < psi0 -> ~ (psi0 * psi <= q_C).
Proof. intros. intro h. eapply q_lt_nleq; eauto. eapply q_leq_trans; [apply q_join_upper1 | eauto]. Qed.



Lemma open_Inj_eq : forall (L:atoms) B1 B a0 (f : tm -> tm),
  (forall x, x `notin` L -> open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B (f (a_Var_f x))) ->
  (forall u x v, subst_tm u x (f v) = f (subst_tm u x v)) ->
  lc_tm a0 ->
  open_tm_wrt_tm B1 a0 = open_tm_wrt_tm B (f a0).
Proof.
  intros. pick fresh x.
  rewrite (@subst_intro B1 a0 x); auto. rewrite H; auto.
  rewrite subst_open; auto. rewrite subst_fresh; auto. rewrite H0. simpl.
  dest_if; [auto | congruence].
Qed.

Theorem Typing_preservation :
  forall W psi a A, Typing W psi a A -> Ctx W ->
  forall b, Step a b -> Typing W psi b A.
Proof.
  intros W psi a A H. induction H; intros HC b0 Hs; try solve [inversion Hs].
  - (* Conv *) eapply T_Conv; eauto.
  - (* App *)
    assert (HT : Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a)) by (eapply T_App; eauto).
    destruct (Typing_regularity HT HC) as [sR HR].
    inversion Hs; subst.
    + eapply T_App; eauto.
    + apply Typing_Abs_inv in H. destruct H as [B' [s [L [Hbody [HPi HEq]]]]].
      pose proof HPi as HPi'. apply Typing_Pi_inv in HPi'. destruct HPi' as [s1 [s2 [L2 [HA' _]]]].
      assert (Ha' : Typing W (psi0 * psi) a A0).
      { eapply T_Conv; eauto. apply Eq_Sym. eapply Eq_PiFst; eauto. }
      assert (Hb : Typing W psi (open_tm_wrt_tm a0 a) (open_tm_wrt_tm B' a)).
      { eapply Typing_open; eauto. eapply Typing_meet; eauto. }
      eapply T_Conv; eauto. eapply Eq_PiSnd; eauto. apply Eq_Refl. eapply Typing_Grade_C; eauto.
  - (* AppIrrel *)
    assert (HT : Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a)) by (eapply T_AppIrrel; eauto).
    destruct (Typing_regularity HT HC) as [sR HR].
    inversion Hs; subst.
    + eapply T_AppIrrel; eauto.
    + apply Typing_Abs_inv in H. destruct H as [B' [s [L [Hbody [HPi HEq]]]]].
      pose proof HPi as HPi'. apply Typing_Pi_inv in HPi'. destruct HPi' as [s1 [s2 [L2 [HA' _]]]].
      assert (Ha' : Typing (meet_ctx_l q_C W) q_C a A0).
      { eapply Typing_conv_meet; eauto. apply Eq_Sym. eapply Eq_PiFst; eauto. }
      assert (Hb : Typing W psi (open_tm_wrt_tm a0 a) (open_tm_wrt_tm B' a)).
      { eapply Typing_open; eauto. intro h. exfalso. eapply q_join_C_nleq; eauto. }
      eapply T_Conv; eauto. eapply Eq_PiSnd; eauto. apply Eq_Refl. eapply Typing_Grade_PC; eauto.
  - (* LetPair *)
    assert (HT : Typing W psi (a_LetPair psi0 a c) (open_tm_wrt_tm C a)) by (eapply T_LetPair; eauto).
    destruct (Typing_regularity HT HC) as [sR HR].
    destruct (Typing_regularity H1 HC) as [sW HW]. apply Typing_WSigma_inv in HW.
    destruct HW as [sA [sB [L3 [HA HB]]]].
    assert (HgC : forall x, x `notin` L -> Grade (x ~ q_C ++ PC W) q_C (open_tm_wrt_tm C (a_Var_f x))).
    { intros. specialize (H x H4). apply Typing_Grade in H. rewrite labels_app, labels_one in H. auto. }
    inversion Hs; subst.
    + eapply T_Conv with (A := open_tm_wrt_tm C a'); eauto.
      * eapply (T_LetPair L); eauto.
      * eapply DefEq_open_cong; eauto. apply Eq_Sym. apply Eq_Beta; eauto using Typing_Grade_C.
    + apply Typing_WPair_inv in H1. destruct H1 as [A' [B' [s' [HWS [Ha1 [Ha2 HEq]]]]]].
      assert (Ha1' : (psi0 * psi <= q_C -> Typing W (psi0 * psi) a1 A) /\ Typing (meet_ctx_l q_C W) q_C a1 A).
      { destruct Ha1 as [[h1 h2]|[h1 h2]].
        - assert (Typing W (psi0 * psi) a1 A) by (eapply T_Conv; eauto; eapply Eq_WSigmaFst; eauto).
          split; auto. eapply Typing_meet; eauto.
        - split. intro h; exfalso; eapply q_join_C_nleq; eauto.
          eapply Typing_conv_meet; eauto. eapply Eq_WSigmaFst; eauto. }
      destruct Ha1' as [Ha1r Ha1m].
      assert (lc_tm a1) by (eapply Grade_lc; eapply Typing_Grade_PC; eauto).
      pick fresh x for (L \u L3 \u fv_tm c \u fv_tm B \u fv_tm C \u fv_tm A \u fv_ctx W \u dom W \u fv_tm a1 \u fv_tm a2).
      pick fresh y for (L \u {{x}} \u fv_tm C \u fv_tm a1 \u fv_tm a2 \u fv_tm B).
      assert (Hyx : y <> x) by fsetdec.
      assert (Hc := H2 x ltac:(fsetdec) y ltac:(fsetdec)).
      eapply Typing_subst1 with (a := a1) in Hc; eauto.
      rewrite <- (@subst_intro c a1 x) in Hc; [|fsetdec]. simpl in Hc.
      rewrite <- (@subst_intro B a1 x) in Hc; [|fsetdec].
      rewrite subst_close_lc in Hc by (auto; fsetdec).
      rewrite subst_open in Hc; auto. rewrite (@subst_fresh C) in Hc; [|fsetdec]. simpl in Hc.
      repeat match type of Hc with context [if ?d then _ else _] => destruct d; try congruence end.
      eapply Typing_eq.
      * eapply T_App with (psi0 := q_Bot) (A := open_tm_wrt_tm B a1); [exact Hc | | apply q_Bot_least].
        rewrite q_join_leq_eq; [|apply q_Bot_least].
        eapply T_Conv with (A := open_tm_wrt_tm B' a1); [exact Ha2 | | ].
        -- eapply Eq_WSigmaSnd; eauto. eapply Typing_Grade_PC; eauto.
        -- eapply Typing_open_type; eauto.
      * reflexivity.
      * rewrite open_close.
        -- rewrite subst_open; auto. rewrite (@subst_fresh C); [|fsetdec]. simpl.
           rewrite (@subst_fresh a1); [|fsetdec].
           repeat match goal with |- context [if ?d then _ else _] => destruct d; try congruence end.
        -- eapply lc_open_var. eapply Grade_lc. eapply (HgC x). fsetdec. constructor; auto. constructor.
  - (* Proj1 *)
    assert (HT : Typing W psi (a_Proj1 psi0 a) A) by (eapply T_Proj1; eauto).
    destruct (Typing_regularity HT HC) as [sR HR].
    inversion Hs; subst.
    + eapply T_Proj1; eauto.
    + apply Typing_SPair_inv in H. destruct H as [A' [B' [s' [HSS [Ha1 [Ha2 [Hle HEq]]]]]]].
      rewrite q_join_leq_eq in Ha1; auto.
      eapply T_Conv; eauto. eapply Eq_SSigmaFst; eauto.
  - (* Proj2 *)
    assert (HT : Typing W psi (a_Proj2 psi0 a) (open_tm_wrt_tm B (a_Proj1 psi0 a))) by (eapply T_Proj2; eauto).
    destruct (Typing_regularity HT HC) as [sR HR].
    destruct (Typing_regularity H HC) as [sS HS]. apply Typing_SSigma_inv in HS.
    destruct HS as [s1 [s2 [L3 [HA HB]]]].
    assert (HgB : forall x, x `notin` L3 -> Grade (x ~ q_C ++ PC W) q_C (open_tm_wrt_tm B (a_Var_f x))).
    { intros. specialize (HB x H1). apply Typing_Grade in HB. rewrite labels_app, labels_one in HB. auto. }
    inversion Hs; subst.
    + eapply T_Conv; eauto.
      * eapply T_Proj2; eauto.
      * eapply DefEq_open_cong; eauto. eapply Eq_Proj1; auto. apply Eq_Sym.
        apply Eq_Beta; eauto using Typing_Grade_C.
    + pose proof H as HSP. apply Typing_SPair_inv in H. destruct H as [A' [B' [s' [HSS [Ha1 [Ha2 [Hle HEq]]]]]]].
      eapply T_Conv; [exact Ha2 | | eauto].
      eapply Eq_Trans.
      * eapply Eq_SSigmaSnd; eauto. apply Eq_Refl. eapply Typing_Grade_C; eauto.
      * eapply DefEq_open_cong; eauto. apply Eq_Sym. apply Eq_Beta.
        -- eapply Typing_Grade_PC. eapply T_Proj1; eauto. eapply Typing_meet; eauto.
        -- apply S_Proj1Beta; auto.
        -- eapply Typing_Grade_C; eauto.
  - (* Case *)
    assert (HT : Typing W psi (a_Case psi0 a b1 b2) (open_tm_wrt_tm B a)) by (eapply (T_Case L); eauto).
    destruct (Typing_regularity HT HC) as [sR HR].
    assert (HgB : forall x, x `notin` L -> Grade (x ~ q_C ++ PC W) q_C (open_tm_wrt_tm B (a_Var_f x))).
    { intros x Hx. specialize (H x Hx). apply Typing_Grade in H. rewrite labels_app, labels_one in H. auto. }
    assert (Hp0 : psi0 <= q_C) by (eapply q_leq_trans; eauto).
    inversion Hs; subst.
    + eapply T_Conv; eauto.
      * eapply (T_Case L); eauto.
      * eapply DefEq_open_cong; eauto. apply Eq_Sym. apply Eq_Beta; eauto using Typing_Grade_C.
    + destruct (Typing_regularity H1 HC) as [sS HS]. apply Typing_Sum_inv in HS.
      destruct HS as [sA [HA1 HA2]].
      apply Typing_Inj1_inv in H1. destruct H1 as [A1' [A2' [s' [Ha0 [HSum HEq]]]]].
      assert (Ha0' : Typing W psi a0 A1) by (eapply T_Conv; eauto; eapply Eq_SumFst; eauto).
      eapply Typing_eq with (b := a_App b1 psi0 a0).
      * eapply T_App; eauto. rewrite q_join_leq_eq; auto.
      * reflexivity.
      * eapply open_Inj_eq; eauto. all: try (intros; reflexivity).
    + destruct (Typing_regularity H1 HC) as [sS HS]. apply Typing_Sum_inv in HS.
      destruct HS as [sA [HA1 HA2]].
      apply Typing_Inj2_inv in H1. destruct H1 as [A1' [A2' [s' [Ha0 [HSum HEq]]]]].
      assert (Ha0' : Typing W psi a0 A2) by (eapply T_Conv; eauto; eapply Eq_SumSnd; eauto).
      eapply Typing_eq with (b := a_App b2 psi0 a0).
      * eapply T_App; eauto. rewrite q_join_leq_eq; auto.
      * reflexivity.
      * eapply open_Inj_eq; eauto. all: try (intros; reflexivity).
Qed.


(** Part 2: consistency of definitional equality via erasure and
    confluence of parallel reduction.  This gives canonical forms and
    hence [Typing_progress]. *)


Unset Implicit Arguments.
Inductive Par : tm -> tm -> Prop :=
 | Par_Var : forall x, Par (a_Var_f x) (a_Var_f x)
 | Par_Type : forall s, Par (a_Type s) (a_Type s)
 | Par_TyUnit : Par a_TyUnit a_TyUnit
 | Par_TmUnit : Par a_TmUnit a_TmUnit
 | Par_Pi : forall (L:atoms) psi A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Pi psi A B) (a_Pi psi A' B')
 | Par_Abs : forall (L:atoms) psi A A' b b', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par (a_Abs psi A b) (a_Abs psi A' b')
 | Par_App : forall a a' psi b b', Par a a' -> Par b b' -> Par (a_App a psi b) (a_App a' psi b')
 | Par_Beta : forall (L:atoms) psi A A' b b' a a', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par a a' -> Par (a_App (a_Abs psi A b) psi a) (open_tm_wrt_tm b' a')
 | Par_Sum : forall A A' B B', Par A A' -> Par B B' -> Par (a_Sum A B) (a_Sum A' B')
 | Par_Inj1 : forall a a', Par a a' -> Par (a_Inj1 a) (a_Inj1 a')
 | Par_Inj2 : forall a a', Par a a' -> Par (a_Inj2 a) (a_Inj2 a')
 | Par_Case : forall psi a a' b1 b1' b2 b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi a b1 b2) (a_Case psi a' b1' b2')
 | Par_Case1Beta : forall psi a a' b1 b1' b2 b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi (a_Inj1 a) b1 b2) (a_App b1' psi a')
 | Par_Case2Beta : forall psi a a' b1 b1' b2 b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi (a_Inj2 a) b1 b2) (a_App b2' psi a')
 | Par_WSigma : forall (L:atoms) psi A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_WSigma psi A B) (a_WSigma psi A' B')
 | Par_WPair : forall a a' psi b b', Par a a' -> Par b b' -> Par (a_WPair a psi b) (a_WPair a' psi b')
 | Par_LetPair : forall (L:atoms) psi a a' b b', Par a a' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par (a_LetPair psi a b) (a_LetPair psi a' b')
 | Par_LetPairBeta : forall (L:atoms) psi a1 a1' a2 a2' b b', Par a1 a1' -> Par a2 a2' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     Par (a_LetPair psi (a_WPair a1 psi a2) b) (a_App (open_tm_wrt_tm b' a1') q_Bot a2')
 | Par_SSigma : forall (L:atoms) psi A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_SSigma psi A B) (a_SSigma psi A' B')
 | Par_SPair : forall a a' psi b b', Par a a' -> Par b b' -> Par (a_SPair a psi b) (a_SPair a' psi b')
 | Par_Proj1 : forall psi a a', Par a a' -> Par (a_Proj1 psi a) (a_Proj1 psi a')
 | Par_Proj2 : forall psi a a', Par a a' -> Par (a_Proj2 psi a) (a_Proj2 psi a')
 | Par_Proj1Beta : forall psi a1 a1' a2 a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj1 psi (a_SPair a1 psi a2)) a1'
 | Par_Proj2Beta : forall psi a1 a1' a2 a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj2 psi (a_SPair a1 psi a2)) a2'.

Set Implicit Arguments.
#[global] Hint Constructors Par : core.

Ltac destr_conj := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma Par_lc : forall a b, Par a b -> lc_tm a /\ lc_tm b.
Proof.
  induction 1; destr_conj; split; auto using lc_tm;
  repeat match goal with H : forall x, x `notin` ?L -> _ /\ _ |- _ =>
    pose proof (fun x h => proj1 (H x h)); pose proof (fun x h => proj2 (H x h)); clear H end;
  try (constructor; auto; intro; eapply lc_cofinite; eauto; fail).
  all: try (constructor; auto; constructor; auto; intro; eapply lc_cofinite; eauto; fail).
  all: try (apply lc_open_deg; auto; eapply lc_cofinite_deg; eauto).
  all: try (constructor; auto; apply lc_open_deg; auto; eapply lc_cofinite_deg; eauto).
  all: constructor; [constructor; auto | intro; eapply lc_cofinite; eauto].
Qed.

Lemma Par_lc1 : forall a b, Par a b -> lc_tm a.
Proof. intros. apply Par_lc in H. tauto. Qed.
Lemma Par_lc2 : forall a b, Par a b -> lc_tm b.
Proof. intros. apply Par_lc in H. tauto. Qed.
#[global] Hint Resolve Par_lc1 Par_lc2 : core.

Lemma Par_refl : forall a, lc_tm a -> Par a a.
Proof.
  induction 1; eauto.
  all: eapply (Par_Pi {}) || eapply (Par_Abs {}) || eapply (Par_WSigma {}) || eapply (Par_LetPair {}) || eapply (Par_SSigma {}); eauto.
  Unshelve. all: exact {}.
Qed.
#[global] Hint Resolve Par_refl : core.

Lemma Par_subst : forall t t' u u' x, Par t t' -> Par u u' ->
  Par (subst_tm u x t) (subst_tm u' x t').
Proof.
  intros t t' u u' x H Hu.
  assert (lc_tm u) by eauto. assert (lc_tm u') by eauto.
  induction H; simpl.
  all: try solve [econstructor; eauto].
  all: try (dest_if; auto).
  all: try solve [let L := gather_atoms in econstructor; eauto; instantiate (1 := L); intros;
                  rewrite <- !subst_open_var; auto; fsetdec].
  - rewrite subst_open; auto. let L := gather_atoms in eapply (Par_Beta L); eauto.
    intros. rewrite <- !subst_open_var; auto; fsetdec.
  - rewrite subst_open; auto. let L := gather_atoms in eapply (Par_LetPairBeta L); eauto.
    intros. rewrite <- !subst_open_var; auto; fsetdec.
Qed.

Lemma Par_open : forall (L:atoms) b b' u u',
  (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Par u u' -> Par (open_tm_wrt_tm b u) (open_tm_wrt_tm b' u').
Proof.
  intros. pick fresh x.
  rewrite (@subst_intro b u x), (@subst_intro b' u' x); auto.
  apply Par_subst; auto.
Qed.

Lemma Par_close_body : forall x B1 d, x `notin` fv_tm B1 -> Par (open_tm_wrt_tm B1 (a_Var_f x)) d ->
  forall y, Par (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x d) (a_Var_f y)).
Proof.
  intros. rewrite open_close; eauto. rewrite (@subst_intro B1 (a_Var_f y) x); auto.
  apply Par_subst; auto.
Qed.

Lemma binder_join : forall (L1 L2:atoms) B B1 B2,
  (forall x, x `notin` L1 -> forall c, Par (open_tm_wrt_tm B (a_Var_f x)) c ->
     exists d, Par (open_tm_wrt_tm B1 (a_Var_f x)) d /\ Par c d) ->
  (forall x, x `notin` L2 -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  exists B3, (forall x, Par (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B3 (a_Var_f x))) /\
             (forall x, Par (open_tm_wrt_tm B2 (a_Var_f x)) (open_tm_wrt_tm B3 (a_Var_f x))).
Proof.
  intros. pick fresh x for (L1 \u L2 \u fv_tm B \u fv_tm B1 \u fv_tm B2).
  destruct (H x ltac:(fsetdec) _ (H0 x ltac:(fsetdec))) as [d [h1 h2]].
  exists (close_tm_wrt_tm x d). split; intros; apply Par_close_body; auto.
Qed.

Ltac dia_ih :=
  repeat match goal with
  | IH : forall c, Par ?t c -> exists d, _ , H : Par ?t ?c0 |- _ =>
      let d := fresh "d" in let h1 := fresh "h" in let h2 := fresh "h" in
      destruct (IH _ H) as [d [h1 h2]]; clear IH
  | IH : forall x, x `notin` ?L1 -> forall c, Par (open_tm_wrt_tm ?B (a_Var_f x)) c -> _,
    H : forall x, x `notin` ?L2 -> Par (open_tm_wrt_tm ?B (a_Var_f x)) (open_tm_wrt_tm ?B2 (a_Var_f x)) |- _ =>
      let d := fresh "B" in let h1 := fresh "h" in let h2 := fresh "h" in
      destruct (@binder_join _ _ _ _ _ IH H) as [d [h1 h2]]; clear IH
  end.

Lemma Par_Abs_inv : forall psi A b c, Par (a_Abs psi A b) c ->
  exists A' b' (L:atoms), c = a_Abs psi A' b' /\ Par A A' /\
    (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))).
Proof. intros. inversion H; subst. eauto 10. Qed.
Lemma Par_Inj1_inv : forall a c, Par (a_Inj1 a) c -> exists a', c = a_Inj1 a' /\ Par a a'.
Proof. intros. inversion H; subst. eauto. Qed.
Lemma Par_Inj2_inv : forall a c, Par (a_Inj2 a) c -> exists a', c = a_Inj2 a' /\ Par a a'.
Proof. intros. inversion H; subst. eauto. Qed.
Lemma Par_WPair_inv : forall a1 psi a2 c, Par (a_WPair a1 psi a2) c ->
  exists a1' a2', c = a_WPair a1' psi a2' /\ Par a1 a1' /\ Par a2 a2'.
Proof. intros. inversion H; subst. eauto 10. Qed.
Lemma Par_SPair_inv : forall a1 psi a2 c, Par (a_SPair a1 psi a2) c ->
  exists a1' a2', c = a_SPair a1' psi a2' /\ Par a1 a1' /\ Par a2 a2'.
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma Par_Abs_inv2 : forall psi A b A' b', Par (a_Abs psi A b) (a_Abs psi A' b') ->
  Par A A' /\ exists (L:atoms), forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x)).
Proof. intros. inversion H; subst. eauto. Qed.
Lemma Par_Inj1_inv2 : forall a a', Par (a_Inj1 a) (a_Inj1 a') -> Par a a'.
Proof. intros. inversion H; subst. eauto. Qed.
Lemma Par_Inj2_inv2 : forall a a', Par (a_Inj2 a) (a_Inj2 a') -> Par a a'.
Proof. intros. inversion H; subst. eauto. Qed.
Lemma Par_WPair_inv2 : forall a1 psi a2 b1 b2, Par (a_WPair a1 psi a2) (a_WPair b1 psi b2) -> Par a1 b1 /\ Par a2 b2.
Proof. intros. inversion H; subst. eauto. Qed.
Lemma Par_SPair_inv2 : forall a1 psi a2 b1 b2, Par (a_SPair a1 psi a2) (a_SPair b1 psi b2) -> Par a1 b1 /\ Par a2 b2.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma Par_open' : forall b b' u u',
  (forall x, Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Par u u' -> Par (open_tm_wrt_tm b u) (open_tm_wrt_tm b' u').
Proof. intros. eapply (@Par_open {}); auto. Qed.

Lemma Par_diamond : forall a b, Par a b -> forall c, Par a c -> exists d, Par b d /\ Par c d.
Proof.
  induction 1; intros c Hc; inversion Hc; subst;
  try solve [dia_ih; eexists; split; econstructor; eauto].
  - (* App x Beta *)
    destruct (Par_Abs_inv H) as [A1 [b1 [L1 [-> [HA1 Hb1]]]]].
    destruct (IHPar1 (a_Abs psi A' b'0)) as [d1 [h1 h2]]. { eapply Par_Abs; eauto. }
    destruct (Par_Abs_inv h2) as [A3 [b3 [L3 [-> [HA3 Hb3]]]]].
    apply Par_Abs_inv2 in h1. destruct h1 as [h1 [L4 Hb4]].
    destruct (IHPar2 _ H7) as [d2 [h3 h4]].
    exists (open_tm_wrt_tm b3 d2). split.
    + eapply Par_Beta; eauto.
    + eapply Par_open; eauto.
  - (* Beta x App *)
    destruct (Par_Abs_inv H7) as [A2 [b2 [L2 [-> [HA2 Hb2]]]]].
    destruct (@binder_join _ _ _ _ _ H1 Hb2) as [b3 [hb1 hb2]].
    destruct (IHPar1 _ HA2) as [A3 [hA1 hA2]].
    destruct (IHPar2 _ H8) as [d2 [h3 h4]].
    exists (open_tm_wrt_tm b3 d2). split.
    + eapply Par_open'; eauto.
    + eapply Par_Beta; eauto.
  - (* Beta x Beta *)
    destruct (@binder_join _ _ _ _ _ H1 H10) as [b3 [hb1 hb2]].
    destruct (IHPar2 _ H11) as [d2 [h3 h4]].
    exists (open_tm_wrt_tm b3 d2). split; eapply Par_open'; eauto.
  - (* Case x Case1Beta *)
    destruct (Par_Inj1_inv H) as [a1 [-> Ha1]].
    destruct (IHPar1 (a_Inj1 a'0)) as [d [h1 h2]]; [auto|].
    destruct (Par_Inj1_inv h2) as [d0 [-> hd]]. apply Par_Inj1_inv2 in h1.
    destruct (IHPar2 _ H8) as [e1 [h3 h4]]. destruct (IHPar3 _ H9) as [e2 [h5 h6]].
    exists (a_App e1 psi d0). split. eapply Par_Case1Beta; eauto. eapply Par_App; eauto.
  - (* Case x Case2Beta *)
    destruct (Par_Inj2_inv H) as [a1 [-> Ha1]].
    destruct (IHPar1 (a_Inj2 a'0)) as [d [h1 h2]]; [auto|].
    destruct (Par_Inj2_inv h2) as [d0 [-> hd]]. apply Par_Inj2_inv2 in h1.
    destruct (IHPar2 _ H8) as [e1 [h3 h4]]. destruct (IHPar3 _ H9) as [e2 [h5 h6]].
    exists (a_App e2 psi d0). split. eapply Par_Case2Beta; eauto. eapply Par_App; eauto.
  - (* Case1Beta x Case *)
    destruct (Par_Inj1_inv H7) as [a2 [-> Ha2]].
    destruct (IHPar1 _ Ha2) as [d [h1 h2]].
    destruct (IHPar2 _ H8) as [e1 [h3 h4]]. destruct (IHPar3 _ H9) as [e2 [h5 h6]].
    exists (a_App e1 psi d). split. eapply Par_App; eauto. eapply Par_Case1Beta; eauto.
  - (* Case2Beta x Case *)
    destruct (Par_Inj2_inv H7) as [a2 [-> Ha2]].
    destruct (IHPar1 _ Ha2) as [d [h1 h2]].
    destruct (IHPar2 _ H8) as [e1 [h3 h4]]. destruct (IHPar3 _ H9) as [e2 [h5 h6]].
    exists (a_App e2 psi d). split. eapply Par_App; eauto. eapply Par_Case2Beta; eauto.
  - (* LetPair x LetPairBeta *)
    destruct (Par_WPair_inv H) as [c1 [c2 [-> [Hc1 Hc2]]]].
    destruct (IHPar (a_WPair a1' psi a2')) as [d [h1 h2]]; [auto|].
    destruct (Par_WPair_inv h2) as [d1 [d2 [-> [hd1 hd2]]]]. apply Par_WPair_inv2 in h1. destruct h1.
    destruct (@binder_join _ _ _ _ _ H1 H8) as [b3 [hb1 hb2]].
    exists (a_App (open_tm_wrt_tm b3 d1) q_Bot d2). split.
    + eapply Par_LetPairBeta; eauto.
    + eapply Par_App; eauto. eapply Par_open'; eauto.
  - (* LetPairBeta x LetPair *)
    destruct (Par_WPair_inv H7) as [c1 [c2 [-> [Hc1 Hc2]]]].
    destruct (IHPar1 _ Hc1) as [d1 [h1 h2]]. destruct (IHPar2 _ Hc2) as [d2 [h3 h4]].
    destruct (@binder_join _ _ _ _ _ H2 H8) as [b3 [hb1 hb2]].
    exists (a_App (open_tm_wrt_tm b3 d1) q_Bot d2). split.
    + eapply Par_App; eauto. eapply Par_open'; eauto.
    + eapply Par_LetPairBeta; eauto.
  - (* LetPairBeta x LetPairBeta *)
    destruct (IHPar1 _ H9) as [d1 [h1 h2]]. destruct (IHPar2 _ H10) as [d2 [h3 h4]].
    destruct (@binder_join _ _ _ _ _ H2 H11) as [b3 [hb1 hb2]].
    exists (a_App (open_tm_wrt_tm b3 d1) q_Bot d2). split; eapply Par_App; eauto; eapply Par_open'; eauto.
  - (* Proj1 x Proj1Beta *)
    destruct (Par_SPair_inv H) as [c1 [c2 [-> [Hc1 Hc2]]]].
    destruct (IHPar (a_SPair c psi a2')) as [d [h1 h2]]; [auto|].
    destruct (Par_SPair_inv h2) as [d1 [d2 [-> [hd1 hd2]]]]. apply Par_SPair_inv2 in h1. destruct h1.
    exists d1. split; [eapply Par_Proj1Beta; eauto | auto].
  - (* Proj2 x Proj2Beta *)
    destruct (Par_SPair_inv H) as [c1 [c2 [-> [Hc1 Hc2]]]].
    destruct (IHPar (a_SPair a1' psi c)) as [d [h1 h2]]; [auto|].
    destruct (Par_SPair_inv h2) as [d1 [d2 [-> [hd1 hd2]]]]. apply Par_SPair_inv2 in h1. destruct h1.
    exists d2. split; [eapply Par_Proj2Beta; eauto | auto].
  - (* Proj1Beta x Proj1 *)
    destruct (Par_SPair_inv H4) as [c1 [c2 [-> [Hc1 Hc2]]]].
    destruct (IHPar1 _ Hc1) as [d1 [h1 h2]]. destruct (IHPar2 _ Hc2) as [d2 [h3 h4]].
    exists d1. split; [auto | eapply Par_Proj1Beta; eauto].
  - (* Proj1Beta x Proj1Beta *)
    destruct (IHPar1 _ H6) as [d1 [h1 h2]]. exists d1. auto.
  - (* Proj2Beta x Proj2 *)
    destruct (Par_SPair_inv H4) as [c1 [c2 [-> [Hc1 Hc2]]]].
    destruct (IHPar1 _ Hc1) as [d1 [h1 h2]]. destruct (IHPar2 _ Hc2) as [d2 [h3 h4]].
    exists d2. split; [auto | eapply Par_Proj2Beta; eauto].
  - (* Proj2Beta x Proj2Beta *)
    destruct (IHPar2 _ H7) as [d2 [h3 h4]]. exists d2. auto.
  Unshelve. all: exact {}.
Qed.


Unset Implicit Arguments.
Inductive MPar : tm -> tm -> Prop :=
 | mp_refl : forall a, lc_tm a -> MPar a a
 | mp_step : forall a b c, Par a b -> MPar b c -> MPar a c.
Set Implicit Arguments.
#[global] Hint Constructors MPar : core.

Lemma MPar_lc1 : forall a b, MPar a b -> lc_tm a.
Proof. induction 1; eauto. Qed.
Lemma MPar_lc2 : forall a b, MPar a b -> lc_tm b.
Proof. induction 1; eauto. Qed.
#[global] Hint Resolve MPar_lc1 MPar_lc2 : core.

Lemma MPar_trans : forall a b c, MPar a b -> MPar b c -> MPar a c.
Proof. induction 1; intros; eauto. Qed.

Lemma MPar_one : forall a b, Par a b -> MPar a b.
Proof. intros. eapply mp_step; eauto. Qed.
#[global] Hint Resolve MPar_one : core.

Lemma Par_strip : forall a b c, Par a b -> MPar a c -> exists d, MPar b d /\ Par c d.
Proof.
  intros a b c H H0. revert b H. induction H0; intros.
  - exists b. split; eauto.
  - destruct (Par_diamond H1 H) as [e [h1 h2]].
    destruct (IHMPar _ h2) as [d [h3 h4]].
    exists d. split; eauto.
Qed.

Lemma MPar_confluent : forall a b c, MPar a b -> MPar a c -> exists d, MPar b d /\ MPar c d.
Proof.
  intros a b c H. revert c. induction H; intros.
  - exists c. split; eauto.
  - destruct (Par_strip H H1) as [e [h1 h2]].
    destruct (IHMPar _ h1) as [d [h3 h4]].
    exists d. split; eauto.
Qed.

Definition joins a b := exists c, MPar a c /\ MPar b c.

Lemma joins_refl : forall a, lc_tm a -> joins a a.
Proof. intros. exists a. auto. Qed.
Lemma joins_sym : forall a b, joins a b -> joins b a.
Proof. intros a b [c [h1 h2]]. exists c. auto. Qed.
Lemma joins_trans : forall a b c, joins a b -> joins b c -> joins a c.
Proof.
  intros a b c [d [h1 h2]] [e [h3 h4]].
  destruct (MPar_confluent h2 h3) as [f [h5 h6]].
  exists f. split; eapply MPar_trans; eauto.
Qed.
Lemma joins_Par : forall a b, Par a b -> joins a b.
Proof. intros. exists b. split; eauto. Qed.

Lemma MPar_ctx : forall (f : tm -> tm), (forall a b, Par a b -> Par (f a) (f b)) ->
  forall a b, MPar a b -> MPar (f a) (f b).
Proof.
  intros f Hf. induction 1; eauto.
Qed.

Lemma Par_close : forall x u u1, Par u u1 ->
  forall y, Par (open_tm_wrt_tm (close_tm_wrt_tm x u) (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x u1) (a_Var_f y)).
Proof.
  intros. rewrite !open_close; eauto. apply Par_subst; auto.
Qed.

Lemma MPar_subst : forall t t' u u' x, MPar t t' -> MPar u u' -> MPar (subst_tm u x t) (subst_tm u' x t').
Proof.
  intros. apply MPar_trans with (b := subst_tm u x t').
  - apply (@MPar_ctx (fun s => subst_tm u x s)); auto. intros. apply Par_subst; eauto.
  - apply (@MPar_ctx (fun s => subst_tm s x t')); auto. intros. apply Par_subst; eauto.
Qed.

Lemma MPar_open : forall (L:atoms) B B' a a',
  (forall x, x `notin` L -> MPar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  MPar a a' -> MPar (open_tm_wrt_tm B a) (open_tm_wrt_tm B' a').
Proof.
  intros. pick fresh x. rewrite (@subst_intro B a x), (@subst_intro B' a' x); auto.
  apply MPar_subst; auto.
Qed.

(* congruences of MPar, one hole at a time *)
Ltac mctx f := apply (@MPar_ctx f); [intros; eauto using Par_close | auto].

Lemma lc_close_body : forall x t, lc_tm t -> forall y, lc_tm (open_tm_wrt_tm (close_tm_wrt_tm x t) (a_Var_f y)).
Proof. intros. rewrite open_close; auto. apply lc_subst; auto. constructor. Qed.

Lemma joins_binder : forall (L:atoms) B1 B2,
  (forall x, x `notin` L -> joins (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  exists x c, x `notin` fv_tm B1 \u fv_tm B2 /\
    MPar (open_tm_wrt_tm B1 (a_Var_f x)) c /\ MPar (open_tm_wrt_tm B2 (a_Var_f x)) c.
Proof.
  intros. pick fresh x for (L \u fv_tm B1 \u fv_tm B2).
  destruct (H x ltac:(fsetdec)) as [c [h1 h2]]. exists x, c. repeat split; auto.
Qed.

Lemma Par_Pi_close : forall psi A A' x u u', Par A A' -> Par u u' ->
  Par (a_Pi psi A (close_tm_wrt_tm x u)) (a_Pi psi A' (close_tm_wrt_tm x u')).
Proof. intros. apply (@Par_Pi {}); auto. intros. apply Par_close; auto. Qed.
Lemma Par_Abs_close : forall psi A A' x u u', Par A A' -> Par u u' ->
  Par (a_Abs psi A (close_tm_wrt_tm x u)) (a_Abs psi A' (close_tm_wrt_tm x u')).
Proof. intros. apply (@Par_Abs {}); auto. intros. apply Par_close; auto. Qed.
Lemma Par_WSigma_close : forall psi A A' x u u', Par A A' -> Par u u' ->
  Par (a_WSigma psi A (close_tm_wrt_tm x u)) (a_WSigma psi A' (close_tm_wrt_tm x u')).
Proof. intros. apply (@Par_WSigma {}); auto. intros. apply Par_close; auto. Qed.
Lemma Par_SSigma_close : forall psi A A' x u u', Par A A' -> Par u u' ->
  Par (a_SSigma psi A (close_tm_wrt_tm x u)) (a_SSigma psi A' (close_tm_wrt_tm x u')).
Proof. intros. apply (@Par_SSigma {}); auto. intros. apply Par_close; auto. Qed.
Lemma Par_LetPair_close : forall psi A A' x u u', Par A A' -> Par u u' ->
  Par (a_LetPair psi A (close_tm_wrt_tm x u)) (a_LetPair psi A' (close_tm_wrt_tm x u')).
Proof. intros. apply (@Par_LetPair {}); auto. intros. apply Par_close; auto. Qed.

Lemma MPar_binder2 : forall (g : tm -> tm -> tm),
  (forall A A' x u u', Par A A' -> Par u u' -> Par (g A (close_tm_wrt_tm x u)) (g A' (close_tm_wrt_tm x u'))) ->
  forall A A' x u u', MPar A A' -> MPar u u' -> MPar (g A (close_tm_wrt_tm x u)) (g A' (close_tm_wrt_tm x u')).
Proof.
  intros g Hg A A' x u u' H1 H2. apply MPar_trans with (b := g A' (close_tm_wrt_tm x u)).
  - apply (@MPar_ctx (fun s => g s (close_tm_wrt_tm x u))); auto. intros. apply Hg; eauto.
  - apply (@MPar_ctx (fun s => g A' (close_tm_wrt_tm x s))); auto. intros. apply Hg; eauto.
Qed.

Lemma joins_binder_cong : forall (g : tm -> tm -> tm),
  (forall A A' x u u', Par A A' -> Par u u' -> Par (g A (close_tm_wrt_tm x u)) (g A' (close_tm_wrt_tm x u'))) ->
  forall (L:atoms) A1 A2 B1 B2, joins A1 A2 ->
  (forall x, x `notin` L -> joins (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  joins (g A1 B1) (g A2 B2).
Proof.
  intros g Hg L A1 A2 B1 B2 [a [h1 h2]] HB.
  destruct (@joins_binder _ _ _ HB) as [x [c [Fr [h3 h4]]]].
  exists (g a (close_tm_wrt_tm x c)). split.
  - rewrite <- (@close_open_rec B1 0 x); [|fsetdec]. apply MPar_binder2; auto.
  - rewrite <- (@close_open_rec B2 0 x); [|fsetdec]. apply MPar_binder2; auto.
Qed.

Lemma MPar_cong2 : forall (g : tm -> tm -> tm),
  (forall a a' b b', Par a a' -> Par b b' -> Par (g a b) (g a' b')) ->
  forall a a' b b', MPar a a' -> MPar b b' -> MPar (g a b) (g a' b').
Proof.
  intros g Hg a a' b b' H1 H2. apply MPar_trans with (b := g a' b).
  - apply (@MPar_ctx (fun s => g s b)); auto. intros. apply Hg; eauto.
  - apply (@MPar_ctx (fun s => g a' s)); auto. intros. apply Hg; eauto.
Qed.

Lemma joins_cong2 : forall (g : tm -> tm -> tm),
  (forall a a' b b', Par a a' -> Par b b' -> Par (g a b) (g a' b')) ->
  forall a1 a2 b1 b2, joins a1 a2 -> joins b1 b2 -> joins (g a1 b1) (g a2 b2).
Proof.
  intros g Hg a1 a2 b1 b2 [a [h1 h2]] [b [h3 h4]]. exists (g a b). split; apply MPar_cong2; auto.
Qed.

Lemma joins_cong1 : forall (g : tm -> tm),
  (forall a a', Par a a' -> Par (g a) (g a')) ->
  forall a1 a2, joins a1 a2 -> joins (g a1) (g a2).
Proof.
  intros g Hg a1 a2 [a [h1 h2]]. exists (g a). split; apply MPar_ctx; auto.
Qed.

Lemma joins_cong3 : forall (g : tm -> tm -> tm -> tm),
  (forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (g a b c) (g a' b' c')) ->
  forall a1 a2 b1 b2 c1 c2, joins a1 a2 -> joins b1 b2 -> joins c1 c2 -> joins (g a1 b1 c1) (g a2 b2 c2).
Proof.
  intros g Hg a1 a2 b1 b2 c1 c2 [a [h1 h2]] [b [h3 h4]] [c [h5 h6]].
  assert (forall x y z x' y' z', MPar x x' -> MPar y y' -> MPar z z' -> MPar (g x y z) (g x' y' z')).
  { intros. apply MPar_trans with (b := g x' y z).
    apply (@MPar_ctx (fun s => g s y z)); auto. intros. apply Hg; eauto.
    apply (@MPar_cong2 (fun s t => g x' s t)); auto. intros. apply Hg; eauto. }
  exists (g a b c). split; auto.
Qed.

(* inversions *)
Lemma MPar_Pi_inv : forall psi A B t, MPar (a_Pi psi A B) t ->
  exists A' B' (L:atoms), t = a_Pi psi A' B' /\ MPar A A' /\
    forall x, x `notin` L -> MPar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. remember (a_Pi psi A B) as s. revert psi A B Heqs. induction H; intros; subst.
  - inversion H; subst. exists A, B, {}. repeat split; auto.
  - inversion H; subst. destruct (IHMPar _ _ _ Logic.eq_refl) as [A2 [B2 [L2 [-> [h1 h2]]]]].
    exists A2, B2, (L \u L2). repeat split; eauto.
Qed.
Lemma MPar_WSigma_inv : forall psi A B t, MPar (a_WSigma psi A B) t ->
  exists A' B' (L:atoms), t = a_WSigma psi A' B' /\ MPar A A' /\
    forall x, x `notin` L -> MPar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. remember (a_WSigma psi A B) as s. revert psi A B Heqs. induction H; intros; subst.
  - inversion H; subst. exists A, B, {}. repeat split; auto.
  - inversion H; subst. destruct (IHMPar _ _ _ Logic.eq_refl) as [A2 [B2 [L2 [-> [h1 h2]]]]].
    exists A2, B2, (L \u L2). repeat split; eauto.
Qed.
Lemma MPar_SSigma_inv : forall psi A B t, MPar (a_SSigma psi A B) t ->
  exists A' B' (L:atoms), t = a_SSigma psi A' B' /\ MPar A A' /\
    forall x, x `notin` L -> MPar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. remember (a_SSigma psi A B) as s. revert psi A B Heqs. induction H; intros; subst.
  - inversion H; subst. exists A, B, {}. repeat split; auto.
  - inversion H; subst. destruct (IHMPar _ _ _ Logic.eq_refl) as [A2 [B2 [L2 [-> [h1 h2]]]]].
    exists A2, B2, (L \u L2). repeat split; eauto.
Qed.
Lemma MPar_Sum_inv : forall A B t, MPar (a_Sum A B) t ->
  exists A' B', t = a_Sum A' B' /\ MPar A A' /\ MPar B B'.
Proof.
  intros. remember (a_Sum A B) as s. revert A B Heqs. induction H; intros; subst.
  - inversion H; subst. exists A, B. repeat split; auto.
  - inversion H; subst. destruct (IHMPar _ _ Logic.eq_refl) as [A2 [B2 [-> [h1 h2]]]].
    exists A2, B2. repeat split; eauto.
Qed.


Fixpoint er (phi : grade) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (er phi A) (er phi B)
  | a_Abs psi A b => a_Abs psi (if q_leb q_Top phi then er phi A else a_TmUnit) (er phi b)
  | a_App a psi b => a_App (er phi a) psi (if q_leb psi phi then er phi b else a_TmUnit)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => a_Var_f x
  | a_Sum A B => a_Sum (er phi A) (er phi B)
  | a_Inj1 a => a_Inj1 (er phi a)
  | a_Inj2 a => a_Inj2 (er phi a)
  | a_Case psi a b1 b2 => a_Case psi (er phi a) (er phi b1) (er phi b2)
  | a_WSigma psi A B => a_WSigma psi (er phi A) (er phi B)
  | a_WPair a psi b => a_WPair (if q_leb psi phi then er phi a else a_TmUnit) psi (er phi b)
  | a_LetPair psi a b => a_LetPair psi (er phi a) (er phi b)
  | a_SSigma psi A B => a_SSigma psi (er phi A) (er phi B)
  | a_SPair a psi b => a_SPair (if q_leb psi phi then er phi a else a_TmUnit) psi (er phi b)
  | a_Proj1 psi a => a_Proj1 psi (er phi a)
  | a_Proj2 psi a => a_Proj2 psi (er phi a)
  end.

Definition cond (phi phi0 : grade) (t : tm) := if q_leb phi0 phi then er phi t else a_TmUnit.

Ltac dest_leb := repeat match goal with |- context [q_leb ?a ?b] => destruct (q_leb a b) end.

Lemma er_open_rec : forall phi t k u, er phi (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (er phi u) (er phi t).
Proof.
  intros phi t; induction t; intros; simpl; auto;
  repeat match goal with H : forall k u, _ |- _ => rewrite H end; auto.
  all: try (dest_leb; auto).
  lnsimp; auto.
Qed.

Lemma er_open : forall phi t u, er phi (open_tm_wrt_tm t u) = open_tm_wrt_tm (er phi t) (er phi u).
Proof. intros. apply er_open_rec. Qed.

Lemma er_subst : forall phi t u x, er phi (subst_tm u x t) = subst_tm (er phi u) x (er phi t).
Proof.
  intros phi t; induction t; intros; simpl; auto;
  repeat match goal with H : forall u x, _ |- _ => rewrite H end; auto.
  all: try (dest_leb; auto).
  dest_if; auto.
Qed.

Lemma deg_er : forall phi t k, deg k t -> deg k (er phi t).
Proof.
  intros phi t; induction t; intros; simpl in *; destr_conj; repeat split; auto;
  dest_leb; simpl; auto.
Qed.

Lemma lc_er : forall phi t, lc_tm t -> lc_tm (er phi t).
Proof. intros. apply deg_lc. apply deg_er. apply lc_deg. auto. Qed.
#[global] Hint Resolve lc_er : core.

Lemma lc_cond : forall phi phi0 t, lc_tm t -> lc_tm (cond phi phi0 t).
Proof. intros. unfold cond. dest_leb; auto. constructor. Qed.
#[global] Hint Resolve lc_cond : core.

Lemma fv_er : forall phi t, fv_tm (er phi t) [<=] fv_tm t.
Proof.
  intros phi t; induction t; simpl; try fsetdec;
  dest_leb; simpl; try fsetdec.
Qed.

Definition visible (P : econtext) (phi : grade) (t : tm) :=
  forall x, x `in` fv_tm t -> exists g, binds x g P /\ g <= phi.

Lemma visible_binder : forall (L:atoms) P phi g B,
  (forall x, x `notin` L -> visible (x ~ g ++ P) phi (er phi (open_tm_wrt_tm B (a_Var_f x)))) ->
  visible P phi (er phi B).
Proof.
  unfold visible. intros. pick fresh y for (L \u {{x}}).
  destruct (H y ltac:(fsetdec) x) as [g' [h1 h2]].
  - rewrite er_open. apply fv_open_lower. auto.
  - exists g'. split; auto. apply binds_app_1 in h1. destruct h1; auto.
    apply binds_one_iff in H1. destruct H1. subst. fsetdec.
Qed.

Ltac split_union :=
  repeat match goal with H : ?x `in` union _ _ |- _ => apply AtomSetImpl.union_1 in H; destruct H end.

Lemma Grade_er_fv_mut :
  (forall P phi phi0 a, CGrade P phi phi0 a -> visible P phi (cond phi phi0 a)) /\
  (forall P phi a, Grade P phi a -> visible P phi (er phi a)).
Proof.
  apply CGrade_Grade_mutind; intros.
  1: { unfold cond. rewrite i. auto. }
  1: { unfold cond. destruct (q_leb phi0 phi) eqn:E; [exfalso; apply n; auto|].
    unfold visible. simpl. intros. fsetdec. }
  all: unfold visible; intros y Hy; simpl in Hy; split_union.
  all: try fsetdec.
  all: try (match goal with H : visible _ _ _ |- _ => solve [apply H; auto] end).
  all: try solve [eapply visible_binder; eauto].
  all: try solve [unfold cond in *; match goal with H : visible _ _ _ |- _ => apply H; auto end].
  1: { assert (y = x) by fsetdec. subst. eauto. }
  all: unfold cond in *; match goal with Hy : _ `in` _ |- _ => revert Hy end;
       match goal with |- context [q_leb ?a ?b] => destruct (q_leb a b) eqn:E end;
       simpl; intros; try fsetdec;
       match goal with H : visible _ _ (if _ then _ else _) |- _ => rewrite E in H; apply H; auto end.
Qed.

Lemma Grade_er_fv : forall P phi a, Grade P phi a -> visible P phi (er phi a).
Proof. apply Grade_er_fv_mut. Qed.

Lemma er_irrel : forall x psi P phi b, Grade (x ~ psi ++ P) phi b -> ~ (psi <= phi) ->
  x `notin` fv_tm (er phi b).
Proof.
  intros. intro h. destruct (Grade_er_fv H h) as [g [h1 h2]].
  assert (uniq (x ~ psi ++ P)) by eauto.
  apply binds_app_1 in h1. destruct h1 as [h1|h1].
  - apply binds_one_iff in h1. destruct h1; subst. contradiction.
  - assert (x `notin` dom P) by solve_uniq. apply binds_In in h1. contradiction.
Qed.

Lemma er_open_irrel : forall (L:atoms) psi P phi b,
  (forall x, x `notin` L -> Grade (x ~ psi ++ P) phi (open_tm_wrt_tm b (a_Var_f x))) -> ~ (psi <= phi) ->
  forall u v, open_tm_wrt_tm (er phi b) u = open_tm_wrt_tm (er phi b) v.
Proof.
  intros. pick fresh x for (L \u fv_tm b).
  assert (Hx : x `notin` fv_tm (er phi (open_tm_wrt_tm b (a_Var_f x)))) by (eapply er_irrel; eauto).
  rewrite er_open in Hx. simpl in Hx.
  assert (x `notin` fv_tm (er phi b)) by (pose proof (fv_er phi b); fsetdec).
  rewrite (@subst_intro (er phi b) u x), (@subst_intro (er phi b) v x); auto.
  rewrite !subst_fresh; auto.
Qed.

Lemma lc_if_er : forall (bb : bool) phi t, lc_tm t -> lc_tm (if bb then er phi t else a_TmUnit).
Proof. intros. destruct bb; auto. constructor. Qed.
#[global] Hint Resolve lc_if_er : core.

Lemma Step_er : forall a b, Step a b -> forall P phi, Grade P phi a -> Par (er phi a) (er phi b).
Proof.
  induction 1; intros P phi HG; inversion HG; subst; simpl.
  - apply Par_App; eauto.
  - match goal with H : Grade _ _ (a_Abs _ _ _) |- _ => inversion H; subst end.
    assert (Hl : lc_tm (er phi (a_Abs psi A a))) by auto. simpl in Hl. inversion Hl; subst.
    rewrite er_open. destruct (q_leb psi phi) eqn:E.
    + eapply (@Par_Beta {}); eauto.
    + rewrite (@er_open_irrel L psi P phi a ltac:(eauto) ltac:(intro h; rewrite h in E; discriminate) (er phi b) a_TmUnit).
      eapply (@Par_Beta {}); eauto.
  - apply Par_Case; eauto.
  - match goal with H : _ <= phi |- _ => rewrite H end.
    match goal with H : Grade _ _ (a_Inj1 _) |- _ => inversion H; subst end.
    eapply Par_Case1Beta; eauto.
  - match goal with H : _ <= phi |- _ => rewrite H end.
    eapply Par_Case2Beta; eauto.
  - apply Par_Proj1; eauto.
  - apply Par_Proj2; eauto.
  - match goal with H : _ <= phi |- _ => rewrite H end.
    eapply Par_Proj1Beta; eauto.
  - eapply Par_Proj2Beta; eauto.
  - match goal with H : lc_tm (a_LetPair _ _ _) |- _ => inversion H; subst end.
    apply (@Par_LetPair {}); eauto. intros. apply Par_refl.
    replace (a_Var_f x) with (er phi (a_Var_f x)) by reflexivity. rewrite <- er_open. auto.
  - match goal with H : lc_tm (a_LetPair _ _ _) |- _ => inversion H; subst end.
    rewrite (q_Bot_least phi). rewrite er_open.
    assert (Hl : lc_tm (er phi (a_LetPair psi (a_WPair a1 psi a2) b))) by auto. simpl in Hl. inversion Hl; subst.
    match goal with H : Grade _ _ (a_WPair _ _ _) |- _ => inversion H; subst end.
    destruct (q_leb psi phi) eqn:E.
    + eapply (@Par_LetPairBeta {}); eauto.
    + rewrite (@er_open_irrel L psi P phi b ltac:(eauto) ltac:(intro h; rewrite h in E; discriminate) (er phi a1) a_TmUnit).
      eapply (@Par_LetPairBeta {}); eauto.
Qed.

Lemma er_open_var : forall phi B x, er phi (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (er phi B) (a_Var_f x).
Proof. intros. rewrite er_open. reflexivity. Qed.

Ltac jb g :=
  simpl; eapply (@joins_binder_cong g); [intros; eauto using Par_Pi_close, Par_Abs_close, Par_WSigma_close, Par_SSigma_close, Par_LetPair_close | eauto | ];
  let x := fresh "x" in intros x ?; rewrite <- !er_open_var; eauto.

Lemma DefEq_joins_mut :
  (forall P phi phi0 a b, CDefEq P phi phi0 a b -> joins (cond phi phi0 a) (cond phi phi0 b)) /\
  (forall P phi a b, DefEq P phi a b -> joins (er phi a) (er phi b)).
Proof.
  apply CDefEq_DefEq_mutind; intros.
  - unfold cond. rewrite i. auto.
  - unfold cond. destruct (q_leb phi0 phi) eqn:E. exfalso; auto. apply joins_refl. constructor.
  - apply joins_refl. eauto.
  - eapply joins_trans; eauto.
  - apply joins_sym; auto.
  - apply joins_Par. eapply Step_er; eauto.
  - jb (fun A B => a_Pi psi0 A B).
  - jb (fun A B => a_Abs psi0 A B).
  - simpl. apply (@joins_cong2 (fun a b => a_App a psi0 b)); auto.
  - simpl in *. destruct H as [c [h1 h2]].
    apply MPar_Pi_inv in h1. destruct h1 as [A' [B' [L1 [-> [h1 _]]]]].
    apply MPar_Pi_inv in h2. destruct h2 as [A'' [B'' [L2 [Heq [h2 _]]]]]. inversion Heq; subst.
    exists A''. auto.
  - simpl in *. destruct H as [c [h1 h2]]. destruct H0 as [e [h3 h4]].
    apply MPar_Pi_inv in h1. destruct h1 as [A' [B' [L1 [-> [_ h1]]]]].
    apply MPar_Pi_inv in h2. destruct h2 as [A'' [B'' [L2 [Heq [_ h2]]]]]. inversion Heq; subst.
    rewrite !er_open. exists (open_tm_wrt_tm B'' e). split; eapply MPar_open; eauto.
  - jb (fun A B => a_WSigma psi0 A B).
  - simpl in *. destruct H as [c [h1 h2]].
    apply MPar_WSigma_inv in h1. destruct h1 as [A' [B' [L1 [-> [h1 _]]]]].
    apply MPar_WSigma_inv in h2. destruct h2 as [A'' [B'' [L2 [Heq [h2 _]]]]]. inversion Heq; subst.
    exists A''. auto.
  - simpl in *. destruct H as [c [h1 h2]].
    apply MPar_WSigma_inv in h1. destruct h1 as [A' [B' [L1 [-> [_ h1]]]]].
    apply MPar_WSigma_inv in h2. destruct h2 as [A'' [B'' [L2 [Heq [_ h2]]]]]. inversion Heq; subst.
    rewrite !er_open. exists (open_tm_wrt_tm B'' (er psi a)). split; eapply MPar_open; eauto.
  - simpl. apply (@joins_cong2 (fun a b => a_WPair a psi0 b)); auto.
  - jb (fun a b => a_LetPair psi0 a b).
  - jb (fun A B => a_SSigma psi0 A B).
  - simpl in *. destruct H as [c [h1 h2]].
    apply MPar_SSigma_inv in h1. destruct h1 as [A' [B' [L1 [-> [h1 _]]]]].
    apply MPar_SSigma_inv in h2. destruct h2 as [A'' [B'' [L2 [Heq [h2 _]]]]]. inversion Heq; subst.
    exists A''. auto.
  - simpl in *. destruct H as [c [h1 h2]]. destruct H0 as [e [h3 h4]].
    apply MPar_SSigma_inv in h1. destruct h1 as [A' [B' [L1 [-> [_ h1]]]]].
    apply MPar_SSigma_inv in h2. destruct h2 as [A'' [B'' [L2 [Heq [_ h2]]]]]. inversion Heq; subst.
    rewrite !er_open. exists (open_tm_wrt_tm B'' e). split; eapply MPar_open; eauto.
  - simpl. apply (@joins_cong2 (fun a b => a_SPair a psi0 b)); auto.
  - simpl. apply (@joins_cong1 (fun a => a_Proj1 psi0 a)); auto.
  - simpl. apply (@joins_cong1 (fun a => a_Proj2 psi0 a)); auto.
  - simpl. apply (@joins_cong2 (fun a b => a_Sum a b)); auto.
  - simpl in *. destruct H as [c [h1 h2]].
    apply MPar_Sum_inv in h1. destruct h1 as [A' [B' [-> [h1 _]]]].
    apply MPar_Sum_inv in h2. destruct h2 as [A'' [B'' [Heq [h2 _]]]]. inversion Heq; subst.
    exists A''. auto.
  - simpl in *. destruct H as [c [h1 h2]].
    apply MPar_Sum_inv in h1. destruct h1 as [A' [B' [-> [_ h1]]]].
    apply MPar_Sum_inv in h2. destruct h2 as [A'' [B'' [Heq [_ h2]]]]. inversion Heq; subst.
    exists B''. auto.
  - simpl. apply (@joins_cong1 (fun a => a_Inj1 a)); auto.
  - simpl. apply (@joins_cong1 (fun a => a_Inj2 a)); auto.
  - simpl. apply (@joins_cong3 (fun a b c => a_Case psi0 a b c)); auto.
  - apply joins_refl. constructor.
  - apply joins_refl. constructor.
  - (* SubstIrrel *)
    pick fresh x for (L \u fv_tm b1 \u fv_tm b2).
    assert (G1 : forall y, y `notin` L -> Grade (y ~ psi ++ P) phi (open_tm_wrt_tm b1 (a_Var_f y))) by
      (intros; eapply DefEq_Grade1; eauto).
    assert (G2 : forall y, y `notin` L -> Grade (y ~ psi ++ P) phi (open_tm_wrt_tm b2 (a_Var_f y))) by
      (intros; eapply DefEq_Grade2; eauto).
    rewrite !er_open.
    rewrite (@er_open_irrel L psi P phi b1 G1 n (er phi a1) (a_Var_f x)).
    rewrite (@er_open_irrel L psi P phi b2 G2 n (er phi a2) (a_Var_f x)).
    rewrite <- !er_open_var. apply H. fsetdec.
Qed.

Lemma DefEq_joins : forall P phi a b, DefEq P phi a b -> joins (er phi a) (er phi b).
Proof. apply DefEq_joins_mut. Qed.

Inductive hd : Set := HType | HUnit | HPi (g : grade) | HW (g : grade) | HS (g : grade) | HSum.

Definition tyhead (t : tm) : option hd :=
  match t with
  | a_Type _ => Some HType
  | a_TyUnit => Some HUnit
  | a_Pi psi _ _ => Some (HPi psi)
  | a_WSigma psi _ _ => Some (HW psi)
  | a_SSigma psi _ _ => Some (HS psi)
  | a_Sum _ _ => Some HSum
  | _ => None
  end.

Lemma tyhead_er : forall phi t, tyhead (er phi t) = tyhead t.
Proof. intros phi t; destruct t; reflexivity. Qed.

Lemma Par_tyhead : forall a b h, Par a b -> tyhead a = Some h -> tyhead b = Some h.
Proof. intros. destruct H; simpl in *; auto; discriminate. Qed.

Lemma MPar_tyhead : forall a b h, MPar a b -> tyhead a = Some h -> tyhead b = Some h.
Proof. induction 1; intros; eauto using Par_tyhead. Qed.

Theorem DefEq_consistent : forall P phi A B h1 h2, DefEq P phi A B ->
  tyhead A = Some h1 -> tyhead B = Some h2 -> h1 = h2.
Proof.
  intros. apply DefEq_joins in H. destruct H as [c [Ha Hb]].
  rewrite <- (tyhead_er phi) in H0, H1.
  apply (MPar_tyhead Ha) in H0. apply (MPar_tyhead Hb) in H1. congruence.
Qed.


Definition valhead (t : tm) : option hd :=
  match t with
  | a_Type _ | a_TyUnit | a_Pi _ _ _ | a_WSigma _ _ _ | a_SSigma _ _ _ | a_Sum _ _ => Some HType
  | a_TmUnit => Some HUnit
  | a_Abs psi _ _ => Some (HPi psi)
  | a_WPair _ psi _ => Some (HW psi)
  | a_SPair _ psi _ => Some (HS psi)
  | a_Inj1 _ | a_Inj2 _ => Some HSum
  | _ => None
  end.

Lemma Value_valhead : forall v, Value v -> exists h, valhead v = Some h.
Proof. intros. destruct H; try destruct H; simpl; eauto. Qed.

Lemma Typing_valhead : forall W psi v T h, Typing W psi v T -> valhead v = Some h ->
  exists T', tyhead T' = Some h /\ DefEq (PC W) q_C T' T.
Proof.
  induction 1; intros Hv; simpl in Hv; try discriminate; try (inversion Hv; subst).
  all: try solve [match goal with |- exists T', _ /\ DefEq _ _ T' ?T => exists T end; split; [reflexivity | apply Eq_Refl; unfold PC; constructor; auto]].
  all: try solve [match goal with |- exists T', _ /\ DefEq _ _ T' ?T => exists T end; split; [reflexivity | eapply DefEq_refl_ty; eauto]].
  1: { destruct (IHTyping1 Hv) as [T' [h1 h2]]. exists T'. split; [congruence|]. eapply Eq_Trans; eauto. }
  all: match goal with |- exists T', _ /\ DefEq _ _ T' ?T => exists T end; split; [reflexivity | apply Eq_Refl; unfold PC; constructor; apply uniq_labels; apply uniq_meet; eauto].
Qed.

Lemma Typing_lc : forall W psi a A, Typing W psi a A -> lc_tm a.
Proof. intros. eapply Grade_lc. eapply Typing_Grade. eauto. Qed.

Lemma canonical_head : forall psi v T h, Typing nil psi v T -> Value v -> tyhead T = Some h ->
  valhead v = Some h.
Proof.
  intros. destruct (Value_valhead H0) as [h' Hv].
  destruct (Typing_valhead H Hv) as [T' [h1 h2]].
  rewrite Hv. f_equal. eapply DefEq_consistent; eauto.
Qed.

Theorem Typing_progress :
  forall psi a A, Typing nil psi a A -> (exists a', Step a a') \/ Value a.
Proof.
  intros psi a A H. pose proof H as H'. remember (@nil (atom * (grade * tm))) as W.
  induction H; subst.
  2: { eauto. }
  all: pose proof (Typing_lc H') as Hlc; inversion Hlc; subst.
  - right. constructor. constructor.
  - inversion H1.
  - right. constructor. constructor; auto.
  - right. apply V_Abs; auto.
  - left. destruct IHTyping1 as [[b' Hs]|Hv]; auto.
    + exists (a_App b' psi0 a). constructor; auto.
    + assert (Hh := canonical_head H Hv (Logic.eq_refl _)).
      destruct b; simpl in Hh; try discriminate; try (destruct Hv; try inversion H2; discriminate).
      inversion Hh; subst. inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|].
      eexists. apply S_Beta; auto.
  - left. destruct IHTyping1 as [[b' Hs]|Hv]; auto.
    + exists (a_App b' psi0 a). constructor; auto.
    + assert (Hh := canonical_head H Hv (Logic.eq_refl _)).
      destruct b; simpl in Hh; try discriminate; try (destruct Hv; try inversion H2; discriminate).
      inversion Hh; subst. inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|].
      eexists. apply S_Beta; auto.
  - right. constructor. constructor; auto.
  - right. apply V_WPair; auto.
  - right. apply V_WPair; auto.
  - left. destruct IHTyping as [[a' Hs]|Hv]; auto.
    + exists (a_LetPair psi0 a' c). constructor; auto.
    + match goal with Ht : Typing nil _ a _ |- _ => assert (Hh := canonical_head Ht Hv (Logic.eq_refl _)) end.
      destruct a; simpl in Hh; try discriminate.
      inversion Hh; subst. inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|].
      eexists. apply S_LetPairBeta; auto.
  - right. constructor. constructor; auto.
  - right. apply V_SPair; auto.
  - left. destruct IHTyping as [[a' Hs]|Hv]; auto.
    + exists (a_Proj1 psi0 a'). constructor; auto.
    + assert (Hh := canonical_head H Hv (Logic.eq_refl _)).
      destruct a; simpl in Hh; try discriminate.
      inversion Hh; subst. inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|].
      eexists. apply S_Proj1Beta; auto.
  - left. destruct IHTyping as [[a' Hs]|Hv]; auto.
    + exists (a_Proj2 psi0 a'). constructor; auto.
    + assert (Hh := canonical_head H Hv (Logic.eq_refl _)).
      destruct a; simpl in Hh; try discriminate.
      inversion Hh; subst. inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|].
      eexists. apply S_Proj2Beta; auto.
  - right. constructor. constructor; auto.
  - right. apply V_Inj1; auto.
  - right. apply V_Inj2; auto.
  - left. destruct IHTyping1 as [[a' Hs]|Hv]; auto.
    + exists (a_Case psi0 a' b1 b2). constructor; auto.
    + match goal with Ht : Typing nil _ a _ |- _ => assert (Hh := canonical_head Ht Hv (Logic.eq_refl _)) end.
      destruct a; simpl in Hh; try discriminate.
      * inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|]. eexists. apply S_Case1Beta; auto.
      * inversion Hv; subst; [match goal with Hvt : ValueType _ |- _ => inversion Hvt end|]. eexists. apply S_Case2Beta; auto.
  - right. constructor. constructor.
  - right. apply V_TmUnit.
Qed.
