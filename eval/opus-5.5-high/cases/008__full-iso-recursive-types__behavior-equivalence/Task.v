Require Import erasure.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Relation_Operators.

Require Import Operators_Properties.

Definition terminate (e:exp) : Prop :=
  exists v, value v /\ e ==>* v.

Definition diverge (e:exp) : Prop :=
  ~ (exists v, value v /\ e ==>* v).


(** * Infrastructure: local closure via levels *)

Fixpoint lcat_typ (k:nat) (A:typ) : Prop :=
  match A with
  | t_var_b n => n < k
  | t_var_f _ => True
  | t_int => True
  | t_arrow A B => lcat_typ k A /\ lcat_typ k B
  | t_mu A => lcat_typ (S k) A
  end.

Fixpoint size_typ (A:typ) : nat :=
  match A with
  | t_arrow A B => S (size_typ A + size_typ B)
  | t_mu A => S (size_typ A)
  | _ => 1
  end.

Lemma size_typ_pos : forall A, 1 <= size_typ A.
Proof. destruct A; simpl; lia. Qed.

Lemma size_typ_open : forall A k X,
  size_typ (open_typ_wrt_typ_rec k (t_var_f X) A) = size_typ A.
Proof.
  induction A; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma lcat_typ_open_inv : forall A k u,
  lcat_typ k (open_typ_wrt_typ_rec k u A) -> lcat_typ (S k) A.
Proof.
  induction A; simpl; intros; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; lia.
  - destruct H; split; eauto.
Qed.

Lemma lcat_typ_open : forall A k X,
  lcat_typ (S k) A -> lcat_typ k (open_typ_wrt_typ_rec k (t_var_f X) A).
Proof.
  induction A; simpl; intros; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; auto; lia.
  - destruct H; split; eauto.
Qed.

Lemma lc_lcat_typ : forall A, lc_typ A -> lcat_typ 0 A.
Proof.
  induction 1; simpl; repeat split; auto.
  destruct (atom_fresh empty) as [X _].
  apply lcat_typ_open_inv with (u := t_var_f X); apply H0.
Qed.

Lemma lcat_lc_typ_size : forall n A, size_typ A <= n -> lcat_typ 0 A -> lc_typ A.
Proof.
  induction n; intros A Hs H.
  - pose proof (size_typ_pos A); lia.
  - destruct A; simpl in *; try constructor.
    + lia.
    + destruct H; apply IHn; auto; lia.
    + destruct H; apply IHn; auto; lia.
    + intros X. apply IHn.
      * unfold open_typ_wrt_typ. rewrite size_typ_open. lia.
      * apply lcat_typ_open; auto.
Qed.

Lemma lcat_lc_typ : forall A, lcat_typ 0 A -> lc_typ A.
Proof. intros; eapply lcat_lc_typ_size; eauto. Qed.

Lemma lc_mu_one : forall A X,
  lc_typ (open_typ_wrt_typ A (t_var_f X)) -> lc_typ (t_mu A).
Proof.
  intros. apply lcat_lc_typ. simpl.
  eapply lcat_typ_open_inv. apply lc_lcat_typ. eauto.
Qed.

Fixpoint lcat_castop (k:nat) (c:castop) : Prop :=
  match c with
  | c_var_b n => n < k
  | c_var_f _ => True
  | c_id => True
  | c_unfold A => lc_typ A
  | c_fold A => lc_typ A
  | c_arrow c1 c2 => lcat_castop k c1 /\ lcat_castop k c2
  | c_seq c1 c2 => lcat_castop k c1 /\ lcat_castop k c2
  | c_fixc c => lcat_castop (S k) c
  end.

Fixpoint size_castop (c:castop) : nat :=
  match c with
  | c_arrow c1 c2 => S (size_castop c1 + size_castop c2)
  | c_seq c1 c2 => S (size_castop c1 + size_castop c2)
  | c_fixc c => S (size_castop c)
  | _ => 1
  end.

Lemma size_castop_pos : forall c, 1 <= size_castop c.
Proof. destruct c; simpl; lia. Qed.

Lemma size_castop_open : forall c k X,
  size_castop (open_castop_wrt_castop_rec k (c_var_f X) c) = size_castop c.
Proof.
  induction c; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma lcat_castop_open_inv : forall c k u,
  lcat_castop k (open_castop_wrt_castop_rec k u c) -> lcat_castop (S k) c.
Proof.
  induction c; simpl; intros; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma lcat_castop_open : forall c k X,
  lcat_castop (S k) c -> lcat_castop k (open_castop_wrt_castop_rec k (c_var_f X) c).
Proof.
  induction c; simpl; intros; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; auto; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma lc_lcat_castop : forall c, lc_castop c -> lcat_castop 0 c.
Proof.
  induction 1; simpl; repeat split; auto.
  destruct (atom_fresh empty) as [X _].
  apply lcat_castop_open_inv with (u := c_var_f X); apply H0.
Qed.

Lemma lcat_lc_castop_size : forall n c, size_castop c <= n -> lcat_castop 0 c -> lc_castop c.
Proof.
  induction n; intros c Hs H.
  - pose proof (size_castop_pos c); lia.
  - destruct c; simpl in *; try constructor; auto.
    + lia.
    + destruct H; apply IHn; auto; lia.
    + destruct H; apply IHn; auto; lia.
    + destruct H; apply IHn; auto; lia.
    + destruct H; apply IHn; auto; lia.
    + intros X. apply IHn.
      * unfold open_castop_wrt_castop. rewrite size_castop_open. lia.
      * apply lcat_castop_open; auto.
Qed.

Lemma lcat_lc_castop : forall c, lcat_castop 0 c -> lc_castop c.
Proof. intros; eapply lcat_lc_castop_size; eauto. Qed.

Lemma lc_fixc_one : forall c X,
  lc_castop (open_castop_wrt_castop c (c_var_f X)) -> lc_castop (c_fixc c).
Proof.
  intros. apply lcat_lc_castop. simpl.
  eapply lcat_castop_open_inv. apply lc_lcat_castop. eauto.
Qed.

Lemma lcat_castop_mono : forall c k j, k <= j -> lcat_castop k c -> lcat_castop j c.
Proof.
  induction c; simpl; intros; try tauto; try lia.
  - destruct H0; split; eauto.
  - destruct H0; split; eauto.
  - eapply IHc; [|eauto]; lia.
Qed.

Lemma open_castop_lcat : forall c k u j, lcat_castop k c -> k <= j ->
  open_castop_wrt_castop_rec j u c = c.
Proof.
  induction c; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n j) as [[]|]; auto; lia.
  - destruct H; f_equal; eauto.
  - destruct H; f_equal; eauto.
  - f_equal. eapply IHc; eauto. lia.
Qed.

Lemma open_castop_lc : forall c k u, lc_castop c ->
  open_castop_wrt_castop_rec k u c = c.
Proof.
  intros. eapply open_castop_lcat. apply lc_lcat_castop; eauto. lia.
Qed.

Fixpoint lcat_exp (k:nat) (e:exp) : Prop :=
  match e with
  | e_var_b n => n < k
  | e_var_f _ => True
  | e_lit _ => True
  | e_abs A e => lc_typ A /\ lcat_exp (S k) e
  | e_app e1 e2 => lcat_exp k e1 /\ lcat_exp k e2
  | e_cast c e => lc_castop c /\ lcat_exp k e
  end.

Fixpoint size_exp (e:exp) : nat :=
  match e with
  | e_abs _ e => S (size_exp e)
  | e_app e1 e2 => S (size_exp e1 + size_exp e2)
  | e_cast _ e => S (size_exp e)
  | _ => 1
  end.

Lemma size_exp_pos : forall e, 1 <= size_exp e.
Proof. destruct e; simpl; lia. Qed.

Lemma size_exp_open : forall e k X,
  size_exp (open_exp_wrt_exp_rec k (e_var_f X) e) = size_exp e.
Proof.
  induction e; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma lcat_exp_open_inv : forall e k u,
  lcat_exp k (open_exp_wrt_exp_rec k u e) -> lcat_exp (S k) e.
Proof.
  induction e; simpl; intros; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma lcat_exp_open : forall e k X,
  lcat_exp (S k) e -> lcat_exp k (open_exp_wrt_exp_rec k (e_var_f X) e).
Proof.
  induction e; simpl; intros; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; auto; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma lc_lcat_exp : forall e, lc_exp e -> lcat_exp 0 e.
Proof.
  induction 1; simpl; repeat split; auto.
  destruct (atom_fresh empty) as [X _].
  apply lcat_exp_open_inv with (u := e_var_f X); apply H1.
Qed.

Lemma lcat_lc_exp_size : forall n e, size_exp e <= n -> lcat_exp 0 e -> lc_exp e.
Proof.
  induction n; intros e Hs H.
  - pose proof (size_exp_pos e); lia.
  - destruct e; simpl in *; try constructor; auto.
    + lia.
    + destruct H; auto.
    + destruct H. intros X. apply IHn.
      * unfold open_exp_wrt_exp. rewrite size_exp_open. lia.
      * apply lcat_exp_open; auto.
    + destruct H; apply IHn; auto; lia.
    + destruct H; apply IHn; auto; lia.
    + destruct H; auto.
    + destruct H; apply IHn; auto; lia.
Qed.

Lemma lcat_lc_exp : forall e, lcat_exp 0 e -> lc_exp e.
Proof. intros; eapply lcat_lc_exp_size; eauto. Qed.

Lemma lc_abs_one : forall A e X, lc_typ A ->
  lc_exp (open_exp_wrt_exp e (e_var_f X)) -> lc_exp (e_abs A e).
Proof.
  intros. apply lcat_lc_exp. simpl. split; auto.
  eapply lcat_exp_open_inv. apply lc_lcat_exp. eauto.
Qed.

Lemma open_exp_lcat : forall e k u j, lcat_exp k e -> k <= j ->
  open_exp_wrt_exp_rec j u e = e.
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n j) as [[]|]; auto; lia.
  - destruct H; f_equal; eapply IHe; eauto; lia.
  - destruct H; f_equal; eauto.
  - destruct H; f_equal; eauto.
Qed.

Lemma open_exp_lc : forall e k u, lc_exp e ->
  open_exp_wrt_exp_rec k u e = e.
Proof.
  intros. eapply open_exp_lcat. apply lc_lcat_exp; eauto. lia.
Qed.

(** * Free variables and substitution *)

Fixpoint fv_exp (e:exp) : atoms :=
  match e with
  | e_var_f x => singleton x
  | e_abs _ e => fv_exp e
  | e_app e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_cast _ e => fv_exp e
  | _ => empty
  end.

Fixpoint subst_exp (u:exp) (x:atom) (e:exp) : exp :=
  match e with
  | e_var_f y => if x == y then u else e_var_f y
  | e_abs A e => e_abs A (subst_exp u x e)
  | e_app e1 e2 => e_app (subst_exp u x e1) (subst_exp u x e2)
  | e_cast c e => e_cast c (subst_exp u x e)
  | _ => e
  end.

Fixpoint fv_castop (c:castop) : atoms :=
  match c with
  | c_var_f x => singleton x
  | c_arrow c1 c2 => fv_castop c1 `union` fv_castop c2
  | c_seq c1 c2 => fv_castop c1 `union` fv_castop c2
  | c_fixc c => fv_castop c
  | _ => empty
  end.

Fixpoint subst_castop (u:castop) (x:atom) (c:castop) : castop :=
  match c with
  | c_var_f y => if x == y then u else c_var_f y
  | c_arrow c1 c2 => c_arrow (subst_castop u x c1) (subst_castop u x c2)
  | c_seq c1 c2 => c_seq (subst_castop u x c1) (subst_castop u x c2)
  | c_fixc c => c_fixc (subst_castop u x c)
  | _ => c
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : exp => fv_exp x) in
  let D := gather_atoms_with (fun x : castop => fv_castop x) in
  let E := gather_atoms_with (fun x : ctx => dom x) in
  let F := gather_atoms_with (fun x : cctx => dom x) in
  let G := gather_atoms_with (fun x : tctx => dom x) in
  constr:(A `union` B `union` C `union` D `union` E `union` F `union` G).

Lemma subst_exp_open_rec : forall e u x w k, lc_exp u ->
  subst_exp u x (open_exp_wrt_exp_rec k w e) =
  open_exp_wrt_exp_rec k (subst_exp u x w) (subst_exp u x e).
Proof.
  induction e; simpl; intros; try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
  - destruct (x == t); simpl; auto. rewrite open_exp_lc; auto.
Qed.

Lemma subst_exp_open_var : forall e u x y, y <> x -> lc_exp u ->
  open_exp_wrt_exp (subst_exp u x e) (e_var_f y) =
  subst_exp u x (open_exp_wrt_exp e (e_var_f y)).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_exp_open_rec; auto.
  simpl. destruct (x == y); congruence.
Qed.

Lemma subst_exp_intro_rec : forall e x u k, x `notin` fv_exp e ->
  open_exp_wrt_exp_rec k u e = subst_exp u x (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  induction e; simpl; intros; try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
    destruct (x == x); congruence.
  - destruct (x == t); subst; auto. fsetdec.
Qed.

Lemma subst_exp_intro : forall e x u, x `notin` fv_exp e ->
  open_exp_wrt_exp e u = subst_exp u x (open_exp_wrt_exp e (e_var_f x)).
Proof. intros. apply subst_exp_intro_rec; auto. Qed.

Lemma subst_castop_open_rec : forall c u x w k, lc_castop u ->
  subst_castop u x (open_castop_wrt_castop_rec k w c) =
  open_castop_wrt_castop_rec k (subst_castop u x w) (subst_castop u x c).
Proof.
  induction c; simpl; intros; try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
  - destruct (x == c); simpl; auto. rewrite open_castop_lc; auto.
Qed.

Lemma subst_castop_open_var : forall c u x y, y <> x -> lc_castop u ->
  open_castop_wrt_castop (subst_castop u x c) (c_var_f y) =
  subst_castop u x (open_castop_wrt_castop c (c_var_f y)).
Proof.
  intros. unfold open_castop_wrt_castop. rewrite subst_castop_open_rec; auto.
  simpl. destruct (x == y); congruence.
Qed.

Lemma subst_castop_intro_rec : forall c x u k, x `notin` fv_castop c ->
  open_castop_wrt_castop_rec k u c = subst_castop u x (open_castop_wrt_castop_rec k (c_var_f x) c).
Proof.
  induction c; simpl; intros; try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
    destruct (x == x); congruence.
  - destruct (x == c); subst; auto. fsetdec.
Qed.

Lemma subst_castop_intro : forall c x u, x `notin` fv_castop c ->
  open_castop_wrt_castop c u = subst_castop u x (open_castop_wrt_castop c (c_var_f x)).
Proof. intros. apply subst_castop_intro_rec; auto. Qed.

(** * Local closure of judgments *)

Lemma WFT_lc : forall D A, WFT D A -> lc_typ A.
Proof.
  induction 1; try (constructor; auto; fail).
  pick fresh X. apply lc_mu_one with (X := X); auto.
Qed.

Lemma TypCast_lc : forall D E A B c, TypCast D E A B c -> lc_castop c.
Proof.
  induction 1; try (constructor; eauto using WFT_lc; fail).
  - pick fresh X. eapply lc_fixc_one with (X := X).
    unfold open_castop_wrt_castop; simpl. constructor; [apply H0 | apply H2]; auto.
Qed.

Lemma EquiTypingC_WFTmE : forall G e A e', EquiTypingC G e A e' -> WFTmE G.
Proof.
  induction 1; auto.
  pick fresh x. specialize (H0 x ltac:(auto)). inversion H0; auto.
Qed.

Lemma EquiTypingC_lc : forall G e A e', EquiTypingC G e A e' -> lc_exp e /\ lc_exp e'.
Proof.
  induction 1.
  - split; constructor.
  - split; constructor.
  - pick fresh x. specialize (H0 x ltac:(auto)).
    pose proof (EquiTypingC_WFTmE _ _ _ _ (H x ltac:(auto))) as HW.
    inversion HW; subst. destruct H0.
    split; eapply lc_abs_one; eauto using WFT_lc.
  - destruct IHEquiTypingC1, IHEquiTypingC2; split; constructor; auto.
  - destruct IHEquiTypingC; split; auto. constructor; eauto using TypCast_lc.
Qed.

Lemma EquiTypingC_no_cast : forall G e A e', EquiTypingC G e A e' ->
  forall c e0, e = e_cast c e0 -> False.
Proof. induction 1; intros; subst; try discriminate; eauto. Qed.

(** * Term contexts *)

Lemma WFTmE_uniq : forall G, WFTmE G -> uniq G.
Proof. induction 1; auto. Qed.

Lemma WFTmE_remove_mid : forall F x U G, WFTmE (F ++ (x, U) :: G) -> WFTmE (F ++ G).
Proof.
  induction F; simpl; intros.
  - inversion H; auto.
  - destruct a. inversion H; subst. constructor; eauto.
Qed.

Lemma EquiTypingC_weaken : forall G e A e', EquiTypingC G e A e' ->
  forall F M K, G = F ++ K -> WFTmE (F ++ M ++ K) -> EquiTypingC (F ++ M ++ K) e A e'.
Proof.
  induction 1; intros; subst.
  - constructor; auto.
  - constructor; auto; try apply binds_weaken; auto.
  - apply ECTyping_abs with (L := L `union` dom (F ++ M ++ K)). intros x Hx.
    rewrite_env (((x, A1) :: F) ++ M ++ K).
    apply H0; auto.
    pose proof (EquiTypingC_WFTmE _ _ _ _ (H x ltac:(auto))) as HW.
    inversion HW; subst. simpl. constructor; auto.
  - eapply ECTyping_app; eauto.
  - eapply ECTyping_eq; eauto.
Qed.

Lemma EquiTypingC_subst : forall G e A e', EquiTypingC G e A e' ->
  forall F K x U u u', G = F ++ (x, U) :: K -> EquiTypingC K u U u' ->
  EquiTypingC (F ++ K) (subst_exp u x e) A (subst_exp u' x e').
Proof.
  induction 1; intros; subst; simpl.
  - constructor. eapply WFTmE_remove_mid; eauto.
  - destruct (x0 == x).
    + subst.
      assert (A = U).
      { apply binds_mid_eq with (x := x) (E := K) (F := F); auto.
        apply WFTmE_uniq; auto. }
      subst.
      rewrite_env (nil ++ F ++ K). apply EquiTypingC_weaken with (G := K); auto.
      simpl. eapply WFTmE_remove_mid; eauto.
    + constructor. eapply WFTmE_remove_mid; eauto.
      apply binds_remove_mid with (y := x0) (b := U); auto.
  - destruct (EquiTypingC_lc _ _ _ _ H2) as [Hu Hu'].
    apply ECTyping_abs with (L := L `union` singleton x `union` dom (F ++ K)).
    intros y Hy.
    rewrite subst_exp_open_var; auto.
    rewrite subst_exp_open_var; auto.
    rewrite_env (((y, A1) :: F) ++ K).
    apply H0 with (U := U); auto.
  - eapply ECTyping_app; eauto.
  - eapply ECTyping_eq; eauto.
Qed.

Lemma EquiTypingC_beta : forall A b b' A1 A2 V V',
  EquiTypingC nil (e_abs A b) (t_arrow A1 A2) (e_abs A b') ->
  EquiTypingC nil V A1 V' ->
  EquiTypingC nil (open_exp_wrt_exp b V) A2 (open_exp_wrt_exp b' V').
Proof.
  intros. inversion H; subst.
  pick fresh x.
  rewrite (subst_exp_intro b x); auto.
  rewrite (subst_exp_intro b' x); auto.
  rewrite_env (nil ++ (nil : ctx)).
  eapply EquiTypingC_subst; eauto.
  all: reflexivity.
Qed.

(** * Cast contexts *)

Lemma TypCast_weaken : forall D E A B c, TypCast D E A B c ->
  forall F M K, E = F ++ K -> uniq (F ++ M ++ K) -> TypCast D (F ++ M ++ K) A B c.
Proof.
  induction 1; intros; subst.
  - constructor; auto.
  - constructor; eauto.
  - constructor; auto.
  - constructor; auto.
  - eapply TCast_seq; eauto.
  - constructor; auto; try apply binds_weaken; auto.
  - apply TCast_fix with (L := L `union` dom (F ++ M ++ K)); intros cx Hx.
    + rewrite_env (((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: F) ++ M ++ K).
      apply H0; auto. simpl. apply uniq_cons; auto.
    + rewrite_env (((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: F) ++ M ++ K).
      apply H2; auto. simpl. apply uniq_cons; auto.
Qed.

Lemma TypCast_subst : forall D E A B c, TypCast D E A B c ->
  forall F K cx X Y d, E = F ++ (cx, (X, Y)) :: K -> TypCast D K X Y d ->
  TypCast D (F ++ K) A B (subst_castop d cx c).
Proof.
  induction 1; intros; subst; simpl.
  - constructor; auto. eapply uniq_remove_mid with (F := cx ~ (X, Y)); eauto.
  - constructor; eauto.
  - constructor; auto. eapply uniq_remove_mid with (F := cx ~ (X, Y)); eauto.
  - constructor; auto. eapply uniq_remove_mid with (F := cx ~ (X, Y)); eauto.
  - eapply TCast_seq; eauto.
  - destruct (cx0 == cx).
    + subst.
      assert ((A, B) = (X, Y)).
      { apply binds_mid_eq with (x := cx) (E := K) (F := F); auto. }
      inversion H3; subst.
      rewrite_env (nil ++ F ++ K). apply TypCast_weaken with (E := K); auto.
      simpl. eapply uniq_remove_mid with (F := cx ~ (X, Y)); eauto.
    + constructor; auto.
      all: try (eapply uniq_remove_mid with (F := cx0 ~ (X, Y)); eauto; fail).
      apply binds_remove_mid with (y := cx0) (b := (X, Y)); auto.
  - pose proof (TypCast_lc _ _ _ _ _ H4) as Hd.
    apply TCast_fix with (L := L `union` singleton cx `union` dom (F ++ K));
      intros cy Hy; rewrite subst_castop_open_var; auto;
      rewrite_env (((cy, (t_arrow A1 B1, t_arrow A2 B2)) :: F) ++ K).
    + apply H0 with (X := X) (Y := Y); auto.
    + apply H2 with (X := X) (Y := Y); auto.
Qed.

Lemma TypCast_fix_unfold : forall A B c, TypCast nil nil A B (c_fixc c) ->
  exists c1 c2, open_castop_wrt_castop c (c_fixc c) = c_arrow c1 c2 /\
    TypCast nil nil A B (c_arrow c1 c2).
Proof.
  intros. inversion H; subst.
  unfold open_castop_wrt_castop; simpl.
  do 2 eexists; split; [reflexivity|].
  pick fresh cx.
  constructor.
  - rewrite (subst_castop_intro_rec c1 cx); auto.
    rewrite_env (nil ++ (nil : cctx)).
    eapply TypCast_subst; eauto. all: reflexivity.
  - rewrite (subst_castop_intro_rec c2 cx); auto.
    rewrite_env (nil ++ (nil : cctx)).
    eapply TypCast_subst; eauto. all: reflexivity.
Qed.

(** * Reversed casts *)

Definition swapE (E:cctx) : cctx := map (fun p : typ * typ => (snd p, fst p)) E.

Lemma rev_cast_open_rec : forall c d k,
  rev_cast (open_castop_wrt_castop_rec k d c) =
  open_castop_wrt_castop_rec k (rev_cast d) (rev_cast c).
Proof.
  induction c; simpl; intros; try (f_equal; eauto; fail).
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma TypCast_rev : forall D E A B c, TypCast D E A B c ->
  TypCast D (swapE E) B A (rev_cast c).
Proof.
  induction 1; simpl.
  - constructor; auto. apply uniq_map; auto.
  - constructor; auto.
  - apply TCast_fold; auto. apply uniq_map; auto.
  - apply TCast_unfold; auto. apply uniq_map; auto.
  - eapply TCast_seq; eauto.
  - constructor; auto. apply uniq_map; auto.
    apply (binds_map_2 _ _ (fun p : typ * typ => (snd p, fst p)) cx (A, B)); auto.
  - apply TCast_fix with (L := L); intros cx Hx.
    + specialize (H0 cx Hx). unfold open_castop_wrt_castop in *.
      rewrite rev_cast_open_rec in H0. apply H0.
    + specialize (H2 cx Hx). unfold open_castop_wrt_castop in *.
      rewrite rev_cast_open_rec in H2. apply H2.
Qed.

(** * Multi-step congruences *)

Lemma rt_cast : forall c e e', lc_castop c -> e ==>* e' -> e_cast c e ==>* e_cast c e'.
Proof.
  intros c e e' Hc H. induction H.
  - apply rt_step. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma rt_appl : forall e1 e1' e2, lc_exp e2 -> e1 ==>* e1' -> e_app e1 e2 ==>* e_app e1' e2.
Proof.
  intros e1 e1' e2 Hc H. induction H.
  - apply rt_step. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma rt_appr : forall v e2 e2', value v -> e2 ==>* e2' -> e_app v e2 ==>* e_app v e2'.
Proof.
  intros v e2 e2' Hv H. induction H.
  - apply rt_step. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

(** * Values *)

Lemma EquiTypingC_value_src : forall v', value v' ->
  forall G e A, EquiTypingC G e A v' -> value e.
Proof.
  induction 1; intros G e0 A0 H'.
  - inversion H'; subst. constructor.
  - pose proof (EquiTypingC_lc _ _ _ _ H') as [Hl _].
    inversion H'; subst. inversion Hl; subst. constructor; auto.
  - inversion H'; subst. eauto.
  - inversion H'; subst. eauto.
Qed.

Lemma canon_mu : forall e A v', EquiTypingC nil e (t_mu A) v' -> value v' ->
  exists v0, v' = e_cast (c_fold (t_mu A)) v0 /\
    EquiTypingC nil e (open_typ_wrt_typ A (t_mu A)) v0 /\ value v0.
Proof.
  intros e A v' H Hv. inversion Hv; subst; inversion H; subst.
  - match goal with H : TypCast _ _ _ _ (c_fold _) |- _ => inversion H; subst end.
    eexists; split; [reflexivity|]. split; auto.
  - match goal with H : TypCast _ _ _ _ (c_arrow _ _) |- _ => inversion H; subst end.
Qed.

Lemma cast_value : forall D E A B c, TypCast D E A B c -> D = nil -> E = nil ->
  forall e v, EquiTypingC nil e A v -> value v ->
  exists v', e_cast c v ==>* v' /\ value v' /\ EquiTypingC nil e B v'.
Proof.
  induction 1; intros HD HE e0 v Ht Hv; subst.
  - exists v. repeat split; auto. apply rt_step. constructor; auto.
  - exists (e_cast (c_arrow c1 c2) v). repeat split.
    + apply rt_refl.
    + constructor; eauto using TypCast_lc.
    + eapply ECTyping_eq; eauto. constructor; auto.
  - destruct (canon_mu _ _ _ Ht Hv) as [v0 [? [? ?]]]; subst.
    exists v0. repeat split; auto.
    apply rt_step. constructor; eauto using WFT_lc.
  - exists (e_cast (c_fold (t_mu A)) v). repeat split.
    + apply rt_refl.
    + constructor; eauto using WFT_lc.
    + eapply ECTyping_eq; eauto. constructor; auto.
  - destruct (IHTypCast1 eq_refl eq_refl _ _ Ht Hv) as [v1 [Hs1 [Hv1 Ht1]]].
    destruct (IHTypCast2 eq_refl eq_refl _ _ Ht1 Hv1) as [v2 [Hs2 [Hv2 Ht2]]].
    exists v2. repeat split; auto.
    eapply rt_trans; [apply rt_step; constructor; eauto using TypCast_lc|].
    eapply rt_trans; [apply rt_cast; [eauto using TypCast_lc | apply Hs1]|].
    auto.
  - inversion H2.
  - assert (Hf : TypCast nil nil (t_arrow A1 B1) (t_arrow A2 B2) (c_fixc (c_arrow c1 c2))).
    { apply TCast_fix with (L := L); auto. }
    destruct (TypCast_fix_unfold _ _ _ Hf) as [d1 [d2 [Heq Hd]]].
    exists (e_cast (c_arrow d1 d2) v). repeat split.
    + apply rt_step. rewrite <- Heq. constructor; eauto using TypCast_lc.
    + pose proof (TypCast_lc _ _ _ _ _ Hd) as Hl. inversion Hl; subst.
      constructor; auto.
    + eapply ECTyping_eq; eauto.
Qed.

Lemma src_value_tgt : forall G e A e', EquiTypingC G e A e' -> G = nil -> value e ->
  exists v', e' ==>* v' /\ value v' /\ EquiTypingC nil e A v'.
Proof.
  induction 1; intros HG Hv; subst.
  - exists (e_lit i). split; [apply rt_refl | split; constructor; constructor].
  - inversion Hv.
  - assert (Hd : EquiTypingC nil (e_abs A1 e) (t_arrow A1 A2) (e_abs A1 e')).
    { apply ECTyping_abs with (L := L); auto. }
    destruct (EquiTypingC_lc _ _ _ _ Hd) as [_ Hl].
    exists (e_abs A1 e'). repeat split; auto.
    + apply rt_refl.
    + inversion Hl; subst. constructor; auto.
  - inversion Hv.
  - destruct (IHEquiTypingC eq_refl Hv) as [v0 [Hs0 [Hv0 Ht0]]].
    destruct (cast_value _ _ _ _ _ H0 eq_refl eq_refl _ _ Ht0 Hv0) as [v1 [Hs1 [Hv1 Ht1]]].
    exists v1. repeat split; auto.
    eapply rt_trans; [apply rt_cast; [eauto using TypCast_lc | apply Hs0]|]. auto.
Qed.

Lemma app_values : forall v1', value v1' ->
  forall A b A1 A2 V v2',
  EquiTypingC nil (e_abs A b) (t_arrow A1 A2) v1' ->
  value V -> EquiTypingC nil V A1 v2' -> value v2' ->
  exists e1', e_app v1' v2' ==>* e1' /\
    EquiTypingC nil (open_exp_wrt_exp b V) A2 e1'.
Proof.
  induction 1; intros A0 b A1 A2 V v2' Ht HV Ht2 Hv2.
  - inversion Ht.
  - assert (A0 = A).
    { inversion Ht; subst; auto. }
    subst.
    exists (open_exp_wrt_exp e v2'). split.
    + apply rt_step. constructor; auto.
    + eapply EquiTypingC_beta; eauto.
  - inversion Ht; subst.
    match goal with H : TypCast _ _ _ _ (c_fold _) |- _ => inversion H; subst end.
  - inversion Ht; subst.
    match goal with H : TypCast _ _ _ _ (c_arrow _ _) |- _ => inversion H; subst end.
    rename A3 into C1, B1 into C2.
    match goal with H : TypCast _ _ C1 A1 c1 |- _ =>
      pose proof (TypCast_rev _ _ _ _ _ H) as Hr end.
    simpl in Hr.
    destruct (cast_value _ _ _ _ _ Hr eq_refl eq_refl _ _ Ht2 Hv2) as [w [Hsw [Hw Htw]]].
    destruct (IHvalue _ _ _ _ _ _ ltac:(eassumption) HV Htw Hw) as [X [HsX HtX]].
    exists (e_cast c2 X). split.
    + eapply rt_trans; [apply rt_step; apply Red_cast_arr; auto|].
      apply rt_cast; auto.
      eapply rt_trans; [apply rt_appr; [auto | apply Hsw]|]. auto.
    + eapply ECTyping_eq; eauto.
Qed.

(** * Simulations *)

Lemma fwd_sim : forall G e A e', EquiTypingC G e A e' -> G = nil ->
  forall e1, Reduction e e1 ->
  exists e1', e' ==>* e1' /\ EquiTypingC nil e1 A e1'.
Proof.
  induction 1; intros HG e0 Hr; subst.
  - inversion Hr.
  - inversion Hr.
  - inversion Hr.
  - destruct (EquiTypingC_lc _ _ _ _ H) as [Hl1 Hl1'].
    destruct (EquiTypingC_lc _ _ _ _ H0) as [Hl2 Hl2'].
    inversion Hr; subst.
    + destruct (src_value_tgt _ _ _ _ H eq_refl ltac:(constructor; auto))
        as [v1 [Hs1 [Hv1 Ht1]]].
      destruct (src_value_tgt _ _ _ _ H0 eq_refl ltac:(auto))
        as [v2 [Hs2 [Hv2 Ht2]]].
      match goal with H : value e2 |- _ => rename H into HV end.
      destruct (app_values _ Hv1 _ _ _ _ _ _ Ht1 HV Ht2 Hv2) as [X [HsX HtX]].
      exists X. split; auto.
      eapply rt_trans; [apply rt_appl; [auto | apply Hs1]|].
      eapply rt_trans; [apply rt_appr; [auto | apply Hs2]|]. auto.
    + match goal with H : Reduction e1 _ |- _ => rename H into Hr1 end.
      destruct (IHEquiTypingC1 eq_refl _ Hr1) as [X [HsX HtX]].
      exists (e_app X e2'). split.
      * apply rt_appl; auto.
      * eapply ECTyping_app; eauto.
    + match goal with H : Reduction e2 _ |- _ => rename H into Hr2 end.
      destruct (src_value_tgt _ _ _ _ H eq_refl ltac:(auto))
        as [v1 [Hs1 [Hv1 Ht1]]].
      destruct (IHEquiTypingC2 eq_refl _ Hr2) as [X [HsX HtX]].
      exists (e_app v1 X). split.
      * eapply rt_trans; [apply rt_appl; [auto | apply Hs1]|].
        apply rt_appr; auto.
      * eapply ECTyping_app; eauto.
    + exfalso. eapply EquiTypingC_no_cast; eauto.
  - destruct (IHEquiTypingC eq_refl _ Hr) as [X [HsX HtX]].
    exists (e_cast c X). split.
    + apply rt_cast; eauto using TypCast_lc.
    + eapply ECTyping_eq; eauto.
Qed.

Lemma bwd_sim : forall G e A e', EquiTypingC G e A e' -> G = nil ->
  forall e'', Reduction e' e'' ->
  exists e1, e ==>* e1 /\ EquiTypingC nil e1 A e''.
Proof.
  induction 1; intros HG e0 Hr; subst.
  - inversion Hr.
  - inversion Hr.
  - inversion Hr.
  - destruct (EquiTypingC_lc _ _ _ _ H) as [Hl1 Hl1'].
    destruct (EquiTypingC_lc _ _ _ _ H0) as [Hl2 Hl2'].
    inversion Hr; subst.
    + pose proof (EquiTypingC_value_src _ ltac:(eassumption) _ _ _ H0) as HV.
      inversion H; subst.
      inversion Hl1; subst.
      eexists. split.
      * apply rt_step. apply Red_beta; auto.
      * eapply EquiTypingC_beta; eauto.
    + match goal with H : Reduction e1' _ |- _ => rename H into Hr1 end.
      destruct (IHEquiTypingC1 eq_refl _ Hr1) as [X [HsX HtX]].
      exists (e_app X e2). split.
      * apply rt_appl; auto.
      * eapply ECTyping_app; eauto.
    + match goal with H : Reduction e2' _ |- _ => rename H into Hr2 end.
      pose proof (EquiTypingC_value_src _ ltac:(eassumption) _ _ _ H) as HV.
      destruct (IHEquiTypingC2 eq_refl _ Hr2) as [X [HsX HtX]].
      exists (e_app e1 X). split.
      * apply rt_appr; auto.
      * eapply ECTyping_app; eauto.
    + inversion H; subst.
      match goal with H : TypCast _ _ _ _ (c_arrow _ _) |- _ => inversion H; subst end.
      match goal with H : TypCast _ _ _ A1 c1 |- _ =>
        pose proof (TypCast_rev _ _ _ _ _ H) as Hr' end.
      simpl in Hr'.
      exists (e_app e1 e2). split; [apply rt_refl|].
      eapply ECTyping_eq; [|eauto].
      eapply ECTyping_app; eauto.
      eapply ECTyping_eq; eauto.
  - inversion Hr; subst.
    + match goal with H : TypCast _ _ _ _ (c_seq _ _) |- _ => inversion H; subst end.
      exists e. split; [apply rt_refl|].
      eapply ECTyping_eq; [|eauto]. eapply ECTyping_eq; eauto.
    + match goal with H : Reduction e' _ |- _ => rename H into Hr1 end.
      destruct (IHEquiTypingC eq_refl _ Hr1) as [X [HsX HtX]].
      exists X. split; auto. eapply ECTyping_eq; eauto.
    + match goal with H : TypCast _ _ _ _ (c_unfold _) |- _ => inversion H; subst end.
      inversion H; subst.
      match goal with H : TypCast _ _ _ _ (c_fold _) |- _ => inversion H; subst end.
      exists e. split; [apply rt_refl|]. auto.
    + match goal with H : TypCast _ _ _ _ c_id |- _ => inversion H; subst end.
      exists e. split; [apply rt_refl|]. auto.
    + destruct (TypCast_fix_unfold _ _ _ H0) as [d1 [d2 [Heq Hd]]].
      rewrite Heq.
      exists e. split; [apply rt_refl|]. eapply ECTyping_eq; eauto.
Qed.

Lemma fwd_multi : forall e v, e ==>* v ->
  forall A e', EquiTypingC nil e A e' ->
  exists v', e' ==>* v' /\ EquiTypingC nil v A v'.
Proof.
  intros e v H. induction H; intros A0 e0 Ht.
  - eapply fwd_sim; eauto.
  - exists e0. split; auto. apply rt_refl.
  - destruct (IHclos_refl_trans1 _ _ Ht) as [X [HsX HtX]].
    destruct (IHclos_refl_trans2 _ _ HtX) as [Y [HsY HtY]].
    exists Y. split; auto. eapply rt_trans; eauto.
Qed.

Lemma bwd_multi : forall e' v', e' ==>* v' ->
  forall A e, EquiTypingC nil e A e' ->
  exists v, e ==>* v /\ EquiTypingC nil v A v'.
Proof.
  intros e' v' H. induction H; intros A0 e0 Ht.
  - eapply bwd_sim; eauto.
  - exists e0. split; auto. apply rt_refl.
  - destruct (IHclos_refl_trans1 _ _ Ht) as [X [HsX HtX]].
    destruct (IHclos_refl_trans2 _ _ HtX) as [Y [HsY HtY]].
    exists Y. split; auto. eapply rt_trans; eauto.
Qed.

Lemma terminate_equiv : forall e t e', EquiTypingC nil e t e' ->
  (terminate e <-> terminate e').
Proof.
  intros e t e' Ht. unfold terminate. split.
  - intros [v [Hv Hs]].
    destruct (fwd_multi _ _ Hs _ _ Ht) as [X [HsX HtX]].
    destruct (src_value_tgt _ _ _ _ HtX eq_refl Hv) as [Y [HsY [HvY _]]].
    exists Y. split; auto. eapply rt_trans; eauto.
  - intros [v' [Hv' Hs']].
    destruct (bwd_multi _ _ Hs' _ _ Ht) as [X [HsX HtX]].
    exists X. split; auto. eapply EquiTypingC_value_src; eauto.
Qed.

Theorem behavior_equiv: forall e t e',
  EquiTypingC nil e t e' ->
  (terminate e <-> terminate e') /\
  (diverge e <-> diverge e').
Proof.
  intros e t e' Ht.
  pose proof (terminate_equiv _ _ _ Ht) as Hte.
  split; auto.
  unfold diverge. unfold terminate in Hte. tauto.
Qed.
