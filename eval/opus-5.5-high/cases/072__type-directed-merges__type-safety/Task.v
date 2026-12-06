Require Import Metalib.Metatheory.
Require Import syntax_ott.
From Stdlib Require Import Lia.

(** * Locally nameless infrastructure *)

Fixpoint fv_exp (e : exp) : atoms :=
  match e with
  | e_var_b _ => empty
  | e_var_f x => singleton x
  | e_top => empty
  | e_lit _ => empty
  | e_abs _ e _ => fv_exp e
  | e_fixpoint e _ => fv_exp e
  | e_app e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_merge e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_anno e _ => fv_exp e
  end.

Fixpoint subst_exp (u : exp) (x : atom) (e : exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f y => if x == y then u else e_var_f y
  | e_top => e_top
  | e_lit i5 => e_lit i5
  | e_abs A e B => e_abs A (subst_exp u x e) B
  | e_fixpoint e A => e_fixpoint (subst_exp u x e) A
  | e_app e1 e2 => e_app (subst_exp u x e1) (subst_exp u x e2)
  | e_merge e1 e2 => e_merge (subst_exp u x e1) (subst_exp u x e2)
  | e_anno e A => e_anno (subst_exp u x e) A
  end.

Fixpoint deg (n : nat) (e : exp) : Prop :=
  match e with
  | e_var_b k => k < n
  | e_var_f _ => True
  | e_top => True
  | e_lit _ => True
  | e_abs _ e _ => deg (S n) e
  | e_fixpoint e _ => deg (S n) e
  | e_app e1 e2 => deg n e1 /\ deg n e2
  | e_merge e1 e2 => deg n e1 /\ deg n e2
  | e_anno e _ => deg n e
  end.

Fixpoint size_exp (e : exp) : nat :=
  match e with
  | e_var_b _ => 1
  | e_var_f _ => 1
  | e_top => 1
  | e_lit _ => 1
  | e_abs _ e _ => S (size_exp e)
  | e_fixpoint e _ => S (size_exp e)
  | e_app e1 e2 => S (size_exp e1 + size_exp e2)
  | e_merge e1 e2 => S (size_exp e1 + size_exp e2)
  | e_anno e _ => S (size_exp e)
  end.

Lemma deg_mono : forall e n m, deg n e -> n <= m -> deg m e.
Proof.
  induction e; simpl; intros; try tauto; try lia.
  - eapply IHe; eauto; lia.
  - eapply IHe; eauto; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
Qed.

Lemma open_deg_id : forall e k u, deg k e -> open_exp_wrt_exp_rec k u e = e.
Proof.
  induction e; simpl; intros; try f_equal; try tauto; eauto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; auto; lia.
  - destruct H; auto.
  - destruct H; auto.
  - destruct H; auto.
  - destruct H; auto.
Qed.

Lemma deg_open : forall e n u, deg (S n) e -> deg n u ->
  deg n (open_exp_wrt_exp_rec n u e).
Proof.
  induction e; simpl; intros; try tauto.
  - destruct (lt_eq_lt_dec n n0) as [[]|]; simpl; auto; lia.
  - apply IHe; auto. eapply deg_mono; eauto.
  - apply IHe; auto. eapply deg_mono; eauto.
  - destruct H; split; auto.
  - destruct H; split; auto.
  - auto.
Qed.

Lemma deg_open_inv : forall e n u, deg n (open_exp_wrt_exp_rec n u e) -> deg (S n) e.
Proof.
  induction e; simpl; intros; try tauto.
  - destruct (lt_eq_lt_dec n n0) as [[]|]; simpl in *; lia.
  - eauto.
  - eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
Qed.

Lemma lc_deg : forall e, lc_exp e -> deg 0 e.
Proof.
  induction 1; simpl; auto.
  - eapply deg_open_inv. apply (H0 (fresh nil)).
  - eapply deg_open_inv. apply (H0 (fresh nil)).
Qed.

Lemma size_open_var : forall e k x,
  size_exp (open_exp_wrt_exp_rec k (e_var_f x) e) = size_exp e.
Proof.
  induction e; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma deg_lc_size : forall n e, size_exp e < n -> deg 0 e -> lc_exp e.
Proof.
  induction n; intros; [lia|].
  destruct e; simpl in *; try (econstructor; eauto; fail).
  - lia.
  - constructor. intros. apply IHn.
    + unfold open_exp_wrt_exp. rewrite size_open_var. lia.
    + apply deg_open; simpl; auto.
  - constructor. intros. apply IHn.
    + unfold open_exp_wrt_exp. rewrite size_open_var. lia.
    + apply deg_open; simpl; auto.
  - destruct H0. constructor; apply IHn; auto; lia.
  - destruct H0. constructor; apply IHn; auto; lia.
  - constructor; apply IHn; auto; lia.
Qed.

Lemma deg_lc : forall e, deg 0 e -> lc_exp e.
Proof. intros. eapply deg_lc_size; eauto. Qed.

Lemma lc_open : forall e v, deg 1 e -> lc_exp v -> lc_exp (open_exp_wrt_exp e v).
Proof.
  intros. apply deg_lc. apply deg_open; auto. apply lc_deg; auto.
Qed.

Lemma subst_fresh : forall e u x, x `notin` fv_exp e -> subst_exp u x e = e.
Proof.
  induction e; simpl; intros; f_equal; auto.
  destruct (x0 == x); subst; auto. fsetdec.
Qed.

Lemma subst_open : forall e u x v k, deg 0 u ->
  subst_exp u x (open_exp_wrt_exp_rec k v e) =
  open_exp_wrt_exp_rec k (subst_exp u x v) (subst_exp u x e).
Proof.
  induction e; simpl; intros; f_equal; auto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
  - destruct (x0 == x); simpl; auto.
    rewrite open_deg_id; auto. eapply deg_mono; eauto; lia.
Qed.

Lemma subst_open_var : forall e u x y, x <> y -> deg 0 u ->
  subst_exp u x (open_exp_wrt_exp e (e_var_f y)) =
  open_exp_wrt_exp (subst_exp u x e) (e_var_f y).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_open; auto.
  simpl. destruct (x == y); subst; auto. congruence.
Qed.

Lemma subst_intro_rec : forall e u x k, x `notin` fv_exp e ->
  open_exp_wrt_exp_rec k u e =
  subst_exp u x (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  induction e; simpl; intros; try (f_equal; auto; fail).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
    destruct (x == x); congruence.
  - destruct (x0 == x); subst; auto. fsetdec.
Qed.

Lemma subst_intro : forall e u x, x `notin` fv_exp e ->
  open_exp_wrt_exp e u = subst_exp u x (open_exp_wrt_exp e (e_var_f x)).
Proof. intros. apply subst_intro_rec; auto. Qed.

Lemma deg_subst : forall e n u x, deg n e -> deg 0 u -> deg n (subst_exp u x e).
Proof.
  induction e; simpl; intros; try tauto.
  - destruct (x0 == x); simpl; auto. eapply deg_mono; eauto; lia.
  - eauto.
  - eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
Qed.

Lemma fv_open_lower : forall e k u,
  fv_exp e [<=] fv_exp (open_exp_wrt_exp_rec k u e).
Proof.
  induction e; simpl; intros; try fsetdec; eauto.
  - specialize (IHe1 k u); specialize (IHe2 k u). fsetdec.
  - specialize (IHe1 k u); specialize (IHe2 k u). fsetdec.
Qed.


(** * Subtyping *)

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A.
  - apply S_z.
  - apply S_top.
  - apply S_arr; auto.
  - apply S_andr; [apply S_andl1 | apply S_andl2]; auto.
Qed.

Lemma sub_and_inv : forall T A B, sub T (t_and A B) -> sub T A /\ sub T B.
Proof.
  intros T A B H. remember (t_and A B) as C0. revert A B HeqC0.
  induction H; intros; inversion HeqC0; subst.
  - destruct (IHsub _ _ eq_refl); split; apply S_andl1; auto.
  - destruct (IHsub _ _ eq_refl); split; apply S_andl2; auto.
  - auto.
Qed.

Lemma topLike_sub : forall A B, sub A B -> topLike A -> topLike B.
Proof.
  induction 1; intros HT; inversion HT; subst; try constructor; auto.
  all: apply IHsub; constructor.
Qed.

Lemma sub_topLike : forall B, topLike B -> forall A, sub A B.
Proof.
  induction 1; intros; constructor; auto.
Qed.

Lemma sub_trans : forall B A C, sub A B -> sub B C -> sub A C.
Proof.
  induction B; intros A C HAB HBC.
  - remember t_int as B0. induction HBC; subst; try discriminate; auto;
      try constructor; auto.
  - remember t_top as B0. induction HBC; subst; try discriminate; auto;
      try constructor; auto.
  - remember (t_arrow B1 B2) as B0. induction HBC; subst; try discriminate.
    + apply S_top.
    + apply S_toparr; auto.
    + inversion HeqB0; subst. clear HeqB0.
      rename B0 into C1, B3 into C2. clear IHHBC1 IHHBC2.
      remember (t_arrow B1 B2) as B4. induction HAB; inversion HeqB4; subst.
      * apply S_toparr. eauto.
      * apply S_arr; eauto.
      * apply S_andl1; auto.
      * apply S_andl2; auto.
    + apply S_andr; auto.
  - remember (t_and B1 B2) as B0. induction HBC; subst; try discriminate;
      try constructor; auto.
    + inversion HeqB0; subst. apply sub_and_inv in HAB. destruct HAB. eauto.
    + inversion HeqB0; subst. apply sub_and_inv in HAB. destruct HAB. eauto.
Qed.

Lemma topLike_dec : forall A, topLike A \/ ~ topLike A.
Proof.
  induction A.
  - right; intro H; inversion H.
  - left; constructor.
  - destruct IHA2; [left; constructor; auto | right; intro H'; inversion H'; auto].
  - destruct IHA1; [destruct IHA2|].
    + left; constructor; auto.
    + right; intro H'; inversion H'; auto.
    + right; intro H'; inversion H'; auto.
Qed.


(** * Typed reduction *)

Lemma TR_lc : forall v A w, TypedReduce v A w -> lc_exp v /\ lc_exp w.
Proof.
  induction 1; split; try tauto; try (constructor; auto; fail).
  - apply deg_lc. simpl. auto.
  - apply deg_lc. apply lc_deg in H. simpl in *. auto.
  - constructor; tauto.
  - constructor; tauto.
  - constructor; tauto.
Qed.

Lemma TR_value : forall v A w, TypedReduce v A w -> value v -> value w.
Proof.
  induction 1; intros Hv; try constructor; auto.
  - apply deg_lc. simpl. auto.
  - apply lc_deg in H. apply deg_lc. simpl in *. auto.
  - inversion Hv; auto.
  - inversion Hv; auto.
Qed.

Fixpoint canon (A : typ) : exp :=
  match A with
  | t_and A B => e_merge (canon A) (canon B)
  | t_arrow _ B => e_abs t_top e_top B
  | _ => e_top
  end.

Lemma TR_canon : forall v A w, TypedReduce v A w -> topLike A -> w = canon A.
Proof.
  induction 1; intros HT; inversion HT; subst; simpl; auto.
  - exfalso; auto.
  - f_equal; auto.
Qed.

Lemma TR_split : forall v1 C w, TypedReduce v1 C w ->
  forall v, (forall C' w', ord C' -> TypedReduce v1 C' w' -> TypedReduce v C' w') ->
  TypedReduce v C w.
Proof.
  induction 1; intros v0 Hv0.
  - apply Hv0; constructor.
  - apply Hv0; [constructor | constructor; auto].
  - apply Hv0; [constructor | constructor; auto].
  - apply Hv0; [constructor | constructor; auto].
  - apply Hv0; auto. apply TReduce_mergevl; auto.
  - apply Hv0; auto. apply TReduce_mergevr; auto.
  - apply TReduce_and; auto.
Qed.

Lemma TR_trans_ord : forall v A v1, TypedReduce v A v1 ->
  forall C w, ord C -> TypedReduce v1 C w -> TypedReduce v C w.
Proof.
  induction 1; intros C0 w HC HR.
  - auto.
  - inversion HR; subst; try (inversion HC; fail).
    + constructor; auto.
    + constructor; auto.
  - inversion HR; subst; try (inversion HC; fail).
    + constructor; auto.
    + constructor; auto.
    + exfalso. apply H5. eapply topLike_sub; eauto.
  - inversion HR; subst; try (inversion HC; fail).
    + constructor; auto.
    + constructor; auto.
    + apply TReduce_arrow; auto. eapply sub_trans; eauto.
  - apply TReduce_mergevl; auto.
  - apply TReduce_mergevr; auto.
  - assert (lc_exp v) by (apply TR_lc in H; tauto).
    inversion HR; subst; try (inversion HC; fail).
    + constructor; auto.
    + constructor; auto.
    + auto.
    + auto.
Qed.

Lemma TR_trans : forall v A v1 C w,
  TypedReduce v A v1 -> TypedReduce v1 C w -> TypedReduce v C w.
Proof.
  intros. eapply TR_split; eauto.
  intros. eapply TR_trans_ord; eauto.
Qed.


(** * Typing infrastructure *)

Lemma typing_uniq : forall G e A, Etyping G e A -> uniq G.
Proof.
  induction 1; auto.
  - pick fresh x for L. specialize (H0 x Fr). inversion H0; auto.
  - pick fresh x for L. specialize (H0 x Fr). inversion H0; auto.
Qed.

Lemma typing_lc : forall G e A, Etyping G e A -> lc_exp e.
Proof.
  induction 1; try (constructor; auto; fail).
  - apply deg_lc. simpl. pick fresh x for L.
    eapply deg_open_inv. apply lc_deg. apply (H0 x Fr).
  - apply deg_lc. simpl. pick fresh x for L.
    eapply deg_open_inv. apply lc_deg. apply (H0 x Fr).
Qed.

Lemma typing_fv : forall G e A, Etyping G e A -> fv_exp e [<=] dom G.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_In in H0. fsetdec.
  - pick fresh x for (L `union` fv_exp e `union` dom G).
    specialize (H0 x ltac:(auto)). simpl in H0.
    pose proof (fv_open_lower e 0 (e_var_f x)).
    unfold open_exp_wrt_exp in H0. fsetdec.
  - pick fresh x for (L `union` fv_exp e `union` dom G).
    specialize (H0 x ltac:(auto)). simpl in H0.
    pose proof (fv_open_lower e 0 (e_var_f x)).
    unfold open_exp_wrt_exp in H0. fsetdec.
Qed.

Lemma typing_weaken : forall F E G e A,
  Etyping (F ++ G) e A -> uniq (F ++ E ++ G) -> Etyping (F ++ E ++ G) e A.
Proof.
  intros F E G e A H. remember (F ++ G) as G0. revert F HeqG0.
  induction H; intros F HeqG0 Hu; subst.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto; apply binds_weaken; auto.
  - apply (Etyp_abs (L `union` dom (F ++ E ++ G)) _ _ _ _ _ B); auto.
    intros x Fr. rewrite_env ((x ~ A ++ F) ++ E ++ G).
    apply H0; auto. simpl_env. apply uniq_push; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - apply (Etyp_fix (L `union` dom (F ++ E ++ G))); auto.
    intros x Fr. rewrite_env ((x ~ A ++ F) ++ E ++ G).
    apply H0; auto. simpl_env. apply uniq_push; auto.
  - apply Etyp_mergev; auto.
Qed.

Lemma typing_subst : forall F x U G e A u,
  Etyping (F ++ x ~ U ++ G) e A -> Etyping G u U ->
  Etyping (F ++ G) (subst_exp u x e) A.
Proof.
  intros F x U G e A u H. remember (F ++ x ~ U ++ G) as G0. revert F HeqG0.
  induction H; intros F HeqG0 Hu; subst; simpl.
  - constructor. eapply uniq_remove_mid; eauto.
  - constructor. eapply uniq_remove_mid; eauto.
  - destruct (x == x0); subst.
    + assert (A = U) by (eapply binds_mid_eq; eauto). subst.
      rewrite_env (nil ++ F ++ G). apply typing_weaken; simpl; auto.
      eapply uniq_remove_mid; eauto.
    + constructor. eapply uniq_remove_mid; eauto.
      eapply binds_remove_mid; eauto.
  - assert (lc_exp u) by (eapply typing_lc; eauto).
    apply (Etyp_abs (L `union` singleton x) _ _ _ _ _ B); auto.
    intros y Fr. rewrite <- subst_open_var; auto using lc_deg.
    rewrite_env ((y ~ A ++ F) ++ G). apply H0; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - assert (lc_exp u) by (eapply typing_lc; eauto).
    apply (Etyp_fix (L `union` singleton x)); auto.
    intros y Fr. rewrite <- subst_open_var; auto using lc_deg.
    rewrite_env ((y ~ A ++ F) ++ G). apply H0; auto.
  - pose proof (typing_fv _ _ _ H1). pose proof (typing_fv _ _ _ H2). simpl in *.
    rewrite (subst_fresh v1); [|fsetdec].
    rewrite (subst_fresh v2); [|fsetdec].
    apply Etyp_mergev; auto. apply uniq_remove_mid with (F := x ~ U); auto.
Qed.

Lemma typing_open : forall L A e B u,
  (forall x, x `notin` L -> Etyping ((x, A) :: nil) (open_exp_wrt_exp e (e_var_f x)) B) ->
  Etyping nil u A -> Etyping nil (open_exp_wrt_exp e u) B.
Proof.
  intros. pick fresh x for (L `union` fv_exp e).
  rewrite (subst_intro e u x); auto.
  rewrite_env (nil ++ (nil : ctx)). eapply typing_subst; eauto.
  simpl_env. apply H; auto.
Qed.


(** * Determinism of typed reduction *)

Definition shape (A T : typ) : Prop :=
  match A with
  | t_int => sub T t_int
  | t_top => True
  | t_arrow _ D => exists X, forall Y, sub Y X -> sub T (t_arrow Y D)
  | t_and _ _ => False
  end.

Lemma shape_and_l : forall A T1 T2, shape A T1 -> shape A (t_and T1 T2).
Proof.
  destruct A; simpl; intros; auto.
  - apply S_andl1; auto.
  - destruct H as [X HX]. exists X. intros. apply S_andl1; auto.
Qed.

Lemma shape_and_r : forall A T1 T2, shape A T2 -> shape A (t_and T1 T2).
Proof.
  destruct A; simpl; intros; auto.
  - apply S_andl2; auto.
  - destruct H as [X HX]. exists X. intros. apply S_andl2; auto.
Qed.

Lemma TR_shape : forall v A w, TypedReduce v A w -> ord A ->
  forall G T, Etyping G v T -> shape A T.
Proof.
  induction 1; intros HA G T HT; simpl; auto.
  - inversion HT; subst. apply S_z.
  - exists t_top. intros. apply sub_topLike. constructor; auto.
  - inversion HT; subst. exists C0. intros. apply S_arr; auto.
  - inversion HT; subst; apply shape_and_l; eauto.
  - inversion HT; subst; apply shape_and_r; eauto.
  - inversion HA.
Qed.

Lemma shape_disjoint : forall A T1 T2, ord A -> shape A T1 -> shape A T2 ->
  disjointSpec T1 T2 -> topLike A.
Proof.
  intros A T1 T2 HA H1 H2 HD. destruct A; simpl in *.
  - apply HD; auto.
  - constructor.
  - destruct H1 as [X1 H1]. destruct H2 as [X2 H2].
    assert (topLike (t_arrow (t_and X1 X2) A2)).
    { apply HD; [apply H1 | apply H2]; [apply S_andl1 | apply S_andl2]; apply sub_refl. }
    inversion H; subst. constructor; auto.
  - inversion HA.
Qed.

Lemma merge_disjoint_toplike : forall v1 v2 A w1 w2 G T1 T2,
  TypedReduce v1 A w1 -> TypedReduce v2 A w2 -> ord A ->
  Etyping G v1 T1 -> Etyping G v2 T2 -> disjointSpec T1 T2 -> topLike A.
Proof.
  intros. apply (shape_disjoint A T1 T2); auto.
  - eapply (TR_shape v1 A w1); eauto.
  - eapply (TR_shape v2 A w2); eauto.
Qed.

Lemma TR_canon2 : forall v1 v2 A w1 w2, TypedReduce v1 A w1 -> TypedReduce v2 A w2 ->
  topLike A -> w1 = w2.
Proof.
  intros. rewrite (TR_canon _ _ _ H H1). rewrite (TR_canon _ _ _ H0 H1). auto.
Qed.

Lemma TR_unique : forall v A w1, TypedReduce v A w1 ->
  forall w2, TypedReduce v A w2 -> value v -> forall G T, Etyping G v T -> w1 = w2.
Proof.
  induction 1; intros w2 HR2 Hv G T HT.
  - inversion HR2; subst; auto; inversion Hv.
  - apply (TR_canon2 v v t_top e_top w2); auto; constructor; auto.
  - apply (TR_canon2 v v (t_arrow A B) (e_abs t_top e_top B) w2); auto; constructor; auto.
  - destruct (topLike_dec (t_arrow C D)) as [HTL|HNTL].
    + eapply TR_canon2; [constructor; eauto | eauto | auto].
    + inversion HR2; subst; auto. exfalso; auto.
  - destruct (topLike_dec A) as [HTL|HNTL]; [eapply TR_canon2; eauto|].
    inversion Hv; subst.
    inversion HR2; subst; try (exfalso; apply HNTL; constructor; auto; fail).
    + inversion HT; subst; eauto.
    + inversion HT; subst.
      * exfalso. apply HNTL.
        eapply merge_disjoint_toplike with (v1 := v1) (v2 := v2); eauto.
      * match goal with H : consistencySpec _ _ |- _ => eapply H; eauto end.
    + inversion H1.
  - destruct (topLike_dec A) as [HTL|HNTL]; [eapply TR_canon2; eauto|].
    inversion Hv; subst.
    inversion HR2; subst; try (exfalso; apply HNTL; constructor; auto; fail).
    + inversion HT; subst.
      * exfalso. apply HNTL.
        eapply merge_disjoint_toplike with (v1 := v1) (v2 := v2); eauto.
      * symmetry. match goal with H : consistencySpec _ _ |- _ => eapply H; eauto end.
    + inversion HT; subst; eauto.
    + inversion H1.
  - inversion HR2; subst; try (match goal with H : ord (t_and _ _) |- _ => inversion H end).
    f_equal; eauto.
Qed.


Lemma TR_preservation : forall v A w, TypedReduce v A w ->
  value v -> forall T, Etyping nil v T -> Etyping nil w A.
Proof.
  intros v A w H. induction H; intros Hv T HT.
  - constructor; auto.
  - constructor; auto.
  - apply (Etyp_abs empty _ _ _ _ _ t_top).
    + intros. unfold open_exp_wrt_exp. simpl. constructor.
      apply uniq_push; auto.
    + apply S_top.
    + apply sub_topLike; auto.
  - inversion HT; subst.
    eapply Etyp_abs; eauto. eapply sub_trans; eauto.
  - inversion Hv; subst. inversion HT; subst; eauto.
  - inversion Hv; subst. inversion HT; subst; eauto.
  - apply Etyp_mergev; eauto.
    + constructor; eapply TR_value; eauto.
    + intros C w1 w2 H1 H2.
      eapply TR_unique; [eapply TR_trans; [apply H | apply H1] | eapply TR_trans; [apply H0 | apply H2] | eauto | eauto].
Qed.

Lemma TR_progress_ord : forall v, value v -> forall T, Etyping nil v T ->
  forall C, ord C -> ~ topLike C -> sub T C -> exists w, TypedReduce v C w.
Proof.
  induction 1; intros T HT C HA HNT HS.
  - inversion HT; subst. inversion HS; subst; try (inversion HA; fail).
    + exfalso; auto using TL_top.
    + exfalso. apply HNT. constructor. eapply topLike_sub; eauto. constructor.
  - inversion HT; subst. inversion HS; subst; try (inversion HA; fail).
    + eexists; constructor.
    + exfalso; auto using TL_top.
    + exfalso. apply HNT. constructor. eapply topLike_sub; eauto. constructor.
  - inversion HT; subst. inversion HS; subst; try (inversion HA; fail).
    + exfalso; auto using TL_top.
    + exfalso. apply HNT. constructor. eapply topLike_sub; eauto. constructor.
    + eexists. apply TReduce_arrow; auto.
      * intro. apply HNT. constructor; auto.
      * eapply sub_trans; eauto.
  - assert (lc_exp v1 /\ lc_exp v2) as [Hl1 Hl2].
    { inversion HT; subst; split; eapply typing_lc; eauto. }
    inversion HT; subst; inversion HS; subst; try (inversion HA; fail);
      try (exfalso; auto using TL_top; fail);
      try (exfalso; apply HNT; constructor; eapply topLike_sub; eauto; constructor; fail).
    all: try (destruct (IHvalue1 _ ltac:(eassumption) C) as [w Hw]; auto;
              exists w; apply TReduce_mergevl; auto; fail).
    all: try (destruct (IHvalue2 _ ltac:(eassumption) C) as [w Hw]; auto;
              exists w; apply TReduce_mergevr; auto; fail).
Qed.

Lemma TR_progress : forall A v T, value v -> Etyping nil v T -> sub T A ->
  exists w, TypedReduce v A w.
Proof.
  induction A; intros v T Hv HT HS.
  - destruct (topLike_dec t_int) as [H|H]; [inversion H|].
    eapply TR_progress_ord; eauto. constructor.
  - eexists. constructor. eapply typing_lc; eauto.
  - destruct (topLike_dec A2) as [H|H].
    + eexists. constructor; auto. eapply typing_lc; eauto.
    + eapply TR_progress_ord; eauto. constructor.
      intro H'; inversion H'; auto.
  - apply sub_and_inv in HS. destruct HS.
    destruct (IHA1 v T) as [w1 ?]; auto.
    destruct (IHA2 v T) as [w2 ?]; auto.
    eexists. apply TReduce_and; eauto.
Qed.

Lemma value_no_step : forall v, value v -> forall e0, step v e0 -> False.
Proof.
  induction 1; intros e0 Hs; inversion Hs; subst; eauto.
Qed.


Theorem preservation : forall e e' A,
    Etyping nil e A ->
    step e e' ->
    Etyping nil e' A.
Proof.
  intros e e' A HT Hs. revert A HT.
  induction Hs; intros T HT.
  - inversion HT; subst.
    match goal with H : Etyping nil (e_abs _ _ _) _ |- _ => inversion H; subst end.
    eapply Etyp_anno; eauto.
    eapply typing_open; eauto.
    eapply TR_preservation; eauto.
  - inversion HT; subst. eapply TR_preservation; eauto.
  - inversion HT; subst. eapply Etyp_app; eauto.
  - inversion HT; subst. eapply Etyp_app; eauto.
  - inversion HT; subst.
    + eapply Etyp_merge; eauto.
    + exfalso. match goal with H : value (e_merge _ _) |- _ => inversion H; subst end.
      match goal with Hs : step ?a ?b, Hv : value ?a |- _ => exact (value_no_step a Hv b Hs) end.
  - inversion HT; subst.
    + eapply Etyp_merge; eauto.
    + exfalso. match goal with H : value (e_merge _ _) |- _ => inversion H; subst end.
      match goal with Hs : step ?a ?b, Hv : value ?a |- _ => exact (value_no_step a Hv b Hs) end.
  - inversion HT; subst. eapply Etyp_anno; eauto.
  - inversion HT; subst. eapply typing_open; eauto.
Qed.

Theorem progress : forall e A,
    Etyping nil e A ->
    value e \/ exists e', step e e'.
Proof.
  intros e A HT. remember nil as G. revert HeqG.
  induction HT; intros; subst.
  - left; constructor.
  - left; constructor.
  - inversion H0.
  - left. constructor. eapply typing_lc. eapply Etyp_abs; eauto.
  - right. destruct (IHHT2 eq_refl) as [Hv1 | [e1' Hs1]].
    + destruct (IHHT1 eq_refl) as [Hv2 | [e2' Hs2]].
      * inversion Hv1; subst; inversion HT2; subst.
        destruct (TR_progress A0 e2 A) as [w Hw]; auto.
        eexists. apply Step_beta; eauto.
      * eexists. apply Step_appr; eauto.
    + eexists. apply Step_appl; eauto. eapply typing_lc; eauto.
  - destruct (IHHT1 eq_refl) as [Hv1 | [e1' Hs1]].
    + destruct (IHHT2 eq_refl) as [Hv2 | [e2' Hs2]].
      * left. constructor; auto.
      * right. eexists. apply Step_merger; eauto.
    + right. eexists. apply Step_mergel; eauto. eapply typing_lc; eauto.
  - right. destruct (IHHT eq_refl) as [Hv | [e' Hs]].
    + destruct (TR_progress A e B) as [w Hw]; auto.
      eexists. apply Step_annov; eauto.
    + eexists. apply Step_anno; eauto.
  - right. eexists. apply Step_fix. eapply typing_lc. eapply Etyp_fix; eauto.
  - left; auto.
Qed.

