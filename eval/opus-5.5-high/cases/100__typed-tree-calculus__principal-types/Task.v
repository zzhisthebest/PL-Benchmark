Require Import String Arith Lia Bool List Nat.

Require Import terms types subtypes derive.

Open Scope string_scope.

Open Scope nat_scope.

Set Default Proof Using "Type".

Lemma relocate_spec : forall i k n, relocate i k n = if k <=? i then n + i else i.
Proof.
  intros; unfold relocate; destruct (test k i) as [H|H];
  destruct (Nat.leb_spec k i); try lia; reflexivity.
Qed.

Lemma insert_Var_spec : forall N i k,
    insert_Var N i k = if k <? i then Var (Nat.pred i) else if k =? i then lift k N else Var i.
Proof.
  intros; unfold insert_Var; destruct (compare k i) as [[H|H]|H];
  destruct (Nat.ltb_spec k i); destruct (Nat.eqb_spec k i); try lia; subst; reflexivity.
Qed.

Ltac dbsimpl :=
  repeat (progress (cbn [lift_rec subst_rec] in *; rewrite ?relocate_spec, ?insert_Var_spec in *) ||
          match goal with
          | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b)
          | |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
          | |- context [?a =? ?b] => destruct (Nat.eqb_spec a b)
          end); try lia; try (f_equal; lia).

Lemma lift_rec_0 : forall t k, lift_rec t k 0 = t.
Proof. induction t; intros; cbn [lift_rec]; [dbsimpl | f_equal; auto ..]. Qed.

Lemma lift_lift_rec : forall t k m n p, k <= n -> n <= m + k ->
    lift_rec (lift_rec t k m) n p = lift_rec t k (p + m).
Proof.
  induction t; intros; cbn [lift_rec]; [dbsimpl | f_equal; apply IHt; lia | f_equal; auto ..].
Qed.

Lemma lift_rec_lift_rec_perm : forall t i m k n, i <= k ->
    lift_rec (lift_rec t i m) (m + k) n = lift_rec (lift_rec t k n) i m.
Proof.
  induction t; intros; cbn [lift_rec];
    [dbsimpl | rewrite <- Nat.add_succ_r; f_equal; apply IHt; lia | f_equal; auto ..].
Qed.

Ltac eqbs := repeat match goal with |- context[?a =? ?b] => destruct (Nat.eqb_spec a b) end;
             try reflexivity; try lia.

Lemma lift_rec_subst_rec : forall U V k p n,
    lift_rec (subst_rec U V k) (p + k) n = subst_rec (lift_rec U (S (p + k)) n) (lift_rec V p n) k.
Proof.
  induction U; intros; cbn [lift_rec subst_rec];
    [ | rewrite <- Nat.add_succ_r; f_equal; apply IHU | f_equal; auto .. ].
  dbsimpl; subst; unfold lift.
  rewrite (Nat.add_comm p n), lift_rec_lift_rec_perm by lia; reflexivity.
Qed.

Lemma subst_rec_lift_rec1 : forall U V n p k, n <= k ->
    subst_rec (lift_rec U n p) V (p + k) = lift_rec (subst_rec U V k) n p.
Proof.
  induction U; intros; cbn [lift_rec subst_rec];
    [ | rewrite <- Nat.add_succ_r; f_equal; apply IHU; lia | f_equal; auto .. ].
  dbsimpl; subst; unfold lift.
  rewrite lift_lift_rec by lia; reflexivity.
Qed.

Lemma simple_subst_gen : forall t U k p n, k <= p -> p <= n + k ->
    subst_rec (lift_rec t k (S n)) U p = lift_rec t k n.
Proof.
  induction t; intros; cbn [lift_rec subst_rec];
    [ dbsimpl | f_equal; apply IHt; lia | f_equal; auto .. ].
Qed.

Lemma simple_subst : forall t U k, subst_rec (lift_rec t k 1) U k = t.
Proof. intros; rewrite simple_subst_gen by lia; apply lift_rec_0. Qed.

Lemma subst_var0 : forall u k, subst_rec (lift_rec u (S k) 1) (Var 0) k = u.
Proof.
  induction u; intros; cbn [lift_rec subst_rec];
    [ dbsimpl; subst; unfold lift; dbsimpl | f_equal; auto .. ].
Qed.

Lemma subst_rec_subst_rec : forall V U W n p,
    subst_rec (subst_rec V U n) W (p + n) =
    subst_rec (subst_rec V W (S (p + n))) (subst_rec U W p) n.
Proof.
  induction V; intros; cbn [lift_rec subst_rec];
    [ | rewrite <- Nat.add_succ_r; f_equal; apply IHV | f_equal; auto .. ].
  dbsimpl; subst; unfold lift.
  - rewrite simple_subst_gen by lia; reflexivity.
  - rewrite (Nat.add_comm p n), subst_rec_lift_rec1 by lia; reflexivity.
Qed.

Lemma variant_lift : forall ty pos j k n, j < k ->
    variant pos j (lift_rec ty k n) = variant pos j ty.
Proof.
  induction ty; intros; cbn [lift_rec variant];
    [ rewrite relocate_spec; destruct (Nat.leb_spec k n); cbn [variant]; eqbs
    | apply IHty; lia | rewrite IHty1, IHty2 by lia; reflexivity | reflexivity
    | apply IHty; lia | rewrite IHty1, IHty2 by lia; reflexivity | apply IHty; lia ].
Qed.

Lemma variant_lift_true : forall N pos d m k, d <= m -> m < d + k ->
    variant pos m (lift_rec N d k) = true.
Proof.
  induction N; intros; cbn [lift_rec variant];
    [ rewrite relocate_spec; destruct (Nat.leb_spec d n); cbn [variant]; eqbs
    | apply IHN; lia | rewrite IHN1, IHN2 by lia; reflexivity | reflexivity
    | apply IHN; lia | rewrite IHN1, IHN2 by lia; reflexivity | apply IHN; lia ].
Qed.

Lemma variant_subst : forall ty pos j N k, j < k ->
    variant pos j (subst_rec ty N k) = variant pos j ty.
Proof.
  induction ty; intros; cbn [subst_rec variant];
    [ | apply IHty; lia | rewrite IHty1, IHty2 by lia; reflexivity | reflexivity
    | apply IHty; lia | rewrite IHty1, IHty2 by lia; reflexivity | apply IHty; lia ].
  rewrite insert_Var_spec.
  destruct (Nat.ltb_spec k n); [|destruct (Nat.eqb_spec k n)]; cbn [variant].
  - eqbs.
  - subst; unfold lift; rewrite variant_lift_true by lia.
    eqbs.
  - reflexivity.
Qed.

Lemma lift_rec_quant : forall m X k n, lift_rec (quant m X) k n = quant m (lift_rec X (m + k) n).
Proof. induction m; intros; simpl; [reflexivity | rewrite IHm; reflexivity]. Qed.

Lemma subst_rec_quant : forall m X N k, subst_rec (quant m X) N k = quant m (subst_rec X N (m + k)).
Proof. induction m; intros; simpl; [reflexivity | rewrite IHm; reflexivity]. Qed.

Lemma program_type_lift : forall p k n, lift_rec (program_type p) k n = program_type p.
Proof.
  induction p; intros; simpl; auto.
  specialize (IHp1 k n); destruct (program_type p1); simpl in *; try reflexivity;
    inversion IHp1; rewrite ?H0, IHp2; reflexivity.
Qed.

Lemma program_type_subst : forall p N k, subst_rec (program_type p) N k = program_type p.
Proof.
  induction p; intros; simpl; auto.
  specialize (IHp1 N k); destruct (program_type p1); simpl in *; try reflexivity;
    inversion IHp1; rewrite ?H0, IHp2; reflexivity.
Qed.

Lemma omega2_ty_lift : forall k n, lift_rec omega2_ty k n = omega2_ty.
Proof.
  intros; unfold omega2_ty, omega21_ty, omega22_ty; cbn [lift_rec].
  rewrite !program_type_lift; reflexivity.
Qed.

Lemma omega2_ty_subst : forall N k, subst_rec omega2_ty N k = omega2_ty.
Proof.
  intros; unfold omega2_ty, omega21_ty, omega22_ty; cbn [subst_rec].
  rewrite !program_type_subst; reflexivity.
Qed.

Lemma eval_ty_lift : forall k n, lift_rec eval_ty k n = eval_ty.
Proof. intros; unfold eval_ty; cbn [quant lift_rec]; dbsimpl. Qed.

Lemma eval_ty_subst : forall N k, subst_rec eval_ty N k = eval_ty.
Proof. intros; unfold eval_ty; cbn [quant subst_rec]; dbsimpl. Qed.

Lemma eager_ty_lift : forall k n, lift_rec eager_ty k n = eager_ty.
Proof. intros; unfold eager_ty; cbn [quant lift_rec]; dbsimpl. Qed.

Lemma eager_ty_subst : forall N k, subst_rec eager_ty N k = eager_ty.
Proof. intros; unfold eager_ty; cbn [quant subst_rec]; dbsimpl. Qed.

Lemma lift_subst0 : forall U V k n,
    lift_rec (subst U V) k n = subst (lift_rec U (S k) n) (lift_rec V k n).
Proof.
  intros; unfold subst; pose proof (lift_rec_subst_rec U V 0 k n) as E.
  rewrite Nat.add_0_r in E; exact E.
Qed.

Lemma subst_subst0 : forall U V N k,
    subst_rec (subst U V) N k = subst (subst_rec U N (S k)) (subst_rec V N k).
Proof.
  intros; unfold subst; pose proof (subst_rec_subst_rec U V N 0 k) as E.
  rewrite Nat.add_0_r in E; exact E.
Qed.

Lemma subtype_lift : forall T1 T2, subtype T1 T2 ->
    forall k n, subtype (lift_rec T1 k n) (lift_rec T2 k n).
Proof.
  induction 1; intros; cbn [lift_rec]; try (econstructor; eauto; fail).
  - rewrite lift_subst0; apply sub_inst.
  - unfold lift; pose proof (lift_rec_lift_rec_perm ty 0 1 k n) as E; simpl in E.
    rewrite E by lia; apply sub_lift.
  - rewrite omega2_ty_lift, !lift_rec_quant; apply sub_recursion.
  - pose proof (sub_tree (lift_rec ty (S k) n) (lift_rec uty k n)) as T.
    pose proof (lift_rec_lift_rec_perm ty 1 1 (S k) n) as E1; simpl in E1.
    pose proof (lift_rec_lift_rec_perm ty 1 2 (S k) n) as E2; simpl in E2.
    cbn [quant lift_rec] in *; rewrite !lift_subst0; cbn [lift_rec]; rewrite E1, E2 by lia.
    rewrite !relocate_spec; cbn [Nat.leb].
    apply T. unfold covariant in *; rewrite variant_lift by lia; assumption.
Qed.

Lemma subtype_subst : forall T1 T2, subtype T1 T2 ->
    forall N k, subtype (subst_rec T1 N k) (subst_rec T2 N k).
Proof.
  induction 1; intros; cbn [subst_rec]; try (econstructor; eauto; fail).
  - rewrite subst_subst0; apply sub_inst.
  - unfold lift; pose proof (subst_rec_lift_rec1 ty N 0 1 k) as E; simpl in E.
    rewrite E by lia; apply sub_lift.
  - rewrite omega2_ty_subst, !subst_rec_quant; apply sub_recursion.
  - pose proof (sub_tree (subst_rec ty N (S k)) (subst_rec uty N k)) as T.
    pose proof (subst_rec_lift_rec1 ty N 1 1 (S k)) as E1; simpl in E1.
    pose proof (subst_rec_lift_rec1 ty N 1 2 (S k)) as E2; simpl in E2.
    cbn [quant subst_rec] in *; rewrite !subst_subst0; cbn [subst_rec]; rewrite E1, E2 by lia.
    rewrite !insert_Var_spec; cbn [Nat.ltb Nat.leb Nat.eqb].
    apply T. unfold covariant in *; rewrite variant_subst by lia; assumption.
Qed.

(* Types above Leaf: every function type above Leaf behaves like Leaf. *)
Fixpoint above_leaf (Y : dtype) : Prop :=
  match Y with
  | Leaf => True
  | Funty a b => subtype (Stem a) b
  | Asf Y1 => above_leaf Y1
  | Quant Y1 => above_leaf Y1
  | _ => False
  end.

(* Types above Stem a. *)
Fixpoint above_stem (a Y : dtype) : Prop :=
  match Y with
  | Stem b => subtype a b
  | Funty b c => subtype (Fork a b) c
  | Asf Y1 => above_stem a Y1
  | Quant Y1 => above_stem (lift 1 a) Y1
  | _ => False
  end.

Lemma above_leaf_lift : forall Y k n, above_leaf Y -> above_leaf (lift_rec Y k n).
Proof.
  induction Y; intros; cbn [lift_rec above_leaf] in *; auto.
  apply (subtype_lift _ _ H k n).
Qed.

Lemma above_leaf_subst : forall Y N k, above_leaf Y -> above_leaf (subst_rec Y N k).
Proof.
  induction Y; intros; cbn [subst_rec above_leaf] in *; auto.
  - contradiction.
  - apply (subtype_subst _ _ H N k).
Qed.

Lemma above_stem_lift : forall Y a k n, above_stem a Y -> above_stem (lift_rec a k n) (lift_rec Y k n).
Proof.
  induction Y; intros; cbn [lift_rec above_stem] in *; auto.
  - unfold lift in *.
    pose proof (lift_rec_lift_rec_perm a 0 1 k n) as E; simpl in E.
    rewrite <- E by lia; apply IHY; assumption.
  - apply (subtype_lift _ _ H k n).
  - apply (subtype_lift _ _ H k n).
Qed.

Lemma above_stem_subst : forall Y a N k, above_stem a Y -> above_stem (subst_rec a N k) (subst_rec Y N k).
Proof.
  induction Y; intros; cbn [subst_rec above_stem] in *; auto.
  - contradiction.
  - unfold lift in *.
    pose proof (subst_rec_lift_rec1 a N 0 1 k) as E; simpl in E.
    rewrite <- E by lia; apply IHY; assumption.
  - apply (subtype_subst _ _ H N k).
  - apply (subtype_subst _ _ H N k).
Qed.

Lemma quant_inst0 : forall u, subtype (Quant (lift_rec u 1 1)) u.
Proof.
  intros; pattern u at 2; rewrite <- (subst_var0 u 0); apply sub_inst.
Qed.

Lemma above_leaf_up : forall Y1 Y2, subtype Y1 Y2 -> above_leaf Y1 -> above_leaf Y2.
Proof.
  induction 1; intros; cbn [above_leaf] in *; auto; try contradiction.
  - eapply sub_trans; [apply sub_stem; eassumption|].
    eapply sub_trans; eassumption.
  - eapply sub_trans; [apply sub_lift|].
    unfold lift; cbn [lift_rec]; apply sub_quant.
    eapply sub_trans; [apply sub_stem, quant_inst0|]; assumption.
  - apply above_leaf_subst; assumption.
  - apply above_leaf_lift; assumption.
  - apply sub_zero.
Qed.

Lemma above_stem_up : forall Y1 Y2, subtype Y1 Y2 -> forall a, above_stem a Y1 -> above_stem a Y2.
Proof.
  induction 1; intros; cbn [above_stem] in *; auto; try contradiction.
  - eapply sub_trans; eassumption.
  - eapply sub_trans; [apply sub_fork; [apply sub_zero|eassumption]|].
    eapply sub_trans; eassumption.
  - eapply sub_trans; [apply sub_lift|]; apply sub_quant; assumption.
  - eapply sub_trans; [apply sub_lift|].
    unfold lift; cbn [lift_rec]; apply sub_quant.
    eapply sub_trans; [apply sub_fork; [apply sub_zero|apply quant_inst0]|]; assumption.
  - unfold lift in H; rewrite <- (simple_subst a u 0).
    apply above_stem_subst; assumption.
  - apply above_stem_lift; assumption.
  - apply sub_fork; [assumption|apply sub_zero].
Qed.

Theorem programs_have_types: forall p gamma, program p -> derive gamma p (program_type p).
Proof.
  intros p gamma Hp; induction Hp; simpl.
  - apply derive_node, sub_zero.
  - eapply derive_app; [|eassumption].
    apply derive_node, sub_leaf_fun.
  - eapply derive_app; [|eassumption].
    eapply derive_app; [|eassumption].
    apply derive_node.
    eapply sub_trans; [apply sub_leaf_fun|].
    apply sub_funty; [apply sub_zero|apply sub_stem_fun].
Qed.


Lemma derive_app_inv : forall gamma M N ty, derive gamma (M @ N) ty ->
    exists u, derive gamma M (Funty u ty) /\ derive gamma N u.
Proof. intros; inversion H; subst; eauto. Qed.

Lemma derive_node_inv : forall gamma ty, derive gamma Node ty -> subtype Leaf ty.
Proof. intros; inversion H; subst; assumption. Qed.

Theorem programs_have_principal_types:
  forall p, program p ->
            forall gamma ty, derive gamma p ty -> subtype (program_type p) ty.
Proof.
  intros p Hp; induction Hp; intros gamma ty D; simpl.
  - apply (derive_node_inv _ _ D).
  - destruct (derive_app_inv _ _ _ _ D) as (u & D1 & D2).
    pose proof (above_leaf_up _ _ (derive_node_inv _ _ D1) Logic.I) as L; simpl in L.
    eapply sub_trans; [apply sub_stem; eapply IHHp; eassumption|]; assumption.
  - destruct (derive_app_inv _ _ _ _ D) as (u & D1 & D2).
    destruct (derive_app_inv _ _ _ _ D1) as (u0 & D3 & D4).
    pose proof (above_leaf_up _ _ (derive_node_inv _ _ D3) Logic.I) as L; simpl in L.
    assert (S0 : above_stem u0 (Stem u0)) by apply sub_zero.
    pose proof (above_stem_up _ _ L u0 S0) as L2; simpl in L2.
    eapply sub_trans; [|exact L2].
    apply sub_fork; [eapply IHHp1 | eapply IHHp2]; eassumption.
Qed.
