Require Import String Arith Lia Bool List Nat Datatypes.

Require Import terms types subtypes derive.

Set Default Proof Using "Type".

(* ---------- de Bruijn arithmetic ---------- *)

Lemma relocate_ge : forall i k n, k <= i -> relocate i k n = n + i.
Proof. intros. unfold relocate. destruct (test k i); [reflexivity | lia]. Qed.
Lemma relocate_lt : forall i k n, i < k -> relocate i k n = i.
Proof. intros. unfold relocate. destruct (test k i); [lia | reflexivity]. Qed.
Lemma insert_Var_lt : forall N i k, k < i -> insert_Var N i k = Var (pred i).
Proof. intros. unfold insert_Var. destruct (compare k i) as [[H1|H1]|H1]; try reflexivity; lia. Qed.
Lemma insert_Var_eq : forall N k, insert_Var N k k = lift k N.
Proof. intros. unfold insert_Var. destruct (compare k k) as [[H1|H1]|H1]; try reflexivity; lia. Qed.
Lemma insert_Var_gt : forall N i k, i < k -> insert_Var N i k = Var i.
Proof. intros. unfold insert_Var. destruct (compare k i) as [[H1|H1]|H1]; try reflexivity; lia. Qed.

Lemma insert_Var_eq2 : forall N i k, k = i -> insert_Var N i k = lift k N.
Proof. intros; subst; apply insert_Var_eq. Qed.

Ltac var_rw :=
  repeat match goal with
  | |- context [relocate ?i ?k ?n] =>
     lazymatch i with context [relocate] => fail | context [insert_Var] => fail | _ =>
     let H := fresh in destruct (le_lt_dec k i) as [H|H];
       [rewrite (relocate_ge i k n H) | rewrite (relocate_lt i k n H)] end
  | |- context [insert_Var ?N ?i ?k] =>
     lazymatch i with context [relocate] => fail | context [insert_Var] => fail | _ =>
     let H := fresh in destruct (lt_eq_lt_dec k i) as [[H|H]|H];
       [rewrite (insert_Var_lt N i k H) | rewrite (insert_Var_eq2 N i k H)
       | rewrite (insert_Var_gt N i k H)] end
  end.

Ltac var_solve := repeat (progress (unfold lift in *; simpl; var_rw)); try (f_equal; lia); try lia.

Lemma lift_rec0 : forall M k, lift_rec M k 0 = M.
Proof.
  induction M; intros; simpl; try rewrite IHM; try rewrite IHM1; try rewrite IHM2; auto.
  var_rw; auto.
Qed.

Lemma lift_lift : forall M k p i n, k <= p ->
  lift_rec (lift_rec M k i) (i + p) n = lift_rec (lift_rec M p n) k i.
Proof.
  induction M; intros; simpl; try (f_equal; auto; fail).
  - var_solve.
  - f_equal. replace (S (i + p)) with (i + S p) by lia. apply IHM. lia.
Qed.

Lemma lift_lift_add : forall M k p i n, k <= p -> p <= i + k ->
  lift_rec (lift_rec M k i) p n = lift_rec M k (n + i).
Proof.
  induction M; intros; simpl; try (f_equal; auto; fail).
  - var_solve.
  - f_equal. apply IHM; lia.
Qed.

Lemma subst_lift_cancel : forall M N k p n, k <= p -> p <= n + k ->
  subst_rec (lift_rec M k (S n)) N p = lift_rec M k n.
Proof.
  induction M; intros; simpl; try (f_equal; auto; fail).
  - var_solve.
  - f_equal. apply IHM; lia.
Qed.

Lemma subst_lift_comm : forall M N k p n, k <= p ->
  subst_rec (lift_rec M k n) N (p + n) = lift_rec (subst_rec M N p) k n.
Proof.
  induction M; intros; simpl; try (f_equal; auto; fail).
  - var_solve. rewrite lift_lift_add by lia. f_equal; lia.
  - f_equal. replace (S (p + n)) with (S p + n) by lia. apply IHM. lia.
Qed.

Lemma lift_subst_comm : forall M N p k n,
  lift_rec (subst_rec M N p) (p + k) n = subst_rec (lift_rec M (S (p + k)) n) (lift_rec N k n) p.
Proof.
  induction M; intros; simpl; try (f_equal; auto; fail).
  - var_solve.
    apply lift_lift; lia.
  - f_equal. replace (S (p + k)) with (S p + k) by lia. apply IHM.
Qed.

Lemma subst_subst : forall V U W p n,
  subst_rec (subst_rec V U p) W (p + n) =
  subst_rec (subst_rec V W (S (p + n))) (subst_rec U W n) p.
Proof.
  induction V; intros; simpl; try (f_equal; auto; fail).
  - var_solve.
    + symmetry; apply subst_lift_cancel; lia.
    + rewrite Nat.add_comm. apply subst_lift_comm; lia.
  - f_equal. replace (S (p + n)) with (S p + n) by lia. apply IHV.
Qed.

Lemma subst_lift_var : forall Z m k,
  subst_rec (lift_rec Z (S m) (S k)) (Var k) m = lift_rec Z m k.
Proof.
  induction Z; intros; simpl; try (f_equal; auto; fail).
  - var_solve.
Qed.

(* ---------- quant ---------- *)

Lemma quant_Quant : forall n X, quant n (Quant X) = Quant (quant n X).
Proof. induction n; intros; simpl; auto. Qed.

Lemma quant_S : forall n X, quant (S n) X = Quant (quant n X).
Proof. intros. simpl. apply quant_Quant. Qed.

Lemma lift_quant : forall n X k m, lift_rec (quant n X) k m = quant n (lift_rec X (n + k) m).
Proof.
  induction n; intros; simpl; auto.
  all: try (rewrite IHn; simpl; reflexivity).
Qed.

Lemma subst_quant : forall n X u k, subst_rec (quant n X) u k = quant n (subst_rec X u (n + k)).
Proof.
  induction n; intros; simpl; auto.
  all: try (rewrite IHn; simpl; reflexivity).
Qed.

Lemma quant_mono : forall n X Y, subtype X Y -> subtype (quant n X) (quant n Y).
Proof.
  induction n; intros; simpl; auto. apply IHn. apply sub_quant. auto.
Qed.

Lemma quant_dist : forall n X Y, subtype (quant n (Funty X Y)) (Funty (quant n X) (quant n Y)).
Proof.
  induction n; intros. simpl. apply sub_zero.
  rewrite !quant_S. eapply sub_trans. apply sub_quant. apply IHn. apply sub_dist.
Qed.

Lemma lift_n_sub : forall n X, subtype X (quant n (lift_rec X 0 n)).
Proof.
  induction n; intros.
  - simpl. rewrite lift_rec0. apply sub_zero.
  - rewrite quant_S. rewrite <- quant_Quant. eapply sub_trans. apply IHn.
    apply quant_mono. eapply sub_trans. apply sub_lift. unfold lift.
    rewrite lift_lift_add by lia. replace (1 + n) with (S n) by lia. apply sub_zero.
Qed.

Lemma QL : forall k Z, subtype (quant k (lift_rec Z k k)) Z.
Proof.
  induction k; intros.
  - simpl. rewrite lift_rec0. apply sub_zero.
  - rewrite quant_S. eapply sub_trans. apply (sub_inst _ (Var k)).
    unfold subst. rewrite subst_quant. rewrite Nat.add_0_r.
    rewrite subst_lift_var. apply IHk.
Qed.

Lemma lift1Q : forall X, subtype (lift_rec (Quant X) 0 1) X.
Proof.
  intros. pose proof (QL 1 X). simpl in H. simpl. exact H.
Qed.

Lemma subst_lift1 : forall A u, subst_rec (lift_rec A 0 1) u 0 = A.
Proof. intros. rewrite subst_lift_cancel by lia. apply lift_rec0. Qed.

(* ---------- variance ---------- *)

Lemma if_neq_true : forall m j (pos : bool), m <> j -> (if m =? j then pos else true) = true.
Proof. intros. destruct (m =? j) eqn:E; auto. apply Nat.eqb_eq in E. lia. Qed.

Lemma variant_lift_out : forall u pos m p n, p <= m -> m < p + n ->
  variant pos m (lift_rec u p n) = true.
Proof.
  induction u; intros; simpl; auto.
  - var_rw; simpl; apply if_neq_true; lia.
  - apply IHu; lia.
  - rewrite IHu1, IHu2; auto.
  - rewrite IHu1, IHu2; auto.
Qed.

Lemma variant_lift : forall ty pos m p n, m < p -> variant pos m ty = true ->
  variant pos m (lift_rec ty p n) = true.
Proof.
  induction ty; intros; simpl in *; auto.
  - var_rw; simpl; auto. apply if_neq_true; lia.
  - apply IHty; auto; lia.
  - apply andb_true_iff in H0 as [? ?]. rewrite IHty1, IHty2; auto.
  - apply andb_true_iff in H0 as [? ?]. rewrite IHty1, IHty2; auto.
Qed.

Lemma variant_subst : forall ty pos m j u, m < j -> variant pos m ty = true ->
  variant pos m (subst_rec ty u j) = true.
Proof.
  induction ty; intros; simpl in *; auto.
  - var_rw; simpl; auto.
    + apply if_neq_true; lia.
    + unfold lift. apply variant_lift_out; lia.
  - apply IHty; auto; lia.
  - apply andb_true_iff in H0 as [? ?]. rewrite IHty1, IHty2; auto.
  - apply andb_true_iff in H0 as [? ?]. rewrite IHty1, IHty2; auto.
Qed.

Lemma covariant_lift : forall ty k n, covariant ty -> covariant (lift_rec ty (S k) n).
Proof. unfold covariant. intros. apply variant_lift; auto; lia. Qed.

Lemma covariant_subst : forall ty u k, covariant ty -> covariant (subst_rec ty u (S k)).
Proof. unfold covariant. intros. apply variant_subst; auto; lia. Qed.

(* ---------- closed types ---------- *)

Fixpoint novar (t : dtype) : bool :=
  match t with
  | Var _ => false
  | Quant a => novar a
  | Funty a b => novar a && novar b
  | Leaf => true
  | Stem a => novar a
  | Fork a b => novar a && novar b
  | Asf a => novar a
  end.

Lemma novar_lift : forall t k n, novar t = true -> lift_rec t k n = t.
Proof.
  induction t; intros; simpl in *; try discriminate; auto;
  try (apply andb_true_iff in H as [? ?]); f_equal; auto.
Qed.

Lemma novar_subst : forall t u k, novar t = true -> subst_rec t u k = t.
Proof.
  induction t; intros; simpl in *; try discriminate; auto;
  try (apply andb_true_iff in H as [? ?]); f_equal; auto.
Qed.

Lemma novar_pt : forall p, novar (program_type p) = true.
Proof.
  induction p; simpl; auto.
  destruct (program_type p1); simpl in *; auto; rewrite ?IHp1, ?IHp2; auto.
Qed.

Lemma novar_omega2 : novar omega2_ty = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lift_eager : forall k n, lift_rec eager_ty k n = eager_ty.
Proof. intros. unfold eager_ty. simpl. rewrite !relocate_lt by lia. reflexivity. Qed.
Lemma lift_eval : forall k n, lift_rec eval_ty k n = eval_ty.
Proof. intros. unfold eval_ty. simpl. rewrite !relocate_lt by lia. reflexivity. Qed.
Lemma subst_eager : forall u k, subst_rec eager_ty u k = eager_ty.
Proof. intros. unfold eager_ty. simpl. rewrite !insert_Var_gt by lia. reflexivity. Qed.
Lemma subst_eval : forall u k, subst_rec eval_ty u k = eval_ty.
Proof. intros. unfold eval_ty. simpl. rewrite !insert_Var_gt by lia. reflexivity. Qed.

Lemma lift_bfff : forall w k n, lift_rec (bfff_aug w) k n = bfff_aug (lift_rec w k n).
Proof. intros. unfold bfff_aug. cbn [lift_rec]. rewrite lift_eval. reflexivity. Qed.
Lemma lift_bffs : forall w k n, lift_rec (bffs_aug w) k n = bffs_aug (lift_rec w k n).
Proof. intros. unfold bffs_aug. cbn [lift_rec]. rewrite lift_eager, lift_bfff. reflexivity. Qed.
Lemma subst_bfff : forall w u k, subst_rec (bfff_aug w) u k = bfff_aug (subst_rec w u k).
Proof. intros. unfold bfff_aug. cbn [subst_rec]. rewrite subst_eval. reflexivity. Qed.
Lemma subst_bffs : forall w u k, subst_rec (bffs_aug w) u k = bffs_aug (subst_rec w u k).
Proof. intros. unfold bffs_aug. cbn [subst_rec]. rewrite subst_eager, subst_bfff. reflexivity. Qed.

(* ---------- tree components ---------- *)

Definition TS ty := quant 1 (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0)))).
Definition TF2 ty := quant 2 (Funty (Var 1) (Funty (Var 0) (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0))))).

Lemma sub_tree' : forall ty uty, covariant ty ->
  subtype (Fork (Fork (subst ty Leaf) (TS ty)) (TF2 ty)) (Funty uty (subst ty uty)).
Proof. intros. apply sub_tree. auto. Qed.

Lemma lift_subst0 : forall M N k n,
  lift_rec (subst M N) k n = subst (lift_rec M (S k) n) (lift_rec N k n).
Proof. intros. unfold subst. apply (lift_subst_comm M N 0 k n). Qed.

Lemma subst_subst0 : forall M N u k,
  subst_rec (subst M N) u k = subst (subst_rec M u (S k)) (subst_rec N u k).
Proof. intros. unfold subst. apply (subst_subst M N u 0 k). Qed.

Lemma TS_lift : forall ty k n, lift_rec (TS ty) k n = TS (lift_rec ty (S k) n).
Proof.
  intros. unfold TS. simpl. rewrite relocate_lt by lia. rewrite lift_subst0. simpl.
  rewrite relocate_lt by lia. assert (E := lift_lift ty 1 (S k) 1 n ltac:(lia)). simpl in E. rewrite E. reflexivity.
Qed.

Lemma TF2_lift : forall ty k n, lift_rec (TF2 ty) k n = TF2 (lift_rec ty (S k) n).
Proof.
  intros. unfold TF2. simpl. rewrite !relocate_lt by lia. rewrite lift_subst0. simpl.
  rewrite !relocate_lt by lia. assert (E := lift_lift ty 1 (S k) 2 n ltac:(lia)). simpl in E. rewrite E. reflexivity.
Qed.

Lemma TS_subst : forall ty u k, subst_rec (TS ty) u k = TS (subst_rec ty u (S k)).
Proof.
  intros. unfold TS. simpl. rewrite insert_Var_gt by lia. rewrite subst_subst0. simpl.
  rewrite insert_Var_gt by lia. assert (E := subst_lift_comm ty u 1 (S k) 1 ltac:(lia)). simpl in E. rewrite <- plus_n_Sm, <- plus_n_O in E. rewrite E. reflexivity.
Qed.

Lemma TF2_subst : forall ty u k, subst_rec (TF2 ty) u k = TF2 (subst_rec ty u (S k)).
Proof.
  intros. unfold TF2. simpl. rewrite !insert_Var_gt by lia. rewrite subst_subst0. simpl.
  rewrite !insert_Var_gt by lia. assert (E := subst_lift_comm ty u 1 (S k) 2 ltac:(lia)). simpl in E. rewrite <- !plus_n_Sm, <- plus_n_O in E. rewrite E. reflexivity.
Qed.

Lemma TS_inst : forall ty W, subtype (TS ty) (Funty W (subst ty (Stem W))).
Proof.
  intros. unfold TS. simpl. eapply sub_trans. apply (sub_inst _ W).
  unfold subst at 1. simpl. rewrite insert_Var_eq. unfold lift. rewrite lift_rec0.
  rewrite (subst_subst0 (lift_rec ty 1 1) (Stem (Var 0)) W 0).
  rewrite subst_lift_cancel by lia. rewrite lift_rec0. simpl. rewrite insert_Var_eq.
  unfold lift. rewrite lift_rec0. apply sub_zero.
Qed.

Lemma TF2_inst : forall ty W1 W2,
  subtype (TF2 ty) (Funty W1 (Funty W2 (subst ty (Fork W1 W2)))).
Proof.
  intros. unfold TF2. simpl. eapply sub_trans. apply (sub_inst _ W1).
  unfold subst at 1. simpl. rewrite insert_Var_eq. rewrite insert_Var_gt by lia.
  rewrite (subst_subst0 (lift_rec ty 1 2) (Fork (Var 1) (Var 0)) W1 1).
  rewrite subst_lift_cancel by lia. simpl. rewrite insert_Var_eq. rewrite insert_Var_gt by lia.
  eapply sub_trans. apply (sub_inst _ W2).
  unfold subst at 1. simpl. rewrite insert_Var_eq. unfold lift. rewrite lift_rec0.
  rewrite subst_lift1.
  rewrite (subst_subst0 (lift_rec ty 1 1) (Fork (lift_rec W1 0 1) (Var 0)) W2 0).
  rewrite subst_lift_cancel by lia. rewrite lift_rec0. simpl. rewrite insert_Var_eq.
  unfold lift. rewrite lift_rec0. rewrite subst_lift1. apply sub_zero.
Qed.

(* ---------- stability of subtyping ---------- *)

Lemma tree_lhs_lift : forall ty k n,
  lift_rec (Fork (Fork (subst ty Leaf) (TS ty)) (TF2 ty)) k n =
  Fork (Fork (subst (lift_rec ty (S k) n) Leaf) (TS (lift_rec ty (S k) n))) (TF2 (lift_rec ty (S k) n)).
Proof. intros. cbn [lift_rec]. rewrite lift_subst0, TS_lift, TF2_lift. reflexivity. Qed.

Lemma tree_lhs_subst : forall ty u k,
  subst_rec (Fork (Fork (subst ty Leaf) (TS ty)) (TF2 ty)) u k =
  Fork (Fork (subst (subst_rec ty u (S k)) Leaf) (TS (subst_rec ty u (S k)))) (TF2 (subst_rec ty u (S k))).
Proof. intros. cbn [subst_rec]. rewrite subst_subst0, TS_subst, TF2_subst. reflexivity. Qed.

Lemma sub_lift_rec : forall A B, subtype A B -> forall k n, subtype (lift_rec A k n) (lift_rec B k n).
Proof.
  induction 1; intros kk nn.
  - apply sub_zero.
  - eapply sub_trans; eauto.
  - cbn [lift_rec]. apply sub_stem; auto.
  - cbn [lift_rec]. apply sub_fork; auto.
  - cbn [lift_rec]. apply sub_asf; auto.
  - cbn [lift_rec]. apply sub_funty; auto.
  - cbn [lift_rec]. apply sub_quant; auto.
  - cbn [lift_rec]. apply sub_quant_stem.
  - cbn [lift_rec]. apply sub_quant_fork.
  - cbn [lift_rec]. apply sub_quant_asf.
  - cbn [lift_rec]. apply sub_dist.
  - cbn [lift_rec]. rewrite lift_subst0. apply sub_inst.
  - cbn [lift_rec]. unfold lift. assert (E := lift_lift ty 0 kk 1 nn ltac:(lia)). simpl in E.
    rewrite E. apply sub_lift.
  - cbn [lift_rec]. apply sub_leaf_fun.
  - cbn [lift_rec]. apply sub_stem_fun.
  - cbn [lift_rec]. apply sub_fork_leaf.
  - cbn [lift_rec]. apply sub_fork_stem.
  - cbn [lift_rec]. apply sub_fork_fork_leaf.
  - cbn [lift_rec]. apply sub_fork_fork_stem.
  - cbn [lift_rec]. apply sub_fork_fork_fork.
  - cbn [lift_rec]. rewrite novar_lift by apply novar_omega2. rewrite lift_quant. cbn [lift_rec].
    apply sub_recursion.
  - change (subtype (lift_rec (Fork (Fork (subst ty Leaf) (TS ty)) (TF2 ty)) kk nn)
                    (lift_rec (Funty uty (subst ty uty)) kk nn)).
    rewrite tree_lhs_lift. cbn [lift_rec]. rewrite lift_subst0.
    apply sub_tree'. apply covariant_lift. auto.
  - cbn [lift_rec]. apply sub_to_asf.
  - cbn [lift_rec]. apply sub_from_asf.
  - cbn [lift_rec]. rewrite lift_bffs. apply sub_bffs.
  - cbn [lift_rec]. rewrite lift_bfff. apply sub_bfff.
Qed.

Lemma sub_subst_rec : forall A B, subtype A B -> forall u kk, subtype (subst_rec A u kk) (subst_rec B u kk).
Proof.
  induction 1; intros u' kk.
  - apply sub_zero.
  - eapply sub_trans; eauto.
  - cbn [subst_rec]. apply sub_stem; auto.
  - cbn [subst_rec]. apply sub_fork; auto.
  - cbn [subst_rec]. apply sub_asf; auto.
  - cbn [subst_rec]. apply sub_funty; auto.
  - cbn [subst_rec]. apply sub_quant; auto.
  - cbn [subst_rec]. apply sub_quant_stem.
  - cbn [subst_rec]. apply sub_quant_fork.
  - cbn [subst_rec]. apply sub_quant_asf.
  - cbn [subst_rec]. apply sub_dist.
  - cbn [subst_rec]. rewrite subst_subst0. apply sub_inst.
  - cbn [subst_rec]. unfold lift. assert (E := subst_lift_comm ty u' 0 kk 1 ltac:(lia)).
    rewrite Nat.add_1_r in E. rewrite E. apply sub_lift.
  - cbn [subst_rec]. apply sub_leaf_fun.
  - cbn [subst_rec]. apply sub_stem_fun.
  - cbn [subst_rec]. apply sub_fork_leaf.
  - cbn [subst_rec]. apply sub_fork_stem.
  - cbn [subst_rec]. apply sub_fork_fork_leaf.
  - cbn [subst_rec]. apply sub_fork_fork_stem.
  - cbn [subst_rec]. apply sub_fork_fork_fork.
  - cbn [subst_rec]. rewrite novar_subst by apply novar_omega2. rewrite subst_quant. cbn [subst_rec].
    apply sub_recursion.
  - change (subtype (subst_rec (Fork (Fork (subst ty Leaf) (TS ty)) (TF2 ty)) u' kk)
                    (subst_rec (Funty uty (subst ty uty)) u' kk)).
    rewrite tree_lhs_subst. cbn [subst_rec]. rewrite subst_subst0.
    apply sub_tree'. apply covariant_subst. auto.
  - cbn [subst_rec]. apply sub_to_asf.
  - cbn [subst_rec]. apply sub_from_asf.
  - cbn [subst_rec]. rewrite subst_bffs. apply sub_bffs.
  - cbn [subst_rec]. rewrite subst_bfff. apply sub_bfff.
Qed.

Lemma lift_mono : forall A B n, subtype A B -> subtype (lift_rec A 0 n) (lift_rec B 0 n).
Proof. intros. apply sub_lift_rec. auto. Qed.

Lemma variant_mono : forall ty pos m X Y, variant pos m ty = true -> subtype X Y ->
  if pos then subtype (subst_rec ty X m) (subst_rec ty Y m)
  else subtype (subst_rec ty Y m) (subst_rec ty X m).
Proof.
  induction ty; intros pos m X Y H HXY; simpl in *.
  - destruct (lt_eq_lt_dec m n) as [[H1|H1]|H1].
    + rewrite !insert_Var_lt by lia. destruct pos; apply sub_zero.
    + subst. rewrite !insert_Var_eq. rewrite Nat.eqb_refl in H. subst.
      unfold lift. apply sub_lift_rec. auto.
    + rewrite !insert_Var_gt by lia. destruct pos; apply sub_zero.
  - specialize (IHty pos (S m) X Y H HXY). destruct pos; apply sub_quant; auto.
  - apply andb_true_iff in H as [H1 H2].
    specialize (IHty1 _ _ _ _ H1 HXY). specialize (IHty2 _ _ _ _ H2 HXY).
    destruct pos; simpl in IHty1; apply sub_funty; auto.
  - destruct pos; apply sub_zero.
  - specialize (IHty pos m X Y H HXY). destruct pos; apply sub_stem; auto.
  - apply andb_true_iff in H as [H1 H2].
    specialize (IHty1 _ _ _ _ H1 HXY). specialize (IHty2 _ _ _ _ H2 HXY).
    destruct pos; apply sub_fork; auto.
  - specialize (IHty pos m X Y H HXY). destruct pos; apply sub_asf; auto.
Qed.

Lemma cov_mono : forall ty X Y, covariant ty -> subtype X Y -> subtype (subst ty X) (subst ty Y).
Proof. intros. exact (variant_mono ty true 0 X Y H H0). Qed.

(* useful derived subtypings *)

Lemma sub_quant_intro : forall X, subtype X (Quant (lift_rec X 0 1)).
Proof. intros. apply sub_lift. Qed.

Lemma quant_leaf : subtype (Quant Leaf) Leaf.
Proof. exact (sub_inst Leaf Leaf). Qed.

Lemma quant_closed : forall X, novar X = true -> subtype (Quant X) X.
Proof.
  intros. eapply sub_trans. apply (sub_inst X Leaf). unfold subst. rewrite novar_subst; auto.
  apply sub_zero.
Qed.

Lemma closed_quant_n : forall X n, novar X = true -> subtype X (quant n X).
Proof.
  intros. eapply sub_trans. apply (lift_n_sub n). rewrite novar_lift; auto. apply sub_zero.
Qed.

Lemma quant_out : forall X Y, subtype (lift_rec X 0 1) Y -> subtype X (Quant Y).
Proof. intros. eapply sub_trans. apply sub_lift. apply sub_quant. auto. Qed.

Lemma subst_lift1_comm : forall A u k,
  subst_rec (lift_rec A 0 1) u (S k) = lift_rec (subst_rec A u k) 0 1.
Proof. intros. replace (S k) with (k + 1) by lia. apply subst_lift_comm. lia. Qed.

Lemma lift_lift1_comm : forall A k n,
  lift_rec (lift_rec A 0 1) (S k) n = lift_rec (lift_rec A k n) 0 1.
Proof. intros. exact (lift_lift A 0 k 1 n (Nat.le_0_l k)). Qed.

Lemma lift_lift1_n : forall A n, lift_rec (lift_rec A 0 n) 0 1 = lift_rec A 0 (S n).
Proof. intros. rewrite lift_lift_add by lia. reflexivity. Qed.

Lemma stem_quant : forall Z T, subtype (Stem Z) T -> subtype (Stem (Quant Z)) (Quant T).
Proof.
  intros. apply quant_out. cbn [lift_rec]. eapply sub_trans; [|exact H].
  apply sub_stem. apply lift1Q.
Qed.

Lemma fork_quant : forall A Z T, subtype (Fork (lift_rec A 0 1) Z) T ->
  subtype (Fork A (Quant Z)) (Quant T).
Proof.
  intros. apply quant_out. cbn [lift_rec]. eapply sub_trans; [|exact H].
  apply sub_fork. apply sub_zero. apply lift1Q.
Qed.

(* ---------- Leaf ---------- *)

Fixpoint Lp (C : dtype) : Prop :=
  match C with
  | Leaf => True
  | Funty Z T => subtype (Stem Z) T
  | Quant C' => Lp C'
  | Asf C' => Lp C'
  | _ => False
  end.

Lemma Lp_subst : forall C u k, Lp C -> Lp (subst_rec C u k).
Proof.
  induction C; intros; simpl in *; auto; try contradiction.
  exact (sub_subst_rec _ _ H u k).
Qed.

Lemma Lp_lift : forall C k n, Lp C -> Lp (lift_rec C k n).
Proof.
  induction C; intros; simpl in *; auto; try contradiction.
  exact (sub_lift_rec _ _ H k n).
Qed.

Lemma Lp_up : forall A B, subtype A B -> Lp A -> Lp B.
Proof.
  induction 1; simpl; intros; try contradiction; auto.
  - eapply sub_trans; [apply sub_stem; eassumption | eapply sub_trans; eassumption].
  - apply stem_quant; auto.
  - apply Lp_subst; auto.
  - apply Lp_lift; auto.
  - apply sub_zero.
Qed.

Lemma Lp_quant : forall n C, Lp (quant n C) -> Lp C.
Proof. induction n; intros; simpl in *; auto. apply IHn in H. auto. Qed.

(* ---------- Stem ---------- *)

Fixpoint St (A C : dtype) : Prop :=
  match C with
  | Stem B => subtype A B
  | Funty Z T => subtype (Fork A Z) T
  | Quant C' => St (lift_rec A 0 1) C'
  | Asf C' => St A C'
  | _ => False
  end.

Lemma St_subst : forall C A u k, St A C -> St (subst_rec A u k) (subst_rec C u k).
Proof.
  induction C; intros; simpl in *; try contradiction.
  - rewrite <- subst_lift1_comm. apply IHC. auto.
  - exact (sub_subst_rec _ _ H u k).
  - exact (sub_subst_rec _ _ H u k).
  - auto.
Qed.

Lemma St_lift : forall C A k n, St A C -> St (lift_rec A k n) (lift_rec C k n).
Proof.
  induction C; intros; simpl in *; try contradiction.
  - rewrite <- lift_lift1_comm. apply IHC. auto.
  - exact (sub_lift_rec _ _ H k n).
  - exact (sub_lift_rec _ _ H k n).
  - auto.
Qed.

Lemma St_up : forall C1 C2, subtype C1 C2 -> forall A, St A C1 -> St A C2.
Proof.
  induction 1; simpl; intros; try contradiction; auto.
  - eapply sub_trans; eauto.
  - eapply sub_trans; [apply sub_fork; [apply sub_zero | eassumption] |].
    eapply sub_trans; eassumption.
  - apply quant_out. auto.
  - apply fork_quant. auto.
  - apply St_subst with (u := u) (k := 0) in H. rewrite subst_lift1 in H. auto.
  - apply St_lift. auto.
  - apply sub_fork; auto. apply sub_zero.
Qed.

Lemma St_quant : forall n A C, St A (quant n C) -> St (lift_rec A 0 n) C.
Proof.
  induction n; intros; simpl in *.
  - rewrite lift_rec0. auto.
  - apply IHn in H. simpl in H. rewrite lift_lift1_n in H. auto.
Qed.

(* ---------- Fork (data part) ---------- *)

Fixpoint FkD (A B C : dtype) : Prop :=
  match C with
  | Fork A' B' => subtype A A' /\ subtype B B'
  | Funty _ _ => True
  | Quant C' => FkD (lift_rec A 0 1) (lift_rec B 0 1) C'
  | Asf _ => True
  | _ => False
  end.

Lemma FkD_subst : forall C A B u k, FkD A B C -> FkD (subst_rec A u k) (subst_rec B u k) (subst_rec C u k).
Proof.
  induction C; intros; simpl in *; try contradiction; auto.
  - rewrite <- !subst_lift1_comm. apply IHC. auto.
  - destruct H; split; apply sub_subst_rec; auto.
Qed.

Lemma FkD_lift : forall C A B k n, FkD A B C -> FkD (lift_rec A k n) (lift_rec B k n) (lift_rec C k n).
Proof.
  induction C; intros; simpl in *; try contradiction; auto.
  - rewrite <- !lift_lift1_comm. apply IHC. auto.
  - destruct H; split; apply sub_lift_rec; auto.
Qed.

Lemma FkD_up : forall C1 C2, subtype C1 C2 -> forall A B, FkD A B C1 -> FkD A B C2.
Proof.
  induction 1; simpl; intros; try contradiction; auto.
  - destruct H1; split; eapply sub_trans; eauto.
  - destruct H; split; apply quant_out; auto.
  - apply FkD_subst with (u := u) (k := 0) in H. rewrite !subst_lift1 in H. auto.
  - apply FkD_lift. auto.
Qed.

Lemma FkD_quant : forall n A B C, FkD A B (quant n C) -> FkD (lift_rec A 0 n) (lift_rec B 0 n) C.
Proof.
  induction n; intros; simpl in *.
  - rewrite !lift_rec0. auto.
  - apply IHn in H. simpl in H. rewrite !lift_lift1_n in H. auto.
Qed.

(* ---------- inversion corollaries ---------- *)

Lemma inv_LS : forall X, subtype Leaf (Stem X) -> False.
Proof. intros. apply Lp_up in H; simpl; auto. Qed.
Lemma inv_LF : forall X Y, subtype Leaf (Fork X Y) -> False.
Proof. intros. apply Lp_up in H; simpl; auto. Qed.
Lemma inv_LQF : forall n X Y, subtype Leaf (quant n (Fork X Y)) -> False.
Proof. intros. apply Lp_up in H; simpl; auto. apply Lp_quant in H. auto. Qed.
Lemma inv_LFun : forall X Y, subtype Leaf (Funty X Y) -> subtype (Stem X) Y.
Proof. intros. apply Lp_up in H; simpl; auto. Qed.

Lemma inv_SL : forall X, subtype (Stem X) Leaf -> False.
Proof. intros. apply (St_up _ _ H X). simpl. apply sub_zero. Qed.
Lemma inv_SS : forall X Y, subtype (Stem X) (Stem Y) -> subtype X Y.
Proof. intros. apply (St_up _ _ H X). simpl. apply sub_zero. Qed.
Lemma inv_SF : forall X Y Z, subtype (Stem X) (Fork Y Z) -> False.
Proof. intros. apply (St_up _ _ H X). simpl. apply sub_zero. Qed.
Lemma inv_SQF : forall n X Y Z, subtype (Stem X) (quant n (Fork Y Z)) -> False.
Proof.
  intros. assert (St X (quant n (Fork Y Z))) by (apply (St_up _ _ H X); simpl; apply sub_zero).
  apply St_quant in H0. auto.
Qed.
Lemma inv_SFun : forall X Z T, subtype (Stem X) (Funty Z T) -> subtype (Fork X Z) T.
Proof. intros. apply (St_up _ _ H X). simpl. apply sub_zero. Qed.

Lemma inv_FL : forall X Y, subtype (Fork X Y) Leaf -> False.
Proof. intros. apply (FkD_up _ _ H X Y). simpl. split; apply sub_zero. Qed.
Lemma inv_FS : forall X Y Z, subtype (Fork X Y) (Stem Z) -> False.
Proof. intros. apply (FkD_up _ _ H X Y). simpl. split; apply sub_zero. Qed.
Lemma inv_FF : forall X Y X' Y', subtype (Fork X Y) (Fork X' Y') -> subtype X X' /\ subtype Y Y'.
Proof. intros. apply (FkD_up _ _ H X Y). simpl. split; apply sub_zero. Qed.
Lemma inv_FQF : forall n X Y X' Y', subtype (Fork X Y) (quant n (Fork X' Y')) ->
  subtype (lift_rec X 0 n) X' /\ subtype (lift_rec Y 0 n) Y'.
Proof.
  intros. assert (FkD X Y (quant n (Fork X' Y'))) by (apply (FkD_up _ _ H X Y); simpl; split; apply sub_zero).
  apply FkD_quant in H0. auto.
Qed.

(* ---------- concrete auxiliary subtypings ---------- *)

Lemma E_eager : forall X Y, subtype eager_ty (Funty (Funty X Y) (Funty X Y)).
Proof.
  intros. unfold eager_ty. simpl. eapply sub_trans. apply (sub_inst _ Y).
  unfold subst. simpl. rewrite insert_Var_gt by lia. rewrite insert_Var_eq.
  eapply sub_trans. apply (sub_inst _ X). unfold subst. simpl.
  rewrite insert_Var_eq. unfold lift. rewrite lift_rec0, subst_lift1. apply sub_zero.
Qed.

Lemma E_eval : forall X, subtype eval_ty (Funty X (Asf X)).
Proof.
  intros. unfold eval_ty. simpl. eapply sub_trans. apply (sub_inst _ X).
  unfold subst. simpl. rewrite insert_Var_eq. unfold lift. rewrite lift_rec0. apply sub_zero.
Qed.

Lemma asf_fun : forall w Z T, subtype w (Funty Z T) -> subtype (Asf w) (Funty Z T).
Proof. intros. eapply sub_trans. apply sub_asf. eauto. apply sub_from_asf. Qed.

Lemma E2 : forall w Z X Y, subtype w (Funty Z (Funty X Y)) -> subtype (bfff_aug w) (Funty Z (Funty X Y)).
Proof.
  intros. unfold bfff_aug. eapply sub_trans; [| apply (sub_fork_stem Z (Funty X Y) (Funty X Y))].
  apply sub_fork.
  - apply sub_stem. eapply sub_trans. apply sub_fork_leaf. apply sub_funty. apply sub_zero.
    eapply sub_trans. apply E_eval. apply sub_funty. apply sub_zero. apply sub_from_asf.
  - apply asf_fun. auto.
Qed.

Lemma E3 : forall u Z V T, subtype u (Funty Z (Funty V T)) -> subtype (bffs_aug u) (Funty Z (Funty V T)).
Proof.
  intros. unfold bffs_aug. eapply sub_trans; [| apply (sub_fork_stem Z (Funty V T) (Funty V T))].
  apply sub_fork.
  - apply sub_stem. eapply sub_trans. apply sub_fork_leaf. apply sub_funty. apply sub_zero.
    apply E_eager.
  - apply E2. auto.
Qed.

Lemma bfff_mono : forall w1 w2, subtype w1 w2 -> subtype (bfff_aug w1) (bfff_aug w2).
Proof. intros. unfold bfff_aug. apply sub_fork. apply sub_zero. apply sub_asf. auto. Qed.

Lemma bffs_mono : forall w1 w2, subtype w1 w2 -> subtype (bffs_aug w1) (bffs_aug w2).
Proof. intros. unfold bffs_aug. apply sub_fork. apply sub_zero. apply bfff_mono. auto. Qed.

Lemma quant_stem_eval : subtype (Quant (Stem (Fork Leaf eval_ty))) (Stem (Fork Leaf eval_ty)).
Proof.
  eapply sub_trans. apply (sub_inst _ Leaf). unfold subst. cbn [subst_rec].
  rewrite subst_eval. apply sub_zero.
Qed.

Lemma quant_stem_eager : subtype (Quant (Stem (Fork Leaf eager_ty))) (Stem (Fork Leaf eager_ty)).
Proof.
  eapply sub_trans. apply (sub_inst _ Leaf). unfold subst. cbn [subst_rec].
  rewrite subst_eager. apply sub_zero.
Qed.

Lemma quant_bfff : forall w, subtype (Quant (bfff_aug w)) (bfff_aug (Quant w)).
Proof.
  intros. unfold bfff_aug. eapply sub_trans. apply sub_quant_fork.
  apply sub_fork. apply quant_stem_eval. apply sub_quant_asf.
Qed.

Lemma quant_bffs : forall w, subtype (Quant (bffs_aug w)) (bffs_aug (Quant w)).
Proof.
  intros. unfold bffs_aug. eapply sub_trans. apply sub_quant_fork.
  apply sub_fork. apply quant_stem_eager. apply quant_bfff.
Qed.

Lemma AsfQ : forall k P R, subtype (Asf (quant k (Funty P R))) (quant k (Funty P R)).
Proof.
  intros. eapply sub_trans. apply (lift_n_sub k). apply quant_mono. cbn [lift_rec].
  rewrite lift_quant. rewrite Nat.add_0_r. eapply sub_trans. apply sub_asf. apply QL.
  apply sub_from_asf.
Qed.

Lemma bfffQ2 : forall P P' R, subtype (bfff_aug (quant 2 (Funty P (Funty P' R)))) (quant 2 (Funty P (Funty P' R))).
Proof.
  intros. eapply sub_trans. apply (lift_n_sub 2). apply quant_mono. rewrite lift_bfff.
  rewrite lift_quant. rewrite Nat.add_0_r. eapply sub_trans. apply bfff_mono. apply QL.
  apply E2. apply sub_zero.
Qed.

(* ---------- derivations ---------- *)

Lemma derive_sub : forall g M A, derive g M A -> forall B, subtype A B -> derive g M B.
Proof.
  induction 1; intros.
  - eapply derive_ref; eauto. eapply sub_trans; eauto.
  - apply derive_node. eapply sub_trans; eauto.
  - eapply derive_app; [| eauto]. apply IHderive1. apply sub_funty; auto. apply sub_zero.
Qed.

Lemma derive_K0 : forall g X Y, derive g K (Funty X (Funty Y X)).
Proof.
  intros. unfold K. eapply derive_app with (u := Leaf).
  - apply derive_node. eapply sub_trans. apply sub_leaf_fun. apply sub_funty. apply sub_zero.
    eapply sub_trans. apply sub_stem_fun. apply sub_funty. apply sub_zero. apply sub_fork_leaf.
  - apply derive_node. apply sub_zero.
Qed.

Lemma derive_Kapp : forall g M T Z, derive g M T -> derive g (K @ M) (Funty Z T).
Proof. intros. eapply derive_app. apply derive_K0. auto. Qed.

Lemma derive_S1 : forall g a b Z V T, derive g a (Funty Z (Funty V T)) -> derive g b (Funty Z V) ->
  derive g (S1 a @ b) (Funty Z T).
Proof.
  intros. unfold S1. eapply derive_app; [| exact H0].
  eapply derive_app with (u := Stem (Funty Z (Funty V T))).
  - apply derive_node. eapply sub_trans. apply sub_leaf_fun. apply sub_funty. apply sub_zero.
    eapply sub_trans. apply sub_stem_fun. apply sub_funty. apply sub_zero. apply sub_fork_stem.
  - eapply derive_app; [| exact H]. apply derive_node. apply sub_leaf_fun.
Qed.

Lemma derive_I : forall g X, derive g I (Funty X X).
Proof.
  intros. unfold I. apply derive_S1 with (V := Funty Leaf X); apply derive_K0.
Qed.

Lemma derive_strengthen : forall x U g M T, derive ((x,U)::g) M T -> occurs x M = false -> derive g M T.
Proof.
  intros x U g M T H. remember ((x,U)::g) as g'. induction H; intros; subst.
  - simpl in H, H1. rewrite H1 in H. eapply derive_ref; eauto.
  - apply derive_node; auto.
  - simpl in H1. apply orb_false_iff in H1 as [? ?]. eapply derive_app; eauto.
Qed.

Lemma derive_star : forall x M U T g, derive ((x,U)::g) M T -> derive g (star x M) (Funty U T).
Proof.
  induction M; intros; simpl.
  - destruct (String.eqb x s) eqn:E.
    + inversion H; subst. match goal with Hg : get _ _ = Some _ |- _ => simpl in Hg; rewrite E in Hg; inversion Hg; subst end.
      apply derive_sub with (A := Funty T T). apply derive_I. apply sub_funty; [assumption | apply sub_zero].
    + apply derive_Kapp. inversion H; subst. match goal with Hg : get _ _ = Some _ |- _ => simpl in Hg; rewrite E in Hg end.
      eapply derive_ref; eauto.
  - apply derive_Kapp. inversion H; subst. apply derive_node; auto.
  - destruct (occurs x M1 || occurs x M2) eqn:E.
    + inversion H; subst. eapply derive_S1; eauto.
    + apply derive_Kapp. eapply derive_strengthen; eauto.
Qed.

Lemma derive_wait2 : forall g M N x Nt Xt U V,
  derive g M (Funty Nt (Funty Xt (Funty U V))) -> derive g N Nt -> derive g x Xt ->
  derive g (wait2 M N x) (Funty U V).
Proof.
  intros. unfold wait2. eapply derive_S1 with (V := U). 2: apply derive_I.
  eapply derive_S1 with (V := Xt). 2: apply derive_Kapp; auto.
  eapply derive_S1 with (V := Nt). 2: apply derive_Kapp; auto.
  apply derive_Kapp. auto.
Qed.

(* ---------- values and program types ---------- *)

Fixpoint isv (t : Tree) : bool :=
  match t with
  | Node => true
  | App Node a => isv a
  | App (App Node a) b => isv a && isv b
  | _ => false
  end.

Lemma inv_app : forall g M N T, derive g (M @ N) T -> exists u, derive g M (Funty u T) /\ derive g N u.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma inv_node : forall g A, derive g Node A -> subtype Leaf A.
Proof. intros. inversion H; subst. auto. Qed.

Lemma val_pt : forall t g T, isv t = true -> derive g t T -> subtype (program_type t) T.
Proof.
  induction t; intros g T Hv Hd.
  - discriminate.
  - apply inv_node in Hd. simpl. auto.
  - destruct t1 as [s | | t11 t12].
    + discriminate.
    + simpl in Hv. apply inv_app in Hd as [u [H1 H2]]. apply inv_node in H1.
      apply inv_LFun in H1. simpl. eapply sub_trans; [| exact H1]. apply sub_stem. eauto.
    + destruct t11; try discriminate. simpl in Hv. apply andb_true_iff in Hv as [Hv1 Hv2].
      apply inv_app in Hd as [u [H1 H2]]. apply IHt1 in H1; [| simpl; auto]. simpl in H1.
      apply inv_SFun in H1. simpl. eapply sub_trans; [| exact H1]. apply sub_fork. apply sub_zero. eauto.
Qed.

Lemma pt_I : forall X, subtype (program_type I) (Funty X X).
Proof. intros. apply (val_pt I nil). reflexivity. apply derive_I. Qed.

Lemma D1 : forall Q, subtype omega21_ty
  (Funty omega2_ty (Funty (Funty (Funty Q Q) Q) (Funty (Funty Q Q) Q))).
Proof.
  intros. assert (E: omega21_ty = Fork Leaf (Stem (Stem (program_type I)))) by reflexivity.
  rewrite E. eapply sub_trans. apply sub_fork_leaf. apply sub_funty. apply sub_zero.
  eapply sub_trans. apply sub_stem_fun. apply sub_funty. apply sub_zero.
  eapply sub_trans; [| apply (sub_fork_stem (Funty Q Q) Q Q)].
  apply sub_fork. apply sub_stem. apply pt_I. apply sub_zero.
Qed.

Lemma D2' : forall j u' v' U V, subtype (quant j (Funty u' v')) (Funty U V) ->
  subtype omega22_ty (Funty omega2_ty (Funty (Funty (quant j (Funty u' v')) (quant j (Funty u' v'))) (Funty U V))).
Proof.
  intros. unfold omega22_ty. apply (val_pt omega22 nil). reflexivity.
  unfold omega22. apply derive_star. apply derive_star.
  apply derive_wait2 with (Nt := omega2_ty) (Xt := Funty (quant j (Funty u' v')) (quant j (Funty u' v'))).
  - eapply derive_ref. reflexivity. eapply sub_trans. apply (sub_recursion j u' v').
    apply sub_funty. apply sub_zero. apply sub_funty. apply sub_zero. auto.
  - eapply derive_ref. reflexivity. apply sub_zero.
  - eapply derive_ref. reflexivity. apply sub_zero.
Qed.

Lemma D2 : forall k uty vty, subtype omega22_ty
  (Funty omega2_ty (Funty (Funty (quant k (Funty uty vty)) (quant k (Funty uty vty))) (quant k (Funty uty vty)))).
Proof.
  intros.
  assert (HQ: subtype (quant k (Funty (lift_rec uty k k) (lift_rec vty k k))) (Funty uty vty)).
  { apply (QL k (Funty uty vty)). }
  pose proof (D2' k _ _ _ _ HQ) as H.
  eapply sub_trans. apply (closed_quant_n omega22_ty k). apply novar_pt.
  eapply sub_trans. apply quant_mono. exact H.
  eapply sub_trans. apply quant_dist. apply sub_funty.
  - apply closed_quant_n. apply novar_omega2.
  - eapply sub_trans. apply quant_dist. apply sub_funty; [| apply sub_zero].
    eapply sub_trans. apply (lift_n_sub k). apply quant_mono. cbn [lift_rec].
    rewrite lift_quant. rewrite Nat.add_0_r. apply sub_zero.
Qed.

(* ---------- behaviour of forks as functions ---------- *)

Definition FK (A B Z T : dtype) := subtype A Leaf /\ subtype B T.
Definition FS (A B Z T : dtype) := exists A' V,
  subtype A (Stem A') /\ subtype A' (Funty Z (Funty V T)) /\ subtype B (Funty Z V).
Definition FT (A B Z T : dtype) := exists A1 A2, subtype A (Fork A1 A2) /\
  ((subtype Z Leaf /\ subtype A1 T) \/
   (exists Z', subtype Z (Stem Z') /\ subtype A2 (Funty Z' T)) \/
   (exists Z1 Z2, subtype Z (Fork Z1 Z2) /\ subtype B (Funty Z1 (Funty Z2 T)))).
Definition FR (A B Z T : dtype) := exists n ty U0, covariant ty /\
  subtype A (quant n (Fork (subst ty Leaf) (TS ty))) /\
  subtype B (quant n (TF2 ty)) /\
  subtype Z U0 /\ subtype (quant n (subst ty (lift_rec U0 0 n))) T.
Definition FF (A B Z T : dtype) := FK A B Z T \/ FS A B Z T \/ FT A B Z T \/ FR A B Z T.

Ltac strans := eapply sub_trans.
Ltac dFF H := destruct H as [[HK1 HK2] | [[A' [V [HS1 [HS2 HS3]]]] | [[A1 [A2 [HT1 HT2]]] | [n [ty [U0 [HR1 [HR2 [HR3 [HR4 HR5]]]]]]]]]].
Ltac dFT H := destruct H as [[HB1 HB2] | [[Z' [HB1 HB2]] | [Z1 [Z2' [HB1 HB2]]]]].

Lemma FF_down : forall A B A0 B0 Z T, subtype A0 A -> subtype B0 B -> FF A B Z T -> FF A0 B0 Z T.
Proof.
  unfold FF, FK, FS, FT, FR. intros A B A0 B0 Z T HA HB HF.
  dFF HF.
  - left. split. exact (sub_trans _ _ _ HA HK1). exact (sub_trans _ _ _ HB HK2).
  - right; left. exists A', V. split. exact (sub_trans _ _ _ HA HS1).
    split. exact HS2. exact (sub_trans _ _ _ HB HS3).
  - right; right; left. exists A1, A2. split. exact (sub_trans _ _ _ HA HT1).
    dFT HT2.
    + left. auto.
    + right; left. exists Z'. auto.
    + right; right. exists Z1, Z2'. split. exact HB1. exact (sub_trans _ _ _ HB HB2).
  - right; right; right. exists n, ty, U0. split. exact HR1.
    split. exact (sub_trans _ _ _ HA HR2). split. exact (sub_trans _ _ _ HB HR3). auto.
Qed.

Lemma FF_mono : forall A B Z T Z2 T2, subtype Z2 Z -> subtype T T2 -> FF A B Z T -> FF A B Z2 T2.
Proof.
  unfold FF, FK, FS, FT, FR. intros A B Z T Z2 T2 HZ HT HF.
  dFF HF.
  - left. split. exact HK1. exact (sub_trans _ _ _ HK2 HT).
  - right; left. exists A', V. split. exact HS1. split.
    + strans. exact HS2. apply sub_funty. exact HZ. apply sub_funty. apply sub_zero. exact HT.
    + strans. exact HS3. apply sub_funty. exact HZ. apply sub_zero.
  - right; right; left. exists A1, A2. split. exact HT1.
    dFT HT2.
    + left. split. exact (sub_trans _ _ _ HZ HB1). exact (sub_trans _ _ _ HB2 HT).
    + right; left. exists Z'. split. exact (sub_trans _ _ _ HZ HB1).
      strans. exact HB2. apply sub_funty. apply sub_zero. exact HT.
    + right; right. exists Z1, Z2'. split. exact (sub_trans _ _ _ HZ HB1).
      strans. exact HB2. apply sub_funty. apply sub_zero. apply sub_funty. apply sub_zero. exact HT.
  - right; right; right. exists n, ty, U0. split. exact HR1. split. exact HR2. split. exact HR3.
    split. exact (sub_trans _ _ _ HZ HR4). exact (sub_trans _ _ _ HR5 HT).
Qed.

Lemma FR_eqA_subst : forall n ty u k,
  subst_rec (quant n (Fork (subst ty Leaf) (TS ty))) u k =
  quant n (Fork (subst (subst_rec ty u (S (n + k))) Leaf) (TS (subst_rec ty u (S (n + k))))).
Proof. intros. rewrite subst_quant. cbn [subst_rec]. rewrite subst_subst0, TS_subst. reflexivity. Qed.

Lemma FR_eqB_subst : forall n ty u k,
  subst_rec (quant n (TF2 ty)) u k = quant n (TF2 (subst_rec ty u (S (n + k)))).
Proof. intros. rewrite subst_quant, TF2_subst. reflexivity. Qed.

Lemma FR_eqT_subst : forall n ty U0 u k,
  subst_rec (quant n (subst ty (lift_rec U0 0 n))) u k =
  quant n (subst (subst_rec ty u (S (n + k))) (lift_rec (subst_rec U0 u k) 0 n)).
Proof.
  intros. rewrite subst_quant, subst_subst0. f_equal. f_equal.
  rewrite Nat.add_comm. apply subst_lift_comm. lia.
Qed.

Lemma FR_eqA_lift : forall n ty k m,
  lift_rec (quant n (Fork (subst ty Leaf) (TS ty))) k m =
  quant n (Fork (subst (lift_rec ty (S (n + k)) m) Leaf) (TS (lift_rec ty (S (n + k)) m))).
Proof. intros. rewrite lift_quant. cbn [lift_rec]. rewrite lift_subst0, TS_lift. reflexivity. Qed.

Lemma FR_eqB_lift : forall n ty k m,
  lift_rec (quant n (TF2 ty)) k m = quant n (TF2 (lift_rec ty (S (n + k)) m)).
Proof. intros. rewrite lift_quant, TF2_lift. reflexivity. Qed.

Lemma FR_eqT_lift : forall n ty U0 k m,
  lift_rec (quant n (subst ty (lift_rec U0 0 n))) k m =
  quant n (subst (lift_rec ty (S (n + k)) m) (lift_rec (lift_rec U0 k m) 0 n)).
Proof.
  intros. rewrite lift_quant, lift_subst0. f_equal. f_equal.
  apply (lift_lift U0 0 k n m). lia.
Qed.

Lemma FF_subst : forall A B Z T u k, FF A B Z T ->
  FF (subst_rec A u k) (subst_rec B u k) (subst_rec Z u k) (subst_rec T u k).
Proof.
  unfold FF, FK, FS, FT, FR. intros A B Z T u k HF.
  dFF HF.
  - left. split. exact (sub_subst_rec _ _ HK1 u k). exact (sub_subst_rec _ _ HK2 u k).
  - right; left. exists (subst_rec A' u k), (subst_rec V u k).
    split. exact (sub_subst_rec _ _ HS1 u k). split. exact (sub_subst_rec _ _ HS2 u k).
    exact (sub_subst_rec _ _ HS3 u k).
  - right; right; left. exists (subst_rec A1 u k), (subst_rec A2 u k).
    split. exact (sub_subst_rec _ _ HT1 u k).
    dFT HT2.
    + left. split. exact (sub_subst_rec _ _ HB1 u k). exact (sub_subst_rec _ _ HB2 u k).
    + right; left. exists (subst_rec Z' u k).
      split. exact (sub_subst_rec _ _ HB1 u k). exact (sub_subst_rec _ _ HB2 u k).
    + right; right. exists (subst_rec Z1 u k), (subst_rec Z2' u k).
      split. exact (sub_subst_rec _ _ HB1 u k). exact (sub_subst_rec _ _ HB2 u k).
  - right; right; right. exists n, (subst_rec ty u (S (n + k))), (subst_rec U0 u k).
    split. apply covariant_subst. exact HR1.
    split. rewrite <- FR_eqA_subst. exact (sub_subst_rec _ _ HR2 u k).
    split. rewrite <- FR_eqB_subst. exact (sub_subst_rec _ _ HR3 u k).
    split. exact (sub_subst_rec _ _ HR4 u k).
    rewrite <- FR_eqT_subst. exact (sub_subst_rec _ _ HR5 u k).
Qed.

Lemma FF_lift : forall A B Z T k m, FF A B Z T ->
  FF (lift_rec A k m) (lift_rec B k m) (lift_rec Z k m) (lift_rec T k m).
Proof.
  unfold FF, FK, FS, FT, FR. intros A B Z T k m HF.
  dFF HF.
  - left. split. exact (sub_lift_rec _ _ HK1 k m). exact (sub_lift_rec _ _ HK2 k m).
  - right; left. exists (lift_rec A' k m), (lift_rec V k m).
    split. exact (sub_lift_rec _ _ HS1 k m). split. exact (sub_lift_rec _ _ HS2 k m).
    exact (sub_lift_rec _ _ HS3 k m).
  - right; right; left. exists (lift_rec A1 k m), (lift_rec A2 k m).
    split. exact (sub_lift_rec _ _ HT1 k m).
    dFT HT2.
    + left. split. exact (sub_lift_rec _ _ HB1 k m). exact (sub_lift_rec _ _ HB2 k m).
    + right; left. exists (lift_rec Z' k m).
      split. exact (sub_lift_rec _ _ HB1 k m). exact (sub_lift_rec _ _ HB2 k m).
    + right; right. exists (lift_rec Z1 k m), (lift_rec Z2' k m).
      split. exact (sub_lift_rec _ _ HB1 k m). exact (sub_lift_rec _ _ HB2 k m).
  - right; right; right. exists n, (lift_rec ty (S (n + k)) m), (lift_rec U0 k m).
    split. apply covariant_lift. exact HR1.
    split. rewrite <- FR_eqA_lift. exact (sub_lift_rec _ _ HR2 k m).
    split. rewrite <- FR_eqB_lift. exact (sub_lift_rec _ _ HR3 k m).
    split. exact (sub_lift_rec _ _ HR4 k m).
    rewrite <- FR_eqT_lift. exact (sub_lift_rec _ _ HR5 k m).
Qed.

Lemma FF_dist : forall A B Z T, FF (lift_rec A 0 1) (lift_rec B 0 1) Z T -> FF A B (Quant Z) (Quant T).
Proof.
  unfold FF, FK, FS, FT, FR. intros A B Z T HF.
  dFF HF.
  - left. split. strans. apply quant_out. exact HK1. apply quant_leaf. apply quant_out. exact HK2.
  - right; left. exists (Quant A'), (Quant V). split.
    + strans. apply quant_out. exact HS1. apply sub_quant_stem.
    + split.
      * strans. apply sub_quant. exact HS2. strans. apply sub_dist. apply sub_funty. apply sub_zero.
        apply sub_dist.
      * strans. apply quant_out. exact HS3. apply sub_dist.
  - right; right; left. exists (Quant A1), (Quant A2). split.
    + strans. apply quant_out. exact HT1. apply sub_quant_fork.
    + dFT HT2.
      * left. split. strans. apply sub_quant. exact HB1. apply quant_leaf. apply sub_quant. exact HB2.
      * right; left. exists (Quant Z'). split. strans. apply sub_quant. exact HB1. apply sub_quant_stem.
        strans. apply sub_quant. exact HB2. apply sub_dist.
      * right; right. exists (Quant Z1), (Quant Z2'). split. strans. apply sub_quant. exact HB1.
        apply sub_quant_fork. strans. apply quant_out. exact HB2. strans. apply sub_dist.
        apply sub_funty. apply sub_zero. apply sub_dist.
  - right; right; right. exists (S n), ty, (Quant U0). split. exact HR1.
    split. rewrite quant_S. apply quant_out. exact HR2.
    split. rewrite quant_S. apply quant_out. exact HR3.
    split. apply sub_quant. exact HR4.
    rewrite quant_S. apply sub_quant. strans; [| exact HR5]. apply quant_mono.
    apply cov_mono. exact HR1. replace (S n) with (n + 1) by lia.
    rewrite <- (lift_lift_add (Quant U0) 0 0 1 n) by lia. apply lift_mono. apply lift1Q.
Qed.

(* ---------- simulations for the Asf rules ---------- *)

Lemma sim_bffs : forall u v Z T, FF (Stem u) v Z T -> FF (Stem (bffs_aug u)) (Asf v) Z T.
Proof.
  unfold FF, FK, FS, FT, FR. intros u v Z T HF.
  dFF HF.
  - exfalso. exact (inv_SL _ HK1).
  - right; left. exists (bffs_aug u), V. split. apply sub_zero. split.
    + apply E3. strans. apply inv_SS. exact HS1. exact HS2.
    + apply asf_fun. exact HS3.
  - exfalso. exact (inv_SF _ _ _ HT1).
  - exfalso. exact (inv_SQF _ _ _ _ HR2).
Qed.

Lemma sim_bfff : forall u v w Z T, FF (Fork u v) w Z T -> FF (Fork u (Asf v)) (bfff_aug w) Z T.
Proof.
  unfold FF, FK, FS, FT, FR. intros u v w Z T HF.
  dFF HF.
  - exfalso. exact (inv_FL _ _ HK1).
  - exfalso. exact (inv_FS _ _ _ HS1).
  - apply inv_FF in HT1 as [Hu Hv]. right; right; left. exists A1, (Asf A2). split.
    + apply sub_fork. exact Hu. apply sub_asf. exact Hv.
    + dFT HT2.
      * left. auto.
      * right; left. exists Z'. split. exact HB1. apply asf_fun. exact HB2.
      * right; right. exists Z1, Z2'. split. exact HB1. apply E2. exact HB2.
  - apply inv_FQF in HR2 as [Hu Hv]. right; right; right. exists n, ty, U0.
    split. exact HR1. split.
    + strans. apply (lift_n_sub n). apply quant_mono. cbn [lift_rec]. apply sub_fork. exact Hu.
      strans. apply sub_asf. exact Hv. unfold TS. apply AsfQ.
    + split; [| exact (conj HR4 HR5)].
      strans. apply bfff_mono. exact HR3. strans. apply (lift_n_sub n). apply quant_mono.
      rewrite lift_bfff, lift_quant, Nat.add_0_r. strans. apply bfff_mono. apply QL.
      unfold TF2. apply bfffQ2.
Qed.

(* ---------- the Fork predicate ---------- *)

Fixpoint Fk (A B C : dtype) : Prop :=
  match C with
  | Fork A' B' => subtype A A' /\ subtype B B'
  | Funty Z T => FF A B Z T
  | Quant C' => Fk (lift_rec A 0 1) (lift_rec B 0 1) C'
  | Asf C' => Fk A B C' \/
      (exists u v, subtype A (Stem (bffs_aug u)) /\ subtype B (Asf v) /\ Fk (Stem u) v C') \/
      (exists u v w, subtype A (Fork u (Asf v)) /\ subtype B (bfff_aug w) /\ Fk (Fork u v) w C')
  | _ => False
  end.

Lemma Fk_down : forall C A B A0 B0, subtype A0 A -> subtype B0 B -> Fk A B C -> Fk A0 B0 C.
Proof.
  induction C; intros; simpl in *; try contradiction; auto.
  - eapply IHC; [| | eauto]; apply lift_mono; auto.
  - eapply FF_down; eauto.
  - destruct H1; split; strans; eauto.
  - destruct H1 as [? | [[u [v [? [? ?]]]] | [u [v [w [? [? ?]]]]]]].
    + left. eauto.
    + right; left. exists u, v. repeat split; auto; strans; eauto.
    + right; right. exists u, v, w. repeat split; auto; strans; eauto.
Qed.

Lemma Fk_subst : forall C A B u k, Fk A B C -> Fk (subst_rec A u k) (subst_rec B u k) (subst_rec C u k).
Proof.
  induction C; intros; simpl in *; try contradiction; auto.
  - rewrite <- !subst_lift1_comm. apply IHC. auto.
  - apply FF_subst. auto.
  - destruct H; split; apply sub_subst_rec; auto.
  - destruct H as [? | [[u' [v [? [? ?]]]] | [u' [v [w [? [? ?]]]]]]].
    + left. auto.
    + right; left. exists (subst_rec u' u k), (subst_rec v u k). repeat split.
      * rewrite <- subst_bffs. apply (sub_subst_rec _ _ H u k).
      * apply (sub_subst_rec _ _ H0 u k).
      * apply (IHC _ _ u k) in H1. simpl in H1. auto.
    + right; right. exists (subst_rec u' u k), (subst_rec v u k), (subst_rec w u k). repeat split.
      * apply (sub_subst_rec _ _ H u k).
      * rewrite <- subst_bfff. apply (sub_subst_rec _ _ H0 u k).
      * apply (IHC _ _ u k) in H1. simpl in H1. auto.
Qed.

Lemma Fk_lift : forall C A B k m, Fk A B C -> Fk (lift_rec A k m) (lift_rec B k m) (lift_rec C k m).
Proof.
  induction C; intros; simpl in *; try contradiction; auto.
  - rewrite <- !lift_lift1_comm. apply IHC. auto.
  - apply FF_lift. auto.
  - destruct H; split; apply sub_lift_rec; auto.
  - destruct H as [? | [[u' [v [? [? ?]]]] | [u' [v [w [? [? ?]]]]]]].
    + left. auto.
    + right; left. exists (lift_rec u' k m), (lift_rec v k m). repeat split.
      * rewrite <- lift_bffs. apply (sub_lift_rec _ _ H k m).
      * apply (sub_lift_rec _ _ H0 k m).
      * apply (IHC _ _ k m) in H1. simpl in H1. auto.
    + right; right. exists (lift_rec u' k m), (lift_rec v k m), (lift_rec w k m). repeat split.
      * apply (sub_lift_rec _ _ H k m).
      * rewrite <- lift_bfff. apply (sub_lift_rec _ _ H0 k m).
      * apply (IHC _ _ k m) in H1. simpl in H1. auto.
Qed.

Lemma Fk_up : forall C1 C2, subtype C1 C2 -> forall A B, Fk A B C1 -> Fk A B C2.
Proof.
  induction 1; intros A B HF.
  - auto.
  - eauto.
  - contradiction.
  - simpl in *. destruct HF; split; strans; eauto.
  - simpl in *. destruct HF as [? | [[u [v [? [? ?]]]] | [u [v [w [? [? ?]]]]]]].
    + left. auto.
    + right; left. exists u, v. auto.
    + right; right. exists u, v, w. auto.
  - simpl in *. eapply FF_mono; eauto.
  - simpl in *. auto.
  - contradiction.
  - simpl in *. destruct HF. split; apply quant_out; auto.
  - simpl in *. destruct HF as [? | [[u [v [? [? ?]]]] | [u [v [w [? [? ?]]]]]]].
    + left. auto.
    + right; left. exists (Quant u), (Quant v). repeat split.
      * strans. apply quant_out; eauto. strans. apply sub_quant_stem. apply sub_stem. apply quant_bffs.
      * strans. apply quant_out; eauto. apply sub_quant_asf.
      * simpl. eapply Fk_down; [| | eauto]. apply sub_stem. apply lift1Q. apply lift1Q.
    + right; right. exists (Quant u), (Quant v), (Quant w). repeat split.
      * strans. apply quant_out; eauto. strans. apply sub_quant_fork. apply sub_fork.
        apply sub_zero. apply sub_quant_asf.
      * strans. apply quant_out; eauto. apply quant_bfff.
      * simpl. eapply Fk_down; [| | eauto]. apply sub_fork; apply lift1Q. apply lift1Q.
  - simpl in *. apply FF_dist. auto.
  - simpl in *. apply (Fk_subst _ _ _ u 0) in HF. rewrite !subst_lift1 in HF. auto.
  - simpl. unfold lift. apply Fk_lift. auto.
  - contradiction.
  - contradiction.
  - destruct HF. left. split; auto.
  - destruct HF. right; left. exists (Funty uty (Funty vty wty)), vty. repeat split; auto.
    apply sub_zero.
  - destruct HF. right; right; left. exists uty, vty. split; auto. left. split; apply sub_zero.
  - destruct HF. right; right; left. exists uty, (Funty vty1 vty2). split; auto.
    right; left. exists vty1. split; apply sub_zero.
  - destruct HF. right; right; left. exists uty, vty. split; auto.
    right; right. exists wty1, wty2. split; auto. apply sub_zero.
  - destruct HF as [H1 H2]. right; left.
    exists omega21_ty, (Funty (Funty (quant k (Funty uty vty)) (quant k (Funty uty vty))) (quant k (Funty uty vty))).
    repeat split; auto. apply D1. strans; eauto. apply D2.
  - destruct HF as [H1 H2]. right; right; right. exists 0, ty, uty. repeat split; auto.
    apply sub_zero. simpl. rewrite lift_rec0. apply sub_zero.
  - left. auto.
  - simpl in HF. destruct HF as [? | [[u [v [? [? ?]]]] | [u [v [w [? [? ?]]]]]]].
    + auto.
    + eapply FF_down; eauto. apply sim_bffs. auto.
    + eapply FF_down; eauto. apply sim_bfff. auto.
  - destruct HF. right; left. exists uty, vty. repeat split; auto; apply sub_zero.
  - destruct HF. right; right. exists uty, vty, wty. repeat split; auto; apply sub_zero.
Qed.

(* ---------- inversion of derivations ---------- *)

Lemma inv_v1 : forall g x A, derive g (Node @ x) A -> exists X, derive g x X /\ subtype (Stem X) A.
Proof.
  intros. apply inv_app in H as [u [H1 H2]]. apply inv_node in H1. apply inv_LFun in H1. eauto.
Qed.

Lemma inv_v2 : forall g x y A, derive g (Node @ x @ y) A ->
  exists X Y, derive g x X /\ derive g y Y /\ subtype (Fork X Y) A.
Proof.
  intros. apply inv_app in H as [u [H1 H2]]. apply inv_v1 in H1 as [X [H3 H4]].
  apply inv_SFun in H4. eauto 6.
Qed.

Lemma redex_FF : forall g a b c T, derive g (Node @ a @ b @ c) T ->
  exists A B C, derive g a A /\ derive g b B /\ derive g c C /\ FF A B C T.
Proof.
  intros. apply inv_app in H as [C [H1 H2]]. apply inv_v2 in H1 as [A [B [H3 [H4 H5]]]].
  exists A, B, C. repeat split; auto.
  apply (Fk_up _ _ H5 A B). simpl. split; apply sub_zero.
Qed.

Lemma TS_quant_app : forall n ty Z,
  subtype (quant n (TS ty)) (Funty Z (quant n (subst ty (lift_rec (Stem Z) 0 n)))).
Proof.
  intros. eapply sub_trans. apply quant_mono. apply (TS_inst ty (lift_rec Z 0 n)).
  eapply sub_trans. apply quant_dist. apply sub_funty. apply lift_n_sub. apply sub_zero.
Qed.

Lemma TF2_quant_app : forall n ty Z1 Z2,
  subtype (quant n (TF2 ty)) (Funty Z1 (Funty Z2 (quant n (subst ty (lift_rec (Fork Z1 Z2) 0 n))))).
Proof.
  intros. eapply sub_trans. apply quant_mono. apply (TF2_inst ty (lift_rec Z1 0 n) (lift_rec Z2 0 n)).
  eapply sub_trans. apply quant_dist. apply sub_funty. apply lift_n_sub.
  eapply sub_trans. apply quant_dist. apply sub_funty. apply lift_n_sub. apply sub_zero.
Qed.

Lemma FR_result : forall n ty X U0 T, covariant ty -> subtype X U0 ->
  subtype (quant n (subst ty (lift_rec U0 0 n))) T -> subtype (quant n (subst ty (lift_rec X 0 n))) T.
Proof.
  intros. eapply sub_trans; [| exact H1]. apply quant_mono. apply cov_mono; auto. apply lift_mono. auto.
Qed.

(* ---------- root reductions ---------- *)

Lemma R_k : forall g y z T, derive g (Node @ Node @ y @ z) T -> derive g y T.
Proof.
  intros. apply redex_FF in H as [A [B [C [Ha [Hb [Hc HF]]]]]]. apply inv_node in Ha.
  unfold FF, FK, FS, FT, FR in HF. dFF HF.
  - eapply derive_sub; eauto.
  - exfalso. eapply inv_LS. eapply sub_trans; eauto.
  - exfalso. eapply inv_LF. eapply sub_trans; eauto.
  - exfalso. eapply inv_LQF. eapply sub_trans; eauto.
Qed.

Lemma R_s : forall g x y z T, derive g (Node @ (Node @ x) @ y @ z) T -> derive g (x @ z @ (y @ z)) T.
Proof.
  intros. apply redex_FF in H as [A [B [C [Ha [Hb [Hc HF]]]]]].
  apply inv_v1 in Ha as [X [Hx HX]].
  unfold FF, FK, FS, FT, FR in HF. dFF HF.
  - exfalso. eapply inv_SL. eapply sub_trans; eauto.
  - assert (subtype X A') by (apply inv_SS; eapply sub_trans; eauto).
    eapply derive_app. eapply derive_app. eapply derive_sub. exact Hx. eapply sub_trans; eauto.
    exact Hc. eapply derive_app. eapply derive_sub. exact Hb. exact HS3. exact Hc.
  - exfalso. eapply inv_SF. eapply sub_trans; eauto.
  - exfalso. eapply inv_SQF. eapply sub_trans; eauto.
Qed.

Lemma R_leaf : forall g w x y T, derive g (Node @ (Node @ w @ x) @ y @ Node) T -> derive g w T.
Proof.
  intros. apply redex_FF in H as [A [B [C [Ha [Hb [Hc HF]]]]]].
  apply inv_v2 in Ha as [W [X [Hw [Hx HWX]]]]. apply inv_node in Hc.
  unfold FF, FK, FS, FT, FR in HF. dFF HF.
  - exfalso. exact (inv_FL _ _ (sub_trans _ _ _ HWX HK1)).
  - exfalso. exact (inv_FS _ _ _ (sub_trans _ _ _ HWX HS1)).
  - assert (HH := sub_trans _ _ _ HWX HT1). apply inv_FF in HH as [HW _].
    dFT HT2.
    + eapply derive_sub. exact Hw. eapply sub_trans; eauto.
    + exfalso. eapply inv_LS. eapply sub_trans; eauto.
    + exfalso. eapply inv_LF. eapply sub_trans; eauto.
  - assert (HH := sub_trans _ _ _ HWX HR2). apply inv_FQF in HH as [HW _].
    eapply derive_sub. exact Hw. eapply sub_trans. apply (lift_n_sub n). eapply sub_trans.
    apply quant_mono. exact HW. apply (FR_result n ty Leaf U0); auto. eapply sub_trans; eauto.
Qed.

Lemma R_stem : forall g w x y z T, derive g (Node @ (Node @ w @ x) @ y @ (Node @ z)) T -> derive g (x @ z) T.
Proof.
  intros. apply redex_FF in H as [A [B [C [Ha [Hb [Hc HF]]]]]].
  apply inv_v2 in Ha as [W [X [Hw [Hx HWX]]]]. apply inv_v1 in Hc as [Zc [Hz HZ]].
  unfold FF, FK, FS, FT, FR in HF. dFF HF.
  - exfalso. exact (inv_FL _ _ (sub_trans _ _ _ HWX HK1)).
  - exfalso. exact (inv_FS _ _ _ (sub_trans _ _ _ HWX HS1)).
  - assert (HH := sub_trans _ _ _ HWX HT1). apply inv_FF in HH as [_ HX].
    dFT HT2.
    + exfalso. eapply inv_SL. eapply sub_trans; eauto.
    + assert (subtype Zc Z') by (apply inv_SS; eapply sub_trans; eauto).
      eapply derive_app. eapply derive_sub. exact Hx. eapply sub_trans; eauto.
      eapply derive_sub; eauto.
    + exfalso. eapply inv_SF. eapply sub_trans; eauto.
  - assert (HH := sub_trans _ _ _ HWX HR2). apply inv_FQF in HH as [_ HX].
    eapply derive_app. eapply derive_sub. exact Hx. eapply sub_trans. apply (lift_n_sub n).
    eapply sub_trans. apply quant_mono. exact HX. eapply sub_trans. apply (TS_quant_app n ty Zc).
    apply sub_funty. apply sub_zero. apply (FR_result n ty (Stem Zc) U0); auto.
    eapply sub_trans; eauto. exact Hz.
Qed.

Lemma R_fork : forall g w x y z1 z2 T,
  derive g (Node @ (Node @ w @ x) @ y @ (Node @ z1 @ z2)) T -> derive g (y @ z1 @ z2) T.
Proof.
  intros. apply redex_FF in H as [A [B [C [Ha [Hb [Hc HF]]]]]].
  apply inv_v2 in Ha as [W [X [Hw [Hx HWX]]]]. apply inv_v2 in Hc as [Z1c [Z2c [Hz1 [Hz2 HZ]]]].
  unfold FF, FK, FS, FT, FR in HF. dFF HF.
  - exfalso. exact (inv_FL _ _ (sub_trans _ _ _ HWX HK1)).
  - exfalso. exact (inv_FS _ _ _ (sub_trans _ _ _ HWX HS1)).
  - dFT HT2.
    + exfalso. eapply inv_FL. eapply sub_trans; eauto.
    + exfalso. eapply inv_FS. eapply sub_trans; eauto.
    + assert (HH := sub_trans _ _ _ HZ HB1). apply inv_FF in HH as [H1 H2].
      eapply derive_app. eapply derive_app. eapply derive_sub. exact Hb. exact HB2.
      eapply derive_sub; eauto. eapply derive_sub; eauto.
  - eapply derive_app. eapply derive_app. eapply derive_sub. exact Hb.
    eapply sub_trans. exact HR3. eapply sub_trans. apply (TF2_quant_app n ty Z1c Z2c).
    apply sub_funty. apply sub_zero. apply sub_funty. apply sub_zero.
    apply (FR_result n ty (Fork Z1c Z2c) U0); auto. eapply sub_trans; eauto.
    exact Hz1. exact Hz2.
Qed.

Theorem reduction_preserves_typing:
  forall gamma M ty, derive gamma M ty -> forall N, t_red1 M N -> derive gamma N ty.
Proof.
  intros gamma M ty Hd N Hr. revert ty Hd. induction Hr; intros ty Hd.
  - eapply R_k; eauto.
  - eapply R_s; eauto.
  - eapply R_leaf; eauto.
  - eapply R_stem; eauto.
  - eapply R_fork; eauto.
  - apply inv_app in Hd as [u [H1 H2]]. eapply derive_app; eauto.
  - apply inv_app in Hd as [u [H1 H2]]. eapply derive_app; eauto.
Qed.
