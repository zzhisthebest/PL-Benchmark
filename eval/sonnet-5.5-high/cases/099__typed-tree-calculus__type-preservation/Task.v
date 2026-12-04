Require Import String Arith Lia Bool List Nat Datatypes.

Require Import terms types subtypes derive.

Set Default Proof Using "Type".

Open Scope nat_scope.

Notation "a <: b" := (subtype a b) (at level 70).

Lemma wp1a_rel_ge : forall i k n, k <= i -> relocate i k n = n + i.
Proof. intros. unfold relocate. destruct (test k i); [reflexivity|lia]. Qed.
Lemma wp1a_rel_lt : forall i k n, i < k -> relocate i k n = i.
Proof. intros. unfold relocate. destruct (test k i); [lia|reflexivity]. Qed.
Lemma wp1a_ins_lt : forall N i k, k < i -> insert_Var N i k = Var (Nat.pred i).
Proof. intros. unfold insert_Var. destruct (compare k i) as [[|]|]; [reflexivity|lia|lia]. Qed.
Lemma wp1a_ins_eq : forall N i k, i = k -> insert_Var N i k = lift k N.
Proof. intros. unfold insert_Var. destruct (compare k i) as [[|]|]; [lia|reflexivity|lia]. Qed.
Lemma wp1a_ins_gt : forall N i k, i < k -> insert_Var N i k = Var i.
Proof. intros. unfold insert_Var. destruct (compare k i) as [[|]|]; [lia|lia|reflexivity]. Qed.

Ltac wp1a_ch :=
  repeat match goal with
  | |- context[lift_rec (Var ?i) ?k ?n] => change (lift_rec (Var i) k n) with (Var (relocate i k n))
  | |- context[subst_rec (Var ?i) ?N ?k] => change (subst_rec (Var i) N k) with (insert_Var N i k)
  end.

Ltac wp1a_simp :=
  repeat match goal with
  | |- context[lift_rec (Var ?i) ?k ?n] => change (lift_rec (Var i) k n) with (Var (relocate i k n))
  | |- context[subst_rec (Var ?i) ?N ?k] => change (subst_rec (Var i) N k) with (insert_Var N i k)
  | |- context[relocate ?i ?k ?n] => first [rewrite (wp1a_rel_ge i k n) by lia | rewrite (wp1a_rel_lt i k n) by lia]
  | |- context[insert_Var ?N ?i ?k] => first [rewrite (wp1a_ins_lt N i k) by lia | rewrite (wp1a_ins_gt N i k) by lia]
  end.

Lemma wp1a_lift_lift_gen : forall t c d n m, c <= d -> d <= c + n ->
  lift_rec (lift_rec t c n) d m = lift_rec t c (n + m).
Proof.
  induction t; intros; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2 by lia; reflexivity).
  - destruct (Nat.lt_ge_cases n c).
    + wp1a_simp. reflexivity.
    + wp1a_simp. f_equal; try lia.
Qed.

Lemma wp1a_lift_comm_gen : forall t a c j n, a <= c ->
  lift_rec (lift_rec t a j) (j + c) n = lift_rec (lift_rec t c n) a j.
Proof.
  induction t; intros; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2 by lia; reflexivity).
  - destruct (Nat.lt_ge_cases n a); [|destruct (Nat.lt_ge_cases n c)]; wp1a_simp; try reflexivity; f_equal; lia.
  - replace (S (j + c)) with (j + S c) by lia. rewrite IHt by lia. reflexivity.
Qed.

Lemma wp1a_subst_lift_gen : forall t u c j k, c <= k ->
  subst_rec (lift_rec t c j) u (j + k) = lift_rec (subst_rec t u k) c j.
Proof.
  induction t; intros; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2 by lia; reflexivity).
  - destruct (Nat.lt_ge_cases n c).
    + wp1a_simp. simpl. wp1a_simp. reflexivity.
    + destruct (lt_eq_lt_dec k n) as [[?|?]|?].
      * wp1a_simp. simpl. wp1a_simp. f_equal; try lia.
      * subst. wp1a_ch; rewrite wp1a_rel_ge by lia. wp1a_ch; rewrite wp1a_ins_eq by lia. wp1a_ch; rewrite wp1a_ins_eq by lia.
        unfold lift. rewrite wp1a_lift_lift_gen by lia. f_equal; try lia.
      * wp1a_simp. simpl. wp1a_simp. f_equal; try lia.
  - replace (S (j + k)) with (j + S k) by lia. rewrite IHt by lia. reflexivity.
Qed.

Lemma lift_subst_cancel : forall t k u, subst_rec (lift_rec t k 1) u k = t.
Proof.
  induction t; intros; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  - destruct (Nat.lt_ge_cases n k); wp1a_simp; reflexivity || (f_equal; lia).
Qed.

Lemma wp1a_lift_subst_cancel_gen : forall t x j m, j <= m ->
  subst_rec (lift_rec t 0 (S m)) x j = lift_rec t 0 m.
Proof.
  intros. replace (S m) with (m + 1) by lia.
  rewrite <- wp1a_lift_lift_gen with (c := 0) (d := j) by lia.
  apply lift_subst_cancel.
Qed.

Lemma wp1a_subst_subst_gen : forall t x u j k,
  subst_rec (subst_rec t x j) u (j + k) =
  subst_rec (subst_rec t u (S (j + k))) (subst_rec x u k) j.
Proof.
  induction t; intros; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  - destruct (lt_eq_lt_dec n j) as [[?|?]|?].
    + wp1a_simp. reflexivity.
    + subst. wp1a_ch; rewrite wp1a_ins_eq by lia. wp1a_ch; rewrite wp1a_ins_gt by lia. wp1a_ch; rewrite wp1a_ins_eq by lia.
      unfold lift. apply wp1a_subst_lift_gen. lia.
    + destruct (lt_eq_lt_dec n (S (j+k))) as [[?|?]|?].
      * wp1a_simp. reflexivity.
      * subst. wp1a_ch; rewrite wp1a_ins_lt by lia. wp1a_ch; rewrite wp1a_ins_eq by lia. wp1a_ch; rewrite wp1a_ins_eq by lia.
        replace (Nat.pred (S (j+k))) with (j+k) by lia.
        unfold lift. rewrite wp1a_lift_subst_cancel_gen by lia. reflexivity.
      * wp1a_simp. reflexivity.
  - replace (S (j + k)) with (S j + k) by lia. rewrite IHt. reflexivity.
Qed.

Lemma wp1a_lift_subst_gen : forall t x c j n,
  lift_rec (subst_rec t x j) (j + c) n =
  subst_rec (lift_rec t (S (j + c)) n) (lift_rec x c n) j.
Proof.
  induction t; intros; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  - destruct (lt_eq_lt_dec n j) as [[?|?]|?].
    + wp1a_simp. reflexivity.
    + subst. wp1a_ch; rewrite wp1a_ins_eq by lia. wp1a_ch; rewrite wp1a_rel_lt by lia. wp1a_ch; rewrite wp1a_ins_eq by lia.
      unfold lift. apply wp1a_lift_comm_gen. lia.
    + destruct (Nat.lt_ge_cases n (S (j+c))).
      * wp1a_simp. reflexivity.
      * wp1a_simp. simpl. wp1a_simp. f_equal; try lia.
  - exact (f_equal Quant (IHt x c (S j) n)).
Qed.

Lemma subst_lift_comm : forall t u k, subst_rec (lift_rec t 0 1) u (S k) = lift_rec (subst_rec t u k) 0 1.
Proof. intros. apply (wp1a_subst_lift_gen t u 0 1 k). lia. Qed.

Lemma lift_lift_comm : forall t c n, lift_rec (lift_rec t 0 1) (S c) n = lift_rec (lift_rec t c n) 0 1.
Proof. intros. apply (wp1a_lift_comm_gen t 0 c 1 n). lia. Qed.

Lemma subst_subst_comm : forall ty x u k,
  subst_rec (subst ty x) u k = subst (subst_rec ty u (S k)) (subst_rec x u k).
Proof. intros. apply (wp1a_subst_subst_gen ty x u 0 k). Qed.

Lemma lift_subst_comm : forall ty x c n,
  lift_rec (subst ty x) c n = subst (lift_rec ty (S c) n) (lift_rec x c n).
Proof. intros. apply (wp1a_lift_subst_gen ty x c 0 n). Qed.

Lemma quant_subst : forall n t u k, subst_rec (quant n t) u k = quant n (subst_rec t u (n+k)).
Proof. induction n; intros; simpl; [reflexivity|]. rewrite IHn. reflexivity. Qed.
Lemma quant_liftr : forall n t c m, lift_rec (quant n t) c m = quant n (lift_rec t (n+c) m).
Proof. induction n; intros; simpl; [reflexivity|]. rewrite IHn. reflexivity. Qed.
Lemma quant_S_r : forall n t, quant n (Quant t) = Quant (quant n t).
Proof. induction n; intros; simpl; [reflexivity|]. apply IHn. Qed.


Notation WP1A_TREE ty := (Fork
               (Fork
                  (subst ty Leaf)
                  (quant 1 (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0))))))
               (quant
                  2
                  (Funty
                     (Var 1)
                     (Funty (Var 0) (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0))))))).

Lemma wp1a_tree_subst : forall ty u k, subst_rec (WP1A_TREE ty) u k = WP1A_TREE (subst_rec ty u (S k)).
Proof.
  intros. cbn [subst_rec]. rewrite !quant_subst. cbn [quant Nat.add subst_rec].
  rewrite !subst_subst_comm.
  rewrite (wp1a_subst_lift_gen ty u 1 1 (S k) ltac:(lia) : subst_rec (lift_rec ty 1 1) u (S (S k)) = _).
  rewrite (wp1a_subst_lift_gen ty u 1 2 (S k) ltac:(lia) : subst_rec (lift_rec ty 1 2) u (S (S (S k))) = _).
  cbn [subst_rec].
  rewrite !wp1a_ins_gt by lia.
  reflexivity.
Qed.

Lemma wp1a_tree_lift : forall ty c n, lift_rec (WP1A_TREE ty) c n = WP1A_TREE (lift_rec ty (S c) n).
Proof.
  intros. cbn [lift_rec]. rewrite !quant_liftr. cbn [quant Nat.add lift_rec].
  wp1a_ch.
  rewrite !lift_subst_comm.
  rewrite (wp1a_lift_comm_gen ty 1 (S c) 1 n ltac:(lia) : lift_rec (lift_rec ty 1 1) (S (S c)) n = _).
  rewrite (wp1a_lift_comm_gen ty 1 (S c) 2 n ltac:(lia) : lift_rec (lift_rec ty 1 2) (S (S (S c))) n = _).
  cbn [lift_rec].
  wp1a_simp.
  reflexivity.
Qed.


Lemma wp1b_ins_gt : forall N i k, i < k -> insert_Var N i k = Var i.
Proof.
  intros N i k H. unfold insert_Var.
  destruct (compare k i) as [[Hl|He]|Hg]; try reflexivity; exfalso; lia.
Qed.

Lemma wp1b_reloc_lt : forall i k n, i < k -> relocate i k n = i.
Proof.
  intros i k n H. unfold relocate. destruct (test k i); [exfalso; lia | reflexivity].
Qed.

Lemma wp1b_pt_subst : forall p u k, subst_rec (program_type p) u k = program_type p.
Proof.
  induction p; intros u k; simpl; try reflexivity.
  specialize (IHp1 u k). specialize (IHp2 u k).
  destruct (program_type p1); simpl in *; try reflexivity.
  - rewrite IHp2. reflexivity.
  - inversion IHp1 as [H0]. congruence.
Qed.

Lemma wp1b_pt_lift : forall p c n, lift_rec (program_type p) c n = program_type p.
Proof.
  induction p; intros c n; simpl; try reflexivity.
  specialize (IHp1 c n). specialize (IHp2 c n).
  destruct (program_type p1); simpl in *; try reflexivity.
  - rewrite IHp2. reflexivity.
  - inversion IHp1 as [H0]. congruence.
Qed.

Lemma wp1b_lift_lift : forall t c m k, lift_rec (lift_rec t c m) c k = lift_rec t c (k+m).
Proof.
  induction t; intros c m k; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  unfold relocate.
  destruct (test c n) as [H|H]; [destruct (test c (m+n)) | destruct (test c n)]; 
    try (exfalso; lia); f_equal; lia.
Qed.

Lemma wp1b_lift_lift1 : forall n t, lift 1 (lift n t) = lift (S n) t.
Proof.
  intros. unfold lift. rewrite wp1b_lift_lift. reflexivity.
Qed.

Lemma wp1b_subst_lift_var0 : forall t k, subst_rec (lift_rec t (S k) 1) (Var 0) k = t.
Proof.
  induction t; intros k; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  - unfold relocate. destruct (test (S k) n) as [H|H].
    + unfold insert_Var. destruct (compare k (1+n)) as [[Hl|He]|Hg]; [reflexivity|lia|lia].
    + unfold insert_Var. destruct (compare k n) as [[Hl|He]|Hg].
      * lia.
      * subst. unfold lift, lift_rec, relocate. destruct (test 0 0); [|lia].
        f_equal. lia.
      * reflexivity.
Qed.

Lemma wp1b_var_lift_free : forall t pos j c m, c <= j -> j < c + m ->
  variant pos j (lift_rec t c m) = true.
Proof.
  induction t; intros pos j c m H1 H2; simpl.
  - unfold relocate. destruct (test c n).
    + simpl. destruct (j =? m+n) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
    + simpl. destruct (j =? n) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
  - apply IHt; lia.
  - rewrite IHt1, IHt2 by lia. reflexivity.
  - reflexivity.
  - apply IHt; lia.
  - rewrite IHt1, IHt2 by lia. reflexivity.
  - apply IHt; lia.
Qed.

Lemma wp1b_var_lift : forall t pos j c m, j < c -> variant pos j t = true ->
  variant pos j (lift_rec t c m) = true.
Proof.
  induction t; intros pos j c m H1 H2; simpl in *; auto.
  - unfold relocate. destruct (test c n).
    + simpl. destruct (j =? m+n) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
    + simpl. assumption.
  - apply IHt; [lia | assumption].
  - apply andb_prop in H2 as [A B]. rewrite IHt1, IHt2 by assumption. reflexivity.
  - apply andb_prop in H2 as [A B]. rewrite IHt1, IHt2 by assumption. reflexivity.
Qed.

Lemma wp1b_var_subst : forall t pos j m u, j < m -> variant pos j t = true ->
  variant pos j (subst_rec t u m) = true.
Proof.
  induction t; intros pos j m u H1 H2; simpl in *; auto.
  - unfold insert_Var. destruct (compare m n) as [[Hl|He]|Hg].
    + simpl. destruct (j =? Nat.pred n) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
    + subst. unfold lift. apply wp1b_var_lift_free; lia.
    + simpl. assumption.
  - apply IHt; [lia | assumption].
  - apply andb_prop in H2 as [A B]. rewrite IHt1, IHt2 by assumption. reflexivity.
  - apply andb_prop in H2 as [A B]. rewrite IHt1, IHt2 by assumption. reflexivity.
Qed.

(* ---- closed constants ---- *)
Lemma omega21_ty_subst : forall u k, subst_rec omega21_ty u k = omega21_ty.
Proof. intros. apply wp1b_pt_subst. Qed.
Lemma omega22_ty_subst : forall u k, subst_rec omega22_ty u k = omega22_ty.
Proof. intros. apply wp1b_pt_subst. Qed.
Lemma wp1b_omega21_ty_lift : forall c n, lift_rec omega21_ty c n = omega21_ty.
Proof. intros. apply wp1b_pt_lift. Qed.
Lemma wp1b_omega22_ty_lift : forall c n, lift_rec omega22_ty c n = omega22_ty.
Proof. intros. apply wp1b_pt_lift. Qed.

Lemma omega2_ty_subst : forall u k, subst_rec omega2_ty u k = omega2_ty.
Proof.
  intros. unfold omega2_ty. cbn [subst_rec lift_rec]. rewrite omega21_ty_subst, omega22_ty_subst. reflexivity.
Qed.
Lemma omega2_ty_lift : forall c n, lift_rec omega2_ty c n = omega2_ty.
Proof.
  intros. unfold omega2_ty. cbn [subst_rec lift_rec]. rewrite wp1b_omega21_ty_lift, wp1b_omega22_ty_lift. reflexivity.
Qed.

Lemma eval_ty_subst : forall u k, subst_rec eval_ty u k = eval_ty.
Proof.
  intros. unfold eval_ty. simpl. rewrite wp1b_ins_gt by lia. reflexivity.
Qed.
Lemma eval_ty_lift : forall c n, lift_rec eval_ty c n = eval_ty.
Proof.
  intros. unfold eval_ty. simpl. rewrite wp1b_reloc_lt by lia. reflexivity.
Qed.
Lemma eager_ty_subst : forall u k, subst_rec eager_ty u k = eager_ty.
Proof.
  intros. unfold eager_ty. simpl. rewrite !wp1b_ins_gt by lia. reflexivity.
Qed.
Lemma eager_ty_lift : forall c n, lift_rec eager_ty c n = eager_ty.
Proof.
  intros. unfold eager_ty. simpl. rewrite !wp1b_reloc_lt by lia. reflexivity.
Qed.

Lemma bfff_aug_subst : forall w u k, subst_rec (bfff_aug w) u k = bfff_aug (subst_rec w u k).
Proof.
  intros. unfold bfff_aug. cbn [subst_rec lift_rec]. rewrite eval_ty_subst. reflexivity.
Qed.
Lemma bfff_aug_lift : forall w c n, lift_rec (bfff_aug w) c n = bfff_aug (lift_rec w c n).
Proof.
  intros. unfold bfff_aug. cbn [subst_rec lift_rec]. rewrite eval_ty_lift. reflexivity.
Qed.
Lemma bffs_aug_subst : forall w u k, subst_rec (bffs_aug w) u k = bffs_aug (subst_rec w u k).
Proof.
  intros. unfold bffs_aug. cbn [subst_rec lift_rec]. rewrite eager_ty_subst, bfff_aug_subst. reflexivity.
Qed.
Lemma bffs_aug_lift : forall w c n, lift_rec (bffs_aug w) c n = bffs_aug (lift_rec w c n).
Proof.
  intros. unfold bffs_aug. cbn [subst_rec lift_rec]. rewrite eager_ty_lift, bfff_aug_lift. reflexivity.
Qed.
Lemma covariant_subst : forall ty u k, covariant ty -> covariant (subst_rec ty u (S k)).
Proof.
  intros. unfold covariant in *. apply wp1b_var_subst; [lia | assumption].
Qed.

Lemma covariant_liftr : forall ty c n, covariant ty -> covariant (lift_rec ty (S c) n).
Proof.
  intros. unfold covariant in *. apply wp1b_var_lift; [lia | assumption].
Qed.
Opaque bffs_aug bfff_aug omega2_ty.
Lemma sub_subst : forall a b, a <: b -> forall k u, subst_rec a u k <: subst_rec b u k.
Proof.
  intros a b H. induction H; intros kk w.
  - cbn [subst_rec]. apply sub_zero.
  - cbn [subst_rec]. eapply sub_trans; eauto.
  - cbn [subst_rec]. apply sub_stem; auto.
  - cbn [subst_rec]. apply sub_fork; auto.
  - cbn [subst_rec]. apply sub_asf; auto.
  - cbn [subst_rec]. apply sub_funty; auto.
  - cbn [subst_rec]. apply sub_quant; auto.
  - cbn [subst_rec]. apply sub_quant_stem.
  - cbn [subst_rec]. apply sub_quant_fork.
  - cbn [subst_rec]. apply sub_quant_asf.
  - cbn [subst_rec]. apply sub_dist.
  - cbn [subst_rec]. rewrite subst_subst_comm. apply sub_inst.
  - cbn [subst_rec]. unfold lift. rewrite subst_lift_comm. apply sub_lift.
  - cbn [subst_rec]. apply sub_leaf_fun.
  - cbn [subst_rec]. apply sub_stem_fun.
  - cbn [subst_rec]. apply sub_fork_leaf.
  - cbn [subst_rec]. apply sub_fork_stem.
  - cbn [subst_rec]. apply sub_fork_fork_leaf.
  - cbn [subst_rec]. apply sub_fork_fork_stem.
  - cbn [subst_rec]. apply sub_fork_fork_fork.
  - cbn [subst_rec]. rewrite omega2_ty_subst. rewrite !quant_subst. cbn [subst_rec].
    apply sub_recursion.
  - rewrite wp1a_tree_subst. cbn [subst_rec]. rewrite subst_subst_comm.
    apply sub_tree. apply covariant_subst. assumption.
  - apply sub_to_asf.
  - apply sub_from_asf.
  - cbn [subst_rec]. rewrite bffs_aug_subst. apply sub_bffs.
  - cbn [subst_rec]. rewrite bfff_aug_subst. apply sub_bfff.
Qed.
Transparent bffs_aug bfff_aug omega2_ty.

Opaque bffs_aug bfff_aug omega2_ty.
Lemma sub_liftr : forall a b, a <: b -> forall c n, lift_rec a c n <: lift_rec b c n.
Proof.
  intros a b H. induction H; intros cc nn.
  - cbn [lift_rec]. apply sub_zero.
  - cbn [lift_rec]. eapply sub_trans; eauto.
  - cbn [lift_rec]. apply sub_stem; auto.
  - cbn [lift_rec]. apply sub_fork; auto.
  - cbn [lift_rec]. apply sub_asf; auto.
  - cbn [lift_rec]. apply sub_funty; auto.
  - cbn [lift_rec]. apply sub_quant; auto.
  - cbn [lift_rec]. apply sub_quant_stem.
  - cbn [lift_rec]. apply sub_quant_fork.
  - cbn [lift_rec]. apply sub_quant_asf.
  - cbn [lift_rec]. apply sub_dist.
  - cbn [lift_rec]. rewrite lift_subst_comm. apply sub_inst.
  - cbn [lift_rec]. unfold lift. rewrite lift_lift_comm. apply sub_lift.
  - cbn [lift_rec]. apply sub_leaf_fun.
  - cbn [lift_rec]. apply sub_stem_fun.
  - cbn [lift_rec]. apply sub_fork_leaf.
  - cbn [lift_rec]. apply sub_fork_stem.
  - cbn [lift_rec]. apply sub_fork_fork_leaf.
  - cbn [lift_rec]. apply sub_fork_fork_stem.
  - cbn [lift_rec]. apply sub_fork_fork_fork.
  - cbn [lift_rec]. rewrite omega2_ty_lift. rewrite !quant_liftr. cbn [lift_rec].
    apply sub_recursion.
  - rewrite wp1a_tree_lift. cbn [lift_rec]. rewrite lift_subst_comm.
    apply sub_tree. apply covariant_liftr. assumption.
  - cbn [lift_rec]. apply sub_to_asf.
  - cbn [lift_rec]. apply sub_from_asf.
  - cbn [lift_rec]. rewrite bffs_aug_lift. apply sub_bffs.
  - cbn [lift_rec]. rewrite bfff_aug_lift. apply sub_bfff.
Qed.
Transparent bffs_aug bfff_aug omega2_ty.
(* ---- quantifier instantiation ---- *)
Lemma quant_lift_le : forall t, Quant (lift 1 t) <: t.
Proof.
  intros t. eapply sub_trans.
  - apply (sub_inst (lift 1 t) Leaf).
  - unfold subst, lift. rewrite lift_subst_cancel. apply sub_zero.
Qed.

Lemma lift_quant_le : forall t, lift 1 (Quant t) <: t.
Proof.
  intros t. unfold lift. simpl. eapply sub_trans.
  - apply (sub_inst (lift_rec t 1 1) (Var 0)).
  - unfold subst. rewrite wp1b_subst_lift_var0. apply sub_zero.
Qed.

Lemma sub_quant_inv : forall s x, s <: Quant x -> lift 1 s <: x.
Proof.
  intros s x H. eapply sub_trans.
  - apply sub_liftr with (c := 0) (n := 1). exact H.
  - apply lift_quant_le.
Qed.

Lemma wp1b_lift0 : forall t c, lift_rec t c 0 = t.
Proof.
  induction t; intros c; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  unfold relocate. destruct (test c n); reflexivity.
Qed.

Lemma sub_quant_n : forall n s x, s <: quant n x -> lift n s <: x.
Proof.
  induction n; intros s x H; simpl in H.
  - unfold lift. 
    rewrite wp1b_lift0. exact H.
  - apply IHn in H. apply sub_quant_inv in H. rewrite wp1b_lift_lift1 in H. exact H.
Qed.

Lemma quant_n_mono : forall n a b, a <: b -> quant n a <: quant n b.
Proof.
  induction n; intros a b H; simpl.
  - exact H.
  - apply IHn. apply sub_quant. exact H.
Qed.

(* ---- variance ---- *)
Lemma wp1b_variant_mono : forall ty pos k a b, a <: b -> variant pos k ty = true ->
  (pos = true -> subst_rec ty a k <: subst_rec ty b k) /\
  (pos = false -> subst_rec ty b k <: subst_rec ty a k).
Proof.
  induction ty; intros pos k a b Hab Hv; simpl in Hv |- *.
  - unfold insert_Var. destruct (compare k n) as [[Hl|He]|Hg].
    + split; intros; apply sub_zero.
    + subst. rewrite Nat.eqb_refl in Hv. subst pos. split; [intros _ | discriminate].
      unfold lift. apply sub_liftr. exact Hab.
    + split; intros; apply sub_zero.
  - destruct (IHty pos (S k) a b Hab Hv) as [A B]. split; intros H.
    + apply sub_quant. auto.
    + apply sub_quant. auto.
  - apply andb_prop in Hv as [H1 H2].
    destruct (IHty1 (negb pos) k a b Hab H1) as [A1 B1].
    destruct (IHty2 pos k a b Hab H2) as [A2 B2].
    split; intros H; subst pos; simpl in *; apply sub_funty; auto.
  - split; intros; apply sub_zero.
  - destruct (IHty pos k a b Hab Hv) as [A B]. split; intros; apply sub_stem; auto.
  - apply andb_prop in Hv as [H1 H2].
    destruct (IHty1 pos k a b Hab H1) as [A1 B1].
    destruct (IHty2 pos k a b Hab H2) as [A2 B2].
    split; intros; apply sub_fork; auto.
  - destruct (IHty pos k a b Hab Hv) as [A B]. split; intros; apply sub_asf; auto.
Qed.

Lemma variant_mono : forall ty k a b, variant true k ty = true -> a <: b ->
  subst_rec ty a k <: subst_rec ty b k.
Proof.
  intros ty k a b H Hab. destruct (wp1b_variant_mono ty true k a b Hab H) as [A _]. apply A. reflexivity.
Qed.

Lemma covariant_mono : forall ty a b, covariant ty -> a <: b -> subst ty a <: subst ty b.
Proof.
  intros. apply variant_mono; assumption.
Qed.
Lemma stem_quant_rev : forall u, Stem (Quant u) <: Quant (Stem u).
Proof.
  intros u. eapply sub_trans.
  - apply sub_lift.
  - apply sub_quant. unfold lift. simpl. apply sub_stem. apply (lift_quant_le u).
Qed.

Lemma fork_quant_rev : forall a u, Fork a (Quant u) <: Quant (Fork (lift 1 a) u).
Proof.
  intros a u. eapply sub_trans.
  - apply sub_lift.
  - apply sub_quant. unfold lift. simpl. apply sub_fork; [apply sub_zero | apply (lift_quant_le u)].
Qed.


(* ---------- PL : source Leaf ---------- *)
Fixpoint wp2_PL (T : dtype) : Prop :=
  match T with
  | Leaf => True
  | Funty C D => Stem C <: D
  | Asf Z => wp2_PL Z
  | Quant X => wp2_PL X
  | _ => False
  end.

Lemma wp2_PL_subst : forall T, wp2_PL T -> forall u k, wp2_PL (subst_rec T u k).
Proof.
  induction T as [i|X IH|C IHC D IHD| |S0 IHS|F1 IH1 F2 IH2|Z IH]; cbn; intros H u k; try contradiction; auto.
  - apply sub_subst with (k:=k) (u:=u) in H. exact H.
Qed.

Lemma wp2_PL_lift : forall T, wp2_PL T -> forall c n, wp2_PL (lift_rec T c n).
Proof.
  induction T as [i|X IH|C IHC D IHD| |S0 IHS|F1 IH1 F2 IH2|Z IH]; cbn; intros H c n; try contradiction; auto.
  - apply sub_liftr with (c:=c) (n:=n) in H. exact H.
Qed.

Lemma wp2_PL_closure : forall S T, S <: T -> wp2_PL S -> wp2_PL T.
Proof.
  intros S T H. induction H; cbn; intros HP; try contradiction; auto.
  - eapply sub_trans; [|exact H0]. eapply sub_trans; [|exact HP].
    apply sub_stem. exact H.
  - eapply sub_trans. apply stem_quant_rev. apply sub_quant. exact HP.
  - apply wp2_PL_subst. exact HP.
  - apply wp2_PL_lift. exact HP.
  - apply sub_zero.
Qed.

Lemma leaf_funty : forall A B, Leaf <: Funty A B -> Stem A <: B.
Proof.
  intros A B H. exact (wp2_PL_closure _ _ H Logic.I).
Qed.

Lemma sep_leaf_stem : forall x, ~ (Leaf <: Stem x).
Proof. intros x H. exact (wp2_PL_closure _ _ H Logic.I). Qed.
Lemma sep_leaf_fork : forall x y, ~ (Leaf <: Fork x y).
Proof. intros x y H. exact (wp2_PL_closure _ _ H Logic.I). Qed.

(* ---------- PS : source Stem A ---------- *)
Fixpoint wp2_PS (A T : dtype) : Prop :=
  match T with
  | Stem X => A <: X
  | Funty C D => Fork A C <: D
  | Asf Z => wp2_PS A Z
  | Quant X => wp2_PS (lift_rec A 0 1) X
  | _ => False
  end.

Lemma wp2_PS_subst : forall T A, wp2_PS A T -> forall u k, wp2_PS (subst_rec A u k) (subst_rec T u k).
Proof.
  induction T as [i|X IH|C IHC D IHD| |S0 IHS|F1 IH1 F2 IH2|Z IH]; cbn; intros A H u k; try contradiction; auto.
  - rewrite <- subst_lift_comm. apply IH. exact H.
  - apply sub_subst with (k:=k) (u:=u) in H. exact H.
  - apply sub_subst with (k:=k) (u:=u) in H. exact H.
Qed.

Lemma wp2_PS_lift : forall T A, wp2_PS A T -> forall c n, wp2_PS (lift_rec A c n) (lift_rec T c n).
Proof.
  induction T as [i|X IH|C IHC D IHD| |S0 IHS|F1 IH1 F2 IH2|Z IH]; cbn; intros A H c n; try contradiction; auto.
  - rewrite <- lift_lift_comm. apply IH. exact H.
  - apply sub_liftr with (c:=c) (n:=n) in H. exact H.
  - apply sub_liftr with (c:=c) (n:=n) in H. exact H.
Qed.

Lemma wp2_PS_closure : forall S T, S <: T -> forall A, wp2_PS A S -> wp2_PS A T.
Proof.
  intros S T H. induction H; cbn; intros A0 HP; try contradiction.
  all: try (unfold omega2_ty in HP; cbn in HP; contradiction).
  all: auto.
  all: try (eapply sub_trans; [exact HP|exact H]; fail).
  all: try (eapply sub_trans; [|exact H0]; eapply sub_trans; [|exact HP];
            apply sub_fork; [apply sub_zero | exact H]; fail).
  all: try (eapply sub_trans; [apply (sub_lift A0)|]; apply sub_quant; exact HP).
  all: try (eapply sub_trans; [apply fork_quant_rev|]; apply sub_quant; exact HP).
  all: try (apply wp2_PS_subst with (u:=u) (k:=0) in HP; rewrite lift_subst_cancel in HP; exact HP).
  all: try (unfold lift; apply wp2_PS_lift; exact HP).
  all: try (apply sub_fork; [exact HP | apply sub_zero]).
  all: try apply sub_zero.
Qed.

Lemma stem_funty : forall A B C, Stem A <: Funty B C -> Fork A B <: C.
Proof. intros A B C H. exact (wp2_PS_closure _ _ H A (sub_zero A)). Qed.
Lemma sep_stem_leaf : forall x, ~ (Stem x <: Leaf).
Proof. intros x H. exact (wp2_PS_closure _ _ H x (sub_zero x)). Qed.
Lemma sep_stem_fork : forall x y z, ~ (Stem x <: Fork y z).
Proof. intros x y z H. exact (wp2_PS_closure _ _ H x (sub_zero x)). Qed.
Lemma inj_stem : forall a b, Stem a <: Stem b -> a <: b.
Proof. intros a b H. exact (wp2_PS_closure _ _ H a (sub_zero a)). Qed.

(* ---------- PF : source Fork A B ---------- *)
Fixpoint wp2_PF (A B T : dtype) : Prop :=
  match T with
  | Fork X Y => A <: X /\ B <: Y
  | Funty _ _ => True
  | Asf _ => True
  | Quant X => wp2_PF (lift_rec A 0 1) (lift_rec B 0 1) X
  | _ => False
  end.

Lemma wp2_PF_subst : forall T A B, wp2_PF A B T -> forall u k,
  wp2_PF (subst_rec A u k) (subst_rec B u k) (subst_rec T u k).
Proof.
  induction T as [i|X IH|C IHC D IHD| |S0 IHS|F1 IH1 F2 IH2|Z IH]; cbn; intros A B H u k; try contradiction; auto.
  - rewrite <- !subst_lift_comm. apply IH. exact H.
  - destruct H as [H1 H2]. split; apply sub_subst; assumption.
Qed.

Lemma wp2_PF_lift : forall T A B, wp2_PF A B T -> forall c n,
  wp2_PF (lift_rec A c n) (lift_rec B c n) (lift_rec T c n).
Proof.
  induction T as [i|X IH|C IHC D IHD| |S0 IHS|F1 IH1 F2 IH2|Z IH]; cbn; intros A B H c n; try contradiction; auto.
  - rewrite <- !lift_lift_comm. apply IH. exact H.
  - destruct H as [H1 H2]. split; apply sub_liftr; assumption.
Qed.

Lemma wp2_PF_closure : forall S T, S <: T -> forall A B, wp2_PF A B S -> wp2_PF A B T.
Proof.
  intros S T H. induction H; cbn; intros A0 B0 HP; try contradiction; auto.
  - destruct HP as [H1 H2]. split; eapply sub_trans; eauto.
  - (* quant_fork *)
    destruct HP as [H1 H2]. split; (eapply sub_trans; [apply sub_lift|]; apply sub_quant; assumption).
  - apply wp2_PF_subst with (u:=u) (k:=0) in HP.
    rewrite !lift_subst_cancel in HP. exact HP.
  - unfold lift. apply wp2_PF_lift. exact HP.
Qed.

Lemma inj_fork : forall a b c d, Fork a b <: Fork c d -> a <: c /\ b <: d.
Proof. intros a b c d H. exact (wp2_PF_closure _ _ H a b (conj (sub_zero a) (sub_zero b))). Qed.
Lemma sep_fork_leaf : forall x y, ~ (Fork x y <: Leaf).
Proof. intros x y H. exact (wp2_PF_closure _ _ H x y (conj (sub_zero x) (sub_zero y))). Qed.
Lemma sep_fork_stem : forall x y z, ~ (Fork x y <: Stem z).
Proof. intros x y z H. exact (wp2_PF_closure _ _ H x y (conj (sub_zero x) (sub_zero y))). Qed.

(* ---------- derive ---------- *)
Lemma derive_sub : forall g m a b, derive g m a -> a <: b -> derive g m b.
Proof.
  intros g m a b H. revert b. induction H; intros b Hab.
  - eapply derive_ref; [eassumption|]. eapply sub_trans; eassumption.
  - apply derive_node. eapply sub_trans; eassumption.
  - eapply derive_app; [|eassumption].
    apply IHderive1. apply sub_funty; [apply sub_zero|exact Hab].
Qed.

Lemma derive_app1 : forall g a t, derive g (Node @ a) t -> exists A, derive g a A /\ Stem A <: t.
Proof.
  intros g a t H. inversion H as [| | g0 M0 N0 ty0 u HM HN]; subst.
  inversion HM as [| gg uty Hl |]; subst.
  exists u. split; [assumption|]. apply leaf_funty. assumption.
Qed.

Lemma derive_app2 : forall g a b t, derive g (Node @ a @ b) t ->
  exists A B, derive g a A /\ derive g b B /\ Fork A B <: t.
Proof.
  intros g a b t H. inversion H as [| | g0 M0 N0 ty0 u HM HN]; subst.
  apply derive_app1 in HM. destruct HM as [A [HA HS]].
  exists A, u. split; [exact HA|]. split; [assumption|].
  apply stem_funty. exact HS.
Qed.

Definition recR (k : nat) (u v : dtype) : dtype :=
  Funty (Funty (quant k (Funty u v)) (quant k (Funty u v))) (quant k (Funty u v)).
(* ---------- WP5a helpers for C_rec ---------- *)
Lemma wp5a_lift_0 : forall t c, lift_rec t c 0 = t.
Proof.
  induction t; intros c; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  unfold relocate; destruct (test c n); reflexivity.
Qed.

Lemma wp5a_lift_add : forall t c a b, lift_rec (lift_rec t c a) c b = lift_rec t c (b + a).
Proof.
  induction t; intros c a b; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  unfold relocate.
    destruct (test c n) as [h|h].
    + destruct (test c (a+n)) as [h2|h2]; [f_equal; lia | lia].
    + destruct (test c n) as [h2|h2]; [lia | reflexivity].
Qed.

Lemma wp5a_qi : forall n s x, lift n s <: x -> s <: quant n x.
Proof.
  induction n; intros s x H.
  - unfold lift in H; rewrite wp5a_lift_0 in H; exact H.
  - simpl. apply IHn.
    eapply sub_trans; [apply sub_lift | apply sub_quant].
    unfold lift in *. rewrite wp5a_lift_add. exact H.
Qed.

Lemma wp5a_lq : forall n G, lift n (quant n G) <: G.
Proof.
  induction n; intros G.
  - unfold lift; simpl; rewrite wp5a_lift_0; apply sub_zero.
  - simpl quant.
    assert (E : lift (S n) (quant n (Quant G)) = lift 1 (lift n (quant n (Quant G)))).
    { unfold lift. rewrite wp5a_lift_add. reflexivity. }
    rewrite E.
    eapply sub_trans; [apply sub_liftr; apply (IHn (Quant G)) | apply lift_quant_le].
Qed.

Definition wp5a_Ti := Fork (Stem (Stem Leaf)) (Stem Leaf).

Lemma wp5a_Ti_fun : forall a, wp5a_Ti <: Funty a a.
Proof.
  intros a. unfold wp5a_Ti.
  apply sub_trans with (Fork (Stem (Funty a (Funty (Fork Leaf a) a))) (Funty a (Fork Leaf a))).
  - apply sub_fork.
    + apply sub_stem.
      apply sub_trans with (Funty a (Fork Leaf a)).
      * apply sub_stem_fun.
      * apply sub_funty. apply sub_zero. apply sub_fork_leaf.
    + apply sub_stem_fun.
  - apply sub_fork_stem.
Qed.

(* typing judgement with built-in inversion, on well-shaped trees *)
Fixpoint wp5a_HT (env : string -> dtype) (t : Tree) (e : dtype) : Prop :=
  match t with
  | Ref y => env y <: e
  | Node => Leaf <: e
  | App t1 t2 =>
    match t1 with
    | Node => exists A, wp5a_HT env t2 A /\ Stem A <: e
    | App Node t12 => exists A B, wp5a_HT env t12 A /\ wp5a_HT env t2 B /\ Fork A B <: e
    | _ => False
    end
  end.

Fixpoint wp5a_pt (env : string -> dtype) (t : Tree) : dtype :=
  match t with
  | Ref y => env y
  | Node => Leaf
  | App p1 p2 =>
    match wp5a_pt env p1 with
    | Leaf => Stem (wp5a_pt env p2)
    | Stem ty1 => Fork ty1 (wp5a_pt env p2)
    | _ => Funty Leaf Leaf
    end
  end.

Lemma wp5a_sound : forall t env e, wp5a_HT env t e -> wp5a_pt env t <: e.
Proof.
  fix IH 1.
  intros t env e H.
  destruct t as [y | | t1 t2].
  - exact H.
  - exact H.
  - destruct t1 as [y1 | | t11 t12].
    + destruct H.
    + destruct H as [A [H1 H2]]. simpl.
      eapply sub_trans; [apply sub_stem; apply (IH t2 env A H1) | exact H2].
    + destruct t11 as [y11 | | t111 t112].
      * destruct H.
      * destruct H as [A [B [H1 [H2 H3]]]]. simpl.
        eapply sub_trans; [apply sub_fork; [apply (IH t12 env A H1) | apply (IH t2 env B H2)] | exact H3].
      * destruct H.
Qed.

Lemma wp5a_HKK : forall env m B T, wp5a_HT env m B -> Fork Leaf B <: T -> wp5a_HT env (K @ m) T.
Proof.
  intros env m B T H1 H2. unfold K. simpl.
  exists Leaf, B. split; [apply sub_zero | split; assumption].
Qed.

Lemma wp5a_HS1 : forall env a b A1 B T, wp5a_HT env a A1 -> wp5a_HT env b B ->
  Fork (Stem A1) B <: T -> wp5a_HT env (S1 a @ b) T.
Proof.
  intros env a b A1 B T H1 H2 H3. unfold S1. simpl.
  exists (Stem A1), B. split; [exists A1; split; [exact H1 | apply sub_zero] | split; assumption].
Qed.

Lemma wp5a_HI : forall env T, wp5a_Ti <: T -> wp5a_HT env I T.
Proof.
  intros env T H. unfold I.
  apply wp5a_HS1 with (A1 := Stem Leaf) (B := Stem Leaf).
  - unfold K. simpl. exists Leaf. split; apply sub_zero.
  - unfold K. simpl. exists Leaf. split; apply sub_zero.
  - exact H.
Qed.

Lemma wp5a_star_app : forall x M1 M2, star x (M1 @ M2) =
  if occurs x (M1 @ M2) then S1 (star x M1) @ star x M2 else K @ (M1 @ M2).
Proof. reflexivity. Qed.

Lemma wp5a_star : forall M env x c e, wp5a_HT env M e -> env x = c -> wp5a_HT env (star x M) (Funty c e).
Proof.
  induction M as [y | | M1 IH1 M2 IH2]; intros env x c e H Hx.
  - simpl in H. simpl star. destruct (String.eqb x y) eqn:E.
    + apply String.eqb_eq in E. subst y. subst c.
      apply wp5a_HI.
      eapply sub_trans; [apply wp5a_Ti_fun | apply sub_funty; [apply sub_zero | exact H]].
    + apply wp5a_HKK with (B := env y).
      * simpl. apply sub_zero.
      * eapply sub_trans; [apply sub_fork_leaf | apply sub_funty; [apply sub_zero | exact H]].
  - simpl in H. simpl star.
    apply wp5a_HKK with (B := Leaf).
    + simpl. apply sub_zero.
    + eapply sub_trans; [apply sub_fork_leaf | apply sub_funty; [apply sub_zero | exact H]].
  - rewrite wp5a_star_app.
    destruct (occurs x (M1 @ M2)) eqn:Eo.
    + destruct M1 as [y1 | | M11 M12].
      * destruct H.
      * destruct H as [A [H2 HS]].
        apply wp5a_HS1 with (A1 := Funty c (Funty A e)) (B := Funty c A).
        -- simpl star. apply wp5a_HKK with (B := Leaf).
           ++ simpl. apply sub_zero.
           ++ eapply sub_trans; [apply sub_fork_leaf | apply sub_funty; [apply sub_zero |]].
              eapply sub_trans; [apply sub_leaf_fun | apply sub_funty; [apply sub_zero | exact HS]].
        -- apply IH2; assumption.
        -- apply sub_fork_stem.
      * destruct M11 as [y11 | | M111 M112].
        -- destruct H.
        -- destruct H as [A [B [H1 [H2 H3]]]].
           apply wp5a_HS1 with (A1 := Funty c (Funty B e)) (B := Funty c B).
           ++ apply IH1; [| assumption].
              simpl. exists A. split; [exact H1 |].
              eapply sub_trans; [apply sub_stem_fun | apply sub_funty; [apply sub_zero | exact H3]].
           ++ apply IH2; assumption.
           ++ apply sub_fork_stem.
        -- destruct H.
    + apply wp5a_HKK with (B := e).
      * exact H.
      * apply sub_fork_leaf.
Qed.

Definition wp5a_TY (Wt : dtype) := Fork (Stem (Fork Leaf Wt)) (Fork Leaf Wt).
Definition wp5a_TX (Wt RA : dtype) := Fork (Stem (wp5a_TY Wt)) (Fork Leaf RA).

Definition wp5a_env (Wt RA : dtype) : string -> dtype :=
  fun s => if String.eqb s "w"%string then Wt else RA.

Lemma wp5a_body : forall Wt RA Q, Fork (Stem (wp5a_TX Wt RA)) wp5a_Ti <: Q ->
  wp5a_HT (wp5a_env Wt RA) (wait2 (Ref "w") (Ref "w") (Ref "f")) Q.
Proof.
  intros Wt RA Q H. unfold wait2.
  apply wp5a_HS1 with (A1 := wp5a_TX Wt RA) (B := wp5a_Ti).
  - apply wp5a_HS1 with (A1 := wp5a_TY Wt) (B := Fork Leaf RA).
    + apply wp5a_HS1 with (A1 := Fork Leaf Wt) (B := Fork Leaf Wt).
      * apply wp5a_HKK with (B := Wt); [simpl; apply sub_zero | apply sub_zero].
      * apply wp5a_HKK with (B := Wt); [simpl; apply sub_zero | apply sub_zero].
      * apply sub_zero.
    + apply wp5a_HKK with (B := RA); [simpl; apply sub_zero | apply sub_zero].
    + apply sub_zero.
  - apply wp5a_HI. apply sub_zero.
  - exact H.
Qed.

Lemma wp5a_core : forall Wt Q1 u v,
  Wt <: Funty Wt (Funty (Funty Q1 Q1) Q1) -> Q1 <: Funty u v ->
  Fork (Stem (wp5a_TX Wt (Funty Q1 Q1))) wp5a_Ti <: Funty u v.
Proof.
  intros Wt Q1 u v HW HQ.
  set (RA1 := Funty Q1 Q1) in *.
  assert (HWt : Wt <: Funty Wt (Funty RA1 (Funty u v))).
  { eapply sub_trans; [exact HW | apply sub_funty; [apply sub_zero | apply sub_funty; [apply sub_zero | exact HQ]]]. }
  assert (HKw : Fork Leaf Wt <: Funty u (Funty Wt (Funty RA1 (Funty u v)))).
  { eapply sub_trans; [apply sub_fork_leaf | apply sub_funty; [apply sub_zero | exact HWt]]. }
  assert (HTY : wp5a_TY Wt <: Funty u (Funty RA1 (Funty u v))).
  { unfold wp5a_TY.
    apply sub_trans with (Fork (Stem (Funty u (Funty Wt (Funty RA1 (Funty u v))))) (Funty u Wt)).
    - apply sub_fork; [apply sub_stem; exact HKw | apply sub_fork_leaf].
    - apply sub_fork_stem. }
  assert (HTX : wp5a_TX Wt RA1 <: Funty u (Funty u v)).
  { unfold wp5a_TX.
    apply sub_trans with (Fork (Stem (Funty u (Funty RA1 (Funty u v)))) (Funty u RA1)).
    - apply sub_fork; [apply sub_stem; exact HTY | apply sub_fork_leaf].
    - apply sub_fork_stem. }
  apply sub_trans with (Fork (Stem (Funty u (Funty u v))) (Funty u u)).
  - apply sub_fork; [apply sub_stem; exact HTX | apply wp5a_Ti_fun].
  - apply sub_fork_stem.
Qed.

Lemma wp5a_final_abs : forall k u v Wt, lift_rec Wt 0 k = Wt ->
  Wt <: Funty Wt (Funty (Funty (quant k (Funty u v)) (quant k (Funty u v))) (quant k (Funty u v))) ->
  Fork (Stem (wp5a_TX Wt (Funty (quant k (Funty u v)) (quant k (Funty u v))))) wp5a_Ti <: quant k (Funty u v).
Proof.
  intros k u v Wt Hl HW.
  apply wp5a_qi.
  pose proof (sub_liftr _ _ HW 0 k) as H3.
  simpl in H3. rewrite Hl in H3.
  unfold lift. 
  assert (Hc := wp5a_core Wt (lift_rec (quant k (Funty u v)) 0 k) u v H3 (wp5a_lq k (Funty u v))).
  unfold wp5a_TX, wp5a_TY, wp5a_Ti in *.
  simpl. rewrite Hl. exact Hc.
Qed.

Lemma wp5a_omega2_lift : forall c n, lift_rec omega2_ty c n = omega2_ty.
Proof. intros. vm_compute. reflexivity. Qed.

Lemma wp5a_pt_omega22 : forall env, wp5a_pt env omega22 = omega22_ty.
Proof. intros env. vm_compute. reflexivity. Qed.

Lemma wp5a_omega22 : forall k u v,
  omega22_ty <: Funty omega2_ty (recR k u v).
Proof.
  intros k u v.
  assert (Hrec := sub_recursion k u v).
  pose proof (wp5a_final_abs k u v omega2_ty (wp5a_omega2_lift 0 k) Hrec) as Hf.
  set (Q := quant k (Funty u v)) in *.
  assert (Hb := wp5a_body omega2_ty (Funty Q Q) Q Hf).
  assert (H1 := wp5a_star _ _ "f"%string (Funty Q Q) Q Hb eq_refl).
  assert (H2 := wp5a_star _ _ "w"%string omega2_ty _ H1 eq_refl).
  apply wp5a_sound in H2.
  change omega22 with (star "w" (star "f" (wait2 (Ref "w") (Ref "w") (Ref "f")))).
  fold omega22 in H2.
  rewrite wp5a_pt_omega22 in H2. exact H2.
Qed.

Lemma wp5a_omega21 : forall k u v,
  omega21_ty <: Funty omega2_ty (Funty (recR k u v) (recR k u v)).
Proof.
  intros k u v. unfold recR.
  set (Q := quant k (Funty u v)).
  set (RA := Funty Q Q).
  assert (HT : Fork (Stem wp5a_Ti) (Funty RA Q) <: Funty RA Q).
  { apply sub_trans with (Fork (Stem (Funty RA (Funty Q Q))) (Funty RA Q)).
    - apply sub_fork; [apply sub_stem; apply wp5a_Ti_fun | apply sub_zero].
    - apply sub_fork_stem. }
  change omega21_ty with (Fork Leaf (Stem (Stem wp5a_Ti))).
  eapply sub_trans; [apply sub_fork_leaf | apply sub_funty; [apply sub_zero |]].
  eapply sub_trans; [apply sub_stem_fun | apply sub_funty; [apply sub_zero | exact HT]].
Qed.

(* the recursion rule: omega2_ty <: Funty omega2_ty (recR k u v) *)
Lemma C_rec : forall k u v Ax B, Ax <: omega21_ty -> B <: omega22_ty ->
  exists V, Ax <: Funty omega2_ty (Funty V (recR k u v)) /\ B <: Funty omega2_ty V.
Proof.
  intros k u v Ax B HA HB. exists (recR k u v). split.
  - eapply sub_trans; [exact HA | apply wp5a_omega21].
  - eapply sub_trans; [exact HB | apply wp5a_omega22].
Qed.
Lemma wp5b_lift0 : forall t k, lift_rec t k 0 = t.
Proof.
  induction t; intros k; simpl; try reflexivity;
  try (rewrite IHt; reflexivity); try (rewrite IHt1, IHt2; reflexivity).
  unfold relocate. destruct (test k n); reflexivity.
Qed.

Lemma wp5b_qclosed : forall X, (forall u, subst X u = X) -> Quant X <: X.
Proof.
  intros X H. pose proof (sub_inst X Leaf) as h. rewrite H in h. exact h.
Qed.

Lemma wp5b_qleaf : Quant Leaf <: Leaf.
Proof. exact (sub_inst Leaf Leaf). Qed.

Lemma wp5b_qfl_eval : Quant (Fork Leaf eval_ty) <: Fork Leaf eval_ty.
Proof.
  eapply sub_trans. apply sub_quant_fork.
  apply sub_fork. apply wp5b_qleaf.
  apply wp5b_qclosed. intros u. apply eval_ty_subst.
Qed.

Lemma wp5b_qfl_eager : Quant (Fork Leaf eager_ty) <: Fork Leaf eager_ty.
Proof.
  eapply sub_trans. apply sub_quant_fork.
  apply sub_fork. apply wp5b_qleaf.
  apply wp5b_qclosed. intros u. apply eager_ty_subst.
Qed.

Lemma wp5b_eval : forall B, eval_ty <: Funty B (Asf B).
Proof.
  intros B. unfold eval_ty. simpl quant.
  eapply sub_trans. apply sub_inst with (u := B).
  unfold subst. simpl. unfold insert_Var. simpl. unfold lift. rewrite wp5b_lift0. apply sub_zero.
Qed.

Lemma wp5b_eager : forall V D, eager_ty <: Funty (Funty V D) (Funty V D).
Proof.
  intros V D. unfold eager_ty. simpl quant.
  eapply sub_trans. apply sub_inst with (u := D).
  eapply sub_trans. apply sub_quant. apply sub_zero.
  unfold subst. simpl. unfold insert_Var. simpl.
  eapply sub_trans. apply sub_inst with (u := V).
  unfold subst. simpl. unfold insert_Var. simpl. unfold lift. rewrite wp5b_lift0.
  rewrite lift_subst_cancel. apply sub_zero.
Qed.

Lemma C_bfff : forall w a b c, w <: Funty a (Funty b c) -> bfff_aug w <: Funty a (Funty b c).
Proof.
  intros w a b c H.
  eapply sub_trans.
  - apply sub_fork with (uty2 := Stem (Funty a (Funty (Funty b c) (Asf (Funty b c)))))
                        (vty2 := Funty a (Funty b c)).
    + apply sub_stem. eapply sub_trans. apply sub_fork_leaf with (vty := a).
      apply sub_funty. apply sub_zero. apply wp5b_eval.
    + eapply sub_trans. apply sub_asf. exact H. apply sub_from_asf.
  - eapply sub_trans. apply sub_fork_stem.
    apply sub_funty. apply sub_zero. apply sub_from_asf.
Qed.

Lemma C_bffs : forall u C V D, u <: Funty C (Funty V D) -> bffs_aug u <: Funty C (Funty V D).
Proof.
  intros u C V D H.
  eapply sub_trans.
  - apply sub_fork with (uty2 := Stem (Funty C (Funty (Funty V D) (Funty V D))))
                        (vty2 := Funty C (Funty V D)).
    + apply sub_stem. eapply sub_trans. apply sub_fork_leaf with (vty := C).
      apply sub_funty. apply sub_zero. apply wp5b_eager.
    + apply C_bfff. exact H.
  - apply sub_fork_stem.
Qed.

Lemma C_qbfff : forall u, Quant (bfff_aug u) <: bfff_aug (Quant u).
Proof.
  intros u. unfold bfff_aug.
  eapply sub_trans. apply sub_quant_fork.
  apply sub_fork.
  - eapply sub_trans. apply sub_quant_stem.
    apply sub_stem. apply wp5b_qfl_eval.
  - apply sub_quant_asf.
Qed.

Lemma C_qbffs : forall u, Quant (bffs_aug u) <: bffs_aug (Quant u).
Proof.
  intros u. unfold bffs_aug.
  eapply sub_trans. apply sub_quant_fork.
  apply sub_fork.
  - eapply sub_trans. apply sub_quant_stem.
    apply sub_stem. apply wp5b_qfl_eager.
  - apply C_qbfff.
Qed.




Lemma wp3_lift_stem : forall a, lift 1 (Stem a) = Stem (lift 1 a).
Proof. reflexivity. Qed.

Lemma wp3_lift_leaf : lift 1 Leaf = Leaf.
Proof. reflexivity. Qed.

(* ---------- K ---------- *)
Fixpoint wp3_PK (A T : dtype) {struct T} : Prop :=
  match T with
  | Fork X Y => Leaf <: X /\ A <: Y
  | Funty _ D => A <: D
  | Asf Z => wp3_PK A Z
  | Quant X => wp3_PK (lift 1 A) X
  | _ => False
  end.

Lemma wp3_PK_subst : forall T A u k, wp3_PK A T -> wp3_PK (subst_rec A u k) (subst_rec T u k).
Proof.
  induction T; intros A u k H; simpl in H |- *; try contradiction.
  - (* Quant *)
    unfold lift in *.
    pose proof (IHT _ u (S k) H) as H'.
    rewrite subst_lift_comm in H'. exact H'.
  - exact (sub_subst _ _ H k u).
  - destruct H as [H1 H2]. split.
    + exact (sub_subst _ _ H1 k u).
    + exact (sub_subst _ _ H2 k u).
  - apply IHT; exact H.
Qed.

Lemma wp3_PK_lift : forall T A c n, wp3_PK A T -> wp3_PK (lift_rec A c n) (lift_rec T c n).
Proof.
  induction T; intros A c m H; simpl in H |- *; try contradiction.
  - unfold lift in *.
    pose proof (IHT _ (S c) m H) as H'.
    rewrite lift_lift_comm in H'. exact H'.
  - exact (sub_liftr _ _ H c m).
  - destruct H as [H1 H2]. split.
    + exact (sub_liftr _ _ H1 c m).
    + exact (sub_liftr _ _ H2 c m).
  - apply IHT; exact H.
Qed.

Lemma wp3_PK_closure : forall S T, S <: T -> forall A, wp3_PK A S -> wp3_PK A T.
Proof.
  intros S T Hst; induction Hst; intros A HP; try (simpl in HP; contradiction).
  - exact HP.
  - apply IHHst2, IHHst1, HP.
  - simpl in *. destruct HP as [HP1 HP2]. split.
    + eapply sub_trans; eauto.
    + eapply sub_trans; eauto.
  - simpl in *. apply IHHst, HP.
  - simpl in *. eapply sub_trans; eauto.
  - simpl in *. apply IHHst, HP.
  - (* quant_fork *)
    simpl in *. destruct HP as [HP1 HP2]. split.
    + eapply sub_trans; [apply sub_lift|].
      rewrite wp3_lift_leaf. apply sub_quant. exact HP1.
    + eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact HP2.
  - (* quant_asf *)
    simpl in *. exact HP.
  - (* dist *)
    simpl in *. eapply sub_trans; [apply sub_lift|].
    eapply sub_trans; [apply sub_quant, HP|]. apply sub_zero.
  - (* inst *)
    simpl in HP. pose proof (wp3_PK_subst _ _ u 0 HP) as HP'.
    unfold lift, subst in *. rewrite lift_subst_cancel in HP'. exact HP'.
  - (* lift *)
    simpl. pose proof (wp3_PK_lift _ _ 0 1 HP) as HP'. exact HP'.
  - (* sub_fork_leaf *)
    simpl in *. destruct HP as [_ HP]. exact HP.
  - (* fork_stem *)
    simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_stem; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_fork; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_fork; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_fork; eauto.
  - (* recursion *)
    simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_stem; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_fork; eauto.
  - simpl in *. exact HP.
  - simpl in *. exact HP.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_stem; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_leaf_fork; eauto.
Qed.

Lemma R_K : forall A1 A2 A3 T, Leaf <: A1 -> Fork A1 A2 <: Funty A3 T -> A2 <: T.
Proof.
  intros A1 A2 A3 T H1 H2.
  pose proof (wp3_PK_closure _ _ H2 A2) as H.
  simpl in H. apply H. split; [exact H1 | apply sub_zero].
Qed.

(* ---------- S ---------- *)
Fixpoint wp3_PS (Ax B T : dtype) {struct T} : Prop :=
  match T with
  | Fork X Y => Stem Ax <: X /\ B <: Y
  | Funty C D => exists V, Ax <: Funty C (Funty V D) /\ B <: Funty C V
  | Asf Z => wp3_PS Ax B Z \/
             (exists u v, Ax <: bffs_aug u /\ B <: Asf v /\ wp3_PS u v Z)
  | Quant X => wp3_PS (lift 1 Ax) (lift 1 B) X
  | _ => False
  end.

Lemma wp3_PS_subst : forall T Ax B u k,
  wp3_PS Ax B T -> wp3_PS (subst_rec Ax u k) (subst_rec B u k) (subst_rec T u k).
Proof.
  induction T; intros Ax B u k H; simpl in H |- *; try contradiction.
  - unfold lift in *.
    pose proof (IHT _ _ u (S k) H) as H'.
    rewrite !subst_lift_comm in H'. exact H'.
  - destruct H as [V [H1 H2]]. exists (subst_rec V u k). split.
    + exact (sub_subst _ _ H1 k u).
    + exact (sub_subst _ _ H2 k u).
  - destruct H as [H1 H2]. split.
    + exact (sub_subst _ _ H1 k u).
    + exact (sub_subst _ _ H2 k u).
  - destruct H as [H | [u0 [v0 [H1 [H2 H3]]]]].
    + left. apply IHT; exact H.
    + right. exists (subst_rec u0 u k), (subst_rec v0 u k). split; [|split].
      * pose proof (sub_subst _ _ H1 k u) as H1'. rewrite bffs_aug_subst in H1'. exact H1'.
      * exact (sub_subst _ _ H2 k u).
      * apply IHT; exact H3.
Qed.

Lemma wp3_PS_lift : forall T Ax B c n,
  wp3_PS Ax B T -> wp3_PS (lift_rec Ax c n) (lift_rec B c n) (lift_rec T c n).
Proof.
  induction T; intros Ax B c m H; simpl in H |- *; try contradiction.
  - unfold lift in *.
    pose proof (IHT _ _ (S c) m H) as H'.
    rewrite !lift_lift_comm in H'. exact H'.
  - destruct H as [V [H1 H2]]. exists (lift_rec V c m). split.
    + exact (sub_liftr _ _ H1 c m).
    + exact (sub_liftr _ _ H2 c m).
  - destruct H as [H1 H2]. split.
    + exact (sub_liftr _ _ H1 c m).
    + exact (sub_liftr _ _ H2 c m).
  - destruct H as [H | [u0 [v0 [H1 [H2 H3]]]]].
    + left. apply IHT; exact H.
    + right. exists (lift_rec u0 c m), (lift_rec v0 c m). split; [|split].
      * pose proof (sub_liftr _ _ H1 c m) as H1'. rewrite bffs_aug_lift in H1'. exact H1'.
      * exact (sub_liftr _ _ H2 c m).
      * apply IHT; exact H3.
Qed.

Lemma wp3_PS_anti : forall T Ax B Ax' B',
  Ax' <: Ax -> B' <: B -> wp3_PS Ax B T -> wp3_PS Ax' B' T.
Proof.
  induction T; intros Ax B Ax' B' HA HB H; simpl in H |- *; try contradiction.
  - eapply IHT; [| | exact H]; apply sub_liftr; assumption.
  - destruct H as [V [H1 H2]]. exists V. split; eapply sub_trans; eauto.
  - destruct H as [H1 H2]. split; eapply sub_trans; eauto. apply sub_stem; auto.
  - destruct H as [H | [u0 [v0 [H1 [H2 H3]]]]].
    + left. eapply IHT; eauto.
    + right. exists u0, v0. split; [|split]; try assumption; eapply sub_trans; eauto.
Qed.

Lemma wp3_PS_closure : forall S T, S <: T -> forall Ax B, wp3_PS Ax B S -> wp3_PS Ax B T.
Proof.
  intros S T Hst; induction Hst; intros Ax B HP; try (simpl in HP; contradiction).
  - exact HP.
  - apply IHHst2, IHHst1, HP.
  - (* fork *)
    simpl in *. destruct HP as [HP1 HP2]. split; eapply sub_trans; eauto.
  - (* asf *)
    simpl in *. destruct HP as [HP | [u [v [HP1 [HP2 HP3]]]]].
    + left. apply IHHst, HP.
    + right. exists u, v. split; [|split]; try assumption. apply IHHst, HP3.
  - (* funty *)
    simpl in *. destruct HP as [V [HP1 HP2]]. exists V. split.
    + eapply sub_trans; [exact HP1|]. apply sub_funty; [assumption|].
      apply sub_funty; [apply sub_zero|assumption].
    + eapply sub_trans; [exact HP2|]. apply sub_funty; [assumption|apply sub_zero].
  - (* quant *)
    simpl in *. apply IHHst, HP.
  - (* quant_fork *)
    simpl in *. destruct HP as [HP1 HP2]. unfold lift in HP1, HP2. split.
    + eapply sub_trans; [apply (sub_lift (Stem Ax))|]. apply sub_quant. exact HP1.
    + eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact HP2.
  - (* quant_asf *)
    simpl in HP. simpl.
    destruct HP as [HP | [u0 [v0 [HP1 [HP2 HP3]]]]].
    + left. simpl. exact HP.
    + right. exists (Quant u0), (Quant v0). split; [|split].
      * eapply sub_trans; [apply sub_lift|].
        eapply sub_trans; [apply sub_quant, HP1|]. apply C_qbffs.
      * eapply sub_trans; [apply sub_lift|].
        eapply sub_trans; [apply sub_quant, HP2|].
        apply sub_quant_asf.
      * simpl. eapply wp3_PS_anti; [apply lift_quant_le | apply lift_quant_le | exact HP3].
  - (* dist *)
    simpl in *. destruct HP as [V [HP1 HP2]]. exists (Quant V). split.
    + eapply sub_trans; [apply sub_lift|].
      eapply sub_trans; [apply sub_quant, HP1|].
      eapply sub_trans; [apply sub_dist|].
      apply sub_funty; [apply sub_zero|apply sub_dist].
    + eapply sub_trans; [apply sub_lift|].
      eapply sub_trans; [apply sub_quant, HP2|]. apply sub_dist.
  - (* inst *)
    simpl in HP. pose proof (wp3_PS_subst _ _ _ u 0 HP) as HP'.
    unfold lift, subst in *. rewrite !lift_subst_cancel in HP'. exact HP'.
  - (* lift *)
    simpl. exact (wp3_PS_lift _ _ _ 0 1 HP).
  - (* fork_leaf *)
    simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_stem_leaf; eauto.
  - (* fork_stem *)
    simpl in *. destruct HP as [HP1 HP2]. apply inj_stem in HP1. exists vty. split; assumption.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_stem_fork; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_stem_fork; eauto.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_stem_fork; eauto.
  - (* recursion *)
    simpl in HP. destruct HP as [HP1 HP2]. apply inj_stem in HP1.
    destruct (C_rec k uty vty _ _ HP1 HP2) as [V [HV1 HV2]].
    simpl. exists V. split; assumption.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_stem_fork; eauto.
  - (* to_asf *)
    simpl. left. exact HP.
  - (* from_asf *)
    simpl in HP. destruct HP as [HP | [u [v [HP1 [HP2 HP3]]]]].
    + exact HP.
    + simpl in HP3. destruct HP3 as [V' [HP3 HP4]]. simpl. exists V'. split.
      * eapply sub_trans; [exact HP1|]. apply C_bffs. exact HP3.
      * eapply sub_trans; [exact HP2|].
        eapply sub_trans; [apply sub_asf, HP4|]. apply sub_from_asf.
  - (* bffs *)
    simpl in HP. destruct HP as [HP1 HP2]. apply inj_stem in HP1. simpl.
    right. exists uty, vty. split; [exact HP1|]. split; [exact HP2|].
    simpl. split; apply sub_zero.
  - simpl in HP. destruct HP as [HP _]. exfalso. eapply sep_stem_fork; eauto.
Qed.

Lemma R_S : forall Ax A B C T, Stem Ax <: A -> Fork A B <: Funty C T ->
  exists V, Ax <: Funty C (Funty V T) /\ B <: Funty C V.
Proof.
  intros Ax A B C T H1 H2.
  pose proof (wp3_PS_closure _ _ H2 Ax B) as H.
  simpl in H. apply H. split; [exact H1 | apply sub_zero].
Qed.

(* ================= WP4 helper lemmas ================= *)
Lemma wp4_reloc_ge : forall i k n, k <= i -> relocate i k n = n + i.
Proof. intros. unfold relocate. destruct (test k i); [reflexivity | lia]. Qed.
Lemma wp4_reloc_lt : forall i k n, i < k -> relocate i k n = i.
Proof. intros. unfold relocate. destruct (test k i); [lia | reflexivity]. Qed.

Lemma wp4_ins_lt : forall N i k, k < i -> insert_Var N i k = Var (Nat.pred i).
Proof. intros. unfold insert_Var. destruct (compare k i) as [[a|a]|a]; [reflexivity | lia | lia]. Qed.
Lemma wp4_ins_gt : forall N i k, i < k -> insert_Var N i k = Var i.
Proof. intros. unfold insert_Var. destruct (compare k i) as [[a|a]|a]; [lia | lia | reflexivity]. Qed.

(* L0 *)
Lemma wp4_lift0 : forall t c, lift_rec t c 0 = t.
Proof.
  induction t; intros c; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  unfold relocate. destruct (test c n); reflexivity.
Qed.

(* L1 *)
Lemma wp4_lift_add : forall t c a b, lift_rec (lift_rec t c a) c b = lift_rec t c (a + b).
Proof.
  induction t; intros c a b; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; reflexivity).
  - destruct (Nat.le_gt_cases c n) as [H|H].
    + rewrite (wp4_reloc_ge n c a) by lia. rewrite (wp4_reloc_ge (a+n) c b) by lia. rewrite (wp4_reloc_ge n c (a+b)) by lia. f_equal; try lia.
    + rewrite (wp4_reloc_lt n c a) by lia. rewrite (wp4_reloc_lt n c b) by lia. rewrite (wp4_reloc_lt n c (a+b)) by lia. try reflexivity.
Qed.

Lemma wp4_lift_S : forall t n, lift_rec t 0 (S n) = lift_rec (lift_rec t 0 n) 0 1.
Proof. intros. rewrite wp4_lift_add. f_equal. lia. Qed.

(* L3 *)
Lemma wp4_lift_cut : forall t k c d, c <= d -> lift_rec (lift_rec t k d) (k + c) 1 = lift_rec t k (S d).
Proof.
  induction t; intros k c d Hcd; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; try reflexivity; auto; fail).
  - destruct (Nat.le_gt_cases k n) as [H|H].
    + rewrite (wp4_reloc_ge n k d) by lia. rewrite (wp4_reloc_ge (d+n) (k+c) 1) by lia. rewrite (wp4_reloc_ge n k (S d)) by lia. f_equal; try lia.
    + rewrite (wp4_reloc_lt n k d) by lia. rewrite (wp4_reloc_lt n (k+c) 1) by lia. rewrite (wp4_reloc_lt n k (S d)) by lia. try reflexivity.
  - specialize (IHt (S k) c d Hcd). simpl in IHt. rewrite IHt. reflexivity.
Qed.

Lemma wp4_lift_cut0 : forall t c d, c <= d -> lift_rec (lift_rec t 0 d) c 1 = lift_rec t 0 (S d).
Proof. intros. apply (wp4_lift_cut t 0 c d H). Qed.

(* L2 *)
Lemma wp4_lift_lift_comm_n : forall m t c n,
  lift_rec (lift_rec t 0 m) (m + c) n = lift_rec (lift_rec t c n) 0 m.
Proof.
  induction m; intros t c n.
  - simpl. rewrite !wp4_lift0. reflexivity.
  - rewrite wp4_lift_S. rewrite (wp4_lift_S (lift_rec t c n) m).
    replace (S m + c) with (S (m + c)) by lia.
    rewrite lift_lift_comm. rewrite IHm. reflexivity.
Qed.

(* S1 *)
Lemma wp4_subst_lift_n : forall n t u k,
  subst_rec (lift_rec t 0 n) u (n + k) = lift_rec (subst_rec t u k) 0 n.
Proof.
  induction n; intros t u k.
  - simpl. rewrite !wp4_lift0. reflexivity.
  - rewrite wp4_lift_S. rewrite (wp4_lift_S (subst_rec t u k) n).
    simpl plus. rewrite subst_lift_comm. rewrite IHn. reflexivity.
Qed.

(* S2 *)
Lemma wp4_subst_lift_cancel : forall t u e c k, c <= k -> k <= c + e ->
  subst_rec (lift_rec t c (S e)) u k = lift_rec t c e.
Proof.
  induction t; intros u e c k H1 H2; simpl; try (rewrite ?IHt, ?IHt1, ?IHt2; try reflexivity; auto; fail).
  - destruct (Nat.le_gt_cases c n) as [H|H].
    + rewrite !wp4_reloc_ge by lia. rewrite wp4_ins_lt by lia. f_equal; try lia.
    + rewrite !wp4_reloc_lt by lia. rewrite wp4_ins_gt by lia. reflexivity.
  - rewrite IHt by lia. reflexivity.
Qed.

Definition wp4_Tree (d : nat) (W X B C D : dtype) : Prop :=
  exists n ty uty, covariant ty /\
    W <: quant n (subst ty Leaf) /\
    (forall Z, X <: Funty (lift d Z) (quant n (subst ty (lift n (Stem (lift d Z)))))) /\
    (forall Z1 Z2, B <: Funty (lift d Z1) (Funty (lift d Z2)
        (quant n (subst ty (lift n (Fork (lift d Z1) (lift d Z2))))))) /\
    C <: quant n uty /\ quant n (subst ty uty) <: D.

Fixpoint wp4_P (T : dtype) (d : nat) (W X B : dtype) {struct T} : Prop :=
  match T with
  | Fork U Y => Fork W X <: U /\ B <: Y
  | Funty C D =>
      (C <: Leaf /\ W <: D)
      \/ (exists v1 v2, X <: Funty v1 v2 /\ C <: Stem v1 /\ v2 <: D)
      \/ (exists w1 w2 w3, B <: Funty w1 (Funty w2 w3) /\ C <: Fork w1 w2 /\ w3 <: D)
      \/ wp4_Tree d W X B C D
  | Asf Z => wp4_P Z d W X B \/
      (exists u v w, W <: u /\ X <: Asf v /\ B <: bfff_aug w /\ wp4_P Z d u v w)
  | Quant Z => wp4_P Z (S d) (lift 1 W) (lift 1 X) (lift 1 B)
  | _ => False
  end.

(* antitonicity *)
Lemma wp4_Tree_anti : forall d W X B C D W0 X0 B0,
  wp4_Tree d W X B C D -> W0 <: W -> X0 <: X -> B0 <: B -> wp4_Tree d W0 X0 B0 C D.
Proof.
  intros d W X B C D W0 X0 B0 (n & ty & uty & H1 & H2 & H3 & H4 & H5 & H6) h1 h2 h3.
  exists n, ty, uty. repeat split; auto.
  - eapply sub_trans; eauto.
  - intros Z. eapply sub_trans; eauto.
  - intros Z1 Z2. eapply sub_trans; eauto.
Qed.

Lemma wp4_P_anti : forall T d W X B W0 X0 B0,
  wp4_P T d W X B -> W0 <: W -> X0 <: X -> B0 <: B -> wp4_P T d W0 X0 B0.
Proof.
  induction T; intros d W X B W0 X0 B0 H h1 h2 h3; simpl in H |- *; try contradiction.
  - eapply IHT; eauto; apply sub_liftr; auto.
  - destruct H as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | H]]].
    + left. split; auto. eapply sub_trans; eauto.
    + right; left. exists v1, v2. repeat split; auto. eapply sub_trans; eauto.
    + right; right; left. exists w1, w2, w3. repeat split; auto. eapply sub_trans; eauto.
    + right; right; right. eapply wp4_Tree_anti; eauto.
  - destruct H as (a & b). split; eauto using sub_trans.
    eapply sub_trans; [|exact a]. apply sub_fork; auto.
  - destruct H as [H | (u & v & w & a & b & c & e)].
    + left. eapply IHT; eauto.
    + right. exists u, v, w. repeat split; auto; eapply sub_trans; eauto.
Qed.

Lemma wp4_subst_lift_d : forall Z u e k, k <= e -> subst_rec (lift (S e) Z) u k = lift e Z.
Proof. intros. unfold lift. apply wp4_subst_lift_cancel; lia. Qed.

Lemma wp4_subst_lift_n2 : forall n t u k, subst_rec (lift n t) u (n + k) = lift n (subst_rec t u k).
Proof. intros. apply wp4_subst_lift_n. Qed.

Lemma wp4_Tree_subst : forall e k u W X B C D, k <= e ->
  wp4_Tree (S e) W X B C D ->
  wp4_Tree e (subst_rec W u k) (subst_rec X u k) (subst_rec B u k) (subst_rec C u k) (subst_rec D u k).
Proof.
  intros e k u W X B C D Hk (m & ty & uty & H1 & H2 & H3 & H4 & H5 & H6).
  exists m, (subst_rec ty u (S (m + k))), (subst_rec uty u (m + k)).
  split; [apply covariant_subst; auto|].
  split.
  - pose proof (sub_subst _ _ H2 k u) as H. rewrite quant_subst, subst_subst_comm in H. exact H.
  - split.
    + intros Z. pose proof (sub_subst _ _ (H3 Z) k u) as H. simpl in H.
      rewrite wp4_subst_lift_d in H by auto.
      rewrite quant_subst, subst_subst_comm in H.
      rewrite wp4_subst_lift_n2 in H. simpl in H. rewrite wp4_subst_lift_d in H by auto. exact H.
    + split.
      * intros Z1 Z2. pose proof (sub_subst _ _ (H4 Z1 Z2) k u) as H. simpl in H.
        rewrite !wp4_subst_lift_d in H by auto.
        rewrite quant_subst, subst_subst_comm in H.
        rewrite wp4_subst_lift_n2 in H. simpl in H. rewrite !wp4_subst_lift_d in H by auto. exact H.
      * split.
        -- pose proof (sub_subst _ _ H5 k u) as H. rewrite quant_subst in H. exact H.
        -- pose proof (sub_subst _ _ H6 k u) as H. rewrite quant_subst, subst_subst_comm in H. exact H.
Qed.

Lemma wp4_lift_d_cut : forall Z c d, c <= d -> lift_rec (lift d Z) c 1 = lift (S d) Z.
Proof. intros. unfold lift. apply wp4_lift_cut0; auto. Qed.
Lemma wp4_lift_m_comm : forall m s c, lift_rec (lift m s) (m + c) 1 = lift m (lift_rec s c 1).
Proof. intros. unfold lift. apply wp4_lift_lift_comm_n. Qed.

Lemma wp4_Tree_lift : forall d c W X B C D, c <= d ->
  wp4_Tree d W X B C D ->
  wp4_Tree (S d) (lift_rec W c 1) (lift_rec X c 1) (lift_rec B c 1) (lift_rec C c 1) (lift_rec D c 1).
Proof.
  intros d c W X B C D Hc (m & ty & uty & H1 & H2 & H3 & H4 & H5 & H6).
  exists m, (lift_rec ty (S (m + c)) 1), (lift_rec uty (m + c) 1).
  split; [apply covariant_liftr; auto|].
  split.
  - pose proof (sub_liftr _ _ H2 c 1) as H. rewrite quant_liftr, lift_subst_comm in H. exact H.
  - split.
    + intros Z. pose proof (sub_liftr _ _ (H3 Z) c 1) as H. simpl in H.
      rewrite wp4_lift_d_cut in H by auto.
      rewrite quant_liftr, lift_subst_comm in H.
      rewrite wp4_lift_m_comm in H. simpl in H. rewrite wp4_lift_d_cut in H by auto. exact H.
    + split.
      * intros Z1 Z2. pose proof (sub_liftr _ _ (H4 Z1 Z2) c 1) as H. simpl in H.
        rewrite !wp4_lift_d_cut in H by auto.
        rewrite quant_liftr, lift_subst_comm in H.
        rewrite wp4_lift_m_comm in H. simpl in H. rewrite !wp4_lift_d_cut in H by auto. exact H.
      * split.
        -- pose proof (sub_liftr _ _ H5 c 1) as H. rewrite quant_liftr in H. exact H.
        -- pose proof (sub_liftr _ _ H6 c 1) as H. rewrite quant_liftr, lift_subst_comm in H. exact H.
Qed.

Lemma wp4_P_subst : forall T u e k W X B, k <= e ->
  wp4_P T (S e) W X B ->
  wp4_P (subst_rec T u k) e (subst_rec W u k) (subst_rec X u k) (subst_rec B u k).
Proof.
  induction T; intros u e k W X B Hk H; simpl in H |- *; try contradiction.
  - pose proof (IHT u (S e) (S k) _ _ _ (le_n_S _ _ Hk) H) as H0.
    unfold lift in *. rewrite !subst_lift_comm in H0. exact H0.
  - destruct H as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | H]]].
    + left. split; [exact (sub_subst _ _ a k u) | exact (sub_subst _ _ b k u)].
    + right; left. exists (subst_rec v1 u k), (subst_rec v2 u k). repeat split;
        [exact (sub_subst _ _ a k u) | exact (sub_subst _ _ b k u) | exact (sub_subst _ _ c k u)].
    + right; right; left. exists (subst_rec w1 u k), (subst_rec w2 u k), (subst_rec w3 u k). repeat split;
        [exact (sub_subst _ _ a k u) | exact (sub_subst _ _ b k u) | exact (sub_subst _ _ c k u)].
    + right; right; right. eapply wp4_Tree_subst; eauto.
  - destruct H as (a & b). split; [exact (sub_subst _ _ a k u) | exact (sub_subst _ _ b k u)].
  - destruct H as [H | (a & b & c & h1 & h2 & h3 & h4)].
    + left. apply IHT; auto.
    + right. exists (subst_rec a u k), (subst_rec b u k), (subst_rec c u k). repeat split.
      * exact (sub_subst _ _ h1 k u).
      * exact (sub_subst _ _ h2 k u).
      * pose proof (sub_subst _ _ h3 k u) as H3. rewrite bfff_aug_subst in H3. exact H3.
      * apply IHT; auto.
Qed.

Lemma wp4_P_lift : forall T c d W X B, c <= d ->
  wp4_P T d W X B ->
  wp4_P (lift_rec T c 1) (S d) (lift_rec W c 1) (lift_rec X c 1) (lift_rec B c 1).
Proof.
  induction T; intros c d W X B Hk H; simpl in H |- *; try contradiction.
  - pose proof (IHT (S c) (S d) _ _ _ (le_n_S _ _ Hk) H) as H0.
    unfold lift in *. rewrite !lift_lift_comm in H0. exact H0.
  - destruct H as [(a & b) | [(v1 & v2 & a & b & c0) | [(w1 & w2 & w3 & a & b & c0) | H]]].
    + left. split; [exact (sub_liftr _ _ a c 1) | exact (sub_liftr _ _ b c 1)].
    + right; left. exists (lift_rec v1 c 1), (lift_rec v2 c 1). repeat split;
        [exact (sub_liftr _ _ a c 1) | exact (sub_liftr _ _ b c 1) | exact (sub_liftr _ _ c0 c 1)].
    + right; right; left. exists (lift_rec w1 c 1), (lift_rec w2 c 1), (lift_rec w3 c 1). repeat split;
        [exact (sub_liftr _ _ a c 1) | exact (sub_liftr _ _ b c 1) | exact (sub_liftr _ _ c0 c 1)].
    + right; right; right. eapply wp4_Tree_lift; eauto.
  - destruct H as (a & b). split; [exact (sub_liftr _ _ a c 1) | exact (sub_liftr _ _ b c 1)].
  - destruct H as [H | (a & b & c0 & h1 & h2 & h3 & h4)].
    + left. apply IHT; auto.
    + right. exists (lift_rec a c 1), (lift_rec b c 1), (lift_rec c0 c 1). repeat split.
      * exact (sub_liftr _ _ h1 c 1).
      * exact (sub_liftr _ _ h2 c 1).
      * pose proof (sub_liftr _ _ h3 c 1) as H3. rewrite bfff_aug_lift in H3. exact H3.
      * apply IHT; auto.
Qed.

Lemma wp4_ins_eq : forall N i, insert_Var N i i = lift i N.
Proof. intros. unfold insert_Var. destruct (compare i i) as [[a|a]|a]; [lia | reflexivity | lia]. Qed.

Lemma wp4_inst1 : forall ty Z,
  quant 1 (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0)))) <: Funty Z (subst ty (Stem Z)).
Proof.
  intros ty Z. eapply sub_trans; [apply sub_inst with (u := Z)|].
  assert (E : subst (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0)))) Z = Funty Z (subst ty (Stem Z))).
  { unfold subst at 1. cbn [subst_rec]. rewrite wp4_ins_eq. unfold lift. rewrite wp4_lift0.
    f_equal. rewrite subst_subst_comm.
    cbn [subst_rec]. rewrite wp4_ins_eq. rewrite lift_subst_cancel. unfold lift. rewrite wp4_lift0. reflexivity. }
  rewrite E. apply sub_zero.
Qed.

Lemma wp4_lift1_cancel : forall Z u, subst_rec (lift 1 Z) u 0 = Z.
Proof. intros. unfold lift. apply lift_subst_cancel. Qed.
Lemma wp4_lift0' : forall Z, lift 0 Z = Z.
Proof. intros. unfold lift. apply wp4_lift0. Qed.

Lemma wp4_inst2 : forall ty Z1 Z2,
  quant 2 (Funty (Var 1) (Funty (Var 0) (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0)))))
  <: Funty Z1 (Funty Z2 (subst ty (Fork Z1 Z2))).
Proof.
  intros ty Z1 Z2. simpl quant.
  eapply sub_trans; [apply sub_inst with (u := Z1)|].
  unfold subst at 1. cbn [subst_rec].
  eapply sub_trans; [apply sub_inst with (u := Z2)|].
  assert (E : subst (Funty (insert_Var Z1 1 1) (Funty (insert_Var Z1 0 1)
     (subst_rec (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0))) Z1 1))) Z2
     = Funty Z1 (Funty Z2 (subst ty (Fork Z1 Z2)))).
  { unfold subst at 1. cbn [subst_rec]. rewrite (wp4_ins_gt Z1 0 1) by lia. cbn [subst_rec].
    rewrite wp4_ins_eq. rewrite (wp4_ins_eq Z2 0). rewrite wp4_lift0'. rewrite wp4_lift1_cancel.
    f_equal. f_equal. 
    rewrite subst_subst_comm. rewrite wp4_subst_lift_cancel by lia. 
    rewrite subst_subst_comm. cbn [subst_rec]. rewrite (wp4_ins_eq Z1 1). rewrite (wp4_ins_gt Z1 0 1) by lia. cbn [subst_rec]. rewrite (wp4_ins_eq Z2 0). rewrite wp4_lift0'. rewrite wp4_lift1_cancel. rewrite lift_subst_cancel. reflexivity. }
  rewrite E. apply sub_zero.
Qed.

Lemma wp4_quant_S : forall n t, quant (S n) t = Quant (quant n t).
Proof. intros. simpl. apply quant_S_r. Qed.

Lemma wp4_lift_nat : forall a b Z, lift a (lift b Z) = lift (b + a) Z.
Proof. intros. unfold lift. apply wp4_lift_add. Qed.

Lemma wp4_dist_dom : forall d Z, lift d Z <: Quant (lift (S d) Z).
Proof.
  intros d Z. replace (lift (S d) Z) with (lift 1 (lift d Z)).
  - apply sub_lift.
  - rewrite wp4_lift_nat. f_equal. lia.
Qed.

Lemma wp4_lift_inst1 : forall n d Z, lift n (Stem (lift (S d) Z)) = lift (S n) (Stem (lift d Z)).
Proof.
  intros. unfold lift. cbn [lift_rec]. f_equal.
  rewrite !wp4_lift_add. f_equal. lia.
Qed.

Lemma wp4_lift_inst2 : forall n d Z1 Z2,
  lift n (Fork (lift (S d) Z1) (lift (S d) Z2)) = lift (S n) (Fork (lift d Z1) (lift d Z2)).
Proof.
  intros. unfold lift. cbn [lift_rec]. f_equal; rewrite !wp4_lift_add; f_equal; lia.
Qed.

Lemma wp4_Tree_dist : forall d W X B U V,
  wp4_Tree (S d) (lift 1 W) (lift 1 X) (lift 1 B) U V ->
  wp4_Tree d W X B (Quant U) (Quant V).
Proof.
  intros d W X B U V (n & ty & uty & H1 & H2 & H3 & H4 & H5 & H6).
  exists (S n), ty, uty.
  split; [auto|]. split.
  - rewrite wp4_quant_S. eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact H2.
  - split.
    + intros Z.
      eapply sub_trans; [apply sub_lift|].
      eapply sub_trans; [apply sub_quant; exact (H3 Z)|].
      eapply sub_trans; [apply sub_dist|].
      apply sub_funty; [apply wp4_dist_dom|].
      rewrite wp4_lift_inst1, wp4_quant_S. apply sub_zero.
    + split.
      * intros Z1 Z2.
        eapply sub_trans; [apply sub_lift|].
        eapply sub_trans; [apply sub_quant; exact (H4 Z1 Z2)|].
        eapply sub_trans; [apply sub_dist|].
        apply sub_funty; [apply wp4_dist_dom|].
        eapply sub_trans; [apply sub_dist|].
        apply sub_funty; [apply wp4_dist_dom|].
        rewrite wp4_lift_inst2, wp4_quant_S. apply sub_zero.
      * split.
        -- rewrite wp4_quant_S. apply sub_quant. exact H5.
        -- rewrite wp4_quant_S. apply sub_quant. exact H6.
Qed.

Lemma wp4_dist : forall U V d W X B,
  wp4_P (Funty U V) (S d) (lift 1 W) (lift 1 X) (lift 1 B) ->
  wp4_P (Funty (Quant U) (Quant V)) d W X B.
Proof.
  intros U V d W X B H. simpl in H |- *.
  destruct H as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | H]]].
  - left. split.
    + apply (sub_trans _ (subst U Leaf)); [apply sub_inst | exact (sub_subst _ _ a 0 Leaf)].
    + eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact b.
  - right; left. exists (Quant v1), (Quant v2). repeat split.
    + eapply sub_trans; [apply sub_lift|]. eapply sub_trans; [apply sub_quant; exact a|]. apply sub_dist.
    + eapply sub_trans; [apply sub_quant; exact b|]. apply sub_quant_stem.
    + apply sub_quant. exact c.
  - right; right; left. exists (Quant w1), (Quant w2), (Quant w3). repeat split.
    + eapply sub_trans; [apply sub_lift|].
      eapply sub_trans; [apply sub_quant; exact a|].
      eapply sub_trans; [apply sub_dist|].
      apply sub_funty; [apply sub_zero|]. apply sub_dist.
    + eapply sub_trans; [apply sub_quant; exact b|]. apply sub_quant_fork.
    + apply sub_quant. exact c.
  - right; right; right. apply wp4_Tree_dist. exact H.
Qed.

Lemma wp4_from_asf_P : forall u v d W X B,
  wp4_P (Asf (Funty u v)) d W X B -> wp4_P (Funty u v) d W X B.
Proof.
  intros u v d W X B H. simpl in H |- *.
  destruct H as [H | (a & b & c & h1 & h2 & h3 & h4)]; [exact H|].
  destruct h4 as [(p & q) | [(v1 & v2 & p & q & r) | [(w1 & w2 & w3 & p & q & r) | (n & ty & uty & T1 & T2 & T3 & T4 & T5 & T6)]]].
  - left. split; [exact p|]. eapply sub_trans; eauto.
  - right; left. exists v1, v2. repeat split; auto.
    eapply sub_trans; [exact h2|]. eapply sub_trans; [apply sub_asf; exact p|]. apply sub_from_asf.
  - right; right; left. exists w1, w2, w3. repeat split; auto.
    eapply sub_trans; [exact h3|]. apply C_bfff. exact p.
  - right; right; right. exists n, ty, uty. repeat split; auto.
    + eapply sub_trans; eauto.
    + intros Z. eapply sub_trans; [exact h2|]. eapply sub_trans; [apply sub_asf; exact (T3 Z)|]. apply sub_from_asf.
    + intros Z1 Z2. eapply sub_trans; [exact h3|]. apply C_bfff. exact (T4 Z1 Z2).
Qed.

Lemma wp4_closure : forall S T, S <: T -> forall d W X B, wp4_P S d W X B -> wp4_P T d W X B.
Proof.
  intros S T Hst. induction Hst; intros d W X B HP.
  - exact HP.
  - apply IHHst2. apply IHHst1. exact HP.
  - simpl in HP. contradiction.
  - simpl in HP |- *. destruct HP as (a & b). split.
    + eapply sub_trans; eauto.
    + eapply sub_trans; eauto.
  - simpl in HP |- *. destruct HP as [h | (u & v & w & a & b & c & e)].
    + left. apply IHHst; auto.
    + right. exists u, v, w. repeat split; auto.
  - simpl in HP |- *.
    destruct HP as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | H]]].
    + left. split; [eapply sub_trans; eauto | eapply sub_trans; eauto].
    + right; left. exists v1, v2. repeat split; auto; eapply sub_trans; eauto.
    + right; right; left. exists w1, w2, w3. repeat split; auto; eapply sub_trans; eauto.
    + right; right; right. destruct H as (n & ty & uty & H1 & H2 & H3 & H4 & H5 & H6).
      exists n, ty, uty. repeat split; auto; eapply sub_trans; eauto.
  - simpl in HP |- *. apply IHHst. exact HP.
  - simpl in HP. contradiction.
  - simpl in HP |- *. destruct HP as (a & b). split.
    + eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact a.
    + eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact b.
  - simpl in HP |- *. destruct HP as [h | (a & b & c & h1 & h2 & h3 & h4)].
    + left. exact h.
    + right. exists (Quant a), (Quant b), (Quant c). repeat split.
      * eapply sub_trans; [apply sub_lift|]. apply sub_quant. exact h1.
      * eapply sub_trans; [apply sub_lift|]. eapply sub_trans; [apply sub_quant; exact h2|]. apply sub_quant_asf.
      * eapply sub_trans; [apply sub_lift|]. eapply sub_trans; [apply sub_quant; exact h3|]. apply C_qbfff.
      * eapply wp4_P_anti; [exact h4| apply lift_quant_le | apply lift_quant_le | apply lift_quant_le].
  - apply wp4_dist. exact HP.
  - simpl in HP.
    pose proof (wp4_P_subst ty u d 0 _ _ _ (Nat.le_0_l d) HP) as H.
    unfold lift in H. rewrite !lift_subst_cancel in H. exact H.
  - simpl. apply wp4_P_lift; [lia|]. exact HP.
  - simpl in HP. contradiction.
  - simpl in HP. contradiction.
  - simpl in HP. destruct HP as (a & b). exfalso. eapply sep_fork_leaf; exact a.
  - simpl in HP. destruct HP as (a & b). exfalso. eapply sep_fork_stem; exact a.
  - simpl in HP |- *. destruct HP as (a & b). apply inj_fork in a. destruct a as (a1 & a2).
    left. split; [apply sub_zero | exact a1].
  - simpl in HP |- *. destruct HP as (a & b). apply inj_fork in a. destruct a as (a1 & a2).
    right; left. exists vty1, vty2. repeat split; [exact a2 | apply sub_zero | apply sub_zero].
  - simpl in HP |- *. destruct HP as (a & b).
    right; right; left. exists wty1, wty2, wty3. repeat split; [exact b | apply sub_zero | apply sub_zero].
  - unfold omega2_ty in HP. simpl in HP. destruct HP as (a & b). exfalso. eapply sep_fork_stem; exact a.
  - simpl in HP |- *. destruct HP as (a & b). apply inj_fork in a. destruct a as (a1 & a2).
    right; right; right. exists 0, ty, uty. cbn [quant]. repeat split; auto.
    + intros Z. rewrite wp4_lift0'. eapply sub_trans; [exact a2|]. apply wp4_inst1.
    + intros Z1 Z2. rewrite wp4_lift0'. eapply sub_trans; [exact b|]. apply wp4_inst2.
    + apply sub_zero.
    + apply sub_zero.
  - simpl in HP |- *. left. exact HP.
  - apply wp4_from_asf_P. exact HP.
  - simpl in HP. destruct HP as (a & b). exfalso. eapply sep_fork_stem; exact a.
  - simpl in HP |- *. destruct HP as (a & b). apply inj_fork in a. destruct a as (a1 & a2).
    right. exists uty, vty, wty. repeat split; [exact a1 | exact a2 | exact b | apply sub_zero | apply sub_zero].
Qed.

Lemma wp4_main : forall W X A B C T, Fork W X <: A -> Fork A B <: Funty C T ->
  wp4_P (Funty C T) 0 W X B.
Proof.
  intros W X A B C T HA HF.
  assert (H0 : wp4_P (Fork A B) 0 W X B) by (simpl; split; [exact HA | apply sub_zero]).
  exact (wp4_closure _ _ HF 0 W X B H0).
Qed.

(* ================= WP4 : leaf/stem/fork rules ================= *)
Lemma R_leaf : forall W X A B C T, Fork W X <: A -> Leaf <: C -> Fork A B <: Funty C T -> W <: T.
Proof.
  intros W X A B C T HA HC HF.
  pose proof (wp4_main _ _ _ _ _ _ HA HF) as H. simpl in H.
  destruct H as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | (n & ty & uty & T1 & T2 & T3 & T4 & T5 & T6)]]].
  - exact b.
  - exfalso. exact (sep_leaf_stem _ (sub_trans _ _ _ HC b)).
  - exfalso. exact (sep_leaf_fork _ _ (sub_trans _ _ _ HC b)).
  - assert (Hl : lift n Leaf <: uty) by (apply sub_quant_n; eapply sub_trans; eauto).
    change (lift n Leaf) with Leaf in Hl.
    eapply sub_trans; [exact T2|]. eapply sub_trans; [|exact T6].
    apply quant_n_mono. apply covariant_mono; auto.
Qed.

Lemma R_stem : forall W X A B Z C T, Fork W X <: A -> Stem Z <: C -> Fork A B <: Funty C T ->
  X <: Funty Z T.
Proof.
  intros W X A B Z C T HA HC HF.
  pose proof (wp4_main _ _ _ _ _ _ HA HF) as H. simpl in H.
  destruct H as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | (n & ty & uty & T1 & T2 & T3 & T4 & T5 & T6)]]].
  - exfalso. exact (sep_stem_leaf _ (sub_trans _ _ _ HC a)).
  - assert (Hz : Z <: v1) by (apply inj_stem; eapply sub_trans; eauto).
    eapply sub_trans; [exact a|]. apply sub_funty; auto.
  - exfalso. exact (sep_stem_fork _ _ _ (sub_trans _ _ _ HC b)).
  - assert (Hl : lift n (Stem Z) <: uty) by (apply sub_quant_n; eapply sub_trans; eauto).
    pose proof (T3 Z) as H3. rewrite wp4_lift0' in H3.
    eapply sub_trans; [exact H3|]. apply sub_funty; [apply sub_zero|].
    eapply sub_trans; [|exact T6].
    apply quant_n_mono. apply covariant_mono; auto.
Qed.

Lemma R_fork : forall W X A B Z1 Z2 C T, Fork W X <: A -> Fork Z1 Z2 <: C -> Fork A B <: Funty C T ->
  B <: Funty Z1 (Funty Z2 T).
Proof.
  intros W X A B Z1 Z2 C T HA HC HF.
  pose proof (wp4_main _ _ _ _ _ _ HA HF) as H. simpl in H.
  destruct H as [(a & b) | [(v1 & v2 & a & b & c) | [(w1 & w2 & w3 & a & b & c) | (n & ty & uty & T1 & T2 & T3 & T4 & T5 & T6)]]].
  - exfalso. exact (sep_fork_leaf _ _ (sub_trans _ _ _ HC a)).
  - exfalso. exact (sep_fork_stem _ _ _ (sub_trans _ _ _ HC b)).
  - assert (Hz : Fork Z1 Z2 <: Fork w1 w2) by (eapply sub_trans; eauto).
    apply inj_fork in Hz. destruct Hz as (z1 & z2).
    eapply sub_trans; [exact a|]. apply sub_funty; [exact z1|]. apply sub_funty; auto.
  - assert (Hl : lift n (Fork Z1 Z2) <: uty) by (apply sub_quant_n; eapply sub_trans; eauto).
    pose proof (T4 Z1 Z2) as H4. rewrite !wp4_lift0' in H4.
    eapply sub_trans; [exact H4|]. apply sub_funty; [apply sub_zero|]. apply sub_funty; [apply sub_zero|].
    eapply sub_trans; [|exact T6].
    apply quant_n_mono. apply covariant_mono; auto.
Qed.

Lemma derive_node_inv : forall g t, derive g Node t -> Leaf <: t.
Proof. intros g t H; inversion H; subst; assumption. Qed.

Lemma derive_app_inv : forall g m n t, derive g (m @ n) t ->
  exists u, derive g m (Funty u t) /\ derive g n u.
Proof. intros g m n t H; inversion H; subst; eauto. Qed.

Theorem reduction_preserves_typing:
  forall gamma M ty, derive gamma M ty -> forall N, t_red1 M N -> derive gamma N ty.
Proof.
  intros gamma M ty Hd N Hr. revert gamma ty Hd.
  induction Hr; intros gamma ty Hd.
  - (* k_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    destruct (derive_app2 _ _ _ _ H1) as (A & B & HA & HB & Hs).
    apply derive_node_inv in HA.
    eapply derive_sub; [exact HB|]. eapply R_K; eauto.
  - (* s_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    destruct (derive_app2 _ _ _ _ H1) as (A & B & HA & HB & Hs).
    destruct (derive_app1 _ _ _ HA) as (Ax & Hx & HAx).
    destruct (R_S _ _ _ _ _ HAx Hs) as (V & H3 & H4).
    eapply derive_app.
    + eapply derive_app; [eapply derive_sub; [exact Hx|exact H3] | exact H2].
    + eapply derive_app; [eapply derive_sub; [exact HB|exact H4] | exact H2].
  - (* leaf_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    apply derive_node_inv in H2.
    destruct (derive_app2 _ _ _ _ H1) as (A & B & HA & HB & Hs).
    destruct (derive_app2 _ _ _ _ HA) as (W & X & HW & HX & Hs2).
    eapply derive_sub; [exact HW|]. eapply R_leaf; eauto.
  - (* stem_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    destruct (derive_app1 _ _ _ H2) as (Z & HZ & HsZ).
    destruct (derive_app2 _ _ _ _ H1) as (A & B & HA & HB & Hs).
    destruct (derive_app2 _ _ _ _ HA) as (W & X & HW & HX & Hs2).
    eapply derive_app; [|exact HZ].
    eapply derive_sub; [exact HX|]. eapply R_stem; eauto.
  - (* fork_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    destruct (derive_app2 _ _ _ _ H2) as (Z1 & Z2 & HZ1 & HZ2 & HsZ).
    destruct (derive_app2 _ _ _ _ H1) as (A & B & HA & HB & Hs).
    destruct (derive_app2 _ _ _ _ HA) as (W & X & HW & HX & Hs2).
    assert (HBB : derive gamma y (Funty Z1 (Funty Z2 ty))).
    { eapply derive_sub; [exact HB|]. eapply R_fork; eauto. }
    eapply derive_app; [eapply derive_app; [exact HBB | exact HZ1] | exact HZ2].
  - (* appl_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    eapply derive_app; [apply IHHr; exact H1 | exact H2].
  - (* appr_red *)
    destruct (derive_app_inv _ _ _ _ Hd) as (u & H1 & H2).
    eapply derive_app; [exact H1 | apply IHHr; exact H2].
Qed.
