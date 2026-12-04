Require Import String Arith Lia Bool List Nat.

Require Import terms types subtypes derive.

Open Scope string_scope.

Open Scope nat_scope.

Set Default Proof Using "Type".

(* ---------- de Bruijn infrastructure ---------- *)

Lemma relocate_spec : forall i k n,
    relocate i k n = if k <=? i then n + i else i.
Proof.
  intros. unfold relocate. destruct (test k i) as [h|h].
  - rewrite (proj2 (Nat.leb_le _ _) h). reflexivity.
  - assert (k <=? i = false) by (apply Nat.leb_gt; lia). rewrite H. reflexivity.
Qed.

Lemma insert_spec : forall N i k,
    insert_Var N i k = if k <? i then Var (Nat.pred i) else if k =? i then lift_rec N 0 k else Var i.
Proof.
  intros. unfold insert_Var, lift. destruct (compare k i) as [[h|h]|h].
  - assert (k <? i = true) by (apply Nat.ltb_lt; auto). rewrite H. reflexivity.
  - subst. rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity.
  - assert (k <? i = false) by (apply Nat.ltb_ge; lia).
    assert (k =? i = false) by (apply Nat.eqb_neq; lia). rewrite H, H0. reflexivity.
Qed.

Ltac nat_case :=
  repeat match goal with
  | |- context [?a <=? ?b] =>
      let H := fresh "H" in destruct (a <=? b) eqn:H;
      [ apply Nat.leb_le in H | apply Nat.leb_gt in H ]
  | |- context [?a <? ?b] =>
      let H := fresh "H" in destruct (a <? b) eqn:H;
      [ apply Nat.ltb_lt in H | apply Nat.ltb_ge in H ]
  | |- context [?a =? ?b] =>
      let H := fresh "H" in destruct (a =? b) eqn:H;
      [ apply Nat.eqb_eq in H | apply Nat.eqb_neq in H ]
  end.

Ltac vsimp := simpl; rewrite ?relocate_spec, ?insert_spec.

Ltac cong := simpl; f_equal; try (match goal with IHx : _ |- _ => apply IHx; lia end).

Lemma lift_zero : forall T k, lift_rec T k 0 = T.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; f_equal; lia.
  - cong. - cong. - reflexivity. - cong. - cong. - cong.
Qed.

Lemma lift_lift : forall T k k' m n, k <= k' -> k' <= k + m ->
    lift_rec (lift_rec T k m) k' n = lift_rec T k (n + m).
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; f_equal; lia.
  - simpl. f_equal. apply IH; lia.
  - cong. - reflexivity. - cong. - cong. - cong.
Qed.

Lemma lift_permute : forall T l k m n, l <= k ->
    lift_rec (lift_rec T k n) l m = lift_rec (lift_rec T l m) (k + m) n.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; try (f_equal; lia); vsimp; nat_case; f_equal; lia.
  - simpl. f_equal. rewrite IH by lia. replace (S k + m) with (S (k + m)) by lia. reflexivity.
  - cong. - reflexivity. - cong. - cong. - cong.
Qed.

Lemma subst_lift_cancel : forall T c n q N, c <= q -> q <= c + n ->
    subst_rec (lift_rec T c (S n)) N q = lift_rec T c n.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; try (f_equal; lia); vsimp; nat_case; f_equal; lia.
  - simpl. f_equal. apply IH; lia.
  - cong. - reflexivity. - cong. - cong. - cong.
Qed.

Lemma subst_lift_var : forall u j, subst_rec (lift_rec u (S j) 1) (Var 0) j = u.
Proof.
  induction u as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; try (f_equal; lia). subst. vsimp. nat_case; f_equal; lia.
  - simpl. f_equal. apply IH.
  - simpl. f_equal; auto. - reflexivity. - simpl; f_equal; auto. - simpl; f_equal; auto. - simpl; f_equal; auto.
Qed.

Lemma subst_lift_comm : forall T c n q N, c + n <= q ->
    subst_rec (lift_rec T c n) N q = lift_rec (subst_rec T N (q - n)) c n.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; try (f_equal; lia); vsimp; nat_case; try (f_equal; lia).
    all: try (exfalso; lia).
    + rewrite lift_lift by lia. f_equal. lia.
  - simpl. f_equal. replace (S (q - n)) with (S q - n) by lia. apply IH. lia.
  - cong. - reflexivity. - cong. - cong. - cong.
Qed.

Lemma lift_subst_distr : forall T N p k n,
    lift_rec (subst_rec T N p) (p + k) n =
    subst_rec (lift_rec T (S (p + k)) n) (lift_rec N k n) p.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; try (f_equal; lia); vsimp; nat_case; try (f_equal; lia).
    all: try (exfalso; lia).
    + rewrite (lift_permute _ 0 _ _ _) by lia. f_equal. lia.
  - simpl. f_equal. exact (IH N (S p) k n).
  - simpl. f_equal; auto. - reflexivity. - simpl; f_equal; auto. - simpl; f_equal; auto. - simpl; f_equal; auto.
Qed.

Lemma subst_subst_distr : forall M w N p k,
    subst_rec (subst_rec M w p) N (p + k) =
    subst_rec (subst_rec M N (S (p + k))) (subst_rec w N k) p.
Proof.
  induction M as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; try (f_equal; lia); vsimp; nat_case; try (f_equal; lia).
    all: try (exfalso; lia).
    all: try (rewrite subst_lift_comm by lia; replace (p + k - p) with k by lia; reflexivity).
    all: try (replace i with (S (p + k)) in * by lia; rewrite (subst_lift_cancel _ 0 (p+k) p) by lia; reflexivity).
    all: try (rewrite (subst_lift_cancel _ 0 (p+k) p) by lia; reflexivity).
  - simpl. f_equal. exact (IH w N (S p) k).
  - simpl. f_equal; auto. - reflexivity. - simpl; f_equal; auto. - simpl; f_equal; auto. - simpl; f_equal; auto.
Qed.

Lemma lift_quant : forall j T c n,
    lift_rec (quant j T) c n = quant j (lift_rec T (c + j) n).
Proof.
  induction j; intros.
  - simpl. replace (c + 0) with c by lia. reflexivity.
  - simpl. rewrite IHj. simpl. replace (c + S j) with (S (c + j)) by lia. reflexivity.
Qed.

Lemma subst_quant : forall j T N k,
    subst_rec (quant j T) N k = quant j (subst_rec T N (k + j)).
Proof.
  induction j; intros.
  - simpl. replace (k + 0) with k by lia. reflexivity.
  - simpl. rewrite IHj. simpl. replace (k + S j) with (S (k + j)) by lia. reflexivity.
Qed.

Lemma variant_lift_lt : forall T pos k c n, k < c ->
    variant pos k (lift_rec T c n) = variant pos k T.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; simpl; nat_case; try reflexivity; try lia.
  - simpl. apply IH. lia.
  - simpl. rewrite IH1, IH2 by auto. reflexivity.
  - reflexivity.
  - simpl. apply IH. auto.
  - simpl. rewrite IH1, IH2 by auto. reflexivity.
  - simpl. apply IH. auto.
Qed.

Lemma variant_lift_mid : forall T pos k c n, c <= k -> k < c + n ->
    variant pos k (lift_rec T c n) = true.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; simpl; nat_case; try reflexivity; try lia.
  - simpl. apply IH; lia.
  - simpl. rewrite IH1, IH2 by auto. reflexivity.
  - reflexivity.
  - simpl. apply IH; auto.
  - simpl. rewrite IH1, IH2 by auto. reflexivity.
  - simpl. apply IH; auto.
Qed.

Lemma variant_subst_lt : forall T pos k j N, k < j ->
    variant pos k (subst_rec T N j) = variant pos k T.
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros.
  - vsimp. nat_case; simpl; nat_case; try reflexivity; try lia.
    all: try (rewrite variant_lift_mid by lia; simpl; nat_case; try reflexivity; lia).
  - simpl. apply IH. lia.
  - simpl. rewrite IH1, IH2 by auto. reflexivity.
  - reflexivity.
  - simpl. apply IH. auto.
  - simpl. rewrite IH1, IH2 by auto. reflexivity.
  - simpl. apply IH. auto.
Qed.

(* closed types *)
Lemma pt_lift : forall p c n, lift_rec (program_type p) c n = program_type p.
Proof.
  induction p as [x | | p1 IH1 p2 IH2]; intros; simpl; try reflexivity.
  specialize (IH1 c n). specialize (IH2 c n).
  destruct (program_type p1); simpl in *; try reflexivity.
  - rewrite IH2. reflexivity.
  - injection IH1 as E. rewrite E, IH2. reflexivity.
Qed.

Lemma pt_subst : forall p N k, subst_rec (program_type p) N k = program_type p.
Proof.
  induction p as [x | | p1 IH1 p2 IH2]; intros; simpl; try reflexivity.
  specialize (IH1 N k). specialize (IH2 N k).
  destruct (program_type p1); simpl in *; try reflexivity.
  - rewrite IH2. reflexivity.
  - injection IH1 as E. rewrite E, IH2. reflexivity.
Qed.

Lemma omega2_lift : forall c n, lift_rec omega2_ty c n = omega2_ty.
Proof. intros. unfold omega2_ty, omega21_ty, omega22_ty. cbn [lift_rec]. rewrite !pt_lift. reflexivity. Qed.

Lemma omega2_subst : forall N k, subst_rec omega2_ty N k = omega2_ty.
Proof. intros. unfold omega2_ty, omega21_ty, omega22_ty. cbn [subst_rec]. rewrite !pt_subst. reflexivity. Qed.

Lemma eval_lift : forall c n, lift_rec eval_ty c n = eval_ty.
Proof. intros. unfold eval_ty. simpl. rewrite !relocate_spec. nat_case; try lia. reflexivity. Qed.

Lemma eval_subst : forall N k, subst_rec eval_ty N k = eval_ty.
Proof. intros. unfold eval_ty. simpl. rewrite !insert_spec. nat_case; try lia. reflexivity. Qed.

Lemma eager_lift : forall c n, lift_rec eager_ty c n = eager_ty.
Proof. intros. unfold eager_ty. simpl. rewrite !relocate_spec. nat_case; try lia. reflexivity. Qed.

Lemma eager_subst : forall N k, subst_rec eager_ty N k = eager_ty.
Proof. intros. unfold eager_ty. simpl. rewrite !insert_spec. nat_case; try lia. reflexivity. Qed.

Lemma bfff_lift : forall u c n, lift_rec (bfff_aug u) c n = bfff_aug (lift_rec u c n).
Proof. intros. unfold bfff_aug. cbn [lift_rec subst_rec]. rewrite eval_lift. reflexivity. Qed.

Lemma bfff_subst : forall u N k, subst_rec (bfff_aug u) N k = bfff_aug (subst_rec u N k).
Proof. intros. unfold bfff_aug. cbn [lift_rec subst_rec]. rewrite eval_subst. reflexivity. Qed.

Lemma bffs_lift : forall u c n, lift_rec (bffs_aug u) c n = bffs_aug (lift_rec u c n).
Proof. intros. unfold bffs_aug. cbn [lift_rec subst_rec]. rewrite eager_lift, bfff_lift. reflexivity. Qed.

Lemma bffs_subst : forall u N k, subst_rec (bffs_aug u) N k = bffs_aug (subst_rec u N k).
Proof. intros. unfold bffs_aug. cbn [lift_rec subst_rec]. rewrite eager_subst, bfff_subst. reflexivity. Qed.

Lemma subtype_eq : forall A B A' B', A = A' -> B = B' -> subtype A' B' -> subtype A B.
Proof. intros; subst; auto. Qed.

Definition tree_lhs ty :=
  Fork
    (Fork
       (subst ty Leaf)
       (quant 1 (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0))))))
    (quant
       2
       (Funty
          (Var 1)
          (Funty (Var 0) (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0)))))).

Lemma reloc0 : forall c n, relocate 0 (S c) n = 0.
Proof. intros. rewrite relocate_spec. reflexivity. Qed.

Lemma reloc1 : forall c n, relocate 1 (S (S c)) n = 1.
Proof. intros. rewrite relocate_spec. nat_case; try lia; try reflexivity. Qed.

Lemma insert0 : forall N k, insert_Var N 0 (S k) = Var 0.
Proof. intros. rewrite insert_spec. reflexivity. Qed.

Lemma insert1 : forall N k, insert_Var N 1 (S (S k)) = Var 1.
Proof. intros. rewrite insert_spec. nat_case; try lia; try reflexivity. Qed.

Lemma lift_subst_distr0 : forall T N c n,
    lift_rec (subst_rec T N 0) c n = subst_rec (lift_rec T (S c) n) (lift_rec N c n) 0.
Proof. intros. exact (lift_subst_distr T N 0 c n). Qed.

Lemma lift_subst_top : forall ty uty c n,
    lift_rec (subst ty uty) c n = subst (lift_rec ty (S c) n) (lift_rec uty c n).
Proof.
  intros. unfold subst. exact (lift_subst_distr ty uty 0 c n).
Qed.

Lemma lift_tree_lhs : forall ty c n,
    lift_rec (tree_lhs ty) c n = tree_lhs (lift_rec ty (S c) n).
Proof.
  intros. unfold tree_lhs. cbn [lift_rec quant].
  rewrite !lift_subst_top. cbn [lift_rec]. rewrite ?reloc0, ?reloc1.
  assert (P1 : lift_rec (lift_rec ty 1 1) (S (S c)) n = lift_rec (lift_rec ty (S c) n) 1 1).
  { rewrite (lift_permute ty 1 (S c) 1 n) by lia. replace (S c + 1) with (S (S c)) by lia. reflexivity. }
  assert (P2 : lift_rec (lift_rec ty 1 2) (S (S (S c))) n = lift_rec (lift_rec ty (S c) n) 1 2).
  { rewrite (lift_permute ty 1 (S c) 2 n) by lia. replace (S c + 2) with (S (S (S c))) by lia. reflexivity. }
  rewrite P1, P2. reflexivity.
Qed.

Lemma subst_distr0 : forall T w N k,
    subst_rec (subst_rec T w 0) N k = subst_rec (subst_rec T N (S k)) (subst_rec w N k) 0.
Proof. intros. exact (subst_subst_distr T w N 0 k). Qed.

Lemma subst_subst_top : forall ty uty N k,
    subst_rec (subst ty uty) N k = subst (subst_rec ty N (S k)) (subst_rec uty N k).
Proof. intros. unfold subst. apply subst_distr0. Qed.

Lemma subst_tree_lhs : forall ty N k,
    subst_rec (tree_lhs ty) N k = tree_lhs (subst_rec ty N (S k)).
Proof.
  intros. unfold tree_lhs. cbn [subst_rec quant].
  rewrite !subst_subst_top. cbn [subst_rec]. rewrite ?insert0, ?insert1.
  assert (P1 : subst_rec (lift_rec ty 1 1) N (S (S k)) = lift_rec (subst_rec ty N (S k)) 1 1).
  { rewrite subst_lift_comm by lia. replace (S (S k) - 1) with (S k) by lia. reflexivity. }
  assert (P2 : subst_rec (lift_rec ty 1 2) N (S (S (S k))) = lift_rec (subst_rec ty N (S k)) 1 2).
  { rewrite subst_lift_comm by lia. replace (S (S (S k)) - 2) with (S k) by lia. reflexivity. }
  rewrite P1, P2. reflexivity.
Qed.

Theorem subtype_lift : forall A B, subtype A B -> forall c n,
    subtype (lift_rec A c n) (lift_rec B c n).
Proof.
  intros A B H. induction H; intros c n.
  - apply sub_zero.
  - eapply sub_trans; eauto.
  - cbn [lift_rec]. apply sub_stem. auto.
  - cbn [lift_rec]. apply sub_fork; auto.
  - cbn [lift_rec]. apply sub_asf; auto.
  - cbn [lift_rec]. apply sub_funty; auto.
  - cbn [lift_rec]. apply sub_quant; auto.
  - cbn [lift_rec]. apply sub_quant_stem.
  - cbn [lift_rec]. apply sub_quant_fork.
  - cbn [lift_rec]. apply sub_quant_asf.
  - cbn [lift_rec]. apply sub_dist.
  - cbn [lift_rec]. unfold subst. rewrite lift_subst_distr0. apply sub_inst.
  - cbn [lift_rec]. unfold lift.
    replace (lift_rec (lift_rec ty 0 1) (S c) n) with (lift_rec (lift_rec ty c n) 0 1).
    + apply (sub_lift (lift_rec ty c n)).
    + rewrite (lift_permute ty 0 c 1 n) by lia. replace (c + 1) with (S c) by lia. reflexivity.
  - cbn [lift_rec]. apply sub_leaf_fun.
  - cbn [lift_rec]. apply sub_stem_fun.
  - cbn [lift_rec]. apply sub_fork_leaf.
  - cbn [lift_rec]. apply sub_fork_stem.
  - cbn [lift_rec]. apply sub_fork_fork_leaf.
  - cbn [lift_rec]. apply sub_fork_fork_stem.
  - cbn [lift_rec]. apply sub_fork_fork_fork.
  - cbn [lift_rec]. rewrite omega2_lift, !lift_quant. cbn [lift_rec]. apply sub_recursion.
  - assert (Hc : covariant (lift_rec ty (S c) n)).
    { unfold covariant in *. rewrite variant_lift_lt by lia. auto. }
    refine (subtype_eq _ _ _ _ (lift_tree_lhs ty c n) _
              (sub_tree (lift_rec ty (S c) n) (lift_rec uty c n) Hc)).
    cbn [lift_rec]. rewrite lift_subst_top. reflexivity.
  - cbn [lift_rec]. apply sub_to_asf.
  - cbn [lift_rec]. apply sub_from_asf.
  - cbn [lift_rec]. rewrite bffs_lift. apply sub_bffs.
  - cbn [lift_rec]. rewrite bfff_lift. apply sub_bfff.
Qed.

Theorem subtype_subst : forall A B, subtype A B -> forall N j,
    subtype (subst_rec A N j) (subst_rec B N j).
Proof.
  intros A B H. induction H; intros N j.
  - apply sub_zero.
  - eapply sub_trans; eauto.
  - cbn [subst_rec]. apply sub_stem. auto.
  - cbn [subst_rec]. apply sub_fork; auto.
  - cbn [subst_rec]. apply sub_asf; auto.
  - cbn [subst_rec]. apply sub_funty; auto.
  - cbn [subst_rec]. apply sub_quant; auto.
  - cbn [subst_rec]. apply sub_quant_stem.
  - cbn [subst_rec]. apply sub_quant_fork.
  - cbn [subst_rec]. apply sub_quant_asf.
  - cbn [subst_rec]. apply sub_dist.
  - cbn [subst_rec]. unfold subst. rewrite subst_distr0. apply sub_inst.
  - cbn [subst_rec]. unfold lift.
    replace (subst_rec (lift_rec ty 0 1) N (S j)) with (lift_rec (subst_rec ty N j) 0 1).
    + apply (sub_lift (subst_rec ty N j)).
    + rewrite subst_lift_comm by lia. replace (S j - 1) with j by lia. reflexivity.
  - cbn [subst_rec]. apply sub_leaf_fun.
  - cbn [subst_rec]. apply sub_stem_fun.
  - cbn [subst_rec]. apply sub_fork_leaf.
  - cbn [subst_rec]. apply sub_fork_stem.
  - cbn [subst_rec]. apply sub_fork_fork_leaf.
  - cbn [subst_rec]. apply sub_fork_fork_stem.
  - cbn [subst_rec]. apply sub_fork_fork_fork.
  - cbn [subst_rec]. rewrite omega2_subst, !subst_quant. cbn [subst_rec]. apply sub_recursion.
  - assert (Hc : covariant (subst_rec ty N (S j))).
    { unfold covariant in *. rewrite variant_subst_lt by lia. auto. }
    refine (subtype_eq _ _ _ _ (subst_tree_lhs ty N j) _
              (sub_tree (subst_rec ty N (S j)) (subst_rec uty N j) Hc)).
    cbn [subst_rec]. rewrite subst_subst_top. reflexivity.
  - cbn [subst_rec]. apply sub_to_asf.
  - cbn [subst_rec]. apply sub_from_asf.
  - cbn [subst_rec]. rewrite bffs_subst. apply sub_bffs.
  - cbn [subst_rec]. rewrite bfff_subst. apply sub_bfff.
Qed.

(* ---------- inversion for subtyping above Leaf and Stem ---------- *)

Inductive pure : dtype -> Prop :=
| pure_leaf : pure Leaf
| pure_stem : forall a, pure a -> pure (Stem a)
| pure_fork : forall a b, pure a -> pure b -> pure (Fork a b).

Lemma pure_lift : forall a, pure a -> forall c n, lift_rec a c n = a.
Proof. intros a H; induction H; intros; simpl; try reflexivity; rewrite ?IHpure, ?IHpure1, ?IHpure2; reflexivity. Qed.

Lemma pure_subst : forall a, pure a -> forall N k, subst_rec a N k = a.
Proof. intros a H; induction H; intros; simpl; try reflexivity; rewrite ?IHpure, ?IHpure1, ?IHpure2; reflexivity. Qed.

Definition ap (X u : dtype) : dtype := match X with Stem a => Fork a u | _ => Stem u end.

Fixpoint phi (X T : dtype) : Prop :=
  match T with
  | Leaf => X = Leaf
  | Stem b => exists a, X = Stem a /\ subtype a b
  | Funty u t => subtype (ap X u) t
  | Asf T1 => phi X T1
  | Quant T1 => phi X T1
  | _ => False
  end.

Definition shape X := X = Leaf \/ exists a, X = Stem a /\ pure a.

Lemma shape_stem : forall a, shape (Stem a) -> pure a.
Proof. intros a [H | [b [H pb]]]; [discriminate | injection H as ->; auto]. Qed.

Lemma ap_lift : forall X, shape X -> forall u c n, lift_rec (ap X u) c n = ap X (lift_rec u c n).
Proof.
  intros X [-> | [a [-> pa]]] u c n; simpl; [reflexivity | rewrite (pure_lift a pa); reflexivity].
Qed.

Lemma ap_subst : forall X, shape X -> forall u N k, subst_rec (ap X u) N k = ap X (subst_rec u N k).
Proof.
  intros X [-> | [a [-> pa]]] u N k; simpl; [reflexivity | rewrite (pure_subst a pa); reflexivity].
Qed.

Lemma phi_subst : forall T X, shape X -> phi X T -> forall N k, phi X (subst_rec T N k).
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros X HX H N k.
  - simpl in H. destruct H.
  - simpl in *. apply IH; auto.
  - simpl in *. rewrite <- ap_subst by auto. apply subtype_subst. auto.
  - simpl in *. auto.
  - simpl in *. destruct H as [a [E Ha]]. exists a. split; auto.
    subst X. pose proof (shape_stem a HX) as pa.
    pose proof (subtype_subst _ _ Ha N k) as H2. rewrite (pure_subst a pa) in H2. auto.
  - simpl in H. destruct H.
  - simpl in *. apply IH; auto.
Qed.

Lemma phi_lift : forall T X, shape X -> phi X T -> forall c n, phi X (lift_rec T c n).
Proof.
  induction T as [i | T IH | T1 IH1 T2 IH2 | | T IH | T1 IH1 T2 IH2 | T IH]; intros X HX H c n.
  - simpl in H. destruct H.
  - simpl in *. apply IH; auto.
  - simpl in *. rewrite <- ap_lift by auto. apply subtype_lift. auto.
  - simpl in *. auto.
  - simpl in *. destruct H as [a [E Ha]]. exists a. split; auto.
    subst X. pose proof (shape_stem a HX) as pa.
    pose proof (subtype_lift _ _ Ha c n) as H2. rewrite (pure_lift a pa) in H2. auto.
  - simpl in H. destruct H.
  - simpl in *. apply IH; auto.
Qed.

Lemma quant_inst : forall u, subtype (Quant (lift_rec u 1 1)) u.
Proof.
  intros u. 
  pose proof (sub_inst (lift_rec u 1 1) (Var 0)) as H.
  unfold subst in H. rewrite (subst_lift_var u 0) in H. exact H.
Qed.

Lemma stem_quant : forall u, subtype (Stem (Quant u)) (Quant (Stem u)).
Proof.
  intros u. refine (sub_trans _ _ _ (sub_lift (Stem (Quant u))) _).
  apply sub_quant. cbn. apply sub_stem. apply quant_inst.
Qed.

Lemma fork_quant : forall a u, pure a -> subtype (Fork a (Quant u)) (Quant (Fork a u)).
Proof.
  intros a u pa. refine (sub_trans _ _ _ (sub_lift (Fork a (Quant u))) _).
  apply sub_quant. unfold lift. cbn [lift_rec]. rewrite (pure_lift a pa).
  apply sub_fork; [apply sub_zero | apply quant_inst].
Qed.

Theorem phi_closed : forall A B, subtype A B -> forall X, shape X -> phi X A -> phi X B.
Proof.
  intros A B H. induction H; intros X HX; try (simpl; intros []; fail).
  - auto.
  - intros. apply IHsubtype2; auto.
  - simpl. intros [a [E Ha]]. exists a. split; auto. eapply sub_trans; eauto.
  - simpl. apply IHsubtype; auto.
  - simpl. intros Hp.
    assert (Hs : subtype (ap X uty2) (ap X uty1)).
    { destruct HX as [-> | [a [-> pa]]]; simpl; [apply sub_stem | apply sub_fork; [apply sub_zero|]]; auto. }
    eapply sub_trans; [exact Hs | eapply sub_trans; [exact Hp | eassumption]].
  - simpl. apply IHsubtype; auto.
  - simpl. intros [a [E Ha]]. exists a. split; auto.
    subst X. pose proof (shape_stem a HX) as pa.
    refine (sub_trans _ _ _ (sub_lift a) _). unfold lift. rewrite (pure_lift a pa).
    apply sub_quant. auto.
  - simpl. auto.
  - simpl. intros Hp.
    destruct HX as [-> | [a [-> pa]]]; simpl in *.
    + eapply sub_trans; [apply stem_quant|]. apply sub_quant. auto.
    + eapply sub_trans; [apply fork_quant; auto|]. apply sub_quant. auto.
  - simpl. intros Hp. apply phi_subst; auto.
  - simpl. intros Hp. apply phi_lift; auto.
  - simpl. intros ->. simpl. apply sub_zero.
  - simpl. intros [a [-> Ha]]. simpl. apply sub_fork; [auto | apply sub_zero].
  - simpl. auto.
  - simpl. auto.
Qed.

Lemma inv_leaf : forall u t, subtype Leaf (Funty u t) -> subtype (Stem u) t.
Proof.
  intros u t H. pose proof (phi_closed _ _ H Leaf (or_introl eq_refl) eq_refl) as H1. exact H1.
Qed.

Lemma inv_stem : forall a u t, pure a -> subtype (Stem a) (Funty u t) -> subtype (Fork a u) t.
Proof.
  intros a u t pa H.
  assert (Hs : shape (Stem a)) by (right; exists a; auto).
  pose proof (phi_closed _ _ H (Stem a) Hs (ex_intro _ a (conj eq_refl (sub_zero a)))) as H1. exact H1.
Qed.

Lemma program_pure : forall p, program p -> pure (program_type p).
Proof.
  intros p H. induction H; simpl.
  - apply pure_leaf.
  - apply pure_stem. auto.
  - apply pure_fork; auto.
Qed.

Lemma derive_node_inv : forall gamma ty, derive gamma Node ty -> subtype Leaf ty.
Proof. intros gamma ty D. inversion D; subst; auto. Qed.

Theorem programs_have_types: forall p gamma, program p -> derive gamma p (program_type p).
Proof.
  intros p gamma H. induction H; simpl.
  - apply derive_node. apply sub_zero.
  - eapply derive_app.
    + apply derive_node. apply sub_leaf_fun.
    + auto.
  - eapply derive_app.
    + eapply derive_app.
      * apply derive_node.
        refine (sub_trans _ _ _ (sub_leaf_fun (program_type M)) _).
        apply sub_funty; [apply sub_zero | apply sub_stem_fun].
      * auto.
    + auto.
Qed.

Theorem programs_have_principal_types:
  forall p, program p ->
            forall gamma ty, derive gamma p ty -> subtype (program_type p) ty.
Proof.
  intros p H. induction H; intros gamma ty D; simpl.
  - inversion D; subst. auto.
  - inversion D; subst.
    match goal with
    | [ D1 : derive _ Node _, D2 : derive _ M _ |- _ ] =>
      pose proof (derive_node_inv _ _ D1) as L; pose proof (IHprogram _ _ D2) as I
    end.
    eapply sub_trans; [apply sub_stem; exact I|]. apply inv_leaf. exact L.
  - inversion D; subst.
    match goal with
    | [ D0 : derive _ (App Node M) _ |- _ ] => inversion D0; subst
    end.
    match goal with
    | [ D1 : derive _ Node _, D2 : derive _ M _, D3 : derive _ N _ |- _ ] =>
      pose proof (derive_node_inv _ _ D1) as L;
      pose proof (IHprogram1 _ _ D2) as I1; pose proof (IHprogram2 _ _ D3) as I2
    end.
    pose proof (inv_leaf _ _ L) as L2.
    pose proof (inv_stem (program_type M) _ _ (program_pure M H) 
                  (sub_trans _ _ _ (sub_stem _ _ I1) L2)) as L3.
    eapply sub_trans; [|exact L3]. apply sub_fork; [apply sub_zero | exact I2].
Qed.
