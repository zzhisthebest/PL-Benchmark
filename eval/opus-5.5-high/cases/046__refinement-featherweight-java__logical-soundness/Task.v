Require Import Definitions.Syntax Definitions.Semantics Definitions.Typing
  Definitions.CTSanity Definitions.SubDenotation.
Require Import Definitions.FJTyping Definitions.Names.
From Stdlib Require Import List Arith Lia ZArith Bool ListSet Wf_nat.
Require Import RFJ.Utils.Referable.

(* ---------- Induction principle for expressions ---------- *)
Section ExprInd.
Variable P : expr -> Prop.
Hypothesis HBc : forall b, P (Bc b).
Hypothesis HIc : forall n, P (Ic n).
Hypothesis HBV : forall i, P (BV i).
Hypothesis HFV : forall x, P (FV x).
Hypothesis HUn : forall o e, P e -> P (ExpUnOp o e).
Hypothesis HBin : forall o e1 e2, P e1 -> P e2 -> P (ExpBinOp o e1 e2).
Hypothesis HFld : forall e f, P e -> P (ExpFieldAccess e f).
Hypothesis HInv : forall e1 m e2, P e1 -> P e2 -> P (ExpMethodInvoc e1 m e2).
Hypothesis HNew : forall c es, Forall P es -> P (ExpNew c es).
Hypothesis HLet : forall e1 e2, P e1 -> P e2 -> P (ExpLet e1 e2).
Fixpoint expr_ind' (e : expr) : P e :=
  match e with
  | Bc b => HBc b
  | Ic n => HIc n
  | BV i => HBV i
  | FV x => HFV x
  | ExpUnOp o e1 => HUn o e1 (expr_ind' e1)
  | ExpBinOp o e1 e2 => HBin o e1 e2 (expr_ind' e1) (expr_ind' e2)
  | ExpFieldAccess e1 f => HFld e1 f (expr_ind' e1)
  | ExpMethodInvoc e1 m e2 => HInv e1 m e2 (expr_ind' e1) (expr_ind' e2)
  | ExpNew c es => HNew c es ((fix F (l : list expr) : Forall P l :=
                              match l with
                              | nil => Forall_nil _
                              | x :: l' => Forall_cons x (expr_ind' x) (F l')
                              end) es)
  | ExpLet e1 e2 => HLet e1 e2 (expr_ind' e1) (expr_ind' e2)
  end.
End ExprInd.

Ltac simpl_nonnew := lazymatch goal with | H : Forall _ _ |- _ => idtac | _ => simpl in * end.

(* ---------- ExpNew unfolding lemmas ---------- *)
Lemma subBV_new : forall j u c es, subBV_at j u (ExpNew c es) = ExpNew c (map (subBV_at j u) es).
Proof. intros. simpl. f_equal; try (induction es as [|a es IH]; simpl; [reflexivity| rewrite IH; reflexivity]). Qed.
Lemma subFV_new : forall x u c es, subFV x u (ExpNew c es) = ExpNew c (map (subFV x u) es).
Proof. intros. simpl. f_equal; try (induction es as [|a es IH]; simpl; [reflexivity| rewrite IH; reflexivity]). Qed.
Lemma open_new : forall j y c es, open_at j y (ExpNew c es) = ExpNew c (map (open_at j y) es).
Proof. intros. simpl. f_equal; try (induction es as [|a es IH]; simpl; [reflexivity| rewrite IH; reflexivity]). Qed.
Lemma isLC_new : forall k c es, isLC_at k (ExpNew c es) <-> Forall (isLC_at k) es.
Proof.
  intros. simpl. induction es as [|a es IH]; simpl.
  - split; auto.
  - destruct IH as [IH1 IH2]. split.
    + intros [H1 H2]. constructor; [auto| apply IH1; auto].
    + intros H. inversion H; subst. split; [auto| apply IH2; auto].
Qed.
Lemma isValue_new : forall c es, isValue (ExpNew c es) <-> Forall isValue es.
Proof.
  intros. simpl. induction es as [|a es IH]; simpl.
  - split; auto.
  - destruct IH as [IH1 IH2]. split.
    + intros [H1 H2]. constructor; [auto| apply IH1; auto].
    + intros H. inversion H; subst. split; [auto| apply IH2; auto].
Qed.
Lemma fv_new : forall x c es, Elem x (fv (ExpNew c es)) <-> Exists (fun e => Elem x (fv e)) es.
Proof.
  intros. simpl. induction es as [|a es IH]; simpl.
  - split; [intros H; inversion H| intros H; inversion H].
  - destruct IH as [IH1 IH2]. unfold union, Elem in *. rewrite set_union_iff. split.
    + intros [H|H]; [left; auto| right; auto].
    + intros H. inversion H; subst; [left; auto| right; apply IH2; auto].
Qed.

Lemma Forall_map_id : forall (f : expr -> expr) l, Forall (fun e => f e = e) l -> map f l = l.
Proof. intros f l H. induction H; simpl; auto. rewrite H, IHForall; auto. Qed.
Lemma Forall_map_eq : forall (f g : expr -> expr) l, Forall (fun e => f e = g e) l -> map f l = map g l.
Proof. intros f g l H. induction H; simpl; auto. rewrite H, IHForall; auto. Qed.

(* ---------- values ---------- *)
Lemma value_props : forall v, isValue v ->
  (forall k, isLC_at k v) /\ (forall x u, subFV x u v = v) /\ (forall j u, subBV_at j u v = v)
  /\ (forall x, ~ Elem x (fv v)) /\ (forall j y, open_at j y v = v).
Proof.
  induction v using expr_ind'; intros Hv; try (simpl in Hv; contradiction);
    try (simpl; repeat split; intros; auto; fail).
  - apply isValue_new in Hv. rewrite Forall_forall in H, Hv.
    repeat split; intros.
    + apply isLC_new. rewrite Forall_forall. intros e He. apply (H e He (Hv e He)).
    + rewrite subFV_new. f_equal. apply Forall_map_id. rewrite Forall_forall.
      intros e He. apply (H e He (Hv e He)).
    + rewrite subBV_new. f_equal. apply Forall_map_id. rewrite Forall_forall.
      intros e He. apply (H e He (Hv e He)).
    + rewrite fv_new. intros Hx. apply Exists_exists in Hx. destruct Hx as [e [He Hx]].
      apply (H e He (Hv e He)) in Hx; auto.
    + rewrite open_new. f_equal. apply Forall_map_id. rewrite Forall_forall.
      intros e He. apply (H e He (Hv e He)).
Qed.

Lemma value_lc : forall v k, isValue v -> isLC_at k v.
Proof. intros. apply value_props; auto. Qed.
Lemma value_subFV : forall v x u, isValue v -> subFV x u v = v.
Proof. intros. apply value_props; auto. Qed.
Lemma value_subBV : forall v j u, isValue v -> subBV_at j u v = v.
Proof. intros. apply value_props; auto. Qed.
Lemma value_fv : forall v x, isValue v -> ~ Elem x (fv v).
Proof. intros. apply value_props; auto. Qed.
Lemma value_open : forall v j y, isValue v -> open_at j y v = v.
Proof. intros. apply value_props; auto. Qed.

(* ---------- LC lemmas ---------- *)
Ltac newcase := lazymatch goal with | H : Forall _ _ |- _ => idtac | _ => fail end.

Lemma lc_mono : forall e k k', isLC_at k e -> k <= k' -> isLC_at k' e.
Proof.
  induction e using expr_ind'; intros k k' H1 H2; simpl_nonnew; auto; try lia;
    try (destruct H1; split; eauto; fail); eauto.
  - apply isLC_new in H1. apply isLC_new. rewrite Forall_forall in *. intros e He. eapply H; eauto.
  - destruct H1; split; eauto. eapply IHe2; eauto. lia.
Qed.

Lemma subBV_lc : forall e k j u, isLC_at k e -> k <= j -> subBV_at j u e = e.
Proof.
  induction e using expr_ind'; intros k j u H1 H2; simpl_nonnew; auto;
    try (destruct H1; f_equal; eauto; fail); try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec j i); auto. lia.
  - rewrite subBV_new. f_equal. apply Forall_map_id.
    apply isLC_new in H1. rewrite Forall_forall in *. intros e He. eapply H; eauto.
  - destruct H1; f_equal; eauto. eapply IHe2; eauto. lia.
Qed.

Lemma open_lc : forall e k j y, isLC_at k e -> k <= j -> open_at j y e = e.
Proof.
  induction e using expr_ind'; intros k j y H1 H2; simpl_nonnew; auto;
    try (destruct H1; f_equal; eauto; fail); try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec j i); auto. lia.
  - rewrite open_new. f_equal. apply Forall_map_id.
    apply isLC_new in H1. rewrite Forall_forall in *. intros e He. eapply H; eauto.
  - destruct H1; f_equal; eauto. eapply IHe2; eauto. lia.
Qed.

Lemma lc_subBV : forall e k u, isLC_at (S k) e -> isLC_at 0 u -> isLC_at k (subBV_at k u e).
Proof.
  induction e using expr_ind'; intros k u H1 H2; simpl_nonnew; auto;
    try (destruct H1; split; eauto; fail).
  - destruct (Nat.eqb_spec k i). eapply lc_mono; eauto; lia. simpl; lia.
  - rewrite subBV_new. apply isLC_new. apply isLC_new in H1.
    rewrite Forall_forall in *. intros e He. apply in_map_iff in He.
    destruct He as [e' [He1 He2]]. subst. eauto.
Qed.

Lemma lc_open : forall e k j y, isLC_at k (open_at j y e) -> isLC_at (max k (S j)) e.
Proof.
  induction e using expr_ind'; intros k j y H1; simpl_nonnew; auto;
    try (destruct H1; split; eauto; fail); try (eauto; fail).
  - destruct (Nat.eqb_spec j i); simpl in H1; lia.
  - rewrite open_new in H1. apply isLC_new in H1. apply isLC_new.
    rewrite Forall_forall in *. intros e He. eapply H; eauto. apply H1.
    apply in_map; auto.
  - destruct H1; split; eauto. apply IHe2 in H0.
    replace (max (k+1) (S (j+1))) with (max k (S j) + 1) in H0 by lia. auto.
Qed.

Lemma lc_subFV : forall e k x w, isLC_at k e -> isLC_at 0 w -> isLC_at k (subFV x w e).
Proof.
  induction e using expr_ind'; intros k x0 w H1 H2; simpl_nonnew; auto;
    try (destruct H1; split; eauto; fail).
  - destruct (Nat.eqb_spec x0 x); simpl; auto. eapply lc_mono; eauto; lia.
  - rewrite subFV_new. apply isLC_new. apply isLC_new in H1.
    rewrite Forall_forall in *. intros e He. apply in_map_iff in He.
    destruct He as [e' [He1 He2]]. subst. eauto.
Qed.
(* ---------- substitution lemmas ---------- *)
Lemma subFV_notin : forall e x u, ~ Elem x (fv e) -> subFV x u e = e.
Proof.
  induction e using expr_ind'; intros x0 u H1; simpl_nonnew; auto;
    try (unfold union, Elem in *; rewrite set_union_iff in H1; f_equal; eauto; fail);
    try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec x0 x); auto. subst. exfalso; apply H1. simpl. auto.
  - rewrite subFV_new. f_equal. apply Forall_map_id.
    rewrite fv_new in H1. rewrite Forall_forall in *. intros e He. apply H; auto.
    intros Hc. apply H1. apply Exists_exists. eauto.
Qed.

Lemma subFV_open : forall e x u j, ~ Elem x (fv e) -> subFV x u (open_at j x e) = subBV_at j u e.
Proof.
  induction e using expr_ind'; intros x0 u j H1; simpl_nonnew; auto;
    try (unfold union, Elem in *; rewrite set_union_iff in H1; f_equal; eauto; fail);
    try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec j i); simpl; auto. rewrite Nat.eqb_refl; auto.
  - destruct (Nat.eqb_spec x0 x); auto. subst. exfalso; apply H1. simpl. auto.
  - rewrite open_new, subFV_new, subBV_new, map_map. f_equal.
    apply Forall_map_eq.
    rewrite fv_new in H1. rewrite Forall_forall in *. intros e He. apply H; auto.
    intros Hc. apply H1. apply Exists_exists. eauto.
Qed.

Lemma subFV_subBV : forall e x w j u, isLC_at 0 w ->
  subFV x w (subBV_at j u e) = subBV_at j (subFV x w u) (subFV x w e).
Proof.
  induction e using expr_ind'; intros x0 w j u Hw; simpl_nonnew; auto;
    try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec j i); simpl; auto.
  - destruct (Nat.eqb_spec x0 x); simpl; auto. symmetry. eapply subBV_lc; eauto. lia.
  - rewrite subBV_new, !subFV_new, subBV_new, !map_map. f_equal.
    apply Forall_map_eq. rewrite Forall_forall in *. intros e He. apply H; auto.
Qed.

Lemma subFV_open_comm : forall e x u j y, x <> y -> isLC_at 0 u ->
  subFV x u (open_at j y e) = open_at j y (subFV x u e).
Proof.
  induction e using expr_ind'; intros x0 u j y Hxy Hu; simpl_nonnew; auto;
    try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec j i); simpl; auto. destruct (Nat.eqb_spec x0 y); auto. congruence.
  - destruct (Nat.eqb_spec x0 x); simpl; auto. symmetry. eapply open_lc; eauto. lia.
  - rewrite open_new, !subFV_new, open_new, !map_map. f_equal.
    apply Forall_map_eq. rewrite Forall_forall in *. intros e He. apply H; auto.
Qed.

Lemma subBV_comm : forall e j k u w, j <> k -> isLC_at 0 u -> isLC_at 0 w ->
  subBV_at j u (subBV_at k w e) = subBV_at k w (subBV_at j u e).
Proof.
  induction e using expr_ind'; intros j k u w Hjk Hu Hw; simpl_nonnew; auto;
    try (f_equal; eauto; fail).
  - destruct (Nat.eqb_spec k i) as [E1|E1]; destruct (Nat.eqb_spec j i) as [E2|E2]; try lia; simpl;
      repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end;
      try (eapply subBV_lc; eauto; lia); try (symmetry; eapply subBV_lc; eauto; lia); auto.
  - rewrite !subBV_new, !map_map. f_equal.
    apply Forall_map_eq. rewrite Forall_forall in *. intros e He. apply H; auto.
  - f_equal; auto. apply IHe2; auto. lia.
Qed.

Lemma fv_open : forall e x j y, Elem x (fv (open_at j y e)) -> x = y \/ Elem x (fv e).
Proof.
  induction e using expr_ind'; intros x0 j y H1; simpl_nonnew; try contradiction;
    try (unfold union, Elem in *; rewrite set_union_iff in *; destruct H1 as [H1|H1];
         [apply IHe1 in H1 | apply IHe2 in H1]; tauto); eauto.
  - destruct (Nat.eqb_spec j i); simpl in H1; unfold singleton, Elem in *; simpl in H1; intuition.
  - rewrite open_new in H1. rewrite fv_new in *. apply Exists_exists in H1.
    destruct H1 as [e' [He' Hx]]. apply in_map_iff in He'. destruct He' as [e [He1 He2]]. subst.
    rewrite Forall_forall in H. apply H in Hx; auto. destruct Hx; auto. right.
    apply Exists_exists; eauto.
Qed.

Lemma fv_open_inv : forall e x j y, Elem x (fv e) -> Elem x (fv (open_at j y e)).
Proof.
  induction e using expr_ind'; intros x0 j y H1; simpl_nonnew; try contradiction;
    try (unfold union, Elem in *; rewrite set_union_iff in *; destruct H1 as [H1|H1];
         [left; eapply IHe1; eauto | right; eapply IHe2; eauto]; fail); eauto.
  rewrite open_new. rewrite fv_new in *. apply Exists_exists in H1.
  destruct H1 as [e [He Hx]]. apply Exists_exists. exists (open_at j y e). split.
  apply in_map; auto. rewrite Forall_forall in H. eauto.
Qed.

Lemma fv_subBV : forall e x j u, Elem x (fv (subBV_at j u e)) -> Elem x (fv e) \/ Elem x (fv u).
Proof.
  induction e using expr_ind'; intros x0 j u H1; simpl_nonnew; try contradiction;
    try (unfold union, Elem in *; rewrite set_union_iff in *; destruct H1 as [H1|H1];
         [apply IHe1 in H1 | apply IHe2 in H1]; tauto); eauto.
  - destruct (Nat.eqb_spec j i); auto.
  - rewrite subBV_new in H1. rewrite fv_new in *. apply Exists_exists in H1.
    destruct H1 as [e' [He' Hx]]. apply in_map_iff in He'. destruct He' as [e [He1 He2]]. subst.
    rewrite Forall_forall in H. apply H in Hx; auto. destruct Hx; auto. left.
    apply Exists_exists; eauto.
Qed.

(* ---------- predicate-level lemmas ---------- *)
Lemma fvP_cons : forall x p ps, Elem x (fvP (PCons p ps)) <-> Elem x (fv p) \/ Elem x (fvP ps).
Proof. intros. simpl. unfold union, Elem. apply set_union_iff. Qed.

Lemma psubFV_notin : forall ps x u, ~ Elem x (fvP ps) -> psubFV x u ps = ps.
Proof.
  induction ps; intros x u H; simpl; auto. rewrite fvP_cons in H.
  rewrite subFV_notin, IHps; auto.
Qed.

Lemma psubFV_open : forall ps x u j, ~ Elem x (fvP ps) -> psubFV x u (openP_at j x ps) = psubBV_at j u ps.
Proof.
  induction ps; intros x u j H; simpl; auto. rewrite fvP_cons in H.
  rewrite subFV_open, IHps; auto.
Qed.

Lemma psubFV_psubBV : forall ps x w j u, isLC_at 0 w ->
  psubFV x w (psubBV_at j u ps) = psubBV_at j (subFV x w u) (psubFV x w ps).
Proof. induction ps; intros; simpl; auto. rewrite subFV_subBV, IHps; auto. Qed.

Lemma psubFV_open_comm : forall ps x u j y, x <> y -> isLC_at 0 u ->
  psubFV x u (openP_at j y ps) = openP_at j y (psubFV x u ps).
Proof. induction ps; intros; simpl; auto. rewrite subFV_open_comm, IHps; auto. Qed.

Lemma fvP_open : forall ps x j y, Elem x (fvP (openP_at j y ps)) -> x = y \/ Elem x (fvP ps).
Proof.
  induction ps; intros x j y H; simpl in *; auto.
  unfold union, Elem in *. rewrite set_union_iff in *. destruct H as [H|H].
  apply fv_open in H; tauto. apply IHps in H; tauto.
Qed.

Lemma fvP_subBV : forall ps x j u, Elem x (fvP (psubBV_at j u ps)) -> Elem x (fvP ps) \/ Elem x (fv u).
Proof.
  induction ps; intros x j u H; simpl in *; auto.
  unfold union, Elem in *. rewrite set_union_iff in *. destruct H as [H|H].
  apply fv_subBV in H; tauto. apply IHps in H; tauto.
Qed.

Lemma openP_lc : forall ps k j y, isLCP_at k ps -> k <= j -> openP_at j y ps = ps.
Proof.
  induction ps; intros k j y H1 H2; simpl in *; auto. destruct H1.
  erewrite open_lc, IHps; eauto.
Qed.

Lemma subFV2_open2 : forall e y y' v1 v2 j, y <> y' -> ~ Elem y (fv e) -> ~ Elem y' (fv e) ->
  isValue v1 -> isValue v2 ->
  subFV y v1 (subFV y' v2 (open_at (S j) y (open_at j y' e))) = subBV_at (S j) v1 (subBV_at j v2 e).
Proof.
  intros. rewrite (subFV_open_comm _ y' v2 (S j) y); [| congruence | apply value_lc; auto].
  rewrite (subFV_open e y' v2 j) by auto. rewrite subFV_open; auto.
  intros Hc. apply fv_subBV in Hc. destruct Hc; auto. eapply value_fv; eauto.
Qed.

Lemma psubFV2_open2 : forall ps y y' v1 v2 j, y <> y' -> ~ Elem y (fvP ps) -> ~ Elem y' (fvP ps) ->
  isValue v1 -> isValue v2 ->
  psubFV y v1 (psubFV y' v2 (openP_at (S j) y (openP_at j y' ps))) = psubBV_at (S j) v1 (psubBV_at j v2 ps).
Proof.
  induction ps; intros; simpl; auto. rewrite !fvP_cons in *.
  rewrite subFV2_open2, IHps; auto.
Qed.

(* ---------- closing substitutions ---------- *)
Fixpoint ValSub (th : csub) : Prop :=
  match th with
  | CEmpty => True
  | CCons x v th' => isValue v /\ ValSub th'
  end.

Lemma csubst_bc : forall th b, csubst th (Bc b) = Bc b.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_ic : forall th n, csubst th (Ic n) = Ic n.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_bv : forall th i, csubst th (BV i) = BV i.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_un : forall th o e, csubst th (ExpUnOp o e) = ExpUnOp o (csubst th e).
Proof. induction th; simpl; auto. Qed.
Lemma csubst_bin : forall th o e1 e2, csubst th (ExpBinOp o e1 e2) = ExpBinOp o (csubst th e1) (csubst th e2).
Proof. induction th; simpl; auto. Qed.
Lemma csubst_fld : forall th e f, csubst th (ExpFieldAccess e f) = ExpFieldAccess (csubst th e) f.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_inv : forall th e1 m e2, csubst th (ExpMethodInvoc e1 m e2) = ExpMethodInvoc (csubst th e1) m (csubst th e2).
Proof. induction th; simpl; auto. Qed.
Lemma csubst_let : forall th e1 e2, csubst th (ExpLet e1 e2) = ExpLet (csubst th e1) (csubst th e2).
Proof. induction th; simpl; auto. Qed.
Lemma csubst_new : forall th c es, csubst th (ExpNew c es) = ExpNew c (map (csubst th) es).
Proof.
  induction th as [|x vx th IH]; intros; [simpl; rewrite map_id; auto|].
  change (csubst (CCons x vx th) (ExpNew c es)) with (csubst th (subFV x vx (ExpNew c es))).
  rewrite subFV_new, IH, map_map. auto.
Qed.
Lemma cpsubst_nil : forall th, cpsubst th PEmpty = PEmpty.
Proof. induction th; simpl; auto. Qed.
Lemma cpsubst_cons : forall th p ps, cpsubst th (PCons p ps) = PCons (csubst th p) (cpsubst th ps).
Proof. induction th; simpl; auto. Qed.
Lemma ctsubst_refn : forall th b ps, ctsubst th (TRefn b ps) = TRefn b (cpsubst th ps).
Proof. induction th; simpl; auto. Qed.

Lemma csubst_value : forall th v, isValue v -> csubst th v = v.
Proof. induction th; intros; simpl; auto. rewrite value_subFV; auto. Qed.

Lemma csubst_subBV : forall th j u e, ValSub th ->
  csubst th (subBV_at j u e) = subBV_at j (csubst th u) (csubst th e).
Proof.
  induction th; intros j u e H; simpl in *; auto. destruct H.
  rewrite subFV_subBV by (apply value_lc; auto). auto.
Qed.

Lemma cpsubst_psubBV : forall th j u ps, ValSub th ->
  cpsubst th (psubBV_at j u ps) = psubBV_at j (csubst th u) (cpsubst th ps).
Proof.
  induction th; intros j u ps H; simpl in *; auto. destruct H.
  rewrite psubFV_psubBV by (apply value_lc; auto). auto.
Qed.

Lemma csubst_lc : forall th k e, ValSub th -> isLC_at k e -> isLC_at k (csubst th e).
Proof.
  induction th; intros k e H1 H2; simpl in *; auto. destruct H1.
  apply IHth; auto. apply lc_subFV; auto. apply value_lc; auto.
Qed.

Lemma cpsubst_closed : forall th ps, (forall x, ~ Elem x (fvP ps)) -> cpsubst th ps = ps.
Proof. induction th; intros; simpl; auto. rewrite psubFV_notin; auto. Qed.

Lemma ctsubst_closed : forall th t, (forall x, ~ Elem x (free t)) -> ctsubst th t = t.
Proof. intros th [b ps] H. rewrite ctsubst_refn, cpsubst_closed; auto. Qed.

Lemma free_empty : forall t, free t = empty -> forall x, ~ Elem x (free t).
Proof. intros t H x. rewrite H. intros Hc; inversion Hc. Qed.

(* ---------- fresh names ---------- *)
Definition fresh (l : list nat) : nat := S (fold_right max 0 l).
Lemma fresh_notin : forall l, ~ In (fresh l) l.
Proof.
  assert (forall l x, In x l -> x <= fold_right max 0 l).
  { induction l; simpl; intros x H; [contradiction|]. destruct H; subst; [lia|].
    apply IHl in H. lia. }
  intros l Hc. apply H in Hc. unfold fresh in Hc. lia.
Qed.

(* ---------- class table facts ---------- *)
Lemma find_spec : forall {A} {R : Referable A} k (l : list A) x, find k l = Some x -> ref x = k /\ In x l.
Proof.
  intros A R k l x. induction l as [|a l IH]; simpl; intros H; [discriminate|].
  destruct (Nat.eqb_spec k (ref a)).
  - inversion H; subst. auto.
  - apply IH in H. destruct H; auto.
Qed.

Definition cd_parent (d : RefClassDecl) := match d with RefCDecl _ D _ _ _ _ _ _ => D end.
Definition cd_is (d : RefClassDecl) := match d with RefCDecl _ _ Is _ _ _ _ _ => Is end.
Definition cd_fs (d : RefClassDecl) := match d with RefCDecl _ _ _ Fs _ _ _ _ => Fs end.
Definition cd_ms (d : RefClassDecl) := match d with RefCDecl _ _ _ _ _ _ Ms _ => Ms end.
Definition id_ms (d : RefInterfaceDecl) := match d with RefIDecl _ Ms _ => Ms end.

Ltac find_eq :=
  repeat match goal with
  | H1 : find ?C RefCT = Some ?d1, H2 : find ?C RefCT = Some ?d2 |- _ =>
      let E := fresh "E" in
      assert (E : d1 = d2) by congruence; clear H2;
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in let E4 := fresh "E" in
      pose proof (f_equal cd_parent E) as E1; pose proof (f_equal cd_ms E) as E2;
      pose proof (f_equal cd_fs E) as E3; pose proof (f_equal cd_is E) as E4;
      simpl in E1, E2, E3, E4; subst; clear E
  | H1 : find ?C RefIT = Some ?d1, H2 : find ?C RefIT = Some ?d2 |- _ =>
      let E := fresh "E" in
      assert (E : d1 = d2) by congruence; clear H2;
      let E1 := fresh "E" in
      pose proof (f_equal id_ms E) as E1; simpl in E1; subst; clear E
  end.

Lemma CType_OK_props : forall d, CType_OK d ->
  match d with RefCDecl C D Is Fs _ K Ms _ =>
    Forall (MType_OK C) Ms /\ Forall (FType_OK C) Fs /\
    (forall i I, nth_error Is i = Some I -> Class_implemented C I) end.
Proof. destruct 1. auto. Qed.

Lemma cok' : forall C D Is Fs nd K Ms ndm, find C RefCT = Some (RefCDecl C D Is Fs nd K Ms ndm) ->
    Forall (MType_OK C) Ms /\ Forall (FType_OK C) Fs /\
    (forall i I, nth_error Is i = Some I -> Class_implemented C I).
Proof. intros. apply cok in H. apply CType_OK_props in H. auto. Qed.

Lemma MType_OK_inv : forall C rt m ps t e, MType_OK C (MDefn (MDecl rt m ps t) e) ->
  (exists D Is Fs nd K Ms ndm, find C RefCT = Some (RefCDecl C D Is Fs nd K Ms ndm) /\ override m C D ps t rt) /\
  WFtype Empty (TRefn (TNom (TClass C)) ps) /\
  (forall y y', y <> y' -> Hastype (Cons y' (openT_at 0 y t) (Cons y (TRefn (TNom (TClass C)) ps) Empty))
                     (open_at 1 y (open_at 0 y' e)) (openT_at 1 y (openT_at 0 y' rt))) /\
  fv e = empty /\ free t = empty /\ free rt = empty.
Proof.
  intros. inversion H; subst. split; [|split; [|split]]; auto.
  do 7 eexists. split; eauto.
Qed.

Lemma MType_OK_I_inv : forall I rt m ps t, MType_OK_I I (MDecl rt m ps t) ->
  WFtype Empty (TRefn (TNom (TInterface I)) ps) /\ free t = empty /\ free rt = empty.
Proof. intros. inversion H; subst. auto. Qed.

Lemma IType_OK_props : forall d, IType_OK d -> match d with RefIDecl Ii Ms _ => Forall (MType_OK_I Ii) Ms end.
Proof. destruct 1. auto. Qed.

Lemma Class_implemented_inv : forall C I, Class_implemented C I ->
  exists iMs nd, find I RefIT = Some (RefIDecl I iMs nd) /\
   (forall im irt ips it, find im iMs = Some (MDecl irt im ips it) -> implement C im irt ips it).
Proof. destruct 1. eauto. Qed.

(* ---------- typing implies local closure ---------- *)
Lemma typing_lc : forall g e t, Hastype g e t -> isLC e.
Proof.
  induction 1; unfold isLC in *; simpl; auto.
  - apply (proj2 (isLC_new 0 C es)). exact H1.
  - split; auto. pose proof (H2 (fresh nms) (fresh_notin nms)) as H3.
    unfold unbind in H3.
    apply lc_open in H3. simpl in H3. auto.
Qed.

(* ---------- method bodies & fields ---------- *)
Lemma mbody_lc : forall m C e, m_body m C e -> isLC_at 2 e.
Proof.
  induction 1; auto.
  apply cok' in H. destruct H as [HM _]. destruct (find_spec _ _ _ H0) as [_ Hin].
  rewrite Forall_forall in HM. apply HM in Hin. apply MType_OK_inv in Hin.
  destruct Hin as [_ [_ [Ht _]]]. specialize (Ht 0 1 ltac:(lia)).
  apply typing_lc in Ht. unfold isLC in Ht. apply lc_open in Ht. simpl in Ht.
  apply lc_open in Ht. simpl in Ht. auto.
Qed.

Lemma mbody_fun : forall m C e1, m_body m C e1 -> forall e2, m_body m C e2 -> e1 = e2.
Proof.
  induction 1; intros e2 H2; inversion H2; subst; find_eq; try congruence.
  apply IHm_body; auto.
Qed.

Lemma Reffields_fun : forall C Fs1, Reffields C Fs1 -> forall Fs2, Reffields C Fs2 -> Fs1 = Fs2.
Proof.
  induction 1; intros Fs2 H2; inversion H2; subst; auto;
    try (match goal with H : find Object RefCT = _ |- _ => rewrite obj_notin_dom in H end; discriminate).
  find_eq. f_equal. apply IHReffields; auto.
Qed.

Lemma Reffields_nodup : forall C Fs, Reffields C Fs -> NoDup (refs Fs).
Proof. induction 1; auto. constructor. Qed.

Lemma nodup_ref_idx : forall (Fs : list RefFieldDecl) i j fi fj, NoDup (refs Fs) ->
  nth_error Fs i = Some fi -> nth_error Fs j = Some fj -> ref fi = ref fj -> i = j.
Proof.
  intros. unfold refs in H. rewrite NoDup_nth_error in H. apply H.
  - rewrite length_map. apply nth_error_Some. congruence.
  - rewrite !nth_error_map, H0, H1. unfold option_map. rewrite H2. reflexivity.
Qed.

(* ---------- delta functions ---------- *)
Definition bdelta_fun (c : BinOp) (v1 v2 : expr) : expr :=
  match c with
  | And => match v1, v2 with Bc a, Bc b => Bc (andb a b) | _, _ => Bc false end
  | Or => match v1, v2 with Bc a, Bc b => Bc (orb a b) | _, _ => Bc false end
  | Eq => Bc (veq v1 v2)
  end.
Lemma bdelta_eq : forall c v1 v2 pf, bdelta c v1 v2 pf = bdelta_fun c v1 v2.
Proof. destruct pf; reflexivity. Qed.
Lemma udelta_eq : forall c w pf, udelta c w pf = match w with Bc b => Bc (negb b) | _ => Bc false end.
Proof. destruct pf; destruct b; reflexivity. Qed.
Lemma udelta_bc : forall c w pf, exists b, udelta c w pf = Bc b.
Proof. destruct pf; destruct b; eexists; reflexivity. Qed.
Lemma bdelta_bc : forall c v1 v2 pf, exists b, bdelta c v1 v2 pf = Bc b.
Proof. destruct pf; eexists; reflexivity. Qed.

(* ---------- values do not step ---------- *)
Lemma value_nostep : forall v, isValue v -> forall e, Step v e -> False.
Proof.
  induction v using expr_ind'; intros Hv e Hs; try (simpl in Hv; contradiction);
    try (inversion Hs; fail).
  apply isValue_new in Hv. inversion Hs; subst.
  rewrite Forall_forall in H, Hv.
  match goal with Hn : nth_error es _ = Some ?ei, Hs : Step ?ei _ |- _ =>
    apply nth_error_In in Hn; eapply (H ei); eauto end.
Qed.

Ltac nostep :=
  match goal with
  | H : Step ?v _, Hv : isValue ?v |- _ => exfalso; eapply (value_nostep v Hv); eauto
  end.

(* ---------- list update ---------- *)
Fixpoint upd (l : list expr) (i : nat) (x : expr) : list expr :=
  match l with
  | nil => nil
  | h :: t => match i with 0 => x :: t | S i' => h :: upd t i' x end
  end.
Lemma upd_length : forall l i x, length (upd l i x) = length l.
Proof. induction l; destruct i; simpl; auto. Qed.
Lemma upd_same : forall l i x, i < length l -> nth_error (upd l i x) i = Some x.
Proof. induction l; destruct i; simpl; intros; auto; try lia. apply IHl. lia. Qed.
Lemma upd_other : forall l i x j, j <> i -> nth_error (upd l i x) j = nth_error l j.
Proof. induction l; destruct i; destruct j; simpl; intros; auto; try lia. Qed.

Lemma nth_lt : forall (l : list expr) i x, nth_error l i = Some x -> i < length l.
Proof. intros. apply nth_error_Some. congruence. Qed.

(* ---------- diamond property ---------- *)
Lemma new_diamond : forall C es es1 es2 i j ei ei' ej ej',
  nth_error es i = Some ei -> nth_error es1 i = Some ei' ->
  (forall k, k <> i -> nth_error es k = nth_error es1 k) -> length es = length es1 ->
  nth_error es j = Some ej -> nth_error es2 j = Some ej' ->
  (forall k, k <> j -> nth_error es k = nth_error es2 k) -> length es = length es2 ->
  Step ei ei' -> Step ej ej' ->
  (forall e2, Step ei e2 -> ei' = e2 \/ exists e3, Step ei' e3 /\ Step e2 e3) ->
  ExpNew C es1 = ExpNew C es2 \/ exists e3, Step (ExpNew C es1) e3 /\ Step (ExpNew C es2) e3.
Proof.
  intros C es es1 es2 i j ei ei' ej ej' Hi1 Hi2 Hi3 Hi4 Hj1 Hj2 Hj3 Hj4 Si Sj IH.
  destruct (Nat.eq_dec i j) as [E|E].
  - subst j. rewrite Hi1 in Hj1. inversion Hj1; subst ej. clear Hj1.
    destruct (IH ej' Sj) as [E2|[e3 [S1 S2]]].
    + subst. left. f_equal. apply nth_error_ext. intros k.
      destruct (Nat.eq_dec k i). subst; congruence. rewrite <- Hi3, <- Hj3; auto.
    + right. exists (ExpNew C (upd es i e3)). split.
      * eapply (RefRC_New_Arg C e3 es1 (upd es i e3) ei' i); eauto.
        apply upd_same. eapply nth_lt; eauto.
        intros k Hk. rewrite upd_other, <- Hi3; auto. rewrite upd_length; auto.
      * eapply (RefRC_New_Arg C e3 es2 (upd es i e3) ej' i); eauto.
        apply upd_same. eapply nth_lt; eauto.
        intros k Hk. rewrite upd_other, <- Hj3; auto. rewrite upd_length; auto.
  - right. exists (ExpNew C (upd es2 i ei')). split.
    + eapply (RefRC_New_Arg C ej' es1 (upd es2 i ei') ej j); eauto.
      * rewrite <- Hi3; auto.
      * rewrite upd_other; auto.
      * intros k Hk. destruct (Nat.eq_dec k i).
        -- subst k. rewrite Hi2, upd_same; auto. rewrite <- Hj4. eapply nth_lt; eauto.
        -- rewrite upd_other, <- Hi3, Hj3; auto.
      * rewrite upd_length; congruence.
    + eapply (RefRC_New_Arg C ei' es2 (upd es2 i ei') ei i); eauto.
      * rewrite <- Hj3; auto.
      * apply upd_same. rewrite <- Hj4. eapply nth_lt; eauto.
      * intros k Hk. rewrite upd_other; auto.
      * rewrite upd_length; auto.
Qed.

Ltac dia_ih ctor :=
  match goal with IH : forall x, Step ?a x -> _, H : Step ?a ?b |- _ =>
    let E := fresh "E" in let e3 := fresh "e3" in let S1 := fresh "S1" in let S2 := fresh "S2" in
    destruct (IH _ H) as [E|[e3 [S1 S2]]];
    [left; congruence | right; eexists; split; eapply ctor; eauto] end.

Lemma diamond : forall e e1, Step e e1 -> forall e2, Step e e2 ->
  e1 = e2 \/ exists e3, Step e1 e3 /\ Step e2 e3.
Proof.
  induction 1; intros ee HH; inversion HH; subst; try nostep;
    repeat match goal with c : UnOp |- _ => destruct c end.
  all: try (left; rewrite !udelta_eq; auto; fail).
  all: try (left; rewrite !bdelta_eq; auto; fail).
  all: try (dia_ih EUnOp1; fail).
  all: try (dia_ih EBinOp1; fail).
  all: try (dia_ih EBinOp2; fail).
  all: try (dia_ih Refc_Invok1; fail).
  all: try (dia_ih Refc_Invok2; fail).
  all: try (dia_ih RefRC_Field; fail).
  all: try (dia_ih ELet; fail).
  all: try (left; auto; fail).
  - left. f_equal. f_equal. eapply mbody_fun; eauto.
  - left. assert (Fs = Fs0) by (eapply Reffields_fun; eauto). subst Fs0.
    assert (i = i0) by (eapply nodup_ref_idx; eauto using Reffields_nodup). subst i0. congruence.
  - eapply (new_diamond C es es' es'0 i i0 ei ei' ei0 ei'0); eauto.
Qed.

(* ---------- multi-step evaluation ---------- *)
Lemma evals_trans : forall a b c, EvalsTo a b -> EvalsTo b c -> EvalsTo a c.
Proof. induction 1; intros; auto. econstructor; eauto. Qed.
Lemma evals_step : forall a b, Step a b -> EvalsTo a b.
Proof. intros. econstructor; eauto. constructor. Qed.
Lemma evals_value : forall v w, isValue v -> EvalsTo v w -> w = v.
Proof. intros. inversion H0; subst; auto. nostep. Qed.

Lemma evals_to_value_step : forall e w, EvalsTo e w -> isValue w -> forall e', Step e e' -> EvalsTo e' w.
Proof.
  induction 1; intros Hw e' Hs; [nostep|].
  destruct (diamond _ _ H _ Hs) as [E|[e4 [S1 S2]]].
  - subst; auto.
  - econstructor; eauto.
Qed.

Lemma evals_un : forall o a b, EvalsTo a b -> EvalsTo (ExpUnOp o a) (ExpUnOp o b).
Proof. induction 1; [constructor|]. econstructor; [apply EUnOp1; eauto| auto]. Qed.
Lemma evals_bin1 : forall o a b c, EvalsTo a b -> EvalsTo (ExpBinOp o a c) (ExpBinOp o b c).
Proof. induction 1; [constructor|]. econstructor; [apply EBinOp1; eauto| auto]. Qed.
Lemma evals_bin2 : forall o v a b, isValue v -> EvalsTo a b -> EvalsTo (ExpBinOp o v a) (ExpBinOp o v b).
Proof. induction 2; [constructor|]. econstructor; [apply EBinOp2; eauto| auto]. Qed.
Lemma evals_inv1 : forall m a b c, EvalsTo a b -> EvalsTo (ExpMethodInvoc a m c) (ExpMethodInvoc b m c).
Proof. induction 1; [constructor|]. econstructor; [apply Refc_Invok1; eauto| auto]. Qed.
Lemma evals_inv2 : forall m v a b, isValue v -> EvalsTo a b -> EvalsTo (ExpMethodInvoc v m a) (ExpMethodInvoc v m b).
Proof. induction 2; [constructor|]. econstructor; [apply Refc_Invok2; eauto| auto]. Qed.
Lemma evals_fld : forall f a b, EvalsTo a b -> EvalsTo (ExpFieldAccess a f) (ExpFieldAccess b f).
Proof. induction 1; [constructor|]. econstructor; [apply RefRC_Field; eauto| auto]. Qed.
Lemma evals_let : forall a b c, EvalsTo a b -> EvalsTo (ExpLet a c) (ExpLet b c).
Proof. induction 1; [constructor|]. econstructor; [apply ELet; eauto| auto]. Qed.

Lemma nth_app_other : forall (pre post : list expr) a b k, k <> length pre ->
  nth_error (pre ++ a :: post) k = nth_error (pre ++ b :: post) k.
Proof.
  intros. destruct (Nat.lt_ge_cases k (length pre)).
  - rewrite !nth_error_app1; auto.
  - rewrite !nth_error_app2; auto. destruct (k - length pre) eqn:E; [lia|]. simpl. auto.
Qed.

Lemma step_new_at : forall C pre post a b, Step a b -> Step (ExpNew C (pre ++ a :: post)) (ExpNew C (pre ++ b :: post)).
Proof.
  intros. eapply (RefRC_New_Arg C b _ _ a (length pre)); eauto.
  - rewrite nth_error_app2, Nat.sub_diag; auto.
  - rewrite nth_error_app2, Nat.sub_diag; auto.
  - intros. apply nth_app_other; auto.
  - rewrite !length_app. simpl. auto.
Qed.

Lemma evals_new_at : forall C pre post a b, EvalsTo a b -> EvalsTo (ExpNew C (pre ++ a :: post)) (ExpNew C (pre ++ b :: post)).
Proof. induction 1; [constructor|]. econstructor; [apply step_new_at; eauto| auto]. Qed.

Lemma evals_new_all : forall C as_ bs, Forall2 EvalsTo as_ bs -> EvalsTo (ExpNew C as_) (ExpNew C bs).
Proof.
  intros C as_ bs H. cut (forall pre, EvalsTo (ExpNew C (pre ++ as_)) (ExpNew C (pre ++ bs))).
  { intros H1. apply (H1 nil). }
  induction H; intros pre; [constructor|].
  eapply evals_trans. apply evals_new_at; eauto.
  replace (pre ++ y :: l) with ((pre ++ y :: nil) ++ l) by (rewrite <- app_assoc; auto).
  replace (pre ++ y :: l') with ((pre ++ y :: nil) ++ l') by (rewrite <- app_assoc; auto).
  auto.
Qed.

Lemma Forall2_nth : forall {A B} (P : A -> B -> Prop) l1 l2,
  Forall2 P l1 l2 <-> (length l1 = length l2 /\ forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> P a b).
Proof.
  intros A B P l1. induction l1 as [|x l1 IH]; intros l2; split; intros H.
  - inversion H; subst. split; auto. intros i a b H1; destruct i; discriminate.
  - destruct H as [H _]. destruct l2; [constructor| discriminate].
  - inversion H; subst. apply IH in H4. destruct H4 as [H4 H5]. split; simpl; auto.
    intros i a b Ha Hb. destruct i; simpl in *; [congruence| eauto].
  - destruct H as [H1 H2]. destruct l2 as [|y l2]; [discriminate|]. constructor.
    + apply (H2 0); auto.
    + apply IH. split; [simpl in H1; lia|]. intros i a b Ha Hb. apply (H2 (S i)); auto.
Qed.

(* ---------- local closure is preserved by steps ---------- *)
Lemma step_lc : forall e e', Step e e' -> isLC e -> isLC e'.
Proof.
  unfold isLC. induction 1; intros Hlc.
  - simpl in *; auto.
  - destruct (udelta_bc c w pf) as [b E]. rewrite E. simpl. auto.
  - simpl in *; tauto.
  - simpl in *; tauto.
  - destruct (bdelta_bc c v1 v2 pf) as [b E]. rewrite E. simpl. auto.
  - simpl in *; tauto.
  - simpl in *; tauto.
  - apply mbody_lc in H.
    unfold subBV. assert (Hn : isLC_at 0 (ExpNew C es)) by (apply value_lc; auto).
    assert (Hv : isLC_at 0 v) by (apply value_lc; auto).
    rewrite subBV_comm by auto. apply lc_subBV; [apply lc_subBV|]; auto.
  - assert (Hn : isLC_at 0 (ExpNew C es)) by exact Hlc.
    apply isLC_new in Hn. rewrite Forall_forall in Hn. apply Hn. eapply nth_error_In; eauto.
  - simpl in *; auto.
  - apply isLC_new in Hlc. apply isLC_new. rewrite Forall_forall in *.
    intros x Hx. apply In_nth_error in Hx. destruct Hx as [k Hk].
    destruct (Nat.eq_dec k i).
    + subst. rewrite H1 in Hk. inversion Hk; subst. apply IHStep. apply Hlc. eapply nth_error_In; eauto.
    + rewrite <- H2 in Hk; auto. apply Hlc. eapply nth_error_In; eauto.
  - simpl in *; tauto.
  - simpl in Hlc. destruct Hlc. unfold subBV. apply lc_subBV; auto; apply value_lc; auto.
Qed.

(* ---------- the simulation relation ---------- *)
Inductive R : expr -> expr -> Prop :=
| R_bc : forall b, R (Bc b) (Bc b)
| R_ic : forall n, R (Ic n) (Ic n)
| R_bv : forall i, R (BV i) (BV i)
| R_fv : forall x, R (FV x) (FV x)
| R_un : forall o a b, R a b -> R (ExpUnOp o a) (ExpUnOp o b)
| R_bin : forall o a1 a2 b1 b2, R a1 b1 -> R a2 b2 -> R (ExpBinOp o a1 a2) (ExpBinOp o b1 b2)
| R_fld : forall a b f, R a b -> R (ExpFieldAccess a f) (ExpFieldAccess b f)
| R_inv : forall a1 m a2 b1 b2, R a1 b1 -> R a2 b2 -> R (ExpMethodInvoc a1 m a2) (ExpMethodInvoc b1 m b2)
| R_new : forall c as_ bs, length as_ = length bs ->
    (forall i a b, nth_error as_ i = Some a -> nth_error bs i = Some b -> R a b) ->
    R (ExpNew c as_) (ExpNew c bs)
| R_let : forall a1 a2 b1 b2, R a1 b1 -> R a2 b2 -> R (ExpLet a1 a2) (ExpLet b1 b2)
| R_base : forall e w, isLC e -> isValue w -> EvalsTo e w -> R e w.

Lemma R_refl : forall e, R e e.
Proof.
  induction e using expr_ind'; try (constructor; auto; fail).
  constructor; auto. intros i a b H1 H2. rewrite H1 in H2. inversion H2; subst.
  rewrite Forall_forall in H. apply H. eapply nth_error_In; eauto.
Qed.

Lemma nth_map_inv : forall (f : expr -> expr) l i x, nth_error (map f l) i = Some x ->
  exists y, nth_error l i = Some y /\ x = f y.
Proof.
  intros. rewrite nth_error_map in H. destruct (nth_error l i); simpl in H; inversion H; eauto.
Qed.

Lemma R_subst : forall a b, R a b -> forall c d j, R c d -> R (subBV_at j c a) (subBV_at j d b).
Proof.
  induction 1; intros c0 d0 j Hcd; try (simpl; constructor; auto; fail).
  - simpl. destruct (j =? i); auto. constructor.
  - rewrite !subBV_new. constructor. rewrite !length_map; auto.
    intros i a b Ha Hb. apply nth_map_inv in Ha. apply nth_map_inv in Hb.
    destruct Ha as [a' [Ha E1]]. destruct Hb as [b' [Hb E2]]. subst. eauto.
  - rewrite (subBV_lc e 0), value_subBV; auto; try lia. apply R_base; auto.
Qed.

Lemma R_val_eq : forall a b, R a b -> isValue a -> b = a.
Proof.
  induction 1; intros Hv; try (simpl in Hv; contradiction); auto.
  - apply isValue_new in Hv. rewrite Forall_forall in Hv. f_equal.
    apply nth_error_ext. intros k. destruct (nth_error as_ k) eqn:E1.
    + destruct (nth_error bs k) eqn:E2.
      * f_equal. apply (H1 k); auto. apply Hv. eapply nth_error_In; eauto.
      * apply nth_error_None in E2. apply nth_lt in E1. lia.
    + apply nth_error_None in E1. apply nth_error_None. lia.
  - apply (evals_value e w); auto.
Qed.

Lemma R_to_val : forall a b, R a b -> isValue b -> EvalsTo a b.
Proof.
  induction 1; intros Hv; try (simpl in Hv; contradiction); try constructor; auto.
  apply evals_new_all. apply isValue_new in Hv. rewrite Forall_forall in Hv.
  apply Forall2_nth. split; auto. intros. apply (H1 i); auto. apply Hv. eapply nth_error_In; eauto.
Qed.


Ltac use_ih :=
  match goal with IH : forall x, Step ?a x -> _, H : Step ?a _ |- _ =>
    let b' := fresh "b'" in let E1 := fresh "E1" in let E2 := fresh "E2" in
    destruct (IH _ H) as [b' [E1 E2]] end.

Ltac fix_ref := repeat match goal with |- context [match ?fi with RefFDecl _ fn => fn end] =>
    change (match fi with RefFDecl _ fn => fn end) with (ref fi) end.

Ltac field_step := match goal with Hf : Reffields ?C ?Fs, Hn : nth_error ?Fs ?i = Some ?fi |- _ =>
    eapply (Refc_Field C Fs _ fi _ i); eauto end.

(* direction 2 : the term side steps, the value side follows *)
Lemma sim2 : forall a b, R a b -> forall a', Step a a' -> exists b', EvalsTo b b' /\ R a' b'.
Proof.
  induction 1; intros a' Hs; try (inversion Hs; fail).
  - inversion Hs; subst; repeat match goal with c : UnOp |- _ => destruct c end.
    + use_ih. eexists; split; [apply evals_un; eauto| constructor; auto].
    + assert (b = a) by (apply R_val_eq; auto). subst.
      eexists; split; [| apply R_refl]. apply evals_step; constructor; auto.
  - inversion Hs; subst.
    + use_ih. eexists; split; [apply evals_bin1; eauto| constructor; auto].
    + assert (b1 = a1) by (apply R_val_eq; auto). subst.
      use_ih. eexists; split; [apply evals_bin2; eauto| constructor; auto].
    + assert (b1 = a1) by (apply R_val_eq; auto). assert (b2 = a2) by (apply R_val_eq; auto). subst.
      eexists; split; [apply evals_step; apply EBinOp3; eauto| apply R_refl].
  - inversion Hs; subst.
    + assert (b = ExpNew C es) by (apply R_val_eq; auto). subst.
      eexists; split; [apply evals_step; field_step| apply R_refl].
    + use_ih. eexists; split; [apply evals_fld; eauto| constructor; auto].
  - inversion Hs; subst.
    + use_ih. eexists; split; [apply evals_inv1; eauto| constructor; auto].
    + assert (b1 = a1) by (apply R_val_eq; auto). subst.
      use_ih. eexists; split; [apply evals_inv2; eauto| constructor; auto].
    + assert (b1 = ExpNew C es) by (apply R_val_eq; auto). assert (b2 = a2) by (apply R_val_eq; auto). subst.
      eexists; split; [apply evals_step; eapply Refc_Invok3; eauto| apply R_refl].
  - inversion Hs as [| | | | | | | | | |C ei' es es' ei i Sei Hei Hei' Hoth Hlen| |]; subst.
    destruct (nth_error bs i) as [bi|] eqn:Ebi;
      [| apply nth_error_None in Ebi; apply nth_lt in Hei; lia].
    destruct (H1 i ei bi Hei Ebi ei' Sei) as [bi' [E1 E2]].
    destruct (nth_error_split _ _ Ebi) as [pre [post [Ebs Elen]]].
    exists (ExpNew c (pre ++ bi' :: post)). split.
    + rewrite Ebs. apply evals_new_at; auto.
    + constructor.
      * rewrite <- Hlen, H. rewrite Ebs, !length_app. simpl. auto.
      * intros k a b Ha Hb. destruct (Nat.eq_dec k i).
        -- subst k. rewrite Hei' in Ha. inversion Ha; subst.
           rewrite nth_error_app2, Nat.sub_diag in Hb by lia. simpl in Hb. inversion Hb; subst. auto.
        -- rewrite <- Hoth in Ha by auto. rewrite <- (nth_app_other pre post bi bi') in Hb by lia.
           rewrite <- Ebs in Hb. eauto.
  - inversion Hs; subst.
    + use_ih. eexists; split; [apply evals_let; eauto| constructor; auto].
    + assert (b1 = a1) by (apply R_val_eq; auto). subst.
      eexists; split; [apply evals_step; apply ELetV; auto| ].
      apply R_subst; auto; apply R_refl.
  - exists w. split; [constructor|]. apply R_base; auto.
    eapply step_lc; eauto. eapply evals_to_value_step; eauto.
Qed.

(* direction 1 : the value side steps, the term side follows *)
Lemma sim1 : forall a b, R a b -> forall b', Step b b' -> exists a', EvalsTo a a' /\ R a' b'.
Proof.
  induction 1; intros b' Hs; try (inversion Hs; fail).
  - inversion Hs; subst; repeat match goal with c : UnOp |- _ => destruct c end.
    + use_ih. eexists; split; [apply evals_un; eauto| constructor; auto].
    + exists (udelta Not b pf). split; [| apply R_refl].
      eapply evals_trans. apply evals_un. apply R_to_val; eauto. apply evals_step; constructor; auto.
  - inversion Hs; subst.
    + use_ih. eexists; split; [apply evals_bin1; eauto| constructor; auto].
    + use_ih. eexists; split.
      * eapply evals_trans. apply evals_bin1. apply R_to_val; eauto. apply evals_bin2; eauto.
      * constructor; auto. apply R_refl.
    + eexists; split; [| apply R_refl].
      eapply evals_trans. apply evals_bin1. apply R_to_val; eauto.
      eapply evals_trans. apply evals_bin2; auto. apply R_to_val; eauto.
      apply evals_step. apply EBinOp3; auto.
  - inversion Hs; subst.
    + eexists; split; [| apply R_refl].
      eapply evals_trans. apply evals_fld. apply R_to_val; eauto.
      apply evals_step. field_step.
    + use_ih. eexists; split; [apply evals_fld; eauto| constructor; auto].
  - inversion Hs; subst.
    + use_ih. eexists; split; [apply evals_inv1; eauto| constructor; auto].
    + use_ih. eexists; split.
      * eapply evals_trans. apply evals_inv1. apply R_to_val; eauto. apply evals_inv2; eauto.
      * constructor; auto. apply R_refl.
    + eexists; split; [| apply R_refl].
      eapply evals_trans. apply evals_inv1. apply R_to_val; eauto.
      eapply evals_trans. apply evals_inv2; auto. apply R_to_val; eauto.
      apply evals_step. eapply Refc_Invok3; eauto.
  - inversion Hs as [| | | | | | | | | |C ei' es es' ei i Sei Hei Hei' Hoth Hlen| |]; subst.
    destruct (nth_error as_ i) as [ai|] eqn:Eai;
      [| apply nth_error_None in Eai; apply nth_lt in Hei; lia].
    destruct (H1 i ai ei Eai Hei ei' Sei) as [ai' [E1 E2]].
    destruct (nth_error_split _ _ Eai) as [pre [post [Eas Elen]]].
    exists (ExpNew c (pre ++ ai' :: post)). split.
    + rewrite Eas. apply evals_new_at; auto.
    + constructor.
      * rewrite <- Hlen, <- H. rewrite Eas, !length_app. simpl. auto.
      * intros k a b Ha Hb. destruct (Nat.eq_dec k i).
        -- subst k. rewrite Hei' in Hb. inversion Hb; subst.
           rewrite nth_error_app2, Nat.sub_diag in Ha by lia. simpl in Ha. inversion Ha; subst. auto.
        -- rewrite <- Hoth in Hb by auto. rewrite <- (nth_app_other pre post ai ai') in Ha by lia.
           rewrite <- Eas in Ha. eauto.
  - inversion Hs; subst.
    + use_ih. eexists; split; [apply evals_let; eauto| constructor; auto].
    + eexists; split.
      * eapply evals_trans. apply evals_let. apply R_to_val; eauto. apply evals_step. apply ELetV; auto.
      * apply R_subst; auto; apply R_refl.
  - exfalso. eapply value_nostep; eauto.
Qed.

Lemma transfer1 : forall b u, EvalsTo b u -> isValue u -> forall a, R a b -> EvalsTo a u.
Proof.
  induction 1; intros Hu a Hr.
  - apply R_to_val; auto.
  - destruct (sim1 _ _ Hr _ H) as [a' [E1 E2]]. eapply evals_trans; eauto.
Qed.

Lemma transfer2 : forall a u, EvalsTo a u -> isValue u -> forall b, R a b -> EvalsTo b u.
Proof.
  induction 1; intros Hu b Hr.
  - apply R_val_eq in Hr; auto. subst. constructor.
  - destruct (sim2 _ _ Hr _ H) as [b' [E1 E2]]. eapply evals_trans; eauto.
Qed.

Inductive RP : preds -> preds -> Prop :=
| RP_nil : RP PEmpty PEmpty
| RP_cons : forall a b ps qs, R a b -> RP ps qs -> RP (PCons a ps) (PCons b qs).

Lemma RP_refl : forall ps, RP ps ps.
Proof. induction ps; constructor; auto. apply R_refl. Qed.

Lemma RP_subst : forall ps qs, RP ps qs -> forall c d j, R c d -> RP (psubBV_at j c ps) (psubBV_at j d qs).
Proof. induction 1; intros; simpl; constructor; auto. apply R_subst; auto. Qed.

Lemma bc_value : forall b, isValue (Bc b).
Proof. simpl; auto. Qed.

Lemma PE_transfer1 : forall ps qs, RP ps qs -> PEvalsTrue qs -> PEvalsTrue ps.
Proof.
  induction 1; intros H1; auto. inversion H1; subst. constructor; auto.
  eapply transfer1; eauto. apply bc_value.
Qed.

Lemma PE_transfer2 : forall ps qs, RP ps qs -> PEvalsTrue ps -> PEvalsTrue qs.
Proof.
  induction 1; intros H1; auto. inversion H1; subst. constructor; auto.
  eapply transfer2; eauto. apply bc_value.
Qed.

(* ---------- denotations ---------- *)
Lemma denotes_value : forall t v, Denotes t v -> isValue v.
Proof. induction 1; simpl; auto. Qed.

Lemma denotes_split : forall b ps v, Denotes (TRefn b ps) v ->
  Denotes (TRefn b PEmpty) v /\ PEvalsTrue (psubBV v ps).
Proof.
  intros b ps v H. remember (TRefn b ps) as t. revert b ps Heqt.
  induction H; intros b0 ps0 E; inversion E; subst.
  - split; auto. constructor. constructor.
  - split; auto. constructor. constructor.
  - split; auto. econstructor; eauto. constructor.
  - destruct (IHDenotes b1 ps0 eq_refl). split; auto. econstructor; eauto.
Qed.

Lemma denotes_join : forall b ps v, Denotes (TRefn b PEmpty) v -> PEvalsTrue (psubBV v ps) ->
  Denotes (TRefn b ps) v.
Proof.
  intros b ps v H. remember (TRefn b PEmpty) as t. revert b ps Heqt.
  induction H; intros b0 ps0 E Hp; inversion E; subst.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Inductive PC : ClassName -> ClassName -> Prop :=
| PC_refl : forall C, PC C C
| PC_step : forall C D Is Fs nd K Ms ndm E,
    find C RefCT = Some (RefCDecl C D Is Fs nd K Ms ndm) -> PC D E -> PC C E.

Lemma PC_trans : forall A B C, PC A B -> PC B C -> PC A C.
Proof. induction 1; intros; auto. econstructor; eauto. Qed.

Lemma PC_sub : forall C D, PC C D -> SubClass (TClass C) (TClass D).
Proof.
  induction 1. constructor. eapply SubCTrans; eauto. eapply SubCInh; eauto.
Qed.

Definition ImplBy (C1 : ClassName) (I : InterfaceName) : Prop :=
  exists Cx D Is Fs nd K Ms ndm i, PC C1 Cx /\
    find Cx RefCT = Some (RefCDecl Cx D Is Fs nd K Ms ndm) /\ nth_error Is i = Some I.

Lemma sub_inv : forall a b, SubClass a b ->
  match a with
  | TClass C1 => match b with TClass C => PC C1 C | TInterface Ii => ImplBy C1 Ii end
  | TInterface Ii => b = TInterface Ii
  end.
Proof.
  induction 1.
  - destruct b; auto. constructor.
  - destruct b1 as [C1|I1]; destruct b2 as [C2|I2]; destruct b3 as [C3|I3]; subst; try discriminate; auto.
    + eapply PC_trans; eauto.
    + destruct IHSubClass2 as [Cx [D [Is [Fs [nd [K [Ms [ndm [i [H1 [H2 H3]]]]]]]]]]].
      exists Cx, D, Is, Fs, nd, K, Ms, ndm, i. split; auto. eapply PC_trans; eauto.
    + inversion IHSubClass2. subst. auto.
    + congruence.
  - econstructor; eauto. constructor.
  - exists C, D, Is, fs, noDupfs, K, mds, noDupMds, i. split; auto. constructor.
Qed.

Lemma denotes_nom : forall t v, Denotes t v ->
  match t with
  | TRefn (TNom N) _ => exists C1 es Fs1, v = ExpNew C1 es /\ isValue v /\ Reffields C1 Fs1 /\
       Forall2 Denotes (map (tsubBV v) (map ReffieldType Fs1)) es /\ SubClass (TClass C1) N
  | _ => True
  end.
Proof.
  induction 1; auto.
  - exists c, es, Fs. repeat split; auto. constructor.
  - destruct b; auto. inversion H0; subst.
    destruct IHDenotes as [C1 [es [Fs1 [E [Hv [Hf [Hd Hs]]]]]]].
    exists C1, es, Fs1. repeat split; auto. eapply SubCTrans; eauto.
Qed.

Lemma denotes_class_base : forall C1 es Fs1, isValue (ExpNew C1 es) -> Reffields C1 Fs1 ->
  Forall2 Denotes (map (tsubBV (ExpNew C1 es)) (map ReffieldType Fs1)) es ->
  Denotes (TRefn (TNom (TClass C1)) PEmpty) (ExpNew C1 es).
Proof. intros. econstructor; eauto. constructor. Qed.

Lemma denotes_upcast_class : forall C1 C es, PC C1 C ->
  Denotes (TRefn (TNom (TClass C1)) PEmpty) (ExpNew C1 es) ->
  Denotes (TRefn (TNom (TClass C)) PEmpty) (ExpNew C1 es).
Proof. intros. eapply DenotesUpcast; eauto. constructor. apply PC_sub; auto. Qed.

(* ---------- fields ---------- *)
Lemma Reffields_prefix : forall C1 C, PC C1 C -> forall Fs1 Fs, Reffields C1 Fs1 -> Reffields C Fs ->
  exists ext, Fs1 = Fs ++ ext.
Proof.
  induction 1; intros Fs1 Fs0 H1 H2.
  - exists nil. rewrite app_nil_r. eapply Reffields_fun; eauto.
  - inversion H1; subst.
    + rewrite obj_notin_dom in H. discriminate.
    + find_eq. destruct (IHPC _ _ H4 H2) as [ext Eext]. subst. exists (ext ++ fs). rewrite app_assoc. auto.
Qed.

Lemma Reffields_closed : forall C Fs, Reffields C Fs -> Forall (fun f => free (ReffieldType f) = empty) Fs.
Proof.
  induction 1; auto. apply Forall_app. split; auto.
  apply cok' in H. destruct H as [_ [HF _]]. rewrite Forall_forall in *.
  intros [t f] Hin. apply HF in Hin. inversion Hin; subst. auto.
Qed.

(* ---------- method types ---------- *)
Lemma mtype_fun : forall m C ps1 t1 rt1, mtype(m, C) = ps1 ~> t1 ~> rt1 ->
  forall ps2 t2 rt2, mtype(m, C) = ps2 ~> t2 ~> rt2 -> ps1 = ps2 /\ t1 = t2 /\ rt1 = rt2.
Proof.
  induction 1; intros ps2 t2 rt2 H2; inversion H2; subst; find_eq; try congruence.
  - match goal with H1 : find m ?M = Some _, H2 : find m ?M = Some _ |- _ => rewrite H1 in H2; inversion H2; subst; auto end.
  - apply IHm_type; auto.
Qed.

Lemma mtype_exists_sub : forall X K, PC X K -> forall m s1 s2 s3, mtype(m, K) = s1 ~> s2 ~> s3 ->
  exists s1' s2' s3', mtype(m, X) = s1' ~> s2' ~> s3'.
Proof.
  induction 1; intros m s1 s2 s3 Hm; eauto.
  destruct (IHPC _ _ _ _ Hm) as [a [b [c Hd]]].
  destruct (find m Ms) as [md|] eqn:Em.
  - destruct md as [[rt m' ps t] e]. destruct (find_spec _ _ _ Em) as [Er _]. simpl in Er. subst m'.
    do 3 eexists. eapply mty_ok; eauto.
  - do 3 eexists. eapply mty_no_override; eauto.
Qed.

(* ---------- induction principles with nested hypotheses ---------- *)
Section FJInd.
Variable P : fjenv -> expr -> fjtype -> Prop.
Hypothesis f : forall (g : fjenv) (b : bool), P g (Bc b) TBool.
Hypothesis f0 : forall (g : fjenv) (n : Z), P g (Ic n) TInt.
Hypothesis f1 : forall (g : fjenv) (x : vname) (b : fjtype), bound_inF x b g -> P g (FV x) b.
Hypothesis f2 : forall (g : fjenv) (e : expr) (op : UnOp),
        HasFJtype g e (erase (intype op)) ->
        P g e (erase (intype op)) -> P g (ExpUnOp op e) (erase (ty' op)).
Hypothesis f3 : forall (g : fjenv) (e1 e2 : expr) (op : BinOp),
        HasFJtype g e1 (erase (fst (intype2 op))) ->
        P g e1 (erase (fst (intype2 op))) ->
        HasFJtype g e2 (erase (snd (intype2 op))) ->
        P g e2 (erase (snd (intype2 op))) ->
        P g (ExpBinOp op e1 e2) (erase (ty'2 op)).
Hypothesis f4 : forall (g : fjenv) (e1 e2 : expr) (m : MethodName) (t rt : type) (C : ClassName) (ps : preds),
        HasFJtype g e1 (TNom (TClass C)) -> P g e1 (TNom (TClass C)) ->
        mtype( m, C)= ps ~> t ~> rt -> HasFJtype g e2 (erase t) ->
        P g e2 (erase t) -> P g (ExpMethodInvoc e1 m e2) (erase rt).
Hypothesis f5 : forall (g : fjenv) (e1 e2 : expr) (m : MethodName) (t rt : type) (C : InterfaceName) (ps : preds),
        HasFJtype g e1 (TNom (TInterface C)) -> P g e1 (TNom (TInterface C)) ->
        mtypei( m, C)= ps ~> t ~> rt -> HasFJtype g e2 (erase t) ->
        P g e2 (erase t) -> P g (ExpMethodInvoc e1 m e2) (erase rt).
Hypothesis f6 : forall (g : fjenv) (e : expr) (f : var) (T : type) (C : ClassName) (F : list RefFieldDecl) (i : nat) (ff : RefFieldDecl),
        HasFJtype g e (TNom (TClass C)) -> P g e (TNom (TClass C)) ->
        Reffields C F -> nth_error F i = Some ff -> ref ff = f ->
        ReffieldType ff = T -> P g (ExpFieldAccess e f) (erase T).
Hypothesis f7 : forall (g : fjenv) (es : list expr) (C : ClassName) (Fs : list RefFieldDecl) (Us : list fjtype) (fs : list FieldName),
        Us = map erase (map ReffieldType Fs) -> fs = map ReffieldName Fs ->
        Reffields C Fs -> Forall2 (HasFJtype g) es Us -> Forall2 (P g) es Us ->
        P g (ExpNew C es) (TNom (TClass C)).
Hypothesis f8 : forall (g : fjenv) (e_x : expr) (b : fjtype) (e : expr) (b' : fjtype) (nms : names),
        HasFJtype g e_x b -> P g e_x b ->
        (forall y : vname, ~ Elem y nms -> HasFJtype (FCons y b g) (unbind y e) b') ->
        (forall y : vname, ~ Elem y nms -> P (FCons y b g) (unbind y e) b') ->
        P g (ExpLet e_x e) b'.
Hypothesis f9 : forall (g : fjenv) (e : expr) (s t : fjtype),
        HasFJtype g e s -> P g e s -> FJSubtype s t -> P g e t.

Fixpoint HasFJtype_ind' (f10 : fjenv) (e : expr) (f11 : fjtype) (h : HasFJtype f10 e f11) {struct h} : P f10 e f11 :=
  match h in (HasFJtype f12 e0 f13) return (P f12 e0 f13) with
  | FTBC g b => f g b
  | FTIC g n => f0 g n
  | FTVar g x b b0 => f1 g x b b0
  | FTUnOP g e0 op h0 => f2 g e0 op h0 (HasFJtype_ind' g e0 (erase (intype op)) h0)
  | FTBinOP g e1 e2 op h0 h1 =>
      f3 g e1 e2 op h0 (HasFJtype_ind' g e1 (erase (fst (intype2 op))) h0) h1
        (HasFJtype_ind' g e2 (erase (snd (intype2 op))) h1)
  | FTInvok g e1 e2 m t rt C ps h0 m0 h1 =>
      f4 g e1 e2 m t rt C ps h0 (HasFJtype_ind' g e1 (TNom (TClass C)) h0) m0 h1
        (HasFJtype_ind' g e2 (erase t) h1)
  | FTInvokI g e1 e2 m t rt C ps h0 m0 h1 =>
      f5 g e1 e2 m t rt C ps h0 (HasFJtype_ind' g e1 (TNom (TInterface C)) h0) m0 h1
        (HasFJtype_ind' g e2 (erase t) h1)
  | FTField g e0 f12 T C F0 i ff h0 r e1 e2 e3 =>
      f6 g e0 f12 T C F0 i ff h0 (HasFJtype_ind' g e0 (TNom (TClass C)) h0) r e1 e2 e3
  | FTNew g es C Fs Us fs e0 e1 r f12 => f7 g es C Fs Us fs e0 e1 r f12
      ((fix FF (l1 : list expr) (l2 : list fjtype) (hh : Forall2 (HasFJtype g) l1 l2) {struct hh}
          : Forall2 (P g) l1 l2 :=
          match hh in Forall2 _ l1 l2 return Forall2 (P g) l1 l2 with
          | Forall2_nil _ => Forall2_nil _
          | @Forall2_cons _ _ _ x y l l' hxy hl => Forall2_cons x y (HasFJtype_ind' _ _ _ hxy) (FF l l' hl)
          end) es Us f12)
  | FTLet g e_x b e0 b' nms h0 h1 =>
      f8 g e_x b e0 b' nms h0 (HasFJtype_ind' g e_x b h0) h1
        (fun (y : vname) (n : ~ Elem y nms) =>
         HasFJtype_ind' (FCons y b g) (unbind y e0) b' (h1 y n))
  | FTSub g e0 s t h0 f12 => f9 g e0 s t h0 (HasFJtype_ind' g e0 s h0) f12
  end.
End FJInd.

Section HInd.
Variable P : env -> expr -> type -> Prop.
Hypothesis f : forall g b, P g (Bc b) (tybc b).
Hypothesis f0 : forall g m, P g (Ic m) (tyic m).
Hypothesis f1 : forall g e op t, Hastype g e t -> P g e t -> Subtype g t (intype op) -> isLC e ->
  P g (ExpUnOp op e) (tsubBV e (ty' op)).
Hypothesis f2 : forall g e1 e2 op t t', Hastype g e1 t -> P g e1 t -> Subtype g t (fst (intype2 op)) ->
  Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 (snd (intype2 op))) -> isLC e1 -> isLC e2 ->
  P g (ExpBinOp op e1 e2) (tsubBV_at 1 e1 (tsubBV e2 (ty'2 op))).
Hypothesis f3 : forall g x t, bound_in x t g -> WFtype g t -> P g (FV x) (self t (FV x)).
Hypothesis f4 : forall g e1 e2 m t t' rt C ps ps',
  Hastype g e1 (TRefn (TNom (TClass C)) ps') -> P g e1 (TRefn (TNom (TClass C)) ps') ->
  mtype(m, C) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TClass C)) ps') (TRefn (TNom (TClass C)) ps) ->
  Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
  P g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Hypothesis f5 : forall g e1 e2 m t t' rt I ps ps',
  Hastype g e1 (TRefn (TNom (TInterface I)) ps') -> P g e1 (TRefn (TNom (TInterface I)) ps') ->
  mtypei(m, I) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TInterface I)) ps') (TRefn (TNom (TInterface I)) ps) ->
  Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
  P g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Hypothesis f6 : forall g e f C Fs i fi ps, isLC e ->
  Hastype g e (TRefn (TNom (TClass C)) ps) -> P g e (TRefn (TNom (TClass C)) ps) ->
  Reffields C Fs -> nth_error Fs i = Some fi -> ref fi = f ->
  P g (ExpFieldAccess e f) (self (tsubBV e (ReffieldType fi)) (ExpFieldAccess e f)).
Hypothesis f7 : forall g es Ts C Fs Us fs, Us = map ReffieldType Fs -> fs = map ref Fs ->
  Forall isLC es -> Reffields C Fs -> Forall2 (Hastype g) es Ts -> Forall2 (P g) es Ts ->
  Forall2 (Subtype g) Ts (map (tsubBV (ExpNew C es)) Us) ->
  P g (ExpNew C es) (self (TRefn (TNom (TClass C)) PEmpty) (ExpNew C es)).
Hypothesis f8 : forall g e_x b e b' nms, WFtype g b' -> Hastype g e_x b -> P g e_x b ->
  (forall y, ~ Elem y nms -> Hastype (Cons y b g) (unbind y e) (unbindT y b')) ->
  (forall y, ~ Elem y nms -> P (Cons y b g) (unbind y e) (unbindT y b')) ->
  P g (ExpLet e_x e) (self b' (ExpLet e_x e)).
Hypothesis f9 : forall g e s t, Hastype g e s -> P g e s -> WFtype g t -> Subtype g s t -> P g e t.

Fixpoint Hastype_ind' (e : env) (e0 : expr) (t : type) (h : Hastype e e0 t) {struct h} : P e e0 t :=
  match h in (Hastype e1 e2 t0) return (P e1 e2 t0) with
  | TBC g b => f g b
  | TIC g m => f0 g m
  | TUnOP g e1 op t0 h0 s i => f1 g e1 op t0 h0 (Hastype_ind' g e1 t0 h0) s i
  | TBinOP g e1 e2 op t0 t' h0 s h1 s0 i i0 =>
      f2 g e1 e2 op t0 t' h0 (Hastype_ind' g e1 t0 h0) s h1 (Hastype_ind' g e2 t' h1) s0 i i0
  | TVar g x t0 b w => f3 g x t0 b w
  | TInvok g e1 e2 m t0 t' rt C ps ps' h0 m0 s h1 s0 i i0 =>
      f4 g e1 e2 m t0 t' rt C ps ps' h0
        (Hastype_ind' g e1 (TRefn (TNom (TClass C)) ps') h0) m0 s h1
        (Hastype_ind' g e2 t' h1) s0 i i0
  | TInvokI g e1 e2 m t0 t' rt I0 ps ps' h0 m0 s h1 s0 i i0 =>
      f5 g e1 e2 m t0 t' rt I0 ps ps' h0
        (Hastype_ind' g e1 (TRefn (TNom (TInterface I0)) ps') h0) m0 s h1
        (Hastype_ind' g e2 t' h1) s0 i i0
  | TField g e1 f10 C Fs i fi ps i0 h0 r e2 e3 =>
      f6 g e1 f10 C Fs i fi ps i0 h0 (Hastype_ind' g e1 (TRefn (TNom (TClass C)) ps) h0) r e2 e3
  | TNew g es Ts C Fs Us fs e1 e2 f10 r f11 f12 =>
      f7 g es Ts C Fs Us fs e1 e2 f10 r f11
      ((fix FF (l1 : list expr) (l2 : list type) (hh : Forall2 (Hastype g) l1 l2) {struct hh}
          : Forall2 (P g) l1 l2 :=
          match hh in Forall2 _ l1 l2 return Forall2 (P g) l1 l2 with
          | Forall2_nil _ => Forall2_nil _
          | @Forall2_cons _ _ _ x y l l' hxy hl => Forall2_cons x y (Hastype_ind' _ _ _ hxy) (FF l l' hl)
          end) es Ts f11) f12
  | TLet g e_x b e1 b' nms w h0 h1 =>
      f8 g e_x b e1 b' nms w h0 (Hastype_ind' g e_x b h0) h1
        (fun (y : vname) (n : ~ Elem y nms) =>
         Hastype_ind' (Cons y b g) (unbind y e1) (unbindT y b') (h1 y n))
  | TSub g e1 s t0 h0 w s0 => f9 g e1 s t0 h0 (Hastype_ind' g e1 s h0) w s0
  end.
End HInd.

(* ---------- FJ typing: free variables and local closure ---------- *)
Definition in_fjenv (x : vname) (g : fjenv) : Prop := exists t, bound_inF x t g.

Lemma fj_fv_lc : forall g e b, HasFJtype g e b -> isLC e /\ (forall x, Elem x (fv e) -> in_fjenv x g).
Proof.
  intros g e b H. induction H using HasFJtype_ind'; unfold isLC in *; simpl.
  - split; auto. intros x Hx; inversion Hx.
  - split; auto. intros x Hx; inversion Hx.
  - split; auto. intros x0 Hx. unfold singleton, Elem in Hx. simpl in Hx.
    destruct Hx as [Hx|Hx]; [subst; exists b; auto| contradiction].
  - auto.
  - destruct IHHasFJtype1, IHHasFJtype2. split; auto. intros x Hx.
    unfold union, Elem in Hx. apply set_union_iff in Hx. destruct Hx; auto.
  - destruct IHHasFJtype1, IHHasFJtype2. split; auto. intros x Hx.
    unfold union, Elem in Hx. apply set_union_iff in Hx. destruct Hx; auto.
  - destruct IHHasFJtype1, IHHasFJtype2. split; auto. intros x Hx.
    unfold union, Elem in Hx. apply set_union_iff in Hx. destruct Hx; auto.
  - auto.
  - split.
    + apply (proj2 (isLC_new 0 C es)). apply Forall2_nth in H3. destruct H3 as [Hl H3].
      rewrite Forall_forall. intros x Hx. apply In_nth_error in Hx. destruct Hx as [i Hi].
      destruct (nth_error Us i) as [u|] eqn:E; [| apply nth_error_None in E; apply nth_lt in Hi; lia].
      apply (H3 i x u Hi E).
    + intros x Hx. apply (proj1 (fv_new x C es)) in Hx. apply Exists_exists in Hx.
      destruct Hx as [e [He Hx]]. apply In_nth_error in He. destruct He as [i Hi].
      apply Forall2_nth in H3. destruct H3 as [Hl H3].
      destruct (nth_error Us i) as [u|] eqn:E; [| apply nth_error_None in E; apply nth_lt in Hi; lia].
      apply (H3 i e u Hi E). auto.
  - destruct IHHasFJtype. set (y := fresh (nms ++ fv e)).
    assert (Hy : ~ In y (nms ++ fv e)) by apply fresh_notin.
    rewrite in_app_iff in Hy.
    destruct (H1 y ltac:(unfold Elem; tauto)) as [H5 H6]. unfold unbind in *.
    split.
    + split; auto. apply lc_open in H5. simpl in H5. auto.
    + intros x Hx. unfold union, Elem in Hx. apply set_union_iff in Hx. destruct Hx; auto.
      assert (Hx' : Elem x (fv (open_at 0 y e))) by (apply fv_open_inv; auto).
      apply H6 in Hx'. destruct Hx' as [t Ht]. simpl in Ht. destruct Ht as [[E1 E2]|Ht].
      * subst. exfalso. apply Hy. right. auto.
      * exists t; auto.
  - auto.
Qed.

Lemma bound_inF_erase : forall g x t, bound_inF x t (erase_env g) -> in_env x g.
Proof.
  induction g; simpl; intros x0 t0 H; [contradiction|]. unfold in_env, Elem in *. simpl. unfold names_add.
  apply set_add_iff. destruct H as [[E1 E2]|H]; [left; auto| right; eapply IHg; eauto].
Qed.

Lemma wf_closed_lc : forall g t, WFtype g t ->
  match t with TRefn b ps => isLCP_at 1 ps /\ (forall x, Elem x (fvP ps) -> in_env x g) end.
Proof.
  destruct 1.
  - simpl. split; auto. intros x Hx. inversion Hx.
  - set (y := fresh (nms ++ fvP ps)).
    assert (Hy : ~ In y (nms ++ fvP ps)) by apply fresh_notin. rewrite in_app_iff in Hy.
    specialize (H1 y ltac:(unfold Elem; tauto)). unfold unbindP in H1.
    clearbody y. clear H H0. induction ps as [|p ps IH]; simpl; [split; auto; intros x Hx; inversion Hx|].
    inversion H1; subst. apply fj_fv_lc in H3. destruct H3 as [H3 H3'].
    destruct IH as [IH1 IH2]; auto.
    { intros Hc. apply Hy. destruct Hc; [left; auto| right; apply fvP_cons; auto]. }
    split; [split; auto|].
    + unfold isLC in H3. apply lc_open in H3. simpl in H3. auto.
    + intros x Hx. unfold union, Elem in Hx. apply set_union_iff in Hx. destruct Hx as [Hx|Hx]; auto.
      assert (Hx' : Elem x (fv (open_at 0 y p))) by (apply fv_open_inv; auto).
      apply H3' in Hx'. destruct Hx' as [t Ht]. simpl in Ht. destruct Ht as [[E1 E2]|Ht].
      * subst. exfalso. apply Hy. right. apply fvP_cons. auto.
      * eapply bound_inF_erase; eauto.
Qed.

Lemma wf_empty_closed : forall b ps, WFtype Empty (TRefn b ps) -> forall x, ~ Elem x (fvP ps).
Proof. intros. apply wf_closed_lc in H. destruct H as [_ H]. intros Hc. apply H in Hc. inversion Hc. Qed.

Lemma wf_lc : forall g b ps, WFtype g (TRefn b ps) -> isLCP_at 1 ps.
Proof. intros. apply wf_closed_lc in H. tauto. Qed.

(* ---------- environments ---------- *)
Fixpoint Fresh (g : env) : Prop :=
  match g with
  | Empty => True
  | Cons x t g' => ~ Elem x (free t) /\ (forall z t', bound_in z t' g' -> ~ Elem x (free t')) /\ Fresh g'
  end.

Lemma in_env_cons : forall x y t g, in_env x (Cons y t g) <-> x = y \/ in_env x g.
Proof. intros. unfold in_env, Elem. simpl. unfold names_add. rewrite set_add_iff. tauto. Qed.

Lemma bound_in_env : forall x t g, bound_in x t g -> in_env x g.
Proof.
  induction g; simpl; intros H; [contradiction|]. apply in_env_cons.
  destruct H as [[E1 E2]|H]; auto.
Qed.

Lemma wfenv_bound_closed : forall g, WFEnv g -> forall x t, bound_in x t g -> forall z, Elem z (free t) -> in_env z g.
Proof.
  induction 1; simpl; intros x0 t0 H2 z Hz; [contradiction|]. apply in_env_cons. right.
  destruct H2 as [[E1 E2]|H2].
  - subst. destruct t as [b ps]. apply wf_closed_lc in H1. destruct H1 as [_ H1]. apply H1. auto.
  - eapply IHWFEnv; eauto.
Qed.

Lemma wfenv_fresh : forall g, WFEnv g -> Fresh g.
Proof.
  induction 1; simpl; auto. split; [|split]; auto.
  - intros Hc. apply H0. destruct t as [b ps]. apply wf_closed_lc in H1. destruct H1 as [_ H1]. auto.
  - intros z t' Hb Hc. apply H0. eapply wfenv_bound_closed; eauto.
Qed.

Lemma denv_valsub : forall g th, DenotesEnv g th -> ValSub th.
Proof. induction 1; simpl; auto. split; auto. eapply denotes_value; eauto. Qed.

Lemma tsubFV_notin : forall t x u, ~ Elem x (free t) -> tsubFV x u t = t.
Proof. intros [b ps] x u H. simpl. rewrite psubFV_notin; auto. Qed.

Lemma denv_lookup : forall g th, DenotesEnv g th -> Fresh g -> forall x t, bound_in x t g ->
  isValue (csubst th (FV x)) /\ Denotes (ctsubst th t) (csubst th (FV x)).
Proof.
  induction 1; simpl; intros HF x0 t0 Hb; [contradiction|]. destruct HF as [HF1 [HF2 HF3]].
  destruct Hb as [[E1 E2]|Hb].
  - subst. rewrite Nat.eqb_refl. rewrite csubst_value by (eapply denotes_value; eauto).
    rewrite tsubFV_notin; auto. split; auto. eapply denotes_value; eauto.
  - assert (x0 <> x) by (intros E; subst; apply H0; eapply bound_in_env; eauto).
    destruct (Nat.eqb_spec x x0); [congruence|].
    rewrite tsubFV_notin by (eapply HF2; eauto). auto.
Qed.

(* ---------- semantic subtyping ---------- *)
Lemma subtype_sem : forall g s t, Subtype g s t -> forall th v, DenotesEnv g th ->
  Denotes (ctsubst th s) v -> Denotes (ctsubst th t) v.
Proof.
  intros g s t H. inversion H as [g0 b1 b2 p1 p2 nms Hfj Himp]; subst. intros th v Hth Hd.
  rewrite ctsubst_refn in *. apply denotes_split in Hd. destruct Hd as [Hb Hp].
  assert (Hv : isValue v) by (eapply denotes_value; eauto).
  assert (Hvs : ValSub th) by (eapply denv_valsub; eauto).
  set (y := fresh (nms ++ binds g ++ fvP p1 ++ fvP p2)).
  assert (Hy : ~ In y (nms ++ binds g ++ fvP p1 ++ fvP p2)) by apply fresh_notin.
  rewrite !in_app_iff in Hy.
  specialize (Himp y ltac:(unfold Elem; tauto)). inversion Himp as [g1 q1 q2 Himp']; subst.
  assert (Hth' : DenotesEnv (Cons y (TRefn b1 PEmpty) g) (CCons y v th)).
  { apply DExt; auto. rewrite ctsubst_refn, cpsubst_nil. auto. }
  specialize (Himp' _ Hth'). simpl in Himp'. unfold unbindP in Himp'.
  rewrite !psubFV_open in Himp' by (unfold Elem; tauto).
  rewrite !cpsubst_psubBV, csubst_value in Himp' by auto.
  apply denotes_join; auto. econstructor; eauto.
Qed.

(* ---------- closedness of method signatures ---------- *)
Lemma mtype_closed : forall m C ps t rt, mtype(m, C) = ps ~> t ~> rt ->
  (forall x, ~ Elem x (fvP ps)) /\ free t = empty /\ free rt = empty.
Proof.
  induction 1; auto.
  apply cok' in H. destruct H as [HM _]. destruct (find_spec _ _ _ H0) as [_ Hin].
  rewrite Forall_forall in HM. apply HM in Hin. apply MType_OK_inv in Hin.
  destruct Hin as [_ [Hwf [_ [_ [H1 H2]]]]]. split; auto. eapply wf_empty_closed; eauto.
Qed.

Lemma mtypei_closed : forall m I ps t rt, mtypei(m, I) = ps ~> t ~> rt ->
  (forall x, ~ Elem x (fvP ps)) /\ free t = empty /\ free rt = empty.
Proof.
  destruct 1. apply iok in H. apply IType_OK_props in H. destruct (find_spec _ _ _ H0) as [_ Hin].
  rewrite Forall_forall in H. apply H in Hin. apply MType_OK_I_inv in Hin.
  destruct Hin as [Hwf [H1 H2]]. split; auto. eapply wf_empty_closed; eauto.
Qed.

(* ---------- counted evaluation ---------- *)
Inductive stepsN : nat -> expr -> expr -> Prop :=
| sN0 : forall e, stepsN 0 e e
| sNS : forall n a b c, Step a b -> stepsN n b c -> stepsN (S n) a c.

Lemma stepsN_evals : forall n a b, stepsN n a b -> EvalsTo a b.
Proof. induction 1; econstructor; eauto. Qed.
Lemma evals_stepsN : forall a b, EvalsTo a b -> exists n, stepsN n a b.
Proof. induction 1. exists 0; constructor. destruct IHEvalsTo as [n Hn]. exists (S n); econstructor; eauto. Qed.
Lemma stepsN_value : forall n v w, isValue v -> stepsN n v w -> w = v.
Proof. intros. inversion H0; subst; auto. nostep. Qed.

Lemma dec_un : forall k o a v, stepsN k (ExpUnOp o a) v -> isValue v -> exists b, v = Bc b.
Proof.
  induction k; intros o a v H Hv; inversion H; subst; [simpl in Hv; contradiction|].
  inversion H1; subst; eauto.
  destruct (udelta_bc _ _ pf) as [b E]. rewrite E in H2. apply stepsN_value in H2; simpl; eauto.
Qed.

Lemma dec_bin : forall k o a1 a2 v, stepsN k (ExpBinOp o a1 a2) v -> isValue v -> exists b, v = Bc b.
Proof.
  induction k; intros o a1 a2 v H Hv; inversion H; subst; [simpl in Hv; contradiction|].
  inversion H1; subst; eauto.
  destruct (bdelta_bc _ _ _ pf) as [b E]. rewrite E in H2. apply stepsN_value in H2; simpl; eauto.
Qed.

Lemma dec_fld : forall k a f v, stepsN k (ExpFieldAccess a f) v -> isValue v ->
  exists k1 v1 k2 r, k1 + S k2 <= k /\ stepsN k1 a v1 /\ isValue v1 /\
    Step (ExpFieldAccess v1 f) r /\ stepsN k2 r v.
Proof.
  induction k; intros a f v H Hv; inversion H; subst; [simpl in Hv; contradiction|].
  inversion H1; subst.
  - exists 0, (ExpNew C es), k, b. repeat split; auto; try lia. constructor.
  - destruct (IHk _ _ _ H2 Hv) as [k1 [v1 [k2 [r [Hk [S1 [Hv1 [S2 S3]]]]]]]].
    exists (S k1), v1, k2, r. repeat split; auto; try lia. econstructor; eauto.
Qed.

Lemma dec_inv : forall k a m b v, stepsN k (ExpMethodInvoc a m b) v -> isValue v ->
  exists k1 v1 k2 v2 k3 r, k1 + k2 + S k3 <= k /\ stepsN k1 a v1 /\ isValue v1 /\
    stepsN k2 b v2 /\ isValue v2 /\ Step (ExpMethodInvoc v1 m v2) r /\ stepsN k3 r v.
Proof.
  induction k; intros a m b0 v H Hv; inversion H; subst; [simpl in Hv; contradiction|].
  inversion H1; subst.
  - destruct (IHk _ _ _ _ H2 Hv) as [k1 [v1 [k2 [v2 [k3 [r [Hk [S1 [Hv1 [S2 [Hv2 [S3 S4]]]]]]]]]]]].
    exists (S k1), v1, k2, v2, k3, r. repeat split; auto; try lia. econstructor; eauto.
  - destruct (IHk _ _ _ _ H2 Hv) as [k1 [v1 [k2 [v2 [k3 [r [Hk [S1 [Hv1 [S2 [Hv2 [S3 S4]]]]]]]]]]]].
    exists k1, v1, (S k2), v2, k3, r. repeat split; auto; try lia. econstructor; eauto.
  - exists 0, (ExpNew C es), 0, b0, k. eexists.
    split; [lia|]. split; [constructor|]. split; auto. split; [constructor|]. split; auto. split; eauto.
Qed.

Lemma dec_let : forall k a b v, stepsN k (ExpLet a b) v -> isValue v ->
  exists k1 v1 k2, k1 + S k2 <= k /\ stepsN k1 a v1 /\ isValue v1 /\ stepsN k2 (subBV v1 b) v.
Proof.
  induction k; intros a b0 v H Hv; inversion H; subst; [simpl in Hv; contradiction|].
  inversion H1; subst.
  - destruct (IHk _ _ _ H2 Hv) as [k1 [v1 [k2 [Hk [S1 [Hv1 S2]]]]]].
    exists (S k1), v1, k2. repeat split; auto; try lia. econstructor; eauto.
  - exists 0, a, k. repeat split; auto; try lia. constructor.
Qed.

Lemma dec_new : forall k C es v, stepsN k (ExpNew C es) v -> isValue v ->
  exists vs, v = ExpNew C vs /\ Forall2 (fun e w => exists k', k' <= k /\ stepsN k' e w) es vs.
Proof.
  induction k; intros C es v H Hv; inversion H; subst.
  - exists es. split; auto. apply Forall2_nth. split; auto. intros i a b H1 H2.
    rewrite H1 in H2. inversion H2; subst. exists 0. split; auto. constructor.
  - inversion H1 as [| | | | | | | | | |C0 ei' es0 es' ei i Sei Hei Hei' Hoth Hlen| |]; subst.
    destruct (IHk _ _ _ H2 Hv) as [vs [E Hf]]. exists vs. split; auto.
    apply Forall2_nth in Hf. destruct Hf as [Hl Hf]. apply Forall2_nth. split; [lia|].
    intros j a w Ha Hw. destruct (Nat.eq_dec j i).
    + subst j. rewrite Hei in Ha. inversion Ha; subst.
      destruct (Hf i ei' w Hei' Hw) as [k' [Hk' Sk']]. exists (S k'). split; [lia|]. econstructor; eauto.
    + rewrite Hoth in Ha by auto. destruct (Hf j a w Ha Hw) as [k' [Hk' Sk']]. exists k'. split; auto.
Qed.

(* ---------- equality predicates ---------- *)
Lemma veq_refl : forall v, isValue v -> veq v v = true.
Proof.
  induction v using expr_ind'; intros Hv; try (simpl in Hv; contradiction).
  - simpl. apply eqb_reflx.
  - simpl. apply Z.eqb_refl.
  - apply isValue_new in Hv. simpl. rewrite Nat.eqb_refl. simpl.
    induction es as [|a es IH]; auto. inversion H; subst. inversion Hv; subst.
    rewrite H2; auto.
Qed.

Lemma eq_true_of : forall E w, EvalsTo E w -> isValue w -> EvalsTo (ExpBinOp Eq E w) (Bc true).
Proof.
  intros. eapply evals_trans. apply evals_bin1; eauto.
  apply evals_step. replace (Bc true) with (bdelta Eq w w (isCpt_Eq w w H0 H0)).
  apply EBinOp3; auto. simpl. rewrite veq_refl; auto.
Qed.

Lemma self_pred : forall E v b ps, isLC E -> EvalsTo E v -> isValue v -> Denotes (TRefn b ps) v ->
  Denotes (TRefn b (PCons (ExpBinOp Eq E (BV 0)) ps)) v.
Proof.
  intros. apply denotes_split in H2. destruct H2. apply denotes_join; auto.
  unfold psubBV. simpl. rewrite (subBV_lc E 0) by (auto; lia). constructor; auto.
  apply eq_true_of; auto.
Qed.

(* ---------- type-level substitution identities ---------- *)
Lemma ct1_open : forall y v1 t, ~ Elem y (free t) ->
  ctsubst (CCons y v1 CEmpty) (openT_at 0 y t) = tsubBV v1 t.
Proof. intros y v1 [b ps] H. simpl in *. rewrite psubFV_open; auto. Qed.

Lemma ct2_open : forall y y' v1 v2 t, y <> y' -> ~ Elem y (free t) -> ~ Elem y' (free t) ->
  isValue v1 -> isValue v2 ->
  ctsubst (CCons y' v2 (CCons y v1 CEmpty)) (openT_at 1 y (openT_at 0 y' t)) = tsubBV_at 1 v1 (tsubBV v2 t).
Proof. intros y y' v1 v2 [b ps] H1 H2 H3 H4 H5. simpl in *. rewrite (psubFV2_open2 ps y y' v1 v2 1); auto. Qed.

Lemma c2_open : forall y y' v1 v2 e, y <> y' -> ~ Elem y (fv e) -> ~ Elem y' (fv e) ->
  isValue v1 -> isValue v2 ->
  csubst (CCons y' v2 (CCons y v1 CEmpty)) (open_at 1 y (open_at 0 y' e)) = subBV_at 1 v1 (subBV v2 e).
Proof. intros. simpl. apply (subFV2_open2 e y y' v1 v2 0); auto. Qed.

(* ---------- soundness statements ---------- *)
Definition PS (n : nat) (g : env) (e : expr) (t : type) : Prop :=
  forall th k v, Fresh g -> DenotesEnv g th -> stepsN k (csubst th e) v -> k <= n -> isValue v ->
    Denotes (ctsubst th t) v.

Definition Sound (n : nat) : Prop := forall g e t, Hastype g e t -> PS n g e t.

Definition Sem (n : nat) (X : ClassName) (body : expr) (ps : preds) (t rt : type) : Prop :=
  forall C1 es v2 v k, PC C1 X -> Denotes (TRefn (TNom (TClass C1)) PEmpty) (ExpNew C1 es) ->
    PEvalsTrue (psubBV (ExpNew C1 es) ps) -> Denotes (tsubBV (ExpNew C1 es) t) v2 ->
    stepsN k (subBV_at 1 (ExpNew C1 es) (subBV v2 body)) v -> k < n -> isValue v ->
    Denotes (tsubBV_at 1 (ExpNew C1 es) (tsubBV v2 rt)) v.

Lemma sem_mono : forall n X Y body ps t rt, PC Y X -> Sem n X body ps t rt -> Sem n Y body ps t rt.
Proof. unfold Sem. intros. eapply H0; eauto. eapply PC_trans; eauto. Qed.

Lemma not_in_empty_env : forall y, ~ in_env y Empty.
Proof. intros y H. inversion H. Qed.

Lemma sem_weaken : forall n Xd Y body psA tA rtA psB tB rtB,
  Subtype Empty (TRefn (TNom (TClass Xd)) psB) (TRefn (TNom (TClass Xd)) psA) ->
  subtype_under (TRefn (TNom (TClass Xd)) psB) tB tA ->
  subtype_under2 (TRefn (TNom (TClass Xd)) psB) tB rtA rtB ->
  PC Y Xd -> Sem n Y body psA tA rtA -> Sem n Y body psB tB rtB.
Proof.
  intros n Xd Y body psA tA rtA psB tB rtB Hs1 Hs2 Hs3 HY HA.
  unfold Sem. intros C1 es v2 v k HPC Hb Hps Ht Hst Hk Hv.
  set (v1 := ExpNew C1 es) in *.
  assert (Hv1 : isValue v1) by (eapply denotes_value; eauto).
  assert (Hv2 : isValue v2) by (eapply denotes_value; eauto).
  assert (HX : Denotes (TRefn (TNom (TClass Xd)) PEmpty) v1)
    by (apply denotes_upcast_class; auto; eapply PC_trans; eauto).
  assert (HB : Denotes (TRefn (TNom (TClass Xd)) psB) v1) by (apply denotes_join; auto).
  (* receiver *)
  assert (HpsA : PEvalsTrue (psubBV v1 psA)).
  { pose proof (subtype_sem _ _ _ Hs1 CEmpty v1 DEmp HB) as H. simpl in H.
    apply denotes_split in H. tauto. }
  destruct tA as [bA qA]; destruct tB as [bB qB]; destruct rtA as [cA rA]; destruct rtB as [cB rB].
  set (L := fvP qA ++ fvP qB ++ fvP rA ++ fvP rB).
  set (y := fresh L). set (y' := fresh (y :: L)).
  assert (Hy : ~ In y L) by apply fresh_notin.
  assert (Hy' : ~ In y' (y :: L)) by apply fresh_notin.
  unfold L in *. simpl in Hy'. rewrite !in_app_iff in Hy, Hy'.
  assert (Hyy : y <> y') by (intros E; apply Hy'; auto).
  assert (Hth1 : DenotesEnv (Cons y (TRefn (TNom (TClass Xd)) psB) Empty) (CCons y v1 CEmpty)).
  { apply DExt; [constructor| apply not_in_empty_env| simpl; auto]. }
  (* argument *)
  assert (HtA : Denotes (tsubBV v1 (TRefn bA qA)) v2).
  { pose proof (subtype_sem _ _ _ (Hs2 y) _ v2 Hth1) as H.
    rewrite !ct1_open in H by (simpl; unfold Elem, set_In; tauto). auto. }
  (* result *)
  pose proof (HA C1 es v2 v k HPC Hb HpsA HtA Hst Hk Hv) as HrA.
  assert (Hth2 : DenotesEnv (Cons y' (openT_at 0 y (TRefn bB qB)) (Cons y (TRefn (TNom (TClass Xd)) psB) Empty))
                   (CCons y' v2 (CCons y v1 CEmpty))).
  { constructor; auto.
    - rewrite in_env_cons. intros [E|E]; [congruence| apply not_in_empty_env in E; auto].
    - rewrite ct1_open by (simpl; unfold Elem, set_In; tauto). auto. }
  pose proof (subtype_sem _ _ _ (Hs3 y y' Hyy) _ v Hth2) as H.
  rewrite !ct2_open in H by (simpl; unfold Elem, set_In; tauto). auto.
Qed.

Lemma body_sem : forall n C rt m ps t e, (forall k, k < n -> Sound k) ->
  MType_OK C (MDefn (MDecl rt m ps t) e) -> Sem n C e ps t rt.
Proof.
  intros n C rt m ps t e IH Hok. apply MType_OK_inv in Hok.
  destruct Hok as [_ [Hwf [Hty [Hfv [Ht Hrt]]]]].
  pose proof (wf_empty_closed _ _ Hwf) as Hps.
  unfold Sem. intros C1 es v2 v k HPC Hb Hpe Ht2 Hst Hk Hv.
  set (v1 := ExpNew C1 es) in *.
  assert (Hv1 : isValue v1) by (eapply denotes_value; eauto).
  assert (Hv2 : isValue v2) by (eapply denotes_value; eauto).
  pose proof (free_empty _ Ht) as Ht'. pose proof (free_empty _ Hrt) as Hrt'.
  assert (He : forall x, ~ Elem x (fv e)) by (intros x; rewrite Hfv; intros Hc; inversion Hc).
  specialize (Hty 0 1 ltac:(lia)).
  assert (Hf1 : ~ Elem 1 (free (openT_at 0 0 t))).
  { destruct t as [bt qt]. simpl. intros Hc. apply fvP_open in Hc. destruct Hc as [Hc|Hc]; [lia|].
    apply (Ht' 1). exact Hc. }
  assert (HF : Fresh (Cons 1 (openT_at 0 0 t) (Cons 0 (TRefn (TNom (TClass C)) ps) Empty))).
  { simpl. split; [exact Hf1|]. split; [intros z t' [[E1 E2]|[]]; subst; apply Hps|].
    split; [apply Hps|]. split; [intros z t' []|]. exact I. }
  assert (Hth : DenotesEnv (Cons 1 (openT_at 0 0 t) (Cons 0 (TRefn (TNom (TClass C)) ps) Empty))
                  (CCons 1 v2 (CCons 0 v1 CEmpty))).
  { constructor.
    - constructor; [constructor| apply not_in_empty_env|]. simpl.
      apply denotes_join; auto. apply denotes_upcast_class; auto.
    - rewrite in_env_cons. intros [E|E]; [lia| apply not_in_empty_env in E; auto].
    - rewrite ct1_open; auto. }
  pose proof (IH k Hk _ _ _ Hty _ k v HF Hth) as H.
  rewrite ct2_open in H by auto. apply H; auto.
  rewrite c2_open; auto.
Qed.

Lemma chain : forall n m X K, PC X K -> forall Y body sX1 sX2 sX3 sK1 sK2 sK3,
  PC Y X -> mtype(m, X) = sX1 ~> sX2 ~> sX3 -> mtype(m, K) = sK1 ~> sK2 ~> sK3 ->
  Sem n Y body sX1 sX2 sX3 -> Sem n Y body sK1 sK2 sK3.
Proof.
  intros n m X K H. induction H; intros Y body sX1 sX2 sX3 sK1 sK2 sK3 HY HX HK HS.
  - destruct (mtype_fun _ _ _ _ _ HX _ _ _ HK) as [E1 [E2 E3]]. subst. auto.
  - destruct (mtype_exists_sub _ _ H0 _ _ _ _ HK) as [d1 [d2 [d3 Hd]]].
    assert (HYD : PC Y D) by (eapply PC_trans; eauto; econstructor; eauto; constructor).
    inversion HX; subst; find_eq.
    + pose proof (cok' _ _ _ _ _ _ _ _ H) as [HM _].
      match goal with Hm : find m _ = Some _ |- _ => destruct (find_spec _ _ _ Hm) as [_ Hin] end.
      rewrite Forall_forall in HM. apply HM in Hin.
      apply MType_OK_inv in Hin. destruct Hin as [[D' [Is' [Fs' [nd' [K' [Ms' [ndm' [Hf Hov]]]]]]]] _].
      find_eq. destruct (Hov _ _ _ Hd) as [O1 [O2 O3]].
      eapply IHPC; eauto. eapply sem_weaken; eauto.
    + eapply IHPC; eauto.
Qed.

Lemma dispatch : forall n m C1 body, (forall k, k < n -> Sound k) -> mbody(m, C1) = body ->
  forall K s1 s2 s3, PC C1 K -> mtype(m, K) = s1 ~> s2 ~> s3 -> Sem n C1 body s1 s2 s3.
Proof.
  intros n m C1 body IH H. induction H; intros K0 s1 s2 s3 HP HK.
  - assert (Hm : mtype(m, C) = ps ~> t ~> rt) by (eapply mty_ok; eauto).
    pose proof H as Hc. apply cok' in Hc. destruct Hc as [HM _].
    destruct (find_spec _ _ _ H0) as [_ Hin]. rewrite Forall_forall in HM. apply HM in Hin.
    eapply chain; eauto. constructor. eapply body_sem; eauto.
  - assert (HCD : PC C D) by (econstructor; eauto; constructor).
    inversion HP; subst.
    + inversion HK; subst; find_eq; [congruence|].
      eapply sem_mono; eauto. eapply IHm_body; eauto. constructor.
    + find_eq. eapply sem_mono; eauto.
Qed.

(* ---------- main soundness: one lemma per typing rule ---------- *)
Fixpoint envfv (g : env) : list vname :=
  match g with Empty => nil | Cons x t g' => free t ++ envfv g' end.

Lemma envfv_bound : forall g z t x, bound_in z t g -> Elem x (free t) -> In x (envfv g).
Proof.
  induction g; simpl; intros z t0 x0 H1 H2; [contradiction|]. apply in_app_iff.
  destruct H1 as [[E1 E2]|H1]; [subst; left; auto| right; eauto].
Qed.

Lemma case_bc : forall n g b, PS n g (Bc b) (tybc b).
Proof.
  unfold PS. intros n g b th k v HF Hth Hs Hk Hv.
  rewrite csubst_bc in Hs. apply stepsN_value in Hs; [|simpl; auto]. subst v.
  unfold tybc. rewrite ctsubst_refn, cpsubst_cons, cpsubst_nil, csubst_bin, csubst_bc, csubst_bv.
  apply self_pred; [simpl; auto| constructor| simpl; auto| ]. constructor. constructor.
Qed.

Lemma case_ic : forall n g m, PS n g (Ic m) (tyic m).
Proof.
  unfold PS. intros n g m th k v HF Hth Hs Hk Hv.
  rewrite csubst_ic in Hs. apply stepsN_value in Hs; [|simpl; auto]. subst v.
  unfold tyic. rewrite ctsubst_refn, cpsubst_cons, cpsubst_nil, csubst_bin, csubst_ic, csubst_bv.
  apply self_pred; [simpl; auto| constructor| simpl; auto| ]. constructor. constructor.
Qed.

Lemma case_un : forall n g e op, isLC e -> PS n g (ExpUnOp op e) (tsubBV e (ty' op)).
Proof.
  unfold PS. intros n g e op Hlc th k v HF Hth Hs Hk Hv.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  rewrite csubst_un in Hs. destruct (dec_un _ _ _ _ Hs Hv) as [b Eb]. subst v. destruct op.
  unfold tsubBV, ty', refn_pred. simpl.
  rewrite ctsubst_refn, cpsubst_cons, cpsubst_nil, csubst_bin, csubst_un, csubst_bv.
  apply self_pred.
  - unfold isLC. simpl. apply csubst_lc; auto.
  - eapply stepsN_evals; eauto.
  - simpl; auto.
  - constructor. constructor.
Qed.

Lemma case_bin : forall n g e1 e2 op, isLC e1 -> isLC e2 ->
  PS n g (ExpBinOp op e1 e2) (tsubBV_at 1 e1 (tsubBV e2 (ty'2 op))).
Proof.
  unfold PS. intros n g e1 e2 op Hlc1 Hlc2 th k v HF Hth Hs Hk Hv.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  rewrite csubst_bin in Hs. destruct (dec_bin _ _ _ _ _ Hs Hv) as [b Eb]. subst v.
  destruct op; unfold tsubBV, ty'2, refn_pred2; simpl; rewrite (subBV_lc e2 0) by (auto; lia);
    rewrite ctsubst_refn, cpsubst_cons, cpsubst_nil, !csubst_bin, csubst_bv;
    (apply self_pred; [unfold isLC; simpl; split; apply csubst_lc; auto
                      | eapply stepsN_evals; eauto | simpl; auto | constructor; constructor]).
Qed.

Lemma case_var : forall n g x t, bound_in x t g -> PS n g (FV x) (self t (FV x)).
Proof.
  unfold PS. intros n g x t Hb th k v HF Hth Hs Hk Hv.
  destruct (denv_lookup _ _ Hth HF _ _ Hb) as [Hw Hd].
  apply stepsN_value in Hs; auto. subst v.
  destruct t as [b ps]. simpl self. unfold eqlPred. rewrite ctsubst_refn, cpsubst_cons, csubst_bin, csubst_bv.
  rewrite ctsubst_refn in Hd. apply self_pred; auto.
  - apply value_lc; auto.
  - constructor.
Qed.

Lemma case_sub : forall n g e s t, PS n g e s -> Subtype g s t -> PS n g e t.
Proof.
  unfold PS. intros. eapply subtype_sem; eauto.
Qed.

Lemma closed_of_free : forall b q, free (TRefn b q) = empty -> forall x, ~ Elem x (fvP q).
Proof. intros. apply (free_empty _ H). Qed.

Lemma case_field : forall n g e f C Fs i fi ps, isLC e ->
  PS n g e (TRefn (TNom (TClass C)) ps) ->
  Reffields C Fs -> nth_error Fs i = Some fi -> ref fi = f ->
  PS n g (ExpFieldAccess e f) (self (tsubBV e (ReffieldType fi)) (ExpFieldAccess e f)).
Proof.
  unfold PS. intros n g e f C Fs i fi ps Hlc IH HFs Hi Hf th k v HF Hth Hs Hk Hv.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  assert (Hlc' : isLC (csubst th e)) by (apply csubst_lc; auto).
  rewrite csubst_fld in Hs.
  destruct (dec_fld _ _ _ _ Hs Hv) as [k1 [v1 [k2 [r [Hk' [S1 [Hv1 [S2 S3]]]]]]]].
  pose proof (IH th k1 v1 HF Hth S1 ltac:(lia) Hv1) as Hd1. rewrite ctsubst_refn in Hd1.
  pose proof (denotes_nom _ _ Hd1) as Hn. simpl in Hn.
  destruct Hn as [C1 [es [Fs1 [E1 [Hv1' [Hf1 [Hfd Hsub]]]]]]]. subst v1.
  apply sub_inv in Hsub. simpl in Hsub.
  destruct (Reffields_prefix _ _ Hsub _ _ Hf1 HFs) as [ext Eext]. subst Fs1.
  assert (Hi' : nth_error (Fs ++ ext) i = Some fi) by (rewrite nth_error_app1; auto; apply nth_error_Some; congruence).
  inversion S2 as [| | | | | | | | C0 Fs0 es0 fi0 eii i0 Hf0 Hi0 Hei Hv0 | e0 e0' f0 Hst | | |]; subst.
  2: { exfalso. eapply value_nostep; eauto. }
  assert (Fs0 = Fs ++ ext) by (eapply Reffields_fun; eauto). subst Fs0.
  match goal with H : _ = ref fi |- _ => rename H into Href end.
  assert (i0 = i) by (apply (nodup_ref_idx (Fs ++ ext) i0 i fi0 fi); auto; eapply Reffields_nodup; eauto).
  subst i0. rewrite Hi' in Hi0. inversion Hi0; subst fi0.
  assert (Hr_v : isValue r).
  { apply isValue_new in Hv1'. rewrite Forall_forall in Hv1'. apply Hv1'. eapply nth_error_In; eauto. }
  apply stepsN_value in S3; auto. subst v.
  apply Forall2_nth in Hfd. destruct Hfd as [_ Hfd].
  assert (Hdi : Denotes (tsubBV (ExpNew C1 es) (ReffieldType fi)) r).
  { apply (Hfd i); auto. rewrite !nth_error_map, Hi'. reflexivity. }
  pose proof (Reffields_closed _ _ HFs) as Hcl. rewrite Forall_forall in Hcl.
  specialize (Hcl fi ltac:(eapply nth_error_In; eauto)).
  destruct (ReffieldType fi) as [bf qf] eqn:Eft.
  pose proof (closed_of_free _ _ Hcl) as Hq.
  unfold tsubBV in *. simpl in Hdi |- *. unfold eqlPred.
  rewrite ctsubst_refn, cpsubst_cons, csubst_bin, csubst_fld, csubst_bv, cpsubst_psubBV, (cpsubst_closed _ qf) by auto.
  apply self_pred.
  - unfold isLC. simpl. auto.
  - eapply stepsN_evals; eauto.
  - auto.
  - apply denotes_split in Hdi. destruct Hdi as [Hb Hp]. apply denotes_join; auto.
    eapply PE_transfer1; [| exact Hp]. apply RP_subst; [| apply R_refl].
    apply RP_subst; [apply RP_refl|]. apply R_base; auto. eapply stepsN_evals; eauto.
Qed.

Lemma case_new : forall n g es Ts C Fs Us fs, Us = map ReffieldType Fs -> fs = map ref Fs ->
  Forall isLC es -> Reffields C Fs -> Forall2 (PS n g) es Ts ->
  Forall2 (Subtype g) Ts (map (tsubBV (ExpNew C es)) Us) ->
  PS n g (ExpNew C es) (self (TRefn (TNom (TClass C)) PEmpty) (ExpNew C es)).
Proof.
  unfold PS at 2. intros n g es Ts C Fs Us fs HUs Hfs Hlc HFs HIH HSub th k v HF Hth Hs Hk Hv.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  rewrite csubst_new in Hs. destruct (dec_new _ _ _ _ Hs Hv) as [vs [E Hf]]. subst v.
  set (es' := map (csubst th) es) in *.
  assert (Hlc' : isLC (ExpNew C es')).
  { unfold isLC. apply isLC_new. rewrite Forall_forall in *. intros x Hx.
    unfold es' in Hx. apply in_map_iff in Hx. destruct Hx as [y [E1 E2]]. subst. apply csubst_lc; auto.
    apply Hlc; auto. }
  assert (HE : EvalsTo (ExpNew C es') (ExpNew C vs)) by (eapply stepsN_evals; eauto).
  simpl self. unfold eqlPred.
  rewrite ctsubst_refn, cpsubst_cons, cpsubst_nil, csubst_bin, csubst_new, csubst_bv.
  apply self_pred; auto.
  apply Forall2_nth in Hf. destruct Hf as [Hl1 Hf].
  apply Forall2_nth in HIH. destruct HIH as [Hl2 HIH].
  apply Forall2_nth in HSub. destruct HSub as [Hl3 HSub].
  unfold es' in Hl1. rewrite length_map in Hl1. rewrite length_map, HUs, length_map in Hl3.
  econstructor; eauto. constructor.
  apply Forall2_nth. split; [rewrite !length_map; lia|].
  intros i T w HT Hw. rewrite !nth_error_map in HT.
  destruct (nth_error Fs i) as [fi|] eqn:Efi; simpl in HT; [| discriminate]. inversion HT; subst T.
  destruct (nth_error es i) as [ei|] eqn:Eei; [| apply nth_error_None in Eei; apply nth_lt in Hw; lia].
  destruct (nth_error Ts i) as [Ti|] eqn:ETi; [| apply nth_error_None in ETi; apply nth_lt in Eei; lia].
  assert (Hes' : nth_error es' i = Some (csubst th ei)) by (unfold es'; rewrite nth_error_map, Eei; auto).
  destruct (Hf i _ _ Hes' Hw) as [k' [Hk' Sk']].
  assert (Hw' : isValue w).
  { apply isValue_new in Hv. rewrite Forall_forall in Hv. apply Hv. eapply nth_error_In; eauto. }
  pose proof (HIH i ei Ti Eei ETi th k' w HF Hth Sk' ltac:(lia) Hw') as Hd.
  assert (HUi : nth_error (map (tsubBV (ExpNew C es)) Us) i = Some (tsubBV (ExpNew C es) (ReffieldType fi)))
    by (rewrite HUs, !nth_error_map, Efi; auto).
  pose proof (subtype_sem _ _ _ (HSub i Ti _ ETi HUi) _ _ Hth Hd) as Hd2.
  pose proof (Reffields_closed _ _ HFs) as Hcl. rewrite Forall_forall in Hcl.
  specialize (Hcl fi ltac:(eapply nth_error_In; eauto)).
  destruct (ReffieldType fi) as [bf qf] eqn:Eft.
  pose proof (closed_of_free _ _ Hcl) as Hq.
  unfold tsubBV in *. simpl in Hd2 |- *.
  rewrite ctsubst_refn, cpsubst_psubBV, (cpsubst_closed _ qf), csubst_new in Hd2 by auto.
  fold es' in Hd2.
  apply denotes_split in Hd2. destruct Hd2 as [Hb Hp]. apply denotes_join; auto.
  eapply PE_transfer2; [| exact Hp]. apply RP_subst; [| apply R_refl].
  apply RP_subst; [apply RP_refl|]. apply R_base; auto.
Qed.

Lemma case_let : forall n g e_x b e b' nms, WFtype g b' -> isLC (ExpLet e_x e) ->
  PS n g e_x b ->
  (forall y, ~ Elem y nms -> PS n (Cons y b g) (unbind y e) (unbindT y b')) ->
  PS n g (ExpLet e_x e) (self b' (ExpLet e_x e)).
Proof.
  unfold PS. intros n g e_x b e b' nms Hwf Hlc IH1 IH2 th k v HF Hth Hs Hk Hv.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  assert (Hlc' : isLC (csubst th (ExpLet e_x e))) by (apply csubst_lc; auto).
  assert (HE : EvalsTo (csubst th (ExpLet e_x e)) v) by (eapply stepsN_evals; eauto).
  rewrite csubst_let in Hs.
  destruct (dec_let _ _ _ _ Hs Hv) as [k1 [v1 [k2 [Hk' [S1 [Hv1 S2]]]]]].
  pose proof (IH1 th k1 v1 HF Hth S1 ltac:(lia) Hv1) as Hd1.
  destruct b' as [b0 q].
  set (y := fresh (nms ++ binds g ++ free b ++ fv e ++ fvP q ++ envfv g)).
  assert (Hy : ~ In y (nms ++ binds g ++ free b ++ fv e ++ fvP q ++ envfv g)) by apply fresh_notin.
  rewrite !in_app_iff in Hy.
  assert (HF' : Fresh (Cons y b g)).
  { simpl. split; [unfold Elem, set_In; tauto|]. split; auto.
    intros z t' Hb Hc. apply Hy. right; right; right; right; right. eapply envfv_bound; eauto. }
  assert (Hth' : DenotesEnv (Cons y b g) (CCons y v1 th)).
  { constructor; auto; unfold in_env, Elem, set_In; tauto. }
  assert (Hcs : csubst (CCons y v1 th) (unbind y e) = subBV v1 (csubst th e)).
  { simpl. unfold unbind. rewrite subFV_open by (unfold Elem, set_In; tauto).
    unfold subBV. rewrite csubst_subBV, csubst_value; auto. }
  pose proof (IH2 y ltac:(unfold Elem, set_In; tauto) (CCons y v1 th) k2 v HF' Hth') as Hd2.
  rewrite Hcs in Hd2. specialize (Hd2 S2 ltac:(lia) Hv).
  unfold unbindT in Hd2. simpl in Hd2.
  rewrite (openP_lc q 1) in Hd2 by (auto; eapply wf_lc; eauto).
  rewrite psubFV_notin in Hd2 by (unfold Elem, set_In; tauto).
  simpl self. unfold eqlPred.
  rewrite ctsubst_refn, cpsubst_cons, csubst_bin, csubst_bv.
  rewrite ctsubst_refn in Hd2.
  apply self_pred; auto.
Qed.


(* common tail of the two invocation cases *)
Lemma invoke_common : forall n g e1 e2 m t t' rt th k v,
  isLC e1 -> isLC e2 -> PS n g e2 t' -> Subtype g t' (tsubBV e1 t) ->
  free t = empty -> free rt = empty ->
  Fresh g -> DenotesEnv g th -> stepsN k (csubst th (ExpMethodInvoc e1 m e2)) v -> k <= n -> isValue v ->
  forall C1 es k1 k2 v2 k3 body,
  stepsN k1 (csubst th e1) (ExpNew C1 es) -> isValue (ExpNew C1 es) ->
  stepsN k2 (csubst th e2) v2 -> isValue v2 -> k1 + k2 + S k3 <= k ->
  stepsN k3 (subBV_at 1 (ExpNew C1 es) (subBV v2 body)) v ->
  (Denotes (tsubBV (ExpNew C1 es) t) v2 ->
   Denotes (tsubBV_at 1 (ExpNew C1 es) (tsubBV v2 rt)) v) ->
  Denotes (ctsubst th (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2))) v.
Proof.
  intros n g e1 e2 m t t' rt th k v Hlc1 Hlc2 IH2 Hst Ht Hrt HF Hth Hs Hk Hv
    C1 es k1 k2 v2 k3 body S1 Hv1 S2 Hv2 Hk' S4 Hsem.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  assert (Hlc1' : isLC (csubst th e1)) by (apply csubst_lc; auto).
  assert (Hlc2' : isLC (csubst th e2)) by (apply csubst_lc; auto).
  pose proof (IH2 th k2 v2 HF Hth S2 ltac:(lia) Hv2) as Hd2.
  pose proof (subtype_sem _ _ _ Hst _ _ Hth Hd2) as Hd2'.
  destruct t as [bt qt]. pose proof (closed_of_free _ _ Ht) as Hqt.
  destruct rt as [br qr]. pose proof (closed_of_free _ _ Hrt) as Hqr.
  unfold tsubBV in *. simpl in Hd2', Hsem |- *.
  rewrite ctsubst_refn, cpsubst_psubBV, (cpsubst_closed _ qt) in Hd2' by auto.
  assert (Hd3 : Denotes (TRefn bt (psubBV_at 1 (ExpNew C1 es) qt)) v2).
  { apply denotes_split in Hd2'. destruct Hd2' as [Hb Hp]. apply denotes_join; auto.
    eapply PE_transfer2; [| exact Hp]. apply RP_subst; [| apply R_refl].
    apply RP_subst; [apply RP_refl|]. apply R_base; auto. eapply stepsN_evals; eauto. }
  specialize (Hsem Hd3).
  unfold eqlPred. rewrite ctsubst_refn, cpsubst_cons, csubst_bin, csubst_inv, csubst_bv.
  rewrite !cpsubst_psubBV, (cpsubst_closed _ qr) by auto.
  rewrite csubst_inv in Hs.
  apply self_pred.
  - unfold isLC. simpl. auto.
  - eapply stepsN_evals; eauto.
  - auto.
  - apply denotes_split in Hsem. destruct Hsem as [Hb Hp]. apply denotes_join; auto.
    eapply PE_transfer1; [| exact Hp]. apply RP_subst; [| apply R_refl].
    apply RP_subst; [| apply R_base; auto; eapply stepsN_evals; eauto].
    apply RP_subst; [apply RP_refl|]. apply R_base; auto. eapply stepsN_evals; eauto.
Qed.

Lemma case_invok : forall n g e1 e2 m t t' rt C ps ps', (forall k, k < n -> Sound k) ->
  PS n g e1 (TRefn (TNom (TClass C)) ps') -> mtype(m, C) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TClass C)) ps') (TRefn (TNom (TClass C)) ps) ->
  PS n g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
  PS n g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Proof.
  intros n g e1 e2 m t t' rt C ps ps' IHn IH1 Hm Hsub1 IH2 Hst Hlc2 Hlc1.
  unfold PS. intros th k v HF Hth Hs Hk Hv.
  destruct (mtype_closed _ _ _ _ _ Hm) as [Hps [Ht Hrt]].
  pose proof Hs as Hs0. rewrite csubst_inv in Hs0.
  destruct (dec_inv _ _ _ _ _ Hs0 Hv) as [k1 [v1 [k2 [v2 [k3 [r [Hk' [S1 [Hv1 [S2 [Hv2 [S3 S4]]]]]]]]]]]].
  pose proof (IH1 th k1 v1 HF Hth S1 ltac:(lia) Hv1) as Hd1.
  pose proof (subtype_sem _ _ _ Hsub1 _ _ Hth Hd1) as Hd1'.
  rewrite ctsubst_refn, cpsubst_closed in Hd1' by auto.
  pose proof (denotes_nom _ _ Hd1') as Hn. simpl in Hn.
  destruct Hn as [C1 [es [Fs1 [E1 [Hv1' [Hf1 [Hfd Hsub]]]]]]]. subst v1.
  apply sub_inv in Hsub. simpl in Hsub.
  pose proof (denotes_class_base _ _ _ Hv1' Hf1 Hfd) as Hb.
  apply denotes_split in Hd1'. destruct Hd1' as [_ Hpe].
  inversion S3; subst; try nostep.
  match goal with Hmb : m_body m C1 ?body |- _ =>
    eapply (invoke_common n g e1 e2 m t t' rt th k v Hlc1 Hlc2 IH2 Hst Ht Hrt HF Hth Hs Hk Hv
             C1 es k1 k2 v2 k3 body); eauto;
    intros Hd3;
    pose proof (dispatch n m C1 body IHn Hmb C ps t rt Hsub Hm) as Hsem;
    apply (Hsem C1 es v2 v k3 (PC_refl C1) Hb Hpe Hd3); auto; lia
  end.
Qed.

Lemma case_invokI : forall n g e1 e2 m t t' rt Ii ps ps', (forall k, k < n -> Sound k) ->
  PS n g e1 (TRefn (TNom (TInterface Ii)) ps') -> mtypei(m, Ii) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TInterface Ii)) ps') (TRefn (TNom (TInterface Ii)) ps) ->
  PS n g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
  PS n g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Proof.
  intros n g e1 e2 m t t' rt Ii ps ps' IHn IH1 Hm Hsub1 IH2 Hst Hlc2 Hlc1.
  unfold PS. intros th k v HF Hth Hs Hk Hv.
  destruct (mtypei_closed _ _ _ _ _ Hm) as [Hps [Ht Hrt]].
  pose proof Hs as Hs0. rewrite csubst_inv in Hs0.
  destruct (dec_inv _ _ _ _ _ Hs0 Hv) as [k1 [v1 [k2 [v2 [k3 [r [Hk' [S1 [Hv1 [S2 [Hv2 [S3 S4]]]]]]]]]]]].
  pose proof (IH1 th k1 v1 HF Hth S1 ltac:(lia) Hv1) as Hd1.
  pose proof (subtype_sem _ _ _ Hsub1 _ _ Hth Hd1) as Hd1'.
  rewrite ctsubst_refn, cpsubst_closed in Hd1' by auto.
  pose proof (denotes_nom _ _ Hd1') as Hn. simpl in Hn.
  destruct Hn as [C1 [es [Fs1 [E1 [Hv1' [Hf1 [Hfd Hsub]]]]]]]. subst v1.
  apply sub_inv in Hsub. simpl in Hsub.
  destruct Hsub as [Cx [D [Is [Fs [nd [K [Ms [ndm [i [HPC [Hfx Hi]]]]]]]]]]].
  destruct (cok' _ _ _ _ _ _ _ _ Hfx) as [_ [_ Himpl]].
  specialize (Himpl i Ii Hi). apply Class_implemented_inv in Himpl.
  destruct Himpl as [iMs [nd' [HfI Himpl]]].
  assert (Hmi : find m iMs = Some (MDecl rt m ps t)).
  { inversion Hm; subst. find_eq. auto. }
  destruct (Himpl _ _ _ _ Hmi) as [Ds [D0 [ps'' [Hmx [O1 [O2 O3]]]]]].
  pose proof (denotes_class_base _ _ _ Hv1' Hf1 Hfd) as Hb.
  apply denotes_split in Hd1'. destruct Hd1' as [_ Hpe].
  inversion S3; subst; try nostep.
  match goal with Hmb : m_body m C1 ?body |- _ =>
    eapply (invoke_common n g e1 e2 m t t' rt th k v Hlc1 Hlc2 IH2 Hst Ht Hrt HF Hth Hs Hk Hv
             C1 es k1 k2 v2 k3 body); eauto;
    intros Hd3;
    pose proof (sem_weaken n Cx C1 body ps'' Ds D0 ps t rt O1 O2 O3 HPC
                  (dispatch n m C1 body IHn Hmb Cx ps'' Ds D0 HPC Hmx)) as Hsem;
    apply (Hsem C1 es v2 v k3 (PC_refl C1) Hb Hpe Hd3); auto; lia
  end.
Qed.

Lemma sound_all : forall n, Sound n.
Proof.
  intros n. induction n as [n IHn] using lt_wf_ind.
  unfold Sound. intros g e t H. induction H using Hastype_ind'.
  - apply case_bc.
  - apply case_ic.
  - apply case_un; auto.
  - apply case_bin; auto.
  - apply case_var; auto.
  - eapply case_invok; eauto.
  - eapply case_invokI; eauto.
  - eapply case_field; eauto.
  - eapply case_new; eauto.
  - eapply case_let; eauto. eapply typing_lc. eapply TLet; eauto.
  - eapply case_sub; eauto.
Qed.

Theorem logical_soundness: forall (e e':expr) (t:type) g b ps,
  Hastype g e (TRefn b ps) -> WFEnv g -> Terminating g e -> LEntails g (psubBV e ps).
Proof.
  intros e e' t g b ps Ht Hwf Hterm. unfold LEntails. intros th Hth.
  pose proof (denv_valsub _ _ Hth) as Hvs.
  destruct (Hterm th Hth) as [v [Hev Hv]]. destruct (evals_stepsN _ _ Hev) as [n Hn].
  pose proof (sound_all n g e _ Ht th n v (wfenv_fresh _ Hwf) Hth Hn (le_n n) Hv) as Hd.
  rewrite ctsubst_refn in Hd. apply denotes_split in Hd. destruct Hd as [_ Hp].
  unfold psubBV in *. rewrite cpsubst_psubBV by auto.
  eapply PE_transfer1; [| exact Hp]. apply RP_subst; [apply RP_refl|].
  apply R_base; auto. apply csubst_lc; auto. apply (typing_lc _ _ _ Ht).
Qed.

