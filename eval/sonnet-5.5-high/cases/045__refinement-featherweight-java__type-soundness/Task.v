Require Import Definitions.Syntax Definitions.Semantics Definitions.Typing
  Definitions.CTSanity.
Require Import Lia Arith List ZArith Bool Lists.ListSet.
Require Import Definitions.FJTyping Definitions.SubDenotation Definitions.Names.
Require Import RFJ.Lists RFJ.Utils.Referable.
Section ExprInd.
Variable P : expr -> Prop.
Hypothesis Hbc : forall b, P (Bc b).
Hypothesis Hic : forall n, P (Ic n).
Hypothesis Hbv : forall i, P (BV i).
Hypothesis Hfv : forall x, P (FV x).
Hypothesis Hun : forall o e, P e -> P (ExpUnOp o e).
Hypothesis Hbin : forall o e1 e2, P e1 -> P e2 -> P (ExpBinOp o e1 e2).
Hypothesis Hfa : forall e f, P e -> P (ExpFieldAccess e f).
Hypothesis Hmi : forall e1 m e2, P e1 -> P e2 -> P (ExpMethodInvoc e1 m e2).
Hypothesis Hnew : forall c es, Forall P es -> P (ExpNew c es).
Hypothesis Hlet : forall e1 e2, P e1 -> P e2 -> P (ExpLet e1 e2).
Fixpoint expr_ind' (e:expr) : P e :=
  match e with
  | Bc b => Hbc b
  | Ic n => Hic n
  | BV i => Hbv i
  | FV x => Hfv x
  | ExpUnOp o e1 => Hun o e1 (expr_ind' e1)
  | ExpBinOp o e1 e2 => Hbin o e1 e2 (expr_ind' e1) (expr_ind' e2)
  | ExpFieldAccess e1 f => Hfa e1 f (expr_ind' e1)
  | ExpMethodInvoc e1 m e2 => Hmi e1 m e2 (expr_ind' e1) (expr_ind' e2)
  | ExpNew c es => Hnew c es
      ((fix go (l : list expr) : Forall P l :=
          match l with
          | nil => Forall_nil _
          | x :: xs => Forall_cons _ (expr_ind' x) (go xs)
          end) es)
  | ExpLet e1 e2 => Hlet e1 e2 (expr_ind' e1) (expr_ind' e2)
  end.
End ExprInd.

Lemma open_new j y c es : open_at j y (ExpNew c es) = ExpNew c (map (open_at j y) es).
Proof. reflexivity. Qed.

Lemma subFV_new x w c es : subFV x w (ExpNew c es) = ExpNew c (map (subFV x w) es).
Proof. reflexivity. Qed.

Lemma subBV_new j w c es : subBV_at j w (ExpNew c es) = ExpNew c (map (subBV_at j w) es).
Proof. reflexivity. Qed.

Lemma isValue_new c es : isValue (ExpNew c es) <-> Forall isValue es.
Proof.
  simpl. induction es as [|e es IH]; simpl.
  - split; intros; constructor.
  - split.
    + intros [H1 H2]. constructor; [exact H1 | apply IH; exact H2].
    + intros H. inversion H; subst. split; [assumption | apply IH; assumption].
Qed.

Lemma Elem_union x a b : Elem x (union a b) <-> Elem x a \/ Elem x b.
Proof. unfold Elem, union. apply set_union_iff. Qed.

Lemma Elem_empty x : ~ Elem x empty.
Proof. unfold Elem, empty. simpl. tauto. Qed.

Lemma Elem_singleton x y : Elem x (singleton y) <-> y = x.
Proof.
  unfold Elem, singleton, empty. rewrite set_add_iff. simpl. split.
  - intros [H|H]; [auto | tauto].
  - intros H; auto.
Qed.

Lemma fv_new c es : fv (ExpNew c es) = fold_right (fun e acc => union (fv e) acc) empty es.
Proof. reflexivity. Qed.

Lemma fv_new_iff x c es : Elem x (fv (ExpNew c es)) <-> Exists (fun e => Elem x (fv e)) es.
Proof.
  rewrite fv_new. induction es as [|e es IH]; simpl.
  - split; [intros H; exfalso; exact (Elem_empty x H) | intros H; inversion H].
  - rewrite Elem_union. split.
    + intros [H|H]; [left; exact H | right; apply IH; exact H].
    + intros H. inversion H; subst; [left; assumption | right; apply IH; assumption].
Qed.

Lemma NF_value : forall e, isValue e -> forall z, ~ Elem z (fv e).
Proof.
  induction e using expr_ind'; intros HV z; try (simpl in HV; contradiction).
  - apply Elem_empty.
  - apply Elem_empty.
  - intros HE. apply fv_new_iff in HE. apply Exists_exists in HE.
    destruct HE as [e1 [Hin HE]].
    pose proof (proj1 (isValue_new _ _) HV) as HV'.
    rewrite Forall_forall in H, HV'.
    exact (H e1 Hin (HV' e1 Hin) z HE).
Qed.

Lemma open_value : forall e, isValue e -> forall j y, open_at j y e = e.
Proof.
  induction e using expr_ind'; intros HV j y; try (simpl in HV; contradiction).
  - reflexivity.
  - reflexivity.
  - rewrite open_new. f_equal.
    pose proof (proj1 (isValue_new _ _) HV) as HV'.
    rewrite Forall_forall in H, HV'.
    transitivity (map (fun x => x) es); [|apply map_id].
    apply map_ext_in. intros a Hin. exact (H a Hin (HV' a Hin) j y).
Qed.

Lemma nu_union z a b : ~ Elem z (union a b) -> ~ Elem z a /\ ~ Elem z b.
Proof. intros H. rewrite Elem_union in H. tauto. Qed.

Lemma sub_open_eq y w : forall e j, ~ Elem y (fv e) -> subFV y w (open_at j y e) = subBV_at j w e.
Proof.
  induction e using expr_ind'; intros j Hy.
  - reflexivity.
  - reflexivity.
  - simpl. destruct (j =? i); simpl; [rewrite Nat.eqb_refl; reflexivity | reflexivity].
  - simpl. destruct (y =? x) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst. exfalso. apply Hy. apply Elem_singleton. reflexivity.
  - simpl. f_equal. apply IHe. exact Hy.
  - apply nu_union in Hy. destruct Hy as [H1 H2]. simpl. f_equal; auto.
  - simpl. f_equal. apply IHe. exact Hy.
  - apply nu_union in Hy. destruct Hy as [H1 H2]. simpl. f_equal; auto.
  - rewrite open_new, subFV_new, subBV_new, map_map. f_equal.
    apply map_ext_in. intros a Hin. rewrite Forall_forall in H.
    apply (H a Hin j). intro HE. apply Hy. apply fv_new_iff. apply Exists_exists. eauto.
  - apply nu_union in Hy. destruct Hy as [H1 H2]. simpl. f_equal; auto.
Qed.

Lemma sub_open_commute y y2 w : y2 <> y -> isValue w ->
  forall e j, subFV y w (open_at j y2 e) = open_at j y2 (subFV y w e).
Proof.
  intros Hne Hw. induction e using expr_ind'; intros j.
  - reflexivity.
  - reflexivity.
  - simpl. destruct (j =? i) eqn:E; simpl.
    + destruct (y =? y2) eqn:E2; [apply Nat.eqb_eq in E2; subst; contradiction|reflexivity].
    + reflexivity.
  - simpl. destruct (y =? x) eqn:E; [symmetry; apply open_value; exact Hw | reflexivity].
  - simpl. f_equal. apply IHe.
  - simpl. f_equal; auto.
  - simpl. f_equal. apply IHe.
  - simpl. f_equal; auto.
  - rewrite open_new, subFV_new, subFV_new, open_new, map_map, map_map. f_equal.
    apply map_ext_in. intros a Hin. rewrite Forall_forall in H. apply H. exact Hin.
  - simpl. f_equal; auto.
Qed.

Lemma open_commute y y' : forall e p q, p <> q ->
  open_at p y (open_at q y' e) = open_at q y' (open_at p y e).
Proof.
  induction e using expr_ind'; intros p q Hne.
  - reflexivity.
  - reflexivity.
  - simpl. destruct (q =? i) eqn:E1; destruct (p =? i) eqn:E2; simpl.
    + apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. subst. contradiction.
    + rewrite ?E1, ?E2; reflexivity.
    + rewrite ?E1, ?E2; reflexivity.
    + rewrite ?E1, ?E2; reflexivity.
  - reflexivity.
  - simpl. f_equal. apply IHe. exact Hne.
  - simpl. f_equal; auto.
  - simpl. f_equal. apply IHe. exact Hne.
  - simpl. f_equal; auto.
  - rewrite !open_new, !map_map. f_equal.
    apply map_ext_in. intros a Hin. rewrite Forall_forall in H. apply H; auto.
  - simpl. f_equal; [apply IHe1 | apply IHe2]; lia.
Qed.

Lemma fv_bin o a b : fv (ExpBinOp o a b) = union (fv a) (fv b). Proof. reflexivity. Qed.
Lemma fv_inv a m b : fv (ExpMethodInvoc a m b) = union (fv a) (fv b). Proof. reflexivity. Qed.
Lemma fv_let a b : fv (ExpLet a b) = union (fv a) (fv b). Proof. reflexivity. Qed.

Lemma NF_subBV z w : ~ Elem z (fv w) ->
  forall e j, ~ Elem z (fv e) -> ~ Elem z (fv (subBV_at j w e)).
Proof.
  intros Hw. induction e using expr_ind'; intros j Hz.
  - exact Hz.
  - exact Hz.
  - simpl. destruct (j =? i); [exact Hw | exact Hz].
  - exact Hz.
  - simpl. apply IHe. exact Hz.
  - rewrite fv_bin in Hz. apply nu_union in Hz. destruct Hz as [H1 H2].
    cbn [subBV_at]. rewrite fv_bin, Elem_union. intros [h|h]; [apply (IHe1 j H1 h) | apply (IHe2 j H2 h)].
  - simpl. apply IHe. exact Hz.
  - rewrite fv_inv in Hz. apply nu_union in Hz. destruct Hz as [H1 H2].
    cbn [subBV_at]. rewrite fv_inv, Elem_union. intros [h|h]; [apply (IHe1 j H1 h) | apply (IHe2 j H2 h)].
  - rewrite subBV_new. intros HE. apply fv_new_iff in HE. apply Exists_exists in HE.
    destruct HE as [a [Hin HE]]. apply in_map_iff in Hin. destruct Hin as [b [<- Hin]].
    rewrite Forall_forall in H. apply (H b Hin j); [|exact HE].
    intro HE2. apply Hz. apply fv_new_iff. apply Exists_exists. eauto.
  - rewrite fv_let in Hz. apply nu_union in Hz. destruct Hz as [H1 H2].
    cbn [subBV_at]. rewrite fv_let, Elem_union. intros [h|h]; [apply (IHe1 j H1 h) | apply (IHe2 (j+1) H2 h)].
Qed.

Lemma SubClass_iface_src' a y : SubClass a y -> forall I, a = TInterface I -> y = TInterface I.
Proof.
  intros H. induction H; intros I0 E.
  - exact E.
  - exact (IHSubClass2 I0 (IHSubClass1 I0 E)).
  - discriminate E.
  - discriminate E.
Qed.

Lemma SubClass_iface_src I y : SubClass (TInterface I) y -> y = TInterface I.
Proof. intros H. exact (SubClass_iface_src' _ _ H I eq_refl). Qed.

Lemma FJSubtype_refl t : FJSubtype t t.
Proof. destruct t; try constructor. apply SubCRefl. Qed.

Lemma FJSubtype_trans a b c : FJSubtype a b -> FJSubtype b c -> FJSubtype a c.
Proof.
  intros H1 H2. inversion H1; subst; inversion H2; subst; try constructor; auto.
  eapply SubCTrans; eauto.
Qed.

Lemma inv_bc g b t : HasFJtype g (Bc b) t -> FJSubtype TBool t.
Proof.
  intros H. remember (Bc b) as e eqn:E. revert b E.
  induction H; intros b0 E; try discriminate E.
  - apply FJSubtype_refl.
  - eapply FJSubtype_trans; [eapply IHHasFJtype; exact E | exact H0].
Qed.

Lemma inv_ic g n t : HasFJtype g (Ic n) t -> FJSubtype TInt t.
Proof.
  intros H. remember (Ic n) as e eqn:E. revert n E.
  induction H; intros b0 E; try discriminate E.
  - apply FJSubtype_refl.
  - eapply FJSubtype_trans; [eapply IHHasFJtype; exact E | exact H0].
Qed.

Lemma inv_bv g i t : HasFJtype g (BV i) t -> False.
Proof.
  intros H. remember (BV i) as e eqn:E. revert i E.
  induction H; intros b0 E; try discriminate E.
  eapply IHHasFJtype; exact E.
Qed.

Lemma inv_fv g x t : HasFJtype g (FV x) t -> exists b, bound_inF x b g /\ FJSubtype b t.
Proof.
  intros H. remember (FV x) as e eqn:E. revert x E.
  induction H; intros x0 E; try discriminate E.
  - injection E as <-. exists b. split; [assumption | apply FJSubtype_refl].
  - destruct (IHHasFJtype x0 E) as [b [H1 H2]]. exists b. split; [assumption | eapply FJSubtype_trans; eauto].
Qed.

Lemma inv_unop g op e t : HasFJtype g (ExpUnOp op e) t ->
  HasFJtype g e (erase (intype op)) /\ FJSubtype (erase (ty' op)) t.
Proof.
  intros H. remember (ExpUnOp op e) as e0 eqn:E. revert op e E.
  induction H; intros op0 e' E; try discriminate E.
  - inversion E; subst. destruct op, op0. split; [assumption | apply FJSubtype_refl].
  - destruct (IHHasFJtype op0 e' E) as [H1 H2]. split; [assumption | eapply FJSubtype_trans; eauto].
Qed.

Lemma inv_binop g op e1 e2 t : HasFJtype g (ExpBinOp op e1 e2) t ->
  HasFJtype g e1 (erase (fst (intype2 op))) /\ HasFJtype g e2 (erase (snd (intype2 op))) /\
  FJSubtype (erase (ty'2 op)) t.
Proof.
  intros H. remember (ExpBinOp op e1 e2) as e0 eqn:E. revert op e1 e2 E.
  induction H; intros op0 a b2 E; try discriminate E.
  - inversion E; subst. split; [|split]; [assumption | assumption | apply FJSubtype_refl].
  - destruct (IHHasFJtype op0 a b2 E) as [H1 [H2 H3]]. split; [|split]; [assumption | assumption | eapply FJSubtype_trans; eauto].
Qed.

Lemma inv_invoc g e1 m e2 t : HasFJtype g (ExpMethodInvoc e1 m e2) t ->
  (exists C ps t0 rt, HasFJtype g e1 (TNom (TClass C)) /\ m_type m C ps t0 rt /\
     HasFJtype g e2 (erase t0) /\ FJSubtype (erase rt) t) \/
  (exists I ps t0 rt, HasFJtype g e1 (TNom (TInterface I)) /\ m_type_i m I ps t0 rt /\
     HasFJtype g e2 (erase t0) /\ FJSubtype (erase rt) t).
Proof.
  intros H. remember (ExpMethodInvoc e1 m e2) as e0 eqn:E. revert e1 m e2 E.
  induction H; intros a mm b2 E; try discriminate E.
  - inversion E; subst. left. exists C, ps, t, rt. repeat split; try assumption. apply FJSubtype_refl.
  - inversion E; subst. right. exists C, ps, t, rt. repeat split; try assumption. apply FJSubtype_refl.
  - destruct (IHHasFJtype a mm b2 E) as [[C [ps [t0 [rt [H1 [H2 [H3 H4]]]]]]] | [C [ps [t0 [rt [H1 [H2 [H3 H4]]]]]]]].
    + left. exists C, ps, t0, rt. repeat split; try assumption. eapply FJSubtype_trans; eauto.
    + right. exists C, ps, t0, rt. repeat split; try assumption. eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_field g e f t : HasFJtype g (ExpFieldAccess e f) t ->
  exists C F i ff, HasFJtype g e (TNom (TClass C)) /\ Reffields C F /\ nth_error F i = Some ff /\
    ref ff = f /\ FJSubtype (erase (ReffieldType ff)) t.
Proof.
  intros H. remember (ExpFieldAccess e f) as e0 eqn:E. revert e f E.
  induction H; intros a ff0 E; try discriminate E.
  - inversion E; subst. exists C, F, i, ff. repeat split; try assumption. subst. apply FJSubtype_refl.
  - destruct (IHHasFJtype a ff0 E) as [C [F [i [ff [H1 [H2 [H3 [H4 H5]]]]]]]].
    exists C, F, i, ff. repeat split; try assumption. eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_new g C es t : HasFJtype g (ExpNew C es) t ->
  exists Fs, Reffields C Fs /\ Forall2 (HasFJtype g) es (map erase (map ReffieldType Fs)) /\
    FJSubtype (TNom (TClass C)) t.
Proof.
  intros H. remember (ExpNew C es) as e0 eqn:E. revert C es E.
  induction H; intros C0 es0 E; try discriminate E.
  - inversion E; subst. exists Fs. subst. repeat split; try assumption. apply FJSubtype_refl.
  - destruct (IHHasFJtype C0 es0 E) as [Fs [H1 [H2 H3]]].
    exists Fs. repeat split; try assumption. eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_let g e1 e2 t : HasFJtype g (ExpLet e1 e2) t ->
  exists b0 nms b', HasFJtype g e1 b0 /\
    (forall y, ~ Elem y nms -> HasFJtype (FCons y b0 g) (unbind y e2) b') /\ FJSubtype b' t.
Proof.
  intros H. remember (ExpLet e1 e2) as e0 eqn:E. revert e1 e2 E.
  induction H; intros a b2 E; try discriminate E.
  - inversion E; subst. exists b, nms, b'. repeat split; try assumption. apply FJSubtype_refl.
  - destruct (IHHasFJtype a b2 E) as [b0 [nms [b' [H1 [H2 H3]]]]].
    exists b0, nms, b'. repeat split; try assumption. eapply FJSubtype_trans; eauto.
Qed.

Section HFInd.
Variable P : fjenv -> expr -> fjtype -> Prop.
Hypothesis f1 : forall g b, P g (Bc b) TBool.
Hypothesis f2 : forall g n, P g (Ic n) TInt.
Hypothesis f3 : forall g x b, bound_inF x b g -> P g (FV x) b.
Hypothesis f4 : forall g e op, HasFJtype g e (erase (intype op)) -> P g e (erase (intype op)) ->
  P g (ExpUnOp op e) (erase (ty' op)).
Hypothesis f5 : forall g e1 e2 op,
  HasFJtype g e1 (erase (fst (intype2 op))) -> P g e1 (erase (fst (intype2 op))) ->
  HasFJtype g e2 (erase (snd (intype2 op))) -> P g e2 (erase (snd (intype2 op))) ->
  P g (ExpBinOp op e1 e2) (erase (ty'2 op)).
Hypothesis f6 : forall g e1 e2 m t rt C ps,
  HasFJtype g e1 (TNom (TClass C)) -> P g e1 (TNom (TClass C)) ->
  m_type m C ps t rt ->
  HasFJtype g e2 (erase t) -> P g e2 (erase t) ->
  P g (ExpMethodInvoc e1 m e2) (erase rt).
Hypothesis f7 : forall g e1 e2 m t rt C ps,
  HasFJtype g e1 (TNom (TInterface C)) -> P g e1 (TNom (TInterface C)) ->
  m_type_i m C ps t rt ->
  HasFJtype g e2 (erase t) -> P g e2 (erase t) ->
  P g (ExpMethodInvoc e1 m e2) (erase rt).
Hypothesis f8 : forall g e f T C F i ff,
  HasFJtype g e (TNom (TClass C)) -> P g e (TNom (TClass C)) ->
  Reffields C F -> nth_error F i = Some ff -> ref ff = f -> ReffieldType ff = T ->
  P g (ExpFieldAccess e f) (erase T).
Hypothesis f9 : forall g es C Fs Us fs,
  Us = map erase (map ReffieldType Fs) -> fs = map ReffieldName Fs -> Reffields C Fs ->
  Forall2 (HasFJtype g) es Us -> Forall2 (P g) es Us ->
  P g (ExpNew C es) (TNom (TClass C)).
Hypothesis f10 : forall g ex b e b' nms,
  HasFJtype g ex b -> P g ex b ->
  (forall y, ~ Elem y nms -> HasFJtype (FCons y b g) (unbind y e) b') ->
  (forall y, ~ Elem y nms -> P (FCons y b g) (unbind y e) b') ->
  P g (ExpLet ex e) b'.
Hypothesis f11 : forall g e s t, HasFJtype g e s -> P g e s -> FJSubtype s t -> P g e t.

Fixpoint HasFJtype_ind' g e t (H : HasFJtype g e t) {struct H} : P g e t :=
  match H in HasFJtype g e t return P g e t with
  | FTBC g b => f1 g b
  | FTIC g n => f2 g n
  | FTVar g x b h => f3 g x b h
  | FTUnOP g e op h => f4 g e op h (HasFJtype_ind' _ _ _ h)
  | FTBinOP g e1 e2 op h1 h2 => f5 g e1 e2 op h1 (HasFJtype_ind' _ _ _ h1) h2 (HasFJtype_ind' _ _ _ h2)
  | FTInvok g e1 e2 m t rt C ps h1 h2 h3 =>
      f6 g e1 e2 m t rt C ps h1 (HasFJtype_ind' _ _ _ h1) h2 h3 (HasFJtype_ind' _ _ _ h3)
  | FTInvokI g e1 e2 m t rt C ps h1 h2 h3 =>
      f7 g e1 e2 m t rt C ps h1 (HasFJtype_ind' _ _ _ h1) h2 h3 (HasFJtype_ind' _ _ _ h3)
  | FTField g e f T C F i ff h1 h2 h3 h4 h5 =>
      f8 g e f T C F i ff h1 (HasFJtype_ind' _ _ _ h1) h2 h3 h4 h5
  | FTNew g es C Fs Us fs e1 e2 e3 h4 =>
      f9 g es C Fs Us fs e1 e2 e3 h4
        ((fix go (l1 : list expr) (l2 : list fjtype) (h : Forall2 (HasFJtype g) l1 l2) {struct h}
            : Forall2 (P g) l1 l2 :=
            match h in Forall2 _ l1 l2 return Forall2 (P g) l1 l2 with
            | @Forall2_nil _ _ _ => Forall2_nil _
            | @Forall2_cons _ _ _ x y l l' h1 h2 =>
                Forall2_cons x y (HasFJtype_ind' _ _ _ h1) (go l l' h2)
            end) es Us h4)
  | FTLet g ex b e b' nms h1 h2 =>
      f10 g ex b e b' nms h1 (HasFJtype_ind' _ _ _ h1) h2 (fun y hy => HasFJtype_ind' _ _ _ (h2 y hy))
  | FTSub g e s t h1 h2 => f11 g e s t h1 (HasFJtype_ind' _ _ _ h1) h2
  end.
End HFInd.

Fixpoint fapp (G g : fjenv) : fjenv :=
  match G with
  | FEmpty => g
  | FCons x t G' => FCons x t (fapp G' g)
  end.

Lemma bound_fapp x t G g : bound_inF x t (fapp G g) <-> bound_inF x t G \/ bound_inF x t g.
Proof.
  induction G as [|y s G IH]; simpl.
  - tauto.
  - rewrite IH. tauto.
Qed.

Lemma Forall2_impl_in {A B} (R S : A -> B -> Prop) l1 l2 :
  Forall2 R l1 l2 -> (forall a b, In a l1 -> R a b -> S a b) -> Forall2 S l1 l2.
Proof.
  intros H. induction H; intros HI; constructor.
  - apply HI; [left; reflexivity | assumption].
  - apply IHForall2. intros a b Hin Hr. apply HI; [right; assumption | assumption].
Qed.

Lemma Forall2_map_l {A A' B} (f : A -> A') (R : A' -> B -> Prop) l1 l2 :
  Forall2 (fun a b => R (f a) b) l1 l2 -> Forall2 R (map f l1) l2.
Proof. intros H. induction H; simpl; constructor; assumption. Qed.

Lemma value_typed_any : forall e, isValue e -> forall b g', HasFJtype FEmpty e b -> HasFJtype g' e b.
Proof.
  induction e using expr_ind'; intros HV b0 g' Ht; try (simpl in HV; contradiction).
  - apply inv_bc in Ht. eapply FTSub; [apply FTBC | exact Ht].
  - apply inv_ic in Ht. eapply FTSub; [apply FTIC | exact Ht].
  - destruct (inv_new _ _ _ _ Ht) as [Fs [H1 [H2 H3]]].
    pose proof (proj1 (isValue_new _ _) HV) as HV'.
    eapply FTSub; [|exact H3].
    eapply FTNew; [reflexivity | reflexivity | exact H1 |].
    rewrite Forall_forall in H, HV'.
    eapply Forall2_impl_in; [exact H2|].
    intros a b Hin Hr. apply (H a Hin (HV' a Hin) b g' Hr).
Qed.

Lemma subst_typing : forall g e T, HasFJtype g e T ->
  forall G y b g0, g = fapp G (FCons y b g0) ->
  (forall b', ~ bound_inF y b' G) -> (forall b', ~ bound_inF y b' g0) ->
  forall w, isValue w -> HasFJtype FEmpty w b ->
  HasFJtype (fapp G g0) (subFV y w e) T.
Proof.
  intros g e T H. induction H using HasFJtype_ind'; intros G y0 b0 g0 Eg HG Hg0 w Hw Hwt; subst.
  - apply FTBC.
  - apply FTIC.
  - simpl. destruct (y0 =? x) eqn:E.
    + apply Nat.eqb_eq in E. subst. apply bound_fapp in H as [H|H].
      * exfalso. exact (HG _ H).
      * simpl in H. destruct H as [[_ ->]|H].
        -- apply value_typed_any; assumption.
        -- exfalso. exact (Hg0 _ H).
    + apply Nat.eqb_neq in E. apply FTVar. apply bound_fapp. apply bound_fapp in H as [H|H].
      * left. exact H.
      * right. simpl in H. destruct H as [[Hx _]|H]; [congruence | exact H].
  - simpl. apply FTUnOP. eapply IHHasFJtype; eauto.
  - simpl. apply FTBinOP; [eapply IHHasFJtype1 | eapply IHHasFJtype2]; eauto.
  - simpl. eapply FTInvok; [eapply IHHasFJtype1; eauto | eassumption | eapply IHHasFJtype2; eauto].
  - simpl. eapply FTInvokI; [eapply IHHasFJtype1; eauto | eassumption | eapply IHHasFJtype2; eauto].
  - simpl. eapply FTField; try eassumption; try reflexivity. eapply IHHasFJtype; eauto.
  - rewrite subFV_new. eapply FTNew; try reflexivity; try eassumption.
    apply Forall2_map_l.
    eapply Forall2_impl_in; [exact H3 |].
    intros a b Hin Hr. eapply Hr; [reflexivity | eassumption | eassumption | eassumption | eassumption].
  - cbn [subFV]. eapply FTLet with (nms := y0 :: nms).
    + eapply IHHasFJtype; eauto.
    + intros y2 Hy2.
      assert (Hy2' : ~ Elem y2 nms) by (intro h; apply Hy2; right; exact h).
      assert (Hne : y2 <> y0) by (intro h; apply Hy2; left; symmetry; exact h).
      unfold unbind.
      rewrite <- (sub_open_commute y0 y2 w Hne Hw).
      eapply (H1 y2 Hy2' (FCons y2 b G) y0 b0 g0); eauto.
      intros bb Hbb. simpl in Hbb. destruct Hbb as [[Hx _]|Hbb]; [congruence | exact (HG _ Hbb)].
  - eapply FTSub; [eapply IHHasFJtype; eauto | assumption].
Qed.

Lemma erase_openT j y t : erase (openT_at j y t) = erase t.
Proof. destruct t; reflexivity. Qed.
Lemma erase_tsubBV_at j w t : erase (tsubBV_at j w t) = erase t.
Proof. destruct t; reflexivity. Qed.
Lemma erase_tsubBV w t : erase (tsubBV w t) = erase t.
Proof. destruct t; reflexivity. Qed.
Lemma erase_self t e : erase (self t e) = erase t.
Proof. destruct t; reflexivity. Qed.

Lemma Subtype_erase g s t : Subtype g s t -> FJSubtype (erase s) (erase t).
Proof. intros H. inversion H; subst. simpl. assumption. Qed.

Lemma bound_in_erase x t g : bound_in x t g -> bound_inF x (erase t) (erase_env g).
Proof.
  induction g as [|y s g IH]; simpl; [tauto|].
  intros [[-> ->]|H]; [left; split; reflexivity | right; apply IH; exact H].
Qed.

Lemma F2_comp g Ts es Us X :
  Forall2 (fun a b => HasFJtype g a (erase b)) es Ts ->
  Forall2 (fun s t => FJSubtype (erase s) (erase t)) Ts (map (tsubBV X) Us) ->
  Forall2 (HasFJtype g) es (map erase Us).
Proof.
  intros H. revert Us. induction H; intros Us H2.
  - inversion H2; subst. destruct Us; simpl in *; [constructor | discriminate].
  - destruct Us as [|u Us]; simpl in H2; [inversion H2|].
    inversion H2; subst. simpl. constructor.
    + eapply FTSub; [exact H | rewrite erase_tsubBV in H5; exact H5].
    + apply IHForall2. exact H7.
Qed.

Lemma Forall2_Subtype_erase g Ts Us :
  Forall2 (Subtype g) Ts Us -> Forall2 (fun s t => FJSubtype (erase s) (erase t)) Ts Us.
Proof.
  intros H. induction H.
  - apply Forall2_nil.
  - apply Forall2_cons; [eapply Subtype_erase; eassumption | assumption].
Qed.

Fixpoint hastype_erase g e t (H : Hastype g e t) {struct H} : HasFJtype (erase_env g) e (erase t).
Proof.
  destruct H.
  - apply FTBC.
  - apply FTIC.
  - rewrite erase_tsubBV. eapply FTUnOP.
    eapply FTSub; [apply (hastype_erase _ _ _ H) | eapply Subtype_erase; exact H0].
  - rewrite erase_tsubBV_at, erase_tsubBV. apply FTBinOP.
    + eapply FTSub; [apply (hastype_erase _ _ _ H) | eapply Subtype_erase; exact H0].
    + eapply FTSub; [apply (hastype_erase _ _ _ H1) |].
      eapply Subtype_erase in H2. rewrite erase_tsubBV in H2. exact H2.
  - rewrite erase_self. apply FTVar. apply bound_in_erase. exact H.
  - rewrite erase_self, erase_tsubBV_at, erase_tsubBV.
    eapply FTInvok; [apply (hastype_erase _ _ _ H) | exact H0 |].
    eapply FTSub; [apply (hastype_erase _ _ _ H2) |].
    eapply Subtype_erase in H3. rewrite erase_tsubBV in H3. exact H3.
  - rewrite erase_self, erase_tsubBV_at, erase_tsubBV.
    eapply FTInvokI; [apply (hastype_erase _ _ _ H) | exact H0 |].
    eapply FTSub; [apply (hastype_erase _ _ _ H2) |].
    eapply Subtype_erase in H3. rewrite erase_tsubBV in H3. exact H3.
  - rewrite erase_self, erase_tsubBV. eapply FTField; [apply (hastype_erase _ _ _ H0) | eassumption | eassumption | eassumption | reflexivity].
  - rewrite erase_self. simpl. subst. eapply FTNew; [reflexivity | reflexivity | eassumption |].
    eapply F2_comp; [|eapply Forall2_Subtype_erase; exact H4].
    exact ((fix go (l1 : list expr) (l2 : list type) (h : Forall2 (Hastype g) l1 l2) {struct h}
              : Forall2 (fun a b => HasFJtype (erase_env g) a (erase b)) l1 l2 :=
              match h in Forall2 _ l1 l2 return Forall2 (fun a b => HasFJtype (erase_env g) a (erase b)) l1 l2 with
              | @Forall2_nil _ _ _ => Forall2_nil _
              | @Forall2_cons _ _ _ x y l l' h1 h2 =>
                  Forall2_cons x y (hastype_erase _ _ _ h1) (go l l' h2)
              end) es Ts H3).
  - rewrite erase_self. eapply FTLet with (nms := nms); [apply (hastype_erase _ _ _ H0) |].
    intros y Hy. pose proof (hastype_erase _ _ _ (H1 y Hy)) as HH. simpl in HH. unfold unbindT in HH. rewrite erase_openT in HH. exact HH.
  - eapply FTSub; [apply (hastype_erase _ _ _ H) | eapply Subtype_erase; exact H1].
Qed.

Definition cd_parent (d : RefClassDecl) : ClassName :=
  match d with RefCDecl _ D _ _ _ _ _ _ => D end.
Definition cd_ifaces (d : RefClassDecl) : list InterfaceName :=
  match d with RefCDecl _ _ Is _ _ _ _ _ => Is end.
Definition cd_fields (d : RefClassDecl) : list RefFieldDecl :=
  match d with RefCDecl _ _ _ fs _ _ _ _ => fs end.
Definition cd_methods (d : RefClassDecl) : list MethodDefn :=
  match d with RefCDecl _ _ _ _ _ _ ms _ => ms end.
Definition id_methods (d : RefInterfaceDecl) : list MethodDecl :=
  match d with RefIDecl _ ms _ => ms end.


Lemma ref_find_some {A} {R: Referable A} (key:var) (l: list A) (x:A) :
  find key l = Some x -> In x l /\ key = ref x.
Proof.
  induction l as [|a l IH]; simpl; intros H.
  - discriminate.
  - destruct (key =? ref a) eqn:E.
    + injection H as <-. apply Nat.eqb_eq in E. split; auto.
    + apply IH in H. destruct H as [H1 H2]. split; auto.
Qed.

Lemma find_cdecl_same C D Is Fs p K Ms q D0 Is0 Fs0 p0 K0 Ms0 q0 C0 :
  find C RefCT = Some (RefCDecl C D Is Fs p K Ms q) ->
  find C RefCT = Some (RefCDecl C0 D0 Is0 Fs0 p0 K0 Ms0 q0) ->
  D = D0 /\ Is = Is0 /\ Fs = Fs0 /\ Ms = Ms0.
Proof.
  intros H1 H2. rewrite H1 in H2. injection H2 as E1 E2 E3 E4 E5 E6.
  auto.
Qed.

Lemma find_idecl_same I Ms p I0 Ms0 p0 :
  find I RefIT = Some (RefIDecl I Ms p) ->
  find I RefIT = Some (RefIDecl I0 Ms0 p0) -> Ms = Ms0.
Proof.
  intros H1 H2. rewrite H1 in H2. injection H2 as E1 E2. exact E2.
Qed.

Lemma Reffields_Object F : Reffields Object F -> F = nil.
Proof.
  intros H. inversion H; subst.
  - reflexivity.
  - rewrite obj_notin_dom in H0. discriminate.
Qed.

Lemma Reffields_decl C D Is Fs p K Ms q F :
  find C RefCT = Some (RefCDecl C D Is Fs p K Ms q) -> Reffields C F ->
  exists F', Reffields D F' /\ F = F' ++ Fs.
Proof.
  intros Hf H. inversion H; subst.
  - rewrite obj_notin_dom in Hf. discriminate.
  - destruct (find_cdecl_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf H0) as [-> [-> [-> ->]]].
    eexists; split; [eassumption | reflexivity].
Qed.

Lemma Reffields_fun C F1 : Reffields C F1 -> forall F2, Reffields C F2 -> F1 = F2.
Proof.
  intros H1. induction H1; intros F2 H2.
  - symmetry. apply Reffields_Object. exact H2.
  - destruct (Reffields_decl _ _ _ _ _ _ _ _ _ H H2) as [F' [H3 ->]].
    f_equal. apply IHReffields. exact H3.
Qed.

Lemma Reffields_nodup C F : Reffields C F -> NoDup (refs F).
Proof. intros H. induction H; [constructor | assumption]. Qed.

Lemma SC_class_mid A X B : SubClass (TClass A) X -> SubClass X (TClass B) -> exists X', X = TClass X'.
Proof.
  intros H1 H2. destruct X as [X'|J]; [eexists; reflexivity|].
  apply SubClass_iface_src in H2. discriminate.
Qed.

Lemma SC_fields a b : SubClass a b -> forall A B, a = TClass A -> b = TClass B ->
  forall FA, Reffields A FA -> exists FB F2, Reffields B FB /\ FA = FB ++ F2.
Proof.
  intros H. induction H; intros A B Ea Eb FA HA.
  - rewrite Ea in Eb. injection Eb as <-. exists FA, nil. split; [exact HA | symmetry; apply app_nil_r].
  - subst. destruct (SC_class_mid _ _ _ H H0) as [X ->].
    destruct (IHSubClass1 A X eq_refl eq_refl FA HA) as [FX [F2 [HX ->]]].
    destruct (IHSubClass2 X B eq_refl eq_refl FX HX) as [FB [F2' [HB ->]]].
    exists FB, (F2' ++ F2). split; [exact HB | symmetry; apply app_assoc].
  - injection Ea as <-. injection Eb as <-.
    destruct (Reffields_decl _ _ _ _ _ _ _ _ _ H HA) as [F' [H1 ->]].
    eexists _, _. split; [exact H1 | reflexivity].
  - discriminate Eb.
Qed.

Lemma SC_prefix A B FA FB : SubClass (TClass A) (TClass B) -> Reffields A FA -> Reffields B FB ->
  exists F2, FA = FB ++ F2.
Proof.
  intros H HA HB. destruct (SC_fields _ _ H A B eq_refl eq_refl FA HA) as [FB' [F2 [H1 ->]]].
  rewrite (Reffields_fun _ _ H1 _ HB). eauto.
Qed.

Lemma SC_field_nth A B FA FB i f : SubClass (TClass A) (TClass B) -> Reffields A FA -> Reffields B FB ->
  nth_error FB i = Some f -> nth_error FA i = Some f.
Proof.
  intros H HA HB Hn. destruct (SC_prefix _ _ _ _ H HA HB) as [F2 ->].
  rewrite nth_error_app1; [exact Hn|]. apply nth_error_Some. rewrite Hn. discriminate.
Qed.

Lemma ref_inj_nth (Fs : list RefFieldDecl) i j (a b : RefFieldDecl) : NoDup (refs Fs) -> nth_error Fs i = Some a -> nth_error Fs j = Some b ->
  ref a = ref b -> i = j.
Proof.
  intros Hnd Ha Hb Hr. unfold refs in Hnd.
  apply (proj1 (NoDup_nth_error (map ref Fs)) Hnd).
  - rewrite length_map. apply nth_error_Some. rewrite Ha. discriminate.
  - rewrite (map_nth_error ref _ _ Ha), (map_nth_error ref _ _ Hb). rewrite Hr. reflexivity.
Qed.

Lemma subtype_under_erase C Ds Cs : subtype_under C Ds Cs -> FJSubtype (erase Ds) (erase Cs).
Proof.
  intros H. specialize (H 0). apply Subtype_erase in H. rewrite !erase_openT in H. exact H.
Qed.

Lemma subtype_under2_erase C Cs C0 D0 : subtype_under2 C Cs C0 D0 -> FJSubtype (erase C0) (erase D0).
Proof.
  intros H. specialize (H 0 1 ltac:(discriminate)). apply Subtype_erase in H.
  rewrite !erase_openT in H. exact H.
Qed.

Lemma cok_method C D Is Fs p K Ms q m rt ps t e :
  find C RefCT = Some (RefCDecl C D Is Fs p K Ms q) ->
  find m Ms = Some (MDefn (MDecl rt m ps t) e) ->
  (forall Ds D0 ps', m_type m D ps' Ds D0 -> FJSubtype (erase Ds) (erase t) /\ FJSubtype (erase rt) (erase D0)) /\
  fv e = empty /\
  (forall y y', y <> y' -> HasFJtype (FCons y' (erase t) (FCons y (TNom (TClass C)) FEmpty))
      (open_at 1 y (open_at 0 y' e)) (erase rt)).
Proof.
  intros Hf Hm. pose proof (cok _ _ _ _ _ _ _ _ Hf) as HC.
  inversion HC; subst.
  apply ref_find_some in Hm as [Hin _].
  rewrite Forall_forall in H8. specialize (H8 _ Hin) as H1.
  inversion H1; subst.
  destruct (find_cdecl_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf H5) as [-> [-> [-> ->]]].
  split; [|split].
  - intros Ds Dr ps' Hmt. destruct (H13 Ds Dr ps' Hmt) as [_ [H22 H23]].
    split; [eapply subtype_under_erase; exact H22 | eapply subtype_under2_erase; exact H23].
  - assumption.
  - intros y y' Hne. pose proof (hastype_erase _ _ _ (H18 y y' Hne)) as HH.
    simpl in HH. rewrite !erase_openT in HH. exact HH.
Qed.

Lemma mtype_body m C ps t rt : m_type m C ps t rt ->
  exists e D', m_body m C e /\ SubClass (TClass C) (TClass D') /\ fv e = empty /\
    (forall y y', y <> y' -> HasFJtype (FCons y' (erase t) (FCons y (TNom (TClass D')) FEmpty))
      (open_at 1 y (open_at 0 y' e)) (erase rt)).
Proof.
  intros H. induction H.
  - destruct (cok_method _ _ _ _ _ _ _ _ _ _ _ _ _ H H0) as [_ [H1 H2]].
    exists e, C. repeat split.
    + eapply mbdy_ok; eassumption.
    + apply SubCRefl.
    + exact H1.
    + exact H2.
  - destruct IHm_type as [e [D' [H3 [H4 [H5 H6]]]]].
    exists e, D'. repeat split.
    + eapply mbdy_no_override; eassumption.
    + eapply SubCTrans; [eapply SubCInh; eassumption | exact H4].
    + exact H5.
    + exact H6.
Qed.


Lemma mtype_sub C' C m ps t rt : SubClass (TClass C') (TClass C) -> m_type m C ps t rt ->
  exists ps' t' rt', m_type m C' ps' t' rt' /\ FJSubtype (erase t) (erase t') /\
    FJSubtype (erase rt') (erase rt).
Proof.
  intros H. remember (TClass C') as a eqn:Ea. remember (TClass C) as b eqn:Eb.
  revert C' C Ea Eb ps t rt.
  induction H as [b | b1 b2 b3 H1 IH1 H2 IH2 | C1 D1 Is1 fs1 nd1 K1 mds1 nd2 Hf | C1 D1 Is1 I1 fs1 nd1 K1 mds1 nd2 i1 Hf Hn];
    intros C' C Ea Eb ps t rt Hm.
  - rewrite Ea in Eb. injection Eb as <-. exists ps, t, rt. repeat split; try assumption; apply FJSubtype_refl.
  - subst. destruct (SC_class_mid _ _ _ H1 H2) as [X ->].
    destruct (IH2 X C eq_refl eq_refl _ _ _ Hm) as [ps1 [t1 [rt1 [Ha [Hb Hc]]]]].
    destruct (IH1 C' X eq_refl eq_refl _ _ _ Ha) as [ps2 [t2 [rt2 [Hd [He Hg]]]]].
    exists ps2, t2, rt2. repeat split; try assumption.
    + eapply FJSubtype_trans; eassumption.
    + eapply FJSubtype_trans; eassumption.
  - injection Ea as <-. injection Eb as <-.
    destruct (find m mds1) as [x|] eqn:Ef.
    + destruct x as [[rt' m' ps' t'] e'].
      pose proof (ref_find_some _ _ _ Ef) as [_ Em]. simpl in Em. subst m'.
      exists ps', t', rt'. split; [eapply mty_ok; eassumption|].
      destruct (cok_method _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Ef) as [Hov _].
      destruct (Hov _ _ _ Hm) as [Ha Hb]. split; assumption.
    + exists ps, t, rt. split; [eapply mty_no_override; eassumption|].
      split; apply FJSubtype_refl.
  - discriminate Eb.
Qed.

Lemma SC_iface a b : SubClass a b -> forall A I, a = TClass A -> b = TInterface I ->
  exists C'' D Is fs nd K ms nd2 i, SubClass (TClass A) (TClass C'') /\
    find C'' RefCT = Some (RefCDecl C'' D Is fs nd K ms nd2) /\ nth_error Is i = Some I.
Proof.
  intros H. induction H as [b | b1 b2 b3 H1 IH1 H2 IH2 | C1 D1 Is1 fs1 nd1 K1 mds1 nd2 Hf | C1 D1 Is1 I1 fs1 nd1 K1 mds1 nd2 i1 Hf Hn];
    intros A I Ea Eb.
  - rewrite Ea in Eb. discriminate Eb.
  - subst. destruct b2 as [X|J].
    + destruct (IH2 X I eq_refl eq_refl) as [C'' [D [Is [fs [nd [K [ms [nd2 [i [Ha [Hb Hc]]]]]]]]]]].
      exists C'', D, Is, fs, nd, K, ms, nd2, i. repeat split; try assumption.
      eapply SubCTrans; eassumption.
    + destruct (IH1 A J eq_refl eq_refl) as [C'' [D [Is [fs [nd [K [ms [nd2 [i [Ha [Hb Hc]]]]]]]]]]].
      apply SubClass_iface_src in H2. injection H2 as <-.
      exists C'', D, Is, fs, nd, K, ms, nd2, i. repeat split; assumption.
  - discriminate Eb.
  - injection Ea as <-. injection Eb as <-.
    exists C1, D1, Is1, fs1, nd1, K1, mds1, nd2, i1. repeat split; [apply SubCRefl | exact Hf | exact Hn].
Qed.

Lemma iface_mtype_class m I ps t rt C'' D Is fs nd K ms nd2 i :
  m_type_i m I ps t rt ->
  find C'' RefCT = Some (RefCDecl C'' D Is fs nd K ms nd2) -> nth_error Is i = Some I ->
  exists ps'' Ds D0, m_type m C'' ps'' Ds D0 /\ FJSubtype (erase t) (erase Ds) /\
    FJSubtype (erase D0) (erase rt).
Proof.
  intros Hi Hf Hn. pose proof (cok _ _ _ _ _ _ _ _ Hf) as HC.
  inversion HC; subst.
  pose proof (H11 _ _ Hn) as HCI. clear H11.
  inversion HCI; subst. inversion Hi; subst.
  pose proof (find_idecl_same _ _ _ _ _ _ H H1) as ->.
  destruct (H0 _ _ _ _ H2) as [Ds [D0 [ps' [Hm [_ [Hu Hu2]]]]]].
  exists ps', Ds, D0. split; [exact Hm|]. split.
  - eapply subtype_under_erase; exact Hu.
  - eapply subtype_under2_erase; exact Hu2.
Qed.

Lemma m_body_fun m C e1 : m_body m C e1 -> forall e2, m_body m C e2 -> e1 = e2.
Proof.
  intros H. induction H as [C D Is m ps rt t e Fs K Ms nd1 nd2 Hf Hm | C D Is m e Fs K Ms nd1 nd2 Hf Hm Hb IH];
    intros e2 H2; inversion H2; subst.
  - destruct (find_cdecl_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf H) as [-> [-> [-> ->]]].
    rewrite Hm in H0. congruence.
  - destruct (find_cdecl_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf H) as [-> [-> [-> ->]]].
    rewrite Hm in H0. discriminate.
  - destruct (find_cdecl_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf H) as [-> [-> [-> ->]]].
    rewrite Hm in H0. discriminate.
  - destruct (find_cdecl_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf H) as [-> [-> [-> ->]]].
    apply IH. exact H1.
Qed.

Definition body_ok (e : expr) (t' rt' : type) D' : Prop :=
  fv e = empty /\
  (forall y y', y <> y' -> HasFJtype (FCons y' (erase t') (FCons y (TNom (TClass D')) FEmpty))
      (open_at 1 y (open_at 0 y' e)) (erase rt')).

Lemma key_class C' C m ps t rt : SubClass (TClass C') (TClass C) -> m_type m C ps t rt ->
  exists e t' rt' D', m_body m C' e /\ FJSubtype (erase t) (erase t') /\ FJSubtype (erase rt') (erase rt) /\
    SubClass (TClass C') (TClass D') /\ body_ok e t' rt' D'.
Proof.
  intros H Hm. destruct (mtype_sub _ _ _ _ _ _ H Hm) as [ps' [t' [rt' [H1 [H2 H3]]]]].
  destruct (mtype_body _ _ _ _ _ H1) as [e [D' [H4 [H5 [H6 H7]]]]].
  exists e, t', rt', D'. repeat split; try assumption.
Qed.

Lemma key_iface C' I m ps t rt : SubClass (TClass C') (TInterface I) -> m_type_i m I ps t rt ->
  exists e t' rt' D', m_body m C' e /\ FJSubtype (erase t) (erase t') /\ FJSubtype (erase rt') (erase rt) /\
    SubClass (TClass C') (TClass D') /\ body_ok e t' rt' D'.
Proof.
  intros H Hm. destruct (SC_iface _ _ H C' I eq_refl eq_refl) as [C'' [D [Is [fs [nd [K [ms [nd2 [i [Ha [Hb Hc]]]]]]]]]]].
  destruct (iface_mtype_class _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hb Hc) as [ps'' [Ds [D0 [H1 [H2 H3]]]]].
  destruct (mtype_sub _ _ _ _ _ _ Ha H1) as [ps' [t' [rt' [H4 [H5 H6]]]]].
  destruct (mtype_body _ _ _ _ _ H4) as [e [D' [H7 [H8 [H9 H10]]]]].
  exists e, t', rt', D'. repeat split; try assumption.
  - eapply FJSubtype_trans; eassumption.
  - eapply FJSubtype_trans; eassumption.
Qed.

Lemma canon_bool g e : isValue e -> HasFJtype g e TBool -> exists b, e = Bc b.
Proof.
  intros HV Ht. destruct e; try (simpl in HV; contradiction).
  - eauto.
  - apply inv_ic in Ht. inversion Ht.
  - destruct (inv_new _ _ _ _ Ht) as [Fs [_ [_ H3]]]. inversion H3.
Qed.

Lemma canon_nom g e n : isValue e -> HasFJtype g e (TNom n) ->
  exists C es Fs, e = ExpNew C es /\ SubClass (TClass C) n /\ Reffields C Fs /\
    Forall2 (HasFJtype g) es (map erase (map ReffieldType Fs)).
Proof.
  intros HV Ht. destruct e; try (simpl in HV; contradiction).
  - apply inv_bc in Ht. inversion Ht.
  - apply inv_ic in Ht. inversion Ht.
  - destruct (inv_new _ _ _ _ Ht) as [Fs [H1 [H2 H3]]]. inversion H3; subst.
    exists c, l, Fs. repeat split; assumption.
Qed.

Lemma typed_new_self g C es b : HasFJtype g (ExpNew C es) b -> HasFJtype g (ExpNew C es) (TNom (TClass C)).
Proof.
  intros H. destruct (inv_new _ _ _ _ H) as [Fs [H1 [H2 H3]]].
  eapply FTNew; [reflexivity | reflexivity | exact H1 | exact H2].
Qed.

Lemma Forall2_nth_elim {A B} (R : A -> B -> Prop) l1 l2 i a b :
  Forall2 R l1 l2 -> nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b.
Proof.
  intros H. revert i. induction H; intros i Ha Hb.
  - destruct i; discriminate.
  - destruct i; simpl in Ha, Hb.
    + injection Ha as <-. injection Hb as <-. assumption.
    + eapply IHForall2; eassumption.
Qed.

Lemma Forall2_nth_intro {A B} (R : A -> B -> Prop) l1 l2 :
  length l1 = length l2 ->
  (forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b) ->
  Forall2 R l1 l2.
Proof.
  revert l2. induction l1 as [|x l1 IH]; intros l2 Hl H.
  - destruct l2; [constructor | discriminate].
  - destruct l2 as [|y l2]; [discriminate|]. simpl in Hl. constructor.
    + apply (H 0); reflexivity.
    + apply IH; [lia|]. intros i a b Ha Hb. apply (H (S i)); assumption.
Qed.

Lemma new_prog_aux (Q : expr -> Prop) es :
  Forall (fun e => isValue e \/ exists e', Step e e') es ->
  Forall isValue es \/ exists i ei ei' es', Step ei ei' /\ nth_error es i = Some ei /\
    nth_error es' i = Some ei' /\ (forall j, j <> i -> nth_error es j = nth_error es' j) /\
    length es = length es'.
Proof.
  induction es as [|a es IH]; intros H.
  - left. constructor.
  - inversion H; subst. destruct H2 as [Hv | [a' Hs]].
    + destruct (IH H3) as [Hall | [i [ei [ei' [es' [Hs [Hn1 [Hn2 [Ho Hl]]]]]]]]].
      * left. constructor; assumption.
      * right. exists (S i), ei, ei', (a :: es'). repeat split; try assumption.
        -- intros j Hj. destruct j; [reflexivity|]. simpl. apply Ho. congruence.
        -- simpl. f_equal. exact Hl.
    + right. exists 0, a, a', (a' :: es). repeat split; try assumption.
      * intros j Hj. destruct j; [congruence | reflexivity].
Qed.

Lemma fold_max_le (l : list nat) : forall x, In x l -> x <= fold_right Nat.max 0 l.
Proof.
  induction l as [|a l IH]; simpl; intros x Hx; [contradiction|].
  destruct Hx as [->|Hx]; [apply Nat.le_max_l | specialize (IH x Hx); lia].
Qed.

Lemma exists_fresh (l : list nat) : exists y, ~ In y l.
Proof.
  exists (S (fold_right Nat.max 0 l)). intros H.
  pose proof (fold_max_le l _ H). lia.
Qed.

Lemma progress : forall e t, HasFJtype FEmpty e t -> isValue e \/ exists e', Step e e'.
Proof.
  induction e using expr_ind'; intros t0 Ht.
  - left. exact I.
  - left. exact I.
  - exfalso. eapply inv_bv. exact Ht.
  - exfalso. destruct (inv_fv _ _ _ Ht) as [b [Hb _]]. exact Hb.
  - right. destruct (inv_unop _ _ _ _ Ht) as [H1 _].
    destruct (IHe _ H1) as [Hv | [e' Hs]].
    + destruct o. simpl in H1. destruct (canon_bool _ _ Hv H1) as [b ->].
      eexists. apply (EUnOp2 Not (Bc b) (isCpt_Not b)). exact Hv.
    + exists (ExpUnOp o e'). apply EUnOp1. exact Hs.
  - right. destruct (inv_binop _ _ _ _ _ Ht) as [H1 [H2 _]].
    destruct (IHe1 _ H1) as [Hv1 | [e1' Hs1]]; [|exists (ExpBinOp o e1' e2); apply EBinOp1; exact Hs1].
    destruct (IHe2 _ H2) as [Hv2 | [e2' Hs2]]; [|exists (ExpBinOp o e1 e2'); apply EBinOp2; assumption].
    destruct o; simpl in H1, H2.
    + destruct (canon_bool _ _ Hv1 H1) as [b1 ->]. destruct (canon_bool _ _ Hv2 H2) as [b2 ->].
      eexists. apply (EBinOp3 And (Bc b1) (Bc b2) (isCpt_And b1 b2)); exact I.
    + destruct (canon_bool _ _ Hv1 H1) as [b1 ->]. destruct (canon_bool _ _ Hv2 H2) as [b2 ->].
      eexists. apply (EBinOp3 Or (Bc b1) (Bc b2) (isCpt_Or b1 b2)); exact I.
    + eexists. apply (EBinOp3 Eq e1 e2 (isCpt_Eq e1 e2 Hv1 Hv2)); assumption.
  - right. destruct (inv_field _ _ _ _ Ht) as [C [F [i [ff [H1 [H2 [H3 [H4 H5]]]]]]]].
    destruct (IHe _ H1) as [Hv | [e' Hs]]; [|exists (ExpFieldAccess e' f); apply RefRC_Field; exact Hs].
    destruct (canon_nom _ _ _ Hv H1) as [C' [es [Fs' [-> [Hsub [Hr Hf2]]]]]].
    assert (Hn : nth_error Fs' i = Some ff) by (eapply SC_field_nth; eassumption).
    assert (Hlen : length es = length Fs').
    { apply Forall2_length in Hf2. rewrite length_map, length_map in Hf2. exact Hf2. }
    assert (Hi : i < length es) by (rewrite Hlen; apply nth_error_Some; rewrite Hn; discriminate).
    destruct (nth_error es i) as [ei|] eqn:Hei; [|apply nth_error_None in Hei; lia].
    subst. eexists. eapply Refc_Field; eassumption.
  - right. destruct (inv_invoc _ _ _ _ _ Ht) as [[C [ps [t1 [rt [H1 [H2 [H3 H4]]]]]]] | [I [ps [t1 [rt [H1 [H2 [H3 H4]]]]]]]].
    + destruct (IHe1 _ H1) as [Hv1 | [e1' Hs1]]; [|exists (ExpMethodInvoc e1' m e2); apply Refc_Invok1; exact Hs1].
      destruct (IHe2 _ H3) as [Hv2 | [e2' Hs2]]; [|exists (ExpMethodInvoc e1 m e2'); apply Refc_Invok2; assumption].
      destruct (canon_nom _ _ _ Hv1 H1) as [C' [es [Fs' [-> [Hsub _]]]]].
      destruct (key_class _ _ _ _ _ _ Hsub H2) as [e0 [t' [rt' [D' [Hb _]]]]].
      eexists. eapply Refc_Invok3; eassumption.
    + destruct (IHe1 _ H1) as [Hv1 | [e1' Hs1]]; [|exists (ExpMethodInvoc e1' m e2); apply Refc_Invok1; exact Hs1].
      destruct (IHe2 _ H3) as [Hv2 | [e2' Hs2]]; [|exists (ExpMethodInvoc e1 m e2'); apply Refc_Invok2; assumption].
      destruct (canon_nom _ _ _ Hv1 H1) as [C' [es [Fs' [-> [Hsub _]]]]].
      destruct (key_iface _ _ _ _ _ _ Hsub H2) as [e0 [t' [rt' [D' [Hb _]]]]].
      eexists. eapply Refc_Invok3; eassumption.
  - destruct (inv_new _ _ _ _ Ht) as [Fs [H1 [H2 H3]]].
    assert (Hall : Forall (fun e => isValue e \/ exists e', Step e e') es).
    { rewrite Forall_forall in H. apply Forall_forall. intros a Ha.
      assert (Hex : exists b, In b (map erase (map ReffieldType Fs)) /\ HasFJtype FEmpty a b).
      { clear - H2 Ha. induction H2; [contradiction|]. destruct Ha as [<-|Ha].
        - exists y. split; [left; reflexivity | assumption].
        - destruct (IHForall2 Ha) as [b [Hb Hb2]]. exists b. split; [right; assumption | assumption]. }
      destruct Hex as [b [_ Hb]]. exact (H a Ha b Hb). }
    destruct (new_prog_aux (fun _ => True) es Hall) as [Hv | [i [ei [ei' [es' [Hs [Hn1 [Hn2 [Ho Hl]]]]]]]]].
    + left. apply isValue_new. exact Hv.
    + right. exists (ExpNew c es'). eapply RefRC_New_Arg; eassumption.
  - right. destruct (inv_let _ _ _ _ Ht) as [b0 [nms [b' [H1 [H2 H3]]]]].
    destruct (IHe1 _ H1) as [Hv | [e1' Hs]].
    + exists (subBV e1 e2). apply ELetV. exact Hv.
    + exists (ExpLet e1' e2). apply ELet. exact Hs.
Qed.

Lemma invoke_pres C es v e t' rt' D' :
  isValue v -> isValue (ExpNew C es) -> SubClass (TClass C) (TClass D') -> body_ok e t' rt' D' ->
  HasFJtype FEmpty (ExpNew C es) (TNom (TClass C)) -> HasFJtype FEmpty v (erase t') ->
  HasFJtype FEmpty (subBV_at 1 (ExpNew C es) (subBV v e)) (erase rt').
Proof.
  intros Hv Hn Hsub [Hfv Hbody] Hthis Harg.
  assert (Hthis' : HasFJtype FEmpty (ExpNew C es) (TNom (TClass D'))).
  { eapply FTSub; [exact Hthis | apply SubBClass; exact Hsub]. }
  assert (Hne : 0 <> 1) by discriminate.
  pose proof (Hbody 0 1 Hne) as HB.
  assert (H1 := subst_typing _ _ _ HB FEmpty 1 (erase t') (FCons 0 (TNom (TClass D')) FEmpty)
                  eq_refl (fun b' h => h) (fun b' h => ltac:(simpl in h; destruct h as [[h _]|h]; [discriminate h | exact h]))
                  v Hv Harg).
  assert (H2 := subst_typing _ _ _ H1 FEmpty 0 (TNom (TClass D')) FEmpty
                  eq_refl (fun b' h => h) (fun b' h => h)
                  _ Hn Hthis').
  simpl in H2.
  assert (Hfe : forall z, ~ Elem z (fv e)) by (intros z; rewrite Hfv; apply Elem_empty).
  assert (Heq : subFV 0 (ExpNew C es) (subFV 1 v (open_at 1 0 (open_at 0 1 e))) =
                subBV_at 1 (ExpNew C es) (subBV v e)).
  { rewrite (sub_open_commute 1 0 v ltac:(discriminate) Hv).
    rewrite (sub_open_eq 1 v e 0 (Hfe 1)).
    rewrite (sub_open_eq 0 (ExpNew C es) (subBV_at 0 v e) 1).
    - reflexivity.
    - apply NF_subBV; [apply NF_value; exact Hv | apply Hfe]. }
  rewrite Heq in H2. exact H2.
Qed.

Lemma preservation : forall e e', Step e e' -> forall t, HasFJtype FEmpty e t -> HasFJtype FEmpty e' t.
Proof.
  intros e e' Hs. induction Hs; intros t0 Ht.
  - destruct (inv_unop _ _ _ _ Ht) as [Q1 Q2]. eapply FTSub; [apply FTUnOP; apply IHHs; exact Q1 | exact Q2].
  - destruct (inv_unop _ _ _ _ Ht) as [Q1 Q2]. destruct pf. simpl in Q2.
    eapply FTSub; [|exact Q2]. destruct b; apply FTBC.
  - destruct (inv_binop _ _ _ _ _ Ht) as [Q1 [Q2 Q3]].
    eapply FTSub; [apply FTBinOP; [apply IHHs; exact Q1 | exact Q2] | exact Q3].
  - destruct (inv_binop _ _ _ _ _ Ht) as [Q1 [Q2 Q3]].
    eapply FTSub; [apply FTBinOP; [exact Q1 | apply IHHs; exact Q2] | exact Q3].
  - destruct (inv_binop _ _ _ _ _ Ht) as [Q1 [Q2 Q3]].
    eapply FTSub; [|exact Q3]. destruct pf; simpl; apply FTBC.
  - destruct (inv_invoc _ _ _ _ _ Ht) as [[C [ps [t1 [rt [Q1 [Q2 [Q3 Q4]]]]]]] | [I [ps [t1 [rt [Q1 [Q2 [Q3 Q4]]]]]]]].
    + eapply FTSub; [eapply FTInvok; [apply IHHs; exact Q1 | exact Q2 | exact Q3] | exact Q4].
    + eapply FTSub; [eapply FTInvokI; [apply IHHs; exact Q1 | exact Q2 | exact Q3] | exact Q4].
  - destruct (inv_invoc _ _ _ _ _ Ht) as [[C [ps [t1 [rt [Q1 [Q2 [Q3 Q4]]]]]]] | [I [ps [t1 [rt [Q1 [Q2 [Q3 Q4]]]]]]]].
    + eapply FTSub; [eapply FTInvok; [exact Q1 | exact Q2 | apply IHHs; exact Q3] | exact Q4].
    + eapply FTSub; [eapply FTInvokI; [exact Q1 | exact Q2 | apply IHHs; exact Q3] | exact Q4].
  - destruct (inv_invoc _ _ _ _ _ Ht) as [[C0 [ps [t1 [rt [Q1 [Q2 [Q3 Q4]]]]]]] | [I [ps [t1 [rt [Q1 [Q2 [Q3 Q4]]]]]]]].
    + destruct (canon_nom _ _ _ H1 Q1) as [C' [es' [Fs' [Heq [Hsub _]]]]].
      injection Heq as <- <-.
      destruct (key_class _ _ _ _ _ _ Hsub Q2) as [e0 [t' [rt' [D' [Hb [Hs1 [Hs2 [Hs3 Hok]]]]]]]].
      rewrite (m_body_fun _ _ _ H _ Hb).
      eapply FTSub; [|exact Q4].
      eapply FTSub; [|exact Hs2].
      eapply invoke_pres; try eassumption.
      * eapply typed_new_self; exact Q1.
      * eapply FTSub; [exact Q3 | exact Hs1].
    + destruct (canon_nom _ _ _ H1 Q1) as [C' [es' [Fs' [Heq [Hsub _]]]]].
      injection Heq as <- <-.
      destruct (key_iface _ _ _ _ _ _ Hsub Q2) as [e0 [t' [rt' [D' [Hb [Hs1 [Hs2 [Hs3 Hok]]]]]]]].
      rewrite (m_body_fun _ _ _ H _ Hb).
      eapply FTSub; [|exact Q4].
      eapply FTSub; [|exact Hs2].
      eapply invoke_pres; try eassumption.
      * eapply typed_new_self; exact Q1.
      * eapply FTSub; [exact Q3 | exact Hs1].
  - destruct (inv_field _ _ _ _ Ht) as [C0 [F [i0 [ff [Q1 [Q2 [Q3 [Q4 Q5]]]]]]]].
    destruct (inv_new _ _ _ _ Q1) as [Fs1 [Q6 [Q7 Q8]]].
    inversion Q8; subst.
    rewrite (Reffields_fun _ _ Q6 _ H) in Q7.
    assert (Hn : nth_error Fs i0 = Some ff) by (eapply SC_field_nth; eassumption).
    assert (Hij : i0 = i).
    { eapply (ref_inj_nth Fs i0 i ff fi); [eapply Reffields_nodup; exact H | exact Hn | exact H0 | exact Q4]. }
    subst i0. rewrite Hn in H0. injection H0 as <-.
    eapply FTSub; [|exact Q5].
    eapply (Forall2_nth_elim _ _ _ i ei _ Q7 H1).
    rewrite map_nth_error with (d := ReffieldType ff); [reflexivity|].
    apply map_nth_error. exact Hn.
  - destruct (inv_field _ _ _ _ Ht) as [C [F [i [ff [Q1 [Q2 [Q3 [Q4 Q5]]]]]]]].
    eapply FTSub; [eapply FTField; [apply IHHs; exact Q1 | exact Q2 | exact Q3 | exact Q4 | reflexivity] | exact Q5].
  - destruct (inv_new _ _ _ _ Ht) as [Fs [Q1 [Q2 Q3]]].
    eapply FTSub; [|exact Q3].
    eapply FTNew; [reflexivity | reflexivity | exact Q1 |].
    apply Forall2_nth_intro.
    + apply Forall2_length in Q2. rewrite <- Q2. symmetry. assumption.
    + intros j a b Ha Hb. destruct (Nat.eq_dec j i) as [->|Hne].
      * rewrite Ha in H0. injection H0 as <-. apply IHHs.
        eapply Forall2_nth_elim; [exact Q2 | exact H | exact Hb].
      * rewrite <- (H1 j Hne) in Ha. eapply Forall2_nth_elim; [exact Q2 | exact Ha | exact Hb].
  - destruct (inv_let _ _ _ _ Ht) as [b0 [nms [b' [Q1 [Q2 Q3]]]]].
    eapply FTSub; [|exact Q3]. eapply FTLet; [apply IHHs; exact Q1 | exact Q2].
  - destruct (inv_let _ _ _ _ Ht) as [b0 [nms [b' [Q1 [Q2 Q3]]]]].
    eapply FTSub; [|exact Q3].
    destruct (exists_fresh (nms ++ fv e)) as [y Hy].
    assert (Hy1 : ~ Elem y nms) by (intro h; apply Hy; apply in_or_app; left; exact h).
    assert (Hy2 : ~ Elem y (fv e)) by (intro h; apply Hy; apply in_or_app; right; exact h).
    pose proof (subst_typing _ _ _ (Q2 y Hy1) FEmpty y b0 FEmpty eq_refl (fun b' h => h) (fun b' h => h) v H Q1) as Q4.
    simpl in Q4. unfold unbind in Q4. rewrite (sub_open_eq y v e 0 Hy2) in Q4. exact Q4.
Qed.

Theorem type_soundness : forall (e e':expr) (t:type),
    EvalsTo e e' -> Hastype Empty e t -> isValue e' \/  exists e'', Step e' e''.
Proof.
  intros e e' t Hev Ht.
  pose proof (hastype_erase _ _ _ Ht) as Hf. simpl in Hf.
  assert (Hf' : HasFJtype FEmpty e' (erase t)).
  { revert Hf. clear Ht. induction Hev; intros Hf; [exact Hf|]. apply IHHev. eapply preservation; eassumption. }
  eapply progress. exact Hf'.
Qed.
