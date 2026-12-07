Require Import syntax_ott.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Relation_Operators.

Require Import Operators_Properties.

(* ---------- helpers on types ---------- *)

Fixpoint fv_typ (A:typ) : atoms :=
  match A with
  | t_var_b _ => {}
  | t_var_f X => {{X}}
  | t_int => {}
  | t_arrow A B => fv_typ A `union` fv_typ B
  | t_mu A => fv_typ A
  end.

Fixpoint subst_typ (X:atom) (T:typ) (A:typ) : typ :=
  match A with
  | t_var_b n => t_var_b n
  | t_var_f Y => if Y == X then T else t_var_f Y
  | t_int => t_int
  | t_arrow A B => t_arrow (subst_typ X T A) (subst_typ X T B)
  | t_mu A => t_mu (subst_typ X T A)
  end.

Fixpoint cl_t (n:nat) (A:typ) : Prop :=
  match A with
  | t_var_b m => m < n
  | t_var_f _ => True
  | t_int => True
  | t_arrow A B => cl_t n A /\ cl_t n B
  | t_mu A => cl_t (S n) A
  end.

Lemma cl_t_open_ge : forall A n k T,
  n <= k -> cl_t n A -> open_typ_wrt_typ_rec k T A = A.
Proof.
  induction A; intros n0 k T Hnk Hc; simpl in *.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; [reflexivity|lia|lia].
  - reflexivity.
  - reflexivity.
  - destruct Hc as [H1 H2]. rewrite (IHA1 n0 k T Hnk H1), (IHA2 n0 k T Hnk H2). reflexivity.
  - rewrite (IHA (S n0) (S k) T); [reflexivity | lia | assumption].
Qed.

Lemma cl_t_open_inv : forall A n X,
  cl_t n (open_typ_wrt_typ_rec n (t_var_f X) A) -> cl_t (S n) A.
Proof.
  induction A; intros m X Hc; simpl in *.
  - destruct (lt_eq_lt_dec n m) as [[?|?]|?]; simpl in Hc; lia.
  - trivial.
  - trivial.
  - destruct Hc as [H1 H2]. split; eauto.
  - eauto.
Qed.

Lemma WFT_cl : forall D A, WFT D A -> cl_t 0 A.
Proof.
  intros D A H. induction H; simpl; auto.
  destruct (atom_fresh L) as [X HX].
  eapply cl_t_open_inv. apply (H0 X HX).
Qed.

Lemma subst_typ_open_rec : forall X T, cl_t 0 T -> forall A k U,
  subst_typ X T (open_typ_wrt_typ_rec k U A)
  = open_typ_wrt_typ_rec k (subst_typ X T U) (subst_typ X T A).
Proof.
  intros X T HT. induction A as [n|Y| |A1 IHA1 A2 IHA2|A IHA]; intros k U; simpl.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - destruct (Y == X); simpl.
    + symmetry. apply (cl_t_open_ge T 0); [lia | assumption].
    + reflexivity.
  - reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA. reflexivity.
Qed.

Lemma subst_typ_intro : forall A k X T,
  X `notin` fv_typ A ->
  open_typ_wrt_typ_rec k T A = subst_typ X T (open_typ_wrt_typ_rec k (t_var_f X) A).
Proof.
  induction A as [n|Y| |A1 IHA1 A2 IHA2|A IHA]; intros k X0 T Hn; simpl in *.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl.
    + reflexivity.
    + match goal with |- context [if ?c then _ else _] => destruct c as [_|Hne]; [reflexivity | exfalso; apply Hne; reflexivity] end.
    + reflexivity.
  - destruct (Y == X0); [fsetdec | reflexivity].
  - reflexivity.
  - rewrite <- IHA1, <- IHA2; [reflexivity | fsetdec | fsetdec].
  - rewrite <- IHA; [reflexivity | assumption].
Qed.

Lemma WFT_weaken : forall D A, WFT D A ->
  forall D', (forall X, X `in` dom D -> X `in` dom D') -> WFT D' A.
Proof.
  intros D A H. induction H; intros D' Hd.
  - constructor.
  - constructor. auto.
  - constructor; auto.
  - eapply WFT_rec. intros X HX. apply H0; [exact HX|].
    intros Z HZ. simpl in *.
    destruct (Z == X).
    + subst. fsetdec.
    + assert (Z `in` dom D) by fsetdec. specialize (Hd Z H1). fsetdec.
Qed.

Lemma subst_WFT : forall D A, WFT D A ->
  forall D1 D2 X T, D = D1 ++ (X, tt) :: D2 ->
  WFT (D1 ++ D2) T -> cl_t 0 T -> WFT (D1 ++ D2) (subst_typ X T A).
Proof.
  intros D A H. induction H; intros D1 D2 X0 T Heq HT Hc; subst; simpl.
  - constructor.
  - destruct (X == X0).
    + assumption.
    + constructor. rewrite dom_app in *. simpl in *. fsetdec.
  - constructor; eauto.
  - eapply WFT_rec with (L := add X0 L). intros Y HY.
    assert (HY1 : Y `notin` L) by fsetdec.
    assert (HY2 : Y <> X0) by fsetdec.
    unfold open_typ_wrt_typ.
    assert (Hs := H0 Y HY1 ((Y,tt)::D1) D2 X0 T eq_refl).
    simpl in Hs.
    assert (HT' : WFT ((Y,tt) :: D1 ++ D2) T).
    { eapply WFT_weaken; [exact HT|]. intros Z HZ. simpl. fsetdec. }
    specialize (Hs HT' Hc).
    unfold open_typ_wrt_typ in Hs.
    rewrite subst_typ_open_rec in Hs by assumption.
    simpl in Hs. match type of Hs with context [if ?c then _ else _] => destruct c; [congruence|] end. exact Hs.
Qed.

Lemma WFT_open : forall D A, WFT D (t_mu A) -> WFT D (open_typ_wrt_typ A (t_mu A)).
Proof.
  intros D A H. assert (Hc := WFT_cl _ _ H).
  inversion H; subst.
  match goal with Hb : forall X, X `notin` ?L0 -> _ |- _ =>
    destruct (atom_fresh (L0 `union` fv_typ A)) as [Y HY];
    unfold open_typ_wrt_typ;
    rewrite (subst_typ_intro A 0 Y (t_mu A)) by fsetdec;
    exact (subst_WFT _ _ (Hb Y ltac:(fsetdec)) nil D Y (t_mu A) eq_refl H Hc)
  end.
Qed.

Lemma eqe2_WFT : forall D H A B, eqe2 D H A B -> WFT D A /\ WFT D B.
Proof.
  intros D H A B He. induction He.
  - auto.
  - auto.
  - tauto.
  - tauto.
  - split; [assumption | apply WFT_open; assumption].
  - destruct IHHe1, IHHe2. split; constructor; assumption.
Qed.

(* ---------- helpers on casts ---------- *)

Fixpoint subst_c (y:atom) (r:castop) (c:castop) : castop :=
  match c with
  | c_var_b n => c_var_b n
  | c_var_f z => if z == y then r else c_var_f z
  | c_id => c_id
  | c_unfold A => c_unfold A
  | c_fold A => c_fold A
  | c_arrow c1 c2 => c_arrow (subst_c y r c1) (subst_c y r c2)
  | c_seq c1 c2 => c_seq (subst_c y r c1) (subst_c y r c2)
  | c_fixc c => c_fixc (subst_c y r c)
  end.

Fixpoint close_c_rec (k:nat) (x:atom) (c:castop) : castop :=
  match c with
  | c_var_b n => c_var_b n
  | c_var_f z => if z == x then c_var_b k else c_var_f z
  | c_id => c_id
  | c_unfold A => c_unfold A
  | c_fold A => c_fold A
  | c_arrow c1 c2 => c_arrow (close_c_rec k x c1) (close_c_rec k x c2)
  | c_seq c1 c2 => c_seq (close_c_rec k x c1) (close_c_rec k x c2)
  | c_fixc c => c_fixc (close_c_rec (S k) x c)
  end.

Fixpoint cl_c (n:nat) (c:castop) : Prop :=
  match c with
  | c_var_b m => m < n
  | c_var_f _ => True
  | c_id => True
  | c_unfold _ => True
  | c_fold _ => True
  | c_arrow c1 c2 => cl_c n c1 /\ cl_c n c2
  | c_seq c1 c2 => cl_c n c1 /\ cl_c n c2
  | c_fixc c => cl_c (S n) c
  end.

Lemma cl_c_open_ge : forall c n k u,
  n <= k -> cl_c n c -> open_castop_wrt_castop_rec k u c = c.
Proof.
  induction c as [m|z| |A|A|c1 IH1 c2 IH2|c1 IH1 c2 IH2|c IH]; intros n k u Hnk Hc; simpl in *.
  - destruct (lt_eq_lt_dec m k) as [[?|?]|?]; [reflexivity|lia|lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct Hc as [H1 H2]. rewrite (IH1 n k u Hnk H1), (IH2 n k u Hnk H2). reflexivity.
  - destruct Hc as [H1 H2]. rewrite (IH1 n k u Hnk H1), (IH2 n k u Hnk H2). reflexivity.
  - rewrite (IH (S n) (S k) u); [reflexivity | lia | assumption].
Qed.

Lemma cl_c_open_inv : forall c n x,
  cl_c n (open_castop_wrt_castop_rec n (c_var_f x) c) -> cl_c (S n) c.
Proof.
  induction c as [m|z| |A|A|c1 IH1 c2 IH2|c1 IH1 c2 IH2|c IH]; intros n x Hc; simpl in *.
  - destruct (lt_eq_lt_dec m n) as [[?|?]|?]; simpl in Hc; lia.
  - trivial.
  - trivial.
  - trivial.
  - trivial.
  - destruct Hc as [H1 H2]. split; eauto.
  - destruct Hc as [H1 H2]. split; eauto.
  - eauto.
Qed.

Lemma TypCast_cl : forall D E A B c, TypCast D E A B c -> cl_c 0 c.
Proof.
  intros D E A B c H. induction H; simpl; auto.
  - destruct (atom_fresh L) as [x Hx].
    split; eapply cl_c_open_inv; [apply (H0 x Hx) | apply (H2 x Hx)].
Qed.

Lemma subst_c_open_var : forall y r, cl_c 0 r -> forall c k x,
  x <> y ->
  open_castop_wrt_castop_rec k (c_var_f x) (subst_c y r c)
  = subst_c y r (open_castop_wrt_castop_rec k (c_var_f x) c).
Proof.
  intros y r Hr.
  induction c as [m|z| |A|A|c1 IH1 c2 IH2|c1 IH1 c2 IH2|c IH]; intros k x Hxy; simpl.
  - destruct (lt_eq_lt_dec m k) as [[?|?]|?]; simpl.
    + reflexivity.
    + match goal with |- context [if ?c then _ else _] => destruct c; [congruence | reflexivity] end.
    + reflexivity.
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + apply (cl_c_open_ge r 0); [lia | assumption].
    + simpl. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IH1, IH2 by assumption. reflexivity.
  - rewrite IH1, IH2 by assumption. reflexivity.
  - rewrite IH by assumption. reflexivity.
Qed.

Lemma close_open_c : forall c k x u,
  cl_c k c -> open_castop_wrt_castop_rec k u (close_c_rec k x c) = subst_c x u c.
Proof.
  induction c as [m|z| |A|A|c1 IH1 c2 IH2|c1 IH1 c2 IH2|c IH]; intros k x u Hc; simpl in *.
  - destruct (lt_eq_lt_dec m k) as [[?|?]|?]; [reflexivity|lia|lia].
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + simpl. destruct (lt_eq_lt_dec k k) as [[?|?]|?]; [lia|reflexivity|lia].
    + simpl. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct Hc. rewrite IH1, IH2 by assumption. reflexivity.
  - destruct Hc. rewrite IH1, IH2 by assumption. reflexivity.
  - rewrite IH by assumption. reflexivity.
Qed.

Lemma TypCast_weaken : forall D E A B c, TypCast D E A B c ->
  forall E', uniq E' -> (forall p, In p E -> In p E') -> TypCast D E' A B c.
Proof.
  intros D E A B c H. induction H; intros E' Hu Hs.
  - apply TCast_id; assumption.
  - apply TCast_arrow; auto.
  - apply TCast_unfold; assumption.
  - apply TCast_fold; assumption.
  - eapply TCast_seq; eauto.
  - eapply TCast_var; eauto.
  - eapply TCast_fix with (L := L `union` dom E').
    + intros cx Hcx. apply H0; [fsetdec | | ].
      * apply uniq_push; [assumption | fsetdec].
      * intros p Hp. simpl in Hp |- *. destruct Hp; [left; assumption | right; auto].
    + intros cx Hcx. apply H2; [fsetdec | | ].
      * apply uniq_push; [assumption | fsetdec].
      * intros p Hp. simpl in Hp |- *. destruct Hp; [left; assumption | right; auto].
Qed.

Lemma TypCast_subst : forall D E A B c, TypCast D E A B c ->
  forall E1 E2 y P Q r, E = E1 ++ (y, (P, Q)) :: E2 ->
  TypCast D E2 P Q r -> cl_c 0 r ->
  TypCast D (E1 ++ E2) A B (subst_c y r c).
Proof.
  intros D E A B c H. induction H; intros E1 E2 y P Q r Heq Hr Hc; subst; simpl.
  - apply TCast_id; [assumption|]. eapply (uniq_remove_mid _ E1 [(y,(P,Q))] E2). simpl. assumption.
  - apply TCast_arrow; eauto.
  - apply TCast_unfold; [assumption|]. eapply (uniq_remove_mid _ E1 [(y,(P,Q))] E2). simpl. assumption.
  - apply TCast_fold; [assumption|]. eapply (uniq_remove_mid _ E1 [(y,(P,Q))] E2). simpl. assumption.
  - eapply TCast_seq; eauto.
  - assert (Hu' : uniq (E1 ++ E2)).
    { eapply (uniq_remove_mid _ E1 [(y,(P,Q))] E2). simpl. assumption. }
    match goal with |- context [if ?c then _ else _] => destruct (c) as [Hcy|Hcy] end.
    + subst cx.
      assert (Hbu : (A, B) = (P, Q)).
      { eapply binds_unique; [exact H2 | | exact H1].
        unfold binds. apply in_or_app. right. left. reflexivity. }
      inversion Hbu; subst.
      eapply TypCast_weaken; [exact Hr | exact Hu' |].
      intros p Hp. apply in_or_app. right. assumption.
    + eapply TCast_var; [assumption | assumption | assumption |].
      apply in_app_or in H2. apply in_or_app.
      destruct H2 as [H2 | [H2 | H2]]; [left; assumption | | right; assumption].
      inversion H2; subst. congruence.
  - eapply TCast_fix with (L := L `union` {{ y }}).
    + intros cx Hcx.
      assert (Hne : cx <> y) by fsetdec.
      unfold open_castop_wrt_castop. rewrite subst_c_open_var by assumption.
      apply (H0 cx ltac:(fsetdec) ((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: E1) E2 y P Q r); auto.
    + intros cx Hcx.
      assert (Hne : cx <> y) by fsetdec.
      unfold open_castop_wrt_castop. rewrite subst_c_open_var by assumption.
      apply (H2 cx ltac:(fsetdec) ((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: E1) E2 y P Q r); auto.
Qed.

Lemma TypCast_rename : forall D E P Q A B c x x',
  TypCast D ((x, (P, Q)) :: E) A B c ->
  WFT D P -> WFT D Q -> uniq E -> x `notin` dom E -> x' `notin` dom E -> x' <> x ->
  TypCast D ((x', (P, Q)) :: E) A B (subst_c x (c_var_f x') c).
Proof.
  intros D E P Q A B c x x' H HP HQ Hu Hx Hx' Hne.
  assert (Hu2 : uniq ((x, (P,Q)) :: (x', (P,Q)) :: E)).
  { apply uniq_push; [apply uniq_push; assumption | simpl; fsetdec]. }
  assert (Hw : TypCast D ((x, (P,Q)) :: (x', (P,Q)) :: E) A B c).
  { eapply TypCast_weaken; [exact H | exact Hu2 |].
    intros p Hp. simpl in Hp |- *. destruct Hp; [left; assumption | right; right; assumption]. }
  assert (Hv : TypCast D ((x', (P,Q)) :: E) P Q (c_var_f x')).
  { apply TCast_var; [assumption | assumption | | left; reflexivity].
    apply uniq_push; assumption. }
  exact (TypCast_subst _ _ _ _ _ Hw nil ((x', (P,Q)) :: E) x P Q (c_var_f x') eq_refl Hv I).
Qed.

Lemma Fix_intro : forall D E a1 b1 a2 b2 x c1 c2,
  WFT D (t_arrow a1 b1) -> WFT D (t_arrow a2 b2) -> uniq E -> x `notin` dom E ->
  TypCast D ((x, (t_arrow a1 b1, t_arrow a2 b2)) :: E) a1 a2 c1 ->
  TypCast D ((x, (t_arrow a1 b1, t_arrow a2 b2)) :: E) b1 b2 c2 ->
  TypCast D E (t_arrow a1 b1) (t_arrow a2 b2)
    (c_fixc (c_arrow (close_c_rec 0 x c1) (close_c_rec 0 x c2))).
Proof.
  intros D E a1 b1 a2 b2 x c1 c2 W1 W2 Hu Hx H1 H2.
  assert (Hc1 := TypCast_cl _ _ _ _ _ H1).
  assert (Hc2 := TypCast_cl _ _ _ _ _ H2).
  apply TCast_fix with (L := dom E `union` {{ x }}).
  - intros cx Hcx. unfold open_castop_wrt_castop.
    rewrite close_open_c by assumption.
    apply TypCast_rename; [exact H1 | assumption | assumption | assumption | assumption | fsetdec | fsetdec].
  - intros cx Hcx. unfold open_castop_wrt_castop.
    rewrite close_open_c by assumption.
    apply TypCast_rename; [exact H2 | assumption | assumption | assumption | assumption | fsetdec | fsetdec].
Qed.

Lemma Arrfix_build : forall D E a1 b1 a2 b2 x y c1 c1' c2 c2',
  WFT D (t_arrow a1 b1) -> WFT D (t_arrow a2 b2) -> uniq E ->
  x `notin` dom E -> y `notin` dom E -> y <> x ->
  TypCast D ((y, (t_arrow a2 b2, t_arrow a1 b1)) :: (x, (t_arrow a1 b1, t_arrow a2 b2)) :: E) a1 a2 c1 ->
  TypCast D ((y, (t_arrow a2 b2, t_arrow a1 b1)) :: (x, (t_arrow a1 b1, t_arrow a2 b2)) :: E) a2 a1 c1' ->
  TypCast D ((y, (t_arrow a2 b2, t_arrow a1 b1)) :: (x, (t_arrow a1 b1, t_arrow a2 b2)) :: E) b1 b2 c2 ->
  TypCast D ((y, (t_arrow a2 b2, t_arrow a1 b1)) :: (x, (t_arrow a1 b1, t_arrow a2 b2)) :: E) b2 b1 c2' ->
  exists F, TypCast D E (t_arrow a1 b1) (t_arrow a2 b2) F.
Proof.
  intros D E a1 b1 a2 b2 x y c1 c1' c2 c2' W1 W2 Hu Hx Hy Hyx H1 H1' H2 H2'.
  assert (Hux : uniq ((x, (t_arrow a1 b1, t_arrow a2 b2)) :: E)).
  { apply uniq_push; assumption. }
  assert (Hyx' : y `notin` dom ((x, (t_arrow a1 b1, t_arrow a2 b2)) :: E)).
  { simpl. fsetdec. }
  set (R := c_fixc (c_arrow (close_c_rec 0 y c1') (close_c_rec 0 y c2'))).
  assert (HR : TypCast D ((x, (t_arrow a1 b1, t_arrow a2 b2)) :: E)
                 (t_arrow a2 b2) (t_arrow a1 b1) R).
  { apply Fix_intro; [assumption | assumption | assumption | assumption | assumption | assumption]. }
  assert (HRc := TypCast_cl _ _ _ _ _ HR).
  assert (H1s := TypCast_subst _ _ _ _ _ H1 nil _ y _ _ R eq_refl HR HRc).
  assert (H2s := TypCast_subst _ _ _ _ _ H2 nil _ y _ _ R eq_refl HR HRc).
  simpl in H1s, H2s.
  exact (ex_intro _ _ (Fix_intro D E a1 b1 a2 b2 x _ _ W1 W2 Hu Hx H1s H2s)).
Qed.

Lemma TypCast_swap : forall D p q E A B c,
  TypCast D (p :: q :: E) A B c -> uniq (q :: p :: E) -> TypCast D (q :: p :: E) A B c.
Proof.
  intros. eapply TypCast_weaken; [eassumption | assumption |].
  intros r Hr. simpl in *. tauto.
Qed.

Lemma completeness_gen : forall D H A B, eqe2 D H A B ->
  forall E, uniq E ->
  (forall P Q, In (P, Q) H -> (exists x, In (x, (P, Q)) E) /\ exists c, TypCast D E Q P c) ->
  (exists c, TypCast D E A B c) /\ (exists c, TypCast D E B A c).
Proof.
  intros D H A B He. induction He; intros E Hu Hp.
  - destruct (Hp _ _ H0) as [[x Hx] [c Hc]].
    split; [|eauto]. exists (c_var_f x). apply TCast_var; assumption.
  - split; exists c_id; apply TCast_id; assumption.
  - destruct (IHHe1 E Hu Hp) as [[c1 T1] [c1' T1']].
    destruct (IHHe2 E Hu Hp) as [[c2 T2] [c2' T2']].
    split; [exists (c_seq c1 c2) | exists (c_seq c2' c1')]; eapply TCast_seq; eassumption.
  - destruct (IHHe E Hu Hp) as [? ?]. tauto.
  - split; [exists (c_unfold (t_mu A)) | exists (c_fold (t_mu A))].
    + apply TCast_unfold; assumption.
    + apply TCast_fold; assumption.
  - destruct (eqe2_WFT _ _ _ _ He1) as [WA1 WB1].
    destruct (eqe2_WFT _ _ _ _ He2) as [WA2 WB2].
    assert (WP : WFT D (t_arrow A1 A2)) by (constructor; assumption).
    assert (WQ : WFT D (t_arrow B1 B2)) by (constructor; assumption).
    destruct (atom_fresh (dom E)) as [x Hx].
    destruct (atom_fresh (dom E `union` {{ x }})) as [y Hy].
    assert (Hux : uniq ((x, (t_arrow A1 A2, t_arrow B1 B2)) :: E)) by (apply uniq_push; assumption).
    assert (Hu'' : uniq ((y, (t_arrow B1 B2, t_arrow A1 A2)) :: (x, (t_arrow A1 A2, t_arrow B1 B2)) :: E)).
    { apply uniq_push; [assumption | simpl; fsetdec]. }
    assert (Hu3 : uniq ((x, (t_arrow A1 A2, t_arrow B1 B2)) :: (y, (t_arrow B1 B2, t_arrow A1 A2)) :: E)).
    { apply uniq_push; [apply uniq_push; [assumption | fsetdec] | simpl; fsetdec]. }
    assert (Hsub : forall p, In p E ->
      In p ((y, (t_arrow B1 B2, t_arrow A1 A2)) :: (x, (t_arrow A1 A2, t_arrow B1 B2)) :: E)).
    { intros p Hp'. simpl. right. right. assumption. }
    assert (Hp2 : forall P Q, In (P, Q) ((t_arrow A1 A2, t_arrow B1 B2) :: H) ->
      (exists x0, In (x0, (P, Q)) ((y, (t_arrow B1 B2, t_arrow A1 A2)) :: (x, (t_arrow A1 A2, t_arrow B1 B2)) :: E))
      /\ exists c, TypCast D ((y, (t_arrow B1 B2, t_arrow A1 A2)) :: (x, (t_arrow A1 A2, t_arrow B1 B2)) :: E) Q P c).
    { intros P Q HPQ. simpl in HPQ. destruct HPQ as [HPQ | HPQ].
      - inversion HPQ; subst. split.
        + exists x. simpl. right. left. reflexivity.
        + exists (c_var_f y). apply TCast_var; [assumption | assumption | assumption | left; reflexivity].
      - destruct (Hp _ _ HPQ) as [[x0 Hx0] [c Hc]]. split.
        + exists x0. apply Hsub. assumption.
        + exists c. eapply TypCast_weaken; [exact Hc | exact Hu'' | exact Hsub]. }
    destruct (IHHe1 _ Hu'' Hp2) as [[c1 T1] [c1' T1']].
    destruct (IHHe2 _ Hu'' Hp2) as [[c2 T2] [c2' T2']].
    split.
    + eapply Arrfix_build with (x := x) (y := y);
        [exact WP | exact WQ | exact Hu | exact Hx | fsetdec | fsetdec | exact T1 | exact T1' | exact T2 | exact T2'].
    + eapply Arrfix_build with (x := y) (y := x) (c1 := c1') (c1' := c1) (c2 := c2') (c2' := c2);
        [exact WQ | exact WP | exact Hu | fsetdec | exact Hx | fsetdec
        | exact (TypCast_swap _ _ _ _ _ _ _ T1' Hu3) | exact (TypCast_swap _ _ _ _ _ _ _ T1 Hu3)
        | exact (TypCast_swap _ _ _ _ _ _ _ T2' Hu3) | exact (TypCast_swap _ _ _ _ _ _ _ T2 Hu3)].
Qed.
Lemma eqe2_weaken : forall D H A B, eqe2 D H A B ->
  forall H', (forall p, In p H -> In p H') -> eqe2 D H' A B.
Proof.
  intros D H A B He. induction He; intros H' Hs.
  - apply e2_assump; auto.
  - apply e2_refl; assumption.
  - eapply e2_trans; eauto.
  - apply e2_symm; auto.
  - apply e2_fld; assumption.
  - apply e2_arrfix; [apply IHHe1 | apply IHHe2];
      intros p Hp; simpl in Hp |- *; destruct Hp; auto.
Qed.

Lemma soundness_gen : forall D E A B c, TypCast D E A B c ->
  eqe2 D (@List.map (atom * (typ * typ)) (typ * typ) (@snd atom (typ * typ)) E) A B.
Proof.
  intros D E A B c H. induction H.
  - apply e2_refl; assumption.
  - apply e2_arrfix;
      [eapply eqe2_weaken; [exact IHTypCast1|] | eapply eqe2_weaken; [exact IHTypCast2|]];
      intros p Hp; simpl; right; assumption.
  - apply e2_fld; assumption.
  - apply e2_symm, e2_fld; assumption.
  - eapply e2_trans; eassumption.
  - apply e2_assump; [|assumption|assumption].
    apply in_map_iff. exists (cx, (A, B)). split; [reflexivity | assumption].
  - destruct (atom_fresh L) as [cx Hcx].
    apply e2_arrfix; [exact (H0 cx Hcx) | exact (H2 cx Hcx)].
Qed.

Theorem TypCast_soundness: forall D A B c,
  TypCast D nil A B c ->
  eqe2 D nil A B.
Proof.
  intros D A B c H. exact (soundness_gen _ _ _ _ _ H).
Qed.

Theorem TypCast_completeness: forall D A B,
  eqe2 D nil A B ->
  exists c, TypCast D nil A B c.
Proof.
  intros D A B H.
  destruct (completeness_gen _ _ _ _ H nil ltac:(constructor) ltac:(intros P Q HIn; inversion HIn)) as [[c Hc] _].
  exists c. exact Hc.
Qed.
