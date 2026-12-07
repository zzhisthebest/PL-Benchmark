Require Import syntax_ott.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Relation_Operators.

Require Import Operators_Properties.

(* ---------- Types: substitution, local closure, well-formedness ---------- *)

Fixpoint tsubst (X : typevar) (U : typ) (T : typ) : typ :=
  match T with
  | t_var_b n => t_var_b n
  | t_var_f Y => if Y == X then U else t_var_f Y
  | t_int => t_int
  | t_arrow A B => t_arrow (tsubst X U A) (tsubst X U B)
  | t_mu A => t_mu (tsubst X U A)
  end.

Fixpoint tfv (T : typ) : atoms :=
  match T with
  | t_var_b _ => empty
  | t_var_f Y => singleton Y
  | t_int => empty
  | t_arrow A B => tfv A `union` tfv B
  | t_mu A => tfv A
  end.

Fixpoint lct (k : nat) (T : typ) : Prop :=
  match T with
  | t_var_b n => n < k
  | t_var_f _ => True
  | t_int => True
  | t_arrow A B => lct k A /\ lct k B
  | t_mu A => lct (S k) A
  end.

Lemma lct_open : forall T k X,
  lct k (open_typ_wrt_typ_rec k (t_var_f X) T) -> lct (S k) T.
Proof.
  induction T; simpl; intros k X H; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in H; lia.
  - destruct H; split; eauto.
  - eauto.
Qed.

Lemma lct_open_id : forall T k j V,
  lct k T -> k <= j -> open_typ_wrt_typ_rec j V T = T.
Proof.
  induction T; simpl; intros k j V H Hle; auto.
  - destruct (lt_eq_lt_dec n j) as [[?|?]|?]; auto; lia.
  - destruct H; f_equal; eauto.
  - f_equal; eapply IHT; eauto; lia.
Qed.

Lemma WFT_lct : forall D T, WFT D T -> lct 0 T.
Proof.
  induction 1 as [| | | L D A Hw IH]; simpl; auto.
  pick fresh X for L.
  eapply lct_open; eauto.
Qed.

Lemma tsubst_open : forall T X U V k,
  lct 0 U ->
  tsubst X U (open_typ_wrt_typ_rec k V T) =
  open_typ_wrt_typ_rec k (tsubst X U V) (tsubst X U T).
Proof.
  induction T; simpl; intros X U V k HU; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destruct (t == X); simpl; auto.
    symmetry; eapply lct_open_id; eauto; lia.
  - f_equal; eauto.
  - f_equal; eauto.
Qed.

Lemma tsubst_var_neq : forall X U Y, Y <> X -> tsubst X U (t_var_f Y) = t_var_f Y.
Proof. intros X U Y H. unfold tsubst. destruct (Y == X); congruence. Qed.

Lemma tsubst_var_eq : forall X U, tsubst X U (t_var_f X) = U.
Proof. intros X U. unfold tsubst. destruct (X == X); congruence. Qed.

Lemma tsubst_fresh : forall T X U, X `notin` tfv T -> tsubst X U T = T.
Proof.
  induction T; simpl; intros X U H; auto.
  - destruct (t == X); subst; auto. fsetdec.
  - f_equal; eauto.
  - f_equal; eauto.
Qed.

Lemma WFT_mono : forall D T, WFT D T ->
  forall D', (forall Y, Y `in` dom D -> Y `in` dom D') -> WFT D' T.
Proof.
  induction 1 as [| | | L D A Hw H0]; intros D' Hd; try (constructor; auto; fail).
  - apply WFT_rec with (L := L). intros X HX.
    apply H0; auto. simpl. intros Y HY.
    apply AtomSetFacts.add_iff in HY. apply AtomSetFacts.add_iff.
    destruct HY; auto.
Qed.

Lemma WFT_subst : forall D' T, WFT D' T ->
  forall D X U, (forall Y, Y `in` dom D' -> Y = X \/ Y `in` dom D) ->
  WFT D U -> WFT D (tsubst X U T).
Proof.
  induction 1 as [D|D X H|D A B HA IHA HB IHB|L D A Hw H0]; intros D0 X0 U Hd HU; simpl; auto.
  - constructor.
  - destruct (X == X0); auto.
    destruct (Hd X H); [contradiction | constructor; auto].
  - constructor; eauto.
  - apply WFT_rec with (L := L `union` singleton X0 `union` dom D0).
    intros Y HY.
    assert (Heq : open_typ_wrt_typ (tsubst X0 U A) (t_var_f Y) =
                  tsubst X0 U (open_typ_wrt_typ A (t_var_f Y))).
    { unfold open_typ_wrt_typ. rewrite tsubst_open by (eapply WFT_lct; eauto).
      rewrite tsubst_var_neq; auto. }
    rewrite Heq. apply H0; auto.
    + simpl. intros Z HZ. apply AtomSetFacts.add_iff in HZ.
      destruct HZ as [HZ|HZ].
      * right. apply AtomSetFacts.add_iff. auto.
      * destruct (Hd Z HZ); auto; right; apply AtomSetFacts.add_iff; auto.
    + eapply WFT_mono; eauto. simpl. intros. apply AtomSetFacts.add_iff. auto.
Qed.

Lemma WFT_unfold : forall D A, WFT D (t_mu A) -> WFT D (open_typ_wrt_typ A (t_mu A)).
Proof.
  intros D A H. inversion H; subst.
  pick fresh X for (L `union` tfv A).
  assert (Heq : open_typ_wrt_typ A (t_mu A) =
                tsubst X (t_mu A) (open_typ_wrt_typ A (t_var_f X))).
  { unfold open_typ_wrt_typ. rewrite tsubst_open by (eapply WFT_lct; eauto).
    rewrite tsubst_var_eq.
    rewrite tsubst_fresh; auto. }
  rewrite Heq. eapply WFT_subst; eauto.
  simpl. intros Y HY. apply AtomSetFacts.add_iff in HY. destruct HY; auto.
Qed.

Lemma eqe2_regular : forall D H A B, eqe2 D H A B -> WFT D A /\ WFT D B.
Proof.
  induction 1; intuition auto using WFT_unfold.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma eqe2_weaken : forall D H A B, eqe2 D H A B ->
  forall H', (forall p, In p H -> In p H') -> eqe2 D H' A B.
Proof.
  induction 1; intros H' Hs.
  - apply e2_assump; auto.
  - apply e2_refl; auto.
  - eapply e2_trans; eauto.
  - eapply e2_symm; eauto.
  - apply e2_fld; auto.
  - apply e2_arrfix.
    + apply IHeqe2_1. intros p [?|?]; simpl; auto.
    + apply IHeqe2_2. intros p [?|?]; simpl; auto.
Qed.

Lemma TypCast_sound_gen : forall D E A B c,
  TypCast D E A B c -> eqe2 D (List.map snd E) A B.
Proof.
  induction 1.
  - apply e2_refl; auto.
  - apply e2_arrfix.
    + eapply eqe2_weaken; eauto. simpl; auto.
    + eapply eqe2_weaken; eauto. simpl; auto.
  - apply e2_fld; auto.
  - apply e2_symm. apply e2_fld; auto.
  - eapply e2_trans; eauto.
  - apply e2_assump; auto.
    change (A, B) with (snd (cx, (A, B))). apply in_map; auto.
  - pick fresh cx for L.
    apply e2_arrfix.
    + specialize (H0 cx Fr). simpl in H0. auto.
    + specialize (H2 cx Fr). simpl in H2. auto.
Qed.

Theorem TypCast_soundness: forall D A B c,
  TypCast D nil A B c ->
  eqe2 D nil A B.
Proof.
  intros. apply TypCast_sound_gen in H. auto.
Qed.

(* ---------- Casts: renaming, closing, local closure, weakening ---------- *)

Fixpoint csubst (x z : castvar) (c : castop) : castop :=
  match c with
  | c_var_b n => c_var_b n
  | c_var_f y => if y == x then c_var_f z else c_var_f y
  | c_id => c_id
  | c_unfold A => c_unfold A
  | c_fold A => c_fold A
  | c_arrow c1 c2 => c_arrow (csubst x z c1) (csubst x z c2)
  | c_seq c1 c2 => c_seq (csubst x z c1) (csubst x z c2)
  | c_fixc c1 => c_fixc (csubst x z c1)
  end.

Fixpoint cclose (k : nat) (x : castvar) (c : castop) : castop :=
  match c with
  | c_var_b n => c_var_b n
  | c_var_f y => if y == x then c_var_b k else c_var_f y
  | c_id => c_id
  | c_unfold A => c_unfold A
  | c_fold A => c_fold A
  | c_arrow c1 c2 => c_arrow (cclose k x c1) (cclose k x c2)
  | c_seq c1 c2 => c_seq (cclose k x c1) (cclose k x c2)
  | c_fixc c1 => c_fixc (cclose (S k) x c1)
  end.

Fixpoint lcc (k : nat) (c : castop) : Prop :=
  match c with
  | c_var_b n => n < k
  | c_var_f _ => True
  | c_id => True
  | c_unfold _ => True
  | c_fold _ => True
  | c_arrow c1 c2 => lcc k c1 /\ lcc k c2
  | c_seq c1 c2 => lcc k c1 /\ lcc k c2
  | c_fixc c1 => lcc (S k) c1
  end.

Lemma lcc_open : forall c k x,
  lcc k (open_castop_wrt_castop_rec k (c_var_f x) c) -> lcc (S k) c.
Proof.
  induction c; simpl; intros k x H; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in H; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
Qed.

Lemma TypCast_lcc : forall D E A B c, TypCast D E A B c -> lcc 0 c.
Proof.
  induction 1; simpl; auto.
  pick fresh cx for L.
  split; eapply lcc_open; eauto.
Qed.

Lemma open_cclose : forall c k x z,
  lcc k c ->
  open_castop_wrt_castop_rec k (c_var_f z) (cclose k x c) = csubst x z c.
Proof.
  induction c; intros k x z H; simpl in *; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - destruct (c == x); simpl; auto.
    destruct (lt_eq_lt_dec k k) as [[?|?]|?]; auto; lia.
  - destruct H; f_equal; eauto.
  - destruct H; f_equal; eauto.
  - f_equal; eauto.
Qed.

Lemma csubst_open_var : forall c k x z y,
  y <> x ->
  csubst x z (open_castop_wrt_castop_rec k (c_var_f y) c) =
  open_castop_wrt_castop_rec k (c_var_f y) (csubst x z c).
Proof.
  induction c; intros k x z y Hne; simpl; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destruct (y == x); congruence.
  - destruct (c == x); simpl; auto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
Qed.

Lemma uniq_rename_mid : forall (E1 E2 : cctx) x z p,
  uniq (E1 ++ (x, p) :: E2) -> z `notin` dom (E1 ++ E2) ->
  uniq (E1 ++ (z, p) :: E2).
Proof.
  intros E1 E2 x z p U Hz.
  change (uniq (E1 ++ z ~ p ++ E2)).
  change (uniq (E1 ++ x ~ p ++ E2)) in U.
  apply uniq_remove_mid in U.
  rewrite dom_app in Hz.
  apply uniq_insert_mid; auto.
Qed.

Lemma TypCast_rename : forall D G A B c, TypCast D G A B c ->
  forall E1 E2 x z p, G = E1 ++ (x, p) :: E2 -> z `notin` dom (E1 ++ E2) ->
  TypCast D (E1 ++ (z, p) :: E2) A B (csubst x z c).
Proof.
  induction 1; intros E1 E2 x0 z p HG Hz; subst; simpl.
  - apply TCast_id; auto. eapply uniq_rename_mid; eauto.
  - apply TCast_arrow; eauto.
  - apply TCast_unfold; auto. eapply uniq_rename_mid; eauto.
  - apply TCast_fold; auto. eapply uniq_rename_mid; eauto.
  - eapply TCast_seq; eauto.
  - destruct (cx == x0).
    + subst.
      assert (Hp : (A, B) = p).
      { apply (binds_mid_eq _ x0 (A, B) p E2 E1); [exact H2 | exact H1]. }
      subst. apply TCast_var; auto.
      * eapply uniq_rename_mid; eauto.
      * apply in_or_app. simpl. auto.
    + apply TCast_var; auto.
      * eapply uniq_rename_mid; eauto.
      * apply in_app_or in H2. apply in_or_app.
        destruct H2 as [?|[Heq|?]]; simpl; auto.
        inversion Heq; subst. contradiction.
  - apply TCast_fix with (L := L `union` singleton x0 `union` singleton z).
    + intros cy Hcy.
      unfold open_castop_wrt_castop.
      rewrite <- csubst_open_var by fsetdec.
      apply (H0 cy ltac:(fsetdec) ((cy, (t_arrow A1 B1, t_arrow A2 B2)) :: E1) E2 x0 z p);
        simpl; auto; try (rewrite dom_app in *; fsetdec).
    + intros cy Hcy.
      unfold open_castop_wrt_castop.
      rewrite <- csubst_open_var by fsetdec.
      apply (H2 cy ltac:(fsetdec) ((cy, (t_arrow A1 B1, t_arrow A2 B2)) :: E1) E2 x0 z p);
        simpl; auto; try (rewrite dom_app in *; fsetdec).
Qed.

Lemma TypCast_fix_intro : forall D E x A1 B1 A2 B2 c1 c2,
  x `notin` dom E ->
  TypCast D ((x, (t_arrow A1 B1, t_arrow A2 B2)) :: E) A1 A2 c1 ->
  TypCast D ((x, (t_arrow A1 B1, t_arrow A2 B2)) :: E) B1 B2 c2 ->
  TypCast D E (t_arrow A1 B1) (t_arrow A2 B2)
    (c_fixc (c_arrow (cclose 0 x c1) (cclose 0 x c2))).
Proof.
  intros D E x A1 B1 A2 B2 c1 c2 Hx H1 H2.
  apply TCast_fix with (L := dom E).
  - intros cz Hcz. unfold open_castop_wrt_castop.
    rewrite open_cclose by (eapply TypCast_lcc; eauto).
    apply (TypCast_rename _ _ _ _ _ H1 nil E x cz); simpl; auto.
  - intros cz Hcz. unfold open_castop_wrt_castop.
    rewrite open_cclose by (eapply TypCast_lcc; eauto).
    apply (TypCast_rename _ _ _ _ _ H2 nil E x cz); simpl; auto.
Qed.

Lemma TypCast_weaken : forall D E A B c, TypCast D E A B c ->
  forall E', uniq E' -> (forall a, In a E -> In a E') -> TypCast D E' A B c.
Proof.
  induction 1; intros E' U Hs.
  - apply TCast_id; auto.
  - apply TCast_arrow; auto.
  - apply TCast_unfold; auto.
  - apply TCast_fold; auto.
  - eapply TCast_seq; eauto.
  - apply TCast_var; auto.
  - apply TCast_fix with (L := L `union` dom E').
    + intros cx Hcx. apply H0; [fsetdec| |].
      * apply uniq_cons; auto.
      * intros a [?|?]; simpl; auto.
    + intros cx Hcx. apply H2; [fsetdec| |].
      * apply uniq_cons; auto.
      * intros a [?|?]; simpl; auto.
Qed.

(* ---------- Completeness ---------- *)

Definition Inv (D : tctx) (E : cctx) (H : actx) : Prop :=
  uniq E /\
  forall P Q, In (P, Q) H ->
    (exists c, TypCast D E P Q c) /\ (exists c, TypCast D E Q P c).

Lemma Inv_weaken : forall D E H E',
  Inv D E H -> uniq E' -> (forall a, In a E -> In a E') -> Inv D E' H.
Proof.
  intros D E H E' [U Hi] U' Hs. split; auto.
  intros P Q Hin. destruct (Hi P Q Hin) as [[c1 ?] [c2 ?]].
  split; [exists c1 | exists c2]; eapply TypCast_weaken; eauto.
Qed.

Lemma Inv_swap : forall D E A B H,
  Inv D E ((B, A) :: H) -> Inv D E ((A, B) :: H).
Proof.
  intros D E A B H [U Hi]. split; auto.
  intros P Q [Heq|Hin].
  - inversion Heq; subst.
    destruct (Hi Q P (or_introl eq_refl)). split; auto.
  - apply Hi. simpl; auto.
Qed.

Lemma arr_build : forall D E H A1 A2 B1 B2,
  WFT D (t_arrow A1 A2) -> WFT D (t_arrow B1 B2) -> Inv D E H ->
  (forall E', Inv D E' ((t_arrow A1 A2, t_arrow B1 B2) :: H) ->
     (exists c, TypCast D E' A1 B1 c) /\ (exists c, TypCast D E' B1 A1 c)) ->
  (forall E', Inv D E' ((t_arrow A1 A2, t_arrow B1 B2) :: H) ->
     (exists c, TypCast D E' A2 B2 c) /\ (exists c, TypCast D E' B2 A2 c)) ->
  exists c, TypCast D E (t_arrow A1 A2) (t_arrow B1 B2) c.
Proof.
  intros D E H A1 A2 B1 B2 WA WB HI IH1 IH2.
  set (A := t_arrow A1 A2) in *. set (B := t_arrow B1 B2) in *.
  destruct HI as [U Hi].
  pick fresh x for (dom E).
  pick fresh y for (dom E `union` singleton x).
  assert (Ux : uniq ((x, (A, B)) :: E)) by (apply uniq_cons; auto).
  assert (Uy : uniq ((y, (B, A)) :: (x, (A, B)) :: E))
    by (apply uniq_cons; simpl; auto).
  assert (Ixy : Inv D ((y, (B, A)) :: (x, (A, B)) :: E) ((A, B) :: H)).
  { split; auto. intros P Q [Heq|Hin].
    - inversion Heq; subst. split.
      + exists (c_var_f x). apply TCast_var; simpl; auto.
      + exists (c_var_f y). apply TCast_var; simpl; auto.
    - apply (Inv_weaken D E H); [split; auto | auto | | simpl; auto].
      intros a Ha; simpl; auto. }
  destruct (IH1 _ Ixy) as [_ [d1 Hd1]].
  destruct (IH2 _ Ixy) as [_ [d2 Hd2]].
  assert (HR : TypCast D ((x, (A, B)) :: E) B A
                 (c_fixc (c_arrow (cclose 0 y d1) (cclose 0 y d2)))).
  { apply TypCast_fix_intro; simpl; auto. }
  assert (Ix : Inv D ((x, (A, B)) :: E) ((A, B) :: H)).
  { split; auto. intros P Q [Heq|Hin].
    - inversion Heq; subst. split.
      + exists (c_var_f x). apply TCast_var; simpl; auto.
      + eexists; eauto.
    - apply (Inv_weaken D E H); [split; auto | auto | | simpl; auto].
      intros a Ha; simpl; auto. }
  destruct (IH1 _ Ix) as [[c1 Hc1] _].
  destruct (IH2 _ Ix) as [[c2 Hc2] _].
  eexists. apply TypCast_fix_intro; eauto.
Qed.

Lemma TypCast_complete_gen : forall D H A B, eqe2 D H A B ->
  forall E, Inv D E H ->
  (exists c, TypCast D E A B c) /\ (exists c, TypCast D E B A c).
Proof.
  induction 1 as [| | | | |D H A1 A2 B1 B2 Hd1 IHeqe2_1 Hd2 IHeqe2_2]; intros E HI.
  - destruct HI as [U Hi]. apply Hi; auto.
  - destruct HI as [U Hi]. split; exists c_id; apply TCast_id; auto.
  - destruct (IHeqe2_1 E HI) as [[c1 ?] [c1' ?]].
    destruct (IHeqe2_2 E HI) as [[c2 ?] [c2' ?]].
    split; eexists; eapply TCast_seq; eauto.
  - destruct (IHeqe2 E HI). split; auto.
  - destruct HI as [U Hi]. split; eexists.
    + apply TCast_unfold; auto.
    + apply TCast_fold; auto.
  - destruct (eqe2_regular _ _ _ _ Hd1) as [WA1 WB1].
    destruct (eqe2_regular _ _ _ _ Hd2) as [WA2 WB2].
    split.
    + eapply arr_build; eauto; constructor; auto.
    + eapply arr_build; [constructor; eauto | constructor; eauto | eauto | |];
        intros E' HE'; apply Inv_swap in HE';
        [destruct (IHeqe2_1 E' HE') | destruct (IHeqe2_2 E' HE')]; split; auto.
Qed.

Theorem TypCast_completeness: forall D A B,
  eqe2 D nil A B ->
  exists c, TypCast D nil A B c.
Proof.
  intros D A B H.
  destruct (TypCast_complete_gen _ _ _ _ H nil) as [? _]; auto.
  split; [apply uniq_nil | intros P Q []].
Qed.

