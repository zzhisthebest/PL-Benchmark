From Stdlib Require Import List.
Require Import Metalib.Metatheory.
Require Import Blame.

Notation "G '⊢e' t ':' T" := (typingE G t T) (at level 40, t at level 59).

Notation "G '⊢i' t ':' T" := (typingI G t T) (at level 40, t at level 59).

Fixpoint desugarTe (Te : typE) : typ :=
  match Te with
  | typE_null => typ_null
  | typE_nonnull_arrow Se Ue => typ_mod_arrow ## (desugarTe Se) (desugarTe Ue)
  | typE_safe_arrow Se Ue => typ_mod_arrow ?? (desugarTe Se) (desugarTe Ue)
  end.

Fixpoint desugarTi (Ti : typI) : typ :=
  match Ti with
  | typI_null => typ_null
  | typI_unsafe_arrow Si Ui => typ_mod_arrow !! (desugarTi Si) (desugarTi Ui)
  end.

Definition fresh_label (existing : list blame_label) : blame_label := MetatheoryAtom.Atom.fresh existing.

Definition E_l := fresh_label nil.

Definition I_l := fresh_label (E_l :: nil).

Definition E_intl := fresh_label (E_l :: I_l :: nil).

Definition I_intl := fresh_label (E_l :: I_l :: E_intl :: nil).

Definition E_lab := label_name E_l.

Definition I_lab := label_name I_l.

Definition E_int := label_name E_intl.

Definition I_int := label_name I_intl.

Definition EIlabels := E_lab ::
                       I_lab ::
                       ~~E_lab ::
                       ~~I_lab ::
                       E_int ::
                       I_int ::
                       ~~E_int ::
                       ~~I_int ::
                       nil.

Notation SafeLabels :=
  (~~I_lab :: E_lab :: I_int :: ~~I_int :: E_int :: ~~E_int :: nil).

Fixpoint desugar t :=
  match t with
  | tei_var_b n =>
    t_var_b n
  | tei_var_f x =>
    t_var_f x
  | tei_null _ =>
    t_null
  | tei_abs_exp T t =>
    t_abs (desugarTe T) (desugar t)
  | tei_abs_imp Ti t Ui =>
    t_cast (t_abs (desugarTi Ti) (desugar t))
           (typ_mod_arrow ## (desugarTi Ti) (desugarTi Ui))
           I_int
           (typ_mod_arrow !! (desugarTi Ti) (desugarTi Ui))
  | tei_app t u _ =>
    t_app (desugar t) (desugar u)
  | tei_app_safe s t u m =>
    t_app_safe (desugar s) (desugar t) (desugar u)
  | tei_cast_exp t Te Ue =>
    t_cast (desugar t) (desugarTe Te) E_int (desugarTe Ue)
  | tei_cast_imp t Ti p Ui =>
    t_cast (desugar t) (desugarTi Ti) p (desugarTi Ui)
  | tei_import_exp Te t Ti u =>
    t_app (t_abs (desugarTe Te) (desugar u))
          (t_cast (desugar t) (desugarTi Ti) I_lab (desugarTe Te))
  | tei_import_imp Ti t Te u =>
    t_app (t_abs (desugarTi Ti) (desugar u))
          (t_cast (desugar t) (desugarTe Te) E_lab (desugarTi Ti))
  end.

Fixpoint labels t :=
  match t with
  | tei_var_b _ => nil
  | tei_var_f _ => nil
  | tei_null _ => nil
  | tei_abs_exp _ t => labels t
  | tei_abs_imp _ t _ => labels t
  | tei_app t u _ => labels t ++ labels u
  | tei_app_safe s t u _ => labels s ++ labels t ++ labels u
  | tei_cast_exp t Te Ue => labels t
  | tei_cast_imp t Ti p Ui => p :: labels t
  | tei_import_exp Te t Ti u => labels t ++ labels u
  | tei_import_imp Ti t Te u => labels t ++ labels u
  end.

Definition disjoint {A} (l1 l2 : list A) :=
  forall x, In x l1 -> ~(In x l2).

Notation sfors t ls := (forall l, In l ls -> sfor t l).

Scheme typingE_mut := Induction for typingE Sort Prop
with typingI_mut := Induction for typingI Sort Prop.
Combined Scheme typing_mut from typingE_mut, typingI_mut.

Lemma neg_neg : forall l, ~~ (~~ l) = l.
Proof. intros [a|a]; reflexivity. Qed.

Lemma label_eq_dec : forall a b : label, {a = b} + {a <> b}.
Proof.
  intros [a|a] [b|b]; try (right; discriminate).
  - destruct (a == b) as [->|n]; [left; reflexivity | right; congruence].
  - destruct (a == b) as [->|n]; [left; reflexivity | right; congruence].
Defined.

Lemma EI_neg_closed : forall l, In l EIlabels -> In (~~ l) EIlabels.
Proof.
  intros l H. unfold EIlabels in *.
  simpl in H.
  destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; simpl; tauto.
Qed.

Lemma safe_in_EI : forall l, In l SafeLabels -> In l EIlabels.
Proof.
  intros l H. unfold EIlabels. simpl in H. simpl.
  destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; tauto.
Qed.

Lemma atoms_distinct :
  E_l <> I_l /\ E_l <> E_intl /\ E_l <> I_intl /\
  I_l <> E_intl /\ I_l <> I_intl /\ E_intl <> I_intl.
Proof.
  assert (h1 : ~ In I_l (E_l :: nil)) by exact (MetatheoryAtom.Atom.fresh_not_in _).
  assert (h2 : ~ In E_intl (E_l :: I_l :: nil)) by exact (MetatheoryAtom.Atom.fresh_not_in _).
  assert (h3 : ~ In I_intl (E_l :: I_l :: E_intl :: nil)) by exact (MetatheoryAtom.Atom.fresh_not_in _).
  simpl in *.
  repeat split; intro H; [apply h1 | apply h2 | apply h3 | apply h2 | apply h3 | apply h3]; rewrite H; tauto.
Qed.

Lemma cast_gen : forall s S T q l,
  sfor s l ->
  (l = q -> S ≺+ T) ->
  (~~ l = q -> S ≺- T) ->
  sfor (s ⦂ S => T @@ q) l.
Proof.
  intros s S T q l Hs Hp Hn.
  destruct (label_eq_dec l q) as [E|E].
  - subst. apply sfor_cast_pos; auto.
  - destruct (label_eq_dec (~~ l) q) as [E2|E2].
    + subst q. apply sfor_cast_neg; auto.
    + apply sfor_cast_diff; auto.
      intro H. apply E2. rewrite H. apply neg_neg.
Qed.

Lemma cast_ok : forall s S T q l,
  In l EIlabels -> ~ In q EIlabels -> sfor s l -> sfor (s ⦂ S => T @@ q) l.
Proof.
  intros s S T q l H1 H2 H3.
  apply cast_gen; auto.
  - intros ->; contradiction.
  - intros <-. exfalso. apply H2. apply EI_neg_closed; auto.
Qed.

Lemma disjoint_app_l : forall A (l1 l2 l : list A), disjoint l (l1 ++ l2) -> disjoint l l1.
Proof. intros A l1 l2 l H x Hx Hi. apply (H x Hx). apply in_or_app; auto. Qed.

Lemma disjoint_app_r : forall A (l1 l2 l : list A), disjoint l (l1 ++ l2) -> disjoint l l2.
Proof. intros A l1 l2 l H x Hx Hi. apply (H x Hx). apply in_or_app; auto. Qed.

Lemma disjoint_cons : forall A (a : A) (l2 l : list A), disjoint l (a :: l2) -> disjoint l l2 /\ ~ In a l.
Proof.
  intros A a l2 l H. split.
  - intros x Hx Hi. apply (H x Hx). right; auto.
  - intro Hin. apply (H a Hin). left; auto.
Qed.

Lemma sfor_cast_congr : forall s s' S T q l,
  (sfor s l -> sfor s' l) ->
  sfor (s ⦂ S => T @@ q) l -> sfor (s' ⦂ S => T @@ q) l.
Proof.
  intros s s' S T q l H H0.
  inversion H0; subst.
  - apply sfor_cast_pos; auto.
  - apply sfor_cast_neg; auto.
  - apply sfor_cast_diff; auto.
Qed.

Lemma labels_open : forall s k x,
  labels (open_trmEI_wrt_trmEI_rec k (tei_var_f x) s) = labels s.
Proof.
  induction s; intros k x; simpl;
    try (destruct (lt_eq_lt_dec n k) as [[|]|]; reflexivity);
    try reflexivity;
    repeat match goal with IH : forall _ _, labels _ = labels _ |- _ => rewrite IH end; reflexivity.
Qed.

Lemma sfor_open : forall s k x l,
  sfor (desugar (open_trmEI_wrt_trmEI_rec k (tei_var_f x) s)) l ->
  sfor (desugar s) l.
Proof.
  induction s; intros k x l H; simpl in *.
  - constructor.
  - constructor.
  - constructor.
  - inversion H; subst. constructor. eauto.
  - revert H. apply sfor_cast_congr.
    intro H1. inversion H1; subst. constructor. eauto.
  - inversion H; subst. constructor; [eauto | eauto]; eauto.
  - inversion H; subst. constructor; [eauto | eauto | eauto]; eauto.
  - revert H. apply sfor_cast_congr.
    intro H1. eauto.
  - revert H. apply sfor_cast_congr.
    intro H1. eauto.
  - inversion H; subst.
    match goal with H1 : sfor (t_abs _ _) _ |- _ => inversion H1; subst end.
    constructor.
    + constructor. eauto.
    + revert H4. apply sfor_cast_congr. intro H1. eauto.
  - inversion H; subst.
    match goal with H1 : sfor (t_abs _ _) _ |- _ => inversion H1; subst end.
    constructor.
    + constructor. eauto.
    + revert H4. apply sfor_cast_congr. intro H1. eauto.
Qed.

Lemma sub_refl : forall T, psub T T /\ nsub T T.
Proof.
  induction T as [|M S IHS U IHU]; [split; constructor|].
  destruct IHS as [P1 N1], IHU as [P2 N2].
  destruct M; split.
  - apply psub_arrow_nullable; auto; constructor.
  - apply nsub_arrow_nullable; auto.
  - apply psub_arrow_nullable; auto; constructor.
  - apply nsub_arrow_nullable_safe; auto.
  - apply psub_arrow_nn; auto.
  - apply nsub_arrow_nn; auto.
Qed.

Lemma ssub_sub : forall A B, ssub A B -> psub (desugarTe A) (desugarTe B) /\ nsub (desugarTe A) (desugarTe B).
Proof.
  intros A B H. induction H; simpl.
  - split; constructor.
  - split; [apply psub_null; constructor | apply nsub_null].
  - destruct IHssub1 as [P1 N1], IHssub2 as [P2 N2]. split.
    + apply psub_arrow_nn; auto.
    + apply nsub_arrow_nn; auto.
  - destruct IHssub1 as [P1 N1], IHssub2 as [P2 N2]. split.
    + apply psub_arrow_nn; auto.
    + apply nsub_arrow_nn; auto.
  - destruct IHssub1 as [P1 N1], IHssub2 as [P2 N2]. split.
    + apply psub_arrow_nullable; auto; constructor.
    + apply nsub_arrow_nullable_safe; auto.
Qed.

Lemma erase_sub : forall Te Ti, erase Te Ti ->
  nsub (desugarTi Ti) (desugarTe Te) /\ psub (desugarTe Te) (desugarTi Ti).
Proof.
  intros Te Ti H. induction H; simpl.
  - split; constructor.
  - destruct IHerase1 as [P1 N1], IHerase2 as [P2 N2]. split.
    + apply nsub_arrow_nullable; auto.
    + apply psub_arrow_nullable; auto; constructor.
  - destruct IHerase1 as [P1 N1], IHerase2 as [P2 N2]. split.
    + apply nsub_arrow_nullable; auto.
    + apply psub_arrow_nn; auto.
Qed.

Lemma nullify_erase : forall Ti Te, nullify Ti Te -> erase Te Ti.
Proof.
  intros Ti Te H. induction H; constructor; auto.
Qed.

Ltac contra_lab :=
  let H := fresh in
  intro H; exfalso;
  unfold E_lab, I_lab, E_int, I_int in H; simpl in H;
  first [discriminate H | (injection H as H; congruence)].

Lemma safe_cases : forall (P : label -> Prop),
  P (~~I_lab) -> P E_lab -> P I_int -> P (~~I_int) -> P E_int -> P (~~E_int) ->
  forall l, In l SafeLabels -> P l.
Proof.
  intros P H1 H2 H3 H4 H5 H6 l H. simpl in H.
  destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; auto.
Qed.

Lemma main :
  (forall Ge t Te,
      Ge ⊢e t : Te ->
      disjoint EIlabels (labels t) ->
      sfors (desugar t) SafeLabels) /\
  (forall Gi t Ti,
      Gi ⊢i t : Ti ->
      disjoint EIlabels (labels t) ->
      sfors (desugar t) SafeLabels).
Proof.
  destruct atoms_distinct as (d1&d2&d3&d4&d5&d6).
  apply typing_mut.
  - intros; simpl; constructor.
  - intros; simpl; constructor.
  - intros L Ge Ve sei Te Hex Ht IH Hd l Hl. simpl in *.
    pick fresh x for L.
    constructor.
    refine (sfor_open _ 0 x l _).
    apply (IH x Fr); [|exact Hl].
    unfold open_trmEI_wrt_trmEI. rewrite labels_open. exact Hd.
  - intros Ge sei tei Te Ve Hs Hte T1 IH1 T2 IH2 Hd l Hl. simpl in *.
    constructor; [apply IH1 | apply IH2]; auto;
      [eapply disjoint_app_l | eapply disjoint_app_r]; eauto.
  - intros Ge fei sei tei Te Ve T1 IH1 T2 IH2 T3 IH3 Hd l Hl. simpl in *.
    constructor; [apply IH1 | apply IH2 | apply IH3]; auto;
      [eapply disjoint_app_l | eapply disjoint_app_l, disjoint_app_r | eapply disjoint_app_r, disjoint_app_r]; eauto.
  - intros Ge sei Ve Te Hex T IH Hss Hd l Hl. simpl in *.
    destruct (ssub_sub _ _ Hss) as [P N].
    apply cast_gen; auto.
  - intros L Ge Te tei Ti uei Ve Himp Hex Htu IHu Ht IHt Hnull Hd l Hl. simpl in *.
    pick fresh x for L.
    constructor.
    + constructor.
      refine (sfor_open _ 0 x l _).
      apply (IHu x Fr); [|exact Hl].
      unfold open_trmEI_wrt_trmEI. rewrite labels_open. eapply disjoint_app_r; eauto.
    + apply cast_gen.
      * apply IHt; auto. eapply disjoint_app_l; eauto.
      * refine (safe_cases (fun l => l = I_lab -> _) _ _ _ _ _ _ l Hl); contra_lab.
      * intros _. apply (erase_sub _ _ (nullify_erase _ _ Hnull)).
  - intros; simpl; constructor.
  - intros; simpl; constructor.
  - intros L Gi Vi sei Ti Himp Ht IH Hd l Hl. simpl in *.
    pick fresh x for L.
    apply cast_gen.
    + constructor.
      refine (sfor_open _ 0 x l _).
      apply (IH x Fr); [|exact Hl].
      unfold open_trmEI_wrt_trmEI. rewrite labels_open. exact Hd.
    + intros _. destruct (sub_refl (desugarTi Ti)), (sub_refl (desugarTi Vi)).
      apply psub_arrow_nn; auto.
    + intros _. destruct (sub_refl (desugarTi Ti)), (sub_refl (desugarTi Vi)).
      apply nsub_arrow_nn; auto.
  - intros Gi sei tei Ti Vi Hs Hte T1 IH1 T2 IH2 Hd l Hl. simpl in *.
    constructor; [apply IH1 | apply IH2]; auto;
      [eapply disjoint_app_l | eapply disjoint_app_r]; eauto.
  - intros Gi fei sei tei Ti Vi Hf Hs Hte T1 IH1 T2 IH2 T3 IH3 Hd l Hl. simpl in *.
    constructor; [apply IH1 | apply IH2 | apply IH3]; auto;
      [eapply disjoint_app_l | eapply disjoint_app_l, disjoint_app_r | eapply disjoint_app_r, disjoint_app_r]; eauto.
  - intros Gi sei Vi p Ti Himp T IH Hc Hd l Hl. simpl in *.
    destruct (disjoint_cons _ _ _ _ Hd) as [Hd' Hp].
    apply cast_ok; auto using safe_in_EI.
  - intros L Gi Ti tei Te uei Vi Hex Himp Htu IHu Ht IHt Hera Hd l Hl. simpl in *.
    pick fresh x for L.
    constructor.
    + constructor.
      refine (sfor_open _ 0 x l _).
      apply (IHu x Fr); [|exact Hl].
      unfold open_trmEI_wrt_trmEI. rewrite labels_open. eapply disjoint_app_r; eauto.
    + apply cast_gen.
      * apply IHt; auto. eapply disjoint_app_l; eauto.
      * intros _. apply (erase_sub _ _ Hera).
      * refine (safe_cases (fun l => ~~ l = E_lab -> _) _ _ _ _ _ _ l Hl); contra_lab.
Qed.

Theorem explicit_cant_be_blamed :
  (forall Ge t Te,
      Ge ⊢e t : Te ->
      disjoint EIlabels (labels t) ->
      sfors (desugar t) SafeLabels) /\
  (forall Gi t Ti,
      Gi ⊢i t : Ti ->
      disjoint EIlabels (labels t) ->
      sfors (desugar t) SafeLabels).
Proof.
  exact main.
Qed.
