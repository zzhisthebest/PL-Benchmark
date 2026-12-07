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


(* ---------- helpers ---------- *)

Lemma fresh_labels_distinct :
  E_l <> I_l /\ E_l <> E_intl /\ E_l <> I_intl /\
  I_l <> E_intl /\ I_l <> I_intl /\ E_intl <> I_intl.
Proof.
  pose proof (MetatheoryAtom.Atom.fresh_not_in (E_l :: nil)) as H1.
  pose proof (MetatheoryAtom.Atom.fresh_not_in (E_l :: I_l :: nil)) as H2.
  pose proof (MetatheoryAtom.Atom.fresh_not_in (E_l :: I_l :: E_intl :: nil)) as H3.
  fold I_l in H1. fold E_intl in H2. fold I_intl in H3.
  simpl in *. intuition.
Qed.

Ltac lab_neq :=
  let H := fresh in
  pose proof fresh_labels_distinct as H;
  cbv beta iota delta [neglabel_fun E_lab I_lab E_int I_int] in *;
  intuition congruence.

Ltac ih_tac :=
  first [ assumption
        | match goal with IH : forall l : label, _ -> sfor ?t l |- sfor ?t _ =>
            apply IH; simpl; intuition end ].

Ltac diff_tac := apply sfor_cast_diff; [ih_tac | lab_neq | lab_neq].

Lemma sfor_cast_inv : forall s S q T p,
  sfor (t_cast s S q T) p ->
  sfor s p /\ (forall s', sfor s' p -> sfor (t_cast s' S q T) p).
Proof.
  intros s S q T p H; inversion H; subst; split; auto; intros.
  - apply sfor_cast_pos; auto.
  - apply sfor_cast_neg; auto.
  - apply sfor_cast_diff; auto.
Qed.

Lemma sfor_open_desugar : forall x t k lb,
  sfor (desugar (open_trmEI_wrt_trmEI_rec k (tei_var_f x) t)) lb ->
  sfor (desugar t) lb.
Proof.
  intros x t; induction t; intros k lb H; simpl in *.
  - constructor.
  - constructor.
  - constructor.
  - inversion H; subst; constructor; eauto.
  - apply sfor_cast_inv in H as [H1 H2]. apply H2.
    inversion H1; subst; constructor; eauto.
  - inversion H; subst; constructor; eauto.
  - inversion H; subst; constructor; eauto.
  - apply sfor_cast_inv in H as [H1 H2]. apply H2. eauto.
  - apply sfor_cast_inv in H as [H1 H2]. apply H2. eauto.
  - inversion H; subst.
    match goal with H: sfor (t_abs _ _) _ |- _ => inversion H; subst end.
    match goal with H: sfor (t_cast _ _ _ _) _ |- _ =>
      let A := fresh in let B := fresh in
      apply sfor_cast_inv in H as [A B];
      constructor; [constructor; eauto | apply B; eauto] end.
  - inversion H; subst.
    match goal with H: sfor (t_abs _ _) _ |- _ => inversion H; subst end.
    match goal with H: sfor (t_cast _ _ _ _) _ |- _ =>
      let A := fresh in let B := fresh in
      apply sfor_cast_inv in H as [A B];
      constructor; [constructor; eauto | apply B; eauto] end.
Qed.

Lemma labels_open : forall x t k,
  labels (open_trmEI_wrt_trmEI_rec k (tei_var_f x) t) = labels t.
Proof.
  intros x t; induction t; intros k; simpl; auto;
    repeat match goal with H: forall k, _ |- _ => rewrite H end; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; auto.
Qed.

Lemma disjoint_app_l : forall {A} (l1 l2 l3 : list A),
  disjoint l1 (l2 ++ l3) -> disjoint l1 l2.
Proof. unfold disjoint; intros; intro; eapply H; eauto using in_or_app. Qed.

Lemma disjoint_app_r : forall {A} (l1 l2 l3 : list A),
  disjoint l1 (l2 ++ l3) -> disjoint l1 l3.
Proof. unfold disjoint; intros; intro; eapply H; eauto using in_or_app. Qed.

Lemma disjoint_cons : forall {A} (l1 l3 : list A) a,
  disjoint l1 (a :: l3) -> disjoint l1 l3.
Proof. unfold disjoint; intros; intro; eapply H; simpl; eauto. Qed.

Ltac sub_tac :=
  first [ constructor; solve [auto using null_mod_safe, null_mod_unsafe]
        | apply psub_null; constructor
        | apply psub_arrow_nn; solve [auto]
        | apply psub_arrow_nullable; solve [auto using null_mod_safe, null_mod_unsafe]
        | apply nsub_arrow_nn; solve [auto]
        | apply nsub_arrow_nullable; solve [auto]
        | apply nsub_arrow_nullable_safe; solve [auto] ].

Lemma ssub_sub : forall Ve Te, ssub Ve Te ->
  desugarTe Ve ≺+ desugarTe Te /\ desugarTe Ve ≺- desugarTe Te.
Proof. induction 1; simpl; intuition; sub_tac. Qed.

Lemma refl_Ti : forall Ti,
  desugarTi Ti ≺+ desugarTi Ti /\ desugarTi Ti ≺- desugarTi Ti.
Proof. induction Ti; simpl; intuition; sub_tac. Qed.

Lemma nullify_sub : forall Ti Te, nullify Ti Te ->
  desugarTi Ti ≺- desugarTe Te /\ desugarTe Te ≺+ desugarTi Ti.
Proof. induction 1; simpl; intuition; sub_tac. Qed.

Lemma erase_sub : forall Te Ti, erase Te Ti ->
  desugarTe Te ≺+ desugarTi Ti /\ desugarTi Ti ≺- desugarTe Te.
Proof. induction 1; simpl; intuition; sub_tac. Qed.

Scheme typingE_mut := Induction for typingE Sort Prop
  with typingI_mut := Induction for typingI Sort Prop.
Combined Scheme typing_mut from typingE_mut, typingI_mut.

Ltac pick_open H :=
  let x := fresh "x" in
  let Hx := fresh "Hx" in
  match goal with L : vars |- _ => destruct (atom_fresh L) as [x Hx] end;
  eapply (sfor_open_desugar x _ 0); apply H; auto;
  unfold open_trmEI_wrt_trmEI; rewrite labels_open; auto.

Notation sfors t ls := (forall l, In l ls -> sfor t l).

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
  apply (typing_mut
           (fun Ge t Te _ => disjoint EIlabels (labels t) -> sfors (desugar t) SafeLabels)
           (fun Gi t Ti _ => disjoint EIlabels (labels t) -> sfors (desugar t) SafeLabels));
    intros; simpl in *.
  - constructor.
  - constructor.
  - (* abs exp *)
    constructor. pick_open H.
  - constructor; eauto using disjoint_app_l, disjoint_app_r.
  - constructor; eauto using disjoint_app_l, disjoint_app_r.
  - (* cast exp *)
    destruct (ssub_sub _ _ s) as [Hp Hn].
    pose proof (H H0) as IH.
    intuition subst.
    + diff_tac.
    + diff_tac.
    + diff_tac.
    + diff_tac.
    + apply sfor_cast_pos; [auto | ih_tac].
    + apply (sfor_cast_neg _ _ (~~E_int)); [auto | ih_tac].
  - (* import exp *)
    destruct (nullify_sub _ _ n) as [Hn Hp].
    assert (IH1 := H0 (disjoint_app_l _ _ _ H1)).
    assert (Hd := disjoint_app_r _ _ _ H1).
    constructor.
    + constructor. pick_open H.
    + intuition subst.
      * apply (sfor_cast_neg _ _ (~~I_lab)); [auto | ih_tac].
      * diff_tac.
      * diff_tac.
      * diff_tac.
      * diff_tac.
      * diff_tac.
  - constructor.
  - constructor.
  - (* abs imp *)
    destruct (refl_Ti Vi) as [HVp HVn].
    destruct (refl_Ti Ti) as [HTp HTn].
    assert (Habs : sfor (t_abs (desugarTi Vi) (desugar sei)) l).
    { constructor. pick_open H. }
    intuition subst.
    + diff_tac.
    + diff_tac.
    + apply sfor_cast_pos; [auto | ih_tac]. apply psub_arrow_nn; auto.
    + apply (sfor_cast_neg _ _ (~~I_int)); auto. apply nsub_arrow_nn; auto.
    + diff_tac.
    + diff_tac.
  - constructor; eauto using disjoint_app_l, disjoint_app_r.
  - constructor; eauto using disjoint_app_l, disjoint_app_r.
  - (* cast imp *)
    assert (IH := H (disjoint_cons _ _ _ H0)).
    assert (Hp : ~ In p EIlabels).
    { intro Hin. apply (H0 p Hin). simpl; auto. }
    apply sfor_cast_diff; auto.
    + intro; subst. apply Hp. simpl in H1. simpl. intuition.
    + intro Heq. apply Hp.
      assert (p = ~~ l) by (subst; destruct p; reflexivity).
      subst p. simpl in H1. unfold neglabel_fun, E_lab, I_lab, E_int, I_int in *.
      simpl. intuition subst; simpl; tauto.
  - (* import imp *)
    destruct (erase_sub _ _ e) as [Hp Hn].
    assert (IH1 := H0 (disjoint_app_l _ _ _ H1)).
    assert (Hd := disjoint_app_r _ _ _ H1).
    constructor.
    + constructor. pick_open H.
    + intuition subst.
      * diff_tac.
      * apply sfor_cast_pos; auto.
      * diff_tac.
      * diff_tac.
      * diff_tac.
      * diff_tac.
Qed.
