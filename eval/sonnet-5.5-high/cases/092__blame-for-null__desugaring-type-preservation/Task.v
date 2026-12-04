From Stdlib Require Import List.
Require Import Metalib.Metatheory.
Require Import Definitions.

Notation "G '⊢' t ':' T" := (typing G t T) (at level 40, t at level 59).

Notation "##" := mod_non_nullable.

Notation "??" := mod_safe.

Notation "!!" := mod_unsafe.

Notation "G '⊢e' t ':' T" := (typingE G t T) (at level 40, t at level 59).

Notation "G '⊢i' t ':' T" := (typingI G t T) (at level 40, t at level 59).

Notation "### T '→' U" := (typE_nonnull_arrow T U) (at level 40).

Notation "??? T '→' U" := (typE_safe_arrow T U) (at level 40).

Notation "!!! T '→' U" := (typI_unsafe_arrow T U) (at level 40).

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

Notation dGe Ge :=
  (map desugarTe Ge).

Notation dGi Gi :=
  (map desugarTi Gi).

Lemma desugar_open_rec : forall t u k,
  desugar (open_trmEI_wrt_trmEI_rec k u t) =
  open_trm_wrt_trm_rec k (desugar u) (desugar t).
Proof.
  induction t; intros u k; simpl; auto;
    try (rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt; auto).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma desugar_open : forall t u,
  desugar (open_trmEI_wrt_trmEI t u) = open_trm_wrt_trm (desugar t) (desugar u).
Proof.
  intros. unfold open_trmEI_wrt_trmEI, open_trm_wrt_trm. apply desugar_open_rec.
Qed.

Lemma desugar_open_var : forall t x,
  desugar (open_trmEI_wrt_trmEI t (tei_var_f x)) = open_trm_wrt_trm (desugar t) (t_var_f x).
Proof.
  intros. apply desugar_open.
Qed.

Lemma compat_refl : forall T, compat T T.
Proof.
  induction T; constructor; auto.
Qed.

Lemma erase_compat : forall Te Ti, erase Te Ti ->
  compat (desugarTe Te) (desugarTi Ti) /\ compat (desugarTi Ti) (desugarTe Te).
Proof.
  intros Te Ti H; induction H; simpl.
  - split; constructor.
  - destruct IHerase1, IHerase2; split; constructor; auto.
  - destruct IHerase1, IHerase2; split; constructor; auto.
Qed.

Lemma nullify_compat : forall Ti Te, nullify Ti Te ->
  compat (desugarTi Ti) (desugarTe Te) /\ compat (desugarTe Te) (desugarTi Ti).
Proof.
  intros Ti Te H; induction H; simpl.
  - split; constructor.
  - destruct IHnullify1, IHnullify2; split; constructor; auto.
Qed.

Lemma ssub_compat : forall Ve Te, ssub Ve Te -> compat (desugarTe Ve) (desugarTe Te).
Proof.
  intros Ve Te H; induction H; simpl; try constructor; auto; discriminate.
Qed.

Lemma compatI_compat : forall Vi Ti, compatI Vi Ti -> compat (desugarTi Vi) (desugarTi Ti).
Proof.
  intros Vi Ti H; induction H; simpl; try constructor; auto; discriminate.
Qed.

Lemma typing_uniq : forall G t T, typing G t T -> uniq G.
Proof.
  intros G t T H; induction H; auto.
  pick_fresh x.
  specialize (H0 x ltac:(auto)).
  solve_uniq.
Qed.

Lemma typing_weaken : forall G t T, typing G t T ->
  forall G', uniq (G ++ G') -> typing (G ++ G') t T.
Proof.
  intros G t T H; induction H; intros G' Hu.
  - constructor; auto using binds_app_1.
  - constructor; auto.
  - apply typing_abs with (L := L \u dom (G ++ G')).
    intros x Hx.
    rewrite <- app_assoc. apply H0; auto.
    simpl. constructor; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma typing_weaken_nil : forall G t T, typing nil t T -> uniq G -> typing G t T.
Proof.
  intros G t T H Hu.
  apply (typing_weaken nil t T H G). simpl. auto.
Qed.

Scheme typingE_mut := Induction for typingE Sort Prop
  with typingI_mut := Induction for typingI Sort Prop.
Combined Scheme typingEI_mutind from typingE_mut, typingI_mut.

Theorem desugar_typing:
  (forall Ge tei Te,
      Ge ⊢e tei : Te ->
      dGe Ge ⊢ desugar tei : desugarTe Te) /\
  (forall Gi tei Ti,
      Gi ⊢i tei : Ti ->
      dGi Gi ⊢ desugar tei : desugarTi Ti).
Proof.
  apply typingEI_mutind.
  - intros Ge xei Te Hu Hb. simpl. constructor.
    + apply uniq_map_2; auto.
    + apply binds_map_2 with (f := desugarTe) in Hb. exact Hb.
  - intros Ge Hu. simpl. constructor.
    apply uniq_map_2; auto.
  - intros L Ge Ve sei Te Hx Hty IH. simpl.
    apply typing_abs with (L := L). intros x Hx'.
    rewrite <- desugar_open_var. apply IH in Hx'. simpl in Hx'. exact Hx'.
  - intros Ge sei tei Te Ve Hs Ht Hty1 IH1 Hty2 IH2. simpl in *.
    eapply typing_app; eauto. discriminate.
  - intros Ge fei sei tei Te Ve Hty1 IH1 Hty2 IH2 Hty3 IH3. simpl in *.
    eapply typing_safe_app; eauto. discriminate.
  - intros Ge sei Ve Te Hs Hty IH Hss. simpl in *.
    econstructor; eauto using ssub_compat.
  - intros L Ge Te tei Ti uei Ve Hi Hx Hty IH Htyi IHi Hnull. simpl in *.
    assert (Hu : uniq (dGe Ge)).
    { pick_fresh x. specialize (IH x ltac:(auto)). apply typing_uniq in IH.
      inversion IH; auto. }
    eapply typing_app with (M := ##) (V := desugarTe Te).
    + apply typing_abs with (L := L). intros x Hx'.
      rewrite <- desugar_open_var. apply IH in Hx'. simpl in Hx'. exact Hx'.
    + discriminate.
    + eapply typing_cast.
      * apply typing_weaken_nil; auto.
      * apply nullify_compat; auto.
  - intros Gi xei Ti Hu Hb. simpl. constructor.
    + apply uniq_map_2; auto.
    + apply binds_map_2 with (f := desugarTi) in Hb. exact Hb.
  - intros Gi Hu. simpl. constructor.
    apply uniq_map_2; auto.
  - intros L Gi Vi sei Ti Hx Hty IH. simpl.
    eapply typing_cast.
    + apply typing_abs with (L := L). intros x Hx'.
      rewrite <- desugar_open_var. apply IH in Hx'. simpl in Hx'. exact Hx'.
    + constructor; apply compat_refl.
  - intros Gi sei tei Ti Vi Hs Ht Hty1 IH1 Hty2 IH2. simpl in *.
    eapply typing_app; eauto. discriminate.
  - intros Gi fei sei tei Ti Vi Hf Hs Ht Hty1 IH1 Hty2 IH2 Hty3 IH3. simpl in *.
    eapply typing_safe_app; eauto. discriminate.
  - intros Gi sei Vi p Ti Hs Hty IH Hc. simpl in *.
    econstructor; eauto using compatI_compat.
  - intros L Gi Ti tei Te uei Vi He Hx Hty IH Htye IHe Her. simpl in *.
    assert (Hu : uniq (dGi Gi)).
    { pick_fresh x. specialize (IH x ltac:(auto)). apply typing_uniq in IH.
      inversion IH; auto. }
    eapply typing_app with (M := ##) (V := desugarTi Ti).
    + apply typing_abs with (L := L). intros x Hx'.
      rewrite <- desugar_open_var. apply IH in Hx'. simpl in Hx'. exact Hx'.
    + discriminate.
    + eapply typing_cast.
      * apply typing_weaken_nil; auto.
      * apply erase_compat; auto.
Qed.
