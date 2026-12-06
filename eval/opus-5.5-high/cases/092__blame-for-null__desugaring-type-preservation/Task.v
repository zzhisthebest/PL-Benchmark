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

Scheme typingE_mut := Induction for typingE Sort Prop
  with typingI_mut := Induction for typingI Sort Prop.

Combined Scheme typingEI_mut from typingE_mut, typingI_mut.

Lemma desugar_open_rec : forall t u k,
  desugar (open_trmEI_wrt_trmEI_rec k u t) = open_trm_wrt_trm_rec k (desugar u) (desugar t).
Proof.
  induction t; intros u k; simpl;
    try (rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; reflexivity).
  destruct (lt_eq_lt_dec n k) as [[]|]; reflexivity.
Qed.

Lemma desugar_open : forall t x,
  desugar (open_trmEI_wrt_trmEI t (tei_var_f x)) = open_trm_wrt_trm (desugar t) (t_var_f x).
Proof.
  intros. unfold open_trmEI_wrt_trmEI, open_trm_wrt_trm.
  apply desugar_open_rec.
Qed.

Lemma typing_uniq : forall G t T, typing G t T -> uniq G.
Proof.
  induction 1; auto.
  pick fresh x. specialize (H0 x ltac:(auto)). solve_uniq.
Qed.

Lemma typing_weaken_gen : forall G0 t T, typing G0 t T ->
  forall F G E, G0 = F ++ G -> uniq (F ++ E ++ G) -> typing (F ++ E ++ G) t T.
Proof.
  induction 1; intros F G0 E Heq Hu; subst.
  - apply typing_var; auto.
  - apply typing_null; auto.
  - pick fresh x excluding (L `union` dom F `union` dom E `union` dom G0) and apply typing_abs.
    rewrite_env ((x ~ V ++ F) ++ E ++ G0).
    apply H0; auto. simpl_env. solve_uniq.
  - eapply typing_app; eauto.
  - eapply typing_safe_app; eauto.
  - eapply typing_cast; eauto.
Qed.

Lemma typing_weaken_nil : forall E t T, typing nil t T -> uniq E -> typing E t T.
Proof.
  intros. rewrite_env (nil ++ E ++ nil).
  eapply typing_weaken_gen; eauto.
Qed.

Lemma compat_refl : forall T, compat T T.
Proof. induction T; constructor; auto. Qed.

Lemma ssub_compat : forall Ve Te, ssub Ve Te -> compat (desugarTe Ve) (desugarTe Te).
Proof. induction 1; simpl; constructor; auto; discriminate. Qed.

Lemma compatI_compat : forall Vi Ti, compatI Vi Ti -> compat (desugarTi Vi) (desugarTi Ti).
Proof. induction 1; simpl; constructor; auto; discriminate. Qed.

Lemma nullify_compat : forall Ti Te, nullify Ti Te ->
  compat (desugarTi Ti) (desugarTe Te) /\ compat (desugarTe Te) (desugarTi Ti).
Proof. induction 1; simpl; intuition (constructor; auto). Qed.

Lemma erase_compat : forall Te Ti, erase Te Ti ->
  compat (desugarTe Te) (desugarTi Ti) /\ compat (desugarTi Ti) (desugarTe Te).
Proof. induction 1; simpl; intuition (constructor; auto). Qed.

Theorem desugar_typing:
  (forall Ge tei Te,
      Ge ⊢e tei : Te ->
      dGe Ge ⊢ desugar tei : desugarTe Te) /\
  (forall Gi tei Ti,
      Gi ⊢i tei : Ti ->
      dGi Gi ⊢ desugar tei : desugarTi Ti).
Proof.
  apply typingEI_mut; intros; simpl.
  - apply typing_var; auto using uniq_map, binds_map.
  - apply typing_null; auto using uniq_map.
  - pick fresh x and apply typing_abs.
    rewrite <- desugar_open. specialize (H x ltac:(auto)). simpl_env in H. exact H.
  - eapply typing_app; [exact H | discriminate | exact H0].
  - eapply typing_safe_app; [exact H | discriminate | exact H0 | exact H1].
  - eapply typing_cast; eauto using ssub_compat.
  - pick fresh y.
    assert (Hu : uniq (map desugarTe Ge)).
    { specialize (H y ltac:(auto)). apply typing_uniq in H. simpl_env in H. solve_uniq. }
    eapply typing_app with (M := ##); [ | discriminate | ].
    + pick fresh x and apply typing_abs.
      rewrite <- desugar_open. specialize (H x ltac:(auto)). simpl_env in H. exact H.
    + eapply typing_cast.
      * apply typing_weaken_nil; [exact H0 | exact Hu].
      * apply (nullify_compat _ _ n).
  - apply typing_var; auto using uniq_map, binds_map.
  - apply typing_null; auto using uniq_map.
  - eapply typing_cast; [ | apply compat_arrow; apply compat_refl ].
    pick fresh x and apply typing_abs.
    rewrite <- desugar_open. specialize (H x ltac:(auto)). simpl_env in H. exact H.
  - eapply typing_app; [exact H | discriminate | exact H0].
  - eapply typing_safe_app; [exact H | discriminate | exact H0 | exact H1].
  - eapply typing_cast; eauto using compatI_compat.
  - pick fresh y.
    assert (Hu : uniq (map desugarTi Gi)).
    { specialize (H y ltac:(auto)). apply typing_uniq in H. simpl_env in H. solve_uniq. }
    eapply typing_app with (M := ##); [ | discriminate | ].
    + pick fresh x and apply typing_abs.
      rewrite <- desugar_open. specialize (H x ltac:(auto)). simpl_env in H. exact H.
    + eapply typing_cast.
      * apply typing_weaken_nil; [exact H0 | exact Hu].
      * apply (erase_compat _ _ e).
Qed.
