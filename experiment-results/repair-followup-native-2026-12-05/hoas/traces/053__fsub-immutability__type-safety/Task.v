From Fsub Require Import Fm_Definitions.
From Stdlib Require Import Lia.

Local Hint Constructors wf_typ wf_env wf_sig sub typing typing_record_comp
  type expr record_comp value value_record_comp red red_record_comp : safety.

Local Ltac fresh_atom x F L := destruct (atom_fresh L) as [x F].
Local Ltac bind_step := apply binds_cons_iff; first [solve [left; auto] | right].

Lemma safe_sig_env : forall E R, wf_sig E R -> wf_env E.
Proof. induction 1; auto. Qed.

Lemma safe_wf_rebind E T (H : wf_typ E T) :
  forall F, (forall X U, binds X (bind_sub U) E ->
                 exists V, binds X (bind_sub V) F) -> wf_typ F T.
Proof.
  induction H; intros F Inc; eauto with safety.
  - destruct (Inc _ _ H); eauto with safety.
  - eapply wf_typ_all with (L := L); eauto.
    intros X Fr. apply H1; auto. intros Y U B.
    apply binds_cons_iff in B as [[-> Eq]|B].
    + exists T1. bind_step.
    + destruct (Inc _ _ B). eexists; bind_step; eauto.
Qed.

Lemma safe_wf_weaken E F T :
  wf_typ E T -> (forall x b, binds x b E -> binds x b F) -> wf_typ F T.
Proof. intros H I; eapply safe_wf_rebind; eauto. Qed.

Lemma safe_wf_bound E x b :
  wf_env E -> binds x b E ->
  wf_typ E (match b with bind_sub T | bind_typ T => T end).
Proof.
  intros W. induction W; intro B; [inversion B|..];
    apply binds_cons_iff in B as [[_ ->]|B];
    eapply safe_wf_weaken; eauto; intros; bind_step; auto.
Qed.

Lemma safe_sig_rebind E R :
  wf_sig E R -> forall F, wf_env F ->
  (forall X U, binds X (bind_sub U) E ->
                exists V, binds X (bind_sub V) F) -> wf_sig F R.
Proof. induction 1; eauto using safe_wf_rebind with safety. Qed.

Lemma safe_sub_env E S T : sub E S T -> wf_env E.
Proof. induction 1; eauto. Qed.

Lemma safe_sub_regular E S T : sub E S T -> wf_typ E S /\ wf_typ E T.
Proof.
  induction 1; try solve [intuition eauto using safe_wf_bound, safe_sub_env with safety].
  destruct IHsub as [WT WS]. split.
  - eapply wf_typ_all with (L := L); eauto.
    intros X Fr. destruct (H1 X Fr) as [Hleft _].
    eapply safe_wf_rebind; [exact Hleft|].
    intros Y U B. apply binds_cons_iff in B as [[-> _]|B].
    + exists S1. bind_step.
    + eexists; bind_step; eauto.
  - eapply wf_typ_all with (L := L); eauto; intros; eapply H1; auto.
Qed.

Lemma safe_sub_weaken E S T (H : sub E S T) :
  forall F, wf_env F -> (forall X U, binds X (bind_sub U) E ->
                         binds X (bind_sub U) F) -> sub F S T.
Proof.
  induction H; intros F W Inc.
  - apply sub_top; eauto using safe_wf_rebind.
  - apply sub_refl_tvar; eauto using safe_wf_rebind.
  - eapply sub_trans_tvar; eauto.
  - apply sub_arrow; auto.
  - eapply sub_all with (L := L `union` dom F); eauto.
    intros X Fr. apply H1; try fsetdec.
    + constructor; auto.
      * destruct (safe_sub_regular _ _ _ H); eauto using safe_wf_rebind.
    + intros Y U B. apply binds_cons_iff in B as [[-> ->]|B].
      * bind_step.
      * bind_step; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; eauto using safe_wf_rebind.
  - apply sub_inter_right; eauto using safe_wf_rebind.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using safe_wf_rebind.
Qed.

Lemma safe_sub_refl E T : wf_typ E T -> wf_env E -> sub E T T.
Proof.
  induction 1; intros W.
  - apply sub_top; auto with safety.
  - apply sub_refl_tvar; eauto with safety.
  - apply sub_arrow; auto.
  - eapply sub_all with (L := L `union` dom E); eauto.
    intros X Fr. apply H1; [fsetdec|constructor; auto; fsetdec].
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_inter.
    + eapply sub_trans; [apply sub_inter_left; eauto|eauto].
    + eapply sub_trans; [apply sub_inter_right; eauto|eauto].
  - apply sub_record; auto.
Qed.


(* Free type substitution and closing the type indices of well-formed types. *)
Fixpoint replace_type (X : atom) (P T : typ) : typ :=
  match T with
  | typ_fvar Y => if Y == X then P else T
  | typ_arrow A B => typ_arrow (replace_type X P A) (replace_type X P B)
  | typ_all A B => typ_all (replace_type X P A) (replace_type X P B)
  | typ_box A => typ_box (replace_type X P A)
  | typ_mut m A => typ_mut m (replace_type X P A)
  | typ_int A B => typ_int (replace_type X P A) (replace_type X P B)
  | typ_record a A => typ_record a (replace_type X P A)
  | _ => T
  end.

Fixpoint type_scope (k : nat) (T : typ) : Prop :=
  match T with
  | typ_bvar n => n < k
  | typ_all A B => type_scope k A /\ type_scope (S k) B
  | typ_arrow A B | typ_int A B => type_scope k A /\ type_scope k B
  | typ_box A | typ_mut _ A | typ_record _ A => type_scope k A
  | _ => True
  end.

Lemma safe_scope_open T k j X :
  j <= k -> type_scope k (open_tt_rec j (typ_fvar X) T) ->
  type_scope (S k) T.
Proof.
  revert k j. induction T; simpl; intros; try tauto;
    try solve [intuition eauto using le_n_S].
  destruct (j == n); simpl in *; lia.
Qed.

Lemma safe_scope_widen T k j : k <= j -> type_scope k T -> type_scope j T.
Proof. revert k j; induction T; simpl; intros; intuition eauto using le_n_S; lia. Qed.

Lemma safe_scope_stable T k U : type_scope k T -> open_tt_rec k U T = T.
Proof.
  revert k; induction T; simpl; intros; try reflexivity;
    try solve [f_equal; intuition eauto].
  destruct (k == n); [lia|reflexivity].
Qed.

Lemma safe_wf_scope E T : wf_typ E T -> type_scope 0 T.
Proof.
  induction 1; simpl; try tauto.
  fresh_atom X Fr L. split; auto.
  eapply safe_scope_open with (j := 0) (X := X); eauto.
Qed.

Lemma safe_type_regular E T : wf_typ E T -> type T.
Proof. induction 1; eauto with safety. Qed.

Lemma safe_replace_open X P T k U :
  type_scope 0 P ->
  replace_type X P (open_tt_rec k U T) =
  open_tt_rec k (replace_type X P U) (replace_type X P T).
Proof.
  intro HP; revert k. induction T; simpl; intros; try reflexivity;
    try solve [f_equal; auto].
  - destruct (k == n); reflexivity.
  - destruct (a == X); simpl; auto.
    symmetry; apply safe_scope_stable; eapply safe_scope_widen; [|exact HP]; lia.
Qed.

Fixpoint type_names (T : typ) : atoms :=
  match T with
  | typ_fvar X => {{ X }}
  | typ_all A B | typ_arrow A B | typ_int A B => type_names A `union` type_names B
  | typ_box A | typ_mut _ A | typ_record _ A => type_names A
  | _ => {}
  end.

Lemma safe_replace_fresh X P T :
  X `notin` type_names T -> replace_type X P T = T.
Proof.
  induction T; simpl; intro; try reflexivity;
    try solve [f_equal; auto; match goal with H : _ -> _ = _ |- _ => apply H; fsetdec end].
  destruct (a == X); [subst; exfalso; fsetdec|reflexivity].
Qed.

Lemma safe_replace_intro X P T k :
  X `notin` type_names T ->
  replace_type X P (open_tt_rec k (typ_fvar X) T) = open_tt_rec k P T.
Proof.
  intro H. induction T in k, H |- *; simpl in *; try reflexivity;
    try solve [f_equal; match goal with H : forall _, _ -> _ = _ |- _ => apply H; fsetdec end].
  - destruct (k == n); simpl; auto. destruct (X == X); congruence.
  - destruct (a == X); [subst; exfalso; fsetdec|reflexivity].
Qed.

Lemma safe_open_names T X k U :
  X `in` type_names T -> X `in` type_names (open_tt_rec k U T).
Proof.
  induction T in k |- *; simpl; intro I; try solve [fsetdec | auto | exfalso; fsetdec].
  all: assert (X `in` type_names T1 \/ X `in` type_names T2) as [J|J] by fsetdec;
    solve [pose proof (IHT1 k J); fsetdec |
           pose proof (IHT2 k J); fsetdec |
           pose proof (IHT2 (S k) J); fsetdec].
Qed.

Lemma safe_wf_names E T : wf_typ E T -> forall X, X `in` type_names T -> X `in` dom E.
Proof.
  induction 1; simpl; intros Y HY; try fsetdec;
    try solve [apply IHwf_typ; auto];
    try solve [assert (Y `in` type_names T1 \/ Y `in` type_names T2)
      as [I|I] by fsetdec; auto].
  - assert (Y = X) by fsetdec. subst. eauto using binds_In.
  - assert (Y `in` type_names T1 \/ Y `in` type_names T2) as [HY1|HY2] by fsetdec.
    + auto.
    + fresh_atom Z Fr (L `union` {{ Y }}).
      assert (Y `in` dom (Z ~ bind_sub T1 ++ E)).
      { apply H1; [fsetdec|apply safe_open_names; auto]. }
      simpl in *. fsetdec.
Qed.

Lemma safe_wf_replace E T (H : wf_typ E T) :
  forall X P F, wf_typ F P ->
  (forall Y U, binds Y (bind_sub U) E -> Y <> X ->
       exists V, binds Y (bind_sub V) F) ->
  wf_typ F (replace_type X P T).
Proof.
  induction H; intros Z P F WP Inc; simpl; eauto with safety.
  - destruct (X == Z); auto. destruct (Inc _ _ H n); eauto with safety.
  - apply wf_typ_all with (L := L `union` {{ Z }}); eauto.
    intros Y Fr. unfold open_tt.
    assert (Eq : replace_type Z P (typ_fvar Y) = typ_fvar Y).
    { simpl; destruct (Y == Z); [exfalso; fsetdec|reflexivity]. }
    rewrite <- Eq at 1. rewrite <- safe_replace_open by eauto using safe_wf_scope.
    apply H1; try fsetdec.
    + eapply safe_wf_weaken; [exact WP|]. intros; bind_step; auto.
    + intros W U B Ne. apply binds_cons_iff in B as [[-> _]|B].
      * eexists; bind_step.
      * destruct (Inc _ _ B Ne); eexists; bind_step; eauto.
Qed.

Lemma safe_wf_open E L A B P :
  wf_typ E P ->
  (forall X, X `notin` L -> wf_typ (X ~ bind_sub A ++ E) (open_tt B X)) ->
  wf_typ E (open_tt B P).
Proof.
  intros WP HB. fresh_atom X Fr (L `union` type_names B).
  unfold open_tt in *.
  rewrite <- safe_replace_intro with (X := X) by fsetdec.
  eapply safe_wf_replace; [apply HB; fsetdec|exact WP|].
  intros Y U I Ne. apply binds_cons_iff in I as [[? _]|I]; [congruence|eauto].
Qed.

Local Notation ro := (typ_mut mut_readonly).
Local Notation nf := normal_form_typing.
Local Notation seal_type T := (merge_mutability T mut_readonly).
Local Arguments merge_mutability T m : simpl nomatch.
Local Arguments normal_form_typing T : simpl nomatch.

Lemma safe_merge_twice T : seal_type (seal_type T) = seal_type T.
Proof. induction T; simpl; try reflexivity; congruence. Qed.

Lemma safe_normal_merge T : nf (seal_type T) = seal_type (nf T).
Proof. induction T; simpl; try solve [congruence]. destruct m; symmetry; apply safe_merge_twice. Qed.

Lemma safe_normal_twice T : nf (nf T) = nf T.
Proof.
  induction T; simpl; try solve [congruence].
  destruct m. rewrite safe_normal_merge, IHT. reflexivity.
Qed.

Lemma safe_open_merge_name T k X :
  open_tt_rec k (typ_fvar X) (seal_type T) =
  seal_type (open_tt_rec k (typ_fvar X) T).
Proof.
  induction T in k |- *; simpl; try reflexivity; try congruence.
  destruct (k == n); reflexivity.
Qed.

Lemma safe_open_normal_name T k X :
  open_tt_rec k (typ_fvar X) (nf T) = nf (open_tt_rec k (typ_fvar X) T).
Proof.
  induction T in k |- *; simpl; try reflexivity; try solve [f_equal; auto].
  - destruct (k == n); reflexivity.
  - destruct m. rewrite safe_open_merge_name, IHT. reflexivity.
Qed.

Lemma safe_wf_merge E T : wf_typ E T -> wf_typ E (seal_type T).
Proof.
  induction 1; simpl; try solve [eauto with safety].
Qed.

Lemma safe_wf_normal E T : wf_typ E T -> wf_typ E (nf T).
Proof.
  induction 1; simpl; eauto using safe_wf_merge with safety.
  apply wf_typ_all with (L := L); auto.
  intros X Fr. unfold open_tt. rewrite safe_open_normal_name.
  eapply safe_wf_rebind; [apply H1; exact Fr|].
  intros Y U B. apply binds_cons_iff in B as [[-> _]|B].
  - exists (nf T1). bind_step.
  - eexists; bind_step; eauto.
Qed.

Lemma safe_sub_same_normal E S T :
  wf_env E -> wf_typ E S -> wf_typ E T -> nf S = nf T -> sub E S T.
Proof.
  intros. apply sub_denormalize; auto. rewrite <- H2.
  apply safe_sub_refl; auto using safe_wf_normal.
Qed.

Lemma safe_replace_merge X P T :
  nf (replace_type X P (seal_type T)) = seal_type (nf (replace_type X P T)).
Proof. induction T; simpl; try reflexivity; try congruence.
  destruct m. symmetry. apply safe_merge_twice.
Qed.

Lemma safe_replace_normal X P T :
  nf (replace_type X P (nf T)) = nf (replace_type X P T).
Proof.
  induction T; simpl; try solve [congruence].
  destruct m. rewrite safe_replace_merge, IHT. reflexivity.
Qed.

Lemma safe_replace_other X Y P :
  Y <> X -> replace_type X P (typ_fvar Y) = typ_fvar Y.
Proof. simpl; destruct (Y == X); congruence. Qed.

Lemma safe_replace_open_name X Y P T k :
  Y <> X -> type_scope 0 P ->
  replace_type X P (open_tt_rec k (typ_fvar Y) T) =
  open_tt_rec k (typ_fvar Y) (replace_type X P T).
Proof. intros. rewrite safe_replace_open, safe_replace_other; auto. Qed.

Definition replaces_bounds E F X P :=
  forall Y U, binds Y (bind_sub U) E ->
    if Y == X then sub F P (replace_type X P U)
    else binds Y (bind_sub (replace_type X P U)) F.

Lemma safe_replaced_wf E F X P T :
  wf_typ E T -> wf_typ F P -> replaces_bounds E F X P ->
  wf_typ F (replace_type X P T).
Proof.
  intros WT WP H. eapply safe_wf_replace; eauto.
  intros Y U B N. specialize (H _ _ B). destruct (Y == X); [congruence|eauto].
Qed.

Lemma safe_replace_bound_push E F X P Y A :
  replaces_bounds E F X P -> Y <> X ->
  wf_env (Y ~ bind_sub (replace_type X P A) ++ F) ->
  replaces_bounds (Y ~ bind_sub A ++ E)
    (Y ~ bind_sub (replace_type X P A) ++ F) X P.
Proof.
  intros Inc Ne W Z U B. apply binds_cons_iff in B as [[-> Heq]|B].
  - injection Heq as ->. destruct (Y == X); [congruence|bind_step].
  - specialize (Inc _ _ B). destruct (Z == X).
    + eapply safe_sub_weaken; eauto.
    + bind_step; auto.
Qed.

Lemma safe_replace_term_push E F X P Y A :
  replaces_bounds E F X P ->
  wf_env (Y ~ bind_typ (replace_type X P A) ++ F) ->
  replaces_bounds (Y ~ bind_typ A ++ E)
    (Y ~ bind_typ (replace_type X P A) ++ F) X P.
Proof.
  intros Inc W Z U B. apply binds_cons_iff in B as [[_ Heq]|B]; [discriminate|].
  specialize (Inc _ _ B). destruct (Z == X).
  - eapply safe_sub_weaken; eauto.
  - bind_step; auto.
Qed.

Lemma safe_sub_replace E S T (H : sub E S T) :
  forall X P F, wf_env F -> wf_typ F P -> replaces_bounds E F X P ->
  sub F (replace_type X P S) (replace_type X P T).
Proof.
  induction H; intros Z P F W WP Inc; simpl.
  - apply sub_top; eauto using safe_replaced_wf.
  - destruct (X == Z); apply safe_sub_refl; eauto using safe_replaced_wf.
    inversion H0; subst. specialize (Inc _ _ H3).
    destruct (X == Z); [congruence|eauto with safety].
  - pose proof (Inc _ _ H) as B. destruct (X == Z).
    + eapply sub_trans; [exact B|apply IHsub; auto].
    + eapply sub_trans_tvar; eauto.
  - apply sub_arrow; auto.
  - eapply sub_all with (L := L `union` dom F `union` {{ Z }}); eauto.
    intros Y Fr.
    assert (Ne : Y <> Z) by fsetdec.
    assert (WF : wf_env (Y ~ bind_sub (replace_type Z P T1) ++ F)).
    { apply wf_env_sub; [exact W| |fsetdec].
      destruct (safe_sub_regular _ _ _ H); eauto using safe_replaced_wf. }
    unfold open_tt.
    rewrite <- !safe_replace_open_name by eauto using safe_wf_scope.
    apply H1; try fsetdec; auto using safe_replace_bound_push.
    eapply safe_wf_weaken; [exact WP|]. intros; bind_step; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; eauto using safe_replaced_wf.
  - apply sub_inter_right; eauto using safe_replaced_wf.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - assert (WS : wf_typ F (replace_type Z P T1)) by eauto using safe_replaced_wf.
    assert (WT : wf_typ F (replace_type Z P T2)) by eauto using safe_replaced_wf.
    eapply sub_trans; [|eapply sub_trans; [exact (IHsub Z P F W WP Inc)|]].
    + apply safe_sub_same_normal; [exact W|exact WS| |symmetry; apply safe_replace_normal].
      eapply safe_replaced_wf; eauto using safe_wf_normal.
    + apply safe_sub_same_normal; [exact W| |exact WT|apply safe_replace_normal].
      eapply safe_replaced_wf; eauto using safe_wf_normal.
Qed.

Lemma safe_drop_type_binding E X A P :
  wf_typ E A -> sub E P A -> X `notin` dom E ->
  replaces_bounds (X ~ bind_sub A ++ E) E X P.
Proof.
  intros WA SP Fr Y U B.
  apply binds_cons_iff in B as [[-> Eq]|B].
  - injection Eq as ->. destruct (X == X); [|congruence].
    rewrite safe_replace_fresh; auto.
    intro I. apply Fr. eapply safe_wf_names; eauto.
  - assert (Ne : Y <> X).
    { intro; subst. apply Fr. eauto using binds_In. }
    destruct (Y == X); [congruence|].
    replace (replace_type X P U) with U; auto.
    symmetry; apply safe_replace_fresh. intro I. apply Fr.
    eapply safe_wf_names; [|exact I].
    exact (safe_wf_bound E Y (bind_sub U) (safe_sub_env _ _ _ SP) B).
Qed.

Lemma safe_sub_open E L A B C P :
  sub E P A ->
  (forall X, X `notin` L -> sub (X ~ bind_sub A ++ E) (open_tt B X) (open_tt C X)) ->
  sub E (open_tt B P) (open_tt C P).
Proof.
  intros SP SB. destruct (safe_sub_regular _ _ _ SP) as [WP WA].
  fresh_atom X Fr (L `union` dom E `union` type_names B `union` type_names C).
  unfold open_tt in *.
  rewrite <- (safe_replace_intro X P B), <- (safe_replace_intro X P C) by fsetdec.
  eapply safe_sub_replace.
  - apply SB; fsetdec.
  - eauto using safe_sub_env.
  - exact WP.
  - apply safe_drop_type_binding; auto; fsetdec.
Qed.

Scheme safe_typing_ind := Induction for typing Sort Prop
with safe_record_typing_ind := Induction for typing_record_comp Sort Prop.
Combined Scheme safe_typing_mutind from safe_typing_ind, safe_record_typing_ind.

Lemma safe_typing_sig :
  (forall E R e T, typing E R e T -> wf_sig E R) /\
  (forall E R r T, typing_record_comp E R r T -> wf_sig E R).
Proof. apply safe_typing_mutind; auto. Qed.

Definition safe_sig_of_exp := proj1 safe_typing_sig.
Definition safe_sig_of_record := proj2 safe_typing_sig.
Local Hint Resolve safe_sig_of_exp safe_sig_of_record safe_sig_env : safety.

Lemma safe_bound_from_body E R L b :
  (forall x, x `notin` L -> wf_sig (x ~ b ++ E) R) ->
  wf_typ E (match b with bind_sub A | bind_typ A => A end).
Proof.
  intros H. fresh_atom X Fr L. specialize (H X Fr).
  apply safe_sig_env in H. destruct b; inversion H; auto.
Qed.

Lemma safe_wf_drop_term E X A T : wf_typ (X ~ bind_typ A ++ E) T -> wf_typ E T.
Proof.
  intros H. eapply safe_wf_rebind; [exact H|].
  intros Y U B; apply binds_cons_iff in B as [[_ Eq]|B]; [discriminate|eauto].
Qed.

Lemma safe_sig_type E R k T :
  wf_sig E R -> Signatures.binds k (bind_sig T) R -> wf_typ E T.
Proof.
  induction 1; intro B; [inversion B|].
  apply Signatures.binds_cons_iff in B as [[_ Eq]|B]; [injection Eq as ->; auto|auto].
Qed.

Lemma safe_typing_wf :
  (forall E R e T, typing E R e T -> wf_typ E T) /\
  (forall E R r T, typing_record_comp E R r T -> wf_typ E T).
Proof.
  apply safe_typing_mutind; intros;
    try solve [eauto 4 using safe_sig_type with safety];
    try solve [match goal with W : wf_env ?E, B : binds ?x (bind_typ ?T) ?E |- _ =>
      exact (safe_wf_bound E x (bind_typ T) W B) end];
    try solve [match goal with H : wf_typ _ (typ_arrow _ _) |- _ => inversion H; auto end];
    try solve [match goal with H : wf_typ _ (typ_box _) |- _ => inversion H; auto end];
    try solve [match goal with H : wf_typ _ (typ_mut _ _) |- _ => inversion H; subst;
      match goal with K : wf_typ _ _ |- _ => inversion K; subst; eauto with safety end end];
    try solve [match goal with H : wf_typ _ (typ_record _ _) |- _ => inversion H; auto end];
    try solve [match goal with H : sub _ _ _ |- _ => apply safe_sub_regular in H as [_ H]; exact H end].
  - apply wf_typ_arrow.
    + change (wf_typ E (match bind_typ V with bind_typ A | bind_sub A => A end)).
      apply (safe_bound_from_body E R L (bind_typ V)).
      intros; eapply (proj1 safe_typing_sig); eauto.
    + fresh_atom X Fr L. eapply safe_wf_drop_term; eauto.
  - apply wf_typ_all with (L := L); auto.
    change (wf_typ E (match bind_sub V with bind_typ A | bind_sub A => A end)).
    apply (safe_bound_from_body E R L (bind_sub V)).
    intros; eapply (proj1 safe_typing_sig); eauto.
  - match goal with H : wf_typ _ (typ_all _ _) |- _ => inversion H; subst end.
    eapply safe_wf_open; eauto using safe_sub_regular.
    match goal with H : sub _ _ _ |- _ => exact (proj1 (safe_sub_regular _ _ _ H)) end.
  - fresh_atom X Fr L. eapply safe_wf_drop_term; eauto.
  - apply wf_typ_intersect; auto. apply wf_typ_record.
    eapply safe_sig_type; [eapply safe_sig_of_record; eassumption|eassumption].
Qed.

Definition safe_wf_of_exp := proj1 safe_typing_wf.
Definition safe_wf_of_record := proj2 safe_typing_wf.

Lemma safe_typing_expr :
  (forall E R e T, typing E R e T -> expr e) /\
  (forall E R r T, typing_record_comp E R r T -> record_comp r).
Proof.
  apply safe_typing_mutind; intros;
    try solve [eauto 4 with safety].
  - eapply expr_abs with (L := L); auto. eapply safe_type_regular.
    apply (safe_bound_from_body E R L (bind_typ V)).
    intros; eapply safe_sig_of_exp; eauto.
  - eapply expr_tabs with (L := L); auto. eapply safe_type_regular.
    apply (safe_bound_from_body E R L (bind_sub V)).
    intros; eapply safe_sig_of_exp; eauto.
  - apply expr_tapp; auto. eapply safe_type_regular.
    match goal with H : sub _ _ _ |- _ => exact (proj1 (safe_sub_regular _ _ _ H)) end.
Qed.

Definition safe_expr_of_exp := proj1 safe_typing_expr.
Definition safe_expr_of_record := proj2 safe_typing_expr.

Definition includes_env (E F : env) := forall x b, binds x b E -> binds x b F.
Definition includes_sig (R Q : sig) := forall l T, Signatures.binds l (bind_sig T) R ->
                                                  Signatures.binds l (bind_sig T) Q.

Lemma safe_env_push E F x b : includes_env E F -> includes_env (x ~ b ++ E) (x ~ b ++ F).
Proof.
  intros Inc y c B. apply binds_cons_iff in B as [[-> ->]|B]; bind_step; auto.
Qed.

Lemma safe_sig_push_env F Q x b :
  wf_sig F Q -> wf_typ F (match b with bind_sub A | bind_typ A => A end) ->
  x `notin` dom F -> wf_sig (x ~ b ++ F) Q.
Proof.
  intros W WT Fr. eapply safe_sig_rebind; [exact W| |].
  - destruct b; [apply wf_env_sub|apply wf_env_typ]; auto; eapply safe_sig_env; eassumption.
  - intros; eexists; bind_step; eauto.
Qed.

Lemma safe_typing_weaken :
  (forall E R e T, typing E R e T -> forall F Q,
     wf_sig F Q -> includes_env E F -> includes_sig R Q -> typing F Q e T) /\
  (forall E R r T, typing_record_comp E R r T -> forall F Q,
     wf_sig F Q -> includes_env E F -> includes_sig R Q -> typing_record_comp F Q r T).
Proof.
  apply safe_typing_mutind; intros;
    try solve [eauto 3 using safe_sig_env with safety];
    try solve [eapply typing_tapp; eauto; eapply safe_sub_weaken; eauto using safe_sig_env];
    try solve [eapply typing_sub; [eassumption|eauto|eapply safe_sub_weaken; eauto using safe_sig_env]];
    try solve [eapply typing_record_ref; [eassumption|eauto|];
      match goal with I : includes_sig _ _ |- _ => apply I; assumption end].
  - apply typing_var; [eauto using safe_sig_env|assumption|apply H0; assumption].
  - apply typing_abs with (L := L `union` dom F); auto.
    intros x Fr. apply H; [fsetdec| |auto using safe_env_push|assumption].
    apply safe_sig_push_env; [assumption| |fsetdec].
    eapply safe_wf_weaken; [apply (safe_bound_from_body E R L (bind_typ V)); intros; eapply safe_sig_of_exp; eauto|].
    exact H1.
  - eapply typing_app; eauto.
  - apply typing_tabs with (L := L `union` dom F); auto.
    intros X Fr. apply H; [fsetdec| |auto using safe_env_push|assumption].
    apply safe_sig_push_env; [assumption| |fsetdec].
    eapply safe_wf_weaken; [apply (safe_bound_from_body E R L (bind_sub V)); intros; eapply safe_sig_of_exp; eauto|].
    exact H1.
  - eapply typing_let with (L := L `union` dom F); [eassumption|eassumption|eauto|].
    intros x Fr. apply H0; [fsetdec| |auto using safe_env_push|assumption].
    apply safe_sig_push_env; [assumption| |fsetdec].
    eapply safe_wf_weaken; [eapply safe_wf_of_exp; eassumption|].
    exact H2.
  - eapply typing_set_box; eauto.
  - apply typing_ref; [eauto using safe_sig_env|assumption|apply H1; assumption].
  - eapply typing_record_write; eauto.
  - eapply typing_record_exp; eauto.
Qed.

Definition safe_weaken_exp := proj1 safe_typing_weaken.
Definition safe_weaken_record := proj2 safe_typing_weaken.

Lemma safe_sig_extend R Q : includes_sig R (Q ++ R).
Proof. intros l T B. apply Signatures.binds_app_iff; auto. Qed.

Lemma safe_weaken_exp_sig E R e T Q :
  typing E R e T -> wf_sig E (Q ++ R) -> typing E (Q ++ R) e T.
Proof. intros; eapply safe_weaken_exp; eauto using safe_sig_extend; firstorder. Qed.

Lemma safe_weaken_record_sig E R r T Q :
  typing_record_comp E R r T -> wf_sig E (Q ++ R) -> typing_record_comp E (Q ++ R) r T.
Proof. intros; eapply safe_weaken_record; eauto using safe_sig_extend; firstorder. Qed.

Lemma safe_sub_normal E S T : sub E S T -> sub E (nf S) (nf T).
Proof.
  intros H. destruct (safe_sub_regular _ _ _ H) as [WS WT].
  pose proof (safe_sub_env _ _ _ H) as W.
  eapply sub_trans; [|eapply sub_trans; [exact H|]].
  - apply safe_sub_same_normal; auto using safe_wf_normal, safe_normal_twice.
  - apply safe_sub_same_normal; auto using safe_wf_normal. symmetry; apply safe_normal_twice.
Qed.

Lemma safe_normal_open_merge T k U :
  nf (open_tt_rec k U (seal_type T)) = seal_type (nf (open_tt_rec k U T)).
Proof.
  induction T in k |- *; simpl; try reflexivity; try congruence.
  destruct m. symmetry; apply safe_merge_twice.
Qed.

Lemma safe_normal_open T k U :
  nf (open_tt_rec k U (nf T)) = nf (open_tt_rec k U T).
Proof.
  induction T in k |- *; simpl; try solve [f_equal; auto].
  destruct m. rewrite safe_normal_open_merge, IHT. reflexivity.
Qed.

Lemma safe_sub_all_normal E L A B C D :
  sub E C A ->
  (forall X, X `notin` L -> sub (X ~ bind_sub C ++ E) (open_tt B X) (open_tt D X)) ->
  forall P, sub E P (nf C) -> sub E (open_tt (nf B) P) (open_tt (nf D) P).
Proof.
  intros HC HBD P HP.
  pose proof (safe_sub_env _ _ _ HC) as W.
  destruct (safe_sub_regular _ _ _ HC) as [WC WA].
  assert (HPC : sub E P C).
  { eapply sub_trans; [exact HP|].
    apply safe_sub_same_normal; auto using safe_wf_normal, safe_normal_twice. }
  pose proof (safe_sub_open E L C B D P HPC HBD) as H.
  assert (HAll : sub E (typ_all A B) (typ_all C D)) by (eapply sub_all; eauto).
  destruct (safe_sub_regular _ _ _ HAll) as [HB HD].
  apply safe_wf_normal in HB, HD.
  inversion HB; inversion HD; subst.
  destruct (safe_sub_regular _ _ _ HP) as [WP _].
  assert (WB : wf_typ E (open_tt (nf B) P)) by (eapply safe_wf_open; eauto).
  assert (WD : wf_typ E (open_tt (nf D) P)) by (eapply safe_wf_open; eauto).
  apply sub_denormalize; auto. unfold open_tt.
  rewrite !safe_normal_open. apply safe_sub_normal. exact H.
Qed.

(* Heads of intersections track which eliminations a type permits. The flag
   records whether a reference or a field has been made read-only. *)
Inductive safety_head :=
  | head_var
  | head_arrow (A B : typ)
  | head_all (A B : typ)
  | head_box (readonly : bool) (A : typ)
  | head_record (readonly : bool) (a : atom) (A : typ).

Fixpoint has_head (readonly : bool) (T : typ) (h : safety_head) : Prop :=
  match T with
  | typ_top | typ_bvar _ => False
  | typ_fvar _ => h = head_var
  | typ_arrow A B => h = head_arrow (nf A) (nf B)
  | typ_all A B => h = head_all (nf A) (nf B)
  | typ_box A => h = head_box readonly (nf A)
  | typ_mut _ A => has_head true A h
  | typ_int A B => has_head readonly A h \/ has_head readonly B h
  | typ_record a A => h = head_record readonly a (nf A)
  end.

Lemma safe_heads_merge m T h : has_head m (seal_type T) h <-> has_head true T h.
Proof. induction T; simpl; tauto. Qed.

Lemma safe_heads_normal m T h : has_head m (nf T) h <-> has_head m T h.
Proof.
  induction T in m |- *; simpl; try reflexivity;
    try solve [rewrite !safe_normal_twice; reflexivity].
  - destruct m0. rewrite safe_heads_merge. apply IHT.
  - now rewrite IHT1, IHT2.
Qed.

Definition head_sub E h k :=
  match h, k with
  | head_var, _ => True
  | head_arrow A B, head_arrow C D => sub E C A /\ sub E B D
  | head_all A B, head_all C D =>
      sub E C A /\ (forall P, sub E P C -> sub E (open_tt B P) (open_tt D P))
  | head_box m A, head_box n B =>
      sub E A B /\ (n = false -> m = false /\ sub E B A)
  | head_record m a A, head_record n b B =>
      a = b /\ sub E A B /\ (n = false -> m = false /\ sub E B A)
  | _, _ => False
  end.

Lemma safe_head_trans E h k j : head_sub E h k -> head_sub E k j -> head_sub E h j.
Proof.
  destruct h, k, j; cbn; intros; try tauto;
    intuition eauto 4 using sub_trans;
    repeat match goal with H : false = false -> _ |- _ => specialize (H eq_refl) end;
    intuition eauto 4 using sub_trans; try congruence.
  eapply sub_trans; [apply H2; eauto using sub_trans|apply H3; exact H0].
Qed.

Lemma safe_head_refl E T :
  wf_env E -> wf_typ E T ->
  forall m n h, (n = false -> m = false) ->
    has_head n T h -> exists k, has_head m T k /\ head_sub E k h.
Proof.
  intros W H. induction H; intros m n h M HH; simpl in *.
  - contradiction.
  - subst; exists head_var; simpl; auto.
  - subst; eexists; split; [reflexivity|]; simpl.
    auto using safe_wf_normal, safe_sub_refl.
  - subst; eexists; split; [reflexivity|]; simpl.
    split; auto using safe_wf_normal, safe_sub_refl.
    eapply safe_sub_all_normal with (L := L `union` dom E).
    + auto using safe_sub_refl.
    + intros X Fr. apply safe_sub_refl.
      * apply H0; fsetdec.
      * constructor; auto; fsetdec.
  - subst; eexists; split; [reflexivity|]; simpl.
    intuition auto using safe_wf_normal, safe_sub_refl.
  - exact (IHwf_typ W true true h (fun Eq => Eq) HH).
  - destruct HH; [destruct (IHwf_typ1 W m n h M H1)|destruct (IHwf_typ2 W m n h M H1)];
      intuition eauto.
  - subst; eexists; split; [reflexivity|]; simpl.
    intuition auto using safe_wf_normal, safe_sub_refl.
Qed.

Lemma safe_sub_heads E S T :
  sub E S T -> forall m n h, (n = false -> m = false) ->
      has_head n T h -> exists k, has_head m S k /\ head_sub E k h.
Proof.
  induction 1; intros m n h M HH; simpl in *.
  - contradiction.
  - subst. exists head_var. simpl; auto.
  - exists head_var. simpl; auto.
  - subst. eexists; split; [reflexivity|]; simpl; auto using safe_sub_normal.
  - subst. eexists; split; [reflexivity|]; simpl.
    split; eauto using safe_sub_normal, safe_sub_all_normal.
  - subst. eexists; split; [reflexivity|]; simpl; intuition auto using safe_sub_normal.
  - eapply IHsub; [|exact HH]. congruence.
  - eapply IHsub; [|exact HH]. congruence.
  - destruct (IHsub2 n n _ (fun Eq => Eq) HH) as [k [HK HKH]].
    destruct (IHsub1 m n _ M HK) as [j [HJ HJK]].
    exists j; split; eauto using safe_head_trans.
  - destruct (safe_head_refl E T1 H H0 m n h M HH) as [k [HK HS]].
    exists k; auto.
  - destruct (safe_head_refl E T2 H H1 m n h M HH) as [k [HK HS]].
    exists k; auto.
  - destruct HH; eauto.
  - subst. eexists; split; [reflexivity|]; simpl; intuition auto using safe_sub_normal.
  - subst. eexists; split; [reflexivity|]; simpl; intuition auto using safe_sub_normal; congruence.
  - apply safe_heads_normal in HH.
    destruct (IHsub m n h M HH) as [k [HK HHK]].
    exists k; split; auto. apply safe_heads_normal; exact HK.
Qed.

Local Hint Rewrite view_exp_bvar view_exp_fvar view_exp_app view_exp_tabs
  view_exp_tapp view_exp_box view_exp_unbox view_exp_set_box view_exp_ref
  view_exp_seal view_exp_record view_exp_record_read view_exp_record_write
  view_rec_empty view_rec_exp view_rec_ref : shape.

Local Ltac view_body :=
  repeat match goal with
  | H : context [view (exp_abs ?A ?f)], B : Body ?f |- _ =>
      let Eq := fresh in
      destruct (view_exp_abs A f B) as [? [Eq ?]]; rewrite Eq in H; clear Eq
  | H : context [view (exp_let ?e ?f)], B : Body ?f |- _ =>
      let Eq := fresh in
      destruct (view_exp_let e f B) as [? [Eq ?]]; rewrite Eq in H; clear Eq
  end.

Local Ltac shape_eq :=
  repeat match goal with
  | H : @eq rec_comp ?x ?y |- _ =>
      first [is_var x; subst x | is_var y; subst y |
        apply (f_equal rview) in H; autorewrite with shape in H; first [discriminate H | injection H; clear H; intros; subst]]
  | H : @eq exp ?x ?y |- _ =>
      first [is_var x; subst x | is_var y; subst y |
        apply (f_equal view) in H; autorewrite with shape in H; view_body;
        first [discriminate H | injection H; clear H; intros; subst]]
  end.

Lemma safe_seal_value e : value (exp_seal e) -> value e.
Proof. intro V; inversion V; subst; shape_eq; eauto with safety. Qed.

Lemma safe_lookup_value_dom r a l :
  value_record_comp r -> r # a = Some l -> a `in` record_dom r.
Proof.
  induction 1; intro K.
  - rewrite lookup_rec_empty in K. discriminate.
  - rewrite lookup_rec_ref in K. rewrite dom_rec_ref.
    destruct (a === a0); subst; [fsetdec|].
    specialize (IHvalue_record_comp K); fsetdec.
Qed.

Lemma safe_record_field E R r T :
  typing_record_comp E R r T -> value_record_comp r ->
  forall m a A, has_head m T (head_record m a A) ->
  exists l U, r # a = Some l /\ Signatures.binds l (bind_sig U) R /\ A = nf U.
Proof.
  induction 1; intros V m b A HH; simpl in HH.
  - contradiction.
  - inversion V; subst; shape_eq.
  - inversion V; subst; shape_eq. destruct HH as [Eq|HH].
    + injection Eq as -> ->. exists l, T; rewrite lookup_rec_ref.
      destruct (a === a); [auto|congruence].
    + destruct (IHtyping_record_comp ltac:(assumption) m b A HH) as [k [U [K [B Eq]]]].
      exists k, U. rewrite lookup_rec_ref.
      destruct (b === a) as [->|Ne]; [|auto].
      exfalso. apply H. eapply safe_lookup_value_dom; eauto.
Qed.

Lemma safe_record_heads E R r T :
  typing_record_comp E R r T -> value_record_comp r ->
  forall m h, has_head m T h ->
  exists a A l U, h = head_record m a A /\ r # a = Some l /\
    Signatures.binds l (bind_sig U) R /\ A = nf U.
Proof.
  intros H V m h J.
  assert (Shape : exists a A, h = head_record m a A).
  { clear V; induction H; simpl in J; try contradiction;
    destruct J as [->|J]; eauto. }
  destruct Shape as [a [A ->]].
  destruct (safe_record_field _ _ _ _ H V m a A J) as [l [U Info]].
  eauto 8.
Qed.

Definition value_head R e h :=
  match h with
  | head_var => False
  | head_arrow _ _ => exists A f, e = exp_abs A f /\ Body f /\ expr e
  | head_all _ _ => exists A b, e = exp_tabs A b /\ expr e
  | head_box m _ => exists l U, Signatures.binds l (bind_sig U) R /\
      (e = exp_ref l \/ m = true /\ e = exp_seal (exp_ref l))
  | head_record m a _ => exists r l U, value_record_comp r /\
      r # a = Some l /\ Signatures.binds l (bind_sig U) R /\
      (e = exp_record r \/ m = true /\ e = exp_seal (exp_record r))
  end.

Lemma safe_value_head_sub E R e h k :
  head_sub E h k -> value_head R e h -> value_head R e k.
Proof.
  destruct h, k; cbn; intros; try tauto.
  - destruct H0 as [l [U [B [->|[-> ->]]]]].
    + exists l, U; auto.
    + destruct readonly0; [exists l, U; auto|intuition discriminate].
  - destruct H as [-> [_ M]].
    destruct H0 as [r [l [U [V [L [B [->|[-> ->]]]]]]]].
    + exists r, l, U; auto.
    + destruct readonly0; [exists r, l, U; tauto|intuition discriminate].
Qed.

Lemma safe_head_flag T h :
  has_head true T h ->
  match h with head_box m _ | head_record m _ _ => m = true | _ => True end.
Proof.
  induction T; simpl; intro H; try contradiction; try (subst h; auto).
  - exact (IHT H).
  - destruct H as [H|H]; [exact (IHT1 H)|exact (IHT2 H)].
Qed.

Lemma safe_value_heads E R e T :
  typing E R e T -> value e ->
  forall m h, has_head m T h -> value_head R e h.
Proof.
  intros D. induction D using safe_typing_ind
    with (P0 := fun E R r T (_ : typing_record_comp E R r T) => True); try exact I;
    intros Vv m h HH; simpl in HH;
    try solve [inversion Vv; subst; shape_eq].
  - subst h. simpl. exists V, e1. split; [reflexivity|]. split; [exact b|].
    eapply safe_expr_of_exp. eapply typing_abs with (L := L); eauto.
  - subst h. simpl. exists V, e1. split; [reflexivity|].
    eapply safe_expr_of_exp. eapply typing_tabs with (L := L); eauto.
  - destruct (safe_sub_heads _ _ _ s m m h (fun Eq => Eq) HH) as [k [K SH]].
    eapply safe_value_head_sub; eauto.
  - subst h. simpl. exists l, T; auto.
  - pose proof (safe_head_flag _ _ HH) as Flag.
    specialize (IHD (safe_seal_value _ Vv) true h HH).
    destruct h; cbn in *; try contradiction; try subst readonly.
    + destruct IHD as [A0 [f [Eq [BD _]]]]. subst; inversion Vv; subst; shape_eq.
    + destruct IHD as [A0 [b0 [Eq _]]]. subst; inversion Vv; subst; shape_eq.
    + destruct IHD as [l [U [Bind [Eq|[_ Eq]]]]]; subst.
      * exists l, U; auto.
      * inversion Vv; subst; shape_eq.
    + destruct IHD as [r [l [U [V [K [Bind [Eq|[_ Eq]]]]]]]]; subst.
      * exists r, l, U; tauto.
      * inversion Vv; subst; shape_eq.
  - inversion Vv; subst; shape_eq.
    destruct (safe_record_heads _ _ _ _ t ltac:(assumption) m h HH)
      as [a [A [l [U [-> [K [B _]]]]]]].
    cbn. exists r, l, U; auto.
Qed.

Lemma safe_store_well_formed E R s : typing_store E R s -> well_formed_store s.
Proof. intros H l v M. destruct (H l) as [_ K]. specialize (K v M); firstorder. Qed.

Lemma safe_store_get E R s l T :
  typing_store E R s -> Signatures.binds l (bind_sig T) R ->
  exists v, LabelMapImpl.MapsTo l v s /\ typing E R v T /\ value v.
Proof. intros H B; apply (proj1 (H l)); exact B. Qed.

Lemma safe_typed_body E R L A f T :
  Body f -> (forall x, x `notin` L -> typing (x ~ bind_typ A ++ E) R (f x) T) ->
  body_e f.
Proof. intros B H; split; auto. exists L; intros; eauto using safe_expr_of_exp. Qed.

Lemma safe_store_maps_unique (s : store) l v w :
  LabelMapImpl.MapsTo l v s -> LabelMapImpl.MapsTo l w s -> v = w.
Proof. intros V W; apply LabelMapImpl.find_1 in V, W; congruence. Qed.

Lemma safe_fresh_store s v : ~ LabelMapImpl.MapsTo (fresh_label_for_store s) v s.
Proof.
  intro M. apply LabelMapImpl.elements_1 in M. apply InA_alt in M.
  destruct M as [p [[Eq _] InP]].
  unfold fresh_label_for_store in *. apply (Label.fresh_not_in (List.map fst (LabelMapImpl.elements s))).
  apply in_map_iff. exists p. simpl in Eq. auto.
Qed.

Lemma safe_fresh_sig E R s :
  typing_store E R s -> LabelSetImpl.notin (fresh_label_for_store s) (Signatures.dom R).
Proof.
  intros Store InR. apply Signatures.binds_In_inv in InR as [[T] B].
  destruct (safe_store_get _ _ _ _ _ Store B) as [v [M _]].
  exact (safe_fresh_store s v M).
Qed.

Lemma safe_sig_uniq E R : wf_sig E R -> Signatures.uniq R.
Proof. induction 1; auto using Signatures.uniq_nil, Signatures.uniq_push. Qed.

Lemma safe_sig_bind_unique E R l A B :
  wf_sig E R -> Signatures.binds l (bind_sig A) R ->
  Signatures.binds l (bind_sig B) R -> A = B.
Proof.
  intros W HA HB; pose proof (Signatures.binds_unique _ _ _ _ _ HA HB (safe_sig_uniq _ _ W)).
  congruence.
Qed.

Lemma safe_store_replace E R s l A v :
  wf_sig E R -> typing_store E R s ->
  Signatures.binds l (bind_sig A) R -> typing E R v A -> value v ->
  typing_store E R (LabelMapImpl.add l v s).
Proof.
  intros W Store B D V k. split.
  - intros T BT. destruct (Label.eq_dec l k) as [->|Ne].
    + assert (T = A) by (eapply safe_sig_bind_unique; eauto). subst.
      exists v; repeat split; auto using LabelMapImpl.add_1.
    + destruct (safe_store_get _ _ _ _ _ Store BT) as [u [M [DT VU]]].
      exists u; repeat split; eauto using LabelMapImpl.add_2.
  - intros u M. destruct (Label.eq_dec l k) as [->|Ne].
    + assert (u = v).
      { eapply safe_store_maps_unique; [exact M|apply LabelMapImpl.add_1; reflexivity]. }
      subst. exists A; auto.
    + eapply LabelMapImpl.add_3 in M; [|exact Ne].
      exact (proj2 (Store k) u M).
Qed.

Lemma safe_store_allocate E R s A v :
  typing_store E R s -> typing E R v A -> value v ->
  let l := fresh_label_for_store s in
  wf_sig E (l ~ bind_sig A ++ R) /\
  typing_store E (l ~ bind_sig A ++ R) (LabelMapImpl.add l v s).
Proof.
  intros Store D V l.
  assert (Fresh : LabelSetImpl.notin l (Signatures.dom R)) by
    (unfold l; eauto using safe_fresh_sig).
  assert (W : wf_sig E (l ~ bind_sig A ++ R)) by
    (apply wf_sig_typ; eauto using safe_sig_of_exp, safe_wf_of_exp).
  assert (Weak : forall e T, typing E R e T -> typing E (l ~ bind_sig A ++ R) e T).
  { intros. eapply safe_weaken_exp_sig with (Q := l ~ bind_sig A); auto. }
  assert (Bind : Signatures.binds l (bind_sig A) (l ~ bind_sig A ++ R)).
  { apply Signatures.binds_cons_iff; auto. }
  split; auto. intro k; split.
  - intros T B. apply Signatures.binds_cons_iff in B as [[-> Eq]|B].
    + injection Eq as ->. exists v; repeat split; auto using LabelMapImpl.add_1.
    + destruct (safe_store_get _ _ _ _ _ Store B) as [u [M [DU VU]]].
      assert (Ne : l <> k).
      { intro; subst k; apply Fresh. eapply Signatures.binds_In; eauto. }
      exists u; repeat split; eauto using LabelMapImpl.add_2.
  - intros u M. destruct (Label.eq_dec l k) as [->|Ne].
    + assert (u = v).
      { eapply safe_store_maps_unique; [exact M|apply LabelMapImpl.add_1; reflexivity]. }
      subst. exists A; auto.
    + eapply LabelMapImpl.add_3 in M; [|exact Ne].
      destruct (proj2 (Store k) u M) as [T [VU [DU B]]].
      exists T; repeat split; auto.
Qed.

Lemma safe_box_allocation E R s v T :
  typing E R v T -> typing_store E R s -> value v ->
  let l := fresh_label_for_store s in
  let R' := l ~ bind_sig T ++ R in
  wf_sig E R' /\ typing E R' (exp_ref l) (typ_box T) /\
  typing_store E R' (LabelMapImpl.add l v s).
Proof.
  intros D Store V l Q.
  destruct (safe_store_allocate _ _ _ _ _ Store D V) as [W St].
  split; [exact W|]. split; [|exact St].
  apply typing_ref; [eauto using safe_sig_env|exact W|].
  apply Signatures.binds_cons_iff; auto.
Qed.

Lemma safe_field_allocation E R s a v r T Tr :
  typing E R v T -> typing_record_comp E R r Tr ->
  typing_store E R s -> value v -> a `notin` record_dom r ->
  let l := fresh_label_for_store s in
  let R' := l ~ bind_sig T ++ R in
  wf_sig E R' /\ typing_record_comp E R' (rec_ref a l r) (typ_int (typ_record a T) Tr) /\
  typing_store E R' (LabelMapImpl.add l v s).
Proof.
  intros D DR Store V Fr l Q.
  destruct (safe_store_allocate _ _ _ _ _ Store D V) as [W St].
  split; [exact W|]. split; [|exact St].
  apply typing_record_ref; [exact Fr| |].
  - eapply safe_weaken_record_sig with (Q := l ~ bind_sig T); eauto.
  - apply Signatures.binds_cons_iff; auto.
Qed.

Lemma safe_record_step_domain r s r' s' :
  red_record_comp r s r' s' -> record_dom r' = record_dom r.
Proof.
  induction 1; rewrite ?dom_rec_exp, ?dom_rec_ref; congruence.
Qed.

(* For a mutable reference the slot and the exposed payload are mutually
   subtypes. For read-only access only the direction used for reading is needed. *)
Definition memory_head E R e h :=
  match h with
  | head_var => False
  | head_arrow _ _ | head_all _ _ => True
  | head_box m A =>
      exists l U, Signatures.binds l (bind_sig U) R /\
        sub E U A /\ (m = false -> sub E A U) /\
        (e = exp_ref l \/ m = true /\ e = exp_seal (exp_ref l))
  | head_record m a A =>
      exists r l U, value_record_comp r /\ r # a = Some l /\
        Signatures.binds l (bind_sig U) R /\
        sub E U A /\ (m = false -> sub E A U) /\
        (e = exp_record r \/ m = true /\ e = exp_seal (exp_record r))
  end.

Lemma safe_memory_head_sub E R e h k :
  head_sub E h k -> memory_head E R e h -> memory_head E R e k.
Proof.
  destruct h, k; cbn; intros HS HM; try tauto.
  - destruct HS as [AB RBA]. destruct HM as [l [U [B [UA [AU Shape]]]]].
    exists l, U; split; [exact B|]. split; [eauto using sub_trans|].
    split.
    + intro F. destruct (RBA F). eauto using sub_trans.
    + destruct Shape as [Eq|[E1 E2]]; [auto|right; split; auto].
      destruct readonly0; [reflexivity|specialize (RBA eq_refl); intuition congruence].
  - destruct HS as [-> [AB RBA]].
    destruct HM as [r [l [U [V [K [B [UA [AU Shape]]]]]]]].
    exists r, l, U; repeat (split; [assumption|]).
    split; [eauto using sub_trans|]. split.
    + intro F. destruct (RBA F). eauto using sub_trans.
    + destruct Shape as [Eq|[E1 E2]]; [auto|right; split; auto].
      destruct readonly0; [reflexivity|specialize (RBA eq_refl); intuition congruence].
Qed.

Lemma safe_payload_normal E U :
  wf_env E -> wf_typ E U -> sub E U (nf U) /\ sub E (nf U) U.
Proof.
  intros W T. split; apply safe_sub_same_normal; auto using safe_wf_normal, safe_normal_twice.
Qed.

Lemma safe_memory_heads E R e T :
  typing E R e T -> value e ->
  forall m h, has_head m T h -> memory_head E R e h.
Proof.
  intros D. induction D using safe_typing_ind
    with (P0 := fun E R r T (_ : typing_record_comp E R r T) => True); try exact I;
    intros Vv m h HH; simpl in HH;
    try solve [inversion Vv; subst; shape_eq];
    try solve [subst h; exact I].
  - destruct (safe_sub_heads _ _ _ s m m h (fun Eq => Eq) HH) as [k [K SH]].
    eapply safe_memory_head_sub; eauto.
  - subst h. simpl. exists l, T.
    destruct (safe_payload_normal E T w (safe_sig_type _ _ _ _ w0 b)) as [UA AU].
    auto.
  - pose proof (safe_head_flag _ _ HH) as Flag.
    specialize (IHD (safe_seal_value _ Vv) true h HH).
    destruct h; cbn in *; try tauto; subst readonly.
    + destruct IHD as [l [U [Bind [UA [AU [Eq|[_ Eq]]]]]]]; subst.
      * exists l, U; tauto.
      * inversion Vv; subst; shape_eq.
    + destruct IHD as [r [l [U [V [K [Bind [UA [AU [Eq|[_ Eq]]]]]]]]]]; subst.
      * exists r, l, U; tauto.
      * inversion Vv; subst; shape_eq.
  - inversion Vv; subst; shape_eq.
    destruct (safe_record_heads _ _ _ _ t ltac:(assumption) m h HH)
      as [a [A [l [U [-> [K [B ->]]]]]]].
    pose proof (safe_sig_of_record _ _ _ _ t) as W.
    destruct (safe_payload_normal E U (safe_sig_env _ _ W) (safe_sig_type _ _ _ _ W B)).
    cbn. exists r, l, U; auto 9.
Qed.

Lemma safe_ref_payload E R l A (m : bool) :
  typing E R (if m then exp_seal (exp_ref l) else exp_ref l)
    (if m then ro (typ_box A) else typ_box A) ->
  exists U, Signatures.binds l (bind_sig U) R /\
    sub E U A /\ (m = false -> sub E A U).
Proof.
  destruct m; intro D.
  - destruct (safe_memory_heads _ _ _ _ D (value_sealed_ref l)
        false (head_box true (nf A)) eq_refl)
      as [k [U [B [F [_ [Eq|[_ Eq]]]]]]]; shape_eq.
    pose proof (safe_wf_of_exp _ _ _ _ D) as WA. inversion WA; subst.
    match goal with H : wf_typ _ (typ_box _) |- _ => inversion H; subst end.
    exists U; split; [exact B|]. split; [|discriminate].
    eapply sub_trans; [exact F|].
    apply safe_payload_normal; eauto using safe_sub_env.
  - destruct (safe_memory_heads _ _ _ _ D (value_ref l)
        false (head_box false (nf A)) eq_refl)
      as [k [U [B [F [Back [Eq|[Bad Eq]]]]]]]; [|discriminate].
    shape_eq. pose proof (safe_wf_of_exp _ _ _ _ D) as WA; inversion WA; subst.
    destruct (safe_payload_normal E A (safe_sub_env _ _ _ F) ltac:(assumption)).
    exists U; split; [exact B|]. split; eauto using sub_trans.
Qed.

Lemma safe_plain_ref_payload E R l A (m : bool) :
  typing E R (exp_ref l) (if m then ro (typ_box A) else typ_box A) ->
  exists U, Signatures.binds l (bind_sig U) R /\
    sub E U A /\ (m = false -> sub E A U).
Proof.
  destruct m; [|exact (safe_ref_payload E R l A false)].
  intro D.
  destruct (safe_memory_heads _ _ _ _ D (value_ref l)
        false (head_box true (nf A)) eq_refl)
    as [k [U [B [F [_ [Eq|[_ Eq]]]]]]]; shape_eq.
  pose proof (safe_wf_of_exp _ _ _ _ D) as WA. inversion WA; subst.
  match goal with H : wf_typ _ (typ_box _) |- _ => inversion H; subst end.
  exists U; split; [exact B|]. split; [|discriminate].
  eapply sub_trans; [exact F|].
  apply safe_payload_normal; eauto using safe_sub_env.
Qed.

Lemma safe_sealed_ref_no_write E R l A :
  typing E R (exp_seal (exp_ref l)) (typ_box A) -> False.
Proof.
  intro D.
  destruct (safe_memory_heads _ _ _ _ D (value_sealed_ref l)
        false (head_box false (nf A)) eq_refl)
    as [k [U [_ [_ [_ [Eq|[Bad Eq]]]]]]]; shape_eq; discriminate.
Qed.

Lemma safe_unseal_record_payload E R r a l A (m n : bool) :
  value_record_comp r -> r # a = Some l ->
  typing E R (if n then exp_seal (exp_record r) else exp_record r)
    (if m then ro (typ_record a A) else typ_record a A) ->
  (n = false \/ m = true) /\
  exists U, Signatures.binds l (bind_sig U) R /\
    sub E U A /\ (m = false -> sub E A U).
Proof.
  intros V K D. destruct m, n; cbn in D.
  all: match goal with
  | H : typing _ _ (exp_seal _) (ro _) |- _ =>
      pose proof (safe_memory_heads _ _ _ _ H (value_sealed_record r V)
        false (head_record true a (nf A)) eq_refl) as Info
  | H : typing _ _ (exp_seal _) _ |- _ =>
      pose proof (safe_memory_heads _ _ _ _ H (value_sealed_record r V)
        false (head_record false a (nf A)) eq_refl) as Info
  | H : typing _ _ (exp_record _) (ro _) |- _ =>
      pose proof (safe_memory_heads _ _ _ _ H (value_record r V)
        false (head_record true a (nf A)) eq_refl) as Info
  | H : typing _ _ (exp_record _) _ |- _ =>
      pose proof (safe_memory_heads _ _ _ _ H (value_record r V)
        false (head_record false a (nf A)) eq_refl) as Info
  end.
  all: destruct Info as [q [k [U [_ [K' [B [F [Back [Eq|[Flag Eq]]]]]]]]]];
    shape_eq; try discriminate Flag.
  all: assert (k = l) by congruence; subst k.
  all: pose proof (safe_wf_of_exp _ _ _ _ D) as WA;
    repeat match goal with W : wf_typ _ (typ_mut _ _) |- _ => inversion W; subst; clear W end;
    match goal with W : wf_typ _ (typ_record _ _) |- _ => inversion W; subst; clear W end.
  all: destruct (safe_payload_normal E A (safe_sub_env _ _ _ F) ltac:(assumption)).
  all: split; [auto|]; exists U; split; [exact B|]; split; eauto using sub_trans.
Qed.

Definition typing_view E R (v : eshape exp rec_comp) S :=
  match v with
  | v_exp_bvar _ => False
  | v_exp_fvar x => binds x (bind_typ S) E
  | v_exp_abs A b => exists L B, S = typ_arrow A B /\ Body b /\
      (forall x : atom, x `notin` L -> typing (x ~ bind_typ A ++ E) R (b x) B)
  | v_exp_app a b => exists A, typing E R a (typ_arrow A S) /\ typing E R b A
  | v_exp_tabs A b => exists L B, S = typ_all A B /\
      (forall X : atom, X `notin` L ->
        typing (X ~ bind_sub A ++ E) R (open_te b X) (open_tt B X))
  | v_exp_tapp a A => exists U B, S = open_tt B A /\
      typing E R a (typ_all U B) /\ sub E A U
  | v_exp_let a b => exists L A, Body b /\ typing E R a A /\
      (forall x : atom, x `notin` L -> typing (x ~ bind_typ A ++ E) R (b x) S)
  | v_exp_box a => exists A, S = typ_box A /\ typing E R a A
  | v_exp_unbox a => typing E R a (typ_box S) \/
      exists A, S = ro A /\ typing E R a (ro (typ_box A))
  | v_exp_set_box a b => typing E R a (typ_box S) /\ typing E R b S
  | v_exp_ref l => exists A, S = typ_box A /\ Signatures.binds l (bind_sig A) R
  | v_exp_seal a => exists A, S = ro A /\ typing E R a A
  | v_exp_record r => typing_record_comp E R r S
  | v_exp_record_read a x => typing E R a (typ_record x S) \/
      exists A, S = ro A /\ typing E R a (ro (typ_record x A))
  | v_exp_record_write a x b => typing E R a (typ_record x S) /\ typing E R b S
  end.

Lemma safe_exp_invert E R e T :
  typing E R e T -> exists S, sub E S T /\ typing_view E R (view e) S.
Proof.
  intros D. assert (W := safe_sig_env _ _ (safe_sig_of_exp _ _ _ _ D)).
  assert (WT := safe_wf_of_exp _ _ _ _ D).
  revert W WT.
  induction D using safe_typing_ind
    with (P0 := fun E R r T (_ : typing_record_comp E R r T) => True);
    try exact I; intros W WT;
    try solve [eexists; split; [apply safe_sub_refl; assumption|];
      autorewrite with shape; cbn; eauto 7].
  - exists (typ_arrow V T1); split; [apply safe_sub_refl; assumption|].
    destruct (view_exp_abs V e1 b) as [g [VG Eq]]. rewrite VG; cbn.
    exists L, T1; split; [reflexivity|]. split.
    + eapply valid_exp_abs; exact VG.
    + intros x Fr. rewrite Eq. exact (t x Fr).
  - destruct (IHD W (proj1 (safe_sub_regular _ _ _ s))) as [A [AS DV]].
    exists A; split; eauto using sub_trans.
  - exists T2; split; [apply safe_sub_refl; assumption|].
    destruct (view_exp_let e1 e2 b) as [g [VG Eq]].
    rewrite VG; cbn. exists L, T1; split.
    + eapply valid_exp_let; exact VG.
    + split; auto. intros x Fr. rewrite Eq. exact (t x Fr).
Qed.

Lemma safe_subsume E R e A B :
  typing E R e A -> sub E A B -> typing E R e B.
Proof. intros D S; eapply typing_sub; eauto using safe_sig_of_exp. Qed.

Lemma safe_readonly_up E R e A :
  typing E R e A -> typing E R e (ro A).
Proof.
  intro D. eapply safe_subsume; [exact D|]. apply sub_readonly_mutable.
  apply safe_sub_refl; eauto using safe_wf_of_exp, safe_sig_of_exp, safe_sig_env.
Qed.

Lemma safe_store_typed_at E R s l A v :
  typing_store E R s -> Signatures.binds l (bind_sig A) R ->
  LabelMapImpl.MapsTo l v s -> typing E R v A.
Proof.
  intros St B M. destruct (safe_store_get _ _ _ _ _ St B) as [u [U [D _]]].
  assert (u = v) by (eapply safe_store_maps_unique; eauto). now subst.
Qed.

Lemma safe_box_write E R s l v w A :
  typing E R (exp_ref l) (typ_box A) -> typing E R w A -> value w ->
  typing_store E R s -> LabelMapImpl.MapsTo l v s ->
  typing E R v A /\ typing_store E R (LabelMapImpl.add l w s).
Proof.
  intros D W V St M.
  destruct (safe_ref_payload E R l A false D) as [U [B [UA AU]]].
  split.
  - eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
  - eapply safe_store_replace; eauto using safe_sig_of_exp.
    eapply safe_subsume; eauto.
Qed.

Lemma safe_field_write E R s r a l v w A :
  typing E R (exp_record r) (typ_record a A) -> typing E R w A -> value w ->
  value_record_comp r -> r # a = Some l ->
  typing_store E R s -> LabelMapImpl.MapsTo l v s ->
  typing E R v A /\ typing_store E R (LabelMapImpl.add l w s).
Proof.
  intros D W V Vr K St M.
  destruct (safe_unseal_record_payload E R r a l A false false Vr K D) as [_ [U [B [UA AU]]]].
  split.
  - eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
  - eapply safe_store_replace; eauto using safe_sig_of_exp.
    eapply safe_subsume; eauto.
Qed.


Scheme safe_red_ind := Induction for red Sort Prop
with safe_record_red_ind := Induction for red_record_comp Sort Prop.
Combined Scheme safe_red_mutind from safe_red_ind, safe_record_red_ind.

Local Ltac base_typing D :=
  let S := fresh "S" in
  let Sub := fresh "Sub" in
  let Base := fresh "Base" in
  destruct (safe_exp_invert _ _ _ _ D) as [S [Sub Base]];
  autorewrite with shape in Base; cbn in Base.

Local Ltac empty_extension :=
  exists sempty; cbn; split; [eauto using safe_sig_of_exp, safe_sig_of_record|].

Local Ltac extend_step IH D St :=
  let Q := fresh "Q" in let W := fresh "W" in let DP := fresh "DP" in let SP := fresh "SP" in
  destruct (IH _ _ _ D St) as [Q [W [DP SP]]];
  exists Q; split; [exact W|]; split; [|exact SP].

Lemma safe_preservation_given_beta :
  (forall E R A b v T, Body b -> value v ->
    typing E R (exp_app (exp_abs A b) v) T -> typing E R (b v) T) ->
  (forall E R A b U T, typing E R (exp_tapp (exp_tabs A b) U) T ->
    typing E R (open_te b U) T) ->
  (forall E R b v T, Body b -> value v ->
    typing E R (exp_let v b) T -> typing E R (b v) T) ->
  (forall e s e' s', red e s e' s' -> forall E R T, typing E R e T ->
     typing_store E R s -> exists R', wf_sig E (R' ++ R) /\
       typing E (R' ++ R) e' T /\ typing_store E (R' ++ R) s') /\
  (forall r s r' s', red_record_comp r s r' s' -> forall E R T, typing_record_comp E R r T ->
     typing_store E R s -> exists R', wf_sig E (R' ++ R) /\
       typing_record_comp E (R' ++ R) r' T /\ typing_store E (R' ++ R) s').
Proof.
  intros Beta TypeBeta LetBeta.
  apply safe_red_mutind; intros;
    match goal with
    | DT : typing _ _ _ _, ST : typing_store _ _ _ |- _ => rename DT into D, ST into St
    | DT : typing_record_comp _ _ _ _, ST : typing_store _ _ _ |- _ => rename DT into D, ST into St
    end.
  - base_typing D. destruct Base as [A [DF DA]].
    extend_step H DF St. eapply safe_subsume; [|exact Sub].
    eapply typing_app; eauto using safe_weaken_exp_sig.
  - base_typing D. destruct Base as [A [DF DA]].
    extend_step H DA St. eapply safe_subsume; [|exact Sub].
    eapply typing_app; eauto using safe_weaken_exp_sig.
  - base_typing D. destruct Base as [A [B [-> [DF DArg]]]].
    extend_step H DF St. eapply safe_subsume; [|exact Sub].
    eapply typing_tapp; eauto.
  - empty_extension. split; eauto.
  - empty_extension. split; eauto.
  - base_typing D. destruct (view_exp_let e1 e2 b) as [g [VG Eq]].
    rewrite VG in Base; cbn in Base.
    destruct Base as [L [A [Bg [DV DB]]]].
    extend_step H DV St. eapply safe_subsume; [|exact Sub].
    eapply typing_let with (L := L) (T1 := A); eauto.
    intros x Fr. rewrite <- Eq.
    eapply safe_weaken_exp_sig; [exact (DB x Fr)|].
    apply (safe_sig_push_env E (Q ++ R) x (bind_typ A)); [exact W|exact (safe_wf_of_exp _ _ _ _ DV)|].
    pose proof (safe_sig_env _ _ (safe_sig_of_exp _ _ _ _ (DB x Fr))) as WE.
    inversion WE; auto.
  - empty_extension. split; eauto.
  - base_typing D. destruct Base as [A [-> DV]].
    extend_step H DV St. eapply safe_subsume; [|exact Sub].
    apply typing_box; auto.
  - subst l. base_typing D. destruct Base as [A [-> DV]].
    destruct (safe_box_allocation _ _ _ _ _ DV St v) as [W [DP SP]].
    eexists; split; [exact W|]. split; [|exact SP]. eauto using safe_subsume.
  - base_typing D. destruct Base as [DA|[A [-> DA]]].
    + extend_step H DA St. eapply safe_subsume; [|exact Sub]. apply typing_unbox; auto.
    + extend_step H DA St. eapply safe_subsume; [|exact Sub]. apply typing_unbox_readonly; auto.
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [DA|[A [-> DA]]].
    + destruct (safe_plain_ref_payload E R l S false DA) as [U [B [US _]]].
      eapply safe_subsume; [|exact Sub].
      eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact US].
    + destruct (safe_plain_ref_payload E R l A true DA) as [U [B [UA _]]].
      eapply safe_subsume; [|exact Sub]. apply safe_readonly_up.
      eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [DA|[A [-> DA]]].
    + exfalso; eapply safe_sealed_ref_no_write; eauto.
    + destruct (safe_ref_payload E R l A true DA) as [U [B [UA _]]].
      eapply safe_subsume; [|exact Sub]. apply typing_seal.
      eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
  - base_typing D. destruct Base as [DA DB].
    extend_step H DA St. eapply safe_subsume; [|exact Sub].
    eapply typing_set_box; eauto using safe_weaken_exp_sig.
  - base_typing D. destruct Base as [DA DB].
    extend_step H DB St. eapply safe_subsume; [|exact Sub].
    eapply typing_set_box; eauto using safe_weaken_exp_sig.
  - base_typing D. destruct Base as [DA DB].
    destruct (safe_box_write E R s1 l v1 v2 S DA DB v0 St m) as [DV SW].
    empty_extension. split; eauto using safe_subsume.
  - base_typing D. destruct Base as [A [-> DA]].
    extend_step H DA St. eapply safe_subsume; [|exact Sub]. apply typing_seal; auto.
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [A [-> DA]].
    eapply safe_subsume; [apply safe_readonly_up; exact DA|exact Sub].
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [A [-> DA]].
    eapply safe_subsume; [apply safe_readonly_up; exact DA|exact Sub].
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [A [-> DA]].
    eapply safe_subsume; [apply safe_readonly_up; exact DA|exact Sub].
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [A [-> DA]].
    eapply safe_subsume; [apply safe_readonly_up; exact DA|exact Sub].
  - base_typing D. extend_step H Base St. eapply safe_subsume; [|exact Sub].
    apply typing_record; auto.
  - base_typing D. destruct Base as [DA|[A [-> DA]]].
    + extend_step H DA St. eapply safe_subsume; [|exact Sub]. apply typing_record_read; auto.
    + extend_step H DA St. eapply safe_subsume; [|exact Sub]. apply typing_record_read_readonly; auto.
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [DA|[A [-> DA]]].
    + destruct (safe_unseal_record_payload E R r a l S false false ltac:(assumption) ltac:(assumption) DA)
        as [_ [U [B [UA _]]]].
      eapply safe_subsume; [|exact Sub].
      eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
    + destruct (safe_unseal_record_payload E R r a l A true false ltac:(assumption) ltac:(assumption) DA)
        as [_ [U [B [UA _]]]].
      eapply safe_subsume; [|exact Sub]. apply safe_readonly_up.
      eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
  - empty_extension. split; [|exact St].
    base_typing D. destruct Base as [DA|[A [-> DA]]].
    + destruct (safe_unseal_record_payload E R r a l S false true ltac:(assumption) ltac:(assumption) DA)
        as [[Ne|Ne] _]; discriminate.
    + destruct (safe_unseal_record_payload E R r a l A true true ltac:(assumption) ltac:(assumption) DA)
        as [_ [U [B [UA _]]]].
      eapply safe_subsume; [|exact Sub]. apply typing_seal.
      eapply safe_subsume; [eapply safe_store_typed_at; eauto|exact UA].
  - base_typing D. destruct Base as [DA DB].
    extend_step H DA St. eapply safe_subsume; [|exact Sub].
    eapply typing_record_write; eauto using safe_weaken_exp_sig.
  - base_typing D. destruct Base as [DA DB].
    extend_step H DB St. eapply safe_subsume; [|exact Sub].
    eapply typing_record_write; eauto using safe_weaken_exp_sig.
  - base_typing D. destruct Base as [DA DB].
    destruct (safe_field_write E R s1 r a l v1 v2 S DA DB v3 v e St m) as [DV SW].
    empty_extension. split; eauto using safe_subsume.
  - inversion D; subst; shape_eq.
    extend_step H H5 St.
    apply typing_record_exp; eauto using safe_weaken_record_sig.
  - subst l. inversion D; subst; shape_eq.
    eexists; eapply safe_field_allocation; eauto.
  - inversion D; subst; shape_eq.
    match goal with DR : typing_record_comp E R r1 _ |- _ => extend_step H DR St end.
    apply typing_record_ref.
    + rewrite (safe_record_step_domain _ _ _ _ r); auto.
    + assumption.
    + apply safe_sig_extend; assumption.
Qed.

Lemma safe_store_preservation :
  (forall e s e' s', red e s e' s' -> forall E R T,
    typing E R e T -> typing_store E R s ->
    exists Q, wf_sig E (Q ++ R) /\ typing_store E (Q ++ R) s') /\
  (forall r s r' s', red_record_comp r s r' s' -> forall E R T,
    typing_record_comp E R r T -> typing_store E R s ->
    exists Q, wf_sig E (Q ++ R) /\ typing_store E (Q ++ R) s').
Proof.
  apply safe_red_mutind; intros;
    match goal with
    | DT : typing _ _ _ _, ST : typing_store _ _ _ |- _ => rename DT into D, ST into St
    | DT : typing_record_comp _ _ _ _, ST : typing_store _ _ _ |- _ => rename DT into D, ST into St
    end;
    try solve [empty_extension; exact St].
  - base_typing D. destruct Base as [A [DF DA]]. eapply H; [exact DF|exact St].
  - base_typing D. destruct Base as [A [DF DA]]. eapply H; [exact DA|exact St].
  - base_typing D. destruct Base as [A [B [_ [DF _]]]]. eapply H; [exact DF|exact St].
  - base_typing D. destruct (view_exp_let e1 e2 b) as [g [VG _]].
    rewrite VG in Base. destruct Base as [L [A [_ [DA _]]]].
    eapply H; [exact DA|exact St].
  - base_typing D. destruct Base as [A [_ DA]]. eapply H; [exact DA|exact St].
  - subst l. base_typing D. destruct Base as [A [_ DA]].
    exists (fresh_label_for_store s1 ~ bind_sig A).
    exact (safe_store_allocate E R s1 A v1 St DA v).
  - base_typing D. destruct Base as [DA|[A [_ DA]]]; eapply H; [exact DA|exact St|exact DA|exact St].
  - base_typing D. destruct Base as [DA DB]. eapply H; [exact DA|exact St].
  - base_typing D. destruct Base as [DA DB]. eapply H; [exact DB|exact St].
  - base_typing D. destruct Base as [DA DB].
    destruct (safe_box_write E R s1 l v1 v2 S DA DB v0 St m) as [_ SW].
    empty_extension. exact SW.
  - base_typing D. destruct Base as [A [_ DA]]. eapply H; [exact DA|exact St].
  - base_typing D. eapply H; [exact Base|exact St].
  - base_typing D. destruct Base as [DA|[A [_ DA]]]; eapply H; [exact DA|exact St|exact DA|exact St].
  - base_typing D. destruct Base as [DA DB]. eapply H; [exact DA|exact St].
  - base_typing D. destruct Base as [DA DB]. eapply H; [exact DB|exact St].
  - base_typing D. destruct Base as [DA DB].
    destruct (safe_field_write E R s1 r a l v1 v2 S DA DB v3 v e St m) as [_ SW].
    empty_extension. exact SW.
  - inversion D; subst; shape_eq. eapply H; eassumption.
  - subst l. inversion D; subst; shape_eq.
    match goal with DV : typing E R v ?A, VV : value v |- _ =>
      exists (fresh_label_for_store s1 ~ bind_sig A);
      exact (safe_store_allocate E R s1 A v St DV VV)
    end.
  - inversion D; subst; shape_eq. eapply H; eassumption.
Qed.

Lemma safe_store_unchanged_signature E R Q s :
  wf_sig E (Q ++ R) -> typing_store E R s -> typing_store E (Q ++ R) s ->
  Q = sempty.
Proof.
  destruct Q as [|[l [A]] Q]; intros W St St'; [reflexivity|].
  assert (Bind : Signatures.binds l (bind_sig A) (l ~ bind_sig A ++ (Q ++ R))).
  { apply Signatures.binds_cons_iff. left; auto. }
  destruct (safe_store_get _ _ _ _ _ St' Bind) as [v [M _]].
  destruct (proj2 (St l) v M) as [B [_ [_ Old]]].
  inversion W; subst. exfalso.
  match goal with Fresh : LabelSetImpl.notin l (Signatures.dom (Q ++ R)) |- _ =>
    apply Fresh; eapply Signatures.binds_In; apply safe_sig_extend; exact Old
  end.
Qed.

Lemma safe_preservation_implies_let_instantiation :
  (forall E R e s e' s' T,
    typing E R e T -> typing_store E R s -> red e s e' s' ->
    exists Q, wf_sig E (Q ++ R) /\ typing E (Q ++ R) e' T /\
      typing_store E (Q ++ R) s') ->
  forall E R s A T f v L,
    typing E R v A -> value v -> typing_store E R s -> Body f ->
    (forall x : atom, x `notin` L ->
      typing (x ~ bind_typ A ++ E) R (f (exp_fvar x)) T) ->
    typing E R (f v) T.
Proof.
  intros Preserve E R s A T f v L D V Store B Bound.
  assert (DLet : typing E R (exp_let v f) T).
  { eapply typing_let with (L := L) (T1 := A); eauto using safe_sig_of_exp. }
  assert (Step : red (exp_let v f) s (f v) s).
  { apply red_let; eauto using safe_store_well_formed, safe_typed_body. }
  destruct (Preserve _ _ _ _ _ _ _ DLet Store Step) as [Q [W [D' St']]].
  assert (Q = sempty) by (eapply safe_store_unchanged_signature; eauto).
  now subst Q.
Qed.

Lemma safe_record_preservation_implies_expression_preservation :
  (forall E R r s r' s' T,
    typing_record_comp E R r T -> typing_store E R s -> red_record_comp r s r' s' ->
    exists Q, wf_sig E (Q ++ R) /\ typing_record_comp E (Q ++ R) r' T /\
      typing_store E (Q ++ R) s') ->
  forall E R e s e' s' T,
    typing E R e T -> typing_store E R s -> red e s e' s' ->
    exists Q, wf_sig E (Q ++ R) /\ typing E (Q ++ R) e' T /\
      typing_store E (Q ++ R) s'.
Proof.
  intros Preserve E R e s e' s' T D St Step.
  fresh_atom a Fr (record_dom rec_empty).
  pose proof (safe_sig_of_exp _ _ _ _ D) as W.
  assert (DR : typing_record_comp E R (rec_exp a e rec_empty)
    (typ_int (typ_record a T) typ_top)).
  { constructor; auto. apply typing_record_empty; eauto using safe_sig_env. }
  assert (SR : red_record_comp (rec_exp a e rec_empty) s (rec_exp a e' rec_empty) s').
  { apply red_record_exp_1; [apply record_comp_empty|exact Step]. }
  destruct (Preserve _ _ _ _ _ _ _ DR St SR) as [Q [W' [IR St']]].
  exists Q; split; [exact W'|]. split; [|exact St'].
  inversion IR; subst; shape_eq; assumption.
Qed.

(* Safety theorems *)

(* The exported TermBinding signature leaves term substitution unspecified.
   A separate implementation matching that signature admits a Body whose
   fresh-variable instances are typed record references, but whose instance
   at the empty record contains an unbound index. The let beta rule therefore
   fails preservation in that implementation, including inside a field. *)
(*
Theorem preservation : forall E R e s e' s' T,
  typing E R e T ->
  typing_store E R s ->
  red e s e' s' ->
  exists R', wf_sig E (R' ++ R) /\
    typing E (R' ++ R) e' T /\
    typing_store E (R' ++ R) s'
with preservation_record : forall E R r s r' s' T,
  typing_record_comp E R r T ->
  typing_store E R s ->
  red_record_comp r s r' s' ->
  exists R', wf_sig E (R' ++ R) /\
    typing_record_comp E (R' ++ R) r' T /\
    typing_store E (R' ++ R) s'.
*)

Lemma safe_progress_mutual :
  (forall E R e T, typing E R e T -> E = empty -> forall s,
        typing_store empty R s -> value e \/ exists e' s', red e s e' s') /\
    (forall E R r T, typing_record_comp E R r T -> E = empty -> forall s,
        typing_store empty R s -> value_record_comp r \/ exists r' s', red_record_comp r s r' s').
Proof.
  apply safe_typing_mutind; intros; subst E;
    try match goal with St : typing_store empty ?R ?st |- _ =>
      pose proof (safe_store_well_formed _ _ _ St) as Store;
      repeat match goal with IH : empty = empty -> forall _, _ |- _ =>
        specialize (IH eq_refl st St)
      end
    end.
  - inversion b.
  - left. apply value_abs; auto. eapply safe_expr_of_exp.
    eapply typing_abs with (L := L); eauto.
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_app_1; eauto using safe_expr_of_exp].
    destruct H0 as [V2|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_app_2; eauto].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_arrow (nf T1) (nf T2)) eq_refl)
      as [A [f [-> [BD Ex]]]].
    right; do 2 eexists; eapply red_abs; eauto.
  - left. apply value_tabs. eapply safe_expr_of_exp.
    eapply typing_tabs with (L := L); eauto.
  - assert (WT : type T).
    { apply (safe_type_regular empty). exact (proj1 (safe_sub_regular _ _ _ s)). }
    destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_tapp; eauto].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_all (nf T1) (nf T2)) eq_refl)
      as [A [f [-> Ex]]].
    right; do 2 eexists; eapply red_tabs; eauto.
  - assumption.
  - assert (BD : body_e e2) by (eapply safe_typed_body; eauto).
    destruct H as [V1|[e' [s' Step]]]; right; do 2 eexists.
    + eapply red_let; eauto.
    + eapply red_let_1; eauto.
  - destruct H as [V1|[e' [s' Step]]]; right; do 2 eexists.
    + eapply red_box_ref; eauto.
    + eapply red_box_1; eauto.
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_unbox_1; exact Step].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_box false (nf T)) eq_refl)
      as [l [U [Bind [->|[Ne _]]]]]; [|discriminate].
    destruct (safe_store_get _ _ _ _ _ ltac:(eassumption) Bind) as [v [M [_ V]]].
    right; do 2 eexists; eapply red_unbox_ref; eauto.
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_set_box_1; eauto using safe_expr_of_exp].
    destruct H0 as [V2|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_set_box_2; eauto].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_box false (nf T)) eq_refl)
      as [l [U [Bind [->|[Ne _]]]]]; [|discriminate].
    destruct (safe_store_get _ _ _ _ _ ltac:(eassumption) Bind) as [v [M [_ V]]].
    right; do 2 eexists; eapply red_set_box_ref; eauto.
  - left; constructor.
  - destruct H as [V|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_seal_1; exact Step].
    destruct V; eauto 6 with safety.
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_unbox_1; exact Step].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_box true (nf T)) eq_refl)
      as [l [U [Bind [->|[_ ->]]]]];
      destruct (safe_store_get _ _ _ _ _ ltac:(eassumption) Bind) as [v [M [_ V]]];
      right; do 2 eexists; eauto using red_unbox_ref, red_unbox_sealed_ref.
  - destruct H as [V|[r' [s' Step]]]; [left; constructor; assumption|right; do 2 eexists; eapply red_record; exact Step].
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_record_read_1; exact Step].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_record false a (nf T)) eq_refl)
      as [r [l [U [Vr [K [Bind [->|[Ne _]]]]]]]]; [|discriminate].
    destruct (safe_store_get _ _ _ _ _ ltac:(eassumption) Bind) as [v [M [_ V]]].
    right; do 2 eexists; eapply red_record_read_ref; eauto.
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_record_read_1; exact Step].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_record true a (nf T)) eq_refl)
      as [r [l [U [Vr [K [Bind [->|[_ ->]]]]]]]];
      destruct (safe_store_get _ _ _ _ _ ltac:(eassumption) Bind) as [v [M [_ V]]];
      right; do 2 eexists; eauto using red_record_read_ref, red_sealed_record_read_ref.
  - destruct H as [V1|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_record_write_1; eauto using safe_expr_of_exp].
    destruct H0 as [V2|[e' [s' Step]]]; [|right; do 2 eexists; eapply red_record_write_2; eauto].
    destruct (safe_value_heads _ _ _ _ t V1 false (head_record false a (nf T)) eq_refl)
      as [r [l [U [Vr [K [Bind [->|[Ne _]]]]]]]]; [|discriminate].
    destruct (safe_store_get _ _ _ _ _ ltac:(eassumption) Bind) as [v [M [_ V]]].
    right; do 2 eexists; eapply red_record_write_ref; eauto.
  - left; constructor.
  - pose proof (safe_expr_of_record _ _ _ _ t) as Ex.
    destruct H0 as [V|[e' [s' Step]]]; right; do 2 eexists.
    + eapply red_record_exp_2; eauto.
    + eapply red_record_exp_1; eauto.
  - destruct H as [V|[r' [s' Step]]]; [left; constructor; assumption|right; do 2 eexists; eapply red_record_ref; exact Step].
Qed.

Theorem progress : forall e s R T,
  typing empty R e T ->
  typing_store empty R s ->
  value e \/ exists e' s', red e s e' s'
with progress_record_comp : forall r s R T,
  typing_record_comp empty R r T ->
  typing_store empty R s ->
  value_record_comp r \/ exists r' s', red_record_comp r s r' s'.
Proof.
  - intros. eapply (proj1 safe_progress_mutual); eauto.
  - intros. eapply (proj2 safe_progress_mutual); eauto.
Qed.
