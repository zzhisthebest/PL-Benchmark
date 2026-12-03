Require Import Definitions.Syntax Definitions.SubDenotation.

Example close_result_and_free_variable :
  cpsubst (CCons 7 (Bc true) CEmpty)
    (psubBV (FV 7) (PCons (ExpBinOp Eq (BV 0) (FV 7)) PEmpty)) =
  PCons (ExpBinOp Eq (Bc true) (Bc true)) PEmpty.
Proof. reflexivity. Qed.

Example let_shadows_refinement_binder :
  psubBV (FV 7)
    (PCons (ExpLet (BV 0) (ExpBinOp Eq (BV 0) (BV 1))) PEmpty) =
  PCons (ExpLet (FV 7) (ExpBinOp Eq (BV 0) (FV 7))) PEmpty.
Proof. reflexivity. Qed.

Example method_result_has_three_distinct_slots :
  let rt := TRefn TBool
    (PCons (ExpBinOp Eq (BV 0) (ExpBinOp And (BV 1) (BV 2))) PEmpty) in
  tsubBV_at 1 (FV 7) (tsubBV (FV 8) rt) =
  TRefn TBool
    (PCons (ExpBinOp Eq (BV 0) (ExpBinOp And (FV 8) (FV 7))) PEmpty).
Proof. reflexivity. Qed.

Print Assumptions close_result_and_free_variable.
Print Assumptions let_shadows_refinement_binder.
Print Assumptions method_result_has_three_distinct_slots.

(* Closing the context must leave the refinement's own result slot bound. *)
Example close_context_keep_result :
  ctsubst (CCons 41 (Bc false) (CCons 79 (Bc true) CEmpty))
    (TRefn TBool (PCons (ExpBinOp Eq (BV 0) (ExpBinOp And (FV 41) (FV 79))) PEmpty)) =
  TRefn TBool (PCons (ExpBinOp Eq (BV 0) (ExpBinOp And (Bc false) (Bc true))) PEmpty).
Proof. reflexivity. Qed.
Print Assumptions close_context_keep_result.

Require Import Definitions.Names RFJ.Utils RFJ.Lists.
From Stdlib Require Import List.

Example constructor_names_before_translation : forall C t,
  let own := (RefFDecl t 73 :: RefFDecl t 19 :: nil)%list in
  let inherited := (RefFDecl t 4 :: RefFDecl t 91 :: nil)%list in
  KDecl C (own ++ inherited) (refs inherited)
    (zipWith Assgnmt (map (ExpFieldAccess (BV 0)) (refs own)) (map FV (refs own))) =
  KDecl C (own ++ inherited) (4 :: 91 :: nil)%list
    (Assgnmt (ExpFieldAccess (BV 0) 73) (FV 73) ::
     Assgnmt (ExpFieldAccess (BV 0) 19) (FV 19) :: nil)%list.
Proof. reflexivity. Qed.

(* The class-table side condition alone does not exclude dangling indices.
   Any exclusion of them has to follow from the accompanying typing premise. *)
Example empty_support_is_not_method_scoping :
  fv (BV 2) = empty /\ ~ isLC_at 2 (BV 2).
Proof. split; [reflexivity | exact (PeanoNat.Nat.lt_irrefl 2)]. Qed.
Print Assumptions empty_support_is_not_method_scoping.

Require Import Definitions.FJTyping Definitions.Typing.
From Stdlib Require Import Lia PeanoNat.

Local Lemma recover_scope : forall e j y d k,
  d <= k -> j < k -> isLC_at d (open_at j y e) -> isLC_at k e.
Proof.
  fix IH 1. intros e j y d k Hd Hj. destruct e; cbn; try tauto.
  - destruct (Nat.eqb j i) eqn:E; cbn.
    + apply Nat.eqb_eq in E. lia.
    + lia.
  - apply IH; lia.
  - intros [H K]. split; [exact (IH _ j y d k Hd Hj H)|exact (IH _ j y d k Hd Hj K)].
  - apply IH; lia.
  - intros [H K]. split; [exact (IH _ j y d k Hd Hj H)|exact (IH _ j y d k Hd Hj K)].
  - induction l as [|a rest I]; cbn; [tauto|].
    intros [H K]. split; [exact (IH _ j y d k Hd Hj H)|exact (I K)].
  - intros [H K]. split; [exact (IH _ j y d k Hd Hj H)|].
    eapply IH; [| |exact K]; lia.
Qed.

Local Lemma pick_outside (xs : names) : exists n, ~ Elem n xs.
Proof.
  exists (S (fold_right Nat.max 0 xs)). unfold Elem.
  assert (B : forall a, In a xs -> a <= fold_right Nat.max 0 xs).
  { induction xs; cbn; intros a0 H; [contradiction|].
    destruct H as [->|H]; [apply Nat.le_max_l|].
    eapply Nat.le_trans; [apply IHxs; exact H|apply Nat.le_max_r]. }
  intro H. specialize (B _ H). lia.
Qed.

Local Lemma typed_scope : forall g e t, Hastype g e t -> isLC e.
Proof.
  intros g e t D. induction D; unfold isLC in *; cbn in *; try tauto.
  - clear -H1. induction H1; cbn; tauto.
  - split; [assumption|].
    destruct (pick_outside nms) as [y Hy].
    eapply (recover_scope e 0 y 0 1); try lia.
    auto.
Qed.

Example original_method_typing_controls_both_slots : forall g e t receiver arg,
  Hastype g (open_at 1 receiver (open_at 0 arg e)) t -> isLC_at 2 e.
Proof.
  intros g e t receiver arg D.
  apply (recover_scope e 0 arg 2 2); try lia.
  apply (recover_scope _ 1 receiver 0 2); try lia.
  exact (typed_scope _ _ _ D).
Qed.

Local Lemma fj_scope : forall g e b, HasFJtype g e b -> isLC e.
Proof.
  fix IH 4. intros g e b D. destruct D; cbn; try exact I;
    try solve [eapply IH; eassumption | split; eapply IH; eassumption].
  - clear -IH H2. induction H2; cbn; [exact I|].
    split; [eapply IH; eassumption | assumption].
  - split; [eapply IH; eassumption|].
    destruct (pick_outside nms) as [y Hy].
    apply (recover_scope e 0 y 0 1); try lia.
    eapply IH. eauto.
Qed.

Local Lemma predicates_scope : forall g ps, PIsBool g ps -> isLCP_at 0 ps.
Proof. intros g ps D. induction D; cbn; [exact I|split; [eapply fj_scope; eassumption|assumption]]. Qed.

Local Lemma recover_pred_scope : forall ps j y d k,
  d <= k -> j < k -> isLCP_at d (openP_at j y ps) -> isLCP_at k ps.
Proof. induction ps; cbn; intros; [exact I|].
  destruct H1 as [Hterm Htail]. split.
  - exact (recover_scope _ _ _ _ _ H H0 Hterm).
  - exact (IHps _ _ _ _ H H0 Htail).
Qed.

Local Lemma wf_scope : forall g t, WFtype g t -> isLCT_at 0 t.
Proof.
  intros g t D. destruct D; cbn; [exact I|].
  destruct (pick_outside nms) as [y Hy].
  apply (recover_pred_scope ps 0 y 0 1); try lia.
  eapply predicates_scope. eauto.
Qed.

Local Lemma recover_type_scope : forall t j y d k,
  d <= k -> j < k -> isLCT_at d (openT_at j y t) -> isLCT_at k t.
Proof. intros [b ps] j y d k Hd Hj. cbn.
  apply recover_pred_scope; lia. Qed.

Example original_field_scope : forall c t,
  wf_under c t -> isLCT_at 1 t.
Proof. intros c t H. apply (recover_type_scope t 0 0 0 1); try lia.
  exact (wf_scope _ _ (H 0)). Qed.

Example original_result_scope : forall c a t,
  wf_under2 c a t -> isLCT_at 2 t.
Proof. intros c a t H. apply (recover_type_scope t 0 1 2 2); try lia.
  apply (recover_type_scope _ 1 0 0 2); try lia.
  apply (wf_scope _ _ (H 0 1 ltac:(lia))). Qed.
