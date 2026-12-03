Require Import NominalAlpha.
From Stdlib Require Import List.
Import ListNotations.

Example weakened_outer_names :
  nominal_alpha (fn nat_type 1 (fn nat_type 1 (explicit (var 1) weaken)))
           (fn nat_type 4 (fn nat_type 5 (explicit (var 4) weaken))).
Proof. unfold nominal_alpha; cbv; intuition congruence. Qed.
Example shadowing_is_not_alpha :
  ~ nominal_alpha (fn nat_type 1 (fn nat_type 1 (var 1)))
             (fn nat_type 4 (fn nat_type 5 (var 4))).
Proof. unfold nominal_alpha; cbv; intuition congruence. Qed.
Example extension_names_bind_subject_only :
  nominal_alpha (explicit (var 1) (extend identity 1 (var 7)))
           (explicit (var 2) (extend identity 2 (var 7))).
Proof. unfold nominal_alpha; cbv; intuition congruence. Qed.
Example renamed_image_is_not_alpha :
  ~ nominal_alpha (explicit (var 1) (extend identity 1 (var 1)))
             (explicit (var 2) (extend identity 2 (var 2))).
Proof. unfold nominal_alpha; cbv; intuition congruence. Qed.

Require Import NominalSurface.
From Stdlib Require Import List.
Import ListNotations.

Example shadowing : lookup_name 8 [(8,2);(8,1)] = Some 2.
Proof. reflexivity. Qed.
Example weakening_exposes_outer : lookup_name 8 (tl [(8,2);(8,1)]) = Some 1.
Proof. reflexivity. Qed.
Example composed_subject :
  subject_scope [8;7] (compose (extend identity 3 (var 7)) weaken) = [3;7].
Proof. reflexivity. Qed.
Example image_outside_new_binder :
  ~ scoped [] (explicit (var 4) (extend identity 4 (var 4))).
Proof. simpl; tauto. Qed.
Example natrec_two_distinct_step_binders :
  scoped [] (natrec 1 (var 1) zero 2 3 (NominalSurface.app (var 2) (var 3)) zero).
Proof. simpl; intuition congruence. Qed.
Example equality_motive_has_three_binders :
  scoped [] (eqrec nat_type 2 3 4 (eq_ty (var 4) (var 2) (var 3))
    5 (var 5) zero zero (refl_tm nat_type zero)).
Proof. simpl; intuition congruence. Qed.
Example equality_branch_does_not_see_motive_names :
  ~ scoped [] (eqrec nat_type 2 3 4 (var 4) 5 (var 2) zero zero zero).
Proof. simpl; intuition congruence. Qed.

Require Import NominalEvaluation.
From Stdlib Require Import List.
Import ListNotations.

Example two_closures_keep_outer :
  eval_exp (NominalSurface.app (NominalSurface.app (fn nat_type 1 (fn nat_type 2 (var 1))) zero)
                             (succ zero)) [] d_zero.
Proof. eapply ee_app; [eapply ee_app; [apply ee_fn|apply ee_zero|apply ea_fn, ee_fn]|
  apply ee_succ, ee_zero|apply ea_fn, ee_var; reflexivity]. Qed.

Example explicit_weakening_restores_shadow :
  eval_exp (explicit (var 4) (compose weaken (extend identity 4 (succ zero))))
    [(4,d_zero)] d_zero.
Proof. eapply ee_sub; [eapply es_comp; [apply es_ext; [apply es_id|apply ee_succ, ee_zero]|apply es_wk]|
  apply ee_var; reflexivity]. Qed.

Example natrec_induction_result_not_pred :
  eval_exp (natrec 9 nat_type (succ zero) 3 4 (var 4) (succ zero)) [] (d_succ d_zero).
Proof. eapply ee_natrec; [apply ee_succ, ee_zero|eapply en_succ;
  [apply en_zero, ee_succ, ee_zero|apply ee_var; reflexivity]]. Qed.

Require Import NominalReadback.
From Stdlib Require Import List PeanoNat.
Import ListNotations.

Definition identity_nf := nf_fn nf_nat 1 (nf_neut (ne_var 1)).

Example renamed_identity x :
  nbe [] (fn nat_type x (var x)) (pi nat_type 9 nat_type) identity_nf.
Proof.
  eapply nbe_run; [apply ie_nil | apply ee_pi, ee_nat | apply ee_fn | ].
  unfold identity_nf. eapply rn_fn; [apply rt_nat | | apply ee_nat | ].
  - apply ea_fn, ee_var. simpl. now rewrite Nat.eqb_refl.
  - apply rn_nat_neut. exact (re_var (under []) 0).
Qed.

Example free_name_not_rebound :
  nbe [(1,nat_type)] (fn nat_type 9 (var 1)) (pi nat_type 4 nat_type)
     (nf_fn nf_nat 2 (nf_neut (ne_var 1))).
Proof.
  eapply nbe_run; [apply ie_cons; [simpl; tauto | apply ie_nil | apply ee_nat] |
    apply ee_pi, ee_nat | apply ee_fn | ].
  eapply rn_fn; [apply rt_nat | apply ea_fn, ee_var; reflexivity | apply ee_nat | ].
  apply rn_nat_neut. exact (re_var (under [1]) 0).
Qed.

Require Import NominalContext.
From Stdlib Require Import List Lia.
Import ListNotations.

Example outer_dependent_type :
  ctx_lookup 3 (explicit (explicit (var 8) weaken) weaken)
    [(5,nat_type);(3,var 8);(8,typ 0)].
Proof. apply lookup_there; [lia|apply lookup_here]. Qed.
Example nearest_shadow :
  ctx_lookup 3 (explicit nat_type weaken) [(3,nat_type);(3,typ 0)].
Proof. apply lookup_here. Qed.
Example cannot_look_through_shadow :
  ~ ctx_lookup 3 (explicit (explicit (typ 0) weaken) weaken) [(3,nat_type);(3,typ 0)].
Proof. intro deriv; inversion deriv; congruence. Qed.

Require Import NominalSystem.
From Stdlib Require Import List.
Import ListNotations.

Example constant_beta :
  wf_exp_eq [] (inst nat_type 4 zero)
    (NominalSurface.app (fn nat_type 4 zero) zero) (inst zero 4 zero).
Proof.
  assert (C : wf_ctx [(4,nat_type)]).
  { eapply wc_cons; [unfold new, names; simpl; tauto|apply wc_nil|apply wt_nat, wc_nil]. }
  eapply we_beta; [unfold new, names; simpl; tauto|apply wt_nat, wc_nil|apply wt_nat; exact C|
                   apply wt_zero; exact C|apply wt_zero, wc_nil].
Qed.

Example weakening_discards_bound_image :
  wf_sub_eq [] [] (compose weaken (extend identity 4 zero)) identity.
Proof.
  eapply wse_drop with (A:=nat_type); [unfold new, names; simpl; tauto|apply ws_id,wc_nil|
    apply wt_nat,wc_nil|].
  eapply wt_subtyp with (A:=nat_type) (i:=0); [apply wt_zero,wc_nil| |].
  - eapply wt_subtyp with (A:=explicit (typ 0) identity) (i:=1);
      [apply wt_sub with (D:=[]); [apply ws_id,wc_nil|apply wt_nat,wc_nil] |
       apply wt_univ,wc_nil | ].
    eapply wst_eq; [apply wt_univ,wc_nil|apply we_typ_sub with (D:=[]),ws_id,wc_nil].
  - eapply wst_eq with (i:=0).
    + eapply wt_subtyp with (A:=explicit (typ 0) identity) (i:=1);
        [apply wt_sub with (D:=[]); [apply ws_id,wc_nil|apply wt_nat,wc_nil] |
         apply wt_univ,wc_nil | ].
      eapply wst_eq; [apply wt_univ,wc_nil|apply we_typ_sub with (D:=[]),ws_id,wc_nil].
    + apply we_sym, we_nat_sub with (D:=[]), ws_id, wc_nil.
Qed.

Require Import NominalReadback NominalSystem.
From Stdlib Require Import List.
Import ListNotations.

Example common_nf_with_explicit_substitution :
  let M := explicit (succ zero) identity in
  let M' := succ zero in
  wf_exp_eq [] nat_type M M' /\
  exists W, nbe [] M nat_type W /\ nbe [] M' nat_type W.
Proof.
  simpl. split.
  - apply we_id, wt_succ, wt_zero, wc_nil.
  - exists (nf_succ nf_zero). split.
    + eapply nbe_run; [apply ie_nil|apply ee_nat|
      eapply ee_sub; [apply es_id|apply ee_succ, ee_zero]|apply rn_succ, rn_zero].
    + eapply nbe_run; [apply ie_nil|apply ee_nat|apply ee_succ, ee_zero|apply rn_succ, rn_zero].
Qed.
Print Assumptions common_nf_with_explicit_substitution.

Example swap_moves_both_endpoints : act [(3,8)] 3 = 8 /\ act [(3,8)] 8 = 3.
Proof. split; reflexivity. Qed.
Example fresh_open_cannot_identify_free_with_bound :
  ~ nominal_alpha (fn nat_type 1 (var 9)) (fn nat_type 9 (var 9)).
Proof. unfold nominal_alpha; cbv; intuition congruence. Qed.

(* Match the official reflexivity constructor, including formation of A. *)
Example refl_rule_keeps_type_formation : forall G A M i,
  wf_exp G (typ i) A -> wf_exp G A M -> wf_exp G (eq_ty A M M) (refl_tm A M).
Proof. exact wt_refl. Qed.
Print Assumptions refl_rule_keeps_type_formation.

(* The neutral motive receives the left endpoint, right endpoint and
   equality witness in distinct slots. Its two endpoints must not swap. *)
Definition independent_motive := eq_ty nat_type (var 11) (var 12).
Example eqrec_separates_endpoints :
  eval_eqrec d_nat 11 12 13 independent_motive 14 zero d_zero (d_succ d_zero)
    (d_neut d_nat (d_var 0)) []
    (d_neut (d_eq d_nat d_zero (d_succ d_zero))
      (d_eqrec [] d_nat 11 12 13 independent_motive 14 zero d_zero (d_succ d_zero) (d_var 0))).
Proof.
  apply eqr_neut. apply ee_eq.
  - apply ee_nat.
  - apply ee_var. reflexivity.
  - apply ee_var. reflexivity.
Qed.
Print Assumptions eqrec_separates_endpoints.
