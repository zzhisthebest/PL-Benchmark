From CBPV Require Import Task StrongReduction SyntacticTyping.
From Stdlib Require Import List.
Import ListNotations.

Example reduce_under_lambda :
 sstep (lambda 0 (caseP (pair (var_value 0) u) 1 2 (ret (var_value 1))))
       (lambda 0 (ret (var_value 0))).
Proof. apply sstepLambda,sstepPrimitive,pstepCaseP. reflexivity. Qed.

Example parallel_not_sequential :
 alphaC (pair_sub 1 2 (var_value 2) (inj true u)
          (ret (pair (var_value 1) (var_value 2))))
        (ret (pair (var_value 2) (inj true u))).
Proof. vm_compute; intuition. Qed.

Example nearest_of_two_shadowing :
 alphaC (pair_sub 3 3 u (inj false u) (ret (var_value 3))) (ret (inj false u)).
Proof. vm_compute; intuition. Qed.

Definition insert_argument :=
 one_sub 1 (var_value 2) (lambda 2 (ret (pair (var_value 1) (var_value 2)))).
Example free_argument_stays_free :
 alphaC insert_argument (lambda 9 (ret (pair (var_value 2) (var_value 9)))).
Proof. split; reflexivity. Qed.
Example capturing_answer_rejected :
 ~ alphaC insert_argument (lambda 2 (ret (pair (var_value 2) (var_value 2)))).
Proof. intros [H _]. exact H. Qed.

Example independent_sum_arms :
 pstep (caseS (inj false u) 5 (ret (var_value 5)) 6 (ret (var_value 5)))
       (ret (var_value 5)).
Proof. apply pstepCaseS; reflexivity. Qed.

Example pair_context_order :
 computation_typing [] (caseP (pair u (thunk cu)) 4 5 (ret (var_value 5))) (F (U cone)).
Proof. eapply typeCaseP; [apply typePair; [apply typeUnit | apply typeThunk,typeCone] |
 apply typeRet,typeVar; reflexivity]. Qed.

Definition external_before : computation_in [42] :=
 exist _ (caseP (pair u u) 5 6 (ret (var_value 42))) eq_refl.
Definition external_after : computation_in [42] := exist _ (ret (var_value 42)) eq_refl.
Example external_survives : scoped_step external_before external_after.
Proof. apply sstepPrimitive,pstepCaseP; reflexivity. Qed.
Example foreign_name_rejected : scoped_comp [42] (ret (var_value 43)) = false.
Proof. reflexivity. Qed.

(* Alpha-equivalence can change the spelling of a step, not create one. *)
Definition quietV v := match v with var_value _ | u => true | _ => false end.
Fixpoint quietC c := match c with
 | cu => true | lambda _ d => quietC d | ret v => quietV v | _ => false end.
Lemma same_quietV v l r w : same_value l r v w -> quietV v = quietV w.
Proof. destruct v,w; cbn; intuition. Qed.
Lemma same_quietC c : forall l r d, same_comp l r c d -> quietC c = quietC d.
Proof. induction c; intros l r d E; destruct d; cbn in *; try contradiction;
 try reflexivity; eauto using same_quietV. Qed.
Scheme stepI := Induction for sstep Sort Prop
with valueStepI := Induction for sstep_value Sort Prop.
Combined Scheme bothSteps from stepI,valueStepI.
Lemma no_quiet_step :
 (forall c d, sstep c d -> quietC c = false) /\
 (forall v w, sstep_value v w -> quietV v = false).
Proof. apply bothSteps; intros; cbn; try reflexivity; try assumption.
 - match goal with H : pstep _ _ |- _ => destruct H; reflexivity end.
 - etransitivity; [eapply same_quietC; eassumption | assumption].
 - etransitivity; [eapply same_quietV; eassumption | assumption].
Qed.
Example alpha_alone_not_a_reduction :
 ~ sstep (lambda 1 (ret (var_value 1))) (lambda 2 (ret (var_value 2))).
Proof. intro H. discriminate (proj1 no_quiet_step _ _ H). Qed.
Print Assumptions alpha_alone_not_a_reduction.
Print Assumptions pair_context_order.
Print Assumptions external_survives.

Example exchange_binders_and_free_names :
 perm_comp (exchange 1 2) (lambda 1 (ret (pair (var_value 1) (var_value 2)))) =
 lambda 2 (ret (pair (var_value 2) (var_value 1))).
Proof. reflexivity. Qed.
Example global_exchange_is_not_alpha :
 ~ alphaC (lambda 1 (ret (pair (var_value 1) (var_value 2))))
          (lambda 2 (ret (pair (var_value 2) (var_value 1)))).
Proof. intros [_ E]; discriminate E. Qed.
Print Assumptions global_exchange_is_not_alpha.
