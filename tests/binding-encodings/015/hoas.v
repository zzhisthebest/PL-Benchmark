From CBPV Require Import SyntacticTyping StrongReduction.
Definition left_part n : fn2 n := fun m s x y => ret x.
Definition right_part n : fn2 n := fun m s x y => ret y.
Definition from_outside : fn2 1 := fun m s x y=>ret (s None).
Example left_applies n : Body2 (left_part n).
Proof. apply generic_body2; intros; unfold left_part,first2; rewrite subst_ret,subst_var_value; reflexivity. Qed.
Example right_applies n : Body2 (right_part n).
Proof. apply generic_body2; intros; unfold right_part,second2; rewrite subst_ret,subst_var_value; reflexivity. Qed.
Example outside_survives : Body2 from_outside.
Proof. apply generic_body2; intros; unfold from_outside,outer2; rewrite subst_ret,subst_var_value; reflexivity. Qed.

Definition source_lambda : fn1 0 := fun m _ x=>caseP (pair x u) (bind2 (left_part m)).
Definition result_lambda : fn1 0 := fun m _ x=>ret x.
Example reduce_inside_lambda :
 sstep (lambda (bind1 source_lambda)) (lambda (bind1 result_lambda)).
Proof.
 apply sstepLambda; rewrite !fresh1_bind. unfold source_lambda,result_lambda.
 apply sstepPrimitive,pstepCaseP. rewrite run_bind2 by apply left_applies; reflexivity.
Qed.
Example type_second_field :
 computation_typing (fun x:fin 0 => match x with end)
   (caseP (pair u (thunk cu)) (bind2 (right_part 0))) (F (U cone)).
Proof.
 eapply typeCaseP; [apply typePair; [apply typeUnit|apply typeThunk,typeCone]|].
 rewrite fresh2_bind; unfold right_part,second2; apply typeRet.
 match goal with |- value_typing ?gamma _ _ => exact (@typeVar 2 gamma None) end.
Qed.
Example open_pair_step :
 sstep (caseP (pair u u) (bind2 from_outside)) (@ret 1 (@var_value 1 None)).
Proof.
 apply sstepPrimitive,pstepCaseP; rewrite run_bind2 by apply outside_survives; reflexivity.
Qed.

(* This function inspects its value argument. Its behavior on the generic
   variable does not predict its behavior on unit, so it is not a syntax body. *)
Definition exotic : fn1 0 := fun m _ x => match view_value x with
 | v_var_value _ => cu | _ => ret u end.
Example reject_exotic : ~ Body1 exotic.
Proof.
 intro B. pose proof (proj1 (@generic_body1 0 exotic) B 0 (same_env 0) u) as H.
 unfold exotic,first1 in H; rewrite view_u,view_var_value,subst_cu in H.
 apply (f_equal view_comp) in H; rewrite view_ret,view_cu in H; discriminate.
Qed.
Print Assumptions reduce_inside_lambda.
Print Assumptions type_second_field.
Print Assumptions open_pair_step.
Print Assumptions reject_exotic.
