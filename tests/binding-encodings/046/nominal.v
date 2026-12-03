Require Import Definitions.Syntax Definitions.Names Definitions.Semantics
  Definitions.SubDenotation Definitions.FJTyping Definitions.Typing Definitions.CTSanity.
From Stdlib Require Import List PeanoNat ZArith.
Local Open Scope list_scope.

Definition nested : expr := ExpLet (Bc true) 8
  (ExpLet (FV 8) 8 (ExpBinOp Eq (FV 8) (formalVar first))).
Example let_value_steps :
 Step nested (ExpLet (Bc true) 19 (ExpBinOp Eq (FV 19) (formalVar second))).
Proof. eapply ERepresent; [reflexivity| unfold nested; apply ELetV; exact I |reflexivity]. Qed.
Example alpha_cannot_capture_free :
 ~ alphaE (ExpLet (Bc true) 0 (FV 1)) (ExpLet (Bc true) 1 (FV 1)).
Proof. discriminate. Qed.
Example alpha_cannot_change_dangling :
 ~ alphaE (ExpLet (Bc true) 0 (formalVar first)) (ExpLet (Bc true) 1 (FV 1)).
Proof. discriminate. Qed.

Definition call_body := ExpBinOp Eq (formalVar second) (formalVar first).
Example call_checks_each_operand C m :
 m_body m C call_body ->
 Step (ExpMethodInvoc (ExpNew C nil) m (Ic 3)) (ExpBinOp Eq (ExpNew C nil) (Ic 3)).
Proof. intros H. eapply Refc_Invok3 with (e:=call_body); [exact H|exact I|exact I]. Qed.

Example let_with_open_environment :
 HasFJtype (FCons 7 TBool FEmpty)
   (ExpLet (FV 7) 7 (FV 7)) TBool.
Proof. eapply FTLet with (b:=TBool) (nms:=nil).
 - apply FTVar. cbn. auto.
 - intros y _. apply FTVar. cbn. auto.
Qed.
Example distinct_refinement_names :
 Hastype Empty (Bc true) (TRefn TBool 54 (PCons (ExpBinOp Eq (Bc true) (FV 54)) PEmpty)).
Proof. eapply TRepresent with (e':=Bc true) (t':=tybc true); [reflexivity|reflexivity|apply TBC]. Qed.
Example result_entailment_instance :
 LEntails Empty (instantiate_result 54 (Bc true) (PCons (ExpBinOp Eq (Bc true) (FV 54)) PEmpty)).
Proof.
 intros th D; inversion D; subst; cbn; constructor; [|constructor].
 eapply AddStep; [apply (EBinOp3 _ _ _ (isCpt_Eq (Bc true) (Bc true) I I)); exact I|apply Refl].
Qed.
Example constructor_identifiers_are_not_local_names :
 fv (ExpLet (Bc true) 7
       (ExpMethodInvoc (ExpFieldAccess (FV 7) 7) 7 (ExpNew 7 (FV 19::nil)))) = singleton 19.
Proof. reflexivity. Qed.
Example refinement_exposes_the_outer_argument_not_the_result :
 alphaT
  (argument_type (Ic 3) (TRefn TBool 1 (PCons (ExpBinOp Eq (FV 1) (formalVar first)) PEmpty)))
  (TRefn TBool 2 (PCons (ExpBinOp Eq (FV 2) (Ic 3)) PEmpty)).
Proof. reflexivity. Qed.
Print Assumptions alpha_cannot_capture_free.
Print Assumptions alpha_cannot_change_dangling.
Print Assumptions refinement_exposes_the_outer_argument_not_the_result.

(* Alpha changes a representative, never creates a computational transition. *)
Lemma bool_not_a_step e d (H:Step e d) : forall b, ~ alphaE e (Bc b).
Proof. induction H; intros bit A; try discriminate.
 apply (IHStep bit); unfold alphaE in *; congruence.
Qed.
Example no_boolean_transition d : ~ Step (Bc true) d.
Proof. intros S; apply (bool_not_a_step _ _ S true); reflexivity. Qed.

(* The input range is not restricted to syntactically closed predicates. *)
Example receiver_in_open_predicate :
 let p:=PCons (ExpBinOp Eq (formalVar first) (formalVar second)) PEmpty in
 match refine TBool p with TRefn _ x ps=>
  alphaP (instantiate_result x (Bc true) ps)
         (PCons (ExpBinOp Eq (Bc true) (formalVar second)) PEmpty) end.
Proof. reflexivity. Qed.
Example self_does_not_capture_a_free_name :
 alphaT (self (TRefn TBool 9 PEmpty) (FV 9))
        (TRefn TBool 11 (PCons (ExpBinOp Eq (FV 9) (FV 11)) PEmpty)).
Proof. reflexivity. Qed.
Print Assumptions receiver_in_open_predicate.
Print Assumptions self_does_not_capture_a_free_name.

(* Closing the context must leave the refinement's own result slot bound. *)
Example close_context_keep_result :
  alphaT
    (ctsubst (CCons 41 (Bc false) (CCons 79 (Bc true) CEmpty))
      (TRefn TBool 17 (PCons (ExpBinOp Eq (FV 17) (ExpBinOp And (FV 41) (FV 79))) PEmpty)))
    (TRefn TBool 17 (PCons (ExpBinOp Eq (FV 17) (ExpBinOp And (Bc false) (Bc true))) PEmpty)).
Proof. reflexivity. Qed.
Print Assumptions close_context_keep_result.
