Require Import Definitions.Syntax Definitions.Names Definitions.Semantics
  Definitions.SubDenotation Definitions.FJTyping Definitions.Typing Definitions.CTSanity.
From Stdlib Require Import List PeanoNat ZArith.

Check RFJ.RFJ.Definitions.Syntax.this.
Check RFJ.RFJ.Definitions.Syntax.v.

(* Use only the public HOAS API. The callbacks receive programs, not names. *)
Ltac compute_binding :=
 unfold applyE,applyE2,applyP,applyT,applyT2;
 repeat first [progress rewrite run_E |progress rewrite run_E2 |progress rewrite run_P |
   progress rewrite run_T |progress rewrite run_T2 |progress rewrite quote_E |
   progress rewrite quote_E2 |progress rewrite quote_P |progress rewrite quote_T |
   progress rewrite quote_T2 |progress rewrite embed_map |
   progress rewrite inspect_asBodyP |progress rewrite inspect_asBodyE |
   progress rewrite map_TRefn |progress rewrite map_PCons |progress rewrite map_PEmpty |
   progress rewrite map_ExpBinOp |progress rewrite map_ExpFieldAccess |
   progress rewrite map_ExpNew |progress rewrite map_ExpLet |progress rewrite map_Bc |
   progress rewrite map_Ic |progress rewrite map_FV |progress rewrite map_BV |
   progress unfold protectName | progress unfold decodeName |
   progress cbn [fillSlot keepSlot decodeName protectName Nat.add Nat.eqb Nat.ltb Nat.leb Nat.sub List.map]].

Definition id_body := bindE (fun _ x=>x).
Example let_bool : Step (ExpLet (Bc true) id_body) (Bc true).
Proof. replace (Bc true) with (applyE id_body (Bc true)) at 2.
 - apply ELetV. apply value_Bc; exact I.
 - unfold id_body. compute_binding; reflexivity.
Qed.

Example open_environment :
 HasFJtype (FCons 7 TBool FEmpty) (ExpLet (FV 7) id_body) TBool.
Proof. eapply FTLet with (b:=TBool) (nms:=nil).
 - apply FTVar; cbn; auto.
 - intros y _. unfold id_body; compute_binding. apply FTVar; cbn; auto.
Qed.

Definition compare_body := bindE2 (fun _ arg receiver=>ExpBinOp Eq receiver arg).
Example method_receives_arguments_in_order C m :
 m_body m C compare_body ->
 Step (ExpMethodInvoc (ExpNew C nil) m (Ic 3)) (ExpBinOp Eq (ExpNew C nil) (Ic 3)).
Proof.
 intro Has. assert (ValueObject : isValue (ExpNew C nil)) by (apply value_ExpNew; constructor).
 assert (ValueArg : isValue (Ic 3)) by (apply value_Ic; exact I).
 pose proof (Refc_Invok3 C compare_body m (Ic 3) nil Has ValueArg ValueObject) as S.
 assert (Eqn : applyE2 compare_body (Ic 3) (ExpNew C nil) =
   ExpBinOp Eq (ExpNew C nil) (Ic 3)) by (unfold compare_body; compute_binding; reflexivity).
 rewrite Eqn in S. exact S.
Qed.

Example dangling_slot_in_argument_is_still_visited :
 applyE2 compare_body (BV 1) (Ic 3) = ExpBinOp Eq (Ic 3) (Ic 3).
Proof. unfold compare_body; compute_binding; reflexivity. Qed.

Example result_slot_not_receiver :
 applyP (bindP (fun env result=>PCons (ExpBinOp Eq result (env 9)) PEmpty)) (Bc true) =
 PCons (ExpBinOp Eq (Bc true) (FV 9)) PEmpty.
Proof. compute_binding; reflexivity. Qed.
Print Assumptions let_bool.
Print Assumptions open_environment.
Print Assumptions method_receives_arguments_in_order.
Print Assumptions dangling_slot_in_argument_is_still_visited.
Print Assumptions result_slot_not_receiver.

(* Closing the context must leave the refinement's own result slot bound. *)
Example close_context_keep_result :
  ctsubst (CCons 41 (Bc false) (CCons 79 (Bc true) CEmpty))
    (TRefn TBool (asBodyP (PCons (ExpBinOp Eq (BV 0) (ExpBinOp And (FV 41) (FV 79))) PEmpty))) =
  TRefn TBool (asBodyP (PCons (ExpBinOp Eq (BV 0) (ExpBinOp And (Bc false) (Bc true))) PEmpty)).
Proof.
  cbn [ctsubst]. repeat (rewrite free_subst_T; compute_binding). reflexivity.
Qed.
Print Assumptions close_context_keep_result.
