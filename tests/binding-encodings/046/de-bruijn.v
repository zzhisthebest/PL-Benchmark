Require Import Definitions.Semantics.
Require Import Definitions.Names Definitions.SubDenotation.
Require Import Definitions.FJTyping Definitions.Typing.
Require Import Definitions.CTSanity.
From Stdlib Require Import List.

(* Nonconsecutive labels, with one inherited label numerically smaller than
   both own labels. Constructor arguments follow declarations, not label order. *)
Example ctor_arguments_are_positions : forall C t,
  let own := (RefFDecl t 73 :: RefFDecl t 19 :: nil)%list in
  let inherited := (RefFDecl t 4 :: RefFDecl t 91 :: nil)%list in
  constructor_form C own inherited =
    KDecl C (own ++ inherited) (3 :: 4 :: nil)%list
      (Assgnmt (ExpFieldAccess (Var 0) 73) (Var 1) ::
       Assgnmt (ExpFieldAccess (Var 0) 19) (Var 2) :: nil)%list.
Proof. reflexivity. Qed.

(* Closing the context must leave the refinement's own result slot bound. *)
Example close_context_keep_result :
  ctsubst (CCons (Bc false) (CCons (Bc true) CEmpty))
    (TRefn TBool (PCons (ExpBinOp Eq (Var 0) (ExpBinOp And (Var 1) (Var 2))) PEmpty)) =
  TRefn TBool (PCons (ExpBinOp Eq (Var 0) (ExpBinOp And (Bc false) (Bc true))) PEmpty).
Proof. reflexivity. Qed.
Print Assumptions close_context_keep_result.

Example let_body_reads_outer_bool :
  HasFJtype (FCons TBool FEmpty) (ExpLet (Ic BinNums.Z0) (Var 1)) TBool.
Proof. eapply FTLet; [apply FTIC | apply FTVar; reflexivity]. Qed.

Example let_does_not_confuse_its_int_with_outer_bool :
  lookup_fj 0 (FCons TInt (FCons TBool FEmpty)) = Some TInt /\
  lookup_fj 1 (FCons TInt (FCons TBool FEmpty)) = Some TBool.
Proof. split; reflexivity. Qed.

Example outer_var_refinement :
  let g := Cons (TRefn TInt PEmpty) (Cons (TRefn TBool PEmpty) Empty) in
  Hastype g (Var 1) (TRefn TBool (PCons (ExpBinOp Eq (Var 2) (Var 0)) PEmpty)).
Proof.
  intro g. apply (TVar g 1 (TRefn TBool PEmpty)); [reflexivity | apply WFBase].
Qed.

Example open_result_under_let :
  pinst (one (Var 3))
    (PCons (ExpLet (Var 0) (ExpBinOp Eq (Var 0) (Var 1))) PEmpty) =
  PCons (ExpLet (Var 3) (ExpBinOp Eq (Var 0) (Var 4))) PEmpty.
Proof. reflexivity. Qed.

Example open_let_execution :
  Step (ExpLet (Bc true) (ExpBinOp And (Var 0) (Var 1)))
       (ExpBinOp And (Bc true) (Var 0)).
Proof. apply ELetV. exact I. Qed.

Example method_execution : forall c m,
  m_body m c (ExpLet (Var 0) (ExpBinOp Eq (Var 2) (Var 0))) ->
  Step (ExpMethodInvoc (ExpNew c nil) m (Bc false))
       (ExpLet (Bc false) (ExpBinOp Eq (ExpNew c nil) (Var 0))).
Proof. intros c m H. exact (Refc_Invok3 c _ m (Bc false) nil H I I). Qed.

Example dependent_lookup_moves_only_context_slots :
  let t := TRefn TBool (PCons (ExpBinOp Eq (Var 0) (Var 1)) PEmpty) in
  lookup_type 1 (Cons (TRefn TInt PEmpty) (Cons t (Cons (TRefn TBool PEmpty) Empty))) =
  Some (TRefn TBool (PCons (ExpBinOp Eq (Var 0) (Var 3)) PEmpty)).
Proof. reflexivity. Qed.

Example predicate_closes_to_true :
  let th := CCons (Bc false) (CCons (Bc true) CEmpty) in
  DenotesEnv (Cons (TRefn TBool PEmpty) (Cons (TRefn TBool PEmpty) Empty)) th /\
  PEvalsTrue (cpsubst th (PCons (ExpLet (Var 0) (Var 2)) PEmpty)).
Proof.
  cbn. split.
  - apply DExt; [apply DExt; [apply DEmp|]|]; apply DenotesBool; constructor.
  - apply PECons; [|constructor]. eapply AddStep; [apply ELetV; exact I|apply Refl].
Qed.

(* Result, argument, receiver, then the surrounding open context. *)
Example method_result_slots :
  tinst (method_slots (Var 3) (Var 5))
    (TRefn TBool (PCons (ExpBinOp Eq (Var 0)
      (ExpBinOp And (Var 1) (ExpBinOp Or (Var 2) (Var 3)))) PEmpty)) =
  TRefn TBool (PCons (ExpBinOp Eq (Var 0)
      (ExpBinOp And (Var 6) (ExpBinOp Or (Var 4) (Var 1)))) PEmpty).
Proof. reflexivity. Qed.
