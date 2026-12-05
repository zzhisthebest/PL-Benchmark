From oadt Require Import lang_oadt.base lang_oadt.syntax lang_oadt.semantics lang_oadt.typing.
Require Import Task.
From Stdlib Require Import Strings.String Lia.
Fail Check Syntax.raw.
Fail Check Syntax.at_depth.
Fail Check (EBVar 0 : binder).

Local Open Scope string_scope.
Example nested_constant_body_ignores_outer_argument :
  run (abstract_atom "a" (ELet EUnitV (abstract_atom "b" (ELit false)))) (EBoxedLit true) =
    ELet EUnitV (abstract_atom "b" (ELit false)).
Proof.
  rewrite open_template_ELet, open_template_EUnitV, under_abstract.
  - now rewrite open_template_ELit.
  - discriminate.
  - rewrite scoped_view, view_ELit. exact I.
  - rewrite name_bound_boxed_lit. simpl. lia.
Qed.
Print Assumptions nested_constant_body_ignores_outer_argument.

Definition ident := bind (fun u=>u).
Definition unit_val := bind (fun _=> EUnitV).
Definition unit_ty := bind (fun _=> EUnitT).
Lemma use_id u : run ident u=u.
Proof. apply bind_body,body_identity. Qed.
Lemma use_unit u : run unit_val u=EUnitV.
Proof. apply bind_body,body_EUnitV. Qed.
Example typed_identity Σ :
 typing Σ ∅ (EAbs false EUnitT ident) false (EPi false EUnitT unit_ty).
Proof. apply TAbs with (L:=∅) (κ:=KAny).
 - intros z _. rewrite use_id. unfold unit_ty. rewrite bind_body by apply body_EUnitT.
   eapply TFVar; [rewrite lookup_insert; case_decide; congruence|apply KUnit].
 - apply KUnit.
Qed.
Definition left_pair := bind (fun u=>EPair u EUnitV).
Lemma use_pair u : run left_pair u=EPair u EUnitV.
Proof. exact (bind_body (fun z => EPair z EUnitV)
 (body_EPair (fun z=>z) (fun _=>EUnitV) body_identity body_EUnitV) u). Qed.
Definition branch (b:bool) :=
 ECase false (EInj false true (ESum false (EBool true) EUnitT) (EBoxedLit b))
   left_pair unit_val.
Example take_branch Σ b : step Σ (branch b) (EPair (EBoxedLit b) EUnitV).
Proof. unfold branch. rewrite <- use_pair.
 exact (SCase Σ true _ _ _ _ (WBoxedLit b)).
Qed.

Example public_right Σ : step Σ
 (ECase false (EInj false false EUnitT (ELit true)) unit_val ident) (ELit true).
Proof. replace (ELit true) with (run ident (ELit true)) at 2 by apply use_id.
 exact (SCase Σ false _ _ _ _ (WLit true)).
Qed.
Example secret_right Σ : step Σ
 (ECase true (EBoxedInj false (ESum true EUnitT (EBool true)) (EBoxedLit true))
    ident ident)
 (EIte true (EBoxedLit false) EUnitV (EBoxedLit true)).
Proof. pose proof (SOCase Σ false EUnitT (EBool true) (EBoxedLit true) ident ident
    EUnitV (EBoxedLit false) (OVBoxedLit true) OTUnit (OTOBool false)) as H.
 cbn in H. rewrite !use_id in H. exact H.
Qed.
Example boxed_payload_opaque (x:atom) u :
 run (bind (fun _=>EBoxedInj true (EFVar x) (EBVar 0))) u =
   EBoxedInj true (EFVar x) (EBVar 0).
Proof. exact (bind_body _ (body_boxed_inj true (EFVar x) (EBVar 0)) u). Qed.

(* A global name with the same spelling as the abstracted local is not bound. *)
Example separate_namespaces (x:atom) u :
 run (abstract_atom x (EPair (EFVar x) (EGVar x))) u = EPair u (EGVar x).
Proof. rewrite open_template_EPair, open_template_EFVar, open_template_EGVar.
 now rewrite String.eqb_refl. Qed.

Example global_type_body Σ X v :
 wval v -> Σ !! X = Some (DOADT EUnitT ident) ->
 step Σ (EApp (EGVar X) v) v.
Proof. intros V D; rewrite <- (use_id v) at 2.
 exact (SOADT Σ X EUnitT ident v V D). Qed.

Definition picky u := match view u with v_EUnitV=> EUnitT | _=> EUnitV end.
Example cannot_branch_on_argument : ~ Body picky.
Proof. intro H; destruct (body_uniform _ H) as [A|B].
 - specialize (A EUnitV); unfold picky in A; rewrite view_EUnitV in A.
   apply (f_equal view) in A; rewrite view_EUnitT,view_EUnitV in A; discriminate.
 - specialize (B EUnitV EUnitT); unfold picky in B.
   repeat (rewrite view_EUnitV in B || rewrite view_EUnitT in B); discriminate.
Qed.
Print Assumptions typed_identity.
Print Assumptions public_right.
Print Assumptions secret_right.
Example secret_inputs_same_length Σ b c :
 nsteps (step Σ) 1 (branch b) (EPair (EBoxedLit b) EUnitV) /\
 nsteps (step Σ) 1 (branch c) (EPair (EBoxedLit c) EUnitV) /\
 indistinguishable (EPair (EBoxedLit b) EUnitV) (EPair (EBoxedLit c) EUnitV).
Proof. split; [econstructor; [apply take_branch|constructor]|].
 split; [econstructor; [apply take_branch|constructor]|].
 apply IPair; [apply IBoxedLit|apply IUnitV].
Qed.
Example id_observable : indistinguishable (EAbs false EUnitT ident) (EAbs false EUnitT ident).
Proof. apply IAbs with (L0:=∅); [apply IUnitT|intros; rewrite !use_id; apply IFVar]. Qed.
Print Assumptions secret_inputs_same_length.

Example boxed_injection_hides_tag_and_payload :
  indistinguishable (EBoxedInj true EUnitT EUnitV)
    (EBoxedInj false EUnitT (EBoxedLit true)).
Proof. apply IBoxedInj. Qed.
