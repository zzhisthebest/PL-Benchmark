Require Import Metalib.Metatheory.
Require Import dqtt_ott beta.
Fail Check Syntax.raw.

Example spread_order :
  Step (a_Spread (a_Tensor a_TmUnit a_Type) (fun u:tm=>u) a_TyUnit)
       (a_App a_TmUnit a_Type).
Proof.
  apply (S_SpreadBeta a_TmUnit a_Type (fun u:tm=>u) a_TyUnit).
  - apply body_id.
  - apply lc_a_Spread; [apply body_id|repeat constructor|intro; constructor|constructor].
  - constructor.
  - constructor.
  - constructor.
Qed.

Example dependent_identity :
  Typing nil nil (a_Lam Lin a_Type (fun u=>u)) (a_Pi Lin a_Type (fun _=>a_Type)).
Proof.
  apply T_lam with (L:=empty) (G2:=nil); [apply body_id|apply body_const| |apply T_type].
  intros x H. apply (T_var nil x a_Type nil); [exact H|apply T_type].
Qed.

(* The spread motive receives both component names together. Abstracting
   its second component must leave the first and the external variable free. *)
Example spread_motive x y outer (Hxy:x <> y) (Hout:outer <> y) :
 let motive := fun pair=>a_App pair (a_Var_f outer) in
 let opened := motive (a_Tensor (a_Var_f x) (a_Var_f y)) in
 Body (fun u=>replace y u opened) /\
 replace y a_TmUnit opened = a_App (a_Tensor (a_Var_f x) a_TmUnit) (a_Var_f outer).
Proof.
 cbv zeta; split.
 - apply body_template; eexists; eexists; reflexivity.
 - rewrite replace_App, replace_Tensor; repeat rewrite replace_Var_f.
   repeat match goal with |- context [Atom.eq_dec ?a ?b] => destruct (Atom.eq_dec a b) end; congruence.
Qed.

Example beta_body_freshness x :
 let B := fun u=>a_App (a_Var_f x) u in
 Body B /\ AtomSetImpl.In x (fv_tm_tm (B a_TyUnit)).
Proof.
 cbv zeta; split; [apply context_App; [apply body_const|apply body_id]|].
 rewrite (fv_view (a_App _ _)),view_App.
 rewrite (fv_view (a_Var_f x)),view_Var_f. cbn; fsetdec.
Qed.

Definition peek (u:tm) := match view u with v_TmUnit=>a_Type | _=>a_TmUnit end.
Example rejects_peek : ~ Body peek.
Proof.
 intro P; destruct (body_head peek P) as [I|K].
 - specialize (I a_TmUnit); unfold peek in I; rewrite view_TmUnit in I.
   apply (f_equal view) in I; rewrite view_Type,view_TmUnit in I; discriminate.
 - specialize (K a_TmUnit a_Type); unfold peek in K; rewrite view_TmUnit,view_Type in K.
   cbn in K; try rewrite view_Type in K; try rewrite view_TmUnit in K; discriminate.
Qed.

Example right_case_applies_its_branch (x:atom) q :
  Step (a_Case q (a_Inj2 a_TmUnit) a_Type (a_Var_f x) a_TyUnit)
       (a_App (a_Var_f x) a_TmUnit).
Proof. apply S_Case2Beta; repeat constructor. Qed.
