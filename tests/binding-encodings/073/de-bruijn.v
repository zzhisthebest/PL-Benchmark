From Qual Require Import Qualitative_ott.
From mathcomp Require Import ssreflect ssrbool.
Require Import Metalib.Metatheory.
Local Open Scope order_scope.
Section Observer.
Variables public secret : grade.
Variables s u : sort_sig.sort.
Hypotheses (levels : ~ (secret <= public)) (bo : rule_bool s) (pi_kind : rule_pi s s u).
Definition constant := a_Abs secret a_Bool a_True.
Definition probe a := a_App constant secret a.

Example hidden_arguments :
  GDefEq 0 nil public (probe a_True) (probe a_False).
Proof.
  apply GE_App.
  - apply GE_Abs; cbn; try exact I. apply GE_True.
  - apply CGE_NLeq; cbn; intuition.
Qed.

Local Lemma typed_probe (a:tm) :
  Typing 0 nil secret a a_Bool -> Typing 0 nil public (probe a) a_Bool.
Proof.
  intro H. change (Typing 0 nil public (probe a) (open_tm_wrt_tm a_Bool a)).
  eapply T_App; [|exact H]. unfold constant.
  eapply T_Abs with (psi1:=public) (s:=u).
  -  eapply T_True with (psi0:=public) (s:=s). apply T_Bool; [|exact bo].
    eapply Ctx_Cons with (psi:=public) (s:=s); 
      first [apply Ctx_Empty | apply T_Bool; [apply Ctx_Empty|exact bo]].
  - eapply T_Pi with (s1:=s) (s2:=s).
    + apply T_Bool; [constructor|assumption].
    +  apply T_Bool; [|assumption].
      eapply Ctx_Cons with (psi:=public) (s:=s); first [apply Ctx_Empty | apply T_Bool; [apply Ctx_Empty|assumption]].
    + exact pi_kind.
Qed.

Example typed_hidden_pair :
  Typing 0 nil public (probe a_True) a_Bool /\ Typing 0 nil public (probe a_False) a_Bool.
Proof. split; apply typed_probe; [eapply T_True|eapply T_False];
  apply (T_Bool 0 nil public s); [constructor|exact bo|constructor|exact bo]. Qed.

Example observations :
  Reds 0 (probe a_True) a_True /\ Reds 0 (probe a_False) a_True /\ Value a_True.
Proof.
  repeat split; eapply Rs_Step; [apply R_AppAbs|apply Rs_Refl|apply R_AppAbs|apply Rs_Refl]; cbn; intuition auto.
Qed.
End Observer.

Example open_annotation p :
  open_tm_wrt_tm (a_Pi p a_Bool (a_CEq p (a_Var 1) (a_Var 0) p a_Bool)) (a_Var 3)
  = a_Pi p a_Bool (a_CEq p (a_Var 4) (a_Var 0) p a_Bool).
Proof. reflexivity. Qed.

Example invisible_open_payload p q i :
  ~ (q <= p) -> CGDefEq (S i) nil p q (a_Var i) a_False.
Proof. intro H. apply CGE_NLeq; simpl; [apply PeanoNat.Nat.lt_succ_diag_r|exact I|exact H]. Qed.

Example instantiated_boolean_under_transport p :
  Reds 0 (a_App (a_Abs p a_Bool (a_Transp a_Refl (a_Var 0))) p a_False) a_False.
Proof.
 eapply Rs_Step with (b:=a_Transp a_Refl a_False).
 - apply R_AppAbs; cbn; intuition auto.
 - eapply Rs_Step; [apply R_TranspRefl; exact I | apply Rs_Refl; exact I].
Qed.
