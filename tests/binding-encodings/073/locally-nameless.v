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
  GDefEq nil public (probe a_True) (probe a_False).
Proof.
  apply GE_App.
  - eapply GE_Abs with (L:=empty); try constructor. intros. apply GE_True. auto.
  - apply CGE_NLeq; try constructor; auto.
Qed.

Local Lemma typed_probe (a:tm) :
  Typing nil secret a a_Bool -> Typing nil public (probe a) a_Bool.
Proof.
  intro H. change (Typing nil public (probe a) (open_tm_wrt_tm a_Bool a)).
  eapply T_App; [|exact H]. unfold constant.
  eapply T_Abs with (L:=empty) (psi1:=public) (s:=u).
  - intros; cbn. eapply T_True with (psi0:=public) (s:=s). apply T_Bool; [|exact bo].
    eapply Ctx_Cons with (psi:=public) (s:=s); try solve [auto];
      first [apply Ctx_Empty | apply T_Bool; [apply Ctx_Empty|exact bo] | auto].
  - eapply T_Pi with (L:=empty) (s1:=s) (s2:=s).
    + apply T_Bool; [constructor|assumption].
    + intros; cbn. apply T_Bool; [|assumption].
      eapply Ctx_Cons with (psi:=public) (s:=s); first [apply Ctx_Empty | apply T_Bool; [apply Ctx_Empty|assumption] | auto].
    + exact pi_kind.
Qed.

Example typed_hidden_pair :
  Typing nil public (probe a_True) a_Bool /\ Typing nil public (probe a_False) a_Bool.
Proof. split; apply typed_probe; [eapply T_True|eapply T_False];
  apply (T_Bool nil public s); [constructor|exact bo|constructor|exact bo]. Qed.

Example observations :
  Reds (probe a_True) a_True /\ Reds (probe a_False) a_True /\ Value a_True.
Proof.
  repeat split; eapply Rs_Step; [apply R_AppAbs|apply Rs_Refl|apply R_AppAbs|apply Rs_Refl]; repeat constructor; intros; cbn; constructor.
Qed.
End Observer.

Example open_annotation p x :
  open_tm_wrt_tm (a_Pi p a_Bool (a_CEq p (a_Var_b 1) (a_Var_b 0) p a_Bool)) (a_Var_f x)
  = a_Pi p a_Bool (a_CEq p (a_Var_f x) (a_Var_b 0) p a_Bool).
Proof. reflexivity. Qed.

Example invisible_open_payload p q x :
  ~ (q <= p) -> CGDefEq nil p q (a_Var_f x) a_False.
Proof. intro H. apply CGE_NLeq; try constructor; auto. Qed.

Example instantiated_boolean_under_transport p :
  Reds (a_App (a_Abs p a_Bool (a_Transp a_Refl (a_Var_b 0))) p a_False) a_False.
Proof.
 eapply Rs_Step with (b:=a_Transp a_Refl a_False).
 - apply R_AppAbs; repeat constructor; intros; cbn; repeat constructor.
 - eapply Rs_Step; [apply R_TranspRefl; constructor | apply Rs_Refl; constructor].
Qed.
