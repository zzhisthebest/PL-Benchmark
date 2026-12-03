From Qual Require Import Qualitative_ott.
From mathcomp Require Import ssreflect ssrbool.
Require Import Metalib.Metatheory.
Local Open Scope order_scope.
Section Observer.
Variables public secret : grade.
Variable formal : atom.
Variables s u : sort_sig.sort.
Hypotheses (levels : ~ (secret <= public)) (bo : rule_bool s) (pi_kind : rule_pi s s u).
Definition constant := a_Abs secret formal a_Bool a_True.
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
  intro H. change (Typing nil public (probe a) (open_tm_wrt_tm formal a_Bool a)).
  eapply T_App with (binder_B:=formal) (B:=a_Bool); [|exact H]. unfold constant.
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


Example distinct_observations : ~ alpha a_True a_False.
Proof. unfold alpha; simpl; discriminate. Qed.
Example invisible_open_payload p q x :
  ~ (q <= p) -> CGDefEq nil p q (a_Var_f x) a_False.
Proof. intro H. apply CGE_NLeq; try constructor; auto. Qed.
Example rename_identity p x y : alpha (a_Abs p x a_Bool (a_Var_f x))
                                       (a_Abs p y a_Bool (a_Var_f y)).
Proof.
  unfold alpha; lazy beta iota zeta delta [walk swap_atom]; repeat match goal with
    | |- context [KeySetFacts.eq_dec ?a ?b] => destruct (KeySetFacts.eq_dec a b); cbn [is_left]
    end; congruence.
Qed.

Example boolean_observation_exact (b c:bool) :
  let literal := fun k:bool => if k then a_True else a_False in
  alpha (literal b) (literal c) <-> literal b = literal c.
Proof. destruct b,c; reflexivity. Qed.

Example capture_avoiding_pi p (x y:atom) (Hxy:x <> y) :
  match open_tm_wrt_tm x (a_Pi p y a_Bool (a_Var_f x)) (a_Var_f y) with
  | a_Pi _ z _ (a_Var_f u) => u = y /\ z <> y
  | _ => False
  end.
Proof.
  unfold open_tm_wrt_tm; lazy beta iota zeta delta [walk swap_atom].
  match goal with |- context [atom_fresh ?s] =>
    destruct (atom_fresh s) as [z Hz];
    assert (Hzx : z <> x) by (intro; subst; cbn [names] in Hz; fsetdec);
    assert (Hzy : z <> y) by (intro; subst; cbn [names] in Hz; fsetdec)
  end.
  cbn [proj1_sig]; repeat match goal with
    | |- context [KeySetFacts.eq_dec ?a ?b] => destruct (KeySetFacts.eq_dec a b); cbn [is_left]
    end; intuition congruence.
Qed.

Example instantiated_boolean_under_transport p (x:atom) :
  Reds (a_App (a_Abs p x a_Bool (a_Transp a_Refl (a_Var_f x))) p a_False) a_False.
Proof.
 eapply Rs_Step with (b:=a_Transp a_Refl a_False).
 - assert (E : open_tm_wrt_tm x (a_Transp a_Refl (a_Var_f x)) a_False = a_Transp a_Refl a_False).
   { change (a_Transp a_Refl (if Atom.eq_dec x x then a_False else a_Var_f x)
               = a_Transp a_Refl a_False).
     destruct (Atom.eq_dec x x); [reflexivity | contradiction]. }
   rewrite <- E; apply R_AppAbs; repeat constructor.
 - eapply Rs_Step; [apply R_TranspRefl; constructor | apply Rs_Refl; constructor].
Qed.
