From Qual Require Import Qualitative_ott.
From mathcomp Require Import ssreflect ssrbool.
Require Import Metalib.Metatheory.
Local Open Scope order_scope.
Fail Check Syntax.raw.
Fail Check Syntax.opening.

Example public_condition_stays_true f h :
  Body f ->
  (forall x, f (a_Var_f x) = a_If a_True a_True (h x)) ->
  forall u, exists b, f u = a_If a_True a_True b.
Proof.
  intros B H u. destruct (instantiate_fresh f B) as [L E].
  destruct (atom_fresh L) as [x Fresh].
  rewrite (E x Fresh u) (H x) subst_a_If replace_true.
  eexists; reflexivity.
Qed.
Print Assumptions public_condition_stays_true.

(* A public Boolean inserted below another binder must keep its value. *)
Example nested_hidden_body_keeps_true p x y :
  x <> y ->
  exists g,
    view (replace x a_True (a_Abs p a_Bool (fun t => replace y t (a_Var_f x)))) =
      v_Abs p a_Bool g /\
    forall t, g t = a_True.
Proof.
  intro D.
  assert (scoped 0 (a_Var_f x)) as Sx by (rewrite scoped_view view_Var_f; exact I).
  assert (scoped 0 a_True) as St by (rewrite scoped_view view_True; exact I).
  assert (~ AtomSetImpl.In y (free_names a_True)) as Fresh by (rewrite free_names_true; fsetdec).
  rewrite (replace_Abs x y p a_Bool (a_Var_f x) a_True D Sx St Fresh).
  rewrite replace_bool.
  assert (replace x a_True (a_Var_f x) = a_True) as E.
  { rewrite replace_variable. destruct (Atom.eq_dec x x) as [H|H]; [reflexivity|contradiction]. }
  rewrite E.
  assert (Body (fun t => replace y t a_True)) as B.
  { apply body_template. exists y, a_True. reflexivity. }
  destruct (view_Abs p a_Bool _ B) as [g [V G]].
  exists g. split; [exact V|].
  intro t. rewrite G. apply replace_true.
Qed.
Print Assumptions nested_hidden_body_keeps_true.
Section Observer.
Variables public secret : grade.
Variables s u : sort_sig.sort.
Hypotheses (levels : ~ (secret <= public)) (bo : rule_bool s) (pi_kind : rule_pi s s u).
Definition constant := a_Abs secret a_Bool (fun _ => a_True).
Definition probe a := a_App constant secret a.

Example hidden_arguments :
  GDefEq nil public (probe a_True) (probe a_False).
Proof.
  apply GE_App.
  - eapply GE_Abs with (L:=empty); try apply body_const; try constructor. intros. apply GE_True. auto.
  - apply CGE_NLeq; try constructor; auto.
Qed.

Local Lemma typed_probe (a:tm) :
  Typing nil secret a a_Bool -> Typing nil public (probe a) a_Bool.
Proof.
  intro H. change (Typing nil public (probe a) ((fun _ : tm => a_Bool) a)).
  eapply T_App with (B:=fun _ => a_Bool); [apply body_const| |exact H]. unfold constant.
  eapply T_Abs with (L:=empty) (psi1:=public) (s:=u); try apply body_const.
  - intros; cbn. eapply T_True with (psi0:=public) (s:=s). apply T_Bool; [|exact bo].
    eapply Ctx_Cons with (psi:=public) (s:=s); try solve [auto];
      first [apply Ctx_Empty | apply T_Bool; [apply Ctx_Empty|exact bo] | auto].
  - eapply T_Pi with (L:=empty) (s1:=s) (s2:=s); try apply body_const.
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
  split; [|split].
  - eapply Rs_Step; [|apply Rs_Refl; apply lc_a_True].
    apply (R_AppAbs secret a_Bool (fun _ => a_True) a_True); repeat first [apply body_const | constructor | intro].
  - eapply Rs_Step; [|apply Rs_Refl; apply lc_a_True].
    apply (R_AppAbs secret a_Bool (fun _ => a_True) a_False); repeat first [apply body_const | constructor | intro].
  - unfold Value; rewrite view_True; reflexivity.
Qed.
End Observer.

Example dependent_annotation p (x:atom) :
  let f := fun u=>a_CEq p (a_Var_f x) u p a_Bool in
  exists g, view (a_Pi p a_Bool f) = v_Pi p a_Bool g /\
            g a_True = a_CEq p (a_Var_f x) a_True p a_Bool.
Proof.
  cbv zeta. destruct (view_Pi p a_Bool (fun u=>a_CEq p (a_Var_f x) u p a_Bool)) as [g [Hv Hg]].
  - apply context_CEq; first [apply body_const|apply body_id].
  - exists g; split; [exact Hv | apply Hg].
Qed.

Definition exotic (t:tm) := match view t with v_True => a_False | _ => a_True end.
Example rejects_exotic : ~ Body exotic.
Proof.
 intro H; destruct (body_head exotic H) as [I|S].
 - specialize (I a_True). unfold exotic in I; rewrite view_True in I.
   apply (f_equal view) in I; rewrite view_False in I; rewrite view_True in I; discriminate.
 - specialize (S a_True a_False). unfold exotic in S; rewrite view_True in S; rewrite view_False in S.
   cbn in S; try rewrite view_False in S; try rewrite view_True in S; discriminate.
Qed.

Example invisible_open_payload p q x :
  ~ (q <= p) -> CGDefEq nil p q (a_Var_f x) a_False.
Proof. intro H. apply CGE_NLeq; try constructor; auto. Qed.

Example instantiated_boolean_under_transport p :
  Reds (a_App (a_Abs p a_Bool (fun u => a_Transp a_Refl u)) p a_False) a_False.
Proof.
 eapply Rs_Step with (b:=a_Transp a_Refl a_False).
 - apply R_AppAbs; [apply context_Transp; [apply body_const|apply body_id] | constructor | |constructor].
   apply lc_a_Abs; [apply context_Transp; [apply body_const|apply body_id]|constructor|intros; repeat constructor].
 - eapply Rs_Step; [apply R_TranspRefl; constructor | apply Rs_Refl; constructor].
Qed.
