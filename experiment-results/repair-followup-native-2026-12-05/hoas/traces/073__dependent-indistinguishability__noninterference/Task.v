From Qual Require Import Qualitative_ott.
Require Import Metalib.Metatheory.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Local Open Scope order_scope.

Local Hint Rewrite view_App view_Transp view_Unbox view_Proj1 view_Proj2
  view_If view_Refl view_Box view_SPair view_True view_False : reduction_views.

Lemma red_source_not_value a b : Red a b -> Value a = false.
Proof.
  intros step. destruct step; unfold Value;
    autorewrite with reduction_views; reflexivity.
Qed.

Local Ltac compare_views equation :=
  let shapes := fresh "shapes" in
  pose proof (f_equal view equation) as shapes;
  autorewrite with reduction_views in shapes;
  clear equation;
  first [discriminate shapes | injection shapes; clear shapes; intros; subst].

Local Lemma abstraction_value q A body :
  Body body -> Value (a_Abs q A body) = true.
Proof.
  intros valid.
  destruct (view_Abs q A body valid) as [opened [shape_eq _]].
  unfold Value. rewrite shape_eq. reflexivity.
Qed.

Local Lemma abstractions_apply q A B f g :
  Body f -> Body g -> a_Abs q A f = a_Abs q B g ->
  forall x, f x = g x.
Proof.
  intros valid_f valid_g equal x.
  destruct (view_Abs q A f valid_f) as [opened_f [shape_f apply_f]].
  destruct (view_Abs q B g valid_g) as [opened_g [shape_g apply_g]].
  rewrite equal in shape_f.
  rewrite shape_g in shape_f.
  injection shape_f as _ bodies.
  rewrite <- (apply_f x).
  rewrite <- (apply_g x).
  now rewrite bodies.
Qed.

Local Lemma red_deterministic a b c : Red a b -> Red a c -> b = c.
Proof.
  intros first. revert c.
  induction first; intros c second; inversion second; subst;
    repeat match goal with
    | H : a_App _ _ _ = _ |- _ => compare_views H
    | H : a_Transp _ _ = _ |- _ => compare_views H
    | H : a_Unbox _ _ = _ |- _ => compare_views H
    | H : a_Proj1 _ _ = _ |- _ => compare_views H
    | H : a_Proj2 _ _ = _ |- _ => compare_views H
    | H : a_If _ _ _ = _ |- _ => compare_views H
    | H : a_Box _ _ = _ |- _ => compare_views H
    | H : a_SPair _ _ _ = _ |- _ => compare_views H
    | H : a_True = a_False |- _ => compare_views H
    | H : a_False = a_True |- _ => compare_views H
    end; try solve [f_equal; eauto].
  all: try solve [exfalso;
    match goal with
    | step : Red ?src _ |- False =>
        let impossible := fresh "impossible" in
        pose proof (red_source_not_value step) as impossible;
        unfold Value in impossible;
        autorewrite with reduction_views in impossible;
        discriminate impossible
    end].
  all: try solve [exfalso;
    match goal with
    | step : Red (a_Abs ?q ?A ?body) _ |- False =>
        let impossible := fresh "impossible" in
        pose proof (red_source_not_value step) as impossible;
        let valid := fresh "valid" in
        assert (valid : Body body) by assumption;
        rewrite (@abstraction_value q A body valid) in impossible;
        discriminate impossible
    end].
  symmetry. eapply abstractions_apply; eassumption.
Qed.

Local Lemma reds_value_unique a v w :
  Reds a v -> Reds a w -> Value v -> Value w -> v = w.
Proof.
  intros first. revert w.
  induction first as [a closed | a v b step rest IH].
  - intros w second value_a _.
    inversion second; subst; [reflexivity |].
    match goal with
    | next : Red _ _ |- _ => rewrite (red_source_not_value next) in value_a
    end.
    discriminate.
  - intros w second value_v value_w.
    inversion second; subst.
    + rewrite (red_source_not_value step) in value_w. discriminate.
    + match goal with
      | next : Red a ?c |- _ =>
          let same := fresh "same" in
          assert (same : b = c) by (eapply red_deterministic; eassumption);
          subst c
      end.
      eauto.
Qed.

Local Definition boolean_application psi body :=
  a_App (a_Abs psi a_Bool body) psi a_True.

Local Definition boolean_marker q :=
  a_App (a_Abs q a_Bool (fun _ => a_True)) q a_True.

Local Lemma boolean_marker_typed W psi q s :
  Ctx W -> rule_bool s -> rule_pi s s s ->
  Typing W psi (boolean_marker q) a_Bool.
Proof.
  intros context_ok bool_rule pi_rule.
  assert (bool_typed : forall p, Typing W p a_Bool (a_Type s))
    by (intros; now apply T_Bool).
  unfold boolean_marker.
  change (Typing W psi
    (a_App (a_Abs q a_Bool (fun _ => a_True)) q a_True)
    ((fun _ => a_Bool) a_True)).
  apply (@T_App W psi _ q _ (fun _ => a_Bool) a_Bool).
  - apply body_const.
  - eapply T_Abs with (L := dom W) (psi1 := psi).
    + apply body_const.
    + apply body_const.
    + intros x fresh_x. eapply T_True. apply T_Bool; [|exact bool_rule].
      eapply Ctx_Cons; [exact context_ok | apply bool_typed | exact fresh_x].
    + eapply T_Pi with (L := dom W).
      * apply body_const.
      * apply bool_typed.
      * intros x fresh_x. apply T_Bool; [|exact bool_rule].
        eapply Ctx_Cons; [exact context_ok | apply bool_typed | exact fresh_x].
      * exact pi_rule.
  - eapply T_True. apply bool_typed.
  Unshelve. all: exact psi.
Qed.

Local Lemma boolean_marker_reflexive P psi q :
  uniq P -> GDefEq P psi (boolean_marker q) (boolean_marker q).
Proof.
  intros unique.
  assert (true_closed : lc_tm a_True) by constructor.
  unfold boolean_marker.
  apply GE_App.
  - eapply GE_Abs with (L := dom P).
    + apply body_const.
    + apply body_const.
    + constructor.
    + constructor.
    + intros x fresh_x. apply GE_True. now apply uniq_push.
  - case: (boolP (q <= psi)).
    + intros visible. apply CGE_Leq; [exact visible | now apply GE_True].
    + intros hidden. apply CGE_NLeq; [exact true_closed | exact true_closed | | exact unique].
      now apply negbTE in hidden; rewrite hidden.
Qed.

(* The public Body laws would need to rule out this behavior. A fresh-variable
   instance always selects the true branch, while the closed instance selects
   the false branch. The grade in the unused branch records the fresh name. *)
Local Lemma boolean_binder_obstruction psi s f (marker_grade : tmvar -> grade) :
  rule_bool s -> rule_pi s s s -> Body f ->
  (forall x, f (a_Var_f x) = a_If a_True a_True (boolean_marker (marker_grade x))) ->
  f a_True = a_If a_False a_True a_False ->
  GDefEq nil psi (boolean_application psi f) (boolean_application psi (fun _ => a_True)) /\
  Typing nil psi (boolean_application psi f) a_Bool /\
  Typing nil psi (boolean_application psi (fun _ => a_True)) a_Bool /\
  Reds (boolean_application psi f) a_False /\
  Reds (boolean_application psi (fun _ => a_True)) a_True /\
  Value a_False /\ Value a_True /\
  GDefEq nil psi a_False a_True /\
  a_False <> a_True.
Proof.
  intros bool_rule pi_rule valid open_f closed_f.
  assert (constant_valid : Body (fun _ => a_True)) by apply body_const.
  assert (bool_typed : forall p, Typing nil p a_Bool (a_Type s))
    by (intros; apply T_Bool; [constructor | assumption]).
  assert (extended_ctx : forall x, Ctx ((x, (psi, a_Bool)) :: nil)).
  { intros x. eapply Ctx_Cons with (psi := psi); try apply bool_typed; auto. constructor. }
  assert (app_typed : forall body, Body body ->
    (forall x, Typing ((x, (psi, a_Bool)) :: nil) psi (body (a_Var_f x)) a_Bool) ->
    Typing nil psi (boolean_application psi body) a_Bool).
  {
    intros body valid_body body_typed.
    unfold boolean_application.
    change (Typing nil psi
      (a_App (a_Abs psi a_Bool body) psi a_True) ((fun _ => a_Bool) a_True)).
    apply (@T_App nil psi _ psi _ (fun _ => a_Bool) a_Bool).
    - apply body_const.
    - eapply T_Abs with (L := empty) (psi1 := psi).
      + exact valid_body.
      + apply body_const.
      + intros x _. apply body_typed.
      + eapply T_Pi with (L := empty).
        * apply body_const.
        * apply bool_typed.
        * intros x _. apply T_Bool; [apply extended_ctx | exact bool_rule].
        * exact pi_rule.
    - eapply T_True. apply bool_typed.
  }
  assert (app_step : forall body, Body body -> (forall x, lc_tm (body (a_Var_f x))) ->
    Red (boolean_application psi body) (body a_True)).
  {
    intros body valid_body body_closed. unfold boolean_application.
    apply R_AppAbs; auto using lc_a_Bool, lc_a_True, lc_a_Abs.
  }
  assert (argument_equal : CGDefEq nil psi psi a_True a_True).
  { apply CGE_Leq; [apply Order.POrderTheory.lexx | apply GE_True; auto]. }
  assert (abstractions_equal : GDefEq nil psi
    (a_Abs psi a_Bool f) (a_Abs psi a_Bool (fun _ => a_True))).
  {
    eapply GE_Abs with (L := empty).
    - exact valid.
    - exact constant_valid.
    - constructor.
    - constructor.
    - intros x _. rewrite open_f. eapply GE_IfTrue.
      + apply GE_True. auto.
      + apply GE_True. auto.
      + apply boolean_marker_reflexive. auto.
  }
  repeat split.
  - unfold boolean_application. now apply GE_App.
  - apply app_typed; [exact valid |].
    intros x. rewrite open_f. apply T_If.
    + eapply T_True. apply T_Bool; [apply extended_ctx | exact bool_rule].
    + eapply T_True. apply T_Bool; [apply extended_ctx | exact bool_rule].
    + apply boolean_marker_typed with (s := s); auto.
  - apply app_typed; [exact constant_valid |].
    intros x. eapply T_True. apply T_Bool; [apply extended_ctx | exact bool_rule].
  - eapply Rs_Step; [apply app_step; [exact valid |] | rewrite closed_f].
    + intros x. rewrite open_f.
      unfold boolean_marker. repeat constructor; apply body_const.
    + eapply Rs_Step; [apply R_IfFalse | apply Rs_Refl]; constructor.
  - eapply Rs_Step; [apply app_step; [exact constant_valid |] | apply Rs_Refl]; constructor.
  - unfold Value. rewrite view_False. reflexivity.
  - unfold Value. rewrite view_True. reflexivity.
  - eapply GE_Trans with (b0 := boolean_application psi f).
    + apply GE_Sym. eapply GE_Trans with (b0 := f a_True).
      * unfold boolean_application. eapply GE_AppAbs.
        -- exact valid.
        -- eapply GE_Trans; [exact abstractions_equal |].
           exact (@GE_Sym _ _ _ _ abstractions_equal).
        -- exact argument_equal.
      * rewrite closed_f. eapply GE_IfFalse;
          first [apply GE_False; auto | apply GE_True; auto].
    + unfold boolean_application.
      exact (@GE_AppAbs nil psi _ psi _ (fun _ => a_True) _ a_Bool
        constant_valid abstractions_equal argument_equal).
  - intros equal. compare_views equal.
  Unshelve. all: exact psi.
Qed.

Local Definition branch_on_free_variable (marker_grade : tmvar -> grade) u :=
  match view u with
  | v_Var_f x => a_If a_True a_True (boolean_marker (marker_grade x))
  | _ => a_If a_False a_True a_False
  end.

Local Lemma non_interference_excludes_branch_on_free_variable
    (indistinguishable_values : forall psi a b v w,
      GDefEq nil psi a b ->
      Typing nil psi a a_Bool ->
      Typing nil psi b a_Bool ->
      Reds a v -> Reds b w -> Value v -> Value w -> v = w)
    (psi : grade) s marker_grade :
  rule_bool s -> rule_pi s s s -> ~ Body (branch_on_free_variable marker_grade).
Proof.
  intros bool_rule pi_rule valid.
  assert (opened : forall x,
    branch_on_free_variable marker_grade (a_Var_f x) =
      a_If a_True a_True (boolean_marker (marker_grade x))).
  { intros x. unfold branch_on_free_variable. now rewrite view_Var_f. }
  assert (closed : branch_on_free_variable marker_grade a_True =
    a_If a_False a_True a_False).
  { unfold branch_on_free_variable. now rewrite view_True. }
  destruct (@boolean_binder_obstruction psi s _ marker_grade
    bool_rule pi_rule valid opened closed) as
    [equivalent [typed_a [typed_b [run_a [run_b [value_a [value_b [_ distinct]]]]]]]].
  exact (distinct (indistinguishable_values psi _ _ _ _
    equivalent typed_a typed_b run_a run_b value_a value_b)).
Qed.

Local Lemma branch_on_free_variable_has_no_body_condition marker_grade :
  ~ exists c, Body c /\
    forall u, exists yes no,
      branch_on_free_variable marker_grade u = a_If (c u) yes no.
Proof.
  intros [condition [condition_valid decompose]].
  assert (open_condition : forall x, condition (a_Var_f x) = a_True).
  {
    intros x. destruct (decompose (a_Var_f x)) as [yes [no equal]].
    unfold branch_on_free_variable in equal. rewrite view_Var_f in equal.
    compare_views equal. symmetry. assumption.
  }
  destruct (@fresh_eta condition (fun _ => a_True) condition_valid
    (body_const a_True)) as [L eta].
  destruct (atom_fresh L) as [x fresh_x].
  pose proof (eta x fresh_x (open_condition x) a_True) as closed_condition.
  destruct (decompose a_True) as [yes [no equal]].
  unfold branch_on_free_variable in equal. rewrite view_True in equal.
  rewrite closed_condition in equal. compare_views equal.
  match goal with
  | different : a_False = a_True |- _ => compare_views different
  end.
Qed.

(* A model of the sealed HOAS interface can validate branch_on_free_variable
   as a Body. Take atoms and grades to be naturals, and take one sort with
   all the sort rules enabled.

   Extend de Bruijn bodies with an operation at a bound index. When that
   index is opened with a free variable x, produce the conditional with
   boolean_marker x in its unused branch. When it is opened with any
   other term, produce a_If a_False a_True a_False. Allow the operation
   only when the index is bound, so it never appears at the root of an
   exposed term. All context constructors still build bodies by ordinary
   construction. The operation always opens to an If, and its size can
   be chosen to equal the size of its fresh-variable instance.

   A probe at a name fresh for the ordinary free names and grades in two
   bodies determines both bodies. Its generated conditional contains the
   probe name as a grade, and none of that conditional's proper subterms
   is another such conditional. Replace these generated subterms by the
   indexed operation and close the ordinary probe variables to recover
   the original bodies. This gives fresh_eta and makes quotation for
   pack_view well-defined.

   For replace, substitute at free variables and recurse through binder
   nodes, treating other compound nodes as constants. At a dangling bound
   index, use the index as a code for a body and open that body with the
   replacement argument. The bodies are countable, so these templates
   cover all of them. Conversely, each replacement template compiles to
   a body by replacing its dangling codes with their decoded bodies and
   abstracting the traversed occurrences of the chosen free variable.
   The scoped body templates in replace_Pi, replace_Abs and replace_SSigma
   contain no dangling codes. On those templates, replacement commutes
   with abstraction over a different fresh variable by the usual
   capture-avoiding substitution argument on the traversed positions. *)

Theorem non_interference
    ψ a0 b0 v0 v1
    (h0 : GDefEq nil ψ a0 b0)
    (h1 : Typing nil ψ a0 a_Bool)
    (h2 : Typing nil ψ b0 a_Bool)
    (h3 : Reds a0 v0)
    (h4 : Reds b0 v1)
    (hv0 : Value v0)
    (hv1 : Value v1) :
    v0 = v1.
