Require Import Metalib.Metatheory.
Require Import Qual.typing.

(* A case arm is already a function, not a binder. The step selects it
   and applies it to the payload, preserving both free names. *)
Example case_does_not_bind (p:grade) (x y:tmvar) :
  Step (a_Case p (a_Inj1 (a_Var_f x)) (a_Var_f y) a_TmUnit)
       (a_App (a_Var_f y) p (a_Var_f x)).
Proof. apply S_Case1Beta; constructor. Qed.
Print Assumptions case_does_not_bind.

(* All five public binding constructors can replace a body by the
   template obtained from the same fresh opening, in client code. *)
Example reclose_all_binders q a f : Body f -> exists L, forall x,
  x `notin` L -> let g := fun u => replace x u (f (a_Var_f x)) in
  a_Pi q a f = a_Pi q a g /\
  a_WSigma q a f = a_WSigma q a g /\
  a_SSigma q a f = a_SSigma q a g /\
  a_Abs q a f = a_Abs q a g /\
  a_LetPair q a f = a_LetPair q a g.
Proof.
  intro B; destruct (instantiate_fresh f B) as [L H]; exists L.
  intros x Fresh; cbv zeta; repeat split;
    first [apply Pi_ext | apply WSigma_ext | apply SSigma_ext | apply Abs_ext | apply LetPair_ext]; exact (H x Fresh).
Qed.

(* The old progress witness was scoped on all but one variable. *)
Example no_exceptional_name f k z :
  Body f -> (exists x, scoped k (f (a_Var_f x))) -> scoped k (f (a_Var_f z)).
Proof. intros B [x H]; eapply scoped_body_names; eauto. Qed.

(* The old preservation witness changed a literal sort tag when called on
   unit. Substitution does not rewrite an application’s literal type. *)
Example preserves_sort_tag_on_unit f (names : atom -> tm) (tag : atom -> sort) p :
  Body f -> (forall x, f (a_Var_f x) = a_App (names x) p (a_Type (tag x))) ->
  exists x a, f a_TmUnit = a_App a p (a_Type (tag x)).
Proof.
  intros B H. destruct (instantiate_fresh f B) as [L HL].
  destruct (atom_fresh L) as [x Fresh]. exists x, (replace x a_TmUnit (names x)).
  now rewrite (HL x Fresh), H, subst_a_App, subst_a_Type.
Qed.

Fail Check Syntax.raw.
Fail Check Syntax.opening.

Local Lemma scoped_free x : scoped 0 (a_Var_f x).
Proof. rewrite scoped_view, view_Var_f. exact I. Qed.

Local Lemma scoped_inner p b x :
  scoped 0 (a_Abs p a_TyUnit (fun v => replace b v (a_Var_f x))).
Proof.
  assert (Body (fun v => replace b v (a_Var_f x))) as B.
  { apply body_template. exists b, (a_Var_f x). reflexivity. }
  destruct (view_Abs p a_TyUnit _ B) as [g [V G]].
  rewrite scoped_view, V. split.
  - rewrite scoped_view, view_TyUnit. exact I.
  - intro z. rewrite G, replace_variable.
    destruct (Atom.eq_dec x b); apply scoped_free.
Qed.

(* Substitution under two binders must leave the inserted atom free. *)
Example nested_substitution_keeps_free p x b c w :
  x <> b -> x <> c -> b <> w -> c <> w ->
  replace x (a_Var_f w)
    (a_Abs p a_TyUnit (fun u =>
      replace b u (a_Abs p a_TyUnit (fun v => replace c v (a_Var_f x))))) =
  let A := replace x (a_Var_f w) a_TyUnit in
  a_Abs p A (fun u =>
    replace b u (a_Abs p A (fun v => replace c v (a_Var_f w)))).
Proof.
  intros Dbc Dcc Dbw Dcw. cbv zeta.
  assert (~ AtomSetImpl.In b (free_names (a_Var_f w))) as Fb by
    (rewrite free_names_variable; fsetdec).
  assert (~ AtomSetImpl.In c (free_names (a_Var_f w))) as Fc by
    (rewrite free_names_variable; fsetdec).
  rewrite (replace_Abs x b p a_TyUnit _ _ Dbc (scoped_inner p c x) (scoped_free w) Fb).
  rewrite (replace_Abs x c p a_TyUnit _ _ Dcc (scoped_free x) (scoped_free w) Fc).
  rewrite replace_variable.
  destruct (Atom.eq_dec x x); [reflexivity|contradiction].
Qed.
Print Assumptions nested_substitution_keeps_free.

(* The pair's first component becomes the function annotation. The second
   component stays outside the lambda until the following beta step. *)
Definition branch := fun first => a_Abs q_Bot first (fun second : tm => second).
Example branch_valid : Body branch.
Proof. apply context_Abs_left; apply body_id. Qed.

Example weak_pair_two_steps :
  let first := a_TyUnit in let second := a_TmUnit in
  let start := a_LetPair q_Bot (a_WPair first q_Bot second) branch in
  let mid := a_App (a_Abs q_Bot first (fun s:tm=>s)) q_Bot second in
  Step start mid /\ Step mid second.
Proof.
  cbv zeta; split.
  - apply (S_LetPairBeta q_Bot a_TyUnit a_TmUnit branch).
    + exact branch_valid.
    + apply lc_a_LetPair; [exact branch_valid|repeat constructor|].
      intro x; unfold branch. apply lc_a_Abs; [apply body_id|constructor|intro; constructor].
    + constructor.
    + constructor.
  - apply (S_Beta q_Bot a_TyUnit (fun s:tm=>s) a_TmUnit).
    + apply body_id.
    + constructor.
    + apply lc_a_Abs; [apply body_id|constructor|intro; constructor].
    + constructor.
Qed.

Example dependent_domain (p:grade) (x:atom) :
  let f := fun u => a_App (a_Var_f x) p u in
  exists g, view (a_Pi p (a_Var_f x) f)=v_Pi p (a_Var_f x) g /\
    g a_TmUnit = a_App (a_Var_f x) p a_TmUnit.
Proof.
  cbv zeta. destruct (view_Pi p (a_Var_f x) (fun u=>a_App (a_Var_f x) p u)) as [g [V G]].
  - apply context_App; [apply body_const|apply body_id].
  - exists g; split; [exact V|apply G].
Qed.

(* The extra meta-language functions are not object-language syntax. *)
Definition peek (t:tm) := match view t with v_TmUnit => a_TyUnit | _ => a_TmUnit end.
Example rejects_peek : ~ Body peek.
Proof.
 intro H; destruct (body_head peek H) as [Id|Fixed].
 - specialize (Id a_TmUnit); unfold peek in Id; rewrite view_TmUnit in Id.
   apply (f_equal view) in Id; rewrite view_TyUnit,view_TmUnit in Id; discriminate.
 - specialize (Fixed a_TmUnit a_TyUnit); unfold peek in Fixed.
   rewrite view_TmUnit,view_TyUnit in Fixed; cbn in Fixed;
    try rewrite view_TyUnit in Fixed; try rewrite view_TmUnit in Fixed; discriminate.
Qed.
