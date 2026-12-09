From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.closure.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

From Stdlib Require Import Strings.String Lia.

Local Infix "≈" := indistinguishable (at level 40).
Import expr_notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Definition trace_indistinguishable Σ e1 e2 : Prop :=
  forall n e1',
    Σ ⊨ e1 -->{n} e1' ->
    (exists e2', Σ ⊨ e2 -->{n} e2') /\
    (forall e2', Σ ⊨ e2 -->{n} e2' -> e1' ≈ e2').

Local Ltac split_comparisons :=
  repeat match goal with
  | H : (_ && _)%bool = true |- _ =>
      apply Bool.andb_true_iff in H as [? ?]
  end.

Local Ltac build_comparisons :=
  repeat match goal with
  | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
  end.

Local Lemma same_var_self names x : same_var names names x x = true.
Proof.
  induction names as [|a names IH]; cbn.
  - apply String.eqb_refl.
  - destruct (String.eqb a x); auto.
Qed.

Local Lemma compare_self e secret names :
  compare_raw secret names names e e = true.
Proof.
  revert secret names.
  induction e; intros secret names; cbn;
    try apply same_var_self;
    destruct secret; build_comparisons;
    auto using String.eqb_refl, Bool.eqb_reflx.
Qed.

Local Lemma same_var_trans names1 names2 names3 x1 x2 x3 :
  same_var names1 names2 x1 x2 = true ->
  same_var names2 names3 x2 x3 = true ->
  same_var names1 names3 x1 x3 = true.
Proof.
  revert names2 names3.
  induction names1 as [|a names1 IH]; intros [|b names2] [|c names3];
    cbn; try discriminate.
  - intros ->%String.eqb_eq ->%String.eqb_eq. apply String.eqb_refl.
  - destruct (String.eqb a x1), (String.eqb b x2), (String.eqb c x3);
      cbn; intros; eauto; try discriminate.
Qed.

Local Lemma compare_trans e1 e2 e3 secret names1 names2 names3 :
  compare_raw secret names1 names2 e1 e2 = true ->
  compare_raw secret names2 names3 e2 e3 = true ->
  compare_raw secret names1 names3 e1 e3 = true.
Proof.
  revert e2 e3 secret names1 names2 names3.
  induction e1; intros e2 e3 secret names1 names2 names3 H12 H23;
    destruct e2; cbn in H12; try discriminate H12;
    destruct e3; cbn in H23; try discriminate H23;
    cbn; destruct secret; cbn in *; split_comparisons;
    build_comparisons;
    eauto using same_var_trans, String.eqb_refl, Bool.eqb_reflx;
    repeat match goal with
    | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst
    | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H; subst
    end;
    auto using String.eqb_refl, Bool.eqb_reflx.
Qed.

Local Lemma compare_sym e1 e2 secret names1 names2 :
  compare_raw secret names1 names2 e1 e2 = true ->
  compare_raw secret names2 names1 e2 e1 = true.
Proof.
  assert (Hvar : forall p q x y,
    same_var p q x y = true -> same_var q p y x = true).
  { induction p as [|a p IH]; intros [|b q] x y; cbn; try discriminate.
    - now rewrite String.eqb_sym.
    - destruct (String.eqb a x), (String.eqb b y); auto. }
  revert e2 secret names1 names2.
  induction e1; intros [] secret names1 names2; cbn; try discriminate;
    destruct secret; intros; split_comparisons; build_comparisons;
    eauto; try (now rewrite String.eqb_sym);
    match goal with
    | H : Bool.eqb _ _ = true |- _ =>
        apply Bool.eqb_prop in H; subst; apply Bool.eqb_reflx
    end.
Qed.

Local Lemma fresh_length n : String.length (fresh n) = n.
Proof. induction n; cbn; congruence. Qed.

Local Lemma fresh_eqb n x :
  String.length x < n -> String.eqb (fresh n) x = false.
Proof.
  intro H. apply String.eqb_neq. intro Heq.
  rewrite <- Heq, fresh_length in H. lia.
Qed.

Local Ltac solve_name_bound :=
  repeat match goal with
  | H : Nat.max _ _ < _ |- _ => apply Nat.max_lub_lt_iff in H as [? ?]
  | |- Nat.max _ _ < _ => apply Nat.max_lub_lt_iff; split
  end; lia.

Local Lemma compare_insert_fresh e e' secret pre pre' names names' n n' :
  List.length pre = List.length pre' ->
  max_name e < n -> max_name e' < n' ->
  compare_raw secret (pre ++ names) (pre' ++ names') e e' =
  compare_raw secret (pre ++ fresh n :: names) (pre' ++ fresh n' :: names') e e'.
Proof.
  assert (Hvar : forall p q x y,
    List.length p = List.length q ->
    String.length x < n -> String.length y < n' ->
    same_var (p ++ names) (q ++ names') x y =
    same_var (p ++ fresh n :: names) (q ++ fresh n' :: names') x y).
  { induction p as [|a p IH]; intros [|b q] x y Hlen Hx Hy;
      cbn in *; try discriminate Hlen.
    - now rewrite !fresh_eqb.
    - rewrite (IH q x y) by congruence. reflexivity. }
  revert e' secret pre pre'.
  induction e; intros e' secret pre pre' Hlen Hleft Hright;
    destruct e'; cbn in Hleft, Hright |- *; try reflexivity;
    try rewrite Hvar by solve_name_bound;
    try rewrite (IHe _ _ pre pre') by (assumption || solve_name_bound);
    try rewrite (IHe1 _ _ pre pre') by (assumption || solve_name_bound);
    try rewrite (IHe2 _ _ pre pre') by (assumption || solve_name_bound);
    try rewrite (IHe3 _ _ pre pre') by (assumption || solve_name_bound);
    repeat multimatch goal with
    | IH : _ |- context [compare_raw ?s (?x :: pre ++ names) (?y :: pre' ++ names') ?a ?b] =>
      let Hunder := fresh "Hunder" in
      assert (Hunder : compare_raw s ((x :: pre) ++ names) ((y :: pre') ++ names') a b =
          compare_raw s ((x :: pre) ++ fresh n :: names) ((y :: pre') ++ fresh n' :: names') a b)
        by (apply IH; cbn; assumption || solve_name_bound);
      cbn [app] in Hunder; rewrite Hunder; clear Hunder
    end;
    reflexivity.
Qed.

Local Lemma compare_fresh e e' secret names names' n n' :
  max_name e < n -> max_name e' < n' ->
  compare_raw secret names names' e e' = true ->
  compare_raw secret (fresh n :: names) (fresh n' :: names') e e' = true.
Proof.
  intros H H' Heq.
  pose proof (compare_insert_fresh e e' secret [] [] names names' n n' eq_refl H H') as Hfresh.
  cbn [app] in Hfresh. now rewrite <- Hfresh.
Qed.

Local Lemma walk_compare e e' secret source source' target target' env env' m m' n n' :
  compare_raw secret source source' e e' = true ->
  max_name e < m -> max_name e' < m' ->
  (forall x, String.length x < m -> max_name (env x) < n) ->
  (forall x, String.length x < m' -> max_name (env' x) < n') ->
  (forall x y, String.length x < m -> String.length y < m' ->
    same_var source source' x y = true ->
    compare_raw secret target target' (env x) (env' y) = true) ->
  compare_raw secret target target' (walk env n e) (walk env' n' e') = true.
Proof.
  revert e' secret source source' target target' env env' m m' n n'.
  induction e; intros e' secret p q r t env env' m m' n n' H Hm Hm' Hn Hn' Henv.
  all: destruct e'; cbn [compare_raw] in H; try discriminate H.
  all: cbn [max_name] in Hm, Hm'.
  all: repeat match goal with
    | H : Nat.max _ _ < _ |- _ => apply Nat.max_lub_lt_iff in H as [? ?]
    end.
  all: cbn [walk compare_raw]; split_comparisons; build_comparisons.
  all: try assumption; try (apply Henv; assumption).
  all: try solve [eauto 3].
  all: match goal with
  | |- compare_raw _ (_ :: _) (_ :: _) (walk (shadow _ ?x _) _ ?a)
      (walk (shadow _ ?y _) _ ?b) = true =>
    match goal with
    | IH : forall e' secret source source' target target' env env' m m' n n', _ |- _ =>
      eapply (IH b secret (x :: p) (y :: q) _ _ _ _ m m'); [assumption | assumption | assumption | | |]
    end
  end.
  all: try solve [
    intros z Hz; unfold shadow; destruct (String.eqb z _);
    [cbn; rewrite fresh_length; lia |
     first [specialize (Hn z Hz); lia | specialize (Hn' z Hz); lia]]].
  all: intros u v Hu Hv Huv; cbn [same_var] in Huv; unfold shadow;
    match type of Huv with
    | (if String.eqb ?x u then String.eqb ?y v else _) = true =>
      rewrite (String.eqb_sym u x), (String.eqb_sym v y);
      destruct (String.eqb x u), (String.eqb y v); cbn in Huv;
      try discriminate Huv
    end.
  all: try solve [cbn; now rewrite !String.eqb_refl].
  all: apply compare_fresh; auto.
Qed.

Local Lemma subst_compare x y a a' e e' secret :
  compare_raw secret [x] [y] e e' = true ->
  compare_raw secret [] [] a a' = true ->
  compare_raw secret [] [] (subst x a e) (subst y a' e') = true.
Proof.
  intros Hbody Harg. unfold subst.
  eapply walk_compare with (m := S (max_name e)) (m' := S (max_name e'));
    [exact Hbody | lia | lia | | | ].
  - intros u Hu. destruct (String.eqb u x); cbn.
    + pose proof (Nat.le_max_l (max_name a) (max_name e)) as Hmax; lia.
    + pose proof (Nat.le_max_r (max_name a) (max_name e)) as Hmax; lia.
  - intros u Hu. destruct (String.eqb u y); cbn.
    + pose proof (Nat.le_max_l (max_name a') (max_name e')) as Hmax; lia.
    + pose proof (Nat.le_max_r (max_name a') (max_name e')) as Hmax; lia.
  - intros u v Hu Hv. cbn. rewrite (String.eqb_sym u x), (String.eqb_sym v y).
    destruct (String.eqb x u), (String.eqb y v); cbn; auto; try discriminate.
Qed.

Local Lemma ovalty_compare v1 v2 ty :
  ovalty v1 ty -> ovalty v2 ty -> v1 ≈ v2.
Proof.
  unfold indistinguishable.
  intros H. revert v2.
  induction H; intros u H'; inversion H'; subst; cbn;
    build_comparisons; eauto using compare_self.
Qed.

Local Lemma ovalty_type v ty : ovalty v ty -> otval ty.
Proof.
  intro H. induction H; try solve [constructor; assumption].
  constructor; destruct b; cbn in *; assumption.
Qed.

Local Lemma ovalty_value v ty : ovalty v ty -> oval v.
Proof.
  intro H. induction H; try solve [constructor; assumption].
  constructor; [|assumption].
  apply (ovalty_type _ _ (OTOSum _ _ _ _ H H0)).
Qed.

Local Lemma otval_compare ty :
  otval ty -> forall secret other, compare_raw secret [] [] ty other = true ->
  ty = other.
Proof.
  intro H. induction H; intros secret []; cbn; try discriminate;
    intro HC; split_comparisons; f_equal; eauto using Bool.eqb_prop.
Qed.

Local Lemma otval_transport t t' :
  otval t -> t ≈ t' -> otval t'.
Proof.
  intros H HC. apply (otval_compare _ H true) in HC. now subst.
Qed.

Local Fixpoint valid_boxes e : Prop :=
  match e with
  | EBoxedInj b ty v => ovalty (EBoxedInj b ty v) ty
  | EProd a b | ESum _ a b | EPi _ _ a b | EAbs _ _ a b
  | EApp a b | ELet _ a b | EPair a b | EInj _ _ a b =>
      valid_boxes a /\ valid_boxes b
  | EIte _ a b c | ECase _ _ _ a b c | EMux a b c =>
      valid_boxes a /\ valid_boxes b /\ valid_boxes c
  | EProj _ a | EFold _ a | EUnfold _ a | ESec a | ETape a => valid_boxes a
  | _ => True
  end.

Local Ltac destruct_checks :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.

Local Ltac use_boolean_equalities :=
  repeat match goal with
  | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H; subst
  end.

Local Lemma walk_reflects_valid_boxes e env n :
  valid_boxes (walk env n e) -> valid_boxes e.
Proof.
  revert env n.
  induction e; intros env n; cbn; intros; destruct_checks;
    repeat match goal with |- _ /\ _ => split end; eauto.
Qed.

Local Lemma opened_valid_boxes x a e :
  valid_boxes (subst x a e) -> valid_boxes e.
Proof. apply walk_reflects_valid_boxes. Qed.

Scheme boxes_typing_ind := Induction for typing Sort Prop
  with boxes_kinding_ind := Induction for kinding Sort Prop.
Combined Scheme boxes_ind from boxes_typing_ind, boxes_kinding_ind.

Local Lemma wval_compare v :
  wval v -> forall v', v ≈ v' -> valid_boxes v' -> wval v'.
Proof.
  unfold indistinguishable.
  intro Hv. induction Hv; intros v' HC Hv'; destruct v'; cbn [compare_raw valid_boxes] in *;
    try discriminate; split_comparisons; destruct_checks;
    use_boolean_equalities; try solve [econstructor; eauto].
  all: try match goal with
  | |- wval (EIte true ?a _ _) =>
      destruct a; cbn in *; try discriminate; apply WIf; eauto
  end.
  all: inversion Hv'; subst;
    constructor; eauto using ovalty_value;
    eapply ovalty_type; eassumption.
Qed.

Local Lemma woval_compare v :
  woval v -> forall v', v ≈ v' -> valid_boxes v' -> woval v'.
Proof.
  unfold indistinguishable.
  intro Hv. induction Hv; intros v' HC Hv'; destruct v'; cbn [compare_raw valid_boxes] in *;
    try discriminate; split_comparisons; destruct_checks;
    use_boolean_equalities; try solve [econstructor; eauto].
  all: try match goal with
  | |- woval (EIte true ?a _ _) =>
      destruct a; cbn in *; try discriminate; apply OWIf; eauto
  end.
  all: inversion Hv'; subst;
    constructor; eauto using ovalty_value;
    eapply ovalty_type; eassumption.
Qed.

Local Lemma oval_compare v :
  oval v -> forall v', v ≈ v' -> valid_boxes v' -> oval v'.
Proof.
  unfold indistinguishable.
  intro Hv. induction Hv; intros v' HC Hv'; destruct v'; cbn [compare_raw valid_boxes] in *;
    try discriminate; split_comparisons; destruct_checks;
    use_boolean_equalities; try solve [econstructor; eauto].
  all: now apply ovalty_value in Hv'.
Qed.

Local Lemma oval_is_wval e : oval e -> wval e.
Proof. intro H. induction H; constructor; assumption. Qed.

Local Lemma woval_is_wval e : woval e -> wval e.
Proof. intro H. induction H; constructor; assumption. Qed.

Local Lemma step_excludes_values Σ e e' :
  step Σ e e' -> (otval e -> False) /\ (wval e -> False).
Proof.
  intro Hstep. induction Hstep;
    try solve [split; inversion 1].
  - destruct H; split; inversion 1.
  - destruct IHHstep as [Hot Hw]; destruct H;
      split; inversion 1; subst; eauto;
      match goal with
      | H : wval (EBoxedLit _) |- _ => inversion H
      | H : wval (EIte true _ _ _) |- _ => inversion H; subst; eauto using WBoxedLit
      end.
Qed.

Inductive evaluation_position : expr -> expr -> Prop :=
| Here e : evaluation_position e e
| InContext frame e sub :
    ectx frame -> evaluation_position e sub -> evaluation_position (frame e) sub.

Local Definition ready_muxes_agree e :=
  forall bit v1 v2, evaluation_position e (EMux (EBoxedLit bit) v1 v2) ->
    wval v1 -> wval v2 -> v1 ≈ v2.

Local Lemma ready_muxes_in_context frame e :
  ectx frame -> ready_muxes_agree (frame e) -> ready_muxes_agree e.
Proof.
  intros Hframe Hsafe bit v1 v2 Hsub Hv1 Hv2.
  eapply Hsafe; [eapply InContext; eassumption | assumption | assumption].
Qed.

Local Ltac invert_comparison :=
  repeat multimatch goal with
  | H : compare_raw _ _ _ ?a ?b = true |- _ =>
    tryif is_var a then fail else
      is_var b; destruct b; cbn [compare_raw] in H; try discriminate H
  | H : (match ?r with
         | EFVar _ => _ | EGVar _ => _ | EUnitT => _ | EBool _ => _
         | EProd _ _ => _ | ESum _ _ _ => _ | EPi _ _ _ _ => _
         | EUnitV => _ | ELit _ => _ | EAbs _ _ _ _ => _
         | EApp _ _ => _ | ELet _ _ _ => _ | EIte _ _ _ _ => _
         | EPair _ _ => _ | EProj _ _ => _ | EInj _ _ _ _ => _
         | ECase _ _ _ _ _ _ => _ | EFold _ _ => _ | EUnfold _ _ => _
         | ESec _ => _ | ETape _ => _ | EMux _ _ _ => _
         | EBoxedLit _ => _ | EBoxedInj _ _ _ => _
         end) = true |- _ =>
      is_var r; destruct r; cbn [compare_raw] in H; try discriminate H
  | H : (_ && _)%bool = true |- _ =>
      apply Bool.andb_true_iff in H as [? ?]
  end;
  cbn [valid_boxes ready_muxes_agree] in *;
  destruct_checks; use_boolean_equalities.

Local Ltac split_selected_branch :=
  match goal with
  | |- compare_raw _ _ _ (if ?bit then _ else _) _ = true => destruct bit
  end.

Local Lemma step_matches Σ e e' :
  step Σ e e' ->
  forall r, e ≈ r -> valid_boxes e -> valid_boxes r -> ready_muxes_agree e ->
    exists r', step Σ r r' /\ e' ≈ r'.
Proof.
  unfold indistinguishable at 1.
  intro Hstep. induction Hstep; intros r Hcomp Hsource Hboxes Hmux;
    unfold indistinguishable in *.
  - invert_comparison.
    eexists; split.
    + apply SApp. eauto using wval_compare.
    + eapply subst_compare; eassumption.
  - invert_comparison.
    eexists; split.
    + apply SLet. eauto using wval_compare.
    + eapply subst_compare; eassumption.
  - invert_comparison.
    eexists; split; [apply SIf | split_selected_branch; assumption].
  - invert_comparison.
    eexists; split.
    + apply SCase. eauto using wval_compare.
    + split_selected_branch; eapply subst_compare; eassumption.
  - invert_comparison.
    eexists; split.
    + apply SProj; eauto using wval_compare.
    + split_selected_branch; assumption.
  - invert_comparison.
    eexists; split; [apply SUnfold; eauto using wval_compare | assumption].
  - invert_comparison.
    eexists; split; [eapply SFun; eassumption | apply compare_self].
  - invert_comparison.
    eexists; split.
    + eapply SOADT; eauto using wval_compare.
    + apply subst_compare; auto using compare_self.
  - invert_comparison.
    eexists; split; [apply SSec | reflexivity].
  - invert_comparison.
    match goal with
    | H : otval ?ω, Hc : compare_raw true [] [] ?ω ?ω' = true |- _ =>
        apply (otval_compare _ H true) in Hc; subst ω'
    end.
    eexists; split; [apply SOInj; eauto using oval_compare |].
    cbn [compare_raw]; apply compare_self.
  - invert_comparison.
    eexists; split; [apply SMux; eauto using wval_compare |].
    assert (Hbranches : v1 ≈ v2).
    { eapply (Hmux b); [constructor | assumption | assumption]. }
    destruct b, b0; cbn; eauto using compare_trans, compare_sym.
  - invert_comparison.
    assert (Hω1 : otval ω1) by eauto using ovalty_type.
    assert (Hω2 : otval ω2) by eauto using ovalty_type.
    assert (Hsum : otval (ESum true ω1 ω2)) by (constructor; assumption).
    repeat multimatch goal with
    | Ho : otval ?ω, Hc : compare_raw false [] [] ?ω ?ω' = true |- _ =>
        is_var ω'; apply (otval_compare _ Ho false) in Hc; subst ω'
    end.
    repeat match goal with
    | H : ovalty (EBoxedInj _ _ _) _ |- _ => inversion H; subst; clear H
    end.
    eexists; split.
    + eapply SOCase with (v1:=v1) (v2:=v2); eauto using ovalty_value.
    + cbn [compare_raw]; build_comparisons; try reflexivity;
      destruct b, b0; eapply subst_compare;
      try assumption; try apply compare_self;
      match goal with
      | |- compare_raw true [] [] ?a ?c = true =>
          change (a ≈ c); eapply ovalty_compare; eassumption
      end.
  - invert_comparison.
    eexists; split; [apply STapeOIf; eauto using woval_compare |].
    cbn [compare_raw]; build_comparisons; auto.
  - invert_comparison.
    eexists; split; [apply STapePair; eauto using woval_compare |].
    cbn [compare_raw]; build_comparisons; auto.
  - invert_comparison. eexists; split; [apply STapeUnitV | reflexivity].
  - invert_comparison. eexists; split; [apply STapeBoxedLit | reflexivity].
  - invert_comparison.
    match goal with
    | H : otval ?ω, Hc : compare_raw false [] [] ?ω ?ω' = true |- _ =>
        apply (otval_compare _ H false) in Hc; subst ω'
    end.
    eexists; split.
    + apply STapeBoxedInj; [assumption |].
      inversion Hboxes; subst; eauto using ovalty_value.
    + cbn [compare_raw]. apply compare_self.
  - destruct H; invert_comparison;
      eexists; split.
    all: try (lazymatch goal with
    | |- step ?sigma (EApp (EIte true (EBoxedLit ?secret) ?left ?right) ?v) _ =>
        eapply (SOIf sigma secret left right (fun h => EApp h v))
    | |- step ?sigma (ESec (EIte true (EBoxedLit ?secret) ?left ?right)) _ =>
        eapply (SOIf sigma secret left right (fun h => ESec h))
    | |- step ?sigma (EIte false (EIte true (EBoxedLit ?secret) ?left ?right) ?a ?c) _ =>
        eapply (SOIf sigma secret left right (fun h => EIte false h a c))
    | |- step ?sigma (EProj ?bit (EIte true (EBoxedLit ?secret) ?left ?right)) _ =>
        eapply (SOIf sigma secret left right (fun h => EProj bit h))
    | |- step ?sigma (ECase ?x ?y false (EIte true (EBoxedLit ?secret) ?left ?right) ?a ?c) _ =>
        eapply (SOIf sigma secret left right (fun h => ECase x y false h a c))
    | |- step ?sigma (EUnfold ?f (EIte true (EBoxedLit ?secret) ?left ?right)) _ =>
        eapply (SOIf sigma secret left right (fun h => EUnfold f h))
    end; eauto using lectx, wval_compare).
    all: cbn [compare_raw]; build_comparisons;
      auto using String.eqb_refl, Bool.eqb_reflx.
  - pose proof (ready_muxes_in_context _ _ H Hmux) as Hinner.
    destruct H; invert_comparison.
    all: let original := constr:(e') in
    let sigma := constr:(Σ) in
    let lift_step context rhs :=
      destruct (IHHstep rhs) as [r' [Hr' Hc']]; try assumption;
      eexists; split;
      [eapply (SCtx sigma context); [constructor; eauto using wval_compare, otval_transport | exact Hr']
      | cbn [compare_raw]; build_comparisons; auto using String.eqb_refl, Bool.eqb_reflx]
    in lazymatch goal with
    | |- exists out, step sigma (EProd ?a ?b) out /\
          compare_raw true [] [] (EProd original _) out = true =>
        lift_step (fun h => EProd h b) a
    | |- exists out, step sigma (EProd ?a ?b) out /\
          compare_raw true [] [] (EProd _ original) out = true =>
        lift_step (fun h => EProd a h) b
    | |- exists out, step sigma (ESum true ?a ?b) out /\
          compare_raw true [] [] (ESum true original _) out = true =>
        lift_step (fun h => ESum true h b) a
    | |- exists out, step sigma (ESum true ?a ?b) out /\
          compare_raw true [] [] (ESum true _ original) out = true =>
        lift_step (fun h => ESum true a h) b
    | |- exists out, step sigma (EApp ?a ?b) out /\
          compare_raw true [] [] (EApp original _) out = true =>
        lift_step (fun h => EApp h b) a
    | |- exists out, step sigma (EApp ?a ?b) out /\
          compare_raw true [] [] (EApp _ original) out = true =>
        lift_step (fun h => EApp a h) b
    | |- exists out, step sigma (ELet ?x ?a ?b) out /\
          compare_raw true [] [] (ELet _ original _) out = true =>
        lift_step (fun h => ELet x h b) a
    | |- exists out, step sigma (ESec ?a) out /\
          compare_raw true [] [] (ESec original) out = true =>
        lift_step (fun h => ESec h) a
    | |- exists out, step sigma (EIte ?l ?a ?b ?c) out /\
          compare_raw true [] [] (EIte ?l original _ _) out = true =>
        lift_step (fun h => EIte l h b c) a
    | |- exists out, step sigma (EIte true ?a ?b ?c) out /\
          compare_raw true [] [] (EIte true _ original _) out = true =>
        lift_step (fun h => EIte true a h c) b
    | |- exists out, step sigma (EIte true ?a ?b ?c) out /\
          compare_raw true [] [] (EIte true _ _ original) out = true =>
        lift_step (fun h => EIte true a b h) c
    | |- exists out, step sigma (EPair ?a ?b) out /\
          compare_raw true [] [] (EPair original _) out = true =>
        lift_step (fun h => EPair h b) a
    | |- exists out, step sigma (EPair ?a ?b) out /\
          compare_raw true [] [] (EPair _ original) out = true =>
        lift_step (fun h => EPair a h) b
    | |- exists out, step sigma (EProj ?bit ?a) out /\
          compare_raw true [] [] (EProj _ original) out = true =>
        lift_step (fun h => EProj bit h) a
    | |- exists out, step sigma (EInj ?l ?bit ?a ?b) out /\
          compare_raw true [] [] (EInj ?l _ _ original) out = true =>
        lift_step (fun h => EInj l bit a h) b
    | |- exists out, step sigma (EInj true ?bit ?a ?b) out /\
          compare_raw true [] [] (EInj true _ original _) out = true =>
        lift_step (fun h => EInj true bit h b) a
    | |- exists out, step sigma (ECase ?x ?y ?l ?a ?b ?c) out /\
          compare_raw true [] [] (ECase _ _ ?l original _ _) out = true =>
        lift_step (fun h => ECase x y l h b c) a
    | |- exists out, step sigma (EFold ?x ?a) out /\
          compare_raw true [] [] (EFold _ original) out = true =>
        lift_step (fun h => EFold x h) a
    | |- exists out, step sigma (EUnfold ?x ?a) out /\
          compare_raw true [] [] (EUnfold _ original) out = true =>
        lift_step (fun h => EUnfold x h) a
    | |- exists out, step sigma (ETape ?a) out /\
          compare_raw true [] [] (ETape original) out = true =>
        lift_step (fun h => ETape h) a
    | |- exists out, step sigma (EMux ?a ?b ?c) out /\
          compare_raw true [] [] (EMux original _ _) out = true =>
        lift_step (fun h => EMux h b c) a
    | |- exists out, step sigma (EMux ?a ?b ?c) out /\
          compare_raw true [] [] (EMux _ original _) out = true =>
        lift_step (fun h => EMux a h c) b
    | |- exists out, step sigma (EMux ?a ?b ?c) out /\
          compare_raw true [] [] (EMux _ _ original) out = true =>
        lift_step (fun h => EMux a b h) c
    end.
Qed.

Local Lemma oadt_name_stuck Σ X x τ τ' e :
  Σ !! X = Some (DOADT x τ τ') -> step Σ (EGVar X) e -> False.
Proof.
  intros Hlookup Hstep. inversion Hstep; subst; try congruence.
  all: match goal with
  | H : ectx _ |- _ => destruct H; discriminate
  | H : lectx _ |- _ => destruct H; discriminate
  end.
Qed.

Local Lemma steps_agree Σ e e1 e2 :
  step Σ e e1 -> step Σ e e2 -> e1 ≈ e2.
Proof.
  unfold indistinguishable.
  intros Hstep. revert e2.
  induction Hstep; intros r Hr;
    try match goal with H : ectx _ |- _ => destruct H end;
    try match goal with H : lectx _ |- _ => destruct H end;
    inversion Hr; subst; clear Hr;
    try match goal with H : ectx _ |- _ => destruct H end;
    try match goal with H : lectx _ |- _ => destruct H end;
    repeat match goal with
    | H : @eq expr _ _ |- _ => inversion H; subst; clear H
    end;
    try solve [apply compare_self];
    try solve [
      match goal with
      | H : step Σ _ _ |- _ =>
        destruct (step_excludes_values _ _ _ H) as [Htype Hval];
        exfalso; solve [apply Htype; eauto using otval | apply Hval; eauto using wval]
      end];
    try solve [
      match goal with
      | Ha : Σ !! _ = Some _, Hb : Σ !! _ = Some _ |- _ =>
        rewrite Ha in Hb; inversion Hb; subst; apply compare_self
      end];
    cbn [compare_raw]; build_comparisons;
    eauto using compare_self, String.eqb_refl, Bool.eqb_reflx.
  all: try solve [exfalso; eapply oadt_name_stuck; eassumption].
  all: try solve [
    match goal with
    | H : step ?sigma _ _ |- _ =>
      exfalso; apply (proj2 (step_excludes_values _ _ _ H));
      eauto using wval, otval, ovalty_type, woval_is_wval, oval_is_wval
    end].
  all: try solve [
    split_selected_branch; try apply compare_self;
    apply subst_compare; try apply compare_self;
    match goal with
    | |- compare_raw true [] [] ?a ?c = true =>
        change (a ≈ c); eapply ovalty_compare; eassumption
    end].
Qed.

Local Lemma trace_indistinguishable_from_steps Σ (invariant : expr -> Prop) :
  (forall e e', invariant e -> step Σ e e' -> invariant e') ->
  (forall e r e', invariant e -> invariant r -> e ≈ r -> step Σ e e' ->
    (exists r', step Σ r r') /\
    (forall r', step Σ r r' -> e' ≈ r')) ->
  forall e r, invariant e -> invariant r -> e ≈ r ->
    trace_indistinguishable Σ e r.
Proof.
  intros Hpres Hmatch e r He Hr Hcomp n e' Htrace.
  revert r He Hr Hcomp.
  induction Htrace as [e | n e next e' Hstep Htrace IH];
    intros r He Hr Hcomp.
  - split.
    + exists r. constructor.
    + intros r' Hr'. inversion Hr'; subst; assumption.
  - destruct (Hmatch e r next He Hr Hcomp Hstep) as [[rnext Hrstep] Hall].
    split.
    + destruct (IH rnext (Hpres _ _ He Hstep) (Hpres _ _ Hr Hrstep)
        (Hall _ Hrstep)) as [[r' Htail] _].
      exists r'. econstructor; eassumption.
    + intros r' Hr'.
      inversion Hr' as [|? ? head ? Hhead Htail]; subst.
      destruct (IH head (Hpres _ _ He Hstep) (Hpres _ _ Hr Hhead)
        (Hall _ Hhead)) as [_ Hresults].
      now apply Hresults.
Qed.

Local Lemma trace_indistinguishable_from_invariant Σ
    (invariant : expr -> Prop) :
  (forall e, invariant e -> valid_boxes e /\ ready_muxes_agree e) ->
  (forall e e', invariant e -> step Σ e e' -> invariant e') ->
  forall e r, invariant e -> invariant r -> e ≈ r ->
    trace_indistinguishable Σ e r.
Proof.
  intros Hinvariant Hpres.
  apply (trace_indistinguishable_from_steps Σ invariant Hpres).
  intros e r e' He Hr Hcomp Hstep.
  destruct (Hinvariant e He) as [Hboxes Hmux].
  destruct (Hinvariant r Hr) as [Hrboxes _].
  destruct (step_matches _ _ _ Hstep _ Hcomp Hboxes Hrboxes Hmux)
    as [r' [Hrstep Hresult]].
  split.
  - exists r'. exact Hrstep.
  - intros s Hs.
    eapply compare_trans; [exact Hresult |].
    exact (steps_agree _ _ _ _ Hrstep Hs).
Qed.

(* Finite observations of the concrete computation, including type heads.
   A function observation records the finite set of argument observations
   that suffices to obtain a result observation. *)
Inductive type_head :=
| HeadUnit
| HeadBool (label : bool)
| HeadProduct
| HeadSum (label : bool)
| HeadPi (label : bool)
| HeadADT (name : atom).

Inductive observation :=
| TypeHead (head : type_head)
| TypeField (side : bool) (field : observation)
| PiBody (arguments : list observation) (result : observation)
| UnitResult
| BoolResult (bit : bool)
| PairField (side : bool) (field : observation)
| SumTag (tag : bool)
| SumField (tag : bool) (field : observation)
| Call (arguments : list observation) (result : observation).

Local Definition observations := observation -> Prop.
Local Definition observation_env := atom -> observations.
Local Definition obs_incl (a b : observations) := forall o, a o -> b o.
Local Definition env_incl (a b : observation_env) := forall x, obs_incl (a x) (b x).
Local Definition env_set (env : observation_env) x (value : observations) : observation_env :=
  fun y => if String.eqb y x then value else env y.
Local Definition empty_env : observation_env := fun _ _ => False.

Local Definition observe_fields (constructor : bool -> observation -> observation)
    (l r : observations) : observations :=
  fun o => match o with
    | TypeField b t => constructor b t = o /\ (if b then l else r) t
    | PairField b t => constructor b t = o /\ (if b then l else r) t
    | _ => False
    end.

Local Fixpoint observe (globals env : observation_env) (e : expr) : observations :=
  fun o => match e with
  | EFVar x => env x o
  | EGVar x => globals x o
  | EUnitT => o = TypeHead HeadUnit
  | EBool l => o = TypeHead (HeadBool l)
  | EProd a b | ESum _ a b =>
      (match e with
       | EProd _ _ => o = TypeHead HeadProduct
       | ESum l _ _ => o = TypeHead (HeadSum l)
       | _ => False
       end) \/ observe_fields TypeField
         (observe globals env a) (observe globals env b) o
  | EPi x l a b =>
      match o with
      | TypeHead h => h = HeadPi l
      | TypeField true t => observe globals env a t
      | PiBody ds t => observe globals (env_set env x (fun d => In d ds)) b t
      | _ => False
      end
  | EUnitV => o = UnitResult
  | ELit b | EBoxedLit b => o = BoolResult b
  | EAbs x _ _ e =>
      match o with
      | Call ds t => observe globals (env_set env x (fun d => In d ds)) e t
      | _ => False
      end
  | EApp f a =>
      exists ds, observe globals env f (Call ds o) /\
        Forall (observe globals env a) ds
  | ELet x a b =>
      exists ds, Forall (observe globals env a) ds /\
        observe globals (env_set env x (fun d => In d ds)) b o
  | EIte _ c t f | EMux c t f =>
      exists b, observe globals env c (BoolResult b) /\
        observe globals env (if b then t else f) o
  | EPair a b => observe_fields PairField
           (observe globals env a) (observe globals env b) o
  | EProj s p => observe globals env p (PairField s o)
  | EInj _ b _ v =>
      match o with
      | SumTag tag => tag = b
      | SumField tag d => tag = b /\ observe globals env v d
      | _ => False
      end
  | EBoxedInj b _ v =>
      match o with
      | SumTag tag => tag = b
      | SumField tag d => tag = b /\ observe globals empty_env v d
      | _ => False
      end
  | ECase x y _ c t f =>
      exists b ds, observe globals env c (SumTag b) /\
        Forall (fun d => observe globals env c (SumField b d)) ds /\
        (if b then observe globals (env_set env x (fun d => In d ds)) t o
         else observe globals (env_set env y (fun d => In d ds)) f o)
  | EFold _ a | EUnfold _ a | ESec a | ETape a => observe globals env a o
  end.

Local Lemma env_set_incl env env' x value value' :
  env_incl env env' -> obs_incl value value' ->
  env_incl (env_set env x value) (env_set env' x value').
Proof.
  intros Henv Hval y o H. unfold env_set, env_incl, obs_incl in *.
  destruct (String.eqb y x); auto.
Qed.

Local Lemma obs_incl_refl v : obs_incl v v.
Proof. firstorder. Qed.

Local Lemma env_incl_refl env : env_incl env env.
Proof. firstorder. Qed.

Local Definition env_incl_within limit (a b : observation_env) :=
  forall x, String.length x <= limit -> obs_incl (a x) (b x).

Local Lemma env_set_incl_within n env env' x v :
  env_incl_within n env env' ->
  env_incl_within n (env_set env x v) (env_set env' x v).
Proof.
  intros H y Hy t. unfold env_set. destruct (String.eqb y x).
  - trivial.
  - apply H, Hy.
Qed.

Local Lemma observe_monotone_within e g g' env env' n :
  max_name e <= n -> env_incl g g' -> env_incl_within n env env' ->
  obs_incl (observe g env e) (observe g' env' e).
Proof.
  unfold obs_incl.
  revert g g' env env'.
  induction e; intros g g' env env' Hsize Hg He o Ho; cbn [observe max_name] in *;
    repeat match goal with
    | H : Nat.max _ _ <= _ |- _ => apply Nat.max_lub_iff in H as [? ?]
    end;
    try solve [eauto].
  all: try solve [eapply He; eassumption | exact (Hg _ _ Ho)].
  all: try solve [
    unfold observe_fields in *; destruct o; cbn in *;
    try match goal with H : context [if ?b then _ else _] |- _ => destruct b end;
    intuition eauto using env_set_incl_within, env_incl_refl;
    eapply IHe2; try eassumption; intros z Hz; apply obs_incl_refl].
  - destruct Ho as [i [Hfirst Hsecond]]; exists i; split.
    + eauto.
    + eapply Forall_impl; [exact Hsecond | eauto].
  - destruct Ho as [i [Hfirst Hsecond]]; exists i; split.
    + eapply Forall_impl; [exact Hfirst | eauto].
    + eapply IHe2; [assumption | exact Hg | apply env_set_incl_within; exact He | exact Hsecond].
  - destruct Ho as [d [Hfirst Hsecond]], d; [exists true | exists false]; cbn in *; eauto.
  - destruct Ho as [d [ds [Htag [Hpayload Hbranch]]]].
    exists d, ds. repeat split.
    + eauto.
    + eapply Forall_impl; [exact Hpayload | eauto].
    + destruct d; cbn in *.
      * eapply IHe2; [assumption | exact Hg | apply env_set_incl_within; exact He | exact Hbranch].
      * eapply IHe3; [assumption | exact Hg | apply env_set_incl_within; exact He | exact Hbranch].
  - destruct Ho as [d [Hfirst Hsecond]], d; [exists true | exists false]; cbn in *; eauto.
Qed.

Local Lemma observe_monotone e g g' env env' :
  env_incl g g' -> env_incl env env' ->
  obs_incl (observe g env e) (observe g' env' e).
Proof.
  intros Hg He. eapply observe_monotone_within with (n:=max_name e).
  - reflexivity.
  - exact Hg.
  - intros x _. exact (He x).
Qed.

Section DirectedObservations.
  Context {index : Type} (below : index -> index -> Prop).
  Context (initial : index) (merge : index -> index -> index).
  Context (merge_left : forall i j, below i (merge i j)).
  Context (merge_right : forall i j, below j (merge i j)).

  Local Definition increasing (family : index -> observation_env) :=
    forall i j, below i j -> env_incl (family i) (family j).

  Local Definition covers (whole : observation_env) (family : index -> observation_env) :=
    forall x o, whole x o -> exists i, family i x o.

  Local Lemma set_increasing family x v :
    increasing family -> increasing (fun i => env_set (family i) x v).
  Proof.
    intros H i j Hij. apply env_set_incl; auto using obs_incl_refl.
  Qed.

  Local Lemma set_covers whole family x v :
    covers whole family ->
    covers (env_set whole x v) (fun i => env_set (family i) x v).
  Proof.
    intros H y o Hval. unfold env_set in *. destruct (String.eqb y x).
    - now exists initial.
    - apply H. exact Hval.
  Qed.

  Local Lemma merge_observed_list p (q : index -> observations) args :
    Forall p args ->
    (forall o, p o -> exists i, q i o) ->
    (forall i j, below i j -> obs_incl (q i) (q j)) ->
    exists i, Forall (q i) args.
  Proof.
    intros Hargs Hcover Hmono. induction Hargs as [|o args Ho Hargs IH].
    - exists initial. constructor.
    - destruct (Hcover o Ho) as [i Hi].
      destruct IH as [j Hj].
      exists (merge i j). constructor.
      + eapply Hmono; [apply merge_left | exact Hi].
      + eapply Forall_impl; [exact Hj |].
        intros t Ht. eapply Hmono; [apply merge_right | exact Ht].
  Qed.

  Local Lemma observe_covered e g env gs es :
    increasing gs -> increasing es -> covers g gs -> covers env es ->
    forall o, observe g env e o -> exists i, observe (gs i) (es i) e o.
  Proof.
    revert g env es.
    induction e; intros g env es Hgs Hes Hcg Hce o Ho; cbn [observe] in *.
    - eapply Hce; exact Ho.
    - eapply Hcg; exact Ho.
    - now exists initial.
    - now exists initial.
    - destruct Ho as [H | H]; [now exists initial; left |].
      destruct o; cbn [observe_fields] in *; try contradiction.
      + destruct H as [Heq Hval]. destruct side.
        * destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
          now exists i; right.
        * destruct (IHe2 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
          now exists i; right.
      + destruct H as [Heq _]. discriminate Heq.
    - destruct Ho as [H | H]; [now exists initial; left |].
      destruct o; cbn [observe_fields] in *; try contradiction.
      + destruct H as [Heq Hval]. destruct side.
        * destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
          now exists i; right.
        * destruct (IHe2 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
          now exists i; right.
      + destruct H as [Heq _]. discriminate Heq.
    - destruct o; try contradiction.
      + now exists initial.
      + destruct side; try contradiction. eauto.
      + eapply IHe2; eauto using set_increasing, set_covers.
    - now exists initial.
    - now exists initial.
    - destruct o; try contradiction.
      eapply IHe2; eauto using set_increasing, set_covers.
    - destruct Ho as [ds [Hf Ha]].
      destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hf) as [i Hi].
      assert (Hsupport : exists j, Forall (fun t => observe (gs j) (es j) e2 t) ds).
      { eapply merge_observed_list; [exact Ha | eauto |].
        intros j k Hjk. apply observe_monotone; auto. }
      destruct Hsupport as [j Hj]; exists (merge i j), ds. split.
      + eapply observe_monotone; [apply Hgs, merge_left | apply Hes, merge_left | exact Hi].
      + eapply Forall_impl; [exact Hj |].
        intros t Ht.
        eapply observe_monotone; [apply Hgs, merge_right | apply Hes, merge_right | exact Ht].
    - destruct Ho as [ds [Ha Hb]].
      assert (Hsupport : exists i, Forall (fun t => observe (gs i) (es i) e1 t) ds).
      { eapply merge_observed_list; [exact Ha | eauto |].
        intros i j Hij. apply observe_monotone; auto. }
      destruct Hsupport as [i Hi].
      destruct (IHe2 g (env_set env x (fun t => In t ds))
        (fun i => env_set (es i) x (fun t => In t ds)) Hgs
        (set_increasing _ _ _ Hes) Hcg (set_covers _ _ _ _ Hce) _ Hb) as [j Hj].
      exists (merge i j), ds; split.
      + eapply Forall_impl; [exact Hi |].
        intros t Ht.
        eapply observe_monotone; [apply Hgs, merge_left | apply Hes, merge_left | exact Ht].
      + eapply observe_monotone; [apply Hgs, merge_right | | exact Hj].
        eapply env_set_incl; [apply Hes, merge_right | apply obs_incl_refl].
    - destruct Ho as [d [Hc Hbranch]].
      destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hc) as [i Hi].
      assert (Hb : exists j, observe (gs j) (es j) (if d then e2 else e3) o).
      { destruct d; eauto. }
      destruct Hb as [j Hj]. exists (merge i j), d; split.
      + eapply observe_monotone; [apply Hgs, merge_left | apply Hes, merge_left | exact Hi].
      + eapply observe_monotone; [apply Hgs, merge_right | apply Hes, merge_right | exact Hj].
    - destruct o; cbn [observe_fields] in *; try contradiction.
      + destruct Ho as [Heq _]. discriminate Heq.
      + destruct Ho as [Heq Hval]. destruct side.
        * destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
          now exists i.
        * destruct (IHe2 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
          now exists i.
    - eauto.
    - destruct o; try contradiction.
      + now exists initial.
      + destruct Ho as [Heq Hval].
        destruct (IHe2 g env es Hgs Hes Hcg Hce _ Hval) as [i Hi].
        now exists i.
    - destruct Ho as [d [ds [Hc [Ha Hb]]]].
      destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hc) as [i Hi].
      assert (Hsupport : exists j, Forall (fun t => observe (gs j) (es j) e1 (SumField d t)) ds).
      { eapply merge_observed_list; [exact Ha | eauto |].
        intros j k Hjk t Ht. eapply observe_monotone; eauto. }
      destruct Hsupport as [j Hj].
      assert (Hresult : exists k,
        if d then observe (gs k) (env_set (es k) x (fun t => In t ds)) e2 o
             else observe (gs k) (env_set (es k) y (fun t => In t ds)) e3 o).
      { destruct d; cbn in *.
        - eapply IHe2; eauto using set_increasing, set_covers.
        - eapply IHe3; eauto using set_increasing, set_covers. }
      destruct Hresult as [k Hk]. exists (merge i (merge j k)), d, ds.
      repeat split.
      + eapply observe_monotone; [apply Hgs, merge_left | apply Hes, merge_left | exact Hi].
      + eapply Forall_impl; [exact Hj |].
        intros t Ht.
        eapply observe_monotone; [apply Hgs, merge_right | apply Hes, merge_right |].
        eapply observe_monotone; [apply Hgs, merge_left | apply Hes, merge_left | exact Ht].
      + destruct d; cbn in *;
        eapply observe_monotone;
        [apply Hgs, merge_right | eapply env_set_incl; [apply Hes, merge_right | apply obs_incl_refl] | |
         apply Hgs, merge_right | eapply env_set_incl; [apply Hes, merge_right | apply obs_incl_refl] |];
        eapply observe_monotone;
        [apply Hgs, merge_right | eapply env_set_incl; [apply Hes, merge_right | apply obs_incl_refl] | exact Hk |
         apply Hgs, merge_right | eapply env_set_incl; [apply Hes, merge_right | apply obs_incl_refl] | exact Hk].
    - eauto.
    - eauto.
    - eauto.
    - eauto.
    - destruct Ho as [d [Hc Hbranch]].
      destruct (IHe1 g env es Hgs Hes Hcg Hce _ Hc) as [i Hi].
      assert (Hb : exists j, observe (gs j) (es j) (if d then e2 else e3) o).
      { destruct d; eauto. }
      destruct Hb as [j Hj]. exists (merge i j), d; split.
      + eapply observe_monotone; [apply Hgs, merge_left | apply Hes, merge_left | exact Hi].
      + eapply observe_monotone; [apply Hgs, merge_right | apply Hes, merge_right | exact Hj].
    - now exists initial.
    - destruct o; try contradiction.
      + now exists initial.
      + destruct Ho as [Heq Hval].
        assert (Hempty : covers empty_env (fun _ => empty_env)) by (intros z t H; contradiction).
        assert (Hconst : increasing (fun _ => empty_env)) by
          (intros j k Hjk; apply env_incl_refl).
        destruct (IHe2 g empty_env (fun _ => empty_env) Hgs Hconst Hcg Hempty _ Hval) as [i Hi].
        now exists i.
  Qed.
End DirectedObservations.

Local Definition obs_equiv (a b : observations) := forall o, a o <-> b o.
Local Definition env_equiv (a b : observation_env) := forall x, obs_equiv (a x) (b x).

Local Lemma env_set_equiv es es' x a a' :
  env_equiv es es' -> obs_equiv a a' ->
  env_equiv (env_set es x a) (env_set es' x a').
Proof.
  intros He Ha y o. unfold env_set. destruct (String.eqb y x).
  - apply Ha.
  - apply He.
Qed.

Local Lemma observe_env_equiv g e env env' :
  env_equiv env env' -> obs_equiv (observe g env e) (observe g env' e).
Proof.
  intros H o. split; eapply observe_monotone; [apply env_incl_refl | | apply env_incl_refl |].
  all: intros x t; apply H.
Qed.

Local Lemma observe_ignore_fresh g e env x v :
  max_name e < String.length x ->
  obs_equiv (observe g (env_set env x v) e) (observe g env e).
Proof.
  intros Hlen o.
  assert (Hdifferent : forall y, String.length y <= max_name e ->
      String.eqb y x = false).
  { intros y Hle. apply String.eqb_neq. intro Heq. subst. lia. }
  split; intro Ho.
  - eapply observe_monotone_within with (n:=max_name e);
      [reflexivity | apply env_incl_refl | | exact Ho].
    intros y Hle t. unfold env_set. now rewrite Hdifferent.
  - eapply observe_monotone_within with (n:=max_name e);
      [reflexivity | apply env_incl_refl | | exact Ho].
    intros y Hle t. unfold env_set. now rewrite Hdifferent.
Qed.

Local Definition observation_support (v : observations) := { ds : list observation | Forall v ds }.

Local Definition append_support v (a b : observation_support v) : observation_support v.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists (a ++ b). apply Forall_app; auto.
Defined.

Local Lemma observe_full_binding g env x v e o :
  observe g (env_set env x v) e o <->
  exists ds, Forall v ds /\ observe g (env_set env x (fun t => In t ds)) e o.
Proof.
  split.
  - intro H.
    set (es := fun d : observation_support v =>
      env_set env x (fun t => In t (proj1_sig d))).
    assert (Hmono : increasing (fun a b : observation_support v =>
        forall t, In t (proj1_sig a) -> In t (proj1_sig b)) es).
    { intros a b Hab. apply env_set_incl; [apply env_incl_refl | exact Hab]. }
    assert (Hcovers : covers (env_set env x v) es).
    { intros y t Ht. unfold es, env_set in *. destruct (String.eqb y x).
      - assert (Hsingleton : Forall v [t]) by (constructor; [exact Ht | constructor]).
        exists (exist _ [t] Hsingleton). cbn. auto.
      - assert (Hempty : Forall v []) by constructor.
        now exists (exist _ [] Hempty). }
    assert (Hboth : forall a b : observation_support v,
      (forall t, In t (proj1_sig a) -> In t (proj1_sig (append_support _ a b))) /\
      (forall t, In t (proj1_sig b) -> In t (proj1_sig (append_support _ a b)))).
    { intros [a Ha] [b Hb]. cbn. split; intros; apply in_or_app; auto. }
    assert (Hempty : Forall v []) by constructor.
    destruct (observe_covered (fun p q : observation_support v => forall t, In t (proj1_sig p) -> In t (proj1_sig q)) (exist _ [] Hempty) (append_support v)
      (fun (p q : observation_support v) => proj1 (Hboth p q)) (fun (p q : observation_support v) => proj2 (Hboth p q))
      e g (env_set env x v) (fun _ => g) es) with (o:=o) as [[ds Hds] Hresult].
    + intros i j Hij. apply env_incl_refl.
    + exact Hmono.
    + intros y t Ht. now exists (exist _ [] Hempty).
    + exact Hcovers.
    + exact H.
    + exists ds. exact (conj Hds Hresult).
  - intros [ds [Hds Hresult]].
    eapply observe_monotone; [apply env_incl_refl | | exact Hresult].
    apply env_set_incl; [apply env_incl_refl |].
    exact (proj1 (List.Forall_forall _ _) Hds).
Qed.

Local Definition global_layer (Σ : gctx) (g : observation_env) : observation_env :=
  fun x o =>
    match Σ !! x with
    | Some (DADT _) => o = TypeHead (HeadADT x)
    | Some (DFun _ e) => observe g empty_env e o
    | Some (DOADT y _ e) =>
        match o with
        | Call ds t => observe g (env_set empty_env y (fun u => In u ds)) e t
        | _ => False
        end
    | None => False
    end.

Local Fixpoint global_level Σ n : observation_env :=
  match n with
  | O => empty_env
  | S k => global_layer Σ (global_level Σ k)
  end.

Local Definition global_observations Σ : observation_env :=
  fun x o => exists n, global_level Σ n x o.

Local Lemma global_layer_monotone Σ g g' :
  env_incl g g' -> env_incl (global_layer Σ g) (global_layer Σ g').
Proof.
  intros H x o. unfold global_layer. destruct (Σ !! x) as [[]|]; try tauto.
  - eapply observe_monotone; [exact H | apply env_incl_refl].
  - destruct o; try tauto. eapply observe_monotone; [exact H | apply env_incl_refl].
Qed.

Local Lemma global_level_increasing Σ :
  increasing le (global_level Σ).
Proof.
  intros i j Hij. induction Hij as [|j Hij IH].
  - apply env_incl_refl.
  - intros x o H. eapply IH in H.
    clear i Hij IH. revert x o H.
    induction j; cbn.
    + contradiction.
    + eapply global_layer_monotone. exact IHj.
Qed.

Local Lemma global_observations_unfold Σ :
  env_equiv (global_observations Σ) (global_layer Σ (global_observations Σ)).
Proof.
  intros x o. split.
  - intros [[|i] Hi]; [contradiction |].
    eapply global_layer_monotone; [|exact Hi].
    intros y d Hd. now exists i.
  - unfold global_layer.
    destruct (Σ !! x) as [D|] eqn:Hx; [destruct D as [τ | T body | z τ body] | tauto].
    + intro Ho. exists 1. cbn [global_level]. unfold global_layer. now rewrite Hx.
    + intro Ho.
      destruct (observe_covered le O Nat.max Nat.le_max_l Nat.le_max_r
        body (global_observations Σ) empty_env (global_level Σ) (fun _ => empty_env))
        with (o:=o) as [i Hi];
        try solve [apply global_level_increasing | intros j k Hjk; apply env_incl_refl
                   | intros y t Ht; exact Ht | intros y t Ht; contradiction | exact Ho].
      exists (S i). cbn [global_level]. unfold global_layer. now rewrite Hx.
    + destruct o; try tauto. intro Ho.
      set (local := env_set empty_env z (fun u => In u arguments)) in *.
      destruct (observe_covered le O Nat.max Nat.le_max_l Nat.le_max_r
        body (global_observations Σ) local (global_level Σ) (fun _ => local))
        with (o:=o) as [i Hi];
        try solve [apply global_level_increasing | intros j k Hjk; apply env_incl_refl
                   | intros y t Ht; exact Ht | intros y t Ht; now exists O | exact Ho].
      exists (S i). cbn [global_level]. unfold global_layer. now rewrite Hx.
Qed.

Local Lemma obs_equiv_Forall (a b : observations) ds :
  obs_equiv a b -> (Forall a ds <-> Forall b ds).
Proof.
  intro H. split; intro Hall;
    eapply Forall_impl; [exact Hall | | exact Hall |]; intros t; apply H.
Qed.

Local Lemma obs_equiv_trans (a b c : observations) :
  obs_equiv a b -> obs_equiv b c -> obs_equiv a c.
Proof. intros Hab Hbc t. transitivity (b t); auto. Qed.

Local Lemma obs_equiv_sym (a b : observations) : obs_equiv a b -> obs_equiv b a.
Proof. intros Hab t. symmetry. apply Hab. Qed.

Local Lemma obs_equiv_refl a : obs_equiv a a.
Proof. intros t. reflexivity. Qed.

Local Definition substitution_bounds (repl : atom -> expr) limit count :=
  forall y, String.length y < limit -> max_name (repl y) < count.

Local Definition observation_substitution g src dst (repl : atom -> expr) limit :=
  forall y, String.length y < limit -> obs_equiv (src y) (observe g dst (repl y)).

Local Lemma shadow_bounds repl limit count z :
  substitution_bounds repl limit count ->
  substitution_bounds (shadow repl z (fresh count)) limit (S count).
Proof.
  intros H y Hy. unfold shadow. destruct (String.eqb y z).
  - cbn [max_name]. rewrite fresh_length. lia.
  - specialize (H y Hy). lia.
Qed.

Local Lemma shadow_observation_substitution g src dst repl limit count z v :
  substitution_bounds repl limit count ->
  observation_substitution g src dst repl limit ->
  observation_substitution g (env_set src z v) (env_set dst (fresh count) v)
    (shadow repl z (fresh count)) limit.
Proof.
  intros Hbounds Henv y Hy. unfold shadow, env_set at 1.
  destruct (String.eqb y z) eqn:Heq.
  - change (obs_equiv v (env_set dst (fresh count) v (fresh count))).
    unfold env_set. now rewrite String.eqb_refl.
  - eapply obs_equiv_trans; [apply Henv; exact Hy |].
    apply obs_equiv_sym, observe_ignore_fresh.
    rewrite fresh_length. now apply Hbounds.
Qed.

Local Ltac introduce_observation_ih g src dst repl limit count Hbound Henv :=
  repeat match goal with
  | H : max_name ?e < ?m,
    IH : forall g src dst r limit count, max_name ?e < _ -> _ |- _ =>
      let name := fresh "Hequiv" in
      pose proof (IH g src dst repl limit count H Hbound Henv) as name;
      clear H
  end.

Local Ltac compare_observations :=
  cbn [observe observe_fields];
  try reflexivity;
  repeat match goal with
  | H : obs_equiv ?p ?q |- context [Forall ?p ?ds] =>
      rewrite (obs_equiv_Forall p q ds H)
  | H : obs_equiv ?p ?q |- context [?p ?t] => rewrite (H t)
  end;
  try reflexivity.

Local Ltac solve_related_observation :=
  match goal with
  | H : obs_equiv ?p ?q, Hval : ?p ?d |- ?q ?d => exact (proj1 (H d) Hval)
  | H : obs_equiv ?p ?q, Hval : ?q ?d |- ?p ?d => exact (proj2 (H d) Hval)
  | H : obs_equiv ?p ?q, Hval : Forall ?p ?ds |- Forall ?q ?ds =>
      exact (proj1 (obs_equiv_Forall p q ds H) Hval)
  | H : obs_equiv ?p ?q, Hval : Forall ?q ?ds |- Forall ?p ?ds =>
      exact (proj2 (obs_equiv_Forall p q ds H) Hval)
  end.

Local Lemma walk_observation e :
  forall g src dst repl limit count,
    max_name e < limit ->
    substitution_bounds repl limit count ->
    observation_substitution g src dst repl limit ->
    obs_equiv (observe g src e) (observe g dst (walk repl count e)).
Proof.
  induction e; intros g src dst repl limit count Hsize Hbound Henv;
    cbn [max_name] in Hsize;
    repeat match goal with
    | H : Nat.max _ _ < _ |- _ => apply Nat.max_lub_lt_iff in H as [? ?]
    end;
    cbn [walk]; try solve [apply obs_equiv_refl];
    try solve [apply Henv; assumption].
  all: try solve [unfold obs_equiv; intro o; introduce_observation_ih g src dst repl limit count Hbound Henv;
    compare_observations].
  all: try solve [unfold obs_equiv; destruct o;
    introduce_observation_ih g src dst repl limit count Hbound Henv; compare_observations;
    destruct side; compare_observations].
  - assert (Hbody : forall v, obs_equiv (observe g (env_set src x v) e2)
      (observe g (env_set dst (fresh count) v) (walk (shadow repl x (fresh count)) (S count) e2))).
    { intro v. apply IHe2 with (limit:=limit); auto using shadow_bounds, shadow_observation_substitution. }
    unfold obs_equiv. destruct o; introduce_observation_ih g src dst repl limit count Hbound Henv; compare_observations.
    + destruct side; compare_observations.
    + apply Hbody.
  - assert (Hbody : forall v, obs_equiv (observe g (env_set src x v) e2)
      (observe g (env_set dst (fresh count) v) (walk (shadow repl x (fresh count)) (S count) e2))).
    { intro v. apply IHe2 with (limit:=limit); auto using shadow_bounds, shadow_observation_substitution. }
    unfold obs_equiv. destruct o; cbn [observe]; try reflexivity. apply Hbody.
  - unfold obs_equiv. intro o. introduce_observation_ih g src dst repl limit count Hbound Henv. cbn [observe].
    split; intros [ds [Hfun Harg]]; exists ds; split; solve_related_observation.
  - assert (Hbody : forall v, obs_equiv (observe g (env_set src x v) e2)
      (observe g (env_set dst (fresh count) v) (walk (shadow repl x (fresh count)) (S count) e2))).
    { intro v. apply IHe2 with (limit:=limit); auto using shadow_bounds, shadow_observation_substitution. }
    unfold obs_equiv. intro o. introduce_observation_ih g src dst repl limit count Hbound Henv. cbn [observe].
    split; intros [ds [Ha Hb]]; exists ds; split.
    + solve_related_observation.
    + now apply Hbody.
    + solve_related_observation.
    + now apply Hbody.
  - unfold obs_equiv. intro o. introduce_observation_ih g src dst repl limit count Hbound Henv. cbn [observe].
    split; intros [d [Ha Hb]]; exists d; split; try solve_related_observation;
      destruct d; cbn in Hb |- *; solve_related_observation.
  - assert (Hleft : forall v, obs_equiv (observe g (env_set src x v) e2)
      (observe g (env_set dst (fresh count) v) (walk (shadow repl x (fresh count)) (S count) e2))).
    { intro v. apply IHe2 with (limit:=limit); auto using shadow_bounds, shadow_observation_substitution. }
    assert (Hright : forall v, obs_equiv (observe g (env_set src y v) e3)
      (observe g (env_set dst (fresh count) v) (walk (shadow repl y (fresh count)) (S count) e3))).
    { intro v. apply IHe3 with (limit:=limit); auto using shadow_bounds, shadow_observation_substitution. }
    assert (Hscrut : obs_equiv (observe g src e1) (observe g dst (walk repl count e1))).
    { apply IHe1 with (limit:=limit); assumption. }
    unfold obs_equiv. intro o. cbn [observe].
    split; intros [d [ds [Htag [Hs Hbody]]]]; exists d, ds; repeat split.
    + now apply (Hscrut (SumTag d)).
    + eapply Forall_impl; [exact Hs |].
      intros t Ht. now apply (Hscrut (SumField d t)).
    + destruct d; [now apply Hleft | now apply Hright].
    + now apply (Hscrut (SumTag d)).
    + eapply Forall_impl; [exact Hs |].
      intros t Ht. now apply (Hscrut (SumField d t)).
    + destruct d; [now apply Hleft | now apply Hright].
  - unfold obs_equiv. intro o. introduce_observation_ih g src dst repl limit count Hbound Henv. cbn [observe].
    split; intros [d [Ha Hb]]; exists d; split; try solve_related_observation;
      destruct d; cbn in Hb |- *; solve_related_observation.
Qed.

Local Lemma subst_observation g env x a e :
  obs_equiv (observe g env (subst x a e))
            (observe g (env_set env x (observe g env a)) e).
Proof.
  apply obs_equiv_sym. unfold subst.
  apply walk_observation with (limit := S (max_name e)); [lia | |].
  - intros y Hy. destruct (String.eqb y x); cbn [max_name].
    + pose proof (Nat.le_max_l (max_name a) (max_name e)) as Hle. lia.
    + pose proof (Nat.le_max_r (max_name a) (max_name e)) as Hle. lia.
  - intros y Hy. unfold env_set. destruct (String.eqb y x); apply obs_equiv_refl.
Qed.

Local Lemma fresh_above L n :
  exists x, x ∉ L /\ n < String.length x.
Proof.
  set (bound := fix size (xs : list atom) :=
    match xs with
    | [] => n
    | y :: ys => Nat.max (String.length y) (size ys)
    end).
  assert (Hsize : forall xs, n <= bound xs /\
      forall y, In y xs -> String.length y <= bound xs).
  { induction xs as [|y ys [Hn Hys]]; cbn [bound].
    - split; [reflexivity | contradiction].
    - split.
      + eapply Nat.le_trans; [exact Hn | apply Nat.le_max_r].
      + intros z [-> | Hz]; [apply Nat.le_max_l |].
        eapply Nat.le_trans; [apply Hys, Hz | apply Nat.le_max_r]. }
  exists (fresh (S (bound (elements L)))).
  rewrite fresh_length. split.
  - intro H. apply elem_of_elements, list_elem_of_In in H.
    pose proof (proj2 (Hsize (elements L)) _ H) as Hle.
    rewrite fresh_length in Hle. lia.
  - pose proof (proj1 (Hsize (elements L))) as Hle. lia.
Qed.

Local Lemma opened_observation g env x z e v :
  max_name e < String.length z ->
  obs_equiv (observe g (env_set env z v) (subst x (EFVar z) e))
    (observe g (env_set env x v) e).
Proof.
  intro Hfresh.
  eapply obs_equiv_trans; [apply subst_observation |].
  cbn [observe].
  assert (Hid : obs_equiv ((env_set env z v) z) v).
  { intro o. unfold env_set. now rewrite String.eqb_refl. }
  eapply obs_equiv_trans.
  - apply observe_env_equiv.
    apply env_set_equiv; [intros w; apply obs_equiv_refl | exact Hid].
  - eapply obs_equiv_trans; [|apply observe_ignore_fresh; exact Hfresh].
    apply observe_env_equiv. intros w o. unfold env_set.
    destruct (String.eqb w x), (String.eqb w z); reflexivity.
Qed.

Local Lemma opened_observations_congr g x y a a' L :
  (forall z, z ∉ L ->
    forall env, obs_equiv (observe g env (subst x (EFVar z) a))
                         (observe g env (subst y (EFVar z) a'))) ->
  forall env v, obs_equiv (observe g (env_set env x v) a)
                          (observe g (env_set env y v) a').
Proof.
  intros H env v. destruct (fresh_above L (Nat.max (max_name a) (max_name a')))
    as [z [Hz Hlen]].
  eapply obs_equiv_trans with
    (b := observe g (env_set env z v) (subst x (EFVar z) a)).
  - apply obs_equiv_sym, opened_observation. lia.
  - eapply obs_equiv_trans with
      (b := observe g (env_set env z v) (subst y (EFVar z) a')).
    + apply H, Hz.
    + apply opened_observation. lia.
Qed.

Local Definition observation_variables p q env env' :=
  forall x y, same_var p q x y = true -> obs_equiv (env x) (env' y).

Local Lemma observation_variables_cons p q env env' x y v :
  observation_variables p q env env' ->
  observation_variables (x::p) (y::q) (env_set env x v) (env_set env' y v).
Proof.
  intros H a c HC. cbn in HC. unfold env_set.
  rewrite (String.eqb_sym a x), (String.eqb_sym c y).
  destruct (String.eqb x a), (String.eqb y c); try discriminate HC.
  - apply obs_equiv_refl.
  - now apply H.
Qed.

Local Lemma observation_variables_nil env env' :
  env_equiv env env' -> observation_variables [] [] env env'.
Proof.
  intros H x y HC. cbn in HC. apply String.eqb_eq in HC. subst. apply H.
Qed.

Local Ltac instantiate_observation_comparison g p q env env' Henv :=
  repeat match goal with
  | H : compare_raw false p q ?a ?a' = true,
    IH : forall r globals p' q' src dst,
      observation_variables p' q' src dst ->
      compare_raw false p' q' ?a r = true -> _ |- _ =>
      let name := fresh "Hequiv" in
      pose proof (IH a' g p q env env' Henv H) as name;
      clear H
  end.

Local Lemma observe_compare e e' g p q env env' :
  observation_variables p q env env' ->
  compare_raw false p q e e' = true ->
  obs_equiv (observe g env e) (observe g env' e').
Proof.
  revert e' g p q env env'.
  induction e; intros r g p q env env' Henv Hc;
    destruct r; cbn [compare_raw] in Hc; try discriminate Hc;
    split_comparisons; use_boolean_equalities;
    try solve [apply obs_equiv_refl];
    try solve [now apply Henv].
  all: instantiate_observation_comparison g p q env env' Henv.
  all: try solve [unfold obs_equiv; intro o; compare_observations].
  all: try solve [unfold obs_equiv; destruct o; compare_observations;
    destruct side; compare_observations].
  - assert (Hbody : forall v, obs_equiv (observe g (env_set env x v) e2)
        (observe g (env_set env' x0 v) r2)).
    { intro v. eapply IHe2; [apply observation_variables_cons, Henv | eassumption]. }
    unfold obs_equiv. destruct o; compare_observations.
    + destruct side; compare_observations.
    + apply Hbody.
  - assert (Hbody : forall v, obs_equiv (observe g (env_set env x v) e2)
        (observe g (env_set env' x0 v) r2)).
    { intro v. eapply IHe2; [apply observation_variables_cons, Henv | eassumption]. }
    unfold obs_equiv. destruct o; cbn [observe]; try reflexivity. apply Hbody.
  - unfold obs_equiv. intro o. cbn [observe].
    split; intros [ds [Hfun Harg]]; exists ds; split; solve_related_observation.
  - assert (Hbody : forall v, obs_equiv (observe g (env_set env x v) e2)
        (observe g (env_set env' x0 v) r2)).
    { intro v. eapply IHe2; [apply observation_variables_cons, Henv | eassumption]. }
    unfold obs_equiv. intro o. cbn [observe].
    split; intros [ds [Ha Hb]]; exists ds; split;
      [solve_related_observation | now apply Hbody |
       solve_related_observation | now apply Hbody].
  - unfold obs_equiv. intro o. cbn [observe].
    split; intros [d [Ha Hb]]; exists d; split; try solve_related_observation;
      destruct d; cbn in Hb |- *; solve_related_observation.
  - assert (Hleft : forall v, obs_equiv (observe g (env_set env x v) e2)
        (observe g (env_set env' x0 v) r2)).
    { intro v. eapply IHe2; [apply observation_variables_cons, Henv | eassumption]. }
    assert (Hright : forall v, obs_equiv (observe g (env_set env y v) e3)
        (observe g (env_set env' y0 v) r3)).
    { intro v. eapply IHe3; [apply observation_variables_cons, Henv | eassumption]. }
    match goal with H : obs_equiv (observe g env e1) (observe g env' r1) |- _ =>
      rename H into Hscrut end.
    unfold obs_equiv. intro o. cbn [observe].
    split; intros [d [ds [Htag [Hs Hbody]]]]; exists d, ds; repeat split.
    + now apply (Hscrut (SumTag d)).
    + eapply Forall_impl; [exact Hs |].
      intros t Ht. now apply (Hscrut (SumField d t)).
    + destruct d; [now apply Hleft | now apply Hright].
    + now apply (Hscrut (SumTag d)).
    + eapply Forall_impl; [exact Hs |].
      intros t Ht. now apply (Hscrut (SumField d t)).
    + destruct d; [now apply Hleft | now apply Hright].
  - unfold obs_equiv. intro o. cbn [observe].
    split; intros [d [Ha Hb]]; exists d; split; try solve_related_observation;
      destruct d; cbn in Hb |- *; solve_related_observation.
  - assert (Hequiv : obs_equiv (observe g empty_env e2) (observe g empty_env r2)).
    { eapply IHe2; [apply observation_variables_nil; intros w; apply obs_equiv_refl | eassumption]. }
    unfold obs_equiv. destruct o; compare_observations.
Qed.

Local Lemma alpha_observation g env e e' :
  alpha e e' -> obs_equiv (observe g env e) (observe g env e').
Proof.
  apply observe_compare; apply observation_variables_nil.
  intros x. apply obs_equiv_refl.
Qed.

Local Lemma observe_beta g env x l τ e a :
  obs_equiv (observe g env (EApp (EAbs x l τ e) a))
            (observe g env (subst x a e)).
Proof.
  eapply obs_equiv_trans; [|apply obs_equiv_sym, subst_observation].
  intro o. cbn [observe]. rewrite observe_full_binding.
  split; intros [ds [H1 H2]]; exists ds; auto.
Qed.

Local Lemma observe_let g env x a e :
  obs_equiv (observe g env (ELet x a e))
            (observe g env (subst x a e)).
Proof.
  eapply obs_equiv_trans; [|apply obs_equiv_sym, subst_observation].
  intro o. apply iff_sym, observe_full_binding.
Qed.

Local Lemma oval_observation_env v :
  oval v -> forall g env env', obs_equiv (observe g env v) (observe g env' v).
Proof.
  intro H. induction H; intros g env env'; try solve [apply obs_equiv_refl].
  pose proof (IHoval1 g env env') as Hleft.
  pose proof (IHoval2 g env env') as Hright.
  unfold obs_equiv. intro o. destruct o; compare_observations; destruct side; compare_observations.
Qed.

Local Lemma sum_fields_forall (p : observations) (tag : bool) ds :
  Forall (fun d => tag = tag /\ p d) ds <-> Forall p ds.
Proof.
  split; intro H; eapply Forall_impl; [exact H | | exact H |].
  - intros t [_ Ht]. exact Ht.
  - auto.
Qed.

Local Lemma observe_case_inj g env x y l l' tag τ a e1 e2 :
  obs_equiv (observe g env (ECase x y l (EInj l' tag τ a) e1 e2))
            (observe g env (if tag then subst x a e1 else subst y a e2)).
Proof.
  destruct tag.
  - eapply obs_equiv_trans with (b := observe g (env_set env x (observe g env a)) e1);
      [|apply obs_equiv_sym, subst_observation].
    intro o. cbn [observe].
    rewrite (observe_full_binding g env x (observe g env a) e1 o).
    split.
    + intros [d [ds [Hd [Ha Hb]]]]. subst. exists ds.
      apply sum_fields_forall in Ha. auto.
    + intros [ds [Ha Hb]]. exists true, ds. repeat split; auto. now apply sum_fields_forall.
  - eapply obs_equiv_trans with (b := observe g (env_set env y (observe g env a)) e2);
      [|apply obs_equiv_sym, subst_observation].
    intro o. cbn [observe].
    rewrite (observe_full_binding g env y (observe g env a) e2 o).
    split.
    + intros [d [ds [Hd [Ha Hb]]]]. subst. exists ds.
      apply sum_fields_forall in Ha. auto.
    + intros [ds [Ha Hb]]. exists false, ds. repeat split; auto. now apply sum_fields_forall.
Qed.

Local Lemma observe_case_boxed_inj g env x y l tag τ a e1 e2 :
  oval a ->
  obs_equiv (observe g env (ECase x y l (EBoxedInj tag τ a) e1 e2))
            (observe g env (if tag then subst x a e1 else subst y a e2)).
Proof.
  intro Hoval.
  eapply obs_equiv_trans with (b := observe g env (ECase x y l (EInj true tag τ a) e1 e2));
    [|apply observe_case_inj].
  pose proof (oval_observation_env _ Hoval g empty_env env) as Ha.
  intro o. cbn [observe].
  split; intros [d [ds [Hd [Hs Hb]]]]; exists d, ds; repeat split; try assumption;
    eapply Forall_impl; [exact Hs | | exact Hs |].
  all: intros t [Heq Ht]; split; [exact Heq | now apply Ha].
Qed.

Local Lemma observe_select g env l b e1 e2 :
  obs_equiv (observe g env (EIte l (ELit b) e1 e2))
            (observe g env (if b then e1 else e2)).
Proof.
  intro o. cbn [observe]. split.
  - intros [d [Heq He]]. inversion Heq. now subst.
  - intro H. exists b. auto.
Qed.

Local Lemma observe_select_box g env l b e1 e2 :
  obs_equiv (observe g env (EIte l (EBoxedLit b) e1 e2))
            (observe g env (if b then e1 else e2)).
Proof. exact (observe_select g env l b e1 e2). Qed.

Local Lemma observe_select_mux g env b e1 e2 :
  obs_equiv (observe g env (EMux (EBoxedLit b) e1 e2))
            (observe g env (if b then e1 else e2)).
Proof. exact (observe_select g env false b e1 e2). Qed.

Local Definition expression_observations_equiv g a c :=
  forall env, obs_equiv (observe g env a) (observe g env c).

Local Definition global_expansion_equiv (Σ : gctx) g :=
  (forall name T body, Σ !! name = Some (DFun T body) ->
    expression_observations_equiv g (EGVar name) body) /\
  (forall name x ty body a, Σ !! name = Some (DOADT x ty body) ->
    expression_observations_equiv g (EApp (EGVar name) a) (subst x a body)).

Local Lemma obs_equiv_all_Forall p q :
  obs_equiv p q -> forall ds, Forall p ds <-> Forall q ds.
Proof. intros H ds. now apply obs_equiv_Forall. Qed.

Local Lemma obs_equiv_all_sumfields p q :
  obs_equiv p q -> forall tag ds,
  Forall (fun d => p (SumField tag d)) ds <->
  Forall (fun d => q (SumField tag d)) ds.
Proof. intros H tag ds. apply obs_equiv_Forall. intro d. apply H. Qed.

Local Ltac rewrite_observation_equivalences :=
  repeat multimatch goal with
  | H : obs_equiv ?p ?q |- _ =>
      first [progress (setoid_rewrite (obs_equiv_all_Forall p q H))
            | progress (setoid_rewrite (obs_equiv_all_sumfields p q H))
            | let H' := fresh "Hobs" in
              (pose proof H as H'; unfold obs_equiv in H';
               progress (setoid_rewrite H'); clear H')]
  | H : forall v, obs_equiv _ _ |- _ =>
      let H' := fresh "Hobs" in
      (pose proof H as H'; unfold obs_equiv in H';
       progress (setoid_rewrite H'); clear H')
  end.

Local Lemma observe_app_congr g env env' f f' a a' :
  obs_equiv (observe g env f) (observe g env' f') ->
  obs_equiv (observe g env a) (observe g env' a') ->
  obs_equiv (observe g env (EApp f a)) (observe g env' (EApp f' a')).
Proof.
  intros Hf Ha o. cbn [observe]. rewrite_observation_equivalences. reflexivity.
Qed.

Local Lemma observe_let_congr g env env' x y a a' (b b' : expr) :
  obs_equiv (observe g env a) (observe g env' a') ->
  (forall v, obs_equiv (observe g (env_set env x v) b)
                       (observe g (env_set env' y v) b')) ->
  obs_equiv (observe g env (ELet x a b)) (observe g env' (ELet y a' b')).
Proof.
  intros Ha Hb o. cbn [observe]. rewrite_observation_equivalences. reflexivity.
Qed.

Local Lemma observe_if_congr g env env' l l' a a' t t' f f' :
  obs_equiv (observe g env a) (observe g env' a') ->
  obs_equiv (observe g env t) (observe g env' t') ->
  obs_equiv (observe g env f) (observe g env' f') ->
  obs_equiv (observe g env (EIte l a t f)) (observe g env' (EIte l' a' t' f')).
Proof.
  intros Ha Ht Hf o. cbn [observe].
  split; intros [d [H1 H2]]; exists d; split; try solve_related_observation;
    destruct d; cbn in *; solve_related_observation.
Qed.

Local Lemma observe_case_congr g env env' x y z w l l' a a' e1 e2 e1' e2' :
  obs_equiv (observe g env a) (observe g env' a') ->
  (forall v, obs_equiv (observe g (env_set env x v) e1)
                       (observe g (env_set env' z v) e1')) ->
  (forall v, obs_equiv (observe g (env_set env y v) e2)
                       (observe g (env_set env' w v) e2')) ->
  obs_equiv (observe g env (ECase x y l a e1 e2))
            (observe g env' (ECase z w l' a' e1' e2')).
Proof.
  intros Ha Hl Hr o. cbn [observe]. rewrite_observation_equivalences.
  split; intros [d [ds [Htag [Hargs Hbranch]]]]; exists d, ds; repeat split;
    try assumption;
    destruct d; [now apply Hl | now apply Hr | now apply Hl | now apply Hr].
Qed.

Local Lemma observe_subst_congr g env env' x y a a' e e' :
  obs_equiv (observe g env a) (observe g env' a') ->
  (forall v, obs_equiv (observe g (env_set env x v) e)
                       (observe g (env_set env' y v) e')) ->
  obs_equiv (observe g env (subst x a e)) (observe g env' (subst y a' e')).
Proof.
  intros Ha He.
  eapply obs_equiv_trans; [apply subst_observation |].
  eapply obs_equiv_trans; [|apply obs_equiv_sym, subst_observation].
  eapply obs_equiv_trans; [apply He |].
  apply observe_env_equiv, env_set_equiv; [intro w; apply obs_equiv_refl | exact Ha].
Qed.

Local Definition observes_context (Γ : tctx) env env' :=
  forall x entry, Γ !! x = Some entry -> obs_equiv (env x) (env' x).

Local Lemma observes_context_set Γ env env' x entry v :
  observes_context Γ env env' ->
  observes_context (<[x:=entry]>Γ) (env_set env x v) (env_set env' x v).
Proof.
  intros H y entry' Hlook. unfold env_set.
  destruct (String.eqb y x) eqn:Hxy.
  - apply obs_equiv_refl.
  - apply String.eqb_neq in Hxy.
    rewrite lookup_insert_ne in Hlook by congruence.
    now apply (H y entry').
Qed.

Local Lemma opened_typing_observations g Γ env env' (entry : lexpr) x e L :
  observes_context Γ env env' ->
  (forall z, z ∉ L -> forall a c, observes_context (<[z:=entry]>Γ) a c ->
    obs_equiv (observe g a (subst x (EFVar z) e))
              (observe g c (subst x (EFVar z) e))) ->
  forall v, obs_equiv (observe g (env_set env x v) e)
                     (observe g (env_set env' x v) e).
Proof.
  intros Henv Hbody v.
  destruct (fresh_above L (max_name e)) as [z [Hz Hlen]].
  eapply obs_equiv_trans with (b := observe g (env_set env z v) (subst x (EFVar z) e)).
  - apply obs_equiv_sym, opened_observation. exact Hlen.
  - eapply obs_equiv_trans with (b := observe g (env_set env' z v) (subst x (EFVar z) e)).
    + apply Hbody; [exact Hz | now apply observes_context_set].
    + now apply opened_observation.
Qed.

Local Ltac observe_context_hypotheses env env' Henv :=
  repeat match goal with
  | H : forall a c, observes_context ?Γ a c ->
      obs_equiv (observe ?g a ?e) (observe ?g c ?e) |- _ =>
      let name := fresh "Hequiv" in pose proof (H env env' Henv) as name; clear H
  | H : forall z, z ∉ ?L -> forall a c, observes_context (<[z:=?entry]>?Γ) a c ->
      obs_equiv (observe ?g a (subst ?x (EFVar z) ?e))
                (observe ?g c (subst ?x (EFVar z) ?e)) |- _ =>
      let name := fresh "Hscope" in
      pose proof (opened_typing_observations g Γ env env' entry x e L Henv H)
        as name; clear H
  end.

Local Lemma typed_observation_context Σ g :
  (forall Γ e l τ, typing Σ Γ e l τ ->
    forall env env', observes_context Γ env env' ->
    obs_equiv (observe g env e) (observe g env' e)) /\
  (forall Γ τ k, kinding Σ Γ τ k ->
    forall env env', observes_context Γ env env' ->
    obs_equiv (observe g env τ) (observe g env' τ)).
Proof.
  apply boxes_ind;
    repeat lazymatch goal with
    | |- obs_equiv _ _ => fail
    | |- forall _ : _, _ => intro
    end.
  all: match goal with
  | H : observes_context _ ?src ?dst |- _ =>
      try rename H into Henv; try rename src into env; try rename dst into env'
  end.
  all: try solve [apply obs_equiv_refl].
  all: try solve [
    match goal with H : _ !! ?x = Some ?entry |- _ =>
      exact (Henv x entry H)
    end].
  all: observe_context_hypotheses env env' Henv.
  all: try solve [assumption | eapply observe_app_congr; eassumption |
    eapply observe_let_congr; eassumption | eapply observe_case_congr; eassumption |
    eapply observe_if_congr; eassumption].
  all: try solve [intro o; compare_observations].
  all: try solve [
    intro o; destruct o; compare_observations;
    try (destruct side; compare_observations); auto].
  - intro o. destruct o; cbn [observe]; try reflexivity. apply Hscope.
  - intro o. destruct o; cbn [observe]; try reflexivity;
      try solve [apply Hscope].
    destruct side; [apply Hequiv | reflexivity].
  - eapply observe_app_congr; [apply obs_equiv_refl | eassumption].
  Unshelve. all: exact false.
Qed.

Local Lemma global_observations_expands Σ :
  gctx_typing Σ -> global_expansion_equiv Σ (global_observations Σ).
Proof.
  intros HΣ.
  destruct (typed_observation_context Σ (global_observations Σ))
    as [Htyped Hkind].
  split.
  - intros name T body Hlook env.
    pose proof (map_Forall_lookup_1 _ _ _ _ HΣ Hlook) as Hdef.
    inversion Hdef; subst.
    eapply obs_equiv_trans with (b := observe (global_observations Σ) empty_env body).
    + intro o. cbn [observe].
      rewrite (global_observations_unfold Σ name o). unfold global_layer. now rewrite Hlook.
    + eapply Htyped; [eassumption |].
      intros z entry H; rewrite lookup_empty in H; discriminate.
  - intros name x τ body a Hlook env.
    pose proof (map_Forall_lookup_1 _ _ _ _ HΣ Hlook) as Hdef.
    inversion Hdef; subst.
    eapply obs_equiv_trans; [|apply obs_equiv_sym, subst_observation].
    set (g := global_observations Σ) in *.
    set (V := observe g env a).
    assert (Hbody : forall v,
      obs_equiv (observe g (env_set empty_env x v) body)
                (observe g (env_set env x v) body)).
    { eapply opened_typing_observations with (Γ:=∅).
      - intros z entry H; rewrite lookup_empty in H; discriminate.
      - intros z Hz a' c Henv. eapply Hkind; [ | exact Henv].
        eauto. }
    intro o. cbn [observe].
    pose proof (fun ds => global_observations_unfold Σ name (Call ds o)) as Hcall.
    unfold global_layer in Hcall. rewrite Hlook in Hcall.
    rewrite (observe_full_binding g env x V body o).
    split.
    + intros [ds [Ho Ha]]. exists ds; split; [exact Ha |].
      apply Hbody. now apply (Hcall ds).
    + intros [ds [Ha Ho]]. exists ds; split; [|exact Ha].
      apply (Hcall ds). now apply Hbody.
Qed.

Local Ltac specialize_reduction_observation g env :=
  repeat match goal with
  | H : expression_observations_equiv g _ _ |- _ =>
      let name := fresh "Hobs" in pose proof (H env) as name; clear H
  | H : forall u, u ∉ ?L -> expression_observations_equiv g
      (subst ?x (EFVar u) ?e) (subst ?y (EFVar u) ?e') |- _ =>
      let name := fresh "Hscope" in
      pose proof (opened_observations_congr g x y e e' L H env) as name; clear H
  end.

Local Ltac close_observation_formula :=
  intro o; cbn [observe observe_fields];
  rewrite_observation_equivalences; try reflexivity.

Local Lemma pared_observation Σ g e e' :
  global_expansion_equiv Σ g ->
  pared Σ e e' -> expression_observations_equiv g e e'.
Proof.
  intros [Hfun Hoadt] Hred.
  induction Hred; intro env;
    specialize_reduction_observation g env;
    try solve [apply obs_equiv_refl | assumption | eapply observe_app_congr; eassumption
      | eapply observe_let_congr; eassumption | eapply observe_case_congr; eassumption
      | eapply observe_if_congr; eassumption].
  - eapply obs_equiv_trans; [apply observe_beta |].
    eapply observe_subst_congr; eassumption.
  - eapply Hfun; eassumption.
  - eapply obs_equiv_trans with (b := observe g env (EApp (EGVar X) e')).
    + eapply observe_app_congr; [apply obs_equiv_refl | assumption].
    + eapply Hoadt; eassumption.
  - eapply obs_equiv_trans; [apply observe_let |].
    eapply observe_subst_congr; eassumption.
  - destruct b; close_observation_formula; tauto.
  - eapply obs_equiv_trans; [apply observe_select |].
    destruct b; assumption.
  - eapply obs_equiv_trans; [apply observe_case_inj |].
    destruct b; eapply observe_subst_congr; eassumption.
  - eapply obs_equiv_trans; [apply observe_select_mux |].
    destruct b; assumption.
  - match goal with H : oval v |- _ =>
      pose proof (oval_observation_env _ H g env empty_env) as Hval
    end.
    intro o. destruct o; compare_observations.
  - eapply obs_equiv_trans; [apply (observe_select_box g env true b e1 e2) |].
    destruct b; assumption.
  - eapply obs_equiv_trans; [apply observe_case_boxed_inj; eassumption |].
    eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
    destruct b; (eapply observe_subst_congr; [apply obs_equiv_refl | eassumption]).
  - eapply obs_equiv_trans with
      (b := observe g env (EApp (if b then e1 else e2) e)).
    + apply observe_app_congr; [apply observe_select_box with (l:=true) | apply obs_equiv_refl].
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
      destruct b; eapply observe_app_congr; eassumption.
  - eapply obs_equiv_trans with (b := observe g env (if b then e1 else e2)).
    + apply observe_select_box with (l:=true).
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
      destruct b; assumption.
  - eapply obs_equiv_trans with
      (b := observe g env (EIte false (if b then e1 else e2) e3 e4)).
    + apply observe_if_congr; [apply observe_select_box with (l:=true) | apply obs_equiv_refl | apply obs_equiv_refl].
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
      destruct b; eapply observe_if_congr; eassumption.
  - eapply obs_equiv_trans with
      (b := observe g env (EProj b' (if b then e1 else e2))).
    + intro o. exact (observe_select_box g env true b e1 e2 (PairField b' o)).
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
      destruct b; close_observation_formula.
  - eapply obs_equiv_trans with
      (b := observe g env (ECase z u false (if b then e1 else e2) e3 e4)).
    + eapply observe_case_congr; [apply observe_select_box with (l:=true) | intro v; apply obs_equiv_refl |
        intro v; apply obs_equiv_refl].
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
      destruct b; eapply observe_case_congr; eassumption.
  - eapply obs_equiv_trans with (b := observe g env (if b then e1 else e2)).
    + apply observe_select_box with (l:=true).
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_box with (l:=true)].
      destruct b; assumption.
  - eapply obs_equiv_trans with (b := observe g env (if b then e1 else e2)).
    + apply observe_select_box with (l:=true).
    + eapply obs_equiv_trans; [|apply obs_equiv_sym, observe_select_mux].
      destruct b; assumption.
  - intro o. destruct o; compare_observations; destruct side; compare_observations.
  - intro o. destruct o; compare_observations; try (destruct side; compare_observations).
    rewrite_observation_equivalences. reflexivity.
  - intro o. destruct o; cbn [observe]; [| | | | | | | |rewrite_observation_equivalences]; reflexivity.
  - intro o. destruct o; compare_observations; destruct side; compare_observations.
  - intro o. destruct o; compare_observations; destruct side; compare_observations.
  - intro o. destruct o; compare_observations; destruct side; compare_observations.
  - intro o. destruct o; compare_observations; destruct side; compare_observations.
  - intro o. destruct o; compare_observations.
  Unshelve. all: exact false.
Qed.

Local Lemma pared_equiv_observation Σ g e e' :
  global_expansion_equiv Σ g -> pared_equiv Σ e e' ->
  expression_observations_equiv g e e'.
Proof.
  intros Hglobal H. induction H; intro env.
  - now apply alpha_observation.
  - eapply obs_equiv_trans; [eapply pared_observation; eassumption | apply IHpared_equiv].
  - eapply obs_equiv_trans; [apply IHpared_equiv |].
    apply obs_equiv_sym. eapply pared_observation; eassumption.
Qed.

Inductive oblivious_observation : observation -> Prop :=
| ObsUnitType : oblivious_observation (TypeHead HeadUnit)
| ObsBoolType : oblivious_observation (TypeHead (HeadBool true))
| ObsProdType : oblivious_observation (TypeHead HeadProduct)
| ObsSumType : oblivious_observation (TypeHead (HeadSum true))
| ObsTypeField side o : oblivious_observation o -> oblivious_observation (TypeField side o).

Local Definition oblivious_type_observations g e :=
  forall env o, observe g env e o -> oblivious_observation o.

Local Lemma kind_le_trans (k k' k'' : kind) : k ⊑ k' -> k' ⊑ k'' -> k ⊑ k''.
Proof. destruct k, k', k''; cbv; congruence. Qed.

Local Lemma kind_public_not_oblivious : ~ (KPublic ⊑ KObliv).
Proof. cbv. discriminate. Qed.

Local Lemma kind_mixed_not_oblivious : ~ (KMixed ⊑ KObliv).
Proof. cbv. discriminate. Qed.

Local Lemma kind_sum_not_oblivious (k : kind) : ~ ((k ⊔ KPublic) ⊑ KObliv).
Proof. destruct k; cbv; discriminate. Qed.

Local Lemma opened_oblivious_observation g env x e L v o :
  (forall z, z ∉ L -> oblivious_type_observations g (subst x (EFVar z) e)) ->
  observe g (env_set env x v) e o ->
  oblivious_observation o.
Proof.
  intros H Ho. destruct (fresh_above L (max_name e)) as [z [Hz Hfresh]].
  apply (H z Hz (env_set env z v) o).
  now apply (opened_observation g env x z e v Hfresh o).
Qed.

Local Lemma kinding_oblivious_level Σ :
  gctx_typing Σ ->
  forall n Γ τ k, kinding Σ Γ τ k -> k ⊑ KObliv ->
    oblivious_type_observations (global_level Σ n) τ.
Proof.
  intros HΣ n. induction n as [n IHlevel] using lt_wf_ind.
  intros Γ τ k Hkind. induction Hkind; intros Hle env o Ho; cbn [observe] in Ho.
  - now apply kind_public_not_oblivious in Hle.
  - subst o. constructor.
  - subst o. destruct l; [constructor | now apply kind_public_not_oblivious in Hle].
  - now apply kind_mixed_not_oblivious in Hle.
  - destruct Ho as [Ho | Ho]; [subst; constructor |].
    destruct o; cbn [observe_fields] in Ho; try contradiction.
    + destruct Ho as [Heq Hobs]. constructor. destruct side.
      * eapply IHHkind1; eassumption.
      * eapply IHHkind2; eassumption.
    + destruct Ho as [Heq _]. discriminate Heq.
  - now apply kind_sum_not_oblivious in Hle.
  - destruct Ho as [Ho | Ho]; [subst; constructor |].
    destruct o; cbn [observe_fields] in Ho; try contradiction.
    + destruct Ho as [Heq Hobs]. constructor. destruct side.
      * eapply IHHkind1; eassumption.
      * eapply IHHkind2; eassumption.
    + destruct Ho as [Heq _]. discriminate Heq.
  - destruct n as [|i].
    + destruct Ho as [ds [Hbad _]]. contradiction.
    + destruct Ho as [ds [Hbody Harg]].
      cbn [observe global_level] in Hbody. unfold global_layer in Hbody.
      match goal with H : Σ !! X = Some (DOADT z τ e') |- _ =>
        rewrite H in Hbody;
        pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as Hdef
      end.
      inversion Hdef; subst.
      eapply opened_oblivious_observation; [ | exact Hbody].
      intros fresh_name Hfresh_name. eapply IHlevel; [lia | eauto | reflexivity].
  - destruct Ho as [d [Hcond Hbranch]]. destruct d.
    + eapply IHHkind1; [reflexivity | exact Hbranch].
    + eapply IHHkind2; [reflexivity | exact Hbranch].
  - destruct Ho as [d [ds [Hcond [Harg Hbranch]]]]. destruct d.
    + eapply opened_oblivious_observation; [ | exact Hbranch]. intros fresh_name Hfresh_name. eauto.
    + eapply opened_oblivious_observation; [ | exact Hbranch]. intros fresh_name Hfresh_name. eauto.
  - destruct Ho as [ds [Harg Hbody]].
    eapply opened_oblivious_observation; [ | exact Hbody]. intros fresh_name Hfresh_name. eauto.
  - eapply IHHkind; [eapply kind_le_trans; eassumption | exact Ho].
Qed.

Local Lemma kinding_oblivious Σ Γ τ :
  gctx_typing Σ -> kinding Σ Γ τ KObliv ->
  oblivious_type_observations (global_observations Σ) τ.
Proof.
  intros HΣ Hkind env o Ho.
  destruct (observe_covered le 0 Nat.max Nat.le_max_l Nat.le_max_r
    τ (global_observations Σ) env (global_level Σ) (fun _ => env))
    with (o:=o) as [n Hn];
    try solve [apply global_level_increasing | intros i j Hij; apply env_incl_refl
    | intros x t Ht; exact Ht | intros x t Ht; now exists 0 | exact Ho].
  eapply kinding_oblivious_level; [exact HΣ | exact Hkind | reflexivity | exact Hn].
Qed.

Local Lemma oblivious_type_product g a c :
  oblivious_type_observations g (EProd a c) ->
  oblivious_type_observations g a /\ oblivious_type_observations g c.
Proof.
  intro H. split; intros env o Ho.
  - specialize (H env (TypeField true o)). cbn [observe observe_fields] in H.
    assert (Ht : oblivious_observation (TypeField true o)) by (apply H; right; auto).
    now inversion Ht.
  - specialize (H env (TypeField false o)). cbn [observe observe_fields] in H.
    assert (Ht : oblivious_observation (TypeField false o)) by (apply H; right; auto).
    now inversion Ht.
Qed.

Local Lemma observe_product_congr g a a' c c' :
  expression_observations_equiv g a a' -> expression_observations_equiv g c c' ->
  expression_observations_equiv g (EProd a c) (EProd a' c').
Proof.
  intros Ha Hc env.
  pose proof (Ha env) as H1. pose proof (Hc env) as H2.
  intro o. destruct o; compare_observations; destruct side; compare_observations.
Qed.

Local Ltac incompatible_oblivious_heads H :=
  match type of H with
  | obs_equiv (observe ?g ?env ?τ) (observe _ _ _) =>
      let head := lazymatch τ with
      | EUnitT => constr:(HeadUnit)
      | EBool true => constr:(HeadBool true)
      | EProd _ _ => constr:(HeadProduct)
      | ESum true _ _ => constr:(HeadSum true)
      end in
      let Hhead := fresh "Hhead" in
      assert (Hhead : observe g env τ (TypeHead head)) by
        (cbn [observe]; auto);
      apply (proj1 (H (TypeHead head))) in Hhead;
      cbn [observe observe_fields] in Hhead;
      intuition discriminate
  end.

Local Lemma observed_oblivious_type_unique g env τ τ' :
  otval τ -> otval τ' -> obs_equiv (observe g env τ) (observe g env τ') ->
  τ = τ'.
Proof.
  intros H. revert τ'. induction H; intros τ' H' Heq;
    destruct H'; try reflexivity; try solve [incompatible_oblivious_heads Heq];
    f_equal.
  all: first [eapply IHotval1 | eapply IHotval2]; [eassumption |].
  all: intro o; first [specialize (Heq (TypeField true o)); cbn [observe observe_fields] in Heq; intuition discriminate
     | specialize (Heq (TypeField false o)); cbn [observe observe_fields] in Heq; intuition discriminate].
Qed.

Local Lemma global_evaluation_position X sub :
  evaluation_position (EGVar X) sub -> sub = EGVar X.
Proof.
  inversion 1; subst; [reflexivity |].
  match goal with H : ectx _ |- _ => destruct H; discriminate end.
Qed.

(* A binder-independent representation used to compose openings. Frozen
   boxes have their own scope, as in [compare_raw] and [walk]. *)
Inductive syntax_head :=
| HGlobal (name : atom)
| HUnitT | HUnitV | HBool (label : bool) | HLit (bit : bool)
| HProduct | HSum (label : bool) | HPi (label : bool)
| HAbs (label : bool) | HApp | HLet | HIf (label : bool)
| HPair | HProj (side : bool) | HInj (label tag : bool) | HCase (label : bool)
| HFolding (name : atom) | HUnfolding (name : atom) | HSec | HTape | HMux
| HBoxedLit (bit : bool).

Inductive nameless :=
| Bound (index : nat)
| Free (name : atom)
| Nullary (head : syntax_head)
| Unary (head : syntax_head) (e : nameless)
| Binary (head : syntax_head) (e f : nameless)
| Ternary (head : syntax_head) (e f h : nameless)
| Binder (e : nameless)
| Frozen (tag : bool) (τ e : nameless).

Local Fixpoint lift_bound k e :=
  match e with
  | Bound i => Bound (if k <=? i then S i else i)
  | Free _ | Nullary _ | Frozen _ _ _ => e
  | Unary h a => Unary h (lift_bound k a)
  | Binary h a c => Binary h (lift_bound k a) (lift_bound k c)
  | Ternary h a c d => Ternary h (lift_bound k a) (lift_bound k c) (lift_bound k d)
  | Binder a => Binder (lift_bound (S k) a)
  end.

Local Definition replace_name {A : Type} (ρ : atom -> A) x (v : A) : atom -> A :=
  fun y => if String.eqb y x then v else ρ y.

Local Definition bound_scope (ρ : atom -> nameless) x :=
  replace_name (fun y => lift_bound 0 (ρ y)) x (Bound 0).

Local Fixpoint quote (ρ : atom -> nameless) (e : expr) : nameless :=
  match e with
  | EFVar x => ρ x
  | EGVar x => Nullary (HGlobal x)
  | EUnitT => Nullary HUnitT
  | EUnitV => Nullary HUnitV
  | EBool l => Nullary (HBool l)
  | ELit b => Nullary (HLit b)
  | EProd a c => Binary HProduct (quote ρ a) (quote ρ c)
  | ESum l a c => Binary (HSum l) (quote ρ a) (quote ρ c)
  | EPi x l a c => Binary (HPi l) (quote ρ a) (Binder (quote (bound_scope ρ x) c))
  | EAbs x l a c => Binary (HAbs l) (quote ρ a) (Binder (quote (bound_scope ρ x) c))
  | EApp a c => Binary HApp (quote ρ a) (quote ρ c)
  | ELet x a c => Binary HLet (quote ρ a) (Binder (quote (bound_scope ρ x) c))
  | EIte l a c d => Ternary (HIf l) (quote ρ a) (quote ρ c) (quote ρ d)
  | EPair a c => Binary HPair (quote ρ a) (quote ρ c)
  | EProj b a => Unary (HProj b) (quote ρ a)
  | EInj l b τ a => Binary (HInj l b) (quote ρ τ) (quote ρ a)
  | ECase x y l a c d =>
      Ternary (HCase l) (quote ρ a) (Binder (quote (bound_scope ρ x) c))
        (Binder (quote (bound_scope ρ y) d))
  | EFold x a => Unary (HFolding x) (quote ρ a)
  | EUnfold x a => Unary (HUnfolding x) (quote ρ a)
  | ESec a => Unary HSec (quote ρ a)
  | ETape a => Unary HTape (quote ρ a)
  | EMux a c d => Ternary HMux (quote ρ a) (quote ρ c) (quote ρ d)
  | EBoxedLit b => Nullary (HBoxedLit b)
  | EBoxedInj b τ a => Frozen b (quote Free τ) (quote Free a)
  end.

Local Lemma lift_bound_commute e i j :
  i <= j -> lift_bound (S j) (lift_bound i e) = lift_bound i (lift_bound j e).
Proof.
  revert i j. induction e; intros i j Hij; cbn [lift_bound];
    try solve [f_equal; auto with arith].
  repeat match goal with
  | |- context [if ?k <=? ?l then _ else _] =>
    let H := fresh "Hle" in destruct (k <=? l) eqn:H;
    [apply Nat.leb_le in H | apply Nat.leb_gt in H]
  end; f_equal; lia.
Qed.

Local Ltac decompose_nameless :=
  repeat match goal with
  | |- Unary _ _ = Unary _ _ => f_equal
  | |- Binary _ _ _ = Binary _ _ _ => f_equal
  | |- Ternary _ _ _ _ = Ternary _ _ _ _ => f_equal
  | |- Binder _ = Binder _ => f_equal
  | |- Frozen _ _ _ = Frozen _ _ _ => f_equal
  end.

Local Lemma quote_ext e ρ σ :
  (forall y, String.length y <= max_name e -> ρ y = σ y) ->
  quote ρ e = quote σ e.
Proof.
  revert ρ σ. induction e; intros ρ σ H; cbn [quote]; try reflexivity.
  all: try solve [apply H; cbn [max_name]; lia].
  all: decompose_nameless;
    match goal with
    | IH : forall (ρ σ : atom -> nameless),
        (forall y, String.length y <= max_name ?t -> _) -> _ |-
        quote _ ?t = quote _ ?t =>
      apply IH; intros a Ha;
      try (unfold bound_scope, replace_name; destruct (String.eqb a _); [reflexivity| f_equal]);
      apply H; cbn [max_name]; lia
    end.
Qed.

Local Lemma quote_lift e ρ k :
  quote (fun y => lift_bound k (ρ y)) e = lift_bound k (quote ρ e).
Proof.
  revert ρ k. induction e; intros ρ k; cbn [quote lift_bound]; try reflexivity.
  all: decompose_nameless; try solve [eauto].
  all: rewrite <- IHe2 || rewrite <- IHe3;
    apply quote_ext; intros a _;
    unfold bound_scope, replace_name; destruct (String.eqb a _);
    [reflexivity | symmetry; apply lift_bound_commute; lia].
Qed.

Local Lemma quote_walk e ρ repl limit n :
  max_name e < limit -> substitution_bounds repl limit n ->
  quote ρ (walk repl n e) = quote (fun y => quote ρ (repl y)) e.
Proof.
  revert ρ repl limit n.
  induction e; intros ρ repl limit n Hsize Hbounds;
    cbn [max_name] in Hsize;
    repeat match goal with
    | H : Nat.max _ _ < _ |- _ => apply Nat.max_lub_lt_iff in H as [? ?]
    end;
    cbn [walk quote]; try reflexivity;
    decompose_nameless;
    try solve [eapply IHe; eassumption | eapply IHe1; eassumption |
               eapply IHe2; eassumption | eapply IHe3; eassumption].
  all: match goal with
  | IH : forall ρ repl limit n, max_name ?t < limit -> _ |- context [walk _ _ ?t] =>
    erewrite (IH _ _ limit (S n)) by (eassumption || now apply shadow_bounds)
  end.
  all: apply quote_ext; intros a Ha; unfold shadow;
    destruct (String.eqb a _) eqn:Ha';
    [cbn [quote]; unfold bound_scope, replace_name; now rewrite Ha', String.eqb_refl |
     unfold bound_scope at 2; unfold replace_name; rewrite Ha';
     rewrite <- quote_lift; apply quote_ext; intros c Hc;
     unfold bound_scope, replace_name;
     assert (Hfresh : String.eqb c (fresh n) = false)
       by (apply String.eqb_neq; intro E; subst c; rewrite fresh_length in Hc;
           specialize (Hbounds a ltac:(lia)); lia);
     now rewrite Hfresh].
Qed.

Local Lemma quote_subst ρ x a e :
  quote ρ (subst x a e) = quote (replace_name ρ x (quote ρ a)) e.
Proof.
  unfold subst. rewrite quote_walk with (limit:=S (max_name e)); [|lia|].
  - apply quote_ext. intros y _. unfold replace_name. now destruct (String.eqb y x).
  - intros y Hy. destruct (String.eqb y x); cbn [max_name]; lia.
Qed.

Local Fixpoint quote_names (names : list atom) : atom -> nameless :=
  match names with
  | [] => Free
  | a :: tail => bound_scope (quote_names tail) a
  end.

Local Lemma lift_bound_injective e f k :
  lift_bound k e = lift_bound k f -> e = f.
Proof.
  revert f k. induction e; intros f k; destruct f; cbn [lift_bound];
    try discriminate; intro H; inversion H; subst; try reflexivity.
  - repeat match goal with
    | H : context [if ?a <=? ?n then _ else _] |- _ =>
      let Hle := fresh "Hle" in destruct (a <=? n) eqn:Hle;
      [apply Nat.leb_le in Hle | apply Nat.leb_gt in Hle]
    end; f_equal; lia.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
Qed.

Local Lemma lifted_ne_bound_zero t : lift_bound 0 t <> Bound 0.
Proof. destruct t; discriminate. Qed.

Local Lemma compare_quote_names p q x y :
  List.length p = List.length q ->
  same_var p q x y = true <-> quote_names p x = quote_names q y.
Proof.
  revert q. induction p as [|a p IH]; intros [|c q] Hlen; try discriminate Hlen.
  - cbn [same_var quote_names].
    split; [intros ->%String.eqb_eq; reflexivity | inversion 1; apply String.eqb_refl].
  - cbn [same_var quote_names]. unfold bound_scope, replace_name.
    rewrite (String.eqb_sym x a), (String.eqb_sym y c).
    destruct (String.eqb a x), (String.eqb c y); cbn.
    + tauto.
    + split; [discriminate | intro H; symmetry in H; exact (False_rect _ (lifted_ne_bound_zero _ H))].
    + split; [discriminate | intro H; exact (False_rect _ (lifted_ne_bound_zero _ H))].
    + rewrite (IH q ltac:(cbn in Hlen; congruence)).
      split; [now intros -> | apply lift_bound_injective].
Qed.

Local Lemma quote_names_variable names y :
  (exists n, quote_names names y = Bound n) \/
  (exists z, quote_names names y = Free z).
Proof.
  induction names as [|x names IH]; cbn [quote_names]; [right; eauto|].
  unfold bound_scope, replace_name. destruct (String.eqb y x).
  - left. eauto.
  - destruct IH as [[n H]|[z H]]; rewrite H; cbn [lift_bound]; eauto.
Qed.

Local Ltac solve_quote_comparison :=
  match goal with
  | IH : forall r p q, List.length p = List.length q ->
        (compare_raw false p q ?a r = true <-> _),
    H : compare_raw false ?p ?q ?a ?r = true |-
      quote _ ?a = quote _ ?r =>
    exact (proj1 (IH r p q ltac:(cbn; congruence)) H)
  | IH : forall r p q, List.length p = List.length q ->
        (compare_raw false p q ?a r = true <-> _),
    H : quote _ ?a = quote _ ?r |-
      compare_raw false ?p ?q ?a ?r = true =>
    exact (proj2 (IH r p q ltac:(cbn; congruence)) H)
  end.

Local Lemma compare_quote e e' p q :
  List.length p = List.length q ->
  compare_raw false p q e e' = true <-> quote (quote_names p) e = quote (quote_names q) e'.
Proof.
  revert e' p q.
  induction e; intros e' p q Hlen; destruct e'; cbn [quote compare_raw];
    try solve [split; discriminate]; try reflexivity;
    try solve [now apply compare_quote_names].
  all: try solve [match goal with
    | |- context [quote_names ?p ?x] =>
      lazymatch goal with
      | |- false = true <-> _ =>
        destruct (quote_names_variable p x) as [[n ->]|[z ->]]; split; discriminate
      end
    end].
  all: repeat rewrite ?Bool.andb_true_iff, ?String.eqb_eq, ?Bool.eqb_true_iff.
  all: split.
  all: try solve [intro H; repeat match goal with H : _ /\ _ |- _ => destruct H end;
    subst; decompose_nameless; try reflexivity;
    try solve_quote_comparison].
  all: intro H; inversion H; subst; repeat split; try reflexivity;
    try solve_quote_comparison.
Qed.

Local Lemma alpha_quote e e' :
  alpha e e' <-> quote Free e = quote Free e'.
Proof. exact (compare_quote e e' [] [] eq_refl). Qed.

Local Definition replacing x a : atom -> expr :=
  fun y => if String.eqb y x then a else EFVar y.

Local Lemma quote_ignore_name ρ x v e :
  max_name e < String.length x -> quote (replace_name ρ x v) e = quote ρ e.
Proof.
  intro H. apply quote_ext. intros y Hy. unfold replace_name.
  destruct (String.eqb y x) eqn:Hxy; [apply String.eqb_eq in Hxy; subst; lia | reflexivity].
Qed.

Local Lemma quote_walk_replace ρ x a e n :
  max_name a < n -> max_name e < n ->
  quote ρ (walk (replacing x a) n e) =
  quote (replace_name ρ x (quote ρ a)) e.
Proof.
  intros Ha He. rewrite quote_walk with (limit:=S (max_name e)); [|lia|].
  - apply quote_ext. intros y _. unfold replacing, replace_name. now destruct (String.eqb y x).
  - intros y Hy. unfold replacing. destruct (String.eqb y x); cbn [max_name]; lia.
Qed.

Local Lemma alpha_walk_replace x a e n :
  max_name a < n -> max_name e < n -> alpha (walk (replacing x a) n e) (subst x a e).
Proof.
  intros Ha He. apply alpha_quote.
  now rewrite quote_walk_replace, quote_subst.
Qed.

Local Lemma alpha_walk_binder x z a c e n :
  max_name a < n -> max_name e < n ->
  alpha (subst (fresh n) (subst x a c)
            (walk (shadow (replacing x a) z (fresh n)) (S n) e))
        (subst x a (subst z c e)).
Proof.
  intros Ha He. apply alpha_quote. repeat rewrite quote_subst.
  rewrite quote_walk with (limit:=S (max_name e)); [|lia|].
  - apply quote_ext. intros y Hy. unfold shadow, replacing.
    set (C := quote (replace_name Free x (quote Free a)) c).
    change (quote (replace_name Free (fresh n) C)
      (if String.eqb y z then EFVar (fresh n)
       else if String.eqb y x then a else EFVar y) =
      (if String.eqb y z then C else replace_name Free x (quote Free a) y)).
    destruct (String.eqb y z).
    + cbn [quote]. unfold replace_name. now rewrite String.eqb_refl.
    + unfold replace_name at 2. destruct (String.eqb y x).
      * apply quote_ignore_name. now rewrite fresh_length.
      * cbn [quote]. unfold replace_name.
        assert (Hneq : String.eqb y (fresh n) = false).
        { apply String.eqb_neq. intro E. subst. rewrite fresh_length in Hy. lia. }
        now rewrite Hneq.
  - apply shadow_bounds. intros y Hy. unfold replacing.
    destruct (String.eqb y x); cbn [max_name]; lia.
Qed.

Local Lemma alpha_open_then_substitute z x a e :
  max_name e < String.length z ->
  alpha (subst z a (subst x (EFVar z) e)) (subst x a e).
Proof.
  intro Hfresh. apply alpha_quote.
  repeat rewrite quote_subst. apply quote_ext. intros y Hy.
  unfold replace_name. destruct (String.eqb y x) eqn:Hx; cbn [quote].
  - rewrite String.eqb_refl. reflexivity.
  - assert (Hz : String.eqb y z = false).
    { apply String.eqb_neq. intros E. subst. lia. }
    now rewrite Hz.
Qed.

(* The runtime judgements retain the shape and label information used
   during evaluation. Observation equivalence permits type conversion when
   evaluation changes a subexpression in a dependent type. *)
Section RuntimeJudgements.
Context (Σ : gctx).
Local Notation g := (global_observations Σ).

Reserved Notation "Γ '⊩' e ':{' l '}' τ"
  (at level 40, e custom oadt at level 99, l constr at level 99, τ custom oadt at level 99).
Reserved Notation "Γ '⊩' τ '::!'"
  (at level 40, τ custom oadt at level 99).

Inductive runtime_type : tctx -> expr -> bool -> expr -> Prop :=
| RTFVar Γ x l τ :
    Γ !! x = Some (l, τ) ->
    Γ ⊩ fvar x :{l} τ
| RTUnit Γ : Γ ⊩ () :{⊥} 𝟙
| RTLit Γ b : Γ ⊩ lit b :{⊥} 𝔹
| RTFun Γ x l τ e :
    Σ !! x = Some (DFun (l, τ) e) ->
    Γ ⊩ gvar x :{l} τ
| RTAbs z h Γ l1 l2 e τ1 τ2 L :
    (forall x, x ∉ L -> <[x:=(l2, τ2)]>Γ ⊩ ,(subst z (EFVar x) e) :{l1} ,(subst h (EFVar x) τ1)) ->
    Γ ⊩ τ2 ::! ->
    Γ ⊩ ,(EAbs z l2 τ2 e) :{l1} (,(EPi h l2 τ2 τ1))
| RTLet z h Γ l1 l2 l e1 e2 τ1 τ2 L :
    Γ ⊩ e1 :{l1} τ1 ->
    (forall x, x ∉ L -> <[x:=(l1, τ1)]>Γ ⊩ ,(subst z (EFVar x) e2) :{l2} ,(subst h (EFVar x) τ2)) ->
    l = l1 ⊔ l2 ->
    Γ ⊩ ,(ELet z e1 e2) :{l} ,(subst h e1 τ2)
| RTApp h Γ l1 l2 e1 e2 τ1 τ2 :
    Γ ⊩ e1 :{l1} (,(EPi h l2 τ2 τ1)) ->
    Γ ⊩ e2 :{l2} τ2 ->
    Γ ⊩ e1 e2 :{l1} ,(subst h e2 τ1)
| RTPair Γ l1 l2 l e1 e2 τ1 τ2 :
    Γ ⊩ e1 :{l1} τ1 ->
    Γ ⊩ e2 :{l2} τ2 ->
    l = l1 ⊔ l2 ->
    Γ ⊩ (e1, e2) :{l} τ1 * τ2
| RTProj Γ l b e τ1 τ2 :
    Γ ⊩ e :{l} τ1 * τ2 ->
    Γ ⊩ π@b e :{l} ite b τ1 τ2
| RTInj Γ l b e τ1 τ2 :
    Γ ⊩ e :{l} ite b τ1 τ2 ->
    Γ ⊩ τ1 + τ2 ::! ->
    Γ ⊩ inj@b<τ1 + τ2> e :{l} τ1 + τ2
| RTIf h Γ l1 l2 l e0 e1 e2 τ :
    Γ ⊩ e0 :{⊥} 𝔹 ->
    Γ ⊩ e1 :{l1} ,(subst h (ELit true) τ) ->
    Γ ⊩ e2 :{l2} ,(subst h (ELit false) τ) ->
    l = l1 ⊔ l2 ->
    Γ ⊩ if e0 then e1 else e2 :{l} ,(subst h e0 τ)
| RTIfNoDep Γ l0 l1 l2 l e0 e1 e2 τ :
    Γ ⊩ e0 :{l0} 𝔹 ->
    Γ ⊩ e1 :{l1} τ ->
    Γ ⊩ e2 :{l2} τ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    Γ ⊩ if e0 then e1 else e2 :{l} τ
| RTCase z u h Γ l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 :
    Γ ⊩ e0 :{⊥} τ1 + τ2 ->
    (forall x, x ∉ L1 -> <[x:=(⊥, τ1)]>Γ ⊩ ,(subst z (EFVar x) e1) :{l1} ,(subst h (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) ->
    (forall x, x ∉ L2 -> <[x:=(⊥, τ2)]>Γ ⊩ ,(subst u (EFVar x) e2) :{l2} ,(subst h (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) ->
    l = l1 ⊔ l2 ->
    Γ ⊩ ,(ECase z u false <{ e0 }> e1 e2) :{l} ,(subst h e0 τ)
| RTCaseNoDep z u Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 :
    Γ ⊩ e0 :{l0} τ1 + τ2 ->
    (forall x, x ∉ L1 -> <[x:=(l0, τ1)]>Γ ⊩ ,(subst z (EFVar x) e1) :{l1} τ) ->
    (forall x, x ∉ L2 -> <[x:=(l0, τ2)]>Γ ⊩ ,(subst u (EFVar x) e2) :{l2} τ) ->
    l = l0 ⊔ l1 ⊔ l2 ->
    Γ ⊩ ,(ECase z u false <{ e0 }> e1 e2) :{l} τ
| RTFold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊩ e :{l} τ ->
    Γ ⊩ fold<X> e :{l} gvar X
| RTUnfold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊩ e :{l} gvar X ->
    Γ ⊩ unfold<X> e :{l} τ
| RTSec Γ l e :
    Γ ⊩ e :{l} 𝔹 ->
    Γ ⊩ s𝔹 e :{l} ~𝔹
| RTMux Γ e0 e1 e2 τ :
    Γ ⊩ e0 :{⊥} ~𝔹 ->
    Γ ⊩ e1 :{⊥} τ ->
    Γ ⊩ e2 :{⊥} τ ->
    oblivious_type_observations g τ ->
    Γ ⊩ mux e0 e1 e2 :{⊥} τ
| RTOInj Γ b e τ1 τ2 :
    Γ ⊩ e :{⊥} ite b τ1 τ2 ->
    Γ ⊩ τ1 ~+ τ2 ::! ->
    Γ ⊩ ~inj@b<τ1 ~+ τ2> e :{⊥} τ1 ~+ τ2
| RTOIf Γ l1 l2 e0 e1 e2 τ :
    Γ ⊩ e0 :{⊥} ~𝔹 ->
    Γ ⊩ e1 :{l1} τ ->
    Γ ⊩ e2 :{l2} τ ->
    Γ ⊩ ~if e0 then e1 else e2 :{⊤} τ
| RTOCase z u Γ l1 l2 e0 e1 e2 τ1 τ2 τ L1 L2 :
    Γ ⊩ e0 :{⊥} τ1 ~+ τ2 ->
    (forall x, x ∉ L1 -> <[x:=(⊥, τ1)]>Γ ⊩ ,(subst z (EFVar x) e1) :{l1} τ) ->
    (forall x, x ∉ L2 -> <[x:=(⊥, τ2)]>Γ ⊩ ,(subst u (EFVar x) e2) :{l2} τ) ->
    Γ ⊩ ,(ECase z u true <{ e0 }> e1 e2) :{⊤} τ
| RTTape Γ l e τ :
    Γ ⊩ e :{l} τ ->
    oblivious_type_observations g τ ->
    Γ ⊩ tape e :{⊥} τ

| RTBoxedLit Γ b : Γ ⊩ [b] :{⊥} ~𝔹
| RTBoxedInj Γ b v ω :
    ovalty <{ [inj@b<ω> v] }> ω ->
    Γ ⊩ [inj@b<ω> v] :{⊥} ω

| RTConv Γ l l' e τ τ' :
    Γ ⊩ e :{l'} τ' ->
    expression_observations_equiv g τ' τ ->
    l' ⊑ l ->
    Γ ⊩ e :{l} τ

with runtime_kind : tctx -> expr -> Prop :=
| RKADT Γ X τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊩ gvar X ::!
| RKUnit Γ : Γ ⊩ 𝟙 ::!
| RKBool Γ l : Γ ⊩ 𝔹{l} ::!
| RKPi z Γ l τ1 τ2 L :
    (forall x, x ∉ L -> <[x:=(l, τ1)]>Γ ⊩ ,(subst z (EFVar x) τ2) ::!) ->
    Γ ⊩ τ1 ::! ->
    Γ ⊩ (,(EPi z l τ1 τ2)) ::!
| RKProd Γ τ1 τ2 :
    Γ ⊩ τ1 ::! ->
    Γ ⊩ τ2 ::! ->
    Γ ⊩ τ1 * τ2 ::!
| RKSum Γ τ1 τ2 :
    Γ ⊩ τ1 ::! ->
    Γ ⊩ τ2 ::! ->
    Γ ⊩ τ1 + τ2 ::!
| RKOSum Γ τ1 τ2 :
    Γ ⊩ τ1 ::! ->
    Γ ⊩ τ2 ::! ->
    Γ ⊩ τ1 ~+ τ2 ::!
| RKOADT z Γ e' e τ X :
    Σ !! X = Some (DOADT z τ e') ->
    Γ ⊩ e :{⊥} τ ->
    Γ ⊩ (gvar X) e ::!
| RKIf Γ e0 τ1 τ2 :
    Γ ⊩ e0 :{⊥} 𝔹 ->
    Γ ⊩ τ1 ::! ->
    Γ ⊩ τ2 ::! ->
    Γ ⊩ if e0 then τ1 else τ2 ::!
| RKCase z u Γ e0 τ1 τ2 τ1' τ2' L1 L2 :
    Γ ⊩ e0 :{⊥} τ1' + τ2' ->
    (forall x, x ∉ L1 -> <[x:=(⊥, τ1')]>Γ ⊩ ,(subst z (EFVar x) τ1) ::!) ->
    (forall x, x ∉ L2 -> <[x:=(⊥, τ2')]>Γ ⊩ ,(subst u (EFVar x) τ2) ::!) ->
    Γ ⊩ ,(ECase z u false <{ e0 }> τ1 τ2) ::!
| RKLet z Γ e τ τ' L :
    Γ ⊩ e :{⊥} τ' ->
    (forall x, x ∉ L -> <[x:=(⊥, τ')]>Γ ⊩ ,(subst z (EFVar x) τ) ::!) ->
    Γ ⊩ ,(ELet z e τ) ::!

where "Γ '⊩' e ':{' l '}' τ" := (runtime_type Γ e l τ)
and "Γ '⊩' τ '::!'" := (runtime_kind Γ τ).

End RuntimeJudgements.

Scheme runtime_type_induction := Induction for runtime_type Sort Prop
  with runtime_kind_induction := Induction for runtime_kind Sort Prop.
Combined Scheme runtime_induction from runtime_type_induction, runtime_kind_induction.

Local Lemma runtime_from_typing Σ :
  gctx_typing Σ ->
  (forall Γ e l τ, typing Σ Γ e l τ -> runtime_type Σ Γ e l τ) /\
  (forall Γ τ k, kinding Σ Γ τ k -> runtime_kind Σ Γ τ).
Proof.
  intros HΣ. apply boxes_ind; intros;
    try solve [eassumption | econstructor; eauto 5 using kinding_oblivious].
  eapply RTConv; [eassumption | |eassumption].
  eapply pared_equiv_observation; eauto using global_observations_expands.
Qed.

Local Definition type_equiv Σ := expression_observations_equiv (global_observations Σ).

Local Lemma type_equiv_refl Σ τ : type_equiv Σ τ τ.
Proof. intros env. apply obs_equiv_refl. Qed.

Local Lemma type_equiv_sym Σ τ τ' : type_equiv Σ τ τ' -> type_equiv Σ τ' τ.
Proof. intros H env. apply obs_equiv_sym, H. Qed.

Local Lemma type_equiv_alpha Σ τ τ' : alpha τ τ' -> type_equiv Σ τ τ'.
Proof. intros H env. now apply alpha_observation. Qed.

Local Lemma runtime_cast Σ Γ e l τ τ' :
  runtime_type Σ Γ e l τ -> type_equiv Σ τ τ' -> runtime_type Σ Γ e l τ'.
Proof.
  intros Hty Heq. eapply RTConv; [exact Hty | exact Heq | destruct l; reflexivity].
Qed.

Local Definition runtime_context_incl Σ (Γ Γ' : tctx) :=
  forall x l τ, Γ !! x = Some (l, τ) ->
  exists τ', Γ' !! x = Some (l, τ') /\ type_equiv Σ τ τ'.

Local Lemma runtime_context_insert Σ Γ Γ' x l τ :
  runtime_context_incl Σ Γ Γ' ->
  runtime_context_incl Σ (<[x:=(l,τ)]>Γ) (<[x:=(l,τ)]>Γ').
Proof.
  intros H y le t Hlookup. destruct (decide (y = x)) as [->|Hne].
  - rewrite lookup_insert_eq in Hlookup. inversion Hlookup; subst.
    exists t. split; [apply lookup_insert_eq | apply type_equiv_refl].
  - rewrite lookup_insert_ne in Hlookup by congruence.
    destruct (H y le t Hlookup) as [t' [Hl Hty]].
    exists t'. split; [now rewrite lookup_insert_ne | exact Hty].
Qed.

Local Lemma runtime_context_monotone Σ :
  (forall Γ e l τ, runtime_type Σ Γ e l τ ->
    forall Γ', runtime_context_incl Σ Γ Γ' -> runtime_type Σ Γ' e l τ) /\
  (forall Γ e, runtime_kind Σ Γ e ->
    forall Γ', runtime_context_incl Σ Γ Γ' -> runtime_kind Σ Γ' e).
Proof.
  apply runtime_induction; intros.
  all: try solve [
    match goal with Hctx : runtime_context_incl _ ?G _, Hl : ?G !! _ = Some (_,_) |- _ =>
      destruct (Hctx _ _ _ Hl) as [t [Ht Heq]];
      eapply runtime_cast; [apply RTFVar; exact Ht | now apply type_equiv_sym]
    end].
  all: try solve [eapply RTConv; eassumption].
  all: try solve [econstructor; eauto 6 using runtime_context_insert].
Qed.

Local Lemma runtime_type_monotone Σ Γ Γ' e l τ :
  runtime_context_incl Σ Γ Γ' ->
  runtime_type Σ Γ e l τ -> runtime_type Σ Γ' e l τ.
Proof. intros Hctx H. exact (proj1 (runtime_context_monotone Σ) _ _ _ _ H _ Hctx). Qed.

Local Lemma runtime_kind_monotone Σ Γ Γ' e :
  runtime_context_incl Σ Γ Γ' ->
  runtime_kind Σ Γ e -> runtime_kind Σ Γ' e.
Proof. intros Hctx H. exact (proj2 (runtime_context_monotone Σ) _ _ H _ Hctx). Qed.

Local Lemma runtime_context_add Σ Γ x entry :
  Γ !! x = None -> runtime_context_incl Σ Γ (<[x:=entry]> Γ).
Proof.
  intros Hx y l τ Hlookup. exists τ. split; [|apply type_equiv_refl].
  destruct (decide (x=y)) as [E|Hne].
  - subst y. pose proof (eq_trans (eq_sym Hx) Hlookup) as Hbad. discriminate Hbad.
  - rewrite lookup_insert_ne by exact Hne. exact Hlookup.
Qed.

Local Lemma runtime_context_convert_entry Σ Γ x l τ τ' :
  type_equiv Σ τ τ' ->
  runtime_context_incl Σ (<[x:=(l,τ)]>Γ) (<[x:=(l,τ')]>Γ).
Proof.
  intros Hty y ly t Hlook. destruct (decide (y=x)) as [->|Hne].
  - rewrite lookup_insert_eq in Hlook. inversion Hlook. subst.
    exists τ'. split; [apply lookup_insert_eq |assumption].
  - exists t. split; [now rewrite !lookup_insert_ne in * |apply type_equiv_refl].
Qed.

Local Lemma alpha_open_body x y e e' z :
  compare_raw false [x] [y] e e' = true ->
  alpha (subst x (EFVar z) e) (subst y (EFVar z) e').
Proof.
  intro H. apply subst_compare; [exact H | cbn; apply String.eqb_refl].
Qed.

Local Lemma type_equiv_alpha_argument Σ x a a' t :
  alpha a a' -> type_equiv Σ (subst x a t) (subst x a' t).
Proof.
  intro H. apply type_equiv_alpha, subst_compare; auto using compare_self.
Qed.

Local Lemma oval_alpha_equal v r : oval v -> alpha v r -> v = r.
Proof.
  unfold alpha. intro H. revert r.
  induction H; intros r Hc; destruct r; cbn [compare_raw] in Hc;
    try discriminate Hc; split_comparisons; use_boolean_equalities;
    try solve [f_equal; eauto].
  f_equal; eauto using otval_compare.
Qed.

Local Ltac alpha_body_induction :=
  intros fresh_name Hfresh;
  match goal with
  | IH : forall u, u ∉ _ -> forall a, alpha (subst _ (EFVar u) _) a -> _ |- _ =>
    eapply IH; [exact Hfresh | eapply alpha_open_body; eassumption]
  end.

Local Lemma runtime_alpha Σ :
  (forall Γ e l τ, runtime_type Σ Γ e l τ ->
    forall e', alpha e e' -> runtime_type Σ Γ e' l τ) /\
  (forall Γ e, runtime_kind Σ Γ e ->
    forall e', alpha e e' -> runtime_kind Σ Γ e').
Proof.
  apply runtime_induction; intros.
  all: try solve [
    match goal with H : type_equiv _ _ _ |- _ =>
      eapply RTConv; [eauto |exact H |eassumption]
    end].
  all: match goal with H : alpha _ _ |- _ => unfold alpha in H end;
    invert_comparison;
    try solve [econstructor; eauto 6 using alpha_open_body].
  all: try solve [
    match goal with H : ovalty _ _ |- _ =>
      assert (Heq := oval_alpha_equal _ _ (ovalty_value _ _ H) ltac:(unfold alpha; cbn [compare_raw]; build_comparisons; eassumption));
      inversion Heq; subst; constructor; assumption
    end].
  all: try solve [econstructor; try eassumption; alpha_body_induction].
  - cbn [same_var] in H. apply String.eqb_eq in H. now subst; constructor.
  - eapply runtime_cast with (τ:=EPi h l e'1 τ1).
    + eapply RTAbs with (L:=L).
      * intros u Hu.
        eapply runtime_type_monotone; [apply runtime_context_convert_entry, type_equiv_alpha; eassumption |].
        match goal with IH : forall z, z ∉ L -> forall a, alpha _ a -> runtime_type _ _ a _ _ |- _ =>
          eapply IH; [exact Hu | apply alpha_open_body; eassumption]
        end.
      * eauto.
    + apply type_equiv_sym, type_equiv_alpha. unfold alpha. cbn [compare_raw].
      build_comparisons; eauto using Bool.eqb_reflx, compare_self.
  - eapply runtime_cast with (τ:=subst h e'1 τ2).
    + eapply RTLet with (L:=L); try solve [eauto].
      alpha_body_induction.
    + apply type_equiv_sym, type_equiv_alpha_argument. eassumption.
  - eapply runtime_cast with (τ:=subst h e'2 τ1).
    + eapply RTApp; eauto.
    + apply type_equiv_sym, type_equiv_alpha_argument. eassumption.
  - eapply runtime_cast with (τ:=ESum false e'1_1 e'1_2).
    + apply RTInj.
      * eapply runtime_cast; [eauto |].
        destruct b0; apply type_equiv_alpha; eassumption.
      * eauto. eapply H0. unfold alpha. cbn [compare_raw].
        build_comparisons; auto.
    + apply type_equiv_sym, type_equiv_alpha. unfold alpha. cbn [compare_raw].
      build_comparisons; auto.
  - eapply runtime_cast with (τ:=subst h e'1 τ).
    + eapply RTIf; eauto.
    + apply type_equiv_sym, type_equiv_alpha_argument. eassumption.
  - eapply runtime_cast with (τ:=subst h e'1 τ).
    + eapply RTCase with (L1:=L1) (L2:=L2); try solve [eauto].
      * alpha_body_induction.
      * alpha_body_induction.
    + apply type_equiv_sym, type_equiv_alpha_argument. eassumption.
  - eapply runtime_cast with (τ:=ESum true e'1_1 e'1_2).
    + apply RTOInj.
      * eapply runtime_cast; [eauto |].
        destruct b0; apply type_equiv_alpha; eassumption.
      * match goal with IH : forall e', alpha (ESum true τ1 τ2) e' -> _ |- _ =>
          apply IH; unfold alpha; cbn [compare_raw]; build_comparisons; auto
        end.
    + apply type_equiv_sym, type_equiv_alpha. unfold alpha. cbn [compare_raw].
      build_comparisons; auto.
  - match goal with Hty : ovalty (EBoxedInj b0 ?ty ?v) ?ty |- _ =>
      assert (Heq : EBoxedInj b0 ty v = EBoxedInj b0 e'1 e'2)
      by (apply oval_alpha_equal; [eapply ovalty_value; exact Hty | unfold alpha;
           cbn [compare_raw]; build_comparisons; auto using Bool.eqb_reflx]);
      inversion Heq; subst; constructor; exact Hty
    end.
  - eapply RKPi with (L:=L).
    + intros u Hu. eapply runtime_kind_monotone; [apply runtime_context_convert_entry; eauto using type_equiv_alpha |].
      match goal with IH : forall z, z ∉ L -> forall a, alpha _ a -> runtime_kind _ _ a |- _ =>
        eapply IH; [exact Hu | apply alpha_open_body; eassumption]
      end.
    + eauto.
Qed.

Local Lemma type_equiv_subst Σ x a a' e e' :
  type_equiv Σ a a' -> type_equiv Σ e e' ->
  type_equiv Σ (subst x a e) (subst x a' e').
Proof.
  intros Ha He env. apply observe_subst_congr.
  - apply Ha.
  - intro v. apply He.
Qed.

Local Lemma valid_boxes_walk e ρ n :
  (forall x, valid_boxes (ρ x)) -> valid_boxes e -> valid_boxes (walk ρ n e).
Proof.
  revert ρ n. induction e; intros ρ n Hr He; cbn [valid_boxes walk] in *;
    destruct_checks; try solve [intuition eauto].
  all: repeat split; try solve [eauto].
  all: first [eapply IHe2 | eapply IHe3]; [|assumption];
    let y := fresh "probe" in intro y; unfold shadow; destruct (String.eqb y _); [exact I | apply Hr].
Qed.

Local Lemma valid_boxes_subst x a e :
  valid_boxes a -> valid_boxes e -> valid_boxes (subst x a e).
Proof.
  intros Ha He. apply valid_boxes_walk; [|exact He].
  intro y. destruct (String.eqb y x); [exact Ha | exact I].
Qed.

Local Lemma valid_boxes_lc e : valid_boxes e -> lc e.
Proof.
  induction e; cbn [valid_boxes]; intro H; destruct_checks;
    try solve [constructor; eauto].
  constructor; [eapply ovalty_type; eassumption | inversion H; subst; eauto using ovalty_value].
Qed.

Local Lemma valid_pared_refl Σ e : valid_boxes e -> pared Σ e e.
Proof. intros H. apply RRefl, valid_boxes_lc, H. Qed.

Local Lemma valid_pared_open Σ x e L :
  valid_boxes e ->
  forall y, y ∉ L -> pared Σ (subst x (EFVar y) e) (subst x (EFVar y) e).
Proof.
  intros H y _. apply valid_pared_refl, valid_boxes_subst; [exact I|exact H].
Qed.

Local Lemma step_pared Σ e e' : step Σ e e' -> valid_boxes e -> pared Σ e e'.
Proof.
  intro H. induction H; intro Hv; cbn [valid_boxes] in Hv; destruct_checks;
    try solve [eauto using SIf, RFun, RProj, RFold, RIf, RSec, ROADT, ROInj,
      RMux, RTapeOIf, RTapePair, RTapeUnitV, RTapeBoxedLit, RTapeBoxedInj,
      RRefl, valid_boxes_lc, valid_pared_refl].
  - eapply RApp with (w:=x) (e1':=v) (e2':=e) (L:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
  - eapply RLet with (w:=x) (e1':=v) (e2':=e) (L:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
  - eapply RCase with (w:=x) (v0:=y) (e0':=v) (e1':=e1) (e2':=e2) (L1:=∅) (L2:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
  - eapply ROCase with (w:=x) (v0:=y) (e1':=e1) (e2':=e2) (L1:=∅) (L2:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
  - destruct H; cbn [valid_boxes] in Hv; destruct_checks;
      try solve [eauto using ROIfApp, ROIfSec, ROIfIf, ROIfProj, ROIfUnfold,
        RRefl, valid_boxes_lc, valid_pared_refl].
    all: try solve [apply ROIfIf with (e1':=v1) (e2':=v2) (e3':=e1) (e4':=e2);
      apply valid_pared_refl; assumption].
    all: match goal with
    | |- pared _ (ECase ?z ?u false _ ?a ?c) _ =>
      eapply ROIfCase with (w:=z) (v0:=u) (e1':=v1) (e2':=v2)
        (e3':=a) (e4':=c) (L1:=∅) (L2:=∅);
      eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc
    end.
  - destruct H; cbn [valid_boxes] in Hv; destruct_checks;
      try solve [eauto using RCgrProd, RCgrSum, RCgrApp, RCgrIf,
        RCgrPair, RCgrProj, RCgrInj, RCgrFold, RCgrUnfold, RCgrSec,
        RCgrTape, RCgrMux, RRefl, valid_boxes_lc, valid_pared_refl].
    + eapply RCgrLet with (L:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
    + eapply RCgrCase with (L1:=∅) (L2:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
    + eapply RCgrCase with (L1:=∅) (L2:=∅); eauto using valid_pared_refl, valid_pared_open, valid_boxes_lc.
Qed.

Local Lemma step_type_equiv Σ e e' :
  gctx_typing Σ -> valid_boxes e -> step Σ e e' -> type_equiv Σ e e'.
Proof.
  intros HΣ Hv Hs. apply (pared_observation Σ (global_observations Σ));
    eauto using global_observations_expands, step_pared.
Qed.

Local Definition runtime_substitution_context Σ x a (Γ Γ' : tctx) :=
  (forall l τ, Γ !! x = Some (l, τ) ->
    runtime_type Σ Γ' a l (subst x a τ)) /\
  (forall y l τ, y <> x -> Γ !! y = Some (l, τ) ->
    exists τ', Γ' !! y = Some (l, τ') /\ type_equiv Σ (subst x a τ) τ').

Local Lemma runtime_substitution_insert Σ x a Γ Γ' y l τ τ' :
  y <> x -> Γ' !! y = None ->
  type_equiv Σ (subst x a τ) τ' ->
  runtime_substitution_context Σ x a Γ Γ' ->
  runtime_substitution_context Σ x a (<[y:=(l,τ)]>Γ) (<[y:=(l,τ')]>Γ').
Proof.
  intros Hne Hnone Hτ [Ha Hrest]. split.
  - intros lx tx Hlook. rewrite lookup_insert_ne in Hlook by exact Hne.
    eapply runtime_type_monotone; [now apply runtime_context_add | now apply Ha].
  - intros z lz tz Hnex Hlook. destruct (decide (z = y)) as [->|Hnez].
    + rewrite lookup_insert_eq in Hlook. inversion Hlook; subst.
      exists τ'. split; [apply lookup_insert_eq |exact Hτ].
    + rewrite lookup_insert_ne in Hlook by congruence.
      destruct (Hrest z lz tz Hnex Hlook) as [t [Hentry Heq]].
      exists t. split; [rewrite lookup_insert_ne by congruence; exact Hentry |exact Heq].
Qed.

Local Lemma type_equiv_subst_preserves Σ x a e e' :
  type_equiv Σ e e' -> type_equiv Σ (subst x a e) (subst x a e').
Proof. intro H. apply type_equiv_subst; auto using type_equiv_refl. Qed.

Local Lemma oblivious_observation_subst g x a τ :
  oblivious_type_observations g τ ->
  oblivious_type_observations g (subst x a τ).
Proof.
  intros H env o Ho. eapply H. now apply (subst_observation g env x a τ o).
Qed.

Local Lemma closed_model_substitution Σ τ κ x a :
  kinding Σ ∅ τ κ -> type_equiv Σ (subst x a τ) τ.
Proof.
  intros H env. eapply obs_equiv_trans; [apply subst_observation |].
  eapply (proj2 (typed_observation_context Σ _)); [exact H |].
  intros z entry Hl; rewrite lookup_empty in Hl; discriminate.
Qed.

Local Lemma type_equiv_trans Σ τ τ' τ'' :
  type_equiv Σ τ τ' -> type_equiv Σ τ' τ'' -> type_equiv Σ τ τ''.
Proof. intros H H' env. eapply obs_equiv_trans; [apply H | apply H']. Qed.

Local Lemma runtime_type_alpha Σ Γ e e' l τ :
  alpha e e' -> runtime_type Σ Γ e l τ -> runtime_type Σ Γ e' l τ.
Proof. intros Ha H. exact (proj1 (runtime_alpha Σ) _ _ _ _ H _ Ha). Qed.

Local Lemma runtime_kind_alpha Σ Γ e e' :
  alpha e e' -> runtime_kind Σ Γ e -> runtime_kind Σ Γ e'.
Proof. intros Ha H. exact (proj2 (runtime_alpha Σ) _ _ H _ Ha). Qed.

Local Lemma alpha_sym_local e e' : alpha e e' -> alpha e' e.
Proof. rewrite !alpha_quote; auto. Qed.

Local Lemma subst_motive_equiv Σ x h a c c' B n :
  max_name a < n -> max_name B < n -> alpha c' (subst x a c) ->
  type_equiv Σ
    (subst (fresh n) c' (walk (shadow (replacing x a) h (fresh n)) (S n) B))
    (subst x a (subst h c B)).
Proof.
  intros Ha HB Hc. eapply type_equiv_trans.
  - apply type_equiv_alpha_argument. exact Hc.
  - apply type_equiv_alpha, alpha_walk_binder; assumption.
Qed.

Local Lemma alpha_variable_subst x a z :
  z <> x -> alpha (EFVar z) (subst x a (EFVar z)).
Proof.
  intro H. cbn [subst walk]. rewrite (proj2 (String.eqb_neq _ _) H).
  apply alpha_quote. reflexivity.
Qed.

Local Definition binder_exclusions (Γ' : tctx) x (L : aset) :=
  L ∪ ({[x]} ∪ dom Γ').

Local Lemma binder_exclusions_spec Γ' x L z :
  z ∉ binder_exclusions Γ' x L ->
  z ∉ L /\ z <> x /\ Γ' !! z = None.
Proof.
  unfold binder_exclusions. rewrite !not_elem_of_union, not_elem_of_singleton, not_elem_of_dom.
  trivial.
Qed.

Local Definition runtime_substitution_property Σ
    (P : tctx -> expr -> expr -> Prop) Γ e τ :=
  forall x a Γ' n, max_name a < n -> max_name e < n ->
  runtime_substitution_context Σ x a Γ Γ' ->
  P Γ' (walk (replacing x a) n e) (subst x a τ).

Local Lemma under_runtime_binder Σ (P : tctx -> expr -> expr -> Prop)
    Γ Γ' (body : expr) (result : atom -> expr) binder x a n l A A' L :
  (forall G e e' t, alpha e e' -> P G e t -> P G e' t) ->
  max_name a < n -> max_name body < n ->
  type_equiv Σ (subst x a A) A' ->
  runtime_substitution_context Σ x a Γ Γ' ->
  (forall z, z ∉ L -> runtime_substitution_property Σ P
    (<[z:=(l,A)]>Γ) (subst binder (EFVar z) body) (result z)) ->
  forall z, z ∉ binder_exclusions Γ' x L ->
  P (<[z:=(l,A')]>Γ')
    (subst (fresh n) (EFVar z)
      (walk (shadow (replacing x a) binder (fresh n)) (S n) body))
    (subst x a (result z)).
Proof.
  intros Hal Ha Hb HA Hctx IH z Hz.
  destruct (binder_exclusions_spec _ _ _ _ Hz) as [HzL [Hzx Hnone]].
  eapply Hal with (e := subst x a (subst binder (EFVar z) body)).
  - apply alpha_sym_local.
    pose proof (alpha_walk_binder x binder a (EFVar z) body n Ha Hb) as H.
    (* The opening variable differs from the substituted variable. *)
    change (alpha (subst (fresh n) (subst x a (EFVar z))
      (walk (shadow (replacing x a) binder (fresh n)) (S n) body))
      (subst x a (subst binder (EFVar z) body))) in H.
    assert (Hvar : subst x a (EFVar z) = EFVar z).
    { cbn [subst walk]. now rewrite (proj2 (String.eqb_neq _ _) Hzx). }
    now rewrite Hvar in H.
  - unfold subst at 1.
    eapply IH; [exact HzL | lia | lia |].
    now apply runtime_substitution_insert.
Qed.

Local Lemma quoted_otval e : otval e -> forall ρ σ, quote ρ e = quote σ e.
Proof. intro H. induction H; intros ρ σ; cbn [quote]; try reflexivity; f_equal; auto. Qed.

Local Lemma rt_type_at_otval_subst Σ x a τ :
  otval τ -> type_equiv Σ τ (subst x a τ).
Proof.
  intro H. apply type_equiv_alpha, alpha_quote. rewrite quote_subst.
  now apply quoted_otval.
Qed.

Local Ltac solve_substituted_type :=
  apply type_equiv_alpha, alpha_quote;
  repeat progress (rewrite quote_subst || (rewrite quote_walk_replace by lia) || cbn [quote]);
  try reflexivity.

Local Definition binder_supply a e := S (Nat.max (max_name a) (max_name e)).
Local Definition substituted_scope x a h B n :=
  walk (shadow (replacing x a) h (fresh n)) (S n) B.

Local Lemma binder_supply_arg a e : max_name a < binder_supply a e.
Proof. unfold binder_supply. lia. Qed.

Local Lemma binder_supply_body a e : max_name e < binder_supply a e.
Proof. unfold binder_supply. lia. Qed.

Local Lemma type_equiv_walk Σ x a e n :
  max_name a < n -> max_name e < n ->
  type_equiv Σ (walk (replacing x a) n e) (subst x a e).
Proof. intros Ha He. apply type_equiv_alpha. now apply alpha_walk_replace. Qed.

Local Lemma runtime_pi_domain_change Σ z l A A' B :
  type_equiv Σ A A' -> type_equiv Σ (EPi z l A B) (EPi z l A' B).
Proof.
  intros H env o. pose proof (H env) as Henv.
  destruct o; compare_observations; destruct side; compare_observations.
Qed.

Local Lemma runtime_app_substitution Σ Γ x a h f arg original_arg A B lf la :
  runtime_type Σ Γ f lf (subst x a (EPi h la A B)) ->
  runtime_type Σ Γ arg la (subst x a A) ->
  alpha arg (subst x a original_arg) ->
  runtime_type Σ Γ (EApp f arg) lf (subst x a (subst h original_arg B)).
Proof.
  intros Hf Ha Harg.
  set (n := binder_supply a (EPi h la A B)).
  eapply runtime_cast with (τ:=subst (fresh n) arg (substituted_scope x a h B n)).
  - eapply RTApp.
    + exact Hf.
    + eapply runtime_cast; [exact Ha | apply type_equiv_sym, type_equiv_walk; unfold n, binder_supply; cbn [max_name]; lia].
  - apply subst_motive_equiv; [unfold n, binder_supply; cbn [max_name]; lia |
      unfold n, binder_supply; cbn [max_name]; lia | exact Harg].
Qed.

Local Lemma alpha_substituted_case_arg x a z tag s t :
  z <> x ->
  alpha (EInj false tag (ESum false (subst x a s) (subst x a t)) (EFVar z))
        (subst x a (EInj false tag (ESum false s t) (EFVar z))).
Proof.
  intro H. apply alpha_quote.
  cbn [quote]. repeat rewrite quote_subst.
  cbn [quote]. decompose_nameless.
  unfold replace_name. now rewrite (proj2 (String.eqb_neq _ _) H).
Qed.

Local Lemma runtime_closed_global_type Σ x a X τ :
  gctx_typing Σ -> Σ !! X = Some (DADT τ) ->
  type_equiv Σ (subst x a τ) τ.
Proof.
  intros HΣ Hl. pose proof (map_Forall_lookup_1 _ _ _ _ HΣ Hl) as Hd.
  inversion Hd; subst; eauto using closed_model_substitution.
Qed.

Local Lemma runtime_closed_fun_type Σ x a X l τ body :
  gctx_typing Σ -> Σ !! X = Some (DFun (l,τ) body) ->
  type_equiv Σ (subst x a τ) τ.
Proof.
  intros HΣ Hl. pose proof (map_Forall_lookup_1 _ _ _ _ HΣ Hl) as Hd.
  inversion Hd; subst; eauto using closed_model_substitution.
Qed.

Local Lemma runtime_closed_oadt_type Σ x a X z τ body :
  gctx_typing Σ -> Σ !! X = Some (DOADT z τ body) ->
  type_equiv Σ (subst x a τ) τ.
Proof.
  intros HΣ Hl. pose proof (map_Forall_lookup_1 _ _ _ _ HΣ Hl) as Hd.
  inversion Hd; subst; eauto using closed_model_substitution.
Qed.

Local Ltac runtime_walk_bounds :=
  repeat match goal with
  | H : Nat.max _ _ < _ |- _ => apply Nat.max_lub_lt_iff in H as [? ?]
  end.

Local Ltac typed_substitution_body sigma ctx exclusions old_type codomain label :=
  eapply under_runtime_binder with
    (P:=fun G e τ => runtime_type sigma G e label τ)
    (Γ:=ctx) (L:=exclusions) (A:=old_type) (result:=codomain);
    [intros; eapply runtime_type_alpha; eassumption | assumption | assumption |
     eauto using type_equiv_refl, type_equiv_sym, type_equiv_walk |
     eassumption | eassumption | eassumption].

Local Ltac kinded_substitution_body sigma ctx exclusions old_type :=
  eapply under_runtime_binder with
    (P:=fun G e _ => runtime_kind sigma G e)
    (Γ:=ctx) (L:=exclusions) (A:=old_type) (result:=fun _ => EUnitT);
    [intros; eapply runtime_kind_alpha; eassumption | assumption | assumption |
     eauto using type_equiv_refl, type_equiv_sym, type_equiv_walk |
     eassumption | eassumption | eassumption].

Local Ltac apply_kind_walk :=
  match goal with
  | H : forall x a G n, _ -> _ -> _ -> runtime_kind _ G (walk _ n ?e) |-
    runtime_kind _ _ (walk _ _ ?e) =>
      eapply H; try assumption; cbn [max_name]; lia
  end.

Local Lemma runtime_walk_substitution Σ :
  gctx_typing Σ ->
  (forall Γ e l τ, runtime_type Σ Γ e l τ ->
    runtime_substitution_property Σ (fun G e t => runtime_type Σ G e l t) Γ e τ) /\
  (forall Γ e, runtime_kind Σ Γ e ->
    runtime_substitution_property Σ (fun G e _ => runtime_kind Σ G e) Γ e EUnitT).
Proof.
  intros HΣ. apply runtime_induction; unfold runtime_substitution_property in *; intros.
  all: match goal with
  | H : runtime_substitution_context _ ?xarg ?arg _ ?target,
    Hsize : max_name ?whole < ?count |- context [walk (replacing ?xarg ?arg) ?count ?whole] =>
    try rename H into Hctx; try rename xarg into free_name; try rename arg into value;
    try rename count into supply; try rename target into Target;
    cbn [max_name] in Hsize; runtime_walk_bounds
  end.
  all: cbn [walk].
  all: try solve [
    match goal with H : expression_observations_equiv _ _ _ |- _ => idtac end;
    eapply RTConv; [eauto | apply type_equiv_subst_preserves; eassumption | eassumption]].
  all: try solve [
    first [apply RTUnit | apply RTLit | apply RTBoxedLit | apply RKUnit | apply RKBool |
      eapply RKADT | eapply RKProd | eapply RKSum | eapply RKOSum |
      eapply RTSec | eapply RKIf];
    eauto 5].
  - unfold replacing. destruct (String.eqb x free_name) eqn:Hx.
    + apply String.eqb_eq in Hx. subst x. eapply (proj1 Hctx); eassumption.
    + apply String.eqb_neq in Hx.
      destruct ((proj2 Hctx) _ _ _ Hx e) as [t [Ht Heq]].
      eapply runtime_cast; [exact (RTFVar Σ Target x l t Ht) | now apply type_equiv_sym].
  - eapply runtime_cast; [eapply RTFun; eassumption |].
    apply type_equiv_sym. eauto using runtime_closed_fun_type.
  - set (nt := binder_supply value (EPi h l2 τ2 τ1)).
    eapply runtime_cast with (τ:=EPi (fresh nt) l2
      (walk (replacing free_name value) supply τ2) (substituted_scope free_name value h τ1 nt)).
    + eapply RTAbs with (L:=binder_exclusions Target free_name L).
      * intros fresh_var Hfresh_var.
        eapply runtime_cast with (τ:=subst free_name value (subst h (EFVar fresh_var) τ1)).
        -- typed_substitution_body Σ Γ L τ2 (fun y => subst h (EFVar y) τ1) l1.
        -- apply type_equiv_sym, subst_motive_equiv.
           ++ unfold nt, binder_supply; cbn [max_name]; lia.
           ++ unfold nt, binder_supply; cbn [max_name]; lia.
           ++ apply alpha_variable_subst.
           match goal with Hf : _ ∉ binder_exclusions _ _ _ |- _ =>
             exact (proj1 (proj2 (binder_exclusions_spec _ _ _ _ Hf))) end.
      * eauto.
    + change (type_equiv Σ
        (EPi (fresh nt) l2 (walk (replacing free_name value) supply τ2)
          (substituted_scope free_name value h τ1 nt))
        (EPi (fresh nt) l2 (walk (replacing free_name value) nt τ2)
          (substituted_scope free_name value h τ1 nt))).
      apply runtime_pi_domain_change.
      eapply type_equiv_trans; [apply type_equiv_walk; assumption |].
      apply type_equiv_sym, type_equiv_walk; unfold nt, binder_supply; cbn [max_name]; lia.
  - set (nt := binder_supply value τ2).
    eapply runtime_cast with (τ:=subst (fresh nt)
      (walk (replacing free_name value) supply e1)
      (substituted_scope free_name value h τ2 nt)).
    + eapply RTLet with (L:=binder_exclusions Target free_name L) (τ1:=subst free_name value τ1);
        try solve [eauto].
      intros u Hu.
      eapply runtime_cast with (τ:=subst free_name value (subst h (EFVar u) τ2)).
      * typed_substitution_body Σ Γ L τ1 (fun y => subst h (EFVar y) τ2) l2.
      * apply type_equiv_sym, subst_motive_equiv;
          try (unfold nt, binder_supply; cbn [max_name]; lia).
        apply alpha_variable_subst.
           match goal with Hf : _ ∉ binder_exclusions _ _ _ |- _ =>
             exact (proj1 (proj2 (binder_exclusions_spec _ _ _ _ Hf))) end.
    + apply subst_motive_equiv; try (unfold nt, binder_supply; lia); now apply alpha_walk_replace.
  - eapply runtime_app_substitution; eauto using alpha_walk_replace.
  - eapply runtime_cast with (τ:=EProd (subst free_name value τ1) (subst free_name value τ2)).
    + eapply RTPair; eauto.
    + solve_substituted_type.
  - destruct b; (eapply RTProj with (τ1:=subst free_name value τ1) (τ2:=subst free_name value τ2);
      eapply runtime_cast; [eauto| solve_substituted_type]).
  - eapply runtime_cast with (τ:=ESum false (walk (replacing free_name value) supply τ1)
        (walk (replacing free_name value) supply τ2)).
    + apply RTInj.
      * destruct b; (eapply runtime_cast; [eauto | apply type_equiv_sym, type_equiv_walk; assumption]).
      * change (runtime_kind Σ Target (walk (replacing free_name value) supply (ESum false τ1 τ2))); apply_kind_walk.
    + solve_substituted_type.
  - set (nt := binder_supply value τ).
    eapply runtime_cast with (τ:=subst (fresh nt)
      (walk (replacing free_name value) supply e0) (substituted_scope free_name value h τ nt)).
    + eapply RTIf; try solve [eauto].
      * eapply runtime_cast; [eauto |].
        apply type_equiv_sym, subst_motive_equiv;
          try (unfold nt, binder_supply; lia); apply alpha_quote; reflexivity.
      * eapply runtime_cast; [eauto |].
        apply type_equiv_sym, subst_motive_equiv;
          try (unfold nt, binder_supply; lia); apply alpha_quote; reflexivity.
    + apply subst_motive_equiv; try (unfold nt, binder_supply; lia); now apply alpha_walk_replace.
  - eapply RTIfNoDep; eauto.
  - set (nt := binder_supply value τ).
    eapply runtime_cast with (τ:=subst (fresh nt) (walk (replacing free_name value) supply e0)
      (substituted_scope free_name value h τ nt)).
    + eapply RTCase with (L1:=binder_exclusions Target free_name L1)
        (L2:=binder_exclusions Target free_name L2)
        (τ1:=subst free_name value τ1) (τ2:=subst free_name value τ2).
      * eapply runtime_cast; [eauto | solve_substituted_type].
      * intros fr Hfr.
        eapply runtime_cast with (τ:=subst free_name value
          (subst h (EInj false true (ESum false τ1 τ2) (EFVar fr)) τ)).
        -- typed_substitution_body Σ Γ L1 τ1
            (fun y => subst h (EInj false true (ESum false τ1 τ2) (EFVar y)) τ) l1.
        -- apply type_equiv_sym, subst_motive_equiv;
          try (unfold nt, binder_supply; cbn [max_name]; lia).
           apply alpha_substituted_case_arg.
           match goal with Hf : _ ∉ binder_exclusions _ _ _ |- _ =>
             exact (proj1 (proj2 (binder_exclusions_spec _ _ _ _ Hf))) end.
      * intros fr Hfr.
        eapply runtime_cast with (τ:=subst free_name value
          (subst h (EInj false false (ESum false τ1 τ2) (EFVar fr)) τ)).
        -- typed_substitution_body Σ Γ L2 τ2
            (fun y => subst h (EInj false false (ESum false τ1 τ2) (EFVar y)) τ) l2.
        -- apply type_equiv_sym, subst_motive_equiv;
          try (unfold nt, binder_supply; cbn [max_name]; lia).
           apply alpha_substituted_case_arg.
           match goal with Hf : _ ∉ binder_exclusions _ _ _ |- _ =>
             exact (proj1 (proj2 (binder_exclusions_spec _ _ _ _ Hf))) end.
      * assumption.
    + apply subst_motive_equiv; try (unfold nt, binder_supply; lia); now apply alpha_walk_replace.
  - eapply RTCaseNoDep with (L1:=binder_exclusions Target free_name L1)
      (L2:=binder_exclusions Target free_name L2)
      (τ1:=subst free_name value τ1) (τ2:=subst free_name value τ2).
    + eapply runtime_cast; [eauto | solve_substituted_type].
    + intros fr Hfr. typed_substitution_body Σ Γ L1 τ1 (fun _ : atom => τ) l1.
    + intros fr Hfr. typed_substitution_body Σ Γ L2 τ2 (fun _ : atom => τ) l2.
    + assumption.
  - eapply RTFold; [eassumption |].
    eapply runtime_cast; [eauto | eauto using runtime_closed_global_type].
  - eapply runtime_cast; [eapply RTUnfold; eauto |].
    apply type_equiv_sym. eauto using runtime_closed_global_type.
  - eapply RTMux; eauto using oblivious_observation_subst.
  - eapply runtime_cast with (τ:=ESum true (walk (replacing free_name value) supply τ1)
        (walk (replacing free_name value) supply τ2)).
    + apply RTOInj.
      * destruct b; (eapply runtime_cast; [eauto | apply type_equiv_sym, type_equiv_walk; assumption]).
      * change (runtime_kind Σ Target (walk (replacing free_name value) supply (ESum true τ1 τ2))); apply_kind_walk.
    + solve_substituted_type.
  - eapply RTOIf; eauto.
  - eapply RTOCase with (L1:=binder_exclusions Target free_name L1)
      (L2:=binder_exclusions Target free_name L2)
      (τ1:=subst free_name value τ1) (τ2:=subst free_name value τ2).
    + eapply runtime_cast; [eauto | solve_substituted_type].
    + intros fr Hfr. typed_substitution_body Σ Γ L1 τ1 (fun _ : atom => τ) l1.
    + intros fr Hfr. typed_substitution_body Σ Γ L2 τ2 (fun _ : atom => τ) l2.
  - eapply RTTape; eauto using oblivious_observation_subst.
  - eapply runtime_cast; [apply RTBoxedInj; eassumption |].
    apply rt_type_at_otval_subst. eapply ovalty_type; eassumption.
  - eapply RKPi with (L:=binder_exclusions Target free_name L).
    + intros fr Hfr. kinded_substitution_body Σ Γ L τ1.
    + eauto.
  - eapply RKOADT; [eassumption |].
    eapply runtime_cast; [eauto | eauto using runtime_closed_oadt_type].
  - eapply RKCase with (L1:=binder_exclusions Target free_name L1)
      (L2:=binder_exclusions Target free_name L2)
      (τ1':=subst free_name value τ1') (τ2':=subst free_name value τ2').
    + eapply runtime_cast; [eauto | solve_substituted_type].
    + intros fr Hfr. kinded_substitution_body Σ Γ L1 τ1'.
    + intros fr Hfr. kinded_substitution_body Σ Γ L2 τ2'.
  - eapply RKLet with (L:=binder_exclusions Target free_name L) (τ':=subst free_name value τ').
    + eauto.
    + intros fr Hfr. kinded_substitution_body Σ Γ L τ'.
Qed.

Local Lemma runtime_valid_boxes Σ :
  (forall Γ e l τ, runtime_type Σ Γ e l τ -> valid_boxes e) /\
  (forall Γ e, runtime_kind Σ Γ e -> valid_boxes e).
Proof.
  apply runtime_induction; cbn; intros;
    repeat match goal with
    | H : forall x, x ∉ ?L -> valid_boxes (subst _ _ _) |- _ =>
        let Hopen := fresh "Hopen" in
        pose proof (H (base.fresh L) (is_fresh L)) as Hopen;
        apply opened_valid_boxes in Hopen; clear H
    end; intuition eauto.
Qed.

Local Lemma runtime_oblivious_weak_value Σ :
  forall Γ v l τ, runtime_type Σ Γ v l τ -> l = false -> wval v ->
    oblivious_type_observations (global_observations Σ) τ ->
    exists ty, ovalty v ty /\ expression_observations_equiv (global_observations Σ) τ ty.
Proof.
  intros Γ v l τ Htyping.
  induction Htyping; intros Hlabel Hval Hshape;
    try solve [inversion Hval | discriminate Hlabel].
  - exists EUnitT. split; [constructor | intros env; apply obs_equiv_refl].
  - specialize (Hshape empty_env (TypeHead (HeadBool false)) eq_refl). inversion Hshape.
  - specialize (Hshape empty_env (TypeHead (HeadPi l2)) eq_refl). inversion Hshape.
  - subst l. destruct l1, l2; try discriminate Hlabel.
    inversion Hval; subst.
    destruct (oblivious_type_product _ _ _ Hshape) as [Hshape1 Hshape2].
    destruct (IHHtyping1 eq_refl ltac:(assumption) Hshape1) as [ω1 [Hv1 Hω1]].
    destruct (IHHtyping2 eq_refl ltac:(assumption) Hshape2) as [ω2 [Hv2 Hω2]].
    exists (EProd ω1 ω2). split; [now constructor | now apply observe_product_congr].
  - assert (Ho : observe (global_observations Σ) empty_env (ESum false τ1 τ2)
      (TypeHead (HeadSum false))) by (left; reflexivity).
    specialize (Hshape _ _ Ho). inversion Hshape.
  - assert (Ho : observe (global_observations Σ) empty_env (EGVar X) (TypeHead (HeadADT X))).
    { cbn [observe]. apply global_observations_unfold. unfold global_layer.
      match goal with H : Σ !! X = _ |- _ => rewrite H; reflexivity end. }
    specialize (Hshape _ _ Ho). inversion Hshape.
  - exists (EBool true). split; [constructor | intros env; apply obs_equiv_refl].
  - exists ω. split; [assumption | intros env; apply obs_equiv_refl].
  - subst l.
    assert (Hl' : l' = false).
    { match goal with Hle : l' ⊑ false |- _ =>
        destruct l'; [change False in Hle; contradiction | reflexivity]
      end. }
    assert (Hequiv : expression_observations_equiv (global_observations Σ) τ' τ)
      by assumption.
    assert (Hshape' : oblivious_type_observations (global_observations Σ) τ').
    { intros env o Ho. apply (Hshape env o). now apply (Hequiv env o). }
    destruct (IHHtyping Hl' Hval Hshape') as [ty [Hv Hty]].
    exists ty. split; [exact Hv | intros env].
    eapply obs_equiv_trans with (b := observe (global_observations Σ) env τ').
    + apply obs_equiv_sym, Hequiv.
    + apply Hty.
Qed.

Local Ltac split_conjunctions :=
  repeat lazymatch goal with |- _ /\ _ => split end.

Local Lemma type_equiv_product_inv Σ A B A' B' :
  type_equiv Σ (EProd A B) (EProd A' B') ->
  type_equiv Σ A A' /\ type_equiv Σ B B'.
Proof.
  intros H. split; intros env o.
  - pose proof (H env (TypeField true o)) as Heq.
    cbn [observe observe_fields] in Heq. intuition discriminate.
  - pose proof (H env (TypeField false o)) as Heq.
    cbn [observe observe_fields] in Heq. intuition discriminate.
Qed.

Local Lemma type_equiv_sum_inv Σ l l' A B A' B' :
  type_equiv Σ (ESum l A B) (ESum l' A' B') ->
  l = l' /\ type_equiv Σ A A' /\ type_equiv Σ B B'.
Proof.
  intros H. split_conjunctions.
  - pose proof (proj1 (H empty_env (TypeHead (HeadSum l))) (or_introl eq_refl)) as Heq.
    cbn [observe observe_fields] in Heq. destruct Heq as [Heq|Heq]; [congruence|contradiction].
  - intros env o. pose proof (H env (TypeField true o)) as Heq.
    cbn [observe observe_fields] in Heq. intuition discriminate.
  - intros env o. pose proof (H env (TypeField false o)) as Heq.
    cbn [observe observe_fields] in Heq. intuition discriminate.
Qed.

Local Lemma type_equiv_pi_inv Σ x y l l' A B A' B' :
  type_equiv Σ (EPi x l A B) (EPi y l' A' B') ->
  l = l' /\ type_equiv Σ A A' /\
    (forall arg, type_equiv Σ (subst x arg B) (subst y arg B')).
Proof.
  intro H. split_conjunctions.
  - pose proof (proj1 (H empty_env (TypeHead (HeadPi l))) eq_refl) as Heq.
    cbn [observe] in Heq. congruence.
  - intros env o. exact (H env (TypeField true o)).
  - intros arg env o.
    rewrite (subst_observation (global_observations Σ) env x arg B o).
    rewrite (subst_observation (global_observations Σ) env y arg B' o).
    rewrite (observe_full_binding (global_observations Σ) env x
      (observe (global_observations Σ) env arg) B o).
    rewrite (observe_full_binding (global_observations Σ) env y
      (observe (global_observations Σ) env arg) B' o).
    split; intros [ds [Hds Hb]]; exists ds; split; try assumption;
      now apply (H env (PiBody ds o)).
Qed.

Local Lemma type_equiv_adt_inv Σ X Y A B :
  Σ !! X = Some (DADT A) -> Σ !! Y = Some (DADT B) ->
  type_equiv Σ (EGVar X) (EGVar Y) -> X = Y.
Proof.
  intros Hx Hy Heq.
  assert (H : global_observations Σ X (TypeHead (HeadADT X))).
  { apply global_observations_unfold. unfold global_layer. now rewrite Hx. }
  apply (proj1 (Heq empty_env (TypeHead (HeadADT X)))) in H.
  change (global_observations Σ Y (TypeHead (HeadADT X))) in H.
  apply global_observations_unfold in H. unfold global_layer in H.
  rewrite Hy in H. congruence.
Qed.

Local Lemma runtime_leak_le_trans (l l' l'' : bool) : l ⊑ l' -> l' ⊑ l'' -> l ⊑ l''.
Proof. destruct l,l',l''; cbv; tauto. Qed.

Local Lemma runtime_leak_raise Σ Γ e l l' τ :
  runtime_type Σ Γ e l τ -> l ⊑ l' -> runtime_type Σ Γ e l' τ.
Proof. intros Hty Hle. eapply RTConv; [exact Hty | apply type_equiv_refl | exact Hle]. Qed.

Local Lemma runtime_leak_top Σ Γ e l τ :
  runtime_type Σ Γ e l τ -> runtime_type Σ Γ e true τ.
Proof. intros H. eapply runtime_leak_raise; [exact H | destruct l; exact I]. Qed.

Local Lemma runtime_abs_inv Σ Γ x la A e lf T :
  runtime_type Σ Γ (EAbs x la A e) lf T ->
  exists h B L, type_equiv Σ (EPi h la A B) T /\
    (forall z, z ∉ L ->
      runtime_type Σ (<[z:=(la,A)]>Γ) (subst x (EFVar z) e) lf (subst h (EFVar z) B)).
Proof.
  intro H. remember (EAbs x la A e) as term eqn:E.
  induction H; inversion E; subst.
  - eauto using type_equiv_refl.
  - destruct IHruntime_type as [h0 [B [L [Heq Hb]]]]; [reflexivity |].
    exists h0, B, L. split; [eapply type_equiv_trans; eassumption |].
    intros z Hz. eapply runtime_leak_raise; eauto.
Qed.

Local Lemma runtime_pair_inv Σ Γ a c l T :
  runtime_type Σ Γ (EPair a c) l T ->
  exists A B, type_equiv Σ (EProd A B) T /\
    runtime_type Σ Γ a l A /\ runtime_type Σ Γ c l B.
Proof.
  intro H. remember (EPair a c) as term eqn:E.
  induction H; inversion E; subst.
  - exists τ1, τ2. split_conjunctions; [apply type_equiv_refl| |].
    + eapply runtime_leak_raise; [eassumption | destruct l1,l2; exact I].
    + eapply runtime_leak_raise; [eassumption | destruct l1,l2; exact I].
  - destruct IHruntime_type as [A [B [Heq [Ha Hc]]]]; [reflexivity |].
    exists A, B. split_conjunctions; eauto using type_equiv_trans, runtime_leak_raise.
Qed.

Local Lemma runtime_inj_inv Σ Γ b ann v l T :
  runtime_type Σ Γ (EInj false b ann v) l T ->
  exists A B, type_equiv Σ (ESum false A B) T /\
    runtime_type Σ Γ v l (if b then A else B).
Proof.
  intro H. remember (EInj false b ann v) as term eqn:E.
  induction H; inversion E; subst.
  - eauto using type_equiv_refl.
  - destruct IHruntime_type as [A [B [Heq Hv]]]; [reflexivity |].
    exists A,B. eauto using type_equiv_trans, runtime_leak_raise.
Qed.

Local Lemma runtime_fold_inv Σ Γ X v l T :
  runtime_type Σ Γ (EFold X v) l T ->
  exists τ, Σ !! X = Some (DADT τ) /\
    type_equiv Σ (EGVar X) T /\ runtime_type Σ Γ v l τ.
Proof.
  intro H. remember (EFold X v) as term eqn:E.
  induction H; inversion E; subst.
  - eauto using type_equiv_refl.
  - destruct IHruntime_type as [A [Hl [Heq Hv]]]; [reflexivity |].
    exists A. eauto using type_equiv_trans, runtime_leak_raise.
Qed.

Local Lemma runtime_boxed_inj_inv Σ Γ b ann v l T :
  runtime_type Σ Γ (EBoxedInj b ann v) l T ->
  ovalty (EBoxedInj b ann v) ann /\ type_equiv Σ ann T.
Proof.
  intro H. remember (EBoxedInj b ann v) as term eqn:E.
  induction H; inversion E; subst.
  - auto using type_equiv_refl.
  - destruct IHruntime_type as [Hv Heq]; [reflexivity |].
    eauto using type_equiv_trans.
Qed.

Local Lemma runtime_oif_inv Σ Γ guard a c l τ :
  runtime_type Σ Γ (EIte true guard a c) l τ ->
  l = true /\ runtime_type Σ Γ guard false (EBool true) /\
    runtime_type Σ Γ a true τ /\ runtime_type Σ Γ c true τ.
Proof.
  intro H. remember (EIte true guard a c) as term eqn:E.
  induction H; inversion E; subst.
  - split_conjunctions; eauto using runtime_leak_top.
  - destruct IHruntime_type as [-> [Hg [Ha Hc]]]; [reflexivity |].
    assert (l = true) as ->.
    { destruct l; [reflexivity | exfalso; eassumption]. }
    split_conjunctions; eauto using runtime_cast.
Qed.

Local Lemma runtime_type_substitute Σ x a Γ Γ' e l τ :
  gctx_typing Σ -> runtime_substitution_context Σ x a Γ Γ' ->
  runtime_type Σ Γ e l τ -> runtime_type Σ Γ' (subst x a e) l (subst x a τ).
Proof.
  intros HΣ Hctx He. unfold subst at 1.
  exact (proj1 (runtime_walk_substitution Σ HΣ) _ _ _ _ He x a Γ'
    (binder_supply a e) (binder_supply_arg a e) (binder_supply_body a e) Hctx).
Qed.

Local Lemma runtime_kind_substitute Σ x a Γ Γ' e :
  gctx_typing Σ -> runtime_substitution_context Σ x a Γ Γ' ->
  runtime_kind Σ Γ e -> runtime_kind Σ Γ' (subst x a e).
Proof.
  intros HΣ Hctx He. unfold subst.
  exact (proj2 (runtime_walk_substitution Σ HΣ) _ _ He x a Γ'
    (binder_supply a e) (binder_supply_arg a e) (binder_supply_body a e) Hctx).
Qed.

Local Lemma alpha_subst_fresh x v e :
  max_name e < String.length x -> alpha (subst x v e) e.
Proof.
  intros H. apply alpha_quote. rewrite quote_subst.
  now apply quote_ignore_name.
Qed.

Local Lemma runtime_substitute_single Σ z v la A :
  max_name A < String.length z ->
  runtime_type Σ ∅ v la A ->
  runtime_substitution_context Σ z v (<[z:=(la,A)]>∅) ∅.
Proof.
  intros Hlen Hty. split.
  - intros l τ Hl. rewrite lookup_insert_eq in Hl. inversion Hl; subst.
    eapply runtime_cast; [exact Hty |apply type_equiv_sym, type_equiv_alpha, alpha_subst_fresh; exact Hlen].
  - intros y l τ Hne Hl. rewrite lookup_insert_ne, lookup_empty in Hl by congruence. discriminate.
Qed.

Local Lemma runtime_instantiate Σ x a la A l e target (result : atom -> expr) L cutoff :
  gctx_typing Σ -> runtime_type Σ ∅ a la A ->
  (forall z, z ∉ L -> runtime_type Σ (<[z:=(la,A)]>∅)
    (subst x (EFVar z) e) l (result z)) ->
  (forall z, cutoff < String.length z -> type_equiv Σ (subst z a (result z)) target) ->
  runtime_type Σ ∅ (subst x a e) l target.
Proof.
  intros HΣ Ha Hb Heq.
  destruct (fresh_above L (Nat.max cutoff (Nat.max (max_name A) (max_name e))))
    as [z [Hz Hlen]].
  eapply runtime_cast with (τ:=subst z a (result z)).
  - eapply runtime_type_alpha with (e:=subst z a (subst x (EFVar z) e)).
    + apply alpha_open_then_substitute. lia.
    + eapply runtime_type_substitute with (Γ:=<[z:=(la,A)]>∅);
        [exact HΣ | apply runtime_substitute_single; [lia|exact Ha] | exact (Hb z Hz)].
  - apply Heq. lia.
Qed.

Local Lemma runtime_kind_instantiate Σ x a la A e L :
  gctx_typing Σ -> runtime_type Σ ∅ a la A ->
  (forall z, z ∉ L -> runtime_kind Σ (<[z:=(la,A)]>∅) (subst x (EFVar z) e)) ->
  runtime_kind Σ ∅ (subst x a e).
Proof.
  intros HΣ Ha Hb.
  destruct (fresh_above L (Nat.max (max_name A) (max_name e))) as [z [Hz Hlen]].
  eapply runtime_kind_alpha with (e:=subst z a (subst x (EFVar z) e)).
  - apply alpha_open_then_substitute. lia.
  - eapply runtime_kind_substitute with (Γ:=<[z:=(la,A)]>∅);
      [exact HΣ | apply runtime_substitute_single; [lia|exact Ha] | exact (Hb z Hz)].
Qed.

Local Lemma runtime_beta_instantiate Σ x h a la A l e B L :
  gctx_typing Σ -> runtime_type Σ ∅ a la A ->
  (forall z, z ∉ L ->
    runtime_type Σ (<[z:=(la,A)]>∅) (subst x (EFVar z) e) l (subst h (EFVar z) B)) ->
  runtime_type Σ ∅ (subst x a e) l (subst h a B).
Proof.
  intros HΣ Ha Hb. eapply runtime_instantiate with (cutoff:=max_name B) (result:=fun z => subst h (EFVar z) B);
    try eassumption.
  intros z Hz. apply type_equiv_alpha. now apply alpha_open_then_substitute.
Qed.

Local Lemma runtime_simple_instantiate Σ x a la A l e B L :
  gctx_typing Σ -> runtime_type Σ ∅ a la A ->
  (forall z, z ∉ L ->
    runtime_type Σ (<[z:=(la,A)]>∅) (subst x (EFVar z) e) l B) ->
  runtime_type Σ ∅ (subst x a e) l B.
Proof.
  intros HΣ Ha Hb. eapply runtime_instantiate with (cutoff:=max_name B) (result:=fun _ => B);
    try eassumption.
  intros z Hz. apply type_equiv_alpha. now apply alpha_subst_fresh.
Qed.

Local Lemma runtime_case_instantiate Σ x h a A l e B L b ann ann' :
  gctx_typing Σ -> runtime_type Σ ∅ a false A ->
  (forall z, z ∉ L ->
    runtime_type Σ (<[z:=(false,A)]>∅) (subst x (EFVar z) e) l
      (subst h (EInj false b ann (EFVar z)) B)) ->
  runtime_type Σ ∅ (subst x a e) l (subst h (EInj false b ann' a) B).
Proof.
  intros HΣ Ha Hb.
  eapply runtime_instantiate with (cutoff:=max_name B) (result:=fun z => subst h (EInj false b ann (EFVar z)) B); try eassumption.
  intros z Hz env.
  intro o.
  rewrite (subst_observation (global_observations Σ) env z a _ o).
  rewrite (subst_observation (global_observations Σ) (env_set env z
    (observe (global_observations Σ) env a)) h _ B o).
  rewrite (subst_observation (global_observations Σ) env h _ B o).
  split; intro Ho;
    eapply observe_monotone_within with (n:=max_name B);
    [reflexivity | apply env_incl_refl | | exact Ho |
     reflexivity | apply env_incl_refl | | exact Ho].
  all: intros y Hlen t; unfold env_set; destruct (String.eqb y h).
  all: try solve [cbn [observe]; destruct t; cbn [observe]; try tauto;
                   unfold env_set; rewrite String.eqb_refl; tauto].
  all: assert (Hne : String.eqb y z = false)
       by (apply String.eqb_neq; intro E; subst y; lia);
    now rewrite Hne.
Qed.

Local Definition runtime_preservation Σ e e' :=
  (forall l τ, runtime_type Σ ∅ e l τ -> runtime_type Σ ∅ e' l τ) /\
  (runtime_kind Σ ∅ e -> runtime_kind Σ ∅ e').

Local Ltac runtime_source_inversion Hty :=
  lazymatch type of Hty with
  | runtime_type _ _ ?src _ _ =>
    let s := fresh "source" in
    let E := fresh "Esource" in
    let G := fresh "Empty" in
    let EG := fresh "Econtext" in
    remember src as s eqn:E in Hty;
    remember (∅ : tctx) as G eqn:EG in Hty |- *;
    induction Hty; inversion E; subst;
    try solve [eapply RTConv;
      [solve [eauto 3] | eassumption | eassumption]]
  end.

Local Lemma sum_step_shape Σ keep A B e' :
  step Σ (ESum keep A B) e' -> exists A' B', e' = ESum keep A' B'.
Proof.
  inversion 1; subst;
    match goal with
    | H : lectx _ |- _ => destruct H; discriminate
    | H : ectx _ |- _ => destruct H; cbn in *; try discriminate;
        repeat match goal with H : ESum _ _ _ = ESum _ _ _ |- _ => inversion H; subst; clear H end;
        eauto
    end.
Qed.

Local Lemma runtime_context_preserves Σ frame e e' :
  gctx_typing Σ ->
  ectx frame -> step Σ e e' -> runtime_preservation Σ e e' ->
  runtime_preservation Σ (frame e) (frame e').
Proof.
  intros HΣ Hframe Hs [Htype Hkind].
  assert (Hconvert : valid_boxes e -> type_equiv Σ e' e).
  { intro H. apply type_equiv_sym. eauto using step_type_equiv. }
  split.
  - intros l τ Hrt. destruct Hframe; runtime_source_inversion Hrt.
    all: try solve [econstructor; eauto 5].
    all: try solve [
      eapply runtime_cast;
      [econstructor; eauto 5 |
       apply type_equiv_subst; [apply Hconvert;
         first [eapply (proj1 (runtime_valid_boxes Σ)); eassumption |
                eapply (proj2 (runtime_valid_boxes Σ)); eassumption] |
         apply type_equiv_refl]]].
    all: try solve [
      match goal with
      | H : runtime_kind ?sig ∅ (ESum true ?A ?B) |-
          runtime_type _ _ (EInj true ?tag _ _) _ _ =>
          destruct (sum_step_shape _ _ _ _ _ Hs) as [A' [B' ->]];
          assert (HE : type_equiv sig (ESum true A' B') (ESum true A B)) by
            (apply Hconvert; exact (proj2 (runtime_valid_boxes sig) _ _ H));
          destruct (type_equiv_sum_inv _ _ _ _ _ _ _ HE) as [_ [HA HB]];
          eapply runtime_cast; [eapply RTOInj | exact HE];
          [destruct tag; (eapply runtime_cast; [eassumption | now apply type_equiv_sym]) |
           now apply Hkind]
      end].
  - intros Hrk. destruct Hframe; inversion Hrk; subst; try solve [econstructor; eauto 5].
    exfalso. exact (oadt_name_stuck Σ X z τ e'0 e' H3 Hs).
Qed.

Local Lemma runtime_lectx_preserves Σ frame bit v1 v2 :
  lectx frame ->
  runtime_preservation Σ (frame (EIte true (EBoxedLit bit) v1 v2))
    (EIte true (EBoxedLit bit) (frame v1) (frame v2)).
Proof.
  intro Hframe. split.
  - intros l τ Hrt. destruct Hframe; runtime_source_inversion Hrt.
    all: match goal with H : runtime_type _ _ (EIte true _ _ _) _ _ |- _ =>
      destruct (runtime_oif_inv _ _ _ _ _ _ _ H) as [Hflag [Hg [Ha Hc]]];
      try discriminate Hflag; subst
    end.
    all: apply RTOIf with (l1:=true) (l2:=true); try assumption;
      solve [eapply RTApp; eassumption | eapply RTSec; eassumption |
        eapply RTProj; eassumption | eapply RTUnfold; eassumption |
        eapply RTIfNoDep; eauto |
        eapply RTCaseNoDep; eauto].
  - intro H. destruct Hframe; inversion H; subst.
    all: match goal with H : runtime_type _ _ (EIte true _ _ _) _ _ |- _ =>
      destruct (runtime_oif_inv _ _ _ _ _ _ _ H) as [Hbad _]; discriminate Hbad
    end.
Qed.

Local Lemma runtime_gvar_inv Σ Γ X l T :
  runtime_type Σ Γ (EGVar X) l T ->
  exists level τ e, Σ !! X = Some (DFun (level,τ) e) /\
    type_equiv Σ τ T /\ level ⊑ l.
Proof.
  intro H. remember (EGVar X) as term eqn:E.
  induction H; inversion E; subst.
  - eexists _,_,_. split_conjunctions; [eassumption |apply type_equiv_refl | destruct l; exact I].
  - destruct IHruntime_type as [level [A [body [Hl [HEq Hle]]]]]; [reflexivity |].
    exists level,A,body. split_conjunctions; eauto using type_equiv_trans, runtime_leak_le_trans.
Qed.

Local Lemma runtime_ovalty_typed Σ Γ v τ :
  ovalty v τ -> runtime_type Σ Γ v false τ.
Proof.
  intro H. induction H.
  - apply RTUnit.
  - apply RTBoxedLit.
  - eapply RTPair; [exact IHovalty1 | exact IHovalty2 | reflexivity].
  - apply RTBoxedInj. now apply OTOSum.
Qed.

Local Lemma otval_observations g A :
  otval A -> oblivious_type_observations g A.
Proof.
  intro H. induction H; intros env o Ho; cbn [observe observe_fields] in Ho.
  - subst; constructor.
  - subst; constructor.
  - destruct Ho as [Ho | Ho]; [subst; constructor |].
    destruct o; cbn [observe_fields] in Ho; try contradiction.
    + destruct Ho as [Heq Hobs]. constructor. destruct side; eauto.
    + destruct Ho as [Heq _]. discriminate Heq.
  - destruct Ho as [Ho | Ho]; [subst; constructor |].
    destruct o; cbn [observe_fields] in Ho; try contradiction.
    + destruct Ho as [Heq Hobs]. constructor. destruct side; eauto.
    + destruct Ho as [Heq _]. discriminate Heq.
Qed.

Local Lemma runtime_oblivious_payload Σ Γ v ω :
  otval ω -> runtime_type Σ Γ v false ω -> wval v -> ovalty v ω.
Proof.
  intros Ho Ht Hv.
  destruct (runtime_oblivious_weak_value _ _ _ _ _ Ht eq_refl Hv (otval_observations _ _ Ho))
    as [A [Ha Hobs]].
  assert (ω = A) as ->.
  { eapply observed_oblivious_type_unique; [exact Ho | eapply ovalty_type; exact Ha |].
    apply (Hobs empty_env). }
  exact Ha.
Qed.

Local Lemma runtime_primitive_safe Σ Γ v l τ :
  (v = EUnitV \/ (exists b, v = EBoxedLit b) \/ (exists b ann p, v = EBoxedInj b ann p)) ->
  runtime_type Σ Γ v l τ -> runtime_type Σ Γ v false τ.
Proof.
  intros Hp H. induction H;
    try solve [destruct Hp as [E|[[b' E]|[b' [ann [p E]]]]]; discriminate E];
    eauto using RTUnit, RTBoxedLit, RTBoxedInj, runtime_cast.
Qed.

Local Lemma runtime_tape_pair Σ a c l τ :
  runtime_type Σ ∅ (EPair a c) l τ ->
  oblivious_type_observations (global_observations Σ) τ ->
  runtime_type Σ ∅ (EPair (ETape a) (ETape c)) false τ.
Proof.
  intros H Hshape. destruct (runtime_pair_inv _ _ _ _ _ _ H) as [A [B [Hab [Ha Hb]]]].
  assert (Hshape' : oblivious_type_observations (global_observations Σ) (EProd A B)).
  { intros env o Ho. apply (Hshape env o). now apply (Hab env o). }
  destruct (oblivious_type_product _ _ _ Hshape') as [HA HB].
  eapply runtime_cast; [|exact Hab].
  eapply RTPair with (l1:=false) (l2:=false); [eapply RTTape | eapply RTTape | reflexivity]; eassumption.
Qed.

Local Lemma runtime_inj_payload Σ Γ b ann v l A B :
  runtime_type Σ Γ (EInj false b ann v) l (ESum false A B) ->
  runtime_type Σ Γ v l (if b then A else B).
Proof.
  intro H. destruct (runtime_inj_inv _ _ _ _ _ _ _ H) as [C [D [Heq Hv]]].
  destruct (type_equiv_sum_inv _ _ _ _ _ _ _ Heq) as [_ [HL HR]].
  destruct b; eapply runtime_cast; eassumption.
Qed.

Local Lemma runtime_pair_components Σ Γ a c l A B :
  runtime_type Σ Γ (EPair a c) l (EProd A B) ->
  runtime_type Σ Γ a l A /\ runtime_type Σ Γ c l B.
Proof.
  intro H. destruct (runtime_pair_inv _ _ _ _ _ _ H) as [C [D [Heq [Ha Hc]]]].
  destruct (type_equiv_product_inv _ _ _ _ _ Heq) as [HL HR].
  split; eapply runtime_cast; eassumption.
Qed.

Local Lemma runtime_fold_payload Σ Γ X Y v l A :
  Σ !! X = Some (DADT A) ->
  runtime_type Σ Γ (EFold Y v) l (EGVar X) ->
  runtime_type Σ Γ v l A.
Proof.
  intros Hx H. destruct (runtime_fold_inv _ _ _ _ _ _ H) as [B [Hy [Heq Hv]]].
  assert (Y = X) as -> by (eapply type_equiv_adt_inv; eassumption).
  rewrite Hx in Hy. inversion Hy; subst. assumption.
Qed.

Local Lemma runtime_boxed_arguments Σ Γ b ω1 ω2 v d1 d2 τ1 τ2 :
  runtime_type Σ Γ (EBoxedInj b (ESum true ω1 ω2) v) false (ESum true τ1 τ2) ->
  ovalty d1 ω1 -> ovalty d2 ω2 ->
  runtime_type Σ Γ v false (if b then τ1 else τ2) /\
    runtime_type Σ Γ d1 false τ1 /\ runtime_type Σ Γ d2 false τ2.
Proof.
  intros H Hd1 Hd2.
  destruct (runtime_boxed_inj_inv _ _ _ _ _ _ _ H) as [Hv Heq].
  destruct (type_equiv_sum_inv _ _ _ _ _ _ _ Heq) as [_ [H1 H2]].
  inversion Hv; subst.
  split_conjunctions; try solve [eapply runtime_cast; [eapply runtime_ovalty_typed; eassumption | eassumption]].
  destruct b; (eapply runtime_cast; [eapply runtime_ovalty_typed; eassumption | eassumption]).
Qed.

Local Ltac raise_joined_label :=
  eapply runtime_leak_raise; [eassumption |
    repeat match goal with l : bool |- _ => destruct l end; exact I].

Local Lemma runtime_step_preservation Σ e e' :
  gctx_typing Σ -> step Σ e e' -> runtime_preservation Σ e e'.
Proof.
  intros HΣ Hs. induction Hs.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      match goal with Hf : runtime_type _ _ (EAbs _ _ _ _) _ _ |- _ =>
        destruct (runtime_abs_inv _ _ _ _ _ _ _ _ Hf) as [h0 [B [L [Heq Hbody]]]]
      end.
      destruct (type_equiv_pi_inv _ _ _ _ _ _ _ _ _ Heq) as [Hlabel [Hdom Hcod]].
      subst.
      eapply runtime_cast; [eapply runtime_beta_instantiate |apply Hcod].
      * exact HΣ.
      * eapply runtime_cast; [eassumption | now apply type_equiv_sym].
      * exact Hbody.
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_leak_raise with (l:=l2).
      * eapply runtime_beta_instantiate; eassumption.
      * destruct l1, l2; exact I.
    + intro Hkind. inversion Hkind; subst. eapply runtime_kind_instantiate; eassumption.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt;
        destruct b; raise_joined_label.
    + intro Hkind. inversion Hkind; subst. destruct b; assumption.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      * match goal with Hscrut : runtime_type _ _ (EInj false _ _ _) _ _ |- _ =>
          pose proof (runtime_inj_payload _ _ _ _ _ _ _ _ Hscrut) as Hpayload
        end.
        destruct b.
        -- eapply runtime_leak_raise.
           ++ exact (runtime_case_instantiate Σ x h v τ1 l1 e1 τ0 L1
                true (ESum false τ1 τ2) τ HΣ Hpayload H0).
           ++ destruct l1, l2; exact I.
        -- eapply runtime_leak_raise.
           ++ exact (runtime_case_instantiate Σ y h v τ2 l2 e2 τ0 L2
                false (ESum false τ1 τ2) τ HΣ Hpayload H2).
           ++ destruct l1, l2; exact I.
      * match goal with Hscrut : runtime_type _ _ (EInj false _ _ _) _ _ |- _ =>
          pose proof (runtime_inj_payload _ _ _ _ _ _ _ _ Hscrut) as Hpayload
        end.
        destruct b;
          [eapply runtime_leak_raise with (l:=l1) | eapply runtime_leak_raise with (l:=l2)];
          [eapply runtime_simple_instantiate; eassumption | destruct l0, l1, l2; exact I |
           eapply runtime_simple_instantiate; eassumption | destruct l0, l1, l2; exact I].
    + intro Hkind. inversion Hkind; subst.
      match goal with Hscrut : runtime_type _ _ (EInj false _ _ _) _ _ |- _ =>
        pose proof (runtime_inj_payload _ _ _ _ _ _ _ _ Hscrut) as Hpayload
      end.
      destruct b; eapply runtime_kind_instantiate; eassumption.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      match goal with Hp : runtime_type _ _ (EPair _ _) _ _ |- _ =>
        destruct (runtime_pair_components _ _ _ _ _ _ _ Hp); destruct b; assumption
      end.
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_fold_payload; eassumption.
    + inversion 1.
  - split.
    + intros lev result_type Hrt. destruct (runtime_gvar_inv _ _ _ _ _ Hrt)
        as [level [A [body [Hlook [HEq Hle]]]]].
      rewrite H in Hlook. inversion Hlook; subst; clear Hlook.
      match goal with H : Σ !! x = Some (DFun _ _) |- _ =>
        pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as Hd; inversion Hd; subst; clear Hd
      end.
      eapply RTConv.
      * eapply (proj1 (runtime_from_typing Σ HΣ)); eassumption.
      * exact HEq.
      * exact Hle.
    + inversion 1; subst; congruence.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      match goal with Hg : runtime_type _ _ (EGVar X) _ _ |- _ =>
        destruct (runtime_gvar_inv _ _ _ _ _ Hg) as [level [A [body [Hl _]]]];
        congruence
      end.
    + intro Hkind. inversion Hkind; subst.
      rewrite H0 in H4. inversion H4; subst; clear H4.
      pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H0) as Hd.
      inversion Hd; subst; clear Hd.
      eapply runtime_kind_instantiate with (L:=L); [exact HΣ |eassumption |].
      intros z' Hz'. eapply (proj2 (runtime_from_typing Σ HΣ)); eauto.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_leak_raise; [apply RTBoxedLit | destruct l; exact I].
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      apply RTBoxedInj, OTOSum.
      * eapply runtime_oblivious_payload;
          [match goal with H : otval (ESum _ _ _) |- _ => inversion H; destruct b; assumption end |
           eassumption |now apply oval_is_wval].
      * match goal with H : otval (ESum _ _ _) |- _ => inversion H; destruct b; assumption end.
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt. destruct b; assumption.
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      destruct (runtime_boxed_arguments Σ ∅ b ω1 ω2 v v1 v2 τ1 τ2 Hrt H0 H1)
        as [Hpayload [Hd1 Hd2]].
      eapply RTOIf with (l1:=l1) (l2:=l2); [apply RTBoxedLit | |].
      * destruct b.
        -- exact (runtime_simple_instantiate Σ x v false τ1 l1 e1 τ L1 HΣ Hpayload H2).
        -- exact (runtime_simple_instantiate Σ x v1 false τ1 l1 e1 τ L1 HΣ Hd1 H2).
      * destruct b.
        -- exact (runtime_simple_instantiate Σ y v2 false τ2 l2 e2 τ L2 HΣ Hd2 H4).
        -- exact (runtime_simple_instantiate Σ y v false τ2 l2 e2 τ L2 HΣ Hpayload H4).
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      match goal with H : runtime_type _ _ (EIte true _ _ _) _ _ |- _ =>
        destruct (runtime_oif_inv _ _ _ _ _ _ _ H) as [_ [Hg [Ha Hc]]]
      end.
      apply RTMux; [exact Hg | eapply RTTape; eassumption | eapply RTTape; eassumption | assumption].
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_tape_pair; eassumption.
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_primitive_safe; [left; reflexivity |eassumption].
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_primitive_safe; [right; left; eauto |eassumption].
    + inversion 1.
  - split.
    + intros lev T Hrt. runtime_source_inversion Hrt.
      eapply runtime_primitive_safe; [right; right; eauto |eassumption].
    + inversion 1.
  - now apply runtime_lectx_preserves.
  - eapply runtime_context_preserves; eassumption.
Qed.

Local Definition runtime_well_formed Σ Γ e :=
  (exists label τ, runtime_type Σ Γ e label τ) \/ runtime_kind Σ Γ e.

Local Lemma runtime_position_type Σ Γ frame e l τ :
  ectx frame -> runtime_type Σ Γ (frame e) l τ -> runtime_well_formed Σ Γ e.
Proof.
  intros Hctx Htyping. remember (frame e) as whole eqn:Heq.
  revert frame e Hctx Heq.
  induction Htyping; intros frame hole Hctx Heq;
    try solve [eapply IHHtyping; eassumption];
    destruct Hctx; inversion Heq; subst;
    first [solve [left; eauto] | right; eauto].
Qed.

Local Lemma runtime_position_kind Σ Γ frame e :
  ectx frame -> runtime_kind Σ Γ (frame e) ->
  runtime_well_formed Σ Γ e \/ exists X, e = EGVar X.
Proof.
  intros Hctx Hkind. remember (frame e) as whole eqn:Heq.
  revert frame e Hctx Heq.
  induction Hkind; intros frame hole Hctx Heq;
    destruct Hctx; inversion Heq; subst;
    first [solve [left; left; eauto] | solve [left; right; eauto] | right; eauto].
Qed.

Local Lemma runtime_position_well_formed Σ Γ e sub :
  evaluation_position e sub ->
  (forall X, sub <> EGVar X) ->
  runtime_well_formed Σ Γ e -> runtime_well_formed Σ Γ sub.
Proof.
  intro Hpos. induction Hpos as [e | frame e sub Hctx Hsub IH]; [trivial |].
  intros Hnot [[l [τ Htyped]] | Hkind].
  - apply IH; [exact Hnot |]. eapply runtime_position_type; eassumption.
  - destruct (runtime_position_kind _ _ _ _ Hctx Hkind) as [Hty | [X HX]].
    + now apply IH.
    + subst e. exfalso. apply (Hnot X), global_evaluation_position, Hsub.
Qed.

Local Lemma runtime_ready_mux_root Σ Γ bit v1 v2 l T :
  runtime_type Σ Γ (EMux (EBoxedLit bit) v1 v2) l T -> wval v1 -> wval v2 -> v1 ≈ v2.
Proof.
  intros Ht H1 H2. remember (EMux (EBoxedLit bit) v1 v2) as e eqn:E.
  induction Ht; inversion E; subst; try solve [eauto].
  match goal with
  | Hobs : oblivious_type_observations _ ?τ,
    Ha : runtime_type _ _ ?a _ ?τ, Hw : wval ?a |- _ =>
    destruct (runtime_oblivious_weak_value _ _ _ _ _ Ha eq_refl Hw Hobs)
      as [A [Ha' HA]]; clear Ha
  end.
  match goal with
  | Hobs : oblivious_type_observations _ ?τ,
    Hc : runtime_type _ _ ?c _ ?τ, Hw : wval ?c |- _ =>
    destruct (runtime_oblivious_weak_value _ _ _ _ _ Hc eq_refl Hw Hobs)
      as [B [Hb' HB]]
  end.
  assert (A = B) as EAB.
  { eapply observed_oblivious_type_unique with (env:=empty_env);
      try solve [eapply ovalty_type; eassumption].
    eapply obs_equiv_trans; [apply obs_equiv_sym, HA | apply HB]. }
  subst. eapply ovalty_compare; eassumption.
Qed.

Local Lemma runtime_mux_not_kind Σ Γ guard v1 v2 :
  runtime_kind Σ Γ (EMux guard v1 v2) -> False.
Proof. inversion 1. Qed.

Local Lemma runtime_ready_muxes Σ Γ e :
  runtime_well_formed Σ Γ e -> ready_muxes_agree e.
Proof.
  intros H bit v1 v2 Hpos H1 H2.
  destruct (runtime_position_well_formed Σ Γ _ _ Hpos ltac:(discriminate) H)
    as [[l [τ Ht]] | Hz].
  - eapply runtime_ready_mux_root; eassumption.
  - exfalso. eapply runtime_mux_not_kind; eassumption.
Qed.

Local Lemma runtime_state_boxes Σ Γ e :
  runtime_well_formed Σ Γ e -> valid_boxes e.
Proof.
  intros [[l [τ Ht]] | Hk].
  - exact (proj1 (runtime_valid_boxes Σ) _ _ _ _ Ht).
  - exact (proj2 (runtime_valid_boxes Σ) _ _ Hk).
Qed.

Theorem obliviousness Σ e1 e2 τ1 τ2 :
  Σ; e1 ▷ τ1 ->
  Σ; e2 ▷ τ2 ->
  e1 ≈ e2 ->
  trace_indistinguishable Σ e1 e2.
Proof.
  intros [HΣ H1] [_ H2] Hcompare.
  destruct (runtime_from_typing Σ HΣ) as [Hruntime _].
  eapply trace_indistinguishable_from_invariant with
    (invariant := runtime_well_formed Σ ∅); try exact Hcompare.
  - intros e H. split; [eapply runtime_state_boxes | eapply runtime_ready_muxes]; exact H.
  - intros e e' H He.
    destruct (runtime_step_preservation Σ e e' HΣ He) as [Ht Hk].
    destruct H as [[l [τ Hv]] | Hu].
    + left. exists l, τ. now apply Ht.
    + right. now apply Hk.
  - left. exists false, τ1. now apply Hruntime.
  - left. exists false, τ2. now apply Hruntime.
Qed.
