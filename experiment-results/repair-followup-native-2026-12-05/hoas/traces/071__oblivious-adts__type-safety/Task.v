From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.syntax.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

Import syntax.notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Definition stuck (Σ : gctx) (e : expr) : Prop :=
  nf (@step Σ) e /\ ¬val e.

From Stdlib Require Import Lia Strings.String Lists.List.

Local Ltac simplify_views :=
  rewrite ?view_EBVar, ?view_EFVar, ?view_EGVar, ?view_EUnitT,
    ?view_EBool, ?view_EProd, ?view_ESum, ?view_EPi, ?view_EUnitV,
    ?view_ELit, ?view_EAbs, ?view_EApp, ?view_ELet, ?view_EIte,
    ?view_EPair, ?view_EProj, ?view_EInj, ?view_ECase, ?view_EFold,
    ?view_EUnfold, ?view_ESec, ?view_ETape, ?view_EMux,
    ?view_EBoxedLit, ?view_EBoxedInj in *.

Local Ltac expr_inject H :=
  apply (f_equal view) in H;
  rewrite ?view_EBVar, ?view_EFVar, ?view_EGVar, ?view_EUnitT,
    ?view_EBool, ?view_EProd, ?view_ESum, ?view_EPi, ?view_EUnitV,
    ?view_ELit, ?view_EAbs, ?view_EApp, ?view_ELet, ?view_EIte,
    ?view_EPair, ?view_EProj, ?view_EInj, ?view_ECase, ?view_EFold,
    ?view_EUnfold, ?view_ESec, ?view_ETape, ?view_EMux,
    ?view_EBoxedLit, ?view_EBoxedInj in H;
  inversion H; clear H; subst.

Local Ltac clear_expr_equalities :=
  repeat match goal with
  | H : @eq expr _ _ |- _ => expr_inject H
  end.

Local Lemma some_fresh (L : aset) n :
  exists x : atom, x ∉ L /\ n < String.length x.
Proof.
  assert (Hbound : forall (xs : list atom), exists m,
      forall x, x ∈ xs -> String.length x <= m).
  { induction xs as [|a xs [m Hm]].
    - exists 0. intros x Hx. inversion Hx.
    - exists (Nat.max (String.length a) m).
      intros x Hx. apply elem_of_cons in Hx as [->|Hx]; [lia|specialize (Hm x Hx); lia]. }
  destruct (Hbound (elements L)) as [m Hm].
  assert (Hlong : forall k, exists x : atom, String.length x = k).
  { induction k as [|k [x Hx]].
    - exists EmptyString. reflexivity.
    - exists (String (Ascii.ascii_of_nat 97) x). simpl. now rewrite Hx. }
  destruct (Hlong (S (Nat.max m n))) as [x Hx].
  exists x. split; [|lia].
  intros Hin. apply elem_of_elements in Hin.
  specialize (Hm x Hin). lia.
Qed.

Local Lemma oval_weak e : oval e -> wval e.
Proof. induction 1; constructor; assumption. Qed.

Local Lemma oval_oblivious_weak e : oval e -> woval e.
Proof. induction 1; constructor; assumption. Qed.

Local Lemma typed_oblivious_value v T :
  ovalty v T -> oval v /\ otval T.
Proof.
  induction 1 as [|b|v1 v2 T1 T2 H1 IH1 H2 IH2|b v T1 T2 Hv [Hoval Htype] Hother].
  - split; constructor.
  - split; constructor.
  - destruct IH1, IH2. split; constructor; assumption.
  - assert (otval (ESum true T1 T2)) by (constructor; destruct b; assumption).
    split; [constructor; assumption|assumption].
Qed.

Local Lemma oblivious_type_inhabited T : otval T -> exists v, ovalty v T.
Proof.
  induction 1 as [| |T1 T2 HT1 [v1 Hv1] HT2 [v2 Hv2]|
                    T1 T2 HT1 [v1 Hv1] HT2 [v2 Hv2]].
  - exists EUnitV. constructor.
  - exists (EBoxedLit false). constructor.
  - exists (EPair v1 v2). constructor; assumption.
  - exists (EBoxedInj true (ESum true T1 T2) v1). constructor; assumption.
Qed.

Local Lemma safe_weak_is_value Σ Γ e T :
  Σ; Γ ⊢ e :{false} T -> wval e -> val e.
Proof.
  intros H. remember false as l eqn:Hl. induction H; intro Hv;
    try solve [inversion Hv; clear_expr_equalities; constructor; eauto].
  - inversion Hv; clear_expr_equalities.
    destruct l1, l2; simpl in *; try discriminate.
    constructor; auto.
  - discriminate.
  - subst l. assert (l' = false) by (destruct l'; [contradiction|reflexivity]).
    auto.
Qed.

Local Lemma expr_height_ind (P : expr -> Prop) :
  (forall e, (forall u, height u < height e -> P u) -> P e) ->
  forall e, P e.
  intros H.
  assert (A : forall n e, height e = n -> P e).
  { intro n. induction (Nat.lt_wf_0 n) as [n _ IH].
    intros e <-. apply H. intros u Hu. now apply (IH (height u) Hu). }
  intro e. exact (A _ e eq_refl).
Qed.

Local Ltac smaller :=
  repeat rewrite run_height;
  repeat match goal with
  | |- context [height (EProd _ _)] => rewrite (height_view (EProd _ _)); simplify_views
  | |- context [height (ESum _ _ _)] => rewrite (height_view (ESum _ _ _)); simplify_views
  | |- context [height (EPi _ _ _)] => rewrite (height_view (EPi _ _ _)); simplify_views
  | |- context [height (EAbs _ _ _)] => rewrite (height_view (EAbs _ _ _)); simplify_views
  | |- context [height (EApp _ _)] => rewrite (height_view (EApp _ _)); simplify_views
  | |- context [height (ELet _ _)] => rewrite (height_view (ELet _ _)); simplify_views
  | |- context [height (EIte _ _ _ _)] => rewrite (height_view (EIte _ _ _ _)); simplify_views
  | |- context [height (EPair _ _)] => rewrite (height_view (EPair _ _)); simplify_views
  | |- context [height (EProj _ _)] => rewrite (height_view (EProj _ _)); simplify_views
  | |- context [height (EInj _ _ _ _)] => rewrite (height_view (EInj _ _ _ _)); simplify_views
  | |- context [height (ECase _ _ _ _)] => rewrite (height_view (ECase _ _ _ _)); simplify_views
  | |- context [height (EFold _ _)] => rewrite (height_view (EFold _ _)); simplify_views
  | |- context [height (EUnfold _ _)] => rewrite (height_view (EUnfold _ _)); simplify_views
  | |- context [height (ESec _)] => rewrite (height_view (ESec _)); simplify_views
  | |- context [height (ETape _)] => rewrite (height_view (ETape _)); simplify_views
  | |- context [height (EMux _ _ _)] => rewrite (height_view (EMux _ _ _)); simplify_views
  end; cbn; lia.

Local Lemma scoped_mono e : forall k j, k <= j -> scoped k e -> scoped j e.
Proof.
  induction e as [e IH] using expr_height_ind.
  intros k j Hkj H.
  rewrite <- (pack_view e) in * at 1.
  destruct (view e); cbn [pack] in *;
    rewrite (scoped_view k) in H; rewrite (scoped_view j);
    simplify_views; try tauto; try lia.
  all: repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end; repeat split.
  all: try solve [eapply IH; [smaller|exact Hkj|eassumption]].
  all: rewrite (scoped_read j _ EmptyString).
  all: eapply (IH _ _ (S k) (S j)).
  all: try solve [lia|now apply scoped_read].
  Unshelve.
  all: smaller.
Qed.

Local Lemma lc_scoped e : lc e -> scoped 0 e.
Proof.
  induction 1; rewrite scoped_view; simplify_views; try tauto.
  all: repeat split; try assumption.
  all: match goal with
  | H : forall x : atom, x ∉ ?L -> scoped 0 (run ?b (EFVar x))
    |- scoped_binder 0 ?b =>
      destruct (some_fresh L 0) as [x [Hx _]];
      rewrite (scoped_read 0 b x);
      eapply (scoped_mono _ 0); [lia|exact (H x Hx)]
  end.
Qed.

Local Definition subst_expr x u e := run (abstract_atom x e) u.

Local Ltac unfold_subst :=
  unfold subst_expr in *;
  rewrite ?open_template_EBVar, ?open_template_EFVar, ?open_template_EGVar,
    ?open_template_EUnitT, ?open_template_EBool, ?open_template_EProd,
    ?open_template_ESum, ?open_template_EPi, ?open_template_EUnitV,
    ?open_template_ELit, ?open_template_EAbs, ?open_template_EApp,
    ?open_template_ELet, ?open_template_EIte, ?open_template_EPair,
    ?open_template_EProj, ?open_template_EInj, ?open_template_ECase,
    ?open_template_EFold, ?open_template_EUnfold, ?open_template_ESec,
    ?open_template_ETape, ?open_template_EMux, ?open_template_EBoxedLit,
    ?open_template_EBoxedInj in *;
  fold subst_expr in *.

Local Lemma fresh_abstraction (b : binder) L n x :
  exists y, y ∉ L /\ n < String.length y /\ y <> x /\
    abstract_atom y (run b (EFVar y)) = b.
Proof.
  destruct (abstract_after_read b) as [m Hm].
  destruct (some_fresh (L ∪ {[x]}) (Nat.max n m)) as [y [Hy Hlen]].
  exists y. assert (y ∉ L /\ y <> x) as [HL Hx] by set_solver.
  split; [exact HL|]. split; [lia|]. split; [exact Hx|apply Hm; lia].
Qed.

Local Lemma subst_self e :
  lc e -> forall x, subst_expr x (EFVar x) e = e.
Proof.
  induction 1; intro z; unfold_subst;
    try solve [reflexivity | f_equal; auto].
  all: try (destruct (String.eqb z x) eqn:E; [now apply String.eqb_eq in E as ->|reflexivity]).
  all: f_equal; auto.
  all: match goal with
  | HL : forall x, x ∉ ?L -> lc (run ?b (EFVar x)),
    IH : forall x, x ∉ ?L -> forall y, run (abstract_atom y (run ?b (EFVar x))) (EFVar y) = _
    |- under_atom ?z ?b (EFVar ?z) = ?b =>
      destruct (fresh_abstraction b L (local_name_bound (EFVar z)) z)
        as [y [Hy [Hbound [Hneq Hab]]]];
      rewrite <- Hab at 1;
      rewrite under_abstract by (try congruence; auto using lc_scoped);
      change (abstract_atom y (subst_expr z (EFVar z) (run b (EFVar y))) = b);
      unfold subst_expr; now rewrite IH
  end.
Qed.

Local Lemma subst_open_fresh (b : binder) x u y :
  y <> x -> local_name_bound u < String.length y ->
  abstract_atom y (run b (EFVar y)) = b ->
  lc (run b (EFVar y)) -> lc (subst_expr x u (run b (EFVar y))) ->
  run (under_atom x b u) (EFVar y) = subst_expr x u (run b (EFVar y)).
Proof.
  intros Hneq Hbound Hab Hlc Hlc'.
  rewrite <- Hab at 1.
  rewrite under_abstract by (try congruence; auto using lc_scoped).
  apply subst_self, Hlc'.
Qed.

Local Fixpoint strings_up_to n : list atom :=
  match n with
  | 0 => [EmptyString]
  | S k => EmptyString :: flat_map (fun a =>
      map (String (Ascii.ascii_of_nat a)) (strings_up_to k)) (seq 0 256)
  end.

Local Definition short_names n : aset := list_to_set (strings_up_to n).

Local Lemma short_names_spec n x : String.length x <= n -> x ∈ short_names n.
Proof.
  unfold short_names. rewrite elem_of_list_to_set.
  assert (H : forall (xs : list atom), In x xs -> x ∈ xs).
  { induction xs as [|a xs IH]; cbn; [tauto|].
    intros [->|H]. all: apply elem_of_cons; auto. }
  intro Hle. apply H. clear H. revert x Hle.
  induction n as [|n IH]; intros [|a s] H; try solve [now left].
  - right. apply in_flat_map. exists (Ascii.nat_of_ascii a). split.
    + apply in_seq. pose proof (Ascii.nat_ascii_bounded a). lia.
    + rewrite Ascii.ascii_nat_embedding. apply in_map, IH. cbn in H. lia.
Qed.

Local Lemma large_name L n x : x ∉ L ∪ short_names n -> n < String.length x.
Proof.
  intros H. apply Nat.lt_nge. intro Hle.
  apply H. apply elem_of_union. right. now apply short_names_spec.
Qed.

Local Lemma subst_binder_lc (b : binder) z u L :
  (forall y, y ∉ L -> lc (run b (EFVar y))) ->
  (forall y, y ∉ L -> lc (subst_expr z u (run b (EFVar y)))) ->
  exists M : aset, forall y, y ∉ M -> lc (run (under_atom z b u) (EFVar y)).
Proof.
  intros Hbody Hsubst. destruct (abstract_after_read b) as [n Hn].
  exists (L ∪ {[z]} ∪ short_names (Nat.max n (local_name_bound u))).
  intros y Hy.
  assert (y ∉ L /\ y <> z) as [HyL Hyz] by set_solver.
  pose proof (large_name _ _ _ Hy) as Hlen.
  rewrite (subst_open_fresh b z u y Hyz ltac:(lia) (Hn y ltac:(lia)) (Hbody y HyL) (Hsubst y HyL)).
  now apply Hsubst.
Qed.

Local Lemma subst_preserves_lc e :
  lc e -> forall x u, lc u -> lc (subst_expr x u e).
Proof.
  induction 1; intros z u Hu; unfold_subst;
    try solve [constructor; auto].
  all: try solve [destruct (String.eqb z x); [assumption|constructor]].
  all: repeat match goal with
  | HL : forall y, y ∉ ?L -> lc (run ?b (EFVar y)),
    IH : forall y, y ∉ ?L -> forall z u, lc u ->
          lc (run (abstract_atom z (run ?b (EFVar y))) u)
    |- context [under_atom ?z ?b ?u] =>
      destruct (subst_binder_lc b z u L HL (fun y Hy => IH y Hy z u Hu)) as [? ?];
      clear IH
  end.
  all: solve [econstructor; eauto].
Qed.

Local Lemma lc_open (body : binder) L u :
  (forall y, y ∉ L -> lc (run body (EFVar y))) ->
  lc u -> lc (run body u).
Proof.
  intros Hbody Hu.
  destruct (fresh_abstraction body L 0 EmptyString) as [y [Hy [_ [_ Hab]]]].
  rewrite <- Hab.
  apply (subst_preserves_lc _ (Hbody y Hy) y u Hu).
Qed.

Local Lemma subst_open_cofinite (body : binder) L x u :
  (forall y, y ∉ L -> lc (run body (EFVar y))) ->
  lc u ->
  exists M : aset, forall y, y ∉ M ->
    run (under_atom x body u) (EFVar y) = subst_expr x u (run body (EFVar y)).
Proof.
  intros Hbody Hu. destruct (abstract_after_read body) as [n Hn].
  exists (L ∪ {[x]} ∪ short_names (Nat.max n (local_name_bound u))).
  intros y Hy.
  assert (y ∉ L /\ y <> x) as [HyL Hyx] by set_solver.
  pose proof (large_name _ _ _ Hy) as Hlen.
  apply subst_open_fresh; try lia; eauto using subst_preserves_lc.
  apply Hn. lia.
Qed.

Local Lemma subst_open_cofinite_lc (body : binder) L x u :
  (forall y, y ∉ L -> lc (run body (EFVar y))) ->
  lc u ->
  exists M : aset, forall y, y ∉ M ->
    lc (run (under_atom x body u) (EFVar y)) /\
    run (under_atom x body u) (EFVar y) = subst_expr x u (run body (EFVar y)).
Proof.
  intros Hbody Hu.
  destruct (subst_open_cofinite body L x u Hbody Hu) as [M HM].
  exists (L ∪ M). intros y Hy. specialize (HM y ltac:(set_solver)).
  split; [rewrite HM; apply subst_preserves_lc; auto; apply Hbody; set_solver|exact HM].
Qed.

Local Lemma subst_comp e :
  lc e -> forall x y p q,
  lc p -> lc q -> x <> y ->
  subst_expr y (subst_expr x p q) p = p ->
  subst_expr x p (subst_expr y q e) =
    subst_expr y (subst_expr x p q) (subst_expr x p e).
Proof.
  induction 1; intros z w p q Hp Hq Hneq Hfresh;
    unfold_subst; try solve [reflexivity | f_equal; eauto].
  all: try solve [
    destruct (String.eqb w x) eqn:Ew, (String.eqb z x) eqn:Ez;
      repeat rewrite open_template_EFVar;
      rewrite ?Ez, ?Ew;
      try reflexivity; try exact (eq_sym Hfresh);
      apply String.eqb_eq in Ew; apply String.eqb_eq in Ez; congruence].
  all: f_equal; try solve [eauto using open_template_EGVar].
  all: match goal with
  | HL : forall a, a ∉ ?L -> lc (run ?b (EFVar a)),
    IH : (forall a, a ∉ ?L -> forall _ _ _ _, _)
    |- under_atom ?z ?bl ?p = under_atom ?w ?br ?q' =>
      change bl with (under_atom w b q);
      change br with (under_atom z b p);
      let M1 := fresh in let HM1 := fresh in
      let M2 := fresh in let HM2 := fresh in
      let M3 := fresh in let HM3 := fresh in
      let M4 := fresh in let HM4 := fresh in
      destruct (subst_open_cofinite_lc b L w q HL Hq) as [M1 HM1];
      destruct (subst_open_cofinite_lc b L z p HL Hp) as [M2 HM2];
      destruct (subst_open_cofinite (under_atom w b q) M1 z p
        (fun a Ha => proj1 (HM1 a Ha)) Hp) as [M3 HM3];
      destruct (subst_open_cofinite (under_atom z b p) M2 w q'
        (fun a Ha => proj1 (HM2 a Ha)) ltac:(eapply subst_preserves_lc; eassumption)) as [M4 HM4];
      let n := fresh in let Hn := fresh in
      destruct (body_fresh_eq (under_atom z (under_atom w b q) p)
        (under_atom w (under_atom z b p) q')) as [n Hn];
      let a := fresh "a" in let Ha := fresh in let Hlen := fresh in
      destruct (some_fresh (L ∪ M1 ∪ M2 ∪ M3 ∪ M4) n) as [a [Ha Hlen]];
      apply (Hn a Hlen);
      rewrite (HM3 a ltac:(set_solver)), (HM4 a ltac:(set_solver)),
        (proj2 (HM1 a ltac:(set_solver))), (proj2 (HM2 a ltac:(set_solver)));
      exact (IH a ltac:(set_solver) z w p q Hp Hq Hneq Hfresh)
  end.
Qed.

Local Lemma subst_shadow e :
  lc e -> forall x p q, lc p -> lc q ->
  subst_expr x p (subst_expr x q e) =
    subst_expr x (subst_expr x p q) e.
Proof.
  induction 1; intros z p q Hp Hq; unfold_subst;
    try solve [reflexivity | f_equal; eauto].
  all: try solve [
    destruct (String.eqb z x) eqn:E;
      rewrite ?open_template_EFVar, ?E; reflexivity].
  all: f_equal; try solve [eauto using open_template_EGVar].
  all: match goal with
  | HL : forall a, a ∉ ?L -> lc (run ?b (EFVar a)),
    IH : (forall a, a ∉ ?L -> forall _ _ _, _)
    |- under_atom ?z (under_atom ?z ?b ?q) ?p = under_atom ?z ?b ?q' =>
      let M1 := fresh in let HM1 := fresh in
      let M2 := fresh in let HM2 := fresh in
      let M3 := fresh in let HM3 := fresh in
      destruct (subst_open_cofinite_lc b L z q HL Hq) as [M1 HM1];
      destruct (subst_open_cofinite (under_atom z b q) M1 z p
        (fun a Ha => proj1 (HM1 a Ha)) Hp) as [M2 HM2];
      destruct (subst_open_cofinite b L z q' HL
        ltac:(eapply subst_preserves_lc; eassumption)) as [M3 HM3];
      let n := fresh in let Hn := fresh in
      destruct (body_fresh_eq (under_atom z (under_atom z b q) p)
        (under_atom z b q')) as [n Hn];
      let a := fresh "a" in let Ha := fresh in let Hlen := fresh in
      destruct (some_fresh (L ∪ M1 ∪ M2 ∪ M3) n) as [a [Ha Hlen]];
      apply (Hn a Hlen);
      rewrite (HM2 a ltac:(set_solver)), (HM3 a ltac:(set_solver)),
        (proj2 (HM1 a ltac:(set_solver)));
      exact (IH a ltac:(set_solver) z p q Hp Hq)
  end.
Qed.

Local Lemma abstract_large_names e x y :
  local_name_bound e < String.length x ->
  local_name_bound e < String.length y ->
  abstract_atom x e = abstract_atom y e.
Proof.
  intros Hx Hy.
  destruct (some_fresh (({[x]} : aset) ∪ {[y]}) 0) as [z [Hz _]].
  assert (x <> z /\ y <> z) as [Hxz Hyz] by set_solver.
  assert (E : abstract_atom x (EFVar z) = abstract_atom y (EFVar z)).
  { rewrite <- (bind_run (abstract_atom x (EFVar z))),
      <- (bind_run (abstract_atom y (EFVar z))).
    apply bind_ext. intro u. rewrite !open_template_EFVar.
    now rewrite (proj2 (String.eqb_neq _ _) Hxz), (proj2 (String.eqb_neq _ _) Hyz). }
  apply (f_equal (fun body => under_atom z body e)) in E.
  assert (Hs : scoped 0 (EFVar z)) by (apply lc_scoped, LCFVar).
  rewrite !under_abstract in E by congruence.
  now rewrite !open_template_EFVar, String.eqb_refl in E.
Qed.

Local Lemma subst_large_name e x u :
  lc e -> lc u -> local_name_bound e < String.length x ->
  subst_expr x u e = e.
Proof.
  intros He Hu Hx.
  destruct (some_fresh ({[x]} : aset) (local_name_bound e)) as [y [Hy Hlen]].
  assert (Hxy : x <> y) by set_solver.
  assert (Hprobe : subst_expr x (EFVar y) e = e).
  { unfold subst_expr. rewrite (abstract_large_names _ _ _ Hx Hlen).
    now apply subst_self. }
  pose proof (subst_shadow _ He x u (EFVar y) Hu (LCFVar y)) as H.
  rewrite Hprobe in H.
  assert (Hvar : subst_expr x u (EFVar y) = EFVar y).
  { unfold subst_expr. now rewrite open_template_EFVar, (proj2 (String.eqb_neq _ _) Hxy). }
  now rewrite Hvar, Hprobe in H.
Qed.

Local Lemma subst_open (body : binder) L x u v :
  (forall y, y ∉ L -> lc (run body (EFVar y))) ->
  lc u -> lc v ->
  subst_expr x u (run body v) =
    run (under_atom x body u) (subst_expr x u v).
Proof.
  intros Hbody Hu Hv.
  destruct (fresh_abstraction body L (local_name_bound u) x)
    as [y [Hy [Hlen [Hyx Hab]]]].
  assert (Hlc : lc (run body (EFVar y))) by auto.
  assert (Hfresh : subst_expr y (subst_expr x u v) u = u)
    by (apply subst_large_name; auto using subst_preserves_lc).
  pose proof (subst_comp _ Hlc x y u v Hu Hv ltac:(congruence) Hfresh) as E.
  assert (Hopen : subst_expr y v (run body (EFVar y)) = run body v).
  { unfold subst_expr. now rewrite Hab. }
  rewrite Hopen in E.
  assert (Hunder : under_atom x body u =
    abstract_atom y (subst_expr x u (run body (EFVar y)))).
  { rewrite <- Hab at 1.
    rewrite under_abstract by (try congruence; auto using lc_scoped).
    reflexivity. }
  now rewrite Hunder.
Qed.

Local Lemma subst_open_syntax (body : binder) L x u v :
  (forall y, y ∉ L -> lc (run body (EFVar y))) ->
  lc u -> lc v ->
  run (abstract_atom x (run body v)) u =
    run (under_atom x body u) (run (abstract_atom x v) u).
Proof. exact (subst_open body L x u v). Qed.

Local Lemma otval_lc e : otval e -> lc e.
Proof. induction 1; constructor; assumption. Qed.

Local Lemma oval_lc e : oval e -> lc e.
Proof. induction 1; constructor; assumption. Qed.

Local Lemma step_is_parallel Σ e e' :
  step Σ e e' -> lc e -> pared Σ e e'.
Proof.
  induction 1; intro Hlc.
  - inversion Hlc; clear_expr_equalities.
    match goal with H : lc (EAbs _ _ _) |- _ => inversion H; clear_expr_equalities end.
    eapply RApp; eauto using RRefl.
  - inversion Hlc; clear_expr_equalities. eapply RLet; eauto using RRefl.
  - inversion Hlc; clear_expr_equalities. now apply RIf; apply RRefl.
  - inversion Hlc; clear_expr_equalities.
    match goal with H : lc (EInj _ _ _ _) |- _ => inversion H; clear_expr_equalities end.
    eapply RCase; eauto using RRefl.
  - inversion Hlc; clear_expr_equalities.
    match goal with H : lc (EPair _ _) |- _ => inversion H; clear_expr_equalities end.
    now apply RProj; apply RRefl.
  - inversion Hlc; clear_expr_equalities.
    match goal with H : lc (EFold _ _) |- _ => inversion H; clear_expr_equalities end.
    now apply RFold; apply RRefl.
  - eapply RFun; eassumption.
  - inversion Hlc; clear_expr_equalities. eapply ROADT; eauto using RRefl.
  - apply RSec.
  - now apply ROInj.
  - inversion Hlc; clear_expr_equalities. now apply RMux; apply RRefl.
  - inversion Hlc; clear_expr_equalities. eapply ROCase; eauto using RRefl.
  - inversion Hlc; clear_expr_equalities.
    match goal with H : lc (EIte _ _ _ _) |- _ => inversion H; clear_expr_equalities end.
    now apply RTapeOIf; apply RRefl.
  - inversion Hlc; clear_expr_equalities.
    match goal with H : lc (EPair _ _) |- _ => inversion H; clear_expr_equalities end.
    now apply RTapePair; auto using RRefl.
  - apply RTapeUnitV.
  - apply RTapeBoxedLit.
  - now apply RTapeBoxedInj.
  - destruct H; cbn in Hlc |- *;
      inversion Hlc; clear_expr_equalities;
      match goal with H : lc (EIte true (EBoxedLit _) _ _) |- _ =>
        inversion H; clear_expr_equalities
      end;
      eauto using ROIfApp, ROIfSec, ROIfIf, ROIfProj, ROIfCase, ROIfUnfold, RRefl.
    all: first [now apply ROIfIf; apply RRefl | eapply ROIfCase; solve [now apply RRefl | intros; apply RRefl; eauto]].
  - destruct H; cbn in Hlc |- *; inversion Hlc; clear_expr_equalities;
      eauto using RCgrProd, RCgrSum, RCgrApp, RCgrLet, RCgrSec, RCgrIf,
        RCgrPair, RCgrProj, RCgrInj, RCgrCase, RCgrFold, RCgrUnfold,
        RCgrTape, RCgrMux, RRefl.
    all: eapply RCgrCase; solve [auto | intros; apply RRefl; eauto].
Qed.

Local Definition can_step (Σ : gctx) (e : expr) := exists e', step Σ e e'.

Local Lemma context_can_step Σ C e :
  ectx C -> can_step Σ e -> can_step Σ (C e).
Proof. intros HC [e' H]. exists (C e'). now apply SCtx. Qed.

Local Definition conditional_value e :=
  exists b v1 v2, e = EIte true (EBoxedLit b) v1 v2 /\ wval v1 /\ wval v2.

Local Lemma conditional_can_step Σ C e :
  lectx C -> conditional_value e -> can_step Σ (C e).
Proof.
  intros HC (b & v1 & v2 & -> & H1 & H2).
  eexists. now apply SOIf.
Qed.

Local Lemma tape_can_step Σ e : woval e -> can_step Σ (ETape e).
Proof.
  destruct 1; eexists; first
    [apply STapeUnitV | apply STapeBoxedLit | now apply STapePair
    | now apply STapeBoxedInj | now apply STapeOIf].
Qed.

(* The canonical forms used by the evaluation contexts. *)
Inductive input_type (Σ : gctx) : expr -> Prop :=
| ITBool l : input_type Σ (EBool l)
| ITPi l A B : input_type Σ (EPi l A B)
| ITProd A B : input_type Σ (EProd A B)
| ITSum l A B : input_type Σ (ESum l A B)
| ITADT X T : Σ !! X = Some (DADT T) -> input_type Σ (EGVar X).

Inductive input_value : expr -> expr -> Prop :=
| IVBool b : input_value (EBool false) (ELit b)
| IVBoxedBool b : input_value (EBool true) (EBoxedLit b)
| IVPi l A B l' A' body : input_value (EPi l A B) (EAbs l' A' body)
| IVProd A B v1 v2 : wval v1 -> wval v2 -> input_value (EProd A B) (EPair v1 v2)
| IVSum A B b T v : wval v -> input_value (ESum false A B) (EInj false b T v)
| IVBoxedSum A B b A' B' v :
    otval A' -> otval B' -> oval v ->
    input_value (ESum true A B) (EBoxedInj b (ESum true A' B') v)
| IVADT X X' v : wval v -> input_value (EGVar X) (EFold X' v).

Local Lemma conditional_value_is_leaky e Σ Γ T :
  typing Σ Γ e false T -> conditional_value e -> False.
Proof.
  intros HT (b & v1 & v2 & -> & Hv1 & Hv2).
  pose proof (safe_weak_is_value _ _ _ _ HT (WIf b v1 v2 Hv1 Hv2)) as H.
  inversion H; clear_expr_equalities.
Qed.

Local Definition input_canonical (Σ : gctx) :=
  forall e l T, typing Σ ∅ e l T -> wval e -> input_type Σ T ->
    input_value T e \/ conditional_value e.

Local Definition oblivious_canonical (Σ : gctx) :=
  forall e l T, typing Σ ∅ e l T -> kinding Σ ∅ T KObliv -> wval e -> woval e.

Local Definition conversion_chain Σ : relation expr :=
  rtc (fun e e' => pared Σ e e' \/ pared Σ e' e).

Local Lemma conversion_is_chain Σ T U :
  pared_equiv Σ T U -> conversion_chain Σ T U.
Proof.
  unfold conversion_chain. induction 1; [reflexivity| |].
  - eapply rtc_l; [left; eassumption|eassumption].
  - eapply rtc_r; [eassumption|right; eassumption].
Qed.

Inductive type_head_code :=
| HeadUnit
| HeadBool (l : bool)
| HeadPi (l : bool)
| HeadProduct
| HeadSum (l : bool)
| HeadADT (X : atom).

Local Definition type_head_of (T : expr) : option type_head_code :=
  match view T with
  | v_EUnitT => Some HeadUnit
  | v_EBool l => Some (HeadBool l)
  | v_EPi l _ _ => Some (HeadPi l)
  | v_EProd _ _ => Some HeadProduct
  | v_ESum l _ _ => Some (HeadSum l)
  | v_EGVar X => Some (HeadADT X)
  | _ => None
  end.

Local Definition rigid_head (Σ : gctx) T h :=
  type_head_of T = Some h /\
  match h with HeadADT X => exists U, Σ !! X = Some (DADT U) | _ => True end.

Local Lemma parallel_preserves_head Σ T U h :
  rigid_head Σ T h -> pared Σ T U -> rigid_head Σ U h.
Proof.
  unfold rigid_head, type_head_of.
  intros [Hhead Hdef] HR. destruct HR; simplify_views;
    simpl in Hhead |- *; try discriminate; try (split; assumption).
  inversion Hhead; subst. destruct Hdef as [u Hu]. congruence.
Qed.

Local Lemma rtc_preserves_head Σ T U h :
  rigid_head Σ T h -> rtc (pared Σ) T U -> rigid_head Σ U h.
Proof.
  intros H. revert U. apply (rtc_ind_r (fun U => rigid_head Σ U h) T).
  - exact H.
  - intros y z _ HR Hy. eapply parallel_preserves_head; eassumption.
Qed.

Local Definition conversion_has_common_reduct Σ :=
  forall T U, conversion_chain Σ T U ->
    exists A, rtc (pared Σ) T A /\ rtc (pared Σ) U A.

Local Lemma rigid_conversion_agrees Σ :
  conversion_has_common_reduct Σ ->
  forall T U h k, rigid_head Σ T h -> rigid_head Σ U k ->
  conversion_chain Σ T U -> h = k.
Proof.
  intros Hjoin T U h k HT HU H.
  destruct (Hjoin _ _ H) as (A & H1 & H2).
  destruct (rtc_preserves_head _ _ _ _ HT H1) as [E1 _].
  destruct (rtc_preserves_head _ _ _ _ HU H2) as [E2 _].
  congruence.
Qed.

Local Lemma input_type_is_rigid Σ T :
  input_type Σ T -> exists h, rigid_head Σ T h.
Proof.
  destruct 1; unfold rigid_head, type_head_of; simplify_views; eexists.
  all: split; [reflexivity|]; simpl; eauto.
Qed.

Local Lemma input_value_has_type Σ Head T e :
  input_value T e -> type_head_of T = Some Head ->
  forall T', type_head_of T' = Some Head -> input_type Σ T' ->
    input_value T' e.
Proof.
  intros Hv Hh T' Hh' Ht.
  destruct Hv, Ht; unfold type_head_of in *; simplify_views;
    simpl in *; try congruence;
    try solve [injection Hh as <-; inversion Hh'; subst; now constructor].
Qed.

Local Lemma weak_value_origin Σ Γ e l T :
  typing Σ Γ e l T -> wval e ->
  conditional_value e \/
  exists U h, rigid_head Σ U h /\ conversion_chain Σ U T /\
    ((U = EUnitT /\ e = EUnitV) \/ input_value U e).
Proof.
  induction 1; intro Hv;
    try solve [inversion Hv; clear_expr_equalities].
  - right. exists EUnitT, HeadUnit. split.
    + unfold rigid_head, type_head_of. rewrite view_EUnitT. now split.
    + split; [reflexivity|auto].
  - right. exists (EBool false), (HeadBool false). split.
    + unfold rigid_head, type_head_of. rewrite view_EBool. now split.
    + split; [reflexivity|right; constructor].
  - right. eexists _, _. split.
    + unfold rigid_head, type_head_of. rewrite view_EPi. now split.
    + split; [reflexivity|right; constructor].
  - inversion Hv; clear_expr_equalities. right. exists (EProd τ1 τ2), HeadProduct.
    split.
    + unfold rigid_head, type_head_of. rewrite view_EProd. now split.
    + split; [reflexivity|right; now constructor].
  - inversion Hv; clear_expr_equalities. right. exists (ESum false τ1 τ2), (HeadSum false).
    split.
    + unfold rigid_head, type_head_of. rewrite view_ESum. now split.
    + split; [reflexivity|right; now constructor].
  - inversion Hv; clear_expr_equalities. right. exists (EGVar X), (HeadADT X).
    split.
    + unfold rigid_head, type_head_of. rewrite view_EGVar. split; eauto.
    + split; [reflexivity|right; now constructor].
  - inversion Hv; clear_expr_equalities. left. do 3 eexists. auto.
  - right. exists (EBool true), (HeadBool true). split.
    + unfold rigid_head, type_head_of. rewrite view_EBool. now split.
    + split; [reflexivity|right; constructor].
  - inversion H; clear_expr_equalities.
    match goal with
    | H : ovalty ?p (if ?tag then ?A else ?B),
      H2 : otval (if ?tag then ?B else ?A) |- _ =>
        destruct (typed_oblivious_value _ _ H) as [Hoval HT];
        right; exists (ESum true A B), (HeadSum true);
        split; [unfold rigid_head, type_head_of; rewrite view_ESum; now split|];
        split; [reflexivity|right; constructor; try assumption; destruct tag; assumption]
    end.
  - destruct (IHtyping Hv) as [Hcond|(U & h & Hrigid & Hconv & Hform)].
    + now left.
    + right. exists U, h. split; [exact Hrigid|]. split; [|exact Hform].
      etransitivity; [exact Hconv|now apply conversion_is_chain].
Qed.

Local Lemma input_canonical_from_joinability Σ :
  conversion_has_common_reduct Σ -> input_canonical Σ.
Proof.
  intros Hjoin e l T HT Hv Hinput.
  destruct (weak_value_origin _ _ _ _ _ HT Hv) as [Hcond|(U & h & HU & Hconv & Hform)].
  - now right.
  - left.
    destruct (input_type_is_rigid _ _ Hinput) as [k Hk].
    assert (h = k) by (eapply rigid_conversion_agrees; eassumption). subst k.
    destruct Hform as [[-> ->]|Hform].
    + destruct Hinput; unfold rigid_head, type_head_of in *;
        simplify_views; destruct HU as [HU _]; destruct Hk as [Hk _]; congruence.
    + eapply input_value_has_type; try eassumption; [apply HU|apply Hk].
Qed.

Local Lemma parallel_from_product Σ A B T :
  pared Σ (EProd A B) T ->
  exists A' B', T = EProd A' B' /\ pared Σ A A' /\ pared Σ B B'.
Proof.
  intro HR. inversion HR; clear_expr_equalities; try solve [do 2 eexists; repeat split; eassumption].
  match goal with H : lc (EProd A B) |- _ =>
    inversion H; clear_expr_equalities; do 2 eexists; repeat split; now apply RRefl
  end.
Qed.

Local Lemma rtc_from_product Σ A B T :
  rtc (pared Σ) (EProd A B) T ->
  exists A' B', T = EProd A' B' /\ rtc (pared Σ) A A' /\ rtc (pared Σ) B B'.
Proof.
  revert T. apply (rtc_ind_r (fun T =>
    exists A' B', T = EProd A' B' /\ rtc (pared Σ) A A' /\ rtc (pared Σ) B B')).
  - exists A, B. repeat split; reflexivity.
  - intros Y Z _ HR (C & D & -> & HC & HD).
    destruct (parallel_from_product _ _ _ _ HR) as (C' & D' & -> & H1 & H2).
    exists C', D'. repeat split; eapply rtc_r; eassumption.
Qed.

Local Lemma parallel_from_sum Σ l A B T :
  pared Σ (ESum l A B) T ->
  exists A' B', T = ESum l A' B' /\ pared Σ A A' /\ pared Σ B B'.
Proof.
  intro H. inversion H; clear_expr_equalities.
  - do 2 eexists. repeat split; eassumption.
  - match goal with HL : lc (ESum _ _ _) |- _ =>
      inversion HL; clear_expr_equalities
    end.
    do 2 eexists. repeat split; now apply RRefl.
Qed.

Local Lemma rtc_from_sum Σ l A B T :
  rtc (pared Σ) (ESum l A B) T ->
  exists A' B', T = ESum l A' B' /\ rtc (pared Σ) A A' /\ rtc (pared Σ) B B'.
Proof.
  revert T. apply (rtc_ind_r (fun T =>
    exists A' B', T = ESum l A' B' /\ rtc (pared Σ) A A' /\ rtc (pared Σ) B B')).
  - exists A, B. repeat split; reflexivity.
  - intros Y Z _ HR (C & D & -> & HC & HD).
    destruct (parallel_from_sum _ _ _ _ _ HR) as (C' & D' & -> & H1 & H2).
    exists C', D'. repeat split; eapply rtc_r; eassumption.
Qed.

Local Lemma parallel_from_pi Σ l A B T :
  pared Σ (EPi l A B) T ->
  exists A' B' (L : aset), T = EPi l A' B' /\ pared Σ A A' /\
    (forall x, x ∉ L -> pared Σ (run B (EFVar x)) (run B' (EFVar x))).
Proof.
  intro H. inversion H; clear_expr_equalities.
  - do 3 eexists. repeat split; eassumption.
  - match goal with HL : lc (EPi _ _ _) |- _ =>
      inversion HL; clear_expr_equalities
    end.
    do 3 eexists. repeat split; eauto using RRefl.
Qed.

Local Lemma rtc_from_pi Σ l A B T :
  rtc (pared Σ) (EPi l A B) T ->
  exists A' B' (L : aset), T = EPi l A' B' /\ rtc (pared Σ) A A' /\
    (forall x, x ∉ L -> rtc (pared Σ) (run B (EFVar x)) (run B' (EFVar x))).
Proof.
  revert T. apply (rtc_ind_r (fun T =>
    exists A' B' (L : aset), T = EPi l A' B' /\ rtc (pared Σ) A A' /\
      (forall x, x ∉ L -> rtc (pared Σ) (run B (EFVar x)) (run B' (EFVar x))))).
  - exists A, B, ∅. repeat split; reflexivity.
  - intros Y Z _ HR (C & D & L & -> & HC & HD).
    destruct (parallel_from_pi _ _ _ _ _ HR) as (C' & D' & L' & -> & H1 & H2).
    exists C', D', (L ∪ L'). repeat split.
    + eapply rtc_r; eassumption.
    + intros x Hx. eapply rtc_r; [apply HD | apply H2]; set_solver.
Qed.

Local Lemma joinable_is_conversion Σ A B C :
  rtc (pared Σ) A C -> rtc (pared Σ) B C -> pared_equiv Σ A B.
Proof.
  intros H1 H2. induction H1.
  - induction H2; eauto using QRRefl, QRRedR.
  - eauto using QRRedL.
Qed.

Local Lemma convert_sum_components Σ :
  conversion_has_common_reduct Σ -> forall l A B l' A' B',
  pared_equiv Σ (ESum l A B) (ESum l' A' B') ->
  l = l' /\ pared_equiv Σ A A' /\ pared_equiv Σ B B'.
Proof.
  intros Hjoin l A B l' A' B' HC.
  destruct (Hjoin _ _ (conversion_is_chain _ _ _ HC)) as (T & H1 & H2).
  destruct (rtc_from_sum _ _ _ _ _ H1) as (C & D & E1 & H3 & H4).
  destruct (rtc_from_sum _ _ _ _ _ H2) as (C' & D' & E2 & H5 & H6).
  subst T. clear_expr_equalities. repeat split; eauto using joinable_is_conversion.
Qed.

Local Lemma convert_pi_components Σ :
  conversion_has_common_reduct Σ -> forall l A B l' A' B',
  pared_equiv Σ (EPi l A B) (EPi l' A' B') ->
  l = l' /\ pared_equiv Σ A A' /\
  exists L : aset, forall x, x ∉ L -> pared_equiv Σ (run B (EFVar x)) (run B' (EFVar x)).
Proof.
  intros Hjoin l A B l' A' B' HC.
  destruct (Hjoin _ _ (conversion_is_chain _ _ _ HC)) as (T & H1 & H2).
  destruct (rtc_from_pi _ _ _ _ _ H1) as (C & D & L & E1 & H3 & H4).
  destruct (rtc_from_pi _ _ _ _ _ H2) as (C' & D' & L' & E2 & H5 & H6).
  subst T. clear_expr_equalities. repeat split.
  - eapply joinable_is_conversion; eassumption.
  - exists (L ∪ L'). intros x Hx.
    eapply joinable_is_conversion; [apply H4 | apply H6]; set_solver.
Qed.

Local Lemma rtc_is_conversion_chain Σ A B :
  rtc (pared Σ) A B -> conversion_chain Σ A B.
Proof.
  unfold conversion_chain. induction 1.
  - reflexivity.
  - eapply rtc_l; [left; eassumption|assumption].
Qed.

Local Lemma kinding_otval Σ Γ T : otval T -> kinding Σ Γ T KObliv.
Proof.
  induction 1.
  - eapply KSub; [apply KUnit|reflexivity].
  - exact (KBool Σ Γ true).
  - now apply KProd.
  - now apply KOSum.
Qed.

Local Lemma oblivious_weak_is_oval e :
  woval e -> val e -> oval e.
Proof.
  induction 1; intro Hv; try solve [constructor; assumption].
  - inversion Hv; clear_expr_equalities. constructor; auto.
  - inversion Hv; clear_expr_equalities.
Qed.

Local Lemma oblivious_injection_input Σ e T :
  oblivious_canonical Σ ->
  typing Σ ∅ e false T -> otval T -> wval e -> oval e.
Proof.
  intros Hcanon HT Ho Hv.
  apply oblivious_weak_is_oval.
  - eapply Hcanon; eauto using kinding_otval.
  - eapply safe_weak_is_value; eassumption.
Qed.

Local Ltac use_progress :=
  repeat match goal with
  | IH : ∅ = ∅ -> _ \/ _ |- _ => specialize (IH eq_refl)
  | IH : ∅ = ∅ -> forall _ : _, _ |- _ => specialize (IH eq_refl)
  | IH : ∅ = ∅ -> _ -> _ \/ _ |- _ => specialize (IH eq_refl)
  end.

Local Ltac step_in C :=
  right; eapply (context_can_step _ C); [constructor; eassumption || idtac|eassumption].

Local Ltac distribute_in C :=
  right; eapply (conditional_can_step _ C); [constructor; eassumption || idtac|eassumption].

Local Ltac invert_input H :=
  inversion H; clear_expr_equalities.

Scheme typing_progress_ind := Induction for typing Sort Prop
  with kinding_progress_ind := Induction for kinding Sort Prop.
Combined Scheme typing_kinding_progress_ind
  from typing_progress_ind, kinding_progress_ind.

Local Lemma typing_kinding_lc Σ :
  (forall Γ e l T, typing Σ Γ e l T -> lc e) /\
  (forall Γ T k, kinding Σ Γ T k -> lc T).
Proof.
  apply typing_kinding_progress_ind; intros;
    try solve [assumption | constructor; eauto using LCGVar | econstructor; eauto using LCGVar |
      econstructor; eauto using typed_oblivious_value, oval_lc, otval_lc].
  apply oval_lc. exact (proj1 (typed_oblivious_value _ _ o)).
Qed.

Local Lemma under_fresh (body : binder) L x u :
  (forall y, y ∉ L -> lc (run body (EFVar y))) ->
  lc u ->
  (forall y, y ∉ L -> subst_expr x u (run body (EFVar y)) = run body (EFVar y)) ->
  under_atom x body u = body.
Proof.
  intros Hbody Hu Hfixed.
  destruct (subst_open_cofinite body L x u Hbody Hu) as [M HM].
  destruct (body_fresh_eq (under_atom x body u) body) as [n Hn].
  destruct (some_fresh (L ∪ M) n) as [y [Hy Hlen]].
  apply (Hn y Hlen).
  rewrite HM, Hfixed; set_solver.
Qed.

Local Lemma typing_kinding_support Σ :
  (forall Γ e l T, typing Σ Γ e l T ->
    forall x u, Γ !! x = None -> lc u -> subst_expr x u e = e) /\
  (forall Γ T k, kinding Σ Γ T k ->
    forall x u, Γ !! x = None -> lc u -> subst_expr x u T = T).
Proof.
  apply typing_kinding_progress_ind; intros;
    unfold_subst; try solve [reflexivity | f_equal; eauto].
  all: try solve [assert (Hne : x0 <> x) by (intro E; subst x0; change (Γ !! x = Some ((l, τ) : lexpr)) in e; rewrite e in H0; discriminate);
    now rewrite (proj2 (String.eqb_neq _ _) Hne)].
  all: f_equal; try solve [eauto using open_template_EGVar].
  all: match goal with
  | IH : (forall y, y ∉ ?L -> forall z u, _ -> lc u ->
          run (abstract_atom z (run ?body (EFVar y))) u = _),
    HT : (forall y, y ∉ ?L -> _),
    Hnone : ?Γ !! ?z = None, Hu : lc ?u
    |- under_atom ?z ?body ?u = ?body =>
      let M := constr:(L ∪ {[z]}) in
      let a := fresh "a" in let Ha := fresh "Ha" in
      apply (under_fresh body M z u);
      [ intros a Ha;
        first [eapply (proj1 (typing_kinding_lc Σ)); apply HT; set_solver
              |eapply (proj2 (typing_kinding_lc Σ)); apply HT; set_solver]
      | exact Hu
      | intros a Ha;
        apply IH; [set_solver | rewrite lookup_insert_ne by set_solver; exact Hnone | exact Hu] ]
  end.
Qed.

Local Definition context_included (Γ Δ : tctx) :=
  forall x d, Γ !! x = Some d -> Δ !! x = Some d.

Local Lemma context_insert_included Γ Δ x d :
  context_included Γ Δ -> context_included (<[x:=d]> Γ) (<[x:=d]> Δ).
Proof.
  intros H y d' Hy.
  destruct (decide (x = y)) as [->|Hne].
  - now rewrite !lookup_insert_eq in Hy |- *.
  - rewrite !lookup_insert_ne in Hy |- * by exact Hne. now apply H.
Qed.

Local Lemma typing_kinding_weaken Σ :
  (forall Γ e l T, typing Σ Γ e l T ->
    forall Δ, context_included Γ Δ -> typing Σ Δ e l T) /\
  (forall Γ T k, kinding Σ Γ T k ->
    forall Δ, context_included Γ Δ -> kinding Σ Δ T k).
Proof.
  apply typing_kinding_progress_ind; intros;
    eauto 6 using TFVar, TUnit, TLit, TFun, TAbs, TLet, TApp, TPair, TProj,
    TInj, TIf, TIfNoDep, TCase, TCaseNoDep, TFold, TUnfold, TSec, TMux,
    TOInj, TOIf, TOCase, TTape, TBoxedLit, TBoxedInj, TConv,
    KADT, KUnit, KBool, KPi, KProd, KSum, KOSum, KOADT, KIf, KCase, KLet,
    KSub, context_insert_included.
  all: first [eapply TCase | eapply TCaseNoDep | eapply TOCase | eapply KCase];
    eauto 7 using context_insert_included.
Qed.

Local Lemma parallel_source_lc Σ e e' : pared Σ e e' -> lc e.
Proof.
  induction 1; try solve [assumption | constructor; eauto using otval_lc, oval_lc
    | econstructor; eauto using otval_lc, oval_lc, LCGVar, LCLit, LCBoxedLit, LCUnitV,
        LCApp, LCAbs, LCInj, LCIte, LCBoxedInj, LCFold, LCPair ].
  eapply LCCase; [eassumption | eassumption |].
  apply LCBoxedInj; [apply OVOSum | exact H].
  - exact (proj2 (typed_oblivious_value _ _ H0)).
  - exact (proj2 (typed_oblivious_value _ _ H1)).
Qed.

Local Lemma typed_gctx_bodies_lc Σ :
  gctx_typing Σ ->
  (forall x T e, Σ !! x = Some (DFun T e) -> lc e) /\
  (forall X T body u, Σ !! X = Some (DOADT T body) -> lc u -> lc (run body u)).
Proof.
  intro HΣ. destruct (typing_kinding_lc Σ) as [Htype Hkind].
  split.
  - intros x [l T] e H. pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    inversion HD. eapply Htype; eassumption.
  - intros X T body u H Hu.
    pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    inversion HD.
    eapply lc_open; [|exact Hu]. intros. eapply Hkind; eauto.
Qed.

Local Lemma result_type_lc Σ :
  gctx_typing Σ -> forall Γ e l T, typing Σ Γ e l T -> lc T.
Proof.
  intro HΣ.
  pose proof (proj1 (typing_kinding_lc Σ)) as HT.
  pose proof (proj2 (typing_kinding_lc Σ)) as HK.
  induction 1; try solve [assumption | constructor; assumption | eapply HK; eassumption].
  - pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as D.
    inversion D. eapply HK; eassumption.
  - eapply LCPi; eauto.
  - eapply lc_open; [eassumption|]. eapply HT; eassumption.
  - match goal with H : lc (EPi _ _ _) |- _ =>
      inversion H; clear_expr_equalities
    end.
    eapply lc_open; [eassumption|]. eapply HT; eassumption.
  - match goal with H : lc (EProd _ _) |- _ =>
      inversion H; clear_expr_equalities
    end.
    destruct b; assumption.
  - pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as D.
    inversion D. eapply HK; eassumption.
  - apply otval_lc. exact (proj2 (typed_oblivious_value _ _ H)).
Qed.

Local Lemma parallel_preserves_lc Σ :
  gctx_typing Σ -> forall e e', pared Σ e e' -> lc e'.
Proof.
  intro HΣ. destruct (typed_gctx_bodies_lc _ HΣ) as [Hfun Hoadt].
  induction 1; try solve [assumption | eapply Hfun; eassumption | eapply Hoadt; eassumption | econstructor; eauto using LCLit, LCBoxedLit].
  - eapply lc_open; eassumption.
  - eapply lc_open; eassumption.
  - destruct b; assumption.
  - destruct b; assumption.
  - destruct b; eapply lc_open; eassumption.
  - destruct b; assumption.
  - destruct b; assumption.
  - destruct (typed_oblivious_value _ _ H0) as [Hv1 _].
    destruct (typed_oblivious_value _ _ H1) as [Hv2 _].
    apply LCIte; [constructor| |];
      destruct b; eapply lc_open; eauto using oval_lc.
  - eapply LCIte; [constructor | now apply LCApp | now apply LCApp].
  - eapply LCIte; [constructor | now apply LCSec | now apply LCSec].
  - eapply LCIte; [constructor | now apply LCIte | now apply LCIte].
  - eapply LCIte; [constructor | now apply LCProj | now apply LCProj].
  - eapply LCIte; [constructor | eapply LCCase; eauto | eapply LCCase; eauto].
  - eapply LCIte; [constructor | now apply LCUnfold | now apply LCUnfold].
  - eapply LCMux; [constructor | now apply LCTape | now apply LCTape].
  - apply LCPair; now apply LCTape.
Qed.

Local Lemma otval_subst e :
  otval e -> forall x u, subst_expr x u e = e.
Proof. induction 1; intros; unfold_subst; f_equal; auto. Qed.

Local Lemma oval_subst e :
  oval e -> forall x u, subst_expr x u e = e.
Proof. induction 1; intros; unfold_subst; f_equal; auto. Qed.

Local Lemma subst_woval e :
  woval e -> forall x u, woval (subst_expr x u e).
Proof. induction 1; intros; unfold_subst; constructor; auto. Qed.

Local Lemma parallel_under_atom Σ (a c : binder) L x u w :
  lc u -> lc w ->
  (forall y, y ∉ L -> lc (run a (EFVar y))) ->
  (forall y, y ∉ L -> lc (run c (EFVar y))) ->
  (forall y, y ∉ L -> pared Σ (subst_expr x u (run a (EFVar y)))
                                (subst_expr x w (run c (EFVar y)))) ->
  exists M : aset, forall y, y ∉ M ->
    pared Σ (run (under_atom x a u) (EFVar y)) (run (under_atom x c w) (EFVar y)).
Proof.
  intros Hu Hw Ha Hc Hred.
  destruct (subst_open_cofinite a L x u Ha Hu) as [A HA].
  destruct (subst_open_cofinite c L x w Hc Hw) as [C HC].
  exists (L ∪ A ∪ C).
  intros y Hy. rewrite HA, HC; set_solver.
Qed.

Local Lemma parallel_refl_subst Σ e :
  lc e -> forall x u w, lc u -> lc w -> pared Σ u w ->
  pared Σ (subst_expr x u e) (subst_expr x w e).
Proof.
  induction 1; intros z u w Hu Hw Huw; unfold_subst;
    try solve [apply RRefl; constructor; assumption |
      apply RRefl; constructor |
      eauto using RRefl, LCFVar, LCGVar, RCgrApp, RCgrSec, RCgrIf, RCgrProd,
        RCgrPair, RCgrProj, RCgrSum, RCgrInj, RCgrFold, RCgrUnfold, RCgrTape, RCgrMux].
  all: try solve [destruct (String.eqb z x); auto using RRefl, LCFVar].
  all: repeat match goal with
  | HL : (forall y, y ∉ ?L -> lc (run ?a (EFVar y))),
    IH : (forall y, y ∉ ?L -> forall z u w, lc u -> lc w -> pared ?Σ u w ->
        pared ?Σ (run (abstract_atom z (run ?a (EFVar y))) u) _)
    |- context [under_atom ?z ?a ?u] =>
    destruct (parallel_under_atom Σ a a L z u w Hu Hw HL HL
      (fun y Hy => IH y Hy z u w Hu Hw Huw)) as [? ?]; clear IH
  end.
  all: solve [eauto using RCgrPi, RCgrAbs, RCgrLet, RCgrCase].
Qed.

Local Lemma parallel_subst Σ :
  gctx_typing Σ ->
  forall e e', pared Σ e e' ->
  forall x u u', pared Σ u u' ->
  pared Σ (subst_expr x u e) (subst_expr x u' e').
Proof.
  intros HΣ e e' H.
  pose proof (parallel_preserves_lc Σ HΣ) as Htarget.
  destruct (typing_kinding_support Σ) as [Hsupport Hksupport].
  destruct (typing_kinding_lc Σ) as [Hlc Hklc].
  induction H; intros z u u' Hu;
    pose proof (parallel_source_lc _ _ _ Hu) as Hlu;
    pose proof (Htarget _ _ Hu) as Hlu';
    try solve [apply parallel_refl_subst; assumption];
    repeat progress unfold_subst.
  all: repeat match goal with
  | HR : (forall y, y ∉ ?L -> pared ?Σ (run ?a (EFVar y)) (run ?a' (EFVar y))),
    IH : (forall y, y ∉ ?L -> forall z u w, pared ?Σ u w ->
      pared ?Σ (run (abstract_atom z (run ?a (EFVar y))) u)
                (run (abstract_atom z (run ?a' (EFVar y))) w))
    |- context [under_atom ?z ?a ?u] =>
    let HL := fresh in let HR' := fresh in
    assert (HL : forall y, y ∉ L -> lc (run a (EFVar y)))
      by (intros; eapply parallel_source_lc; eauto);
    assert (HR' : forall y, y ∉ L -> lc (run a' (EFVar y)))
      by (intros; eapply Htarget; eauto);
    destruct (parallel_under_atom Σ a a' L z u u' Hlu Hlu' HL HR'
      (fun y Hy => IH y Hy z u u' Hu)) as [? ?]; clear IH
  end.
  all: try solve [eauto 7 using RCgrPi, RCgrAbs, RCgrApp, RCgrLet, RCgrSec, RCgrIf, RCgrProd,
          RCgrPair, RCgrProj, RCgrSum, RCgrInj, RCgrCase, RCgrFold, RCgrUnfold, RCgrTape,
          RCgrMux, RSec, RFold, ROIfApp, ROIfSec, ROIfIf, ROIfProj, ROIfCase, ROIfUnfold,
          RTapeOIf, RTapePair, RTapeUnitV, RTapeBoxedLit, RTapeBoxedInj, subst_woval].
  all: try solve [match goal with
  | |- pared _ _ (run (abstract_atom ?z (if ?tag then _ else _)) ?u) =>
    destruct tag; cbn; repeat progress unfold_subst; eauto using RProj, RIf, RMux, ROIf
  end].
  all: try solve [match goal with
    | |- pared ?s (EProj ?tag _) _ => destruct tag; [eapply (RProj s true)|eapply (RProj s false)]; eauto
    | |- pared ?s (EIte false (ELit ?tag) _ _) _ => destruct tag; [eapply (RIf s true)|eapply (RIf s false)]; eauto
    | |- pared ?s (EIte true (EBoxedLit ?tag) _ _) _ => destruct tag; [eapply (ROIf s true)|eapply (ROIf s false)]; eauto
    | |- pared ?s (EMux (EBoxedLit ?tag) _ _) _ => destruct tag; [eapply (RMux s true)|eapply (RMux s false)]; eauto
    end].
  - change (pared Σ (EApp (EAbs l (subst_expr z u τ) (under_atom z e2 u)) (subst_expr z u e1))
      (subst_expr z u' (run e2' e1'))).
    rewrite (subst_open e2' L) by (auto; eapply Htarget; eassumption).
    eapply RApp; eauto using subst_preserves_lc.
  - pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    destruct T as [l T]. inversion HD; subst.
    change (pared Σ (EGVar x) (subst_expr z u' e)).
    unfold subst_expr.
    rewrite (Hsupport ∅ _ _ _ ltac:(eassumption) z u') by (auto; apply lookup_empty).
    eapply RFun; eassumption.
  - pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    inversion HD; subst.
    match goal with HT : (forall y, y ∉ ?L -> kinding _ _ (run ?a (EFVar y)) _) |- _ =>
      assert (HL : forall y, y ∉ L -> lc (run a (EFVar y))) by (intros; eapply Hklc; eauto);
      change (pared Σ (EApp (EGVar X) (subst_expr z u e)) (subst_expr z u' (run a e')));
      rewrite (subst_open a L) by (auto; eapply Htarget; eassumption);
      assert (Hunder : under_atom z a u' = a)
    end.
    { eapply under_fresh with (L := L ∪ {[z]}); eauto with nocore.
      - intros; apply HL; set_solver.
      - intros y Hy.
        eapply Hksupport; [ | |exact Hlu'].
        + match goal with HK : (forall a, a ∉ _ -> kinding _ _ (run _ (EFVar a)) _) |- _ =>
            apply (HK y); set_solver
          end.
        + rewrite lookup_singleton_ne by set_solver. reflexivity. }
    rewrite Hunder. eapply ROADT; eauto.
  - change (pared Σ (ELet (subst_expr z u e1) (under_atom z e2 u))
      (subst_expr z u' (run e2' e1'))).
    rewrite (subst_open e2' L) by (auto; eapply Htarget; eassumption).
    eapply RLet; eauto.
  - destruct b; cbn;
      first [rewrite (subst_open_syntax e1' L1) by (auto; eapply Htarget; eassumption)
            |rewrite (subst_open_syntax e2' L2) by (auto; eapply Htarget; eassumption)];
      first [eapply (RCase Σ true) | eapply (RCase Σ false)]; eauto using subst_preserves_lc.
  - change (pared Σ (EInj true b (subst_expr z u ω) (subst_expr z u v)) (EBoxedInj b ω v)).
    rewrite (otval_subst _ H), (oval_subst _ H0). now apply ROInj.
  - assert (Hov1 := proj1 (typed_oblivious_value _ _ H0)).
    assert (Hov2 := proj1 (typed_oblivious_value _ _ H1)).
    assert (HL1 : forall y, y ∉ L1 -> lc (run e1' (EFVar y)))
      by (intros; eapply Htarget; eauto).
    assert (HL2 : forall y, y ∉ L2 -> lc (run e2' (EFVar y)))
      by (intros; eapply Htarget; eauto).
    assert (Hraw : run (abstract_atom z v) u' = v) by exact (oval_subst _ H z u').
    assert (Hraw1 : run (abstract_atom z v1) u' = v1) by exact (oval_subst _ Hov1 z u').
    assert (Hraw2 : run (abstract_atom z v2) u' = v2) by exact (oval_subst _ Hov2 z u').
    destruct b; cbn;
      rewrite (subst_open_syntax e1' L1 _ _ _ HL1 Hlu'),
        (subst_open_syntax e2' L2 _ _ _ HL2 Hlu') by (now apply oval_lc);
      rewrite ?Hraw, ?Hraw1, ?Hraw2;
      first [eapply (ROCase Σ true) | eapply (ROCase Σ false)]; eauto.
Qed.

Local Lemma parallel_open_bodies Σ (a c : binder) L u u' :
  gctx_typing Σ ->
  (forall y, y ∉ L -> pared Σ (run a (EFVar y)) (run c (EFVar y))) ->
  pared Σ u u' -> pared Σ (run a u) (run c u').
Proof.
  intros HΣ Hbody Harg.
  destruct (abstract_after_read a) as [n Hn].
  destruct (abstract_after_read c) as [m Hm].
  destruct (some_fresh L (Nat.max n m)) as [x [Hx Hlen]].
  pose proof (parallel_subst Σ HΣ _ _ (Hbody x Hx) x _ _ Harg) as H.
  unfold subst_expr in H. now rewrite Hn, Hm in H by lia.
Qed.

Local Lemma conversion_subst Σ :
  gctx_typing Σ -> forall T U, pared_equiv Σ T U ->
  forall x u, lc u -> pared_equiv Σ (subst_expr x u T) (subst_expr x u U).
Proof.
  intro HΣ. induction 1; intros x u Hu.
  - apply QRRefl.
  - eapply QRRedL; [eapply parallel_subst; eauto using RRefl|auto].
  - eapply QRRedR; [eapply parallel_subst; eauto using RRefl|auto].
Qed.

Local Lemma reachable_lc Σ e T e' :
  program_typing Σ e T -> rtc (step Σ) e e' -> lc e'.
Proof.
  intros [HΣ HT]. revert e'.
  apply (rtc_ind_r (fun u => lc u) e).
  - eapply (proj1 (typing_kinding_lc Σ)); eassumption.
  - intros y z _ Hstep Hlc. eapply parallel_preserves_lc; [exact HΣ|].
    eapply step_is_parallel; eassumption.
Qed.

Local Lemma progress_from_canonical_forms Σ :
  input_canonical Σ -> oblivious_canonical Σ ->
  (forall Γ e l T, typing Σ Γ e l T -> Γ = ∅ -> wval e \/ can_step Σ e) /\
  (forall Γ T k, kinding Σ Γ T k -> Γ = ∅ -> k ⊑ KObliv -> otval T \/ can_step Σ T).
Proof.
  intros Hinput Hobliv.
  apply typing_kinding_progress_ind; intros; subst; use_progress;
    try solve [left; constructor]; try solve [assumption].
  - rewrite lookup_empty in *. discriminate.
  - right. eexists. eapply SFun; eassumption.
  - match goal with H : wval ?e \/ _ |- _ =>
      destruct H; [right; eexists; now apply SLet|step_in (fun u => ELet u e2)]
    end.
  - match goal with H : wval e2 \/ _ |- _ => destruct H; [|step_in (EApp e1)] end.
    match goal with H : wval e1 \/ _ |- _ =>
      destruct H; [|step_in (fun f => EApp f e2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITPi Σ l2 τ2 τ1))
      as [Hform|Hsec]; [|distribute_in (fun f => EApp f e2)].
    invert_input Hform. right. eexists. now apply SApp.
  - match goal with H : wval e1 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EPair v e2)]
    end.
    match goal with H : wval e2 \/ _ |- _ =>
      destruct H; [|step_in (EPair e1)]
    end.
    left. now constructor.
  - match goal with H : wval e \/ _ |- _ => destruct H; [|step_in (EProj b)] end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITProd Σ τ1 τ2))
      as [Hform|Hsec]; [|distribute_in (EProj b)].
    invert_input Hform. right. eexists. now apply SProj.
  - match goal with H : wval e \/ _ |- _ =>
      destruct H; [left; now constructor|step_in (EInj false b (ESum false τ1 τ2))]
    end.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EIte false v e1 e2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITBool Σ false))
      as [Hform|Hsec]; [|distribute_in (fun v => EIte false v e1 e2)].
    invert_input Hform. right. eexists. apply SIf.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EIte false v e1 e2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITBool Σ false))
      as [Hform|Hsec]; [|distribute_in (fun v => EIte false v e1 e2)].
    invert_input Hform. right. eexists. apply SIf.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => ECase false v e1 e2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITSum Σ false τ1 τ2))
      as [Hform|Hsec]; [|distribute_in (fun v => ECase false v e1 e2)].
    invert_input Hform. right. eexists. now apply SCase.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => ECase false v e1 e2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITSum Σ false τ1 τ2))
      as [Hform|Hsec]; [|distribute_in (fun v => ECase false v e1 e2)].
    invert_input Hform. right. eexists. now apply SCase.
  - match goal with H : wval e \/ _ |- _ =>
      destruct H; [left; now constructor|step_in (EFold X)]
    end.
  - match goal with H : wval e \/ _ |- _ => destruct H; [|step_in (EUnfold X)] end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITADT Σ X _ ltac:(eassumption)))
      as [Hform|Hsec]; [|distribute_in (EUnfold X)].
    invert_input Hform. right. eexists. now apply SUnfold.
  - match goal with H : wval e \/ _ |- _ => destruct H; [|step_in ESec] end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITBool Σ false))
      as [Hform|Hsec]; [|distribute_in ESec].
    invert_input Hform. right. eexists. apply SSec.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EMux v e1 e2)]
    end.
    match goal with H : wval e1 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EMux e0 v e2)]
    end.
    match goal with H : wval e2 \/ _ |- _ =>
      destruct H; [|step_in (EMux e0 e1)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITBool Σ true))
      as [Hform|Hsec].
    + invert_input Hform. right. eexists. now apply SMux.
    + exfalso. eapply conditional_value_is_leaky; eassumption.
  - assert (HT : otval (ESum true τ1 τ2) \/ can_step Σ (ESum true τ1 τ2))
      by (eapply H0; reflexivity).
    destruct HT as [HT|HT]; [|step_in (fun T => EInj true b T e)].
    match goal with H : wval e \/ _ |- _ =>
      destruct H; [|step_in (EInj true b (ESum true τ1 τ2))]
    end.
    assert (Hot : otval (if b then τ1 else τ2)).
    { inversion HT; clear_expr_equalities. destruct b; assumption. }
    right. eexists. apply SOInj; [exact HT|eapply oblivious_injection_input; eassumption].
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EIte true v e1 e2)]
    end.
    match goal with H : wval e1 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EIte true e0 v e2)]
    end.
    match goal with H : wval e2 \/ _ |- _ =>
      destruct H; [|step_in (EIte true e0 e1)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITBool Σ true))
      as [Hform|Hsec].
    + invert_input Hform. left. now apply WIf.
    + exfalso. eapply conditional_value_is_leaky; eassumption.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => ECase true v e1 e2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITSum Σ true τ1 τ2))
      as [Hform|Hsec].
    + invert_input Hform.
      match goal with H1 : otval ?A, H2 : otval ?B |- _ =>
        let v1 := fresh "v1" in let v2 := fresh "v2" in
        destruct (oblivious_type_inhabited _ H1) as [v1 ?];
        destruct (oblivious_type_inhabited _ H2) as [v2 ?];
        right; eexists; eapply (SOCase _ _ A B _ _ _ v1 v2); eassumption
      end.
    + exfalso. eapply conditional_value_is_leaky; eassumption.
  - match goal with H : wval e \/ _ |- _ => destruct H; [|step_in ETape] end.
    right. apply tape_can_step. eapply Hobliv; eassumption.
  - left. match goal with H : ovalty _ _ |- _ =>
      exact (oval_weak _ (proj1 (typed_oblivious_value _ _ H)))
    end.
  - discriminate.
  - destruct l; [left; constructor|discriminate].
  - discriminate.
  - match goal with
    | IH1 : κ ⊑ KObliv -> otval τ1 \/ _, IH2 : κ ⊑ KObliv -> otval τ2 \/ _,
      HK : κ ⊑ KObliv |- _ =>
        destruct (IH1 HK); [|step_in (fun v => EProd v τ2)];
        destruct (IH2 HK); [left; now apply OVProd|step_in (EProd τ1)]
    end.
  - destruct κ; discriminate.
  - match goal with
    | IH1 : KObliv ⊑ KObliv -> otval τ1 \/ _,
      IH2 : KObliv ⊑ KObliv -> otval τ2 \/ _ |- _ =>
        destruct (IH1 eq_refl); [|step_in (fun v => ESum true v τ2)];
        destruct (IH2 eq_refl); [left; now apply OVOSum|step_in (ESum true τ1)]
    end.
  - match goal with H : wval e \/ _ |- _ =>
      destruct H; [|step_in (EApp (EGVar X))]
    end.
    right. eexists. eapply SOADT; eassumption.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => EIte false v τ1 τ2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITBool Σ false))
      as [Hform|Hsec]; [|distribute_in (fun v => EIte false v τ1 τ2)].
    invert_input Hform. right. eexists. apply SIf.
  - match goal with H : wval e0 \/ _ |- _ =>
      destruct H; [|step_in (fun v => ECase false v τ1 τ2)]
    end.
    destruct (Hinput _ _ _ ltac:(eassumption) ltac:(eassumption) (ITSum Σ false τ1' τ2'))
      as [Hform|Hsec]; [|distribute_in (fun v => ECase false v τ1 τ2)].
    invert_input Hform. right. eexists. now apply SCase.
  - match goal with H : wval e \/ _ |- _ =>
      destruct H; [right; eexists; now apply SLet|step_in (fun v => ELet v τ)]
    end.
  - eapply H. destruct κ, κ'; simpl in *; try discriminate; reflexivity.
Qed.

(* Parallel reduction without the distributive rules. Those rules will be
   simulated by conversion, using selection on both sides. *)
Section ConversionConfluence.

Section core_reduction.
Context (Σ : gctx).
#[local] Coercion EFVar : atom >-> expr.
Reserved Notation "e '⇝' e'" (at level 40, e' constr at level 0).

Inductive core : expr -> expr -> Prop :=
| CRApp l τ e1 e2 e1' e2' L :
    e1 ⇝ e1' ->
    (forall x, x ∉ L -> <{ e2^x }> ⇝ <{ e2'^x }>) ->
    lc τ ->
    <{ (\:{l}τ => e2) e1 }> ⇝ <{ e2'^e1' }>
| CRFun x T e :
    Σ !! x = Some (DFun T e) ->
    <{ gvar x }> ⇝ <{ e }>
| CROADT X τ' τ e e' :
    Σ !! X = Some (DOADT τ' τ) ->
    e ⇝ e' ->
    <{ (gvar X) e }> ⇝ <{ τ^e' }>
| CRLet e1 e2 e1' e2' L :
    e1 ⇝ e1' ->
    (forall x, x ∉ L -> <{ e2^x }> ⇝ <{ e2'^x }>) ->
    <{ let e1 in e2 }> ⇝ <{ e2'^e1' }>
| CRProj b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ π@b (e1, e2) }> ⇝ <{ ite b e1' e2' }>
| CRFold X X' e e' :
    e ⇝ e' ->
    <{ unfold<X> (fold<X'> e) }> ⇝ e'
| CRIf b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ if b then e1 else e2 }> ⇝ <{ ite b e1' e2' }>
| CRCase b τ e0 e1 e2 e0' e1' e2' L1 L2 :
    e0 ⇝ e0' ->
    (forall x, x ∉ L1 -> <{ e1^x }> ⇝ <{ e1'^x }>) ->
    (forall x, x ∉ L2 -> <{ e2^x }> ⇝ <{ e2'^x }>) ->
    lc τ ->
    <{ case inj@b<τ> e0 of e1 | e2 }> ⇝ <{ ite b (e1'^e0') (e2'^e0') }>

| CRMux b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ mux [b] e1 e2 }> ⇝ <{ ite b e1' e2' }>
| CRSec b :
    <{ s𝔹 b }> ⇝ <{ [b] }>
| CROInj b ω v :
    otval ω -> oval v ->
    <{ ~inj@b<ω> v }> ⇝ <{ [inj@b<ω> v] }>

| CROIf b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ ~if [b] then e1 else e2 }> ⇝ <{ ite b e1' e2' }>
| CROCase b ω1 ω2 v e1 e2 e1' e2' L1 L2 :
    otval ω1 -> otval ω2 -> oval v ->
    (forall x, x ∉ L1 -> <{ e1^x }> ⇝ <{ e1'^x }>) ->
    (forall x, x ∉ L2 -> <{ e2^x }> ⇝ <{ e2'^x }>) ->
    <{ ~case [inj@b<ω1 ~+ ω2> v] of e1 | e2 }> ⇝
      <{ ite b (e1'^v) (e2'^v) }>

| CRTapePair e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    woval e1 -> woval e2 ->
    <{ tape (e1, e2) }> ⇝ <{ (tape e1', tape e2') }>
| CRTapeUnitV :
    <{ tape () }> ⇝ <{ () }>
| CRTapeBoxedLit b :
    <{ tape [b] }> ⇝ <{ [b] }>
| CRTapeBoxedInj b ω v :
    otval ω -> oval v ->
    <{ tape [inj@b<ω> v] }> ⇝ <{ [inj@b<ω> v] }>

| CRCgrPi l τ1 τ2 τ1' τ2' L :
    τ1 ⇝ τ1' ->
    (forall x, x ∉ L -> <{ τ2^x }> ⇝ <{ τ2'^x }>) ->
    <{ Π:{l}τ1, τ2 }> ⇝ <{ Π:{l}τ1', τ2' }>
| CRCgrAbs l τ e τ' e' L :
    τ ⇝ τ' ->
    (forall x, x ∉ L -> <{ e^x }> ⇝ <{ e'^x }>) ->
    <{ \:{l}τ => e }> ⇝ <{ \:{l}τ' => e' }>
| CRCgrApp e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ e1 e2 }> ⇝ <{ e1' e2' }>
| CRCgrLet e1 e2 e1' e2' L :
    e1 ⇝ e1' ->
    (forall x, x ∉ L -> <{ e2^x }> ⇝ <{ e2'^x }>) ->
    <{ let e1 in e2 }> ⇝ <{ let e1' in e2' }>
| CRCgrSec e e' :
    e ⇝ e' ->
    <{ s𝔹 e }> ⇝ <{ s𝔹 e' }>
| CRCgrIf l e0 e1 e2 e0' e1' e2' :
    e0 ⇝ e0' ->
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ if{l} e0 then e1 else e2 }> ⇝ <{ if{l} e0' then e1' else e2' }>
| CRCgrProd τ1 τ2 τ1' τ2' :
    τ1 ⇝ τ1' ->
    τ2 ⇝ τ2' ->
    <{ τ1 * τ2 }> ⇝ <{ τ1' * τ2' }>
| CRCgrPair e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ (e1, e2) }> ⇝ <{ (e1', e2') }>
| CRCgrProj b e e' :
    e ⇝ e' ->
    <{ π@b e }> ⇝ <{ π@b e' }>
| CRCgrSum l τ1 τ2 τ1' τ2' :
    τ1 ⇝ τ1' ->
    τ2 ⇝ τ2' ->
    <{ τ1 +{l} τ2 }> ⇝ <{ τ1' +{l} τ2' }>
| CRCgrInj l b τ e τ' e' :
    e ⇝ e' ->
    τ ⇝ τ' ->
    <{ inj{l}@b<τ> e }> ⇝ <{ inj{l}@b<τ'> e' }>
| CRCgrCase l e0 e1 e2 e0' e1' e2' L1 L2 :
    e0 ⇝ e0' ->
    (forall x, x ∉ L1 -> <{ e1^x }> ⇝ <{ e1'^x }>) ->
    (forall x, x ∉ L2 -> <{ e2^x }> ⇝ <{ e2'^x }>) ->
    <{ case{l} e0 of e1 | e2 }> ⇝ <{ case{l} e0' of e1' | e2' }>
| CRCgrFold X e e' :
    e ⇝ e' ->
    <{ fold<X> e }> ⇝ <{ fold<X> e' }>
| CRCgrUnfold X e e' :
    e ⇝ e' ->
    <{ unfold<X> e }> ⇝ <{ unfold<X> e' }>
| CRCgrMux e0 e1 e2 e0' e1' e2' :
    e0 ⇝ e0' ->
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ mux e0 e1 e2 }> ⇝ <{ mux e0' e1' e2' }>
| CRCgrTape e e' :
    e ⇝ e' ->
    <{ tape e }> ⇝ <{ tape e' }>

| CRRefl e :
    lc e ->
    e ⇝ e

where "e1 '⇝' e2" := (core e1 e2)
.

End core_reduction.

Lemma core_source_lc Σ e e' : core Σ e e' -> lc e.
Proof.
  induction 1; try solve [assumption | constructor; eauto using otval_lc, oval_lc
    | econstructor; eauto using otval_lc, oval_lc, LCGVar, LCLit, LCBoxedLit, LCUnitV,
        LCApp, LCAbs, LCInj, LCIte, LCBoxedInj, LCFold, LCPair, OVOSum].
Qed.

Lemma core_target_lc Σ :
  gctx_typing Σ -> forall e e', core Σ e e' -> lc e'.
Proof.
  intro HΣ. destruct (typed_gctx_bodies_lc _ HΣ) as [Hfun Hoadt].
  induction 1; try solve [assumption | eapply Hfun; eassumption | eapply Hoadt; eassumption
    | econstructor; eauto using LCLit, LCBoxedLit].
  all: try solve [eapply lc_open; eassumption].
  all: try solve [destruct b; eauto using lc_open, oval_lc].
  apply LCPair; now apply LCTape.
Qed.
Lemma core_under_atom Σ (a c : binder) L x u w :
  lc u -> lc w ->
  (forall y, y ∉ L -> lc (run a (EFVar y))) ->
  (forall y, y ∉ L -> lc (run c (EFVar y))) ->
  (forall y, y ∉ L -> core Σ (subst_expr x u (run a (EFVar y)))
                                (subst_expr x w (run c (EFVar y)))) ->
  exists M : aset, forall y, y ∉ M ->
    core Σ (run (under_atom x a u) (EFVar y)) (run (under_atom x c w) (EFVar y)).
Proof.
  intros Hu Hw Ha Hc Hred.
  destruct (subst_open_cofinite a L x u Ha Hu) as [A HA].
  destruct (subst_open_cofinite c L x w Hc Hw) as [C HC].
  exists (L ∪ A ∪ C).
  intros y Hy. rewrite HA, HC; set_solver.
Qed.

Lemma core_refl_subst Σ e :
  lc e -> forall x u w, lc u -> lc w -> core Σ u w ->
  core Σ (subst_expr x u e) (subst_expr x w e).
Proof.
  induction 1; intros z u w Hu Hw Huw; unfold_subst;
    try solve [apply CRRefl; constructor; assumption |
      apply CRRefl; constructor |
      eauto using CRRefl, LCFVar, LCGVar, CRCgrApp, CRCgrSec, CRCgrIf, CRCgrProd,
        CRCgrPair, CRCgrProj, CRCgrSum, CRCgrInj, CRCgrFold, CRCgrUnfold, CRCgrTape, CRCgrMux].
  all: try solve [destruct (String.eqb z x); auto using CRRefl, LCFVar].
  all: repeat match goal with
  | HL : (forall y, y ∉ ?L -> lc (run ?a (EFVar y))),
    IH : (forall y, y ∉ ?L -> forall z u w, lc u -> lc w -> core ?Σ u w ->
        core ?Σ (run (abstract_atom z (run ?a (EFVar y))) u) _)
    |- context [under_atom ?z ?a ?u] =>
    destruct (core_under_atom Σ a a L z u w Hu Hw HL HL
      (fun y Hy => IH y Hy z u w Hu Hw Huw)) as [? ?]; clear IH
  end.
  all: solve [eauto using CRCgrPi, CRCgrAbs, CRCgrLet, CRCgrCase].
Qed.

Lemma core_subst Σ :
  gctx_typing Σ ->
  forall e e', core Σ e e' ->
  forall x u u', core Σ u u' ->
  core Σ (subst_expr x u e) (subst_expr x u' e').
Proof.
  intros HΣ e e' H.
  pose proof (core_target_lc Σ HΣ) as Htarget.
  destruct (typing_kinding_support Σ) as [Hsupport Hksupport].
  destruct (typing_kinding_lc Σ) as [Hlc Hklc].
  induction H; intros z u u' Hu;
    pose proof (core_source_lc _ _ _ Hu) as Hlu;
    pose proof (Htarget _ _ Hu) as Hlu';
    try solve [apply core_refl_subst; assumption];
    repeat progress unfold_subst.
  all: repeat match goal with
  | HR : (forall y, y ∉ ?L -> core ?Σ (run ?a (EFVar y)) (run ?a' (EFVar y))),
    IH : (forall y, y ∉ ?L -> forall z u w, core ?Σ u w ->
      core ?Σ (run (abstract_atom z (run ?a (EFVar y))) u)
                (run (abstract_atom z (run ?a' (EFVar y))) w))
    |- context [under_atom ?z ?a ?u] =>
    let HL := fresh in let HR' := fresh in
    assert (HL : forall y, y ∉ L -> lc (run a (EFVar y)))
      by (intros; eapply core_source_lc; eauto);
    assert (HR' : forall y, y ∉ L -> lc (run a' (EFVar y)))
      by (intros; eapply Htarget; eauto);
    destruct (core_under_atom Σ a a' L z u u' Hlu Hlu' HL HR'
      (fun y Hy => IH y Hy z u u' Hu)) as [? ?]; clear IH
  end.
  all: try solve [eauto 7 using CRCgrPi, CRCgrAbs, CRCgrApp, CRCgrLet, CRCgrSec, CRCgrIf, CRCgrProd,
          CRCgrPair, CRCgrProj, CRCgrSum, CRCgrInj, CRCgrCase, CRCgrFold, CRCgrUnfold, CRCgrTape,
          CRCgrMux, CRSec, CRFold,  CRTapePair, CRTapeUnitV, CRTapeBoxedLit, CRTapeBoxedInj, subst_woval].
  all: try solve [match goal with
  | |- core _ _ (run (abstract_atom ?z (if ?tag then _ else _)) ?u) =>
    destruct tag; cbn; repeat progress unfold_subst; eauto using CRProj, CRIf, CRMux, CROIf
  end].
  all: try solve [match goal with
    | |- core ?s (EProj ?tag _) _ => destruct tag; [eapply (CRProj s true)|eapply (CRProj s false)]; eauto
    | |- core ?s (EIte false (ELit ?tag) _ _) _ => destruct tag; [eapply (CRIf s true)|eapply (CRIf s false)]; eauto
    | |- core ?s (EIte true (EBoxedLit ?tag) _ _) _ => destruct tag; [eapply (CROIf s true)|eapply (CROIf s false)]; eauto
    | |- core ?s (EMux (EBoxedLit ?tag) _ _) _ => destruct tag; [eapply (CRMux s true)|eapply (CRMux s false)]; eauto
    end].
  - change (core Σ (EApp (EAbs l (subst_expr z u τ) (under_atom z e2 u)) (subst_expr z u e1))
      (subst_expr z u' (run e2' e1'))).
    rewrite (subst_open e2' L) by (auto; eapply Htarget; eassumption).
    eapply CRApp; eauto using subst_preserves_lc.
  - pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    destruct T as [l T]. inversion HD; subst.
    change (core Σ (EGVar x) (subst_expr z u' e)).
    unfold subst_expr.
    rewrite (Hsupport ∅ _ _ _ ltac:(eassumption) z u') by (auto; apply lookup_empty).
    eapply CRFun; eassumption.
  - pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    inversion HD; subst.
    match goal with HT : (forall y, y ∉ ?L -> kinding _ _ (run ?a (EFVar y)) _) |- _ =>
      assert (HL : forall y, y ∉ L -> lc (run a (EFVar y))) by (intros; eapply Hklc; eauto);
      change (core Σ (EApp (EGVar X) (subst_expr z u e)) (subst_expr z u' (run a e')));
      rewrite (subst_open a L) by (auto; eapply Htarget; eassumption);
      assert (Hunder : under_atom z a u' = a)
    end.
    { eapply under_fresh with (L := L ∪ {[z]}); eauto with nocore.
      - intros; apply HL; set_solver.
      - intros y Hy.
        eapply Hksupport; [ | |exact Hlu'].
        + match goal with HK : (forall a, a ∉ _ -> kinding _ _ (run _ (EFVar a)) _) |- _ =>
            apply (HK y); set_solver
          end.
        + rewrite lookup_singleton_ne by set_solver. reflexivity. }
    rewrite Hunder. eapply CROADT; eauto.
  - change (core Σ (ELet (subst_expr z u e1) (under_atom z e2 u))
      (subst_expr z u' (run e2' e1'))).
    rewrite (subst_open e2' L) by (auto; eapply Htarget; eassumption).
    eapply CRLet; eauto.
  - destruct b; cbn;
      first [rewrite (subst_open_syntax e1' L1) by (auto; eapply Htarget; eassumption)
            |rewrite (subst_open_syntax e2' L2) by (auto; eapply Htarget; eassumption)];
      first [eapply (CRCase Σ true) | eapply (CRCase Σ false)]; eauto using subst_preserves_lc.
  - change (core Σ (EInj true b (subst_expr z u ω) (subst_expr z u v)) (EBoxedInj b ω v)).
    rewrite (otval_subst _ H), (oval_subst _ H0). now apply CROInj.
  - assert (Hraw : run (abstract_atom z v) u' = v) by exact (oval_subst _ H1 z u').
    destruct b; cbn;
      first [rewrite (subst_open_syntax e1' L1) by (eauto using oval_lc; eapply Htarget; eauto)
            |rewrite (subst_open_syntax e2' L2) by (eauto using oval_lc; eapply Htarget; eauto)];
      rewrite Hraw;
      first [eapply (CROCase Σ true) | eapply (CROCase Σ false)]; eauto.
Qed.

Definition rtc_body (R : relation expr) (a c : binder) L :=
  forall x, x ∉ L -> rtc R (run a (EFVar x)) (run c (EFVar x)).
Definition r_body (R : relation expr) (a c : binder) L :=
  forall x, x ∉ L -> R (run a (EFVar x)) (run c (EFVar x)).

Lemma rtc_map_expr (R : relation expr) F t t' :
  (forall u u', R u u' -> R (F u) (F u')) ->
  rtc R t t' -> rtc R (F t) (F t').
Proof. intros HF. induction 1; eauto using rtc_l, rtc_refl. Qed.

Lemma rtc_map_binder (R : relation expr) F (a c : binder) L :
  (forall t t' x y, R t t' -> R (subst_expr x (EFVar y) t) (subst_expr x (EFVar y) t')) ->
  (forall a c, (forall x, R (run a (EFVar x)) (run c (EFVar x))) -> R (F a) (F c)) ->
  rtc_body R a c L -> rtc R (F a) (F c).
Proof.
  intros HR HF H.
  destruct (abstract_after_read a) as [n Hn].
  destruct (abstract_after_read c) as [m Hm].
  destruct (some_fresh L (Nat.max n m)) as [x [Hx Hlen]].
  pose proof (rtc_map_expr R (fun e => F (abstract_atom x e)) (run a (EFVar x)) (run c (EFVar x))) as Hmap.
  specialize (Hmap ltac:(intros; apply HF; intro y; apply (HR _ _ x y); assumption) (H x Hx)).
  cbn in Hmap. now rewrite Hn, Hm in Hmap by lia.
Qed.

Lemma rtc_pared_Pi Σ l (a0 z0 : expr) (a1 z1 : binder) (L1 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) ->
  rtc (pared Σ) a0 z0 -> rtc_body (pared Σ) a1 z1 L1 ->
  rtc (pared Σ) (EPi l a0 a1) (EPi l z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (EPi l a0 a1) (EPi l z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EPi l w a1))).
    - intros u v Hr. eapply RCgrPi with (L := L1); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EPi l z0 a1) (EPi l z0 z1)).
  { eapply (rtc_map_binder (pared Σ) (fun w => (EPi l z0 w)) _ _ L1).
    - intros. eapply parallel_subst; eauto using RRefl, LCFVar.
    - intros u v Hr. eapply RCgrPi with (L := L1); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Abs Σ l (a0 z0 : expr) (a1 z1 : binder) (L1 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) ->
  rtc (pared Σ) a0 z0 -> rtc_body (pared Σ) a1 z1 L1 ->
  rtc (pared Σ) (EAbs l a0 a1) (EAbs l z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (EAbs l a0 a1) (EAbs l z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EAbs l w a1))).
    - intros u v Hr. eapply RCgrAbs with (L := L1); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EAbs l z0 a1) (EAbs l z0 z1)).
  { eapply (rtc_map_binder (pared Σ) (fun w => (EAbs l z0 w)) _ _ L1).
    - intros. eapply parallel_subst; eauto using RRefl, LCFVar.
    - intros u v Hr. eapply RCgrAbs with (L := L1); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_App Σ  (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 ->
  rtc (pared Σ) (EApp a0 a1) (EApp z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (EApp a0 a1) (EApp z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EApp w a1))).
    - intros u v Hr. eapply RCgrApp; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EApp z0 a1) (EApp z0 z1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EApp z0 w))).
    - intros u v Hr. eapply RCgrApp; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Let Σ  (a0 z0 : expr) (a1 z1 : binder) (L1 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) ->
  rtc (pared Σ) a0 z0 -> rtc_body (pared Σ) a1 z1 L1 ->
  rtc (pared Σ) (ELet a0 a1) (ELet z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (ELet a0 a1) (ELet z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (ELet w a1))).
    - intros u v Hr. eapply RCgrLet with (L := L1); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (ELet z0 a1) (ELet z0 z1)).
  { eapply (rtc_map_binder (pared Σ) (fun w => (ELet z0 w)) _ _ L1).
    - intros. eapply parallel_subst; eauto using RRefl, LCFVar.
    - intros u v Hr. eapply RCgrLet with (L := L1); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Sec Σ  (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtc (pared Σ) a0 z0 ->
  rtc (pared Σ) (ESec a0) (ESec z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtc (pared Σ) (ESec a0) (ESec z0)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (ESec w))).
    - intros u v Hr. eapply RCgrSec; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  exact Q0.
Qed.

Lemma rtc_pared_If Σ l (a0 z0 : expr) (a1 z1 : expr) (a2 z2 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 -> lc a2 -> lc z2 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 -> rtc (pared Σ) a2 z2 ->
  rtc (pared Σ) (EIte l a0 a1 a2) (EIte l z0 z1 z2).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 Ha2 Hz2 R0 R1 R2.
  assert (Q0 : rtc (pared Σ) (EIte l a0 a1 a2) (EIte l z0 a1 a2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EIte l w a1 a2))).
    - intros u v Hr. eapply RCgrIf; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EIte l z0 a1 a2) (EIte l z0 z1 a2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EIte l z0 w a2))).
    - intros u v Hr. eapply RCgrIf; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  assert (Q2 : rtc (pared Σ) (EIte l z0 z1 a2) (EIte l z0 z1 z2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EIte l z0 z1 w))).
    - intros u v Hr. eapply RCgrIf; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R2. }
  etransitivity; [exact Q0|].
  etransitivity; [exact Q1|].
  exact Q2.
Qed.

Lemma rtc_pared_Prod Σ  (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 ->
  rtc (pared Σ) (EProd a0 a1) (EProd z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (EProd a0 a1) (EProd z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EProd w a1))).
    - intros u v Hr. eapply RCgrProd; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EProd z0 a1) (EProd z0 z1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EProd z0 w))).
    - intros u v Hr. eapply RCgrProd; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Pair Σ  (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 ->
  rtc (pared Σ) (EPair a0 a1) (EPair z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (EPair a0 a1) (EPair z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EPair w a1))).
    - intros u v Hr. eapply RCgrPair; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EPair z0 a1) (EPair z0 z1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EPair z0 w))).
    - intros u v Hr. eapply RCgrPair; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Proj Σ l (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtc (pared Σ) a0 z0 ->
  rtc (pared Σ) (EProj l a0) (EProj l z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtc (pared Σ) (EProj l a0) (EProj l z0)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EProj l w))).
    - intros u v Hr. eapply RCgrProj; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  exact Q0.
Qed.

Lemma rtc_pared_Sum Σ l (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 ->
  rtc (pared Σ) (ESum l a0 a1) (ESum l z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (ESum l a0 a1) (ESum l z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (ESum l w a1))).
    - intros u v Hr. eapply RCgrSum; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (ESum l z0 a1) (ESum l z0 z1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (ESum l z0 w))).
    - intros u v Hr. eapply RCgrSum; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Inj Σ l tag (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 ->
  rtc (pared Σ) (EInj l tag a0 a1) (EInj l tag z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtc (pared Σ) (EInj l tag a0 a1) (EInj l tag z0 a1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EInj l tag w a1))).
    - intros u v Hr. eapply RCgrInj; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EInj l tag z0 a1) (EInj l tag z0 z1)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EInj l tag z0 w))).
    - intros u v Hr. eapply RCgrInj; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.

Lemma rtc_pared_Case Σ l (a0 z0 : expr) (a1 z1 : binder) (a2 z2 : binder) (L1 : aset) (L2 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) -> (forall x, x ∉ L2 -> lc (run a2 (EFVar x))) -> (forall x, x ∉ L2 -> lc (run z2 (EFVar x))) ->
  rtc (pared Σ) a0 z0 -> rtc_body (pared Σ) a1 z1 L1 -> rtc_body (pared Σ) a2 z2 L2 ->
  rtc (pared Σ) (ECase l a0 a1 a2) (ECase l z0 z1 z2).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 Ha2 Hz2 R0 R1 R2.
  assert (Q0 : rtc (pared Σ) (ECase l a0 a1 a2) (ECase l z0 a1 a2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (ECase l w a1 a2))).
    - intros u v Hr. eapply RCgrCase with (L1 := L1) (L2 := L2); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (ECase l z0 a1 a2) (ECase l z0 z1 a2)).
  { eapply (rtc_map_binder (pared Σ) (fun w => (ECase l z0 w a2)) _ _ L1).
    - intros. eapply parallel_subst; eauto using RRefl, LCFVar.
    - intros u v Hr. eapply RCgrCase with (L1 := L1) (L2 := L2); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  assert (Q2 : rtc (pared Σ) (ECase l z0 z1 a2) (ECase l z0 z1 z2)).
  { eapply (rtc_map_binder (pared Σ) (fun w => (ECase l z0 z1 w)) _ _ L2).
    - intros. eapply parallel_subst; eauto using RRefl, LCFVar.
    - intros u v Hr. eapply RCgrCase with (L1 := L1) (L2 := L2); solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R2. }
  etransitivity; [exact Q0|].
  etransitivity; [exact Q1|].
  exact Q2.
Qed.

Lemma rtc_pared_Fold Σ X (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtc (pared Σ) a0 z0 ->
  rtc (pared Σ) (EFold X a0) (EFold X z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtc (pared Σ) (EFold X a0) (EFold X z0)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EFold X w))).
    - intros u v Hr. eapply RCgrFold; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  exact Q0.
Qed.

Lemma rtc_pared_Unfold Σ X (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtc (pared Σ) a0 z0 ->
  rtc (pared Σ) (EUnfold X a0) (EUnfold X z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtc (pared Σ) (EUnfold X a0) (EUnfold X z0)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EUnfold X w))).
    - intros u v Hr. eapply RCgrUnfold; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  exact Q0.
Qed.

Lemma rtc_pared_Mux Σ  (a0 z0 : expr) (a1 z1 : expr) (a2 z2 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 -> lc a2 -> lc z2 ->
  rtc (pared Σ) a0 z0 -> rtc (pared Σ) a1 z1 -> rtc (pared Σ) a2 z2 ->
  rtc (pared Σ) (EMux a0 a1 a2) (EMux z0 z1 z2).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 Ha2 Hz2 R0 R1 R2.
  assert (Q0 : rtc (pared Σ) (EMux a0 a1 a2) (EMux z0 a1 a2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EMux w a1 a2))).
    - intros u v Hr. eapply RCgrMux; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  assert (Q1 : rtc (pared Σ) (EMux z0 a1 a2) (EMux z0 z1 a2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EMux z0 w a2))).
    - intros u v Hr. eapply RCgrMux; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R1. }
  assert (Q2 : rtc (pared Σ) (EMux z0 z1 a2) (EMux z0 z1 z2)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (EMux z0 z1 w))).
    - intros u v Hr. eapply RCgrMux; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R2. }
  etransitivity; [exact Q0|].
  etransitivity; [exact Q1|].
  exact Q2.
Qed.

Lemma rtc_pared_Tape Σ  (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtc (pared Σ) a0 z0 ->
  rtc (pared Σ) (ETape a0) (ETape z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtc (pared Σ) (ETape a0) (ETape z0)).
  { eapply (rtc_map_expr (pared Σ) (fun w => (ETape w))).
    - intros u v Hr. eapply RCgrTape; solve [eassumption | apply RRefl; assumption | intro; eauto using RRefl].
    - exact R0. }
  exact Q0.
Qed.

Lemma rtsc_map_binder (R : relation expr) F (a c : binder) L :
  (forall t t' x y, R t t' -> R (subst_expr x (EFVar y) t) (subst_expr x (EFVar y) t')) ->
  (forall a c, (forall x, R (run a (EFVar x)) (run c (EFVar x))) -> R (F a) (F c)) ->
  rtc_body (sc R) a c L -> rtsc R (F a) (F c).
Proof.
  intros HR HF H.
  destruct (abstract_after_read a) as [n Hn].
  destruct (abstract_after_read c) as [m Hm].
  destruct (some_fresh L (Nat.max n m)) as [x [Hx Hlen]].
  pose proof (rtc_map_expr (sc R) (fun e => F (abstract_atom x e))
    (run a (EFVar x)) (run c (EFVar x))) as Hmap.
  assert (K : forall u v, sc R u v -> sc R (F (abstract_atom x u)) (F (abstract_atom x v))).
  { intros u v [H1|H1]; [left|right]; apply HF; intro y; apply (HR _ _ x y); assumption. }
  specialize (Hmap K (H x Hx)).
  cbn in Hmap. now rewrite Hn, Hm in Hmap by lia.
Qed.

Lemma rtsc_core_once Σ e e' :
  core Σ e e' -> rtsc (core Σ) e e'.
Proof. intros. eapply rtc_once. now left. Qed.

Lemma rtsc_core_Pi Σ l (a0 z0 : expr) (a1 z1 : binder) (L1 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) ->
  rtsc (core Σ) a0 z0 -> rtc_body (sc (core Σ)) a1 z1 L1 ->
  rtsc (core Σ) (EPi l a0 a1) (EPi l z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (EPi l a0 a1) (EPi l z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EPi l w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrPi with (L := L1); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EPi l z0 a1) (EPi l z0 z1)).
  { eapply (rtsc_map_binder (core Σ) (fun w => (EPi l z0 w)) _ _ L1).
    - intros. eapply core_subst; eauto using CRRefl, LCFVar.
    - intros u v Hr. eapply CRCgrPi with (L := L1); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Abs Σ l (a0 z0 : expr) (a1 z1 : binder) (L1 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) ->
  rtsc (core Σ) a0 z0 -> rtc_body (sc (core Σ)) a1 z1 L1 ->
  rtsc (core Σ) (EAbs l a0 a1) (EAbs l z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (EAbs l a0 a1) (EAbs l z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EAbs l w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrAbs with (L := L1); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EAbs l z0 a1) (EAbs l z0 z1)).
  { eapply (rtsc_map_binder (core Σ) (fun w => (EAbs l z0 w)) _ _ L1).
    - intros. eapply core_subst; eauto using CRRefl, LCFVar.
    - intros u v Hr. eapply CRCgrAbs with (L := L1); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_App Σ  (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 ->
  rtsc (core Σ) (EApp a0 a1) (EApp z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (EApp a0 a1) (EApp z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EApp w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrApp; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EApp z0 a1) (EApp z0 z1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EApp z0 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrApp; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Let Σ  (a0 z0 : expr) (a1 z1 : binder) (L1 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) ->
  rtsc (core Σ) a0 z0 -> rtc_body (sc (core Σ)) a1 z1 L1 ->
  rtsc (core Σ) (ELet a0 a1) (ELet z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (ELet a0 a1) (ELet z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (ELet w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrLet with (L := L1); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (ELet z0 a1) (ELet z0 z1)).
  { eapply (rtsc_map_binder (core Σ) (fun w => (ELet z0 w)) _ _ L1).
    - intros. eapply core_subst; eauto using CRRefl, LCFVar.
    - intros u v Hr. eapply CRCgrLet with (L := L1); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Sec Σ  (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtsc (core Σ) a0 z0 ->
  rtsc (core Σ) (ESec a0) (ESec z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtsc (core Σ) (ESec a0) (ESec z0)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (ESec w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrSec; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  exact Q0.
Qed.
Lemma rtsc_core_If Σ l (a0 z0 : expr) (a1 z1 : expr) (a2 z2 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 -> lc a2 -> lc z2 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 -> rtsc (core Σ) a2 z2 ->
  rtsc (core Σ) (EIte l a0 a1 a2) (EIte l z0 z1 z2).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 Ha2 Hz2 R0 R1 R2.
  assert (Q0 : rtsc (core Σ) (EIte l a0 a1 a2) (EIte l z0 a1 a2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EIte l w a1 a2))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrIf; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EIte l z0 a1 a2) (EIte l z0 z1 a2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EIte l z0 w a2))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrIf; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  assert (Q2 : rtsc (core Σ) (EIte l z0 z1 a2) (EIte l z0 z1 z2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EIte l z0 z1 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrIf; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R2. }
  etransitivity; [exact Q0|].
  etransitivity; [exact Q1|].
  exact Q2.
Qed.
Lemma rtsc_core_Prod Σ  (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 ->
  rtsc (core Σ) (EProd a0 a1) (EProd z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (EProd a0 a1) (EProd z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EProd w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrProd; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EProd z0 a1) (EProd z0 z1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EProd z0 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrProd; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Pair Σ  (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 ->
  rtsc (core Σ) (EPair a0 a1) (EPair z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (EPair a0 a1) (EPair z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EPair w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrPair; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EPair z0 a1) (EPair z0 z1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EPair z0 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrPair; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Proj Σ l (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtsc (core Σ) a0 z0 ->
  rtsc (core Σ) (EProj l a0) (EProj l z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtsc (core Σ) (EProj l a0) (EProj l z0)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EProj l w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrProj; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  exact Q0.
Qed.
Lemma rtsc_core_Sum Σ l (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 ->
  rtsc (core Σ) (ESum l a0 a1) (ESum l z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (ESum l a0 a1) (ESum l z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (ESum l w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrSum; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (ESum l z0 a1) (ESum l z0 z1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (ESum l z0 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrSum; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Inj Σ l tag (a0 z0 : expr) (a1 z1 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 ->
  rtsc (core Σ) (EInj l tag a0 a1) (EInj l tag z0 z1).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 R0 R1.
  assert (Q0 : rtsc (core Σ) (EInj l tag a0 a1) (EInj l tag z0 a1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EInj l tag w a1))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrInj; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EInj l tag z0 a1) (EInj l tag z0 z1)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EInj l tag z0 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrInj; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  etransitivity; [exact Q0|].
  exact Q1.
Qed.
Lemma rtsc_core_Case Σ l (a0 z0 : expr) (a1 z1 : binder) (a2 z2 : binder) (L1 : aset) (L2 : aset) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> (forall x, x ∉ L1 -> lc (run a1 (EFVar x))) -> (forall x, x ∉ L1 -> lc (run z1 (EFVar x))) -> (forall x, x ∉ L2 -> lc (run a2 (EFVar x))) -> (forall x, x ∉ L2 -> lc (run z2 (EFVar x))) ->
  rtsc (core Σ) a0 z0 -> rtc_body (sc (core Σ)) a1 z1 L1 -> rtc_body (sc (core Σ)) a2 z2 L2 ->
  rtsc (core Σ) (ECase l a0 a1 a2) (ECase l z0 z1 z2).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 Ha2 Hz2 R0 R1 R2.
  assert (Q0 : rtsc (core Σ) (ECase l a0 a1 a2) (ECase l z0 a1 a2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (ECase l w a1 a2))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrCase with (L1 := L1) (L2 := L2); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (ECase l z0 a1 a2) (ECase l z0 z1 a2)).
  { eapply (rtsc_map_binder (core Σ) (fun w => (ECase l z0 w a2)) _ _ L1).
    - intros. eapply core_subst; eauto using CRRefl, LCFVar.
    - intros u v Hr. eapply CRCgrCase with (L1 := L1) (L2 := L2); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  assert (Q2 : rtsc (core Σ) (ECase l z0 z1 a2) (ECase l z0 z1 z2)).
  { eapply (rtsc_map_binder (core Σ) (fun w => (ECase l z0 z1 w)) _ _ L2).
    - intros. eapply core_subst; eauto using CRRefl, LCFVar.
    - intros u v Hr. eapply CRCgrCase with (L1 := L1) (L2 := L2); solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R2. }
  etransitivity; [exact Q0|].
  etransitivity; [exact Q1|].
  exact Q2.
Qed.
Lemma rtsc_core_Fold Σ X (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtsc (core Σ) a0 z0 ->
  rtsc (core Σ) (EFold X a0) (EFold X z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtsc (core Σ) (EFold X a0) (EFold X z0)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EFold X w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrFold; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  exact Q0.
Qed.
Lemma rtsc_core_Unfold Σ X (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtsc (core Σ) a0 z0 ->
  rtsc (core Σ) (EUnfold X a0) (EUnfold X z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtsc (core Σ) (EUnfold X a0) (EUnfold X z0)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EUnfold X w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrUnfold; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  exact Q0.
Qed.
Lemma rtsc_core_Mux Σ  (a0 z0 : expr) (a1 z1 : expr) (a2 z2 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 -> lc a1 -> lc z1 -> lc a2 -> lc z2 ->
  rtsc (core Σ) a0 z0 -> rtsc (core Σ) a1 z1 -> rtsc (core Σ) a2 z2 ->
  rtsc (core Σ) (EMux a0 a1 a2) (EMux z0 z1 z2).
Proof.
  intros HG Ha0 Hz0 Ha1 Hz1 Ha2 Hz2 R0 R1 R2.
  assert (Q0 : rtsc (core Σ) (EMux a0 a1 a2) (EMux z0 a1 a2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EMux w a1 a2))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrMux; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  assert (Q1 : rtsc (core Σ) (EMux z0 a1 a2) (EMux z0 z1 a2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EMux z0 w a2))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrMux; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R1. }
  assert (Q2 : rtsc (core Σ) (EMux z0 z1 a2) (EMux z0 z1 z2)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (EMux z0 z1 w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrMux; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R2. }
  etransitivity; [exact Q0|].
  etransitivity; [exact Q1|].
  exact Q2.
Qed.
Lemma rtsc_core_Tape Σ  (a0 z0 : expr) :
  gctx_typing Σ ->
  lc a0 -> lc z0 ->
  rtsc (core Σ) a0 z0 ->
  rtsc (core Σ) (ETape a0) (ETape z0).
Proof.
  intros HG Ha0 Hz0 R0.
  assert (Q0 : rtsc (core Σ) (ETape a0) (ETape z0)).
  { eapply (rtc_map_expr (sc (core Σ)) (fun w => (ETape w))).
    - intros u v [Hr|Hr]; [left|right]; eapply CRCgrTape; solve [eassumption | apply CRRefl; assumption | intro; eauto using CRRefl].
    - exact R0. }
  exact Q0.
Qed.

Definition jterm Σ a c := exists d, core Σ a d /\ core Σ c d.
Definition rbody Σ (a c : binder) L :=
  forall y, y ∉ L -> core Σ (run a (EFVar y)) (run c (EFVar y)).
Definition jbody Σ (a c : binder) :=
  exists d L M, rbody Σ a d L /\ rbody Σ c d M.

Lemma core_open Σ (a c : binder) L u v :
  gctx_typing Σ -> rbody Σ a c L -> core Σ u v ->
  core Σ (run a u) (run c v).
Proof.
  intros HG Hbody Huv.
  destruct (abstract_after_read a) as [n Hn].
  destruct (abstract_after_read c) as [m Hm].
  destruct (some_fresh L (Nat.max n m)) as [y [Hy Hlen]].
  pose proof (core_subst Σ HG _ _ (Hbody y Hy) y u v Huv) as H.
  unfold subst_expr in H. rewrite Hn, Hm in H by lia. exact H.
Qed.

Lemma core_jbody Σ (a c d : binder) L M :
  gctx_typing Σ -> rbody Σ a c L -> rbody Σ a d M ->
  (forall y, y ∉ L ∪ M -> jterm Σ (run c (EFVar y)) (run d (EFVar y))) ->
  jbody Σ c d.
Proof.
  intros HG Hc Hd IH.
  destruct (abstract_after_read c) as [n Hn].
  destruct (abstract_after_read d) as [m Hm].
  destruct (some_fresh (L ∪ M) (Nat.max n m)) as [x [Hx Hlen]].
  destruct (IH x Hx) as (r & HR1 & HR2).
  exists (abstract_atom x r), ∅, ∅. split; intros y _.
  - pose proof (core_subst Σ HG _ _ HR1 x _ _ (CRRefl Σ _ (LCFVar y))) as H.
    unfold subst_expr in H. now rewrite Hn in H by lia.
  - pose proof (core_subst Σ HG _ _ HR2 x _ _ (CRRefl Σ _ (LCFVar y))) as H.
    unfold subst_expr in H. now rewrite Hm in H by lia.
Qed.

Lemma core_jopen Σ (a b : binder) u v :
  gctx_typing Σ -> jbody Σ a b -> jterm Σ u v ->
  jterm Σ (run a u) (run b v).
Proof.
  intros HG (c & L & M & H1 & H2) (w & Hw1 & Hw2).
  exists (run c w). split; eapply core_open; eassumption.
Qed.

Lemma core_otval_refl Σ T U :
  otval T -> core Σ T U -> U = T.
Proof. intro H; revert U; induction H; intros U HR; inversion HR; clear_expr_equalities; f_equal; eauto. Qed.

Lemma core_oval_refl Σ T U :
  oval T -> core Σ T U -> U = T.
Proof. intro H; revert U; induction H; intros U HR; inversion HR; clear_expr_equalities; f_equal; eauto. Qed.

Lemma core_preserves_woval Σ T U :
  woval T -> core Σ T U -> woval U.
Proof.
  intro Hv. revert U. induction Hv; intros U Hred; inversion Hred; clear_expr_equalities;
    try solve [eapply OWPair; eauto | eapply OWBoxedInj; eauto | now constructor].
  - destruct b; eauto.
  - match goal with H : core _ (EBoxedLit _) _ |- _ =>
      inversion H; clear_expr_equalities
    end.
    apply OWIf; eauto.
Qed.

Lemma term_join_sym Σ a c : jterm Σ a c -> jterm Σ c a.
Proof. intros (d & H1 & H2). exists d. auto. Qed.
Lemma term_join_step Σ a c : gctx_typing Σ -> core Σ a c -> jterm Σ a c.
Proof. intros HG HR. exists c. split; [exact HR|apply CRRefl; eauto using core_target_lc]. Qed.

Lemma jterm_refl Σ a : lc a -> jterm Σ a a.
Proof. intros. exists a. split; now apply CRRefl. Qed.

Lemma jbody_refl Σ (a : binder) L :
  (forall x, x ∉ L -> lc (run a (EFVar x))) -> jbody Σ a a.
Proof. intros. exists a, L, L. split; intros x Hx; apply CRRefl; auto. Qed.

Lemma japp_redex Σ (a c : binder) l τ u w :
  gctx_typing Σ -> jbody Σ a c -> jterm Σ u w -> lc τ ->
  jterm Σ (run a u) (EApp (EAbs l τ c) w).
Proof.
  intros HG (p & L & M & H1 & H2) (v & Hr1 & Hr2) Hl.
  exists (run p v). split.
  - eapply core_open; eassumption.
  - eapply CRApp; eassumption.
Qed.

Lemma jlet_redex Σ (a c : binder) u w :
  gctx_typing Σ -> jbody Σ a c -> jterm Σ u w ->
  jterm Σ (run a u) (ELet w c).
Proof.
  intros HG (p & L & M & H1 & H2) (v & Hr1 & Hr2).
  exists (run p v). split.
  - eapply core_open; eassumption.
  - eapply CRLet; eassumption.
Qed.

Lemma joadt_body Σ X A (body : binder) :
  gctx_typing Σ -> Σ !! X = Some (DOADT A body) -> jbody Σ body body.
Proof.
  intros HG H.
  pose proof (map_Forall_lookup_1 _ _ _ _ HG H) as HD. inversion HD; subst.
  eapply jbody_refl. intros. eapply (proj2 (typing_kinding_lc _)); eauto.
Qed.

Lemma joadt_redex Σ X A (body : binder) u w :
  gctx_typing Σ -> Σ !! X = Some (DOADT A body) -> jterm Σ u w ->
  jterm Σ (run body u) (EApp (EGVar X) w).
Proof.
  intros HG Hdef (v & Hr1 & Hr2).
  destruct (joadt_body _ _ _ _ HG Hdef) as (p & L & M & H1 & H2).
  assert (Hbody : exists L : aset, rbody Σ body body L).
  { pose proof (map_Forall_lookup_1 _ _ _ _ HG Hdef) as HD. inversion HD; subst.
    eexists. unfold rbody. intros. apply CRRefl. eapply (proj2 (typing_kinding_lc _)); eauto. }
  destruct Hbody as [N Hbody].
  exists (run body v). split.
  - eapply core_open; eassumption.
  - eapply CROADT; eassumption.
Qed.

Lemma jproj_redex Σ (tag : bool) (a b a' b' : expr) :
  jterm Σ a a' -> jterm Σ b b' ->
  jterm Σ (if tag then a else b) (EProj tag (EPair a' b')).
Proof.
  intros (p & H1 & H2) (q & H3 & H4).
  exists (if tag then p else q). split.
  - destruct tag; assumption.
  - now apply CRProj.
Qed.

Lemma junfold_redex Σ a c X Y :
  jterm Σ a c -> jterm Σ a (EUnfold X (EFold Y c)).
Proof. intros (d & H1 & H2). exists d. split; [exact H1|now apply CRFold]. Qed.

Lemma jif_redex Σ (tag : bool) (a b a' b' : expr) :
  jterm Σ a a' -> jterm Σ b b' ->
  jterm Σ (if tag then a else b) (EIte false (ELit tag) a' b').
Proof.
  intros (p & H1 & H2) (q & H3 & H4).
  exists (if tag then p else q). split.
  - destruct tag; assumption.
  - now apply CRIf.
Qed.

Lemma joif_redex Σ (tag : bool) (a b a' b' : expr) :
  jterm Σ a a' -> jterm Σ b b' ->
  jterm Σ (if tag then a else b) (EIte true (EBoxedLit tag) a' b').
Proof.
  intros (p & H1 & H2) (q & H3 & H4).
  exists (if tag then p else q). split.
  - destruct tag; assumption.
  - now apply CROIf.
Qed.

Lemma jmux_redex Σ (tag : bool) (a b a' b' : expr) :
  jterm Σ a a' -> jterm Σ b b' ->
  jterm Σ (if tag then a else b) (EMux (EBoxedLit tag) a' b').
Proof.
  intros (p & H1 & H2) (q & H3 & H4).
  exists (if tag then p else q). split.
  - destruct tag; assumption.
  - now apply CRMux.
Qed.

Lemma jcase_redex Σ (tag : bool) u u' (a b a' b' : binder) T :
  gctx_typing Σ -> jbody Σ a a' -> jbody Σ b b' -> jterm Σ u u' -> lc T ->
  jterm Σ (if tag then run a u else run b u) (ECase false (EInj false tag T u') a' b').
Proof.
  intros HG (p & L1 & L2 & H1 & H2) (q & M1 & M2 & H3 & H4) (v & H5 & H6) Hl.
  exists (if tag then run p v else run q v). split.
  - destruct tag; eapply core_open; eassumption.
  - eapply CRCase; eassumption.
Qed.

Lemma jocase_redex Σ (tag : bool) v (a b a' b' : binder) T U :
  gctx_typing Σ -> jbody Σ a a' -> jbody Σ b b' ->
  otval T -> otval U -> oval v ->
  jterm Σ (if tag then run a v else run b v) (ECase true (EBoxedInj tag (ESum true T U) v) a' b').
Proof.
  intros HG (p & L1 & L2 & H1 & H2) (q & M1 & M2 & H3 & H4) HT HU Hv.
  assert (Hrv : core Σ v v) by (apply CRRefl; now apply oval_lc).
  exists (if tag then run p v else run q v). split.
  - destruct tag; eapply core_open; eassumption.
  - eapply CROCase; eassumption.
Qed.

Lemma jtape_pair_redex Σ (a b a' b' : expr) :
  jterm Σ a a' -> jterm Σ b b' -> woval a' -> woval b' ->
  jterm Σ (EPair (ETape a) (ETape b)) (ETape (EPair a' b')).
Proof.
  intros (p & H1 & H2) (q & H3 & H4) Ha Hb.
  exists (EPair (ETape p) (ETape q)). split.
  - apply CRCgrPair; now apply CRCgrTape.
  - now apply CRTapePair.
Qed.

Lemma japp_congr Σ (a0 a1 b0 b1 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> 
  jterm Σ (EApp a0 a1) (EApp b0 b1).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1).
  exists (EApp c0 c1). split; now apply CRCgrApp.
Qed.

Lemma jsec_congr Σ (a0 b0 : expr) :
  jterm Σ a0 b0 -> 
  jterm Σ (ESec a0) (ESec b0).
Proof.
  intros (c0 & Hl0 & Hr0).
  exists (ESec c0). split; now apply CRCgrSec.
Qed.

Lemma jite_congr Σ l (a0 a1 a2 b0 b1 b2 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> jterm Σ a2 b2 -> 
  jterm Σ (EIte l a0 a1 a2) (EIte l b0 b1 b2).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1) (c2 & Hl2 & Hr2).
  exists (EIte l c0 c1 c2). split; now apply CRCgrIf.
Qed.

Lemma jprod_congr Σ (a0 a1 b0 b1 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> 
  jterm Σ (EProd a0 a1) (EProd b0 b1).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1).
  exists (EProd c0 c1). split; now apply CRCgrProd.
Qed.

Lemma jpair_congr Σ (a0 a1 b0 b1 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> 
  jterm Σ (EPair a0 a1) (EPair b0 b1).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1).
  exists (EPair c0 c1). split; now apply CRCgrPair.
Qed.

Lemma jproj_congr Σ l (a0 b0 : expr) :
  jterm Σ a0 b0 -> 
  jterm Σ (EProj l a0) (EProj l b0).
Proof.
  intros (c0 & Hl0 & Hr0).
  exists (EProj l c0). split; now apply CRCgrProj.
Qed.

Lemma jsum_congr Σ l (a0 a1 b0 b1 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> 
  jterm Σ (ESum l a0 a1) (ESum l b0 b1).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1).
  exists (ESum l c0 c1). split; now apply CRCgrSum.
Qed.

Lemma jinj_congr Σ l tag (a0 a1 b0 b1 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> 
  jterm Σ (EInj l tag a0 a1) (EInj l tag b0 b1).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1).
  exists (EInj l tag c0 c1). split; now apply CRCgrInj.
Qed.

Lemma jfold_congr Σ X (a0 b0 : expr) :
  jterm Σ a0 b0 -> 
  jterm Σ (EFold X a0) (EFold X b0).
Proof.
  intros (c0 & Hl0 & Hr0).
  exists (EFold X c0). split; now apply CRCgrFold.
Qed.

Lemma junfold_congr Σ X (a0 b0 : expr) :
  jterm Σ a0 b0 -> 
  jterm Σ (EUnfold X a0) (EUnfold X b0).
Proof.
  intros (c0 & Hl0 & Hr0).
  exists (EUnfold X c0). split; now apply CRCgrUnfold.
Qed.

Lemma jmux_congr Σ (a0 a1 a2 b0 b1 b2 : expr) :
  jterm Σ a0 b0 -> jterm Σ a1 b1 -> jterm Σ a2 b2 -> 
  jterm Σ (EMux a0 a1 a2) (EMux b0 b1 b2).
Proof.
  intros (c0 & Hl0 & Hr0) (c1 & Hl1 & Hr1) (c2 & Hl2 & Hr2).
  exists (EMux c0 c1 c2). split; now apply CRCgrMux.
Qed.

Lemma jtape_congr Σ (a0 b0 : expr) :
  jterm Σ a0 b0 -> 
  jterm Σ (ETape a0) (ETape b0).
Proof.
  intros (c0 & Hl0 & Hr0).
  exists (ETape c0). split; now apply CRCgrTape.
Qed.

Lemma jpi_congr Σ l T U (a c : binder) :
  jterm Σ T U -> jbody Σ a c ->
  jterm Σ (EPi l T a) (EPi l U c).
Proof.
  intros (V & H1 & H2) (m & L & M & H3 & H4).
  exists (EPi l V m). split; eapply CRCgrPi; eassumption.
Qed.

Lemma jabs_congr Σ l T U (a c : binder) :
  jterm Σ T U -> jbody Σ a c ->
  jterm Σ (EAbs l T a) (EAbs l U c).
Proof.
  intros (V & H1 & H2) (m & L & M & H3 & H4).
  exists (EAbs l V m). split; eapply CRCgrAbs; eassumption.
Qed.

Lemma jlet_congr Σ T U (a c : binder) :
  jterm Σ T U -> jbody Σ a c ->
  jterm Σ (ELet T a) (ELet U c).
Proof.
  intros (V & H1 & H2) (m & L & M & H3 & H4).
  exists (ELet V m). split; eapply CRCgrLet; eassumption.
Qed.

Lemma jcase_congr Σ l T U (a b c d : binder) :
  jterm Σ T U -> jbody Σ a c -> jbody Σ b d ->
  jterm Σ (ECase l T a b) (ECase l U c d).
Proof.
  intros (V & H1 & H2) (m & L & M & H3 & H4) (n & N & O & H5 & H6).
  exists (ECase l V m n). split; eapply CRCgrCase; eassumption.
Qed.

Ltac normalize_core_rigids :=
  repeat match goal with
  | H : core ?S (EAbs _ _ _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (EInj false _ _ _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (EBoxedInj _ _ _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (EPair _ _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (EFold _ _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (ELit _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (EBoxedLit _) _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S EUnitV _ |- _ => inversion H; clear H; subst; clear_expr_equalities
  | H : core ?S (EGVar ?X) _, D : ?S !! ?X = Some (DOADT _ _) |- _ =>
      inversion H; clear H; subst; clear_expr_equalities;
      try solve [match goal with F : S !! X = Some (DFun _ _) |- _ => rewrite D in F; discriminate end]
  end.

Ltac close_direct_joins HG :=
  try solve [apply (term_join_step _ _ _ HG); assumption |
             apply term_join_sym, (term_join_step _ _ _ HG); assumption |
             match goal with H : lc ?a |- jterm ?s ?a ?a =>
                 exists a; split; apply CRRefl; exact H
             end].

Ltac collect_term_joins :=
  repeat multimatch goal with
  | F : (forall u : expr, height u < height ?e -> _),
    HA : core ?S ?a ?b, HB : core ?S ?a ?c |- _ =>
      tryif (match goal with _: jterm S b c |- _ => idtac end) then fail else
      let J := fresh "J" in
      assert (J : jterm S b c) by (
        first [exact (F a ltac:(smaller) _ _ HA HB)
              | constr_eq b c; eapply term_join_step; [eassumption|apply CRRefl; eapply core_target_lc; eassumption]])
  end.

Ltac collect_body_joins HG :=
  repeat multimatch goal with
  | F : (forall u : expr, height u < height ?e -> _),
    HA : (forall y, y ∉ ?L -> core ?S (run ?a (EFVar y)) (run ?b (EFVar y))),
    HB : (forall y, y ∉ ?M -> core ?S (run ?a (EFVar y)) (run ?c (EFVar y))) |- _ =>
      tryif (match goal with _: jbody S b c |- _ => idtac end) then fail else
      let J := fresh "JB" in
      assert (J : jbody S b c) by (
        eapply (core_jbody S a b c L M HG HA HB);
        intros y Hy; exact (F (run a (EFVar y)) ltac:(smaller) _ _ (HA y ltac:(set_solver)) (HB y ltac:(set_solver))))
  end.

Ltac cofinite_reflections :=
  repeat multimatch goal with
  | HL : (forall y, y ∉ ?L -> lc (run ?a (EFVar y))) |- _ =>
      tryif (match goal with _: forall y, y ∉ L -> core _ (run a (EFVar y)) (run a (EFVar y)) |- _ => idtac end)
      then fail else
      let S := match goal with |- jterm ?S _ _ => S end in
      let R := fresh "Href" in
      assert (R : forall y, y ∉ L -> core S (run a (EFVar y)) (run a (EFVar y)))
        by (intros; apply CRRefl; auto)
  end.

Ltac plain_reflections :=
  repeat multimatch goal with
  | HL : lc ?a |- _ =>
      tryif (match goal with _: core _ a a |- _ => idtac end)
      then fail else
      let S := match goal with |- jterm ?S _ _ => S end in
      let R := fresh "Href" in
      assert (R : core S a a) by (apply CRRefl; exact HL)
  end.

Ltac gain_woval :=
  repeat multimatch goal with
  | H : woval ?a, Hr : core ?S ?a ?b |- _ =>
      tryif (match goal with _: woval b |- _ => idtac end)
      then fail else
      let K := fresh "Hoval" in pose proof (core_preserves_woval _ _ _ H Hr) as K
  end.

Ltac solve_mixed HG :=
  solve [eapply japp_redex; eassumption | eapply jlet_redex; eassumption
        |eapply joadt_redex; eassumption | eapply jproj_redex; eassumption
        |eapply junfold_redex; eassumption | eapply jif_redex; eassumption
        |eapply joif_redex; eassumption | eapply jmux_redex; eassumption
        |eapply jcase_redex; eassumption | eapply jocase_redex; eassumption
        |eapply jtape_pair_redex; eassumption
        |apply (term_join_step _ _ _ HG);
         solve [apply CRSec | apply CRTapeUnitV | apply CRTapeBoxedLit
               |apply CRTapeBoxedInj; assumption |apply CROInj; assumption]].

Lemma core_diamond Σ :
  gctx_typing Σ ->
  forall e a d, core Σ e a -> core Σ e d -> jterm Σ a d.
Proof.
  intro HG. intro e. induction e as [e IH] using expr_height_ind.
  intros a d H1 H2.
  pose proof (core_target_lc _ HG _ _ H1) as HLa.
  pose proof (core_target_lc _ HG _ _ H2) as HLd.
  inversion H1; subst; clear_expr_equalities; inversion H2; subst; clear_expr_equalities.
  all: close_direct_joins HG.
  all: clear H1 H2.
  all: repeat match goal with
    | A : ?S !! ?x = Some ?v, B : ?S !! ?x = Some ?w |- _ =>
      first [constr_eq v w; clear B | rewrite A in B; inversion B; clear B; subst]
  end.
  all: normalize_core_rigids; close_direct_joins HG.
  all: repeat match goal with
    | H : lc (EApp _ _) |- _ => inversion H; clear H; subst; clear_expr_equalities
    | H : lc (ECase _ _ _ _) |- _ => inversion H; clear H; subst; clear_expr_equalities
    | H : lc (EAbs _ _ _) |- _ => inversion H; clear H; subst; clear_expr_equalities
    | H : lc (EInj false _ _ _) |- _ => inversion H; clear H; subst; clear_expr_equalities
    | H : lc (EPair _ _) |- _ => inversion H; clear H; subst; clear_expr_equalities
    | H : lc (EFold _ _) |- _ => inversion H; clear H; subst; clear_expr_equalities
  end.
  all: plain_reflections; cofinite_reflections; collect_term_joins; collect_body_joins HG.
  all: try solve [eapply core_jopen; eassumption].
  all: try solve [destruct b; auto using core_jopen].
  all: try solve [eauto 4 using japp_congr, jsec_congr, jite_congr, jprod_congr, jpair_congr,
    jproj_congr, jsum_congr, jinj_congr, jfold_congr, junfold_congr, jmux_congr, jtape_congr, jpi_congr,
    jabs_congr, jlet_congr, jcase_congr].
  all: try solve [eapply jpair_congr; apply jtape_congr; assumption].
  all: try solve [match goal with
    | H : ?S !! ?X = Some (DOADT ?T ?body) |- jterm ?S (run ?body ?u) (run ?body ?v) =>
      eapply core_jopen; [exact HG | eapply joadt_body; [exact HG|exact H] | assumption]
    end].
  all: try solve [destruct b; solve [eapply core_jopen;
    [exact HG|assumption|apply jterm_refl; now apply oval_lc]]].
  all: try solve [match goal with
    | H : otval ?T, R : core ?S ?T ?U |- _ =>
        let E := fresh "E" in pose proof (core_otval_refl _ _ _ H R) as E; destruct E
    end;
    match goal with
    | H : oval ?T, R : core ?S ?T ?U |- _ =>
        let E := fresh "E" in pose proof (core_oval_refl _ _ _ H R) as E; destruct E
    end;
    first [solve_mixed HG | apply term_join_sym; solve_mixed HG]].
  all: gain_woval.
  all: try solve [solve_mixed HG | apply term_join_sym; solve_mixed HG].
  all: try solve [eapply jterm_refl; assumption | assumption].
  all: solve [apply japp_congr; assumption | apply jsec_congr; assumption
    | apply jite_congr; assumption | apply jprod_congr; assumption
    | apply jpair_congr; assumption | apply jproj_congr; assumption
    | apply jsum_congr; assumption | apply jinj_congr; assumption
    | apply jfold_congr; assumption | apply junfold_congr; assumption
    | apply jmux_congr; assumption | apply jtape_congr; assumption
    | apply jpair_congr; apply jtape_congr; assumption].

Qed.

Ltac endpoint_lc source target :=
  repeat multimatch goal with
  | HR : ?R ?Σ ?a ?d |- _ =>
     first [
       tryif (match goal with _: lc a |- _ => idtac end) then fail else
         let Ha := fresh "Ha" in pose proof (source _ _ HR) as Ha
     | tryif (match goal with _: lc d |- _ => idtac end) then fail else
         let Hd := fresh "Hd" in pose proof (target _ _ HR) as Hd ]
  | HR : (forall x, x ∉ ?L -> ?R ?Σ (run ?a (EFVar x)) (run ?d (EFVar x))) |- _ =>
     first [
       tryif (match goal with _: forall x, x ∉ L -> lc (run a (EFVar x)) |- _ => idtac end) then fail else
         let Ha := fresh "Ha" in assert (Ha : forall x, x ∉ L -> lc (run a (EFVar x)))
           by (intros; eapply source; eauto)
     | tryif (match goal with _: forall x, x ∉ L -> lc (run d (EFVar x)) |- _ => idtac end) then fail else
         let Hd := fresh "Hd" in assert (Hd : forall x, x ∉ L -> lc (run d (EFVar x)))
           by (intros; eapply target; eauto) ]
  end.

Ltac build_lc :=
  eauto 5 using LCAbs, LCApp, LCProd, LCSum, LCFold, LCInj, LCUnitV, LCLit, LCGVar,
    LCBoxedLit, LCBoxedInj, LCPair, LCTape, OVOSum, lc_open, otval_lc, oval_lc.

Lemma core_in_parallel_rtc Σ :
  gctx_typing Σ -> forall e e', core Σ e e' -> rtc (pared Σ) e e'.
Proof.
  intro HG.
  pose proof (core_source_lc Σ) as HS.
  pose proof (core_target_lc Σ HG) as HT.
  induction 1; endpoint_lc HS HT;
   try solve [reflexivity | eapply rtc_once; solve [eapply RFun; eassumption | eapply RSec |
       apply ROInj; eassumption | apply RTapeUnitV | apply RTapeBoxedLit | apply RTapeBoxedInj; eassumption]
    | eauto 5 using rtc_pared_Pi, rtc_pared_Abs, rtc_pared_App, rtc_pared_Let, rtc_pared_Sec,
      rtc_pared_If, rtc_pared_Prod, rtc_pared_Pair, rtc_pared_Proj, rtc_pared_Sum, rtc_pared_Inj,
      rtc_pared_Case, rtc_pared_Fold, rtc_pared_Unfold, rtc_pared_Mux, rtc_pared_Tape].
  - eapply rtc_r.
    + apply (rtc_pared_App Σ (EAbs l τ e2) (EAbs l τ e2') e1 e1'); try build_lc.
      apply (rtc_pared_Abs Σ l τ τ e2 e2' L); eauto using rtc_refl.
    + eapply RApp with (L:=L); eauto using RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_App Σ (EGVar X) (EGVar X) e e'); eauto using LCGVar, rtc_refl.
    + eapply ROADT; eauto using RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_Let Σ e1 e1' e2 e2' L); eauto.
    + eapply RLet with (L:=L); eauto using RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_Proj Σ b (EPair e1 e2) (EPair e1' e2')); try build_lc.
      now apply rtc_pared_Pair.
    + now apply RProj; apply RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_Unfold Σ X (EFold X' e) (EFold X' e')); try build_lc.
      now apply rtc_pared_Fold.
    + now apply RFold; apply RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_If Σ false (ELit b) (ELit b) e1 e1' e2 e2'); eauto using LCLit, rtc_refl.
    + now apply RIf; apply RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_Case Σ false (EInj false b τ e0) (EInj false b τ e0') e1 e1' e2 e2' L1 L2); try build_lc.
      apply rtc_pared_Inj; eauto using rtc_refl.
    + eapply RCase with (L1:=L1) (L2:=L2); eauto using RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_Mux Σ (EBoxedLit b) (EBoxedLit b) e1 e1' e2 e2'); eauto using LCBoxedLit, rtc_refl.
    + now apply RMux; apply RRefl.
  - eapply rtc_r.
    + apply (rtc_pared_If Σ true (EBoxedLit b) (EBoxedLit b) e1 e1' e2 e2'); eauto using LCBoxedLit, rtc_refl.
    + now apply ROIf; apply RRefl.
  - destruct (oblivious_type_inhabited _ H) as [v1 H1v].
    destruct (oblivious_type_inhabited _ H0) as [v2 H2v].
    eapply rtc_r.
    + eapply rtc_r.
      * apply (rtc_pared_Case Σ true (EBoxedInj b (ESum true ω1 ω2) v)
         (EBoxedInj b (ESum true ω1 ω2) v) e1 e1' e2 e2' L1 L2); eauto using
           LCBoxedInj, OVOSum, rtc_refl.
      * eapply (ROCase _ _ _ _ _ v1 v2 _ _ _ _ L1 L2); eauto using RRefl.
    + assert (Hv1 : oval v1) by exact (proj1 (typed_oblivious_value _ _ H1v)).
      assert (Hv2 : oval v2) by exact (proj1 (typed_oblivious_value _ _ H2v)).
      destruct b; cbn.
      * apply (ROIf Σ true (run e1' v) (run e2' v2) (run e1' v) (run e2' v2));
          apply RRefl; eapply lc_open; eauto using oval_lc.
      * apply (ROIf Σ false (run e1' v1) (run e2' v) (run e1' v1) (run e2' v));
          apply RRefl; eapply lc_open; eauto using oval_lc.
  - eapply rtc_r.
    + apply (rtc_pared_Tape Σ (EPair e1 e2) (EPair e1' e2')); try build_lc.
      now apply rtc_pared_Pair.
    + apply RTapePair; eauto using RRefl, core_preserves_woval.
Qed.

Lemma core_rtsc_r Σ (x y z : expr) : rtsc (core Σ) x y -> core Σ y z -> rtsc (core Σ) x z.
Proof. intros. eapply rtc_r; [eassumption|left; eassumption]. Qed.

Lemma core_rtsc_l Σ (x y z : expr) : core Σ x y -> rtsc (core Σ) y z -> rtsc (core Σ) x z.
Proof. intros. eapply rtc_l; [left; eassumption|eassumption]. Qed.

Lemma core_rtsc_out Σ (x y z : expr) : rtsc (core Σ) x y -> core Σ z y -> rtsc (core Σ) x z.
Proof. intros. eapply rtc_r; [eassumption|right; eassumption]. Qed.

Lemma pared_preserves_woval Σ T U :
  woval T -> pared Σ T U -> woval U.
Proof.
  intro Hv. revert U. induction Hv; intros U Hred; inversion Hred; subst; clear_expr_equalities;
    try solve [eapply OWPair; eauto | eapply OWBoxedInj; eauto | now constructor].
  - destruct b; eauto.
  - match goal with H : pared _ (EBoxedLit _) _ |- _ =>
      inversion H; subst; clear_expr_equalities
    end.
    apply OWIf; eauto.
Qed.

Lemma core_rtsc_refl Σ (e : expr) : rtsc (core Σ) e e.
Proof. reflexivity. Qed.

Lemma pared_in_core_rtsc Σ :
  gctx_typing Σ -> forall e e', pared Σ e e' -> rtsc (core Σ) e e'.
Proof.
  intro HG.
  pose proof (parallel_source_lc Σ) as HS.
  pose proof (parallel_preserves_lc Σ HG) as HT.
  induction 1; endpoint_lc HS HT;
   try solve [reflexivity | eapply rtsc_core_once; solve [eapply CRFun; eassumption | eapply CRSec |
       apply CROInj; eassumption | apply CRTapeUnitV | apply CRTapeBoxedLit | apply CRTapeBoxedInj; eassumption]
    | eauto 5 using rtsc_core_Pi, rtsc_core_Abs, rtsc_core_App, rtsc_core_Let, rtsc_core_Sec,
      rtsc_core_If, rtsc_core_Prod, rtsc_core_Pair, rtsc_core_Proj, rtsc_core_Sum, rtsc_core_Inj,
      rtsc_core_Case, rtsc_core_Fold, rtsc_core_Unfold, rtsc_core_Mux, rtsc_core_Tape].
  - eapply core_rtsc_r.
    + apply (rtsc_core_App Σ (EAbs l τ e2) (EAbs l τ e2') e1 e1'); try build_lc.
      apply (rtsc_core_Abs Σ l τ τ e2 e2' L); eauto using core_rtsc_refl.
    + eapply CRApp with (L:=L); eauto using CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_App Σ (EGVar X) (EGVar X) e e'); eauto using LCGVar, core_rtsc_refl.
    + eapply CROADT; eauto using CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_Let Σ e1 e1' e2 e2' L); eauto.
    + eapply CRLet with (L:=L); eauto using CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_Proj Σ b (EPair e1 e2) (EPair e1' e2')); try build_lc.
      now apply rtsc_core_Pair.
    + now apply CRProj; apply CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_Unfold Σ X (EFold X' e) (EFold X' e')); try build_lc.
      now apply rtsc_core_Fold.
    + now apply CRFold; apply CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_If Σ false (ELit b) (ELit b) e1 e1' e2 e2'); eauto using LCLit, core_rtsc_refl.
    + now apply CRIf; apply CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_Case Σ false (EInj false b τ e0) (EInj false b τ e0') e1 e1' e2 e2' L1 L2); try build_lc.
      apply rtsc_core_Inj; eauto using core_rtsc_refl.
    + eapply CRCase with (L1:=L1) (L2:=L2); eauto using CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_Mux Σ (EBoxedLit b) (EBoxedLit b) e1 e1' e2 e2'); eauto using LCBoxedLit, core_rtsc_refl.
    + now apply CRMux; apply CRRefl.
  - eapply core_rtsc_r.
    + apply (rtsc_core_If Σ true (EBoxedLit b) (EBoxedLit b) e1 e1' e2 e2'); eauto using LCBoxedLit, core_rtsc_refl.
    + now apply CROIf; apply CRRefl.
  - destruct (typed_oblivious_value _ _ H0) as [Hv1 Ht1].
    destruct (typed_oblivious_value _ _ H1) as [Hv2 Ht2].
    assert (Hlc0 : lc (EBoxedInj b (ESum true ω1 ω2) v))
      by (apply LCBoxedInj; [now apply OVOSum|assumption]).
    eapply core_rtsc_out.
    + eapply core_rtsc_r.
      * apply (rtsc_core_Case Σ true (EBoxedInj b (ESum true ω1 ω2) v)
          (EBoxedInj b (ESum true ω1 ω2) v) e1 e1' e2 e2' L1 L2);
          eauto using core_rtsc_refl.
      * eapply (CROCase Σ b _ _ _ _ _ _ _ L1 L2); eauto using CRRefl, typed_oblivious_value.
    + destruct b; cbn.
      * eapply (CROIf Σ true); apply CRRefl; eapply lc_open; eauto using oval_lc.
      * eapply (CROIf Σ false); apply CRRefl; eapply lc_open; eauto using oval_lc.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l.
        { eapply CRCgrApp; [eapply (CROIf Σ true); apply CRRefl; assumption|now apply CRRefl]. }
        apply (rtsc_core_App Σ e1 e1' e e'); assumption.
      * eapply (CROIf Σ true); apply CRRefl; now apply LCApp.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l.
        { eapply CRCgrApp; [eapply (CROIf Σ false); apply CRRefl; assumption|now apply CRRefl]. }
        apply (rtsc_core_App Σ e2 e2' e e'); assumption.
      * eapply (CROIf Σ false); apply CRRefl; now apply LCApp.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrSec; eapply (CROIf Σ true); apply CRRefl; assumption|].
        apply (rtsc_core_Sec Σ e1 e1'); assumption.
      * eapply (CROIf Σ true); apply CRRefl; now apply LCSec.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrSec; eapply (CROIf Σ false); apply CRRefl; assumption|].
        apply (rtsc_core_Sec Σ e2 e2'); assumption.
      * eapply (CROIf Σ false); apply CRRefl; now apply LCSec.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l.
        { apply CRCgrIf; [now eapply (CROIf Σ true); apply CRRefl|now apply CRRefl|now apply CRRefl]. }
        apply (rtsc_core_If Σ false e1 e1' e3 e3' e4 e4'); assumption.
      * eapply (CROIf Σ true); apply CRRefl; now apply LCIte.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l.
        { apply CRCgrIf; [now eapply (CROIf Σ false); apply CRRefl|now apply CRRefl|now apply CRRefl]. }
        apply (rtsc_core_If Σ false e2 e2' e3 e3' e4 e4'); assumption.
      * eapply (CROIf Σ false); apply CRRefl; now apply LCIte.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrProj; eapply (CROIf Σ true); apply CRRefl; assumption|].
        apply (rtsc_core_Proj Σ b' e1 e1'); assumption.
      * eapply (CROIf Σ true); apply CRRefl; now apply LCProj.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrProj; eapply (CROIf Σ false); apply CRRefl; assumption|].
        apply (rtsc_core_Proj Σ b' e2 e2'); assumption.
      * eapply (CROIf Σ false); apply CRRefl; now apply LCProj.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l.
        { eapply CRCgrCase with (L1:=L1) (L2:=L2); eauto using CRRefl, CROIf. }
        apply (rtsc_core_Case Σ false e1 e1' e3 e3' e4 e4' L1 L2); eassumption.
      * eapply (CROIf Σ true); apply CRRefl; eapply LCCase with (L1:=L1) (L2:=L2); eassumption.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l.
        { eapply CRCgrCase with (L1:=L1) (L2:=L2); eauto using CRRefl, CROIf. }
        apply (rtsc_core_Case Σ false e2 e2' e3 e3' e4 e4' L1 L2); eassumption.
      * eapply (CROIf Σ false); apply CRRefl; eapply LCCase with (L1:=L1) (L2:=L2); eassumption.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrUnfold; eapply (CROIf Σ true); apply CRRefl; assumption|].
        apply (rtsc_core_Unfold Σ X e1 e1'); assumption.
      * eapply (CROIf Σ true); apply CRRefl; now apply LCUnfold.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrUnfold; eapply (CROIf Σ false); apply CRRefl; assumption|].
        apply (rtsc_core_Unfold Σ X e2 e2'); assumption.
      * eapply (CROIf Σ false); apply CRRefl; now apply LCUnfold.
  - destruct b; cbn.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrTape; eapply (CROIf Σ true); apply CRRefl; assumption|].
        apply (rtsc_core_Tape Σ e1 e1'); assumption.
      * eapply (CRMux Σ true); apply CRRefl; now apply LCTape.
    + eapply core_rtsc_out.
      * eapply core_rtsc_l; [eapply CRCgrTape; eapply (CROIf Σ false); apply CRRefl; assumption|].
        apply (rtsc_core_Tape Σ e2 e2'); assumption.
      * eapply (CRMux Σ false); apply CRRefl; now apply LCTape.
  - eapply core_rtsc_r.
    + apply (rtsc_core_Tape Σ (EPair e1 e2) (EPair e1' e2')); try build_lc.
      now apply rtsc_core_Pair.
    + apply CRTapePair; eauto using CRRefl, pared_preserves_woval.
Qed.

Lemma core_rtc_in_parallel_rtc Σ :
  gctx_typing Σ -> forall e e', rtc (core Σ) e e' -> rtc (pared Σ) e e'.
Proof. intros HG e e' H. induction H; [reflexivity|]. etransitivity; eauto using core_in_parallel_rtc. Qed.

Lemma chain_in_core Σ :
  gctx_typing Σ -> forall e e', conversion_chain Σ e e' -> rtsc (core Σ) e e'.
Proof.
  intros HG e e' H. unfold conversion_chain in H.
  induction H as [e|a d z H1 H2 IH]; [reflexivity|].
  transitivity d; [|exact IH].
  destruct H1; [eauto using pared_in_core_rtsc | symmetry; eauto using pared_in_core_rtsc].
Qed.

Lemma parallel_joinable_in_gctx Σ :
  gctx_typing Σ -> conversion_has_common_reduct Σ.
Proof.
  intros HG e e' H.
  assert (confluent (core Σ)) by (apply diamond_confluent; exact (core_diamond Σ HG)).
  destruct ((proj1 confluent_alt H0) e e' (chain_in_core Σ HG e e' H)) as (p & Hl & Hr).
  exists p. split; eauto using core_rtc_in_parallel_rtc.
Qed.

End ConversionConfluence.

Inductive oblivious_shape (Σ : gctx) : expr -> Prop :=
| OSUnit : oblivious_shape Σ EUnitT
| OSBool : oblivious_shape Σ (EBool true)
| OSProd a c : oblivious_shape Σ a -> oblivious_shape Σ c ->
    oblivious_shape Σ (EProd a c)
| OSSum a c : oblivious_shape Σ a -> oblivious_shape Σ c ->
    oblivious_shape Σ (ESum true a c)
| OSOADT X T body u :
    Σ !! X = Some (DOADT T body) -> lc u ->
    oblivious_shape Σ (EApp (EGVar X) u)
| OSIf l e a c : lc e -> oblivious_shape Σ a -> oblivious_shape Σ c ->
    oblivious_shape Σ (EIte l e a c)
| OSCase e (a c : binder) L (M : aset) : lc e ->
    (forall x, x ∉ L -> oblivious_shape Σ (run a (EFVar x))) ->
    (forall x, x ∉ M -> oblivious_shape Σ (run c (EFVar x))) ->
    oblivious_shape Σ (ECase false e a c)
| OSLet e (a : binder) L : lc e ->
    (forall x, x ∉ L -> oblivious_shape Σ (run a (EFVar x))) ->
    oblivious_shape Σ (ELet e a).

Lemma oblivious_shape_lc Σ e : oblivious_shape Σ e -> lc e.
Proof.
  induction 1; try solve [constructor; eauto using LCGVar | econstructor; eauto using LCGVar].
Qed.

Lemma kinding_oblivious_shape Σ Γ T k :
  kinding Σ Γ T k -> k ⊑ KObliv -> oblivious_shape Σ T.
Proof.
  induction 1; intro Hle; try discriminate;
    try solve [constructor; auto | eapply OSOADT; [eassumption|eapply (proj1 (typing_kinding_lc _)); eassumption]].
  - destruct l; [constructor|discriminate].
  - destruct κ; discriminate.
  - apply OSIf; eauto using eq_refl. eapply (proj1 (typing_kinding_lc _)); eassumption.
  - eapply OSCase with (L:=L1) (M:=L2); eauto using eq_refl.
    eapply (proj1 (typing_kinding_lc _)); eassumption.
  - eapply OSLet with (L:=L); eauto using eq_refl.
    eapply (proj1 (typing_kinding_lc _)); eassumption.
  - apply IHkinding. destruct κ, κ'; simpl in *; try discriminate; reflexivity.
Qed.

Lemma oblivious_shape_subst Σ e :
  oblivious_shape Σ e -> forall x u, lc u -> oblivious_shape Σ (subst_expr x u e).
Proof.
  induction 1; intros z w Hu; repeat progress unfold_subst;
    try solve [constructor; eauto using subst_preserves_lc |
               eapply OSOADT; eauto using subst_preserves_lc].
  all: repeat match goal with
    | SH : (forall y, y ∉ ?L -> oblivious_shape ?S (run ?b (EFVar y))),
      IH : (forall y, y ∉ ?L -> forall z w, lc w ->
          oblivious_shape ?S (run (abstract_atom z (run ?b (EFVar y))) w))
      |- context [under_atom ?z ?b ?w] =>
          let HL := fresh in
          assert (HL : forall y, y ∉ L -> lc (run b (EFVar y)))
            by (intros; eapply oblivious_shape_lc; eauto);
          let M := fresh "M" in let HM := fresh "HM" in
          destruct (subst_open_cofinite b L z w HL Hu) as [M HM];
          let HX := fresh in
          assert (HX : forall y, y ∉ L ∪ M -> oblivious_shape S (run (under_atom z b w) (EFVar y)))
            by (intros y Hy; rewrite HM by set_solver; unfold subst_expr; apply IH; [set_solver|assumption]);
          clear IH
    end.
  all: solve [econstructor; eauto using subst_preserves_lc].
Qed.

Lemma oblivious_shape_open Σ (body : binder) L u :
  (forall x, x ∉ L -> oblivious_shape Σ (run body (EFVar x))) ->
  lc u -> oblivious_shape Σ (run body u).
Proof.
  intros Hbody Hu.
  destruct (abstract_after_read body) as [n Hn].
  destruct (some_fresh L n) as [x [Hx Hlen]].
  rewrite <- (Hn x Hlen).
  exact (oblivious_shape_subst _ _ (Hbody x Hx) x u Hu).
Qed.

Ltac collect_shape_bodies :=
  repeat match goal with
  | Tre : (forall x, x ∉ ?L -> oblivious_shape ?S (run ?a (EFVar x)) ->
       oblivious_shape ?S (run ?c (EFVar x))),
    Sbody : (forall x, x ∉ ?M -> oblivious_shape ?S (run ?a (EFVar x))) |- _ =>
      let SH := fresh in
      assert (SH : forall x, x ∉ L ∪ M -> oblivious_shape S (run c (EFVar x)))
        by (intros; apply Tre; [set_solver|apply Sbody; set_solver]);
      clear Tre
  end.

Ltac shape_case :=
  match goal with
  | H1 : (forall x, x ∉ ?L -> oblivious_shape ?S (run ?a (EFVar x))),
    H2 : (forall x, x ∉ ?M -> oblivious_shape ?S (run ?c (EFVar x)))
    |- oblivious_shape ?S (ECase false _ ?a ?c) =>
      eapply OSCase with (L:=L) (M:=M);
      [eapply parallel_preserves_lc; eassumption | exact H1 | exact H2]
  end.

Lemma oblivious_shape_parallel Σ :
  gctx_typing Σ -> forall a d, pared Σ a d -> oblivious_shape Σ a -> oblivious_shape Σ d.
Proof.
  intros HG.
  pose proof (parallel_preserves_lc Σ HG) as Htarget.
  induction 1; intros Hshape; inversion Hshape; subst; clear_expr_equalities.
  all: collect_shape_bodies.
  all: try solve [assumption | destruct b; eauto using oblivious_shape_open |
    econstructor; eauto using Htarget, LCBoxedLit].
  all: try solve [match goal with
    | D1 : ?S !! ?X = Some (DOADT _ _), D2 : ?S !! ?X = Some (DOADT _ _) |- _ =>
      rewrite D1 in D2; inversion D2; subst;
      let HD := fresh in
      pose proof (map_Forall_lookup_1 _ _ _ _ HG D1) as HD; inversion HD; subst;
      match goal with
      | B : (forall x, x ∉ ?M -> kinding _ _ (run ?body (EFVar x)) KObliv)
        |- oblivious_shape _ (run ?body ?u) =>
          eapply (oblivious_shape_open S body M u);
          [intros; eapply kinding_oblivious_shape; [apply B; assumption|reflexivity]|eauto]
      end
    end].
  all: try solve [match goal with
    | HR : pared ?S (EGVar ?X) _, D : ?S !! ?X = Some (DOADT _ _) |- _ =>
      inversion HR; subst; clear_expr_equalities;
      first [congruence | eapply OSOADT; eauto]
    end].
  all: try solve [eapply OSIf; [constructor| |]; eapply OSIf; eauto].
  all: try solve [shape_case].
  all: try solve [eapply OSIf; [constructor|shape_case|shape_case]].
  all: try solve [match goal with
    | H : (forall x, x ∉ ?L -> oblivious_shape ?S (run ?c (EFVar x)))
      |- oblivious_shape ?S (ELet _ ?c) =>
        eapply OSLet with (L:=L); eauto
    end].
  - eapply (oblivious_shape_open Σ e2' (L ∪ L0)); [eassumption|eapply Htarget; eassumption].
  - apply OSIf; [constructor| |].
    + eapply OSCase with (L:=L1 ∪ L) (M:=L2 ∪ M); [eapply Htarget; eassumption|exact H4|exact H5].
    + eapply OSCase with (L:=L1 ∪ L) (M:=L2 ∪ M); [eapply Htarget; eassumption|exact H4|exact H5].
Qed.

Lemma oblivious_shape_rtc Σ :
  gctx_typing Σ -> forall a d, rtc (pared Σ) a d ->
  oblivious_shape Σ a -> oblivious_shape Σ d.
Proof.
  intros HG a d HR Ha. revert d HR.
  apply (rtc_ind_r (fun e => oblivious_shape Σ e) a); eauto using oblivious_shape_parallel.
Qed.

Lemma oblivious_shape_rigid Σ T h :
  oblivious_shape Σ T -> type_head_of T = Some h ->
  match h with
  | HeadUnit | HeadBool true | HeadSum true => True
  | HeadProduct =>
      exists A B, T = EProd A B /\ oblivious_shape Σ A /\ oblivious_shape Σ B
  | _ => False
  end.
Proof.
  destruct 1; unfold type_head_of; simplify_views; simpl;
    intro E; inversion E; subst; eauto.
Qed.
Lemma oblivious_canonical_in_gctx Σ :
  gctx_typing Σ -> oblivious_canonical Σ.
Proof.
  intro HΣ.
  pose proof (parallel_joinable_in_gctx Σ HΣ) as Hjoin.
  assert (Hrigid : forall T U h, oblivious_shape Σ U ->
      conversion_chain Σ T U -> rigid_head Σ T h ->
      exists V, rtc (pared Σ) T V /\ oblivious_shape Σ V /\
                type_head_of V = Some h).
  { intros T U h HU HC HT.
    destruct (Hjoin _ _ HC) as (V & HTV & HUV).
    exists V. split; [exact HTV|]. split.
    - eapply oblivious_shape_rtc; eassumption.
    - apply (rtc_preserves_head _ _ _ _ HT HTV). }
  unfold oblivious_canonical.
  intros e l T HT.
  assert (Hgen : forall Γ e l T, typing Σ Γ e l T ->
      forall U, oblivious_shape Σ U -> conversion_chain Σ T U -> wval e -> woval e).
  { induction 1; intros U HU HC Hv;
      try solve [inversion Hv; clear_expr_equalities];
      try solve [constructor].
    - assert (Hr : rigid_head Σ (EBool false) (HeadBool false)).
      { unfold rigid_head, type_head_of. rewrite view_EBool. now split. }
      destruct (Hrigid _ _ _ HU HC Hr) as (V & _ & HV & Hhead).
      exact (False_rect _ (oblivious_shape_rigid _ _ _ HV Hhead)).
    - assert (Hr : rigid_head Σ (EPi l2 τ2 τ1) (HeadPi l2)).
      { unfold rigid_head, type_head_of. rewrite view_EPi. now split. }
      destruct (Hrigid _ _ _ HU HC Hr) as (V & _ & HV & Hhead).
      exact (False_rect _ (oblivious_shape_rigid _ _ _ HV Hhead)).
    - assert (Hr : rigid_head Σ (EProd τ1 τ2) HeadProduct).
      { unfold rigid_head, type_head_of. rewrite view_EProd. now split. }
      destruct (Hrigid _ _ _ HU HC Hr) as (V & HR & HV & Hhead).
      destruct (oblivious_shape_rigid _ _ _ HV Hhead)
        as (A & B & E & HA & HB).
      destruct (rtc_from_product _ _ _ _ HR) as (A' & B' & E' & HredA & HredB).
      subst V. clear_expr_equalities. inversion Hv; clear_expr_equalities.
      constructor; [eapply (IHtyping1 A')|eapply (IHtyping2 B')]; eauto using rtc_is_conversion_chain.
    - assert (Hr : rigid_head Σ (ESum false τ1 τ2) (HeadSum false)).
      { unfold rigid_head, type_head_of. rewrite view_ESum. now split. }
      destruct (Hrigid _ _ _ HU HC Hr) as (V & _ & HV & Hhead).
      exact (False_rect _ (oblivious_shape_rigid _ _ _ HV Hhead)).
    - assert (Hr : rigid_head Σ (EGVar X) (HeadADT X)).
      { unfold rigid_head, type_head_of. rewrite view_EGVar. split; eauto. }
      destruct (Hrigid _ _ _ HU HC Hr) as (V & _ & HV & Hhead).
      exact (False_rect _ (oblivious_shape_rigid _ _ _ HV Hhead)).
    - inversion Hv; clear_expr_equalities. constructor; eauto.
    - apply oval_oblivious_weak. exact (proj1 (typed_oblivious_value _ _ H)).
    - eapply IHtyping; [exact HU| |exact Hv].
      etransitivity; [eapply conversion_is_chain; eassumption|exact HC]. }
  intros HK Hv. eapply Hgen; [exact HT|apply kinding_oblivious_shape with (Γ:=∅) (k:=KObliv); [exact HK|reflexivity]|reflexivity|exact Hv].
Qed.

Local Lemma program_progress Σ e T :
  program_typing Σ e T -> val e \/ can_step Σ e.
Proof.
  intros [HΣ HT].
  destruct (progress_from_canonical_forms Σ
    (input_canonical_from_joinability Σ (parallel_joinable_in_gctx Σ HΣ))
    (oblivious_canonical_in_gctx Σ HΣ)) as [Hprogress _].
  destruct (Hprogress ∅ e false T HT eq_refl) as [Hv|Hs].
  - left. eapply safe_weak_is_value; eassumption.
  - now right.
Qed.

Local Lemma soundness_from_preservation Σ :
  (forall e e' l T, typing Σ ∅ e l T -> step Σ e e' -> typing Σ ∅ e' l T) ->
  forall e e' T, program_typing Σ e T -> rtc (step Σ) e e' -> ¬ stuck Σ e'.
Proof.
  intros Hstep e e' T [HΣ HT] Hsteps [Hnf Hnval].
  assert (typing Σ ∅ e' false T) as HT'.
  { eapply (rtc_ind_r (fun u => typing Σ ∅ u false T) e).
    - exact HT.
    - intros y z _ HR HY. eapply Hstep; eassumption.
    - exact Hsteps. }
  destruct (program_progress Σ e' T (conj HΣ HT')) as [Hv|[u Hu]].
  - exact (Hnval Hv).
  - apply Hnf. now exists u.
Qed.

Section DependentFamilyCounterexample.

Local Definition constant_binder (e : expr) : binder := abstract_atom EmptyString e.
Local Definition public_flag : expr := EIte false (ELit true) (ELit true) (ELit true).
Local Definition boolean_function : expr := EAbs false EUnitT (constant_binder (ELit true)).

Local Lemma counterexample_family_lacks_local_closure (family : binder) :
  run family (ELit true) = EPi false EUnitT (constant_binder (EBool false)) ->
  run family public_flag = EPi false EUnitT (constant_binder (EProd EUnitT EUnitT)) ->
  ~ (exists L : aset, forall x, x ∉ L -> lc (run family (EFVar x))).
Proof.
  intros Hliteral Hflag [L Hclosed].
  assert (Hstep : pared ∅ public_flag (ELit true)).
  { apply step_is_parallel.
    - exact (SIf ∅ true (ELit true) (ELit true)).
    - unfold public_flag. constructor; constructor. }
  assert (Hfamily : pared ∅ (run family public_flag) (run family (ELit true))).
  { apply (parallel_open_bodies ∅ family family L).
    - intros k d. rewrite lookup_empty. discriminate.
    - intros x Hx. apply RRefl, Hclosed, Hx.
    - exact Hstep. }
  rewrite Hflag, Hliteral in Hfamily.
  destruct (parallel_from_pi _ _ _ _ _ Hfamily)
    as (A & B & M & Heq & _ & Hcodomain).
  clear_expr_equalities.
  destruct (some_fresh M 0) as [x [Hx _]].
  specialize (Hcodomain x Hx).
  unfold constant_binder in Hcodomain.
  rewrite open_template_EProd, !open_template_EUnitT, open_template_EBool in Hcodomain.
  apply (parallel_preserves_head ∅ _ _ HeadProduct) in Hcodomain.
  - destruct Hcodomain as [Hhead _]. unfold type_head_of in Hhead.
    rewrite view_EBool in Hhead. discriminate.
  - unfold rigid_head, type_head_of. rewrite view_EProd. auto.
Qed.

Local Ltac invert_evaluation_context :=
  try match goal with
  | H : lectx _ |- _ => destruct H
  | H : ectx _ |- _ => destruct H
  end.

Local Lemma boolean_literal_irreducible Σ b e : ~ step Σ (ELit b) e.
Proof.
  intro H. inversion H; subst; invert_evaluation_context; cbn in *; clear_expr_equalities.
Qed.

Local Lemma projection_of_literal_stuck Σ b :
  stuck Σ (EProj true (ELit b)).
Proof.
  split.
  - intros [e H].
    inversion H; subst; invert_evaluation_context; cbn in *; clear_expr_equalities.
    eapply boolean_literal_irreducible; eassumption.
  - intro H. inversion H; clear_expr_equalities.
Qed.

(* If a dependent family could distinguish this flag from both literals in
   this way, the typing rule for dependent conditionals would admit a
   projection of a boolean. *)
Local Lemma dependent_if_family_counterexample (family : binder) :
  (forall b, run family (ELit b) = EPi false EUnitT (constant_binder (EBool false))) ->
  run family public_flag = EPi false EUnitT (constant_binder (EProd EUnitT EUnitT)) ->
  exists e, program_typing ∅ e EUnitT /\
    rtc (step ∅) e (EProj true (ELit true)) /\ stuck ∅ (EProj true (ELit true)).
Proof.
  intros Hliteral Hflag.
  assert (Hg : gctx_typing ∅).
  { unfold gctx_typing. intros k d. rewrite lookup_empty. discriminate. }
  assert (Hflag_typed : typing ∅ ∅ public_flag false (EBool false)).
  { unfold public_flag. eapply (TIfNoDep ∅ ∅ false false false false);
      try apply TLit. reflexivity. }
  assert (Hbranch : forall b, typing ∅ ∅ boolean_function false (run family (ELit b))).
  { intro b. rewrite Hliteral. unfold boolean_function, constant_binder.
    eapply TAbs with (L := ∅).
    - intros. rewrite open_template_ELit, open_template_EBool. apply TLit.
    - apply KUnit. }
  assert (Hfamily : kinding ∅ ∅ (run family public_flag) KMixed).
  { rewrite Hflag. unfold constant_binder.
    eapply KPi with (L := ∅).
    - intros. rewrite open_template_EProd, !open_template_EUnitT. apply KProd; apply KUnit.
    - apply KUnit. }
  assert (Hif : typing ∅ ∅ (EIte false public_flag boolean_function boolean_function) false
      (EPi false EUnitT (constant_binder (EProd EUnitT EUnitT)))).
  { rewrite <- Hflag.
    eapply (TIf ∅ ∅ false false false _ _ _ family KMixed); eauto. }
  exists (EProj true (EApp (EIte false public_flag boolean_function boolean_function) EUnitV)).
  split.
  - split; [exact Hg|].
    apply (TProj ∅ ∅ false true _ EUnitT EUnitT).
    pose proof (TApp ∅ ∅ false false _ EUnitV (constant_binder (EProd EUnitT EUnitT))
      EUnitT Hif (TUnit ∅ ∅)) as H.
    unfold constant_binder in H. rewrite open_template_EProd, !open_template_EUnitT in H.
    exact H.
  - split; [|apply projection_of_literal_stuck].
    eapply rtc_l.
    + eapply (SCtx ∅ (EProj true)); [constructor|].
      eapply (SCtx ∅ (fun f => EApp f EUnitV)); [apply CtxApp1; constructor|].
      eapply (SCtx ∅ (fun e => EIte false e boolean_function boolean_function)); [constructor|].
      exact (SIf ∅ true (ELit true) (ELit true)).
    + eapply rtc_l.
      * eapply (SCtx ∅ (EProj true)); [constructor|].
        eapply (SCtx ∅ (fun f => EApp f EUnitV)); [apply CtxApp1; constructor|].
        exact (SIf ∅ true boolean_function boolean_function).
      * apply rtc_once.
        eapply (SCtx ∅ (EProj true)); [constructor|].
        replace (ELit true) with (run (constant_binder (ELit true)) EUnitV)
          by (unfold constant_binder; now rewrite open_template_ELit).
        unfold boolean_function. apply SApp. constructor.
Qed.

End DependentFamilyCounterexample.

(* The sealed HigherOrder signature admits a countermodel to soundness.
   In that model, opening index 2 at depth 1 can produce a public boolean
   type for a literal argument and a unit product for public_flag. This
   index is out of scope, so scoped substitution and fresh-name opening
   obey the original laws. The family with body EPi false EUnitT and this
   index as its codomain witnesses the two equations in
   dependent_if_family_counterexample. *)
Theorem soundness e Σ τ e' :
  Σ; e ▷ τ ->
  Σ ⊨ e -->* e' ->
  ¬(stuck Σ e').
