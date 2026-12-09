Require Import String Arith Lia Bool List Nat Datatypes.
From Stdlib Require Import Wf_nat.

Require Import terms types subtypes derive.

Set Default Proof Using "Type".

Local Lemma typing_subsumption :
  forall gamma M s, derive gamma M s ->
  forall t, subtype s t -> derive gamma M t.
Proof.
  intros gamma M s H.
  induction H as [gamma x u s Hget Hus | gamma s Hls |
                  gamma M N s u HM IHM HN IHN]; intros t Hst.
  - eapply derive_ref.
    + exact Hget.
    + eapply sub_trans; eassumption.
  - apply derive_node. eapply sub_trans; eassumption.
  - eapply derive_app.
    + apply IHM. apply sub_funty; [apply sub_zero | exact Hst].
    + exact HN.
Qed.

Local Lemma typing_app_inv gamma M N t :
  derive gamma (M @ N) t ->
  exists u, derive gamma M (Funty u t) /\ derive gamma N u.
Proof.
  intro H. inversion H; subst. eauto.
Qed.

Local Lemma typing_stem gamma M t :
  derive gamma M t -> derive gamma (△ @ M) (Stem t).
Proof.
  intro HM.
  eapply derive_app; [apply derive_node, sub_leaf_fun | exact HM].
Qed.

Local Lemma typing_fork gamma M N s t :
  derive gamma M s -> derive gamma N t ->
  derive gamma (△ @ M @ N) (Fork s t).
Proof.
  intros HM HN.
  eapply derive_app; [| exact HN].
  eapply typing_subsumption; [apply typing_stem, HM | apply sub_stem_fun].
Qed.

Local Lemma typing_preservation_from_head
  (pres_k : forall gamma y z t,
      derive gamma (△ @ △ @ y @ z) t -> derive gamma y t)
  (pres_s : forall gamma x y z t,
      derive gamma (△ @ (△ @ x) @ y @ z) t -> derive gamma (x @ z @ (y @ z)) t)
  (pres_leaf : forall gamma w x y t,
      derive gamma (△ @ (△ @ w @ x) @ y @ △) t -> derive gamma w t)
  (pres_stem : forall gamma w x y z t,
      derive gamma (△ @ (△ @ w @ x) @ y @ (△ @ z)) t -> derive gamma (x @ z) t)
  (pres_fork : forall gamma w x y z1 z2 t,
      derive gamma (△ @ (△ @ w @ x) @ y @ (△ @ z1 @ z2)) t ->
      derive gamma (y @ z1 @ z2) t) :
  forall M N, t_red1 M N -> forall gamma t, derive gamma M t -> derive gamma N t.
Proof.
  intros M N Hred.
  induction Hred; intros gamma t Hty.
  - eapply pres_k; exact Hty.
  - eapply pres_s; exact Hty.
  - eapply pres_leaf; exact Hty.
  - eapply pres_stem; exact Hty.
  - eapply pres_fork; exact Hty.
  - destruct (typing_app_inv _ _ _ _ Hty) as [u [HM HN]].
    eapply derive_app; [exact (IHHred _ _ HM) | exact HN].
  - destruct (typing_app_inv _ _ _ _ Hty) as [u [HM HN]].
    eapply derive_app; [exact HM | exact (IHHred _ _ HN)].
Qed.

(* The leaf branch of sub_tree requires covariance of its result body. *)
Local Lemma typing_leaf_branch :
  forall f x u, Body f -> free x (All f) = false ->
    positive true x (f (Var x)) = true ->
    subtype Leaf u ->
    exists gamma M N,
      derive gamma M (f u) /\ t_red1 M N /\
      (derive gamma N (f u) -> subtype (f Leaf) (f u)).
Proof.
  intros f x u Hbody Hfresh Hpositive Hu.
  set (stem_branch := All (fun b => Funty b (f (Stem b)))).
  set (fork_branch := All (fun a => All (fun b => Funty a (Funty b (f (Fork a b)))))).
  set (gamma := (("w"%string, f Leaf) ::
                 ("s"%string, stem_branch) ::
                 ("f"%string, fork_branch) :: nil)).
  set (M := △ @ (△ @ Ref "w"%string @ Ref "s"%string) @ Ref "f"%string @ △).
  assert (Hw : derive gamma (Ref "w"%string) (f Leaf)).
  { eapply derive_ref; [reflexivity | apply sub_zero]. }
  assert (Hs : derive gamma (Ref "s"%string) stem_branch).
  { eapply derive_ref; [reflexivity | apply sub_zero]. }
  assert (Hf : derive gamma (Ref "f"%string) fork_branch).
  { eapply derive_ref; [reflexivity | apply sub_zero]. }
  assert (Hty : derive gamma M (f u)).
  {
    eapply derive_app; [| apply derive_node, Hu].
    eapply typing_subsumption.
    - apply typing_fork; [apply typing_fork; [exact Hw | exact Hs] | exact Hf].
    - eapply sub_tree; eassumption.
  }
  exists gamma, M, (Ref "w"%string).
  split; [exact Hty |].
  split; [apply leaf_red |].
  intro Hresult.
  inversion Hresult as [gamma' y v t Hget Hsub | |]; subst.
  change (Some (f Leaf) = Some v) in Hget.
  injection Hget as Hv. subst v. exact Hsub.
Qed.

Local Lemma preservation_requires_leaf_covariance :
  (forall gamma M ty, derive gamma M ty ->
    forall N, t_red1 M N -> derive gamma N ty) ->
  forall f x u, Body f -> free x (All f) = false ->
    positive true x (f (Var x)) = true ->
    subtype Leaf u -> subtype (f Leaf) (f u).
Proof.
  intros Hpres f x u Hbody Hfresh Hpositive Hu.
  destruct (typing_leaf_branch f x u Hbody Hfresh Hpositive Hu)
    as [gamma [M [N [HM [Hred Hresult]]]]].
  exact (Hresult (Hpres gamma M (f u) HM N Hred)).
Qed.

Local Lemma subtype_preserves_predicate
  (P : dtype -> Prop)
  (P_stem : forall t, P (Stem t))
  (P_fork : forall s t, P (Fork s t))
  (P_fun : forall s t, P (Funty s t))
  (P_asf : forall t, P (Asf t))
  (P_open : forall f, Body f -> forall x, P (All f) <-> P (f (Var x)))
  (P_inst : forall f, Body f -> P (All f) -> forall t, P (f t)) :
  forall s t, subtype s t -> P s -> P t.
Proof.
  intros s t Hsub.
  induction Hsub; intro Hsource;
    try solve [assumption | auto | apply P_stem | apply P_fork |
               apply P_fun | apply P_asf].
  - apply (proj2 (P_open g H0 x)).
    apply IHHsub. apply (proj1 (P_open f H x)). exact Hsource.
  - apply (proj2 (P_open (fun _ => t) (body_const t) 0)).
    exact Hsource.
Qed.

Local Lemma leaf_branch_counterexample
  (P : dtype -> Prop)
  (P_stem : forall t, P (Stem t))
  (P_fork : forall s t, P (Fork s t))
  (P_fun : forall s t, P (Funty s t))
  (P_asf : forall t, P (Asf t))
  (P_open : forall f, Body f -> forall x, P (All f) <-> P (f (Var x)))
  (P_inst : forall f, Body f -> P (All f) -> forall t, P (f t))
  (f : dtype -> dtype) (x : nat)
  (Hbody : Body f) (Hfresh : free x (All f) = false)
  (Hpositive : positive true x (f (Var x)) = true)
  (Hleaf : P (f Leaf))
  (Hfun : ~ P (f (Funty Leaf (Stem Leaf)))) :
  exists gamma M N t,
    derive gamma M t /\ t_red1 M N /\ ~ derive gamma N t.
Proof.
  destruct (typing_leaf_branch _ _ _ Hbody Hfresh Hpositive (sub_leaf_fun Leaf))
    as [gamma [M [N [HM [Hred Hresult]]]]].
  exists gamma, M, N, (f (Funty Leaf (Stem Leaf))).
  split; [exact HM |].
  split; [exact Hred |].
  intro HN.
  apply Hfun.
  eapply subtype_preserves_predicate; eauto.
Qed.

Local Definition leaf_test_body (t : dtype) : dtype :=
  match view t with
  | sl => All (fun _ => Stem Leaf)
  | _ => All (fun _ => Leaf)
  end.

Local Lemma leaf_test_body_refutes_preservation
  (P : dtype -> Prop)
  (P_stem : forall t, P (Stem t))
  (P_fork : forall s t, P (Fork s t))
  (P_fun : forall s t, P (Funty s t))
  (P_asf : forall t, P (Asf t))
  (P_open : forall f, Body f -> forall x, P (All f) <-> P (f (Var x)))
  (P_inst : forall f, Body f -> P (All f) -> forall t, P (f t))
  (P_leaf : ~ P Leaf) :
  Body leaf_test_body ->
  exists gamma M N t,
    derive gamma M t /\ t_red1 M N /\ ~ derive gamma N t.
Proof.
  intro Hbody.
  set (x := fresh (All leaf_test_body)).
  eapply (leaf_branch_counterexample P P_stem P_fork P_fun P_asf
    P_open P_inst leaf_test_body x Hbody).
  - apply fresh_bound, Nat.le_refl.
  - unfold leaf_test_body.
    rewrite view_var.
    rewrite (positive_open x (S x) _ (body_const Leaf)) by lia.
    rewrite positive_node, view_leaf. reflexivity.
  - unfold leaf_test_body.
    rewrite view_leaf.
    apply (proj2 (P_open _ (body_const (Stem Leaf)) 0)).
    apply P_stem.
  - unfold leaf_test_body.
    rewrite view_fun.
    intro HP.
    apply P_leaf.
    exact (proj1 (P_open _ (body_const Leaf) 0) HP).
Qed.

Local Definition replace_opens_quantifier : Prop :=
  forall x u t f, view t = sq f ->
    exists g, Body g /\ replace x u t = All g /\
      forall y, x <> y -> g (Var y) = replace x u (f (Var y)).

Local Lemma replacement_variance_from_opening :
  replace_opens_quantifier ->
  forall x y a b, subtype a b ->
  forall t p, positive p y (replace x (Var y) t) = true ->
    if p then subtype (replace x a t) (replace x b t)
    else subtype (replace x b t) (replace x a t).
Proof.
  intros Hquant x y a b Hab.
  refine (well_founded_induction (well_founded_ltof dtype size)
    (fun t => forall p, positive p y (replace x (Var y) t) = true ->
      if p then subtype (replace x a t) (replace x b t)
      else subtype (replace x b t) (replace x a t)) _).
  intros t IH p Hpositive.
  pose proof (view_smaller t) as Hsize.
  destruct (view t) as [v | f | l r | | s | l r | s] eqn:Hview.
  - rewrite (replace_node x (Var y) t), Hview in Hpositive.
    rewrite (replace_node x a t), (replace_node x b t), Hview.
    destruct (x =? v)%nat.
    + rewrite positive_node, view_var, Nat.eqb_refl in Hpositive.
      destruct p; [exact Hab | discriminate].
    + destruct p; apply sub_zero.
  - destruct (Hquant x a t f Hview) as [fa [Hfa [Ea Oa]]].
    destruct (Hquant x b t f Hview) as [fb [Hfb [Eb Ob]]].
    destruct (Hquant x (Var y) t f Hview) as [fv [Hfv [Ev Ov]]].
    set (z := S (Nat.max (Nat.max x y) (Nat.max (fresh (All fa)) (fresh (All fb))))).
    assert (Hxz : x <> z) by (unfold z; lia).
    assert (Hyz : y <> z) by (unfold z; lia).
    assert (Hfresh_a : free z (All fa) = false).
    { apply fresh_bound. unfold z. lia. }
    assert (Hfresh_b : free z (All fb) = false).
    { apply fresh_bound. unfold z. lia. }
    rewrite Ev, (positive_open y z fv Hfv Hyz), (Ov z Hxz) in Hpositive.
    specialize (IH _ (Hsize z) _ Hpositive).
    rewrite Ea, Eb.
    destruct p; eapply sub_quant with (x := z); try eassumption;
      now rewrite (Oa z Hxz), (Ob z Hxz).
  - rewrite (replace_node x (Var y) t), Hview, positive_node, view_fun in Hpositive.
    apply andb_true_iff in Hpositive as [Hl Hr].
    pose proof (IH l (proj1 Hsize) (negb p) Hl) as IHl.
    pose proof (IH r (proj2 Hsize) p Hr) as IHr.
    rewrite (replace_node x a t), (replace_node x b t), Hview.
    destruct p; apply sub_funty; assumption.
  - rewrite (replace_node x a t), (replace_node x b t), Hview.
    destruct p; apply sub_zero.
  - rewrite (replace_node x (Var y) t), Hview, positive_node, view_stem in Hpositive.
    specialize (IH s Hsize p Hpositive).
    rewrite (replace_node x a t), (replace_node x b t), Hview.
    destruct p; apply sub_stem; assumption.
  - rewrite (replace_node x (Var y) t), Hview, positive_node, view_fork in Hpositive.
    apply andb_true_iff in Hpositive as [Hl Hr].
    pose proof (IH l (proj1 Hsize) p Hl) as IHl.
    pose proof (IH r (proj2 Hsize) p Hr) as IHr.
    rewrite (replace_node x a t), (replace_node x b t), Hview.
    destruct p; apply sub_fork; assumption.
  - rewrite (replace_node x (Var y) t), Hview, positive_node, view_asf in Hpositive.
    specialize (IH s Hsize p Hpositive).
    rewrite (replace_node x a t), (replace_node x b t), Hview.
    destruct p; apply sub_asf; assumption.
Qed.

Local Lemma positive_body_covariance_from_opening :
  replace_opens_quantifier ->
  forall f y, Body f -> positive true y (f (Var y)) = true ->
    forall a b, subtype a b -> subtype (f a) (f b).
Proof.
  intros Hquant f y Hf Hpositive a b Hab.
  destruct (proj1 (body_template f) Hf) as [x [t Htemplate]].
  rewrite Htemplate in Hpositive.
  rewrite (Htemplate a), (Htemplate b).
  exact (replacement_variance_from_opening Hquant x y a b Hab t true Hpositive).
Qed.

Local Lemma typing_k_with_stem_cast :
  subtype Leaf (Stem (Funty Leaf (Funty Leaf Leaf))) ->
  let yy := Ref "y"%string in
  let gamma := (("y"%string, Funty Leaf Leaf) :: nil) in
  derive gamma (△ @ △ @ yy @ △) Leaf /\
  t_red1 (△ @ △ @ yy @ △) yy /\
  (derive gamma yy Leaf -> subtype (Funty Leaf Leaf) Leaf).
Proof.
  intros Hcast yy gamma.
  assert (Harg : derive gamma yy (Funty Leaf Leaf)).
  { eapply derive_ref; [reflexivity | apply sub_zero]. }
  split.
  - eapply derive_app; [| apply derive_node, sub_zero].
    eapply typing_subsumption.
    + apply typing_fork; [apply derive_node, Hcast | exact Harg].
    + apply sub_fork_stem.
  - split; [apply k_red |].
    intro Hresult.
    inversion Hresult as [gamma' y u t Hget Hsub | |]; subst.
    change (Some (Funty Leaf Leaf) = Some u) in Hget.
    injection Hget as Hu. subst u. exact Hsub.
Qed.

Local Lemma stem_cast_from_quantified_body f x :
  Body f ->
  free x (All f) = false ->
  free x (All (fun _ => All (fun _ => Leaf))) = false ->
  f (Var x) = All (fun _ => Leaf) ->
  f Leaf = All (fun _ => Stem (Funty Leaf (Funty Leaf Leaf))) ->
  subtype Leaf (Stem (Funty Leaf (Funty Leaf Leaf))).
Proof.
  intros Hf Hfresh Hconst Hvar Hleaf.
  eapply sub_trans; [apply sub_lift |].
  eapply sub_trans; [apply sub_lift |].
  eapply sub_trans with (ty2 := All f).
  - eapply sub_quant with (x := x); try assumption.
    + apply body_const.
    + rewrite Hvar. apply sub_zero.
  - eapply sub_trans with (ty2 := f Leaf).
    + apply sub_inst. exact Hf.
    + rewrite Hleaf.
      exact (sub_inst (fun _ => Stem (Funty Leaf (Funty Leaf Leaf))) Leaf
        (body_const _)).
Qed.

Local Lemma k_counterexample_from_quantified_body f x :
  Body f ->
  free x (All f) = false ->
  free x (All (fun _ => All (fun _ => Leaf))) = false ->
  f (Var x) = All (fun _ => Leaf) ->
  f Leaf = All (fun _ => Stem (Funty Leaf (Funty Leaf Leaf))) ->
  ~ subtype (Funty Leaf Leaf) Leaf ->
  exists gamma M N t,
    derive gamma M t /\ t_red1 M N /\ ~ derive gamma N t.
Proof.
  intros Hf Hfresh Hconst Hvar Hleaf Hnoarrow.
  pose proof (stem_cast_from_quantified_body f x
    Hf Hfresh Hconst Hvar Hleaf) as Hcast.
  destruct (typing_k_with_stem_cast Hcast) as [HM [Hred Hresult]].
  eexists _, _, _, Leaf.
  split; [exact HM |].
  split; [exact Hred |].
  intro HN. apply Hnoarrow, Hresult, HN.
Qed.

Inductive quantifier_free : dtype -> Prop :=
| qf_var : forall x, quantifier_free (Var x)
| qf_leaf : quantifier_free Leaf
| qf_fun : forall a b, quantifier_free a -> quantifier_free b ->
    quantifier_free (Funty a b)
| qf_stem : forall a, quantifier_free a -> quantifier_free (Stem a)
| qf_fork : forall a b, quantifier_free a -> quantifier_free b ->
    quantifier_free (Fork a b)
| qf_asf : forall a, quantifier_free a -> quantifier_free (Asf a).

Local Lemma quantifier_free_view t : quantifier_free t ->
  match view t with
  | sq _ => False
  | sa a b | sk a b => quantifier_free a /\ quantifier_free b
  | ss a | sf a => quantifier_free a
  | _ => True
  end.
Proof.
  destruct 1; rewrite ?view_var, ?view_leaf, ?view_fun,
    ?view_stem, ?view_fork, ?view_asf; auto.
Qed.

Local Lemma quantifier_free_replacement_variance x y a b :
  subtype a b -> forall t p,
  quantifier_free (replace x (Var y) t) ->
  positive p y (replace x (Var y) t) = true ->
  if p then subtype (replace x a t) (replace x b t)
  else subtype (replace x b t) (replace x a t).
Proof.
  intro Hab.
  refine (well_founded_induction (well_founded_ltof dtype size) _ _).
  intros t IH p Hplain Hpositive.
  pose proof (view_smaller t) as Hsize.
  destruct (view t) as [v | f | l r | | s | l r | s] eqn:Hview;
    try (rewrite (replace_node x a t), (replace_node x b t), Hview).
  - rewrite (replace_node x (Var y) t), Hview in Hpositive.
    destruct (x =? v)%nat; [| destruct p; apply sub_zero].
    rewrite positive_node, view_var, Nat.eqb_refl in Hpositive.
    destruct p; [exact Hab | discriminate].
  - destruct (replace_all_shape x (Var y) t f Hview) as [g Hg].
    pose proof (quantifier_free_view _ Hplain) as Hshape.
    now rewrite Hg in Hshape.
  - rewrite (replace_node x (Var y) t), Hview in Hplain, Hpositive.
    pose proof (quantifier_free_view _ Hplain) as Hshape.
    rewrite view_fun in Hshape.
    rewrite positive_node, view_fun in Hpositive.
    destruct Hshape as [Hpl Hpr].
    apply andb_true_iff in Hpositive as [Hl Hr].
    pose proof (IH l (proj1 Hsize) (negb p) Hpl Hl) as Hleft.
    pose proof (IH r (proj2 Hsize) p Hpr Hr) as Hright.
    destruct p; apply sub_funty; assumption.
  - destruct p; apply sub_zero.
  - rewrite (replace_node x (Var y) t), Hview in Hplain, Hpositive.
    pose proof (quantifier_free_view _ Hplain) as Hshape.
    rewrite view_stem in Hshape.
    rewrite positive_node, view_stem in Hpositive.
    specialize (IH s Hsize p Hshape Hpositive).
    destruct p; apply sub_stem; assumption.
  - rewrite (replace_node x (Var y) t), Hview in Hplain, Hpositive.
    pose proof (quantifier_free_view _ Hplain) as Hshape.
    rewrite view_fork in Hshape.
    rewrite positive_node, view_fork in Hpositive.
    destruct Hshape as [Hpl Hpr].
    apply andb_true_iff in Hpositive as [Hl Hr].
    pose proof (IH l (proj1 Hsize) p Hpl Hl) as Hleft.
    pose proof (IH r (proj2 Hsize) p Hpr Hr) as Hright.
    destruct p; apply sub_fork; assumption.
  - rewrite (replace_node x (Var y) t), Hview in Hplain, Hpositive.
    pose proof (quantifier_free_view _ Hplain) as Hshape.
    rewrite view_asf in Hshape.
    rewrite positive_node, view_asf in Hpositive.
    specialize (IH s Hsize p Hshape Hpositive).
    destruct p; apply sub_asf; assumption.
Qed.

Local Lemma quantifier_free_body_covariance f y a b :
  Body f -> quantifier_free (f (Var y)) ->
  positive true y (f (Var y)) = true ->
  subtype a b -> subtype (f a) (f b).
Proof.
  intros Hbody Hplain Hpositive Hab.
  destruct (proj1 (body_template f) Hbody) as [x [t Htemplate]].
  rewrite Htemplate in Hplain, Hpositive.
  rewrite (Htemplate a), (Htemplate b).
  exact (quantifier_free_replacement_variance x y a b Hab t true Hplain Hpositive).
Qed.

Local Lemma typing_leaf_result_quantifier_free gamma w f x u :
  derive gamma w (f Leaf) ->
  derive gamma △ u ->
  Body f ->
  quantifier_free (f (Var x)) ->
  positive true x (f (Var x)) = true ->
  derive gamma w (f u).
Proof.
  intros Hw Hnode Hbody Hplain Hpositive.
  inversion Hnode as [| gamma' v Hleaf |]; subst.
  apply (typing_subsumption _ _ _ Hw).
  exact (quantifier_free_body_covariance f x Leaf u Hbody Hplain Hpositive Hleaf).
Qed.

Theorem reduction_preserves_typing:
  forall gamma M ty, derive gamma M ty -> forall N, t_red1 M N -> derive gamma N ty.
