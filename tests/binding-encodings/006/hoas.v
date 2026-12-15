Require Import Metalib.Metatheory Rules.
Import Core Core.Syntax.
Fail Check Core.Syntax.Q.

Example one_fresh_sample f g x :
  Body f -> Body g -> fresh (All f) <= x -> fresh (All g) <= x ->
  f (Var x) = g (Var x) -> All f = All g.
Proof.
  intros F G Hf Hg E. apply all_ext; intro u.
  rewrite <- (replace_fresh_open f x F Hf u), <- (replace_fresh_open g x G Hg u), E.
  reflexivity.
Qed.
Print Assumptions one_fresh_sample.

Example identity_mu : type (typ_mu (fun x=>x)).
Proof. apply type_mu with (L:={}); [apply body_id|intros; constructor]. Qed.

Example quick_mu_identity : Sub Pos Eq emp nil (typ_mu (fun x=>x)) (typ_mu (fun x=>x)).
Proof. eapply Sa_rec_eq_notin with (L:={}); [apply body_id|apply body_id|].
 intros; apply Sa_fvar_pos; [constructor; [constructor|fsetdec]|auto].
Qed.

Example open_negative x : Sub Pos Eq (singleton x) ((x,bind_sub Neg)::nil)
 (typ_mu (fun _=>typ_fvar x)) (typ_mu (fun _=>typ_fvar x)).
Proof. eapply Sa_rec_eq_notin with (L:={{x}}); [apply body_const|apply body_const|].
 intros y Hy. apply Sa_fvar_neg; [constructor; [constructor; [constructor|fsetdec]|simpl_env; fsetdec]|auto].
Qed.

Lemma no_loose_leaf t : type t -> forall i, view t <> sv i.
Proof. intros H; destruct H; intro i; unfold typ_top,typ_nat,typ_fvar,typ_arrow,typ_mu.
 all: try (rewrite view_const; discriminate); try (rewrite view_fun; discriminate).
 match goal with H: is_body ?f |- _ => destruct (view_all f H) as [g [E _]]; rewrite E; discriminate end.
Qed.
Print Assumptions quick_mu_identity.

(* The recursive variable occurs negatively. Its temporary label must vanish
   from the final evidence; the free outer variable must remain. *)
Example recursive_evidence_keeps_only_the_outer_label (y binder:atom) (D:binder<>y) :
  Sub Pos Eq (singleton y) ((y,bind_sub Pos)::nil)
    (typ_mu (fun x => typ_arrow x (typ_fvar y))) (typ_mu (fun x => typ_arrow x (typ_fvar y))).
Proof.
  eapply Sa_evs_proper.
  - eapply Sa_rec_eq_in with (L:={{y}}) (evs:={}).
    all: try solve [apply body_fun; [apply body_id|apply body_const]].
    intros x Hx. 
    assert (Env : wf_env ((x,bind_sub Pos)::(y,bind_sub Pos)::nil)).
    { constructor; [constructor; [constructor|fsetdec]|simpl_env; fsetdec]. }
    eapply Sa_evs_proper.
    + eapply Sa_arrow with (cm1:=Eq) (cm2:=Eq).
      * apply Sa_fvar_neg; [exact Env|auto].
      * apply Sa_fvar_pos; [exact Env|auto].
      * reflexivity.
    + unfold emp. fsetdec.
  - unfold fv_tt, typ_mu, typ_arrow, typ_fvar, typ_loose.
  rewrite (support_mu _ (Var 0)), support_arr, support_var, support_const; cbn.
  2: apply body_fun; [apply body_id | apply body_const].
  2: apply support_var.
    fsetdec.
Qed.
Print Assumptions recursive_evidence_keeps_only_the_outer_label.

Require Import PosVar.

Example amber_tracks_both_polarities (x:atom) :
  let t := typ_mu (fun u => typ_arrow (typ_fvar x) u) in
  posvar Neg x t t.
Proof.
  cbv zeta. apply pos_rec with (L:={}); try (apply body_fun; [apply body_const|apply body_id]).
  - intros y Hy. apply pos_arrow; [apply pos_fvar_x|apply pos_fvar_y; fsetdec].
  - intros y Hy. apply pos_arrow; [apply pos_fvar_y; fsetdec|apply pos_fvar_x].
Qed.
Print Assumptions amber_tracks_both_polarities.

(* Regression: opening an outer binder under a renamed label cannot
   rearrange the arrow inside an inner binder (the parity countermodel). *)
Example nested_opening_preserves_arrow r f c h a b :
  Body f -> Body h ->
  (forall d, List.In d (support (All f)) -> r d = d) ->
  f (Const c) = All h ->
  (forall u, h u = Funty (a u) (b u)) ->
  exists k, Body k /\ f (Const (r c)) = All k /\
    forall u, k (rename_labels r u) =
      Funty (rename_labels r (a u)) (rename_labels r (b u)).
Proof.
  intros F H Fixed Open Arrow.
  destruct (rename_all r f F) as [g [G [Eg Og]]].
  rewrite (rename_fixed _ _ Fixed) in Eg.
  pose proof (all_inj _ _ F G Eg) as FG.
  destruct (rename_all r h H) as [k [K [Ek Ok]]].
  exists k; split; [exact K|]. split.
  - rewrite (FG (Const (r c))), <- rename_const, <- Og, Open. exact Ek.
  - intro u. now rewrite <- Ok, Arrow, rename_fun.
Qed.
Print Assumptions nested_opening_preserves_arrow.
