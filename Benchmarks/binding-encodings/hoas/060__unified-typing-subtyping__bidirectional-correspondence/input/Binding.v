From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.

Inductive shape (E:Set) : Type :=
 | v_trm_star
 | v_trm_top
 | v_trm_dangling (i:nat)
 | v_trm_var_f (x:nat)
 | v_trm_app (a:E) (b:E)
 | v_trm_abs (a:E) (b:E) (body:(E -> E))
 | v_trm_prod (a:E) (b:E) (body:(E -> E))
 | v_trm_castup (a:E) (b:E)
 | v_trm_castdn (a:E)
 | v_trm_anno (a:E) (b:E).
Arguments v_trm_star {E}.
Arguments v_trm_top {E}.
Arguments v_trm_dangling {E}.
Arguments v_trm_var_f {E}.
Arguments v_trm_app {E}.
Arguments v_trm_abs {E}.
Arguments v_trm_prod {E}.
Arguments v_trm_castup {E}.
Arguments v_trm_castdn {E}.
Arguments v_trm_anno {E}.

Definition tag {E} (v:shape E) : nat := match v with
 | v_trm_star => 0
 | v_trm_top => 1
 | v_trm_dangling _ => 2
 | v_trm_var_f _ => 3
 | v_trm_app _ _ => 4
 | v_trm_abs _ _ _ => 5
 | v_trm_prod _ _ _ => 6
 | v_trm_castup _ _ => 7
 | v_trm_castdn _ => 8
 | v_trm_anno _ _ => 9
 end.

(* The interface exposes terms and ordinary Rocq functions as binders.
   Body singles out the functions denoted by an object-language body. *)
Module Type HOAS.
Parameter trm : Set.
Parameter Body : (trm -> trm) -> Prop.
Parameter from_atom : nat -> trm -> trm -> trm.
Parameter view : trm -> shape trm.
Parameter height names_bound : trm -> nat.
Parameter trm_star : trm.
Parameter trm_top : trm.
Parameter trm_dangling : nat -> trm.
Parameter trm_var_f : nat -> trm.
Parameter trm_app : trm -> trm -> trm.
Parameter trm_abs : trm -> trm -> (trm -> trm) -> trm.
Parameter trm_prod : trm -> trm -> (trm -> trm) -> trm.
Parameter trm_castup : trm -> trm -> trm.
Parameter trm_castdn : trm -> trm.
Parameter trm_anno : trm -> trm -> trm.
Definition pack (v:shape trm) := match v with
 | v_trm_star => trm_star
 | v_trm_top => trm_top
 | v_trm_dangling i => trm_dangling i
 | v_trm_var_f x => trm_var_f x
 | v_trm_app a b => trm_app a b
 | v_trm_abs a b body => trm_abs a b body
 | v_trm_prod a b body => trm_prod a b body
 | v_trm_castup a b => trm_castup a b
 | v_trm_castdn a => trm_castdn a
 | v_trm_anno a b => trm_anno a b
 end.
Parameter view_trm_star : view (trm_star) = v_trm_star.
Parameter view_trm_top : view (trm_top) = v_trm_top.
Parameter view_trm_dangling : forall (i:nat), view (trm_dangling i) = v_trm_dangling i.
Parameter view_trm_var_f : forall (x:nat), view (trm_var_f x) = v_trm_var_f x.
Parameter view_trm_app : forall (a:trm) (b:trm), view (trm_app a b) = v_trm_app a b.
Parameter view_trm_abs : forall (a:trm) (b:trm) (body:(trm -> trm)), Body body -> exists g, Body g /\ view (trm_abs a b body) = v_trm_abs a b g /\ forall u, g u = body u.
Parameter view_trm_prod : forall (a:trm) (b:trm) (body:(trm -> trm)), Body body -> exists g, Body g /\ view (trm_prod a b body) = v_trm_prod a b g /\ forall u, g u = body u.
Parameter view_trm_castup : forall (a:trm) (b:trm), view (trm_castup a b) = v_trm_castup a b.
Parameter view_trm_castdn : forall (a:trm), view (trm_castdn a) = v_trm_castdn a.
Parameter view_trm_anno : forall (a:trm) (b:trm), view (trm_anno a b) = v_trm_anno a b.
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=from_atom x t u.
Parameter body_id : Body (fun u=>u).
Parameter body_var : forall x,Body (fun _=>trm_var_f x).
Parameter body_app : forall f g, Body f -> Body g -> Body (fun u=>trm_app (f u) (g u)).
Parameter body_uniform : forall f, Body f -> (forall u, f u=u) \/ (forall u v, tag (view (f u))=tag (view (f v))).
Parameter pack_view : forall t,pack (view t)=t.
Parameter view_bodies : forall t, match view t with v_trm_abs _ _ f | v_trm_prod _ _ f => Body f | _=>True end.
Parameter height_children : forall t, match view t with
 | v_trm_abs a b f | v_trm_prod a b f => height a < height t /\ height b < height t /\ forall x,height (f (trm_var_f x)) < height t
 | v_trm_app a b | v_trm_castup a b | v_trm_anno a b => height a < height t /\ height b < height t
 | v_trm_castdn a => height a < height t | _=>True end.
Parameter names_view : forall t, names_bound t = match view t with
 | v_trm_var_f x => x
 | v_trm_app a b | v_trm_castup a b | v_trm_anno a b => Nat.max (names_bound a) (names_bound b)
 | v_trm_abs a b f | v_trm_prod a b f =>
     Nat.max (Nat.max (names_bound a) (names_bound b)) (names_bound (f trm_star))
 | v_trm_castdn a => names_bound a | _ => 0 end.
Parameter height_pos : forall t,0 < height t.
Parameter fresh_eta : forall f x, Body f -> names_bound (f trm_star) < x -> forall u, from_atom x (f (trm_var_f x)) u=f u.
Parameter abs_ext : forall a A f g,(forall u,f u=g u)->trm_abs a A f=trm_abs a A g.
Parameter prod_ext : forall a A f g,(forall u,f u=g u)->trm_prod a A f=trm_prod a A g.
Parameter from_var : forall x y u, from_atom x (trm_var_f y) u = if Nat.eqb x y then u else trm_var_f y.
Parameter from_app : forall x a b u, from_atom x (trm_app a b) u=trm_app (from_atom x a u) (from_atom x b u).
Parameter from_star : forall x u, from_atom x trm_star u = trm_star.
Parameter from_top : forall x u, from_atom x trm_top u = trm_top.
Parameter scoped : nat -> trm -> Prop.
Parameter scoped_view : forall k t, scoped k t <-> match view t with
 | v_trm_dangling i => i < k
 | v_trm_abs a b f | v_trm_prod a b f =>
     scoped k a /\ scoped k b /\ forall x, scoped (S k) (f (trm_var_f x))
 | v_trm_app a b | v_trm_castup a b | v_trm_anno a b =>
     scoped k a /\ scoped k b
 | v_trm_castdn a => scoped k a
 | _ => True
 end.
Parameter from_prod : forall x y A B e u,
  x <> y -> scoped 0 e -> names_bound u < y ->
  from_atom x (trm_prod A B (from_atom y e)) u =
    trm_prod (from_atom x A u) (from_atom x B u) (from_atom y (from_atom x e u)).
Parameter from_abs : forall x y A B e u,
  x <> y -> scoped 0 e -> names_bound u < y ->
  from_atom x (trm_abs A B (from_atom y e)) u =
    trm_abs (from_atom x A u) (from_atom x B u) (from_atom y (from_atom x e u)).
Parameter body_star : Body (fun _=>trm_star).
Parameter body_anno : forall f g,Body f -> Body g -> Body (fun u=>trm_anno (f u) (g u)).
Parameter subst_trm_castdn : forall x u a, from_atom x (trm_castdn a) u = trm_castdn (from_atom x a u).
Parameter subst_trm_castup : forall x u a b, from_atom x (trm_castup a b) u = trm_castup (from_atom x a u) (from_atom x b u).
Parameter subst_trm_anno : forall x u a b, from_atom x (trm_anno a b) u = trm_anno (from_atom x a u) (from_atom x b u).
End HOAS.
Module Export Syntax : HOAS.
Inductive raw : Set :=
 | r_trm_star
 | r_trm_top
 | r_trm_dangling (i:nat)
 | r_trm_var_f (x:nat)
 | r_trm_app (a:raw) (b:raw)
 | r_trm_abs (a:raw) (b:raw) (body:raw)
 | r_trm_prod (a:raw) (b:raw) (body:raw)
 | r_trm_castup (a:raw) (b:raw)
 | r_trm_castdn (a:raw)
 | r_trm_anno (a:raw) (b:raw).
Definition trm := raw.
Fixpoint at_depth k (u t:raw) {struct t} : raw := match t with
 | r_trm_star => r_trm_star
 | r_trm_top => r_trm_top
 | r_trm_dangling i => if Nat.eqb k i then u else r_trm_dangling i
 | r_trm_var_f x => r_trm_var_f x
 | r_trm_app a b => r_trm_app (at_depth k u a) (at_depth k u b)
 | r_trm_abs a b body => r_trm_abs (at_depth k u a) (at_depth k u b) (at_depth (S k) u body)
 | r_trm_prod a b body => r_trm_prod (at_depth k u a) (at_depth k u b) (at_depth (S k) u body)
 | r_trm_castup a b => r_trm_castup (at_depth k u a) (at_depth k u b)
 | r_trm_castdn a => r_trm_castdn (at_depth k u a)
 | r_trm_anno a b => r_trm_anno (at_depth k u a) (at_depth k u b)
 end.
Fixpoint close k x (t:raw) {struct t} : raw := match t with
 | r_trm_star => r_trm_star
 | r_trm_top => r_trm_top
 | r_trm_dangling i => r_trm_dangling i
 | r_trm_var_f x0 => if Nat.eqb x x0 then r_trm_dangling k else r_trm_var_f x0
 | r_trm_app a b => r_trm_app (close k x a) (close k x b)
 | r_trm_abs a b body => r_trm_abs (close k x a) (close k x b) (close (S k) x body)
 | r_trm_prod a b body => r_trm_prod (close k x a) (close k x b) (close (S k) x body)
 | r_trm_castup a b => r_trm_castup (close k x a) (close k x b)
 | r_trm_castdn a => r_trm_castdn (close k x a)
 | r_trm_anno a b => r_trm_anno (close k x a) (close k x b)
 end.
Fixpoint names_bound (t:raw) := match t with
 | r_trm_star => 0
 | r_trm_top => 0
 | r_trm_dangling i => 0
 | r_trm_var_f x => x
 | r_trm_app a b => (Nat.max (Nat.max 0 (names_bound a)) (names_bound b))
 | r_trm_abs a b body => (Nat.max (Nat.max (Nat.max 0 (names_bound a)) (names_bound b)) (names_bound body))
 | r_trm_prod a b body => (Nat.max (Nat.max (Nat.max 0 (names_bound a)) (names_bound b)) (names_bound body))
 | r_trm_castup a b => (Nat.max (Nat.max 0 (names_bound a)) (names_bound b))
 | r_trm_castdn a => (Nat.max 0 (names_bound a))
 | r_trm_anno a b => (Nat.max (Nat.max 0 (names_bound a)) (names_bound b))
 end.
Fixpoint height (t:raw) := match t with
 | r_trm_star => S 0
 | r_trm_top => S 0
 | r_trm_dangling i => S 0
 | r_trm_var_f x => S 0
 | r_trm_app a b => S (Nat.add (Nat.add 0 (height a)) (height b))
 | r_trm_abs a b body => S (Nat.add (Nat.add (Nat.add 0 (height a)) (height b)) (height body))
 | r_trm_prod a b body => S (Nat.add (Nat.add (Nat.add 0 (height a)) (height b)) (height body))
 | r_trm_castup a b => S (Nat.add (Nat.add 0 (height a)) (height b))
 | r_trm_castdn a => S (Nat.add 0 (height a))
 | r_trm_anno a b => S (Nat.add (Nat.add 0 (height a)) (height b))
 end.
Lemma probe : forall w k,names_bound (at_depth k r_trm_star w)=names_bound w.
Proof. induction w; intros; cbn; try destruct (k =? i); try reflexivity;
 repeat match goal with IH : forall k:nat, _ = _ |- _ => progress rewrite IH end; reflexivity. Qed.
Lemma open_size : forall w k x,height (at_depth k (r_trm_var_f x) w)=height w.
Proof. induction w; intros; cbn; try destruct (k =? i); try reflexivity;
 repeat match goal with IH : forall k x:nat, _ = _ |- _ => progress rewrite IH end; reflexivity. Qed.
Lemma cancel : forall w k x,names_bound w < x -> close k x (at_depth k (r_trm_var_f x) w)=w.
Proof. induction w; intros; cbn in *; try reflexivity;
 try solve [f_equal; match goal with IH : forall k x:nat, _ -> _ = ?w |- _ = ?w => apply IH; lia end].
 - destruct (k =? i) eqn:E; cbn; [rewrite Nat.eqb_refl; apply Nat.eqb_eq in E; subst|]; reflexivity.
 - destruct (x0 =? x) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity].
Qed.
Definition inst w u := at_depth 0 u w.
Definition Body (f:trm->trm) := exists w,forall u,f u=inst w u.
Definition quote (f:trm->trm) :=
 let x:=S (names_bound (f r_trm_star)) in close 0 x (f (r_trm_var_f x)).
Lemma quote_ext f g : (forall u,f u=g u)->quote f=quote g.
Proof. intros H; unfold quote; repeat rewrite H; reflexivity. Qed.
Lemma quote_inst w : quote (inst w)=w.
Proof. unfold quote,inst; rewrite probe; apply cancel; lia. Qed.
Definition from_atom x t u := inst (close 0 x t) u.
Definition trm_star := r_trm_star.
Definition trm_top := r_trm_top.
Definition trm_dangling (i:nat) := r_trm_dangling i.
Definition trm_var_f (x:nat) := r_trm_var_f x.
Definition trm_app (a:trm) (b:trm) := r_trm_app a b.
Definition trm_abs (a:trm) (b:trm) (body:(trm -> trm)) := r_trm_abs a b (quote body).
Definition trm_prod (a:trm) (b:trm) (body:(trm -> trm)) := r_trm_prod a b (quote body).
Definition trm_castup (a:trm) (b:trm) := r_trm_castup a b.
Definition trm_castdn (a:trm) := r_trm_castdn a.
Definition trm_anno (a:trm) (b:trm) := r_trm_anno a b.
Definition view (t:trm) : shape trm := match t with
 | r_trm_star => v_trm_star
 | r_trm_top => v_trm_top
 | r_trm_dangling i => v_trm_dangling i
 | r_trm_var_f x => v_trm_var_f x
 | r_trm_app a b => v_trm_app a b
 | r_trm_abs a b body => v_trm_abs a b (inst body)
 | r_trm_prod a b body => v_trm_prod a b (inst body)
 | r_trm_castup a b => v_trm_castup a b
 | r_trm_castdn a => v_trm_castdn a
 | r_trm_anno a b => v_trm_anno a b
 end.
Definition pack (v:shape trm) := match v with
 | v_trm_star => trm_star
 | v_trm_top => trm_top
 | v_trm_dangling i => trm_dangling i
 | v_trm_var_f x => trm_var_f x
 | v_trm_app a b => trm_app a b
 | v_trm_abs a b body => trm_abs a b body
 | v_trm_prod a b body => trm_prod a b body
 | v_trm_castup a b => trm_castup a b
 | v_trm_castdn a => trm_castdn a
 | v_trm_anno a b => trm_anno a b
 end.
Lemma view_trm_star : view (trm_star) = v_trm_star.
Proof. intros; reflexivity. Qed.
Lemma view_trm_top : view (trm_top) = v_trm_top.
Proof. intros; reflexivity. Qed.
Lemma view_trm_dangling : forall (i:nat), view (trm_dangling i) = v_trm_dangling i.
Proof. intros; reflexivity. Qed.
Lemma view_trm_var_f : forall (x:nat), view (trm_var_f x) = v_trm_var_f x.
Proof. intros; reflexivity. Qed.
Lemma view_trm_app : forall (a:trm) (b:trm), view (trm_app a b) = v_trm_app a b.
Proof. intros; reflexivity. Qed.
Lemma view_trm_abs : forall (a:trm) (b:trm) (body:(trm -> trm)), Body body -> exists g, Body g /\ view (trm_abs a b body) = v_trm_abs a b g /\ forall u, g u = body u.
Proof. intros; exists (inst (quote body)); split; [eexists; reflexivity|]. split; [reflexivity|]. destruct H as [w Hw]; unfold trm_abs; intro u; rewrite (quote_ext _ _ Hw), quote_inst, Hw; reflexivity. Qed.
Lemma view_trm_prod : forall (a:trm) (b:trm) (body:(trm -> trm)), Body body -> exists g, Body g /\ view (trm_prod a b body) = v_trm_prod a b g /\ forall u, g u = body u.
Proof. intros; exists (inst (quote body)); split; [eexists; reflexivity|]. split; [reflexivity|]. destruct H as [w Hw]; unfold trm_prod; intro u; rewrite (quote_ext _ _ Hw), quote_inst, Hw; reflexivity. Qed.
Lemma view_trm_castup : forall (a:trm) (b:trm), view (trm_castup a b) = v_trm_castup a b.
Proof. intros; reflexivity. Qed.
Lemma view_trm_castdn : forall (a:trm), view (trm_castdn a) = v_trm_castdn a.
Proof. intros; reflexivity. Qed.
Lemma view_trm_anno : forall (a:trm) (b:trm), view (trm_anno a b) = v_trm_anno a b.
Proof. intros; reflexivity. Qed.
Lemma body_template : forall f, Body f <-> exists x t, forall u,f u=from_atom x t u.
Proof. intros f; split; [intros [w Hw]|intros [x [t Ht]]].
 - exists (S (names_bound w)), (inst w (r_trm_var_f (S (names_bound w)))); intros u; rewrite Hw; unfold from_atom,inst; rewrite cancel by lia; reflexivity.
 - exists (close 0 x t); exact Ht. Qed.
Lemma body_id : Body (fun u=>u).
Proof. exists (r_trm_dangling 0); reflexivity. Qed.
Lemma body_var : forall x,Body (fun _=>trm_var_f x).
Proof. intro; exists (r_trm_var_f x); reflexivity. Qed.
Lemma body_app : forall f g, Body f -> Body g -> Body (fun u=>trm_app (f u) (g u)).
Proof. intros f g [a Ha] [b Hb]; exists (r_trm_app a b); intro u; rewrite Ha,Hb; reflexivity. Qed.
Lemma body_uniform : forall f, Body f -> (forall u, f u=u) \/ (forall u v, tag (view (f u))=tag (view (f v))).
Proof. intros f [w Hw]; destruct w; try (right; intros; repeat rewrite Hw; reflexivity). destruct i; [left|right]; intros; repeat rewrite Hw; reflexivity. Qed.
Lemma pack_view : forall t,pack (view t)=t.
Proof. destruct t; cbn; unfold trm_abs,trm_prod; try rewrite quote_inst; reflexivity. Qed.
Lemma view_bodies : forall t, match view t with v_trm_abs _ _ f | v_trm_prod _ _ f => Body f | _=>True end.
Proof. destruct t; cbn; try exact I; eexists; reflexivity. Qed.
Lemma height_children : forall t, match view t with
 | v_trm_abs a b f | v_trm_prod a b f => height a < height t /\ height b < height t /\ forall x,height (f (trm_var_f x)) < height t
 | v_trm_app a b | v_trm_castup a b | v_trm_anno a b => height a < height t /\ height b < height t
 | v_trm_castdn a => height a < height t | _=>True end.
Proof. destruct t; cbn; try exact I; repeat split; intros; unfold inst,trm_var_f; try rewrite open_size; lia. Qed.
Lemma names_view : forall t, names_bound t = match view t with
 | v_trm_var_f x => x
 | v_trm_app a b | v_trm_castup a b | v_trm_anno a b => Nat.max (names_bound a) (names_bound b)
 | v_trm_abs a b f | v_trm_prod a b f =>
     Nat.max (Nat.max (names_bound a) (names_bound b)) (names_bound (f trm_star))
 | v_trm_castdn a => names_bound a | _ => 0 end.
Proof. destruct t; cbn; unfold inst,trm_star; try rewrite probe; reflexivity. Qed.
Lemma height_pos : forall t,0 < height t.
Proof. destruct t; cbn; lia. Qed.
Lemma fresh_eta : forall f x, Body f -> names_bound (f trm_star) < x -> forall u, from_atom x (f (trm_var_f x)) u=f u.
Proof. intros f x [w H] Fresh u. rewrite H in Fresh; unfold inst,trm_star in Fresh; rewrite probe in Fresh. rewrite !H; unfold from_atom,inst; rewrite cancel by exact Fresh; reflexivity. Qed.
Lemma abs_ext : forall a A f g,(forall u,f u=g u)->trm_abs a A f=trm_abs a A g.
Proof. intros; unfold trm_abs; rewrite (quote_ext f g H); reflexivity. Qed.
Lemma prod_ext : forall a A f g,(forall u,f u=g u)->trm_prod a A f=trm_prod a A g.
Proof. intros; unfold trm_prod; rewrite (quote_ext f g H); reflexivity. Qed.
Lemma from_var : forall x y u, from_atom x (trm_var_f y) u = if Nat.eqb x y then u else trm_var_f y.
Proof. intros; unfold from_atom, trm_var_f, inst; cbn; destruct (x =? y); reflexivity. Qed.
Lemma from_app : forall x a b u, from_atom x (trm_app a b) u=trm_app (from_atom x a u) (from_atom x b u).
Proof. reflexivity. Qed.
Lemma body_star : Body (fun _=>trm_star).
Proof. exists r_trm_star; reflexivity. Qed.
Lemma body_anno : forall f g,Body f -> Body g -> Body (fun u=>trm_anno (f u) (g u)).
Proof. intros f g [a H] [b K]; exists (r_trm_anno a b); intro; rewrite H,K; reflexivity. Qed.
Lemma from_star x u : from_atom x trm_star u = trm_star.
Proof. reflexivity. Qed.
Lemma from_top x u : from_atom x trm_top u = trm_top.
Proof. reflexivity. Qed.

Fixpoint scoped (k:nat) (t:raw) : Prop := match t with
 | r_trm_dangling i => i < k
 | r_trm_abs a b t | r_trm_prod a b t => scoped k a /\ scoped k b /\ scoped (S k) t
 | r_trm_app a b | r_trm_castup a b | r_trm_anno a b => scoped k a /\ scoped k b
 | r_trm_castdn a => scoped k a
 | _ => True
 end.
Local Lemma scoped_open_name e : forall d k x, d < k ->
  scoped k e <-> scoped k (at_depth d (trm_var_f x) e).
Proof.
  induction e; intros d k z Hdk; simpl; try reflexivity.
  { destruct (d =? i) eqn:E; simpl; try reflexivity.
    apply Nat.eqb_eq in E; subst i; tauto. }
  all: repeat match goal with
    | H : forall d k x, d < k -> _ <-> _ |- context [scoped ?j (at_depth ?i (trm_var_f ?x) _)] =>
        progress rewrite <- (H i j x) by lia
    end; reflexivity.
Qed.
Lemma scoped_view k t : scoped k t <-> match view t with
 | v_trm_dangling i => i < k
 | v_trm_abs a b f | v_trm_prod a b f =>
     scoped k a /\ scoped k b /\ forall x, scoped (S k) (f (trm_var_f x))
 | v_trm_app a b | v_trm_castup a b | v_trm_anno a b =>
     scoped k a /\ scoped k b
 | v_trm_castdn a => scoped k a
 | _ => True
 end.
Proof.
  destruct t; simpl; try reflexivity; unfold inst;
  rewrite (scoped_open_name t3 0 (S k) 0) by lia;
  split; intros [a [b H]]; repeat split; auto;
  intro z; rewrite <- (scoped_open_name t3 0 (S k) z), (scoped_open_name t3 0 (S k) 0) by lia; exact H.
Qed.

Local Lemma close_above_bound e : forall k y, names_bound e < y -> close k y e = e.
Proof.
  induction e; intros; simpl in *; try reflexivity.
  { destruct (y =? x) eqn:E; [apply Nat.eqb_eq in E; subst; lia|reflexivity]. }
  all: f_equal; match goal with H : forall _ _, _ -> _ = _ |- _ => apply H; lia end.
Qed.

Local Lemma open_under_close e : forall k x y u,
  x <> y -> scoped k e -> names_bound u < y ->
  at_depth (S k) u (close (S k) x (close k y e)) =
    close k y (at_depth k u (close k x e)).
Proof.
  induction e; intros k z y u D C F; try reflexivity.
  { change ((if S k =? i then u else r_trm_dangling i) =
      close k y (if k =? i then u else r_trm_dangling i)).
    change (i < k) in C.
    assert ((S k =? i) = false) as E by (apply Nat.eqb_neq; lia).
    assert ((k =? i) = false) as G by (apply Nat.eqb_neq; lia).
    now rewrite E,G. }
  { cbn [close]. destruct (y =? x) eqn:Ey.
    - apply Nat.eqb_eq in Ey; subst x.
      assert ((z =? y) = false) as E by now apply Nat.eqb_neq.
      assert ((S k =? k) = false) as N by (apply Nat.eqb_neq; lia).
      cbn [close]. rewrite E.
      change ((if S k =? k then u else r_trm_dangling k) =
        (if Nat.eqb y y then r_trm_dangling k else r_trm_var_f y)).
      now rewrite N, Nat.eqb_refl.
    - destruct (z =? x) eqn:Ex; cbn [close]; rewrite ?Ex.
      + change ((if S k =? S k then u else r_trm_dangling (S k)) =
          close k y (if k =? k then u else r_trm_dangling k)).
        now rewrite !Nat.eqb_refl, close_above_bound.
      + cbn [at_depth close]. now rewrite Ey. }
  all: simpl in *; f_equal; intuition eauto.
Qed.

Lemma from_prod x y A B e u :
  x <> y -> scoped 0 e -> names_bound u < y ->
  from_atom x (trm_prod A B (from_atom y e)) u =
    trm_prod (from_atom x A u) (from_atom x B u) (from_atom y (from_atom x e u)).
Proof.
  intros. unfold from_atom, trm_prod. rewrite !quote_inst.
  unfold inst. simpl. f_equal. now apply open_under_close.
Qed.
Lemma from_abs x y A B e u :
  x <> y -> scoped 0 e -> names_bound u < y ->
  from_atom x (trm_abs A B (from_atom y e)) u =
    trm_abs (from_atom x A u) (from_atom x B u) (from_atom y (from_atom x e u)).
Proof.
  intros. unfold from_atom, trm_abs. rewrite !quote_inst.
  unfold inst. simpl. f_equal. now apply open_under_close.
Qed.


Lemma subst_trm_castdn : forall x u a, from_atom x (trm_castdn a) u = trm_castdn (from_atom x a u).
Proof. reflexivity. Qed.

Lemma subst_trm_castup : forall x u a b, from_atom x (trm_castup a b) u = trm_castup (from_atom x a u) (from_atom x b u).
Proof. reflexivity. Qed.

Lemma subst_trm_anno : forall x u a b, from_atom x (trm_anno a b) u = trm_anno (from_atom x a u) (from_atom x b u).
Proof. reflexivity. Qed.
End Syntax.
