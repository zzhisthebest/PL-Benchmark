Require Export Metalib.Metatheory.
From Stdlib Require Import Lia.

Definition typevar : Set := var.

Definition termvar : Set := var.

Definition label : Set := nat.

Definition int : Set := nat.

Inductive typ : Set :=
 | t_tvar_b (_:nat)
 | t_tvar_f (X:typevar)
 | t_int : typ
 | t_top : typ
 | t_bot : typ
 | t_forall (A:typ) (B:typ)
 | t_arrow (A:typ) (B:typ)
 | t_and (A:typ) (B:typ)
 | t_rcd (l:label) (A:typ)  .

Fixpoint open_typ_wrt_typ_rec (k:nat) (A5:typ) (A_6:typ) {struct A_6}: typ :=
  match A_6 with
  | (t_tvar_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => t_tvar_b nat
        | inleft (right _) => A5
        | inright _ => t_tvar_b (nat - 1)
      end
  | (t_tvar_f X) => t_tvar_f X
  | t_int => t_int
  | t_top => t_top
  | t_bot => t_bot
  | (t_forall A B) => t_forall (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec (S k) A5 B)
  | (t_arrow A B) => t_arrow (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)
  | (t_and A B) => t_and (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)
  | (t_rcd l A) => t_rcd l (open_typ_wrt_typ_rec k A5 A)
end.

Definition open_typ_wrt_typ T U := open_typ_wrt_typ_rec 0 U T.

Inductive shape (E B:Set) : Set :=
 | v_e_var_b : nat -> shape E B
 | v_e_var_f : termvar -> shape E B
 | v_e_top : shape E B
 | v_e_lit : int -> shape E B
 | v_e_abs : typ -> B -> shape E B
 | v_e_fixpoint : typ -> B -> shape E B
 | v_e_app : E -> E -> shape E B
 | v_e_merge : E -> E -> shape E B
 | v_e_anno : E -> typ -> shape E B
 | v_e_rcd : label -> E -> shape E B
 | v_e_proj : E -> label -> shape E B
 | v_e_tabs : E -> shape E B
 | v_e_tapp : E -> typ -> shape E B.
Arguments v_e_var_b {E B}.
Arguments v_e_var_f {E B}.
Arguments v_e_top {E B}.
Arguments v_e_lit {E B}.
Arguments v_e_abs {E B}.
Arguments v_e_fixpoint {E B}.
Arguments v_e_app {E B}.
Arguments v_e_merge {E B}.
Arguments v_e_anno {E B}.
Arguments v_e_rcd {E B}.
Arguments v_e_proj {E B}.
Arguments v_e_tabs {E B}.
Arguments v_e_tapp {E B}.
Definition tag {E B} (s:shape E B) := match s with
 | v_e_var_b _ => 0
 | v_e_var_f _ => 1
 | v_e_top  => 2
 | v_e_lit _ => 3
 | v_e_abs _ _ => 4
 | v_e_fixpoint _ _ => 5
 | v_e_app _ _ => 6
 | v_e_merge _ _ => 7
 | v_e_anno _ _ => 8
 | v_e_rcd _ _ => 9
 | v_e_proj _ _ => 10
 | v_e_tabs _ => 11
 | v_e_tapp _ _ => 12
 end.
Module Type HigherOrder.
Parameter exp binder : Set.
Parameter run : binder -> exp -> exp.
Parameter bind : (exp -> exp) -> binder.
Parameter abstract : atom -> exp -> binder.
Definition Body (f:exp->exp) := exists b,forall u,f u=run b u.
Parameter view : exp -> shape exp binder.
Parameter height : exp -> nat.
Parameter binder_height : binder -> nat.
Parameter names : exp -> atoms.
Parameter binder_names : binder -> atoms.
Parameter open_type : nat -> typ -> exp -> exp.
Parameter under_type : nat -> typ -> binder -> binder.
Parameter open_type_run : forall k U b u,
  (forall j, open_type j U u = u) ->
  open_type k U (run b u) = run (under_type k U b) u.
Parameter replace : atom -> exp -> exp -> exp.
Parameter under_replace : atom -> exp -> binder -> binder.
Parameter e_var_b : nat -> exp.
Parameter e_var_f : termvar -> exp.
Parameter e_top : exp.
Parameter e_lit : int -> exp.
Parameter e_abs : typ -> binder -> exp.
Parameter e_fixpoint : typ -> binder -> exp.
Parameter e_app : exp -> exp -> exp.
Parameter e_merge : exp -> exp -> exp.
Parameter e_anno : exp -> typ -> exp.
Parameter e_rcd : label -> exp -> exp.
Parameter e_proj : exp -> label -> exp.
Parameter e_tabs : exp -> exp.
Parameter e_tapp : exp -> typ -> exp.
Definition pack (s:shape exp binder) : exp := match s with
 | v_e_var_b p => e_var_b p
 | v_e_var_f p => e_var_f p
 | v_e_top  => e_top 
 | v_e_lit p => e_lit p
 | v_e_abs p q => e_abs p q
 | v_e_fixpoint p q => e_fixpoint p q
 | v_e_app p q => e_app p q
 | v_e_merge p q => e_merge p q
 | v_e_anno p q => e_anno p q
 | v_e_rcd p q => e_rcd p q
 | v_e_proj p q => e_proj p q
 | v_e_tabs p => e_tabs p
 | v_e_tapp p q => e_tapp p q
 end.
Parameter view_e_var_b : forall p, view (e_var_b p) = v_e_var_b p.
Parameter view_e_var_f : forall p, view (e_var_f p) = v_e_var_f p.
Parameter view_e_top : view (e_top ) = v_e_top .
Parameter view_e_lit : forall p, view (e_lit p) = v_e_lit p.
Parameter view_e_abs : forall p q, view (e_abs p q) = v_e_abs p q.
Parameter view_e_fixpoint : forall p q, view (e_fixpoint p q) = v_e_fixpoint p q.
Parameter view_e_app : forall p q, view (e_app p q) = v_e_app p q.
Parameter view_e_merge : forall p q, view (e_merge p q) = v_e_merge p q.
Parameter view_e_anno : forall p q, view (e_anno p q) = v_e_anno p q.
Parameter view_e_rcd : forall p q, view (e_rcd p q) = v_e_rcd p q.
Parameter view_e_proj : forall p q, view (e_proj p q) = v_e_proj p q.
Parameter view_e_tabs : forall p, view (e_tabs p) = v_e_tabs p.
Parameter view_e_tapp : forall p q, view (e_tapp p q) = v_e_tapp p q.
Parameter pack_view : forall e,pack(view e)=e.
Parameter height_view : forall e,height e=match view e with
 | v_e_var_b p => S (0)
 | v_e_var_f p => S (0)
 | v_e_top  => S (0)
 | v_e_lit p => S (0)
 | v_e_abs p q => S ((Nat.max 0 (binder_height q)))
 | v_e_fixpoint p q => S ((Nat.max 0 (binder_height q)))
 | v_e_app p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | v_e_merge p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | v_e_anno p q => S ((Nat.max 0 (height p)))
 | v_e_rcd p q => S ((Nat.max 0 (height q)))
 | v_e_proj p q => S ((Nat.max 0 (height p)))
 | v_e_tabs p => S ((Nat.max 0 (height p)))
 | v_e_tapp p q => S ((Nat.max 0 (height p)))
 end.
Parameter names_view : forall e,names e=match view e with
 | v_e_var_b p => {}
 | v_e_var_f p => singleton p
 | v_e_top  => {}
 | v_e_lit p => {}
 | v_e_abs p q => (union {} (binder_names q))
 | v_e_fixpoint p q => (union {} (binder_names q))
 | v_e_app p q => (union (union {} (names p)) (names q))
 | v_e_merge p q => (union (union {} (names p)) (names q))
 | v_e_anno p q => (union {} (names p))
 | v_e_rcd p q => (union {} (names q))
 | v_e_proj p q => (union {} (names p))
 | v_e_tabs p => (union {} (names p))
 | v_e_tapp p q => (union {} (names p))
 end.
Parameter bind_ext : forall f g,(forall u,f u=g u)->bind f=bind g.
Parameter bind_run : forall b,bind (run b)=b.
Parameter run_bind : forall f, Body f -> forall u,run (bind f) u=f u.
Parameter run_height : forall b x,height (run b (e_var_f x))=binder_height b.
Parameter probe_names : forall b,names (run b e_top)=binder_names b.
Parameter abstract_run : forall b x,x \notin binder_names b -> abstract x (run b (e_var_f x))=b.
Parameter run_with_fresh : forall b x u,x \notin binder_names b -> run b u=replace x u (run b (e_var_f x)).
Parameter type_under_fresh : forall b x k U,x \notin binder_names b -> under_type k U b=abstract x (open_type k U (run b (e_var_f x))).
Parameter uniform : forall f,Body f -> (forall u,f u=u) \/ (forall u v,tag (view (f u))=tag (view (f v))).
Parameter body_id : Body (fun u=>u).
Parameter replace_e_var_b : forall x u p, replace x u (e_var_b p) = e_var_b p.
Parameter open_type_e_var_b : forall k U p, open_type k U (e_var_b p) = e_var_b p.
Parameter replace_e_var_f : forall x u p, replace x u (e_var_f p) = if Atom.eq_dec x p then u else e_var_f p.
Parameter open_type_e_var_f : forall k U p, open_type k U (e_var_f p) = e_var_f p.
Parameter body_e_var_f : forall p, Body (fun u=>e_var_f p).
Parameter replace_e_top : forall x u , replace x u (e_top ) = e_top .
Parameter open_type_e_top : forall k U , open_type k U (e_top ) = e_top .
Parameter body_e_top : Body (fun u=>e_top ).
Parameter replace_e_lit : forall x u p, replace x u (e_lit p) = e_lit p.
Parameter open_type_e_lit : forall k U p, open_type k U (e_lit p) = e_lit p.
Parameter body_e_lit : forall p, Body (fun u=>e_lit p).
Parameter replace_e_abs : forall x u p q, replace x u (e_abs p q) = e_abs p (under_replace x u q).
Parameter open_type_e_abs : forall k U p q, open_type k U (e_abs p q) = e_abs (open_typ_wrt_typ_rec k U p) (under_type k U q).
Parameter replace_e_fixpoint : forall x u p q, replace x u (e_fixpoint p q) = e_fixpoint p (under_replace x u q).
Parameter open_type_e_fixpoint : forall k U p q, open_type k U (e_fixpoint p q) = e_fixpoint (open_typ_wrt_typ_rec k U p) (under_type k U q).
Parameter replace_e_app : forall x u p q, replace x u (e_app p q) = e_app (replace x u p) (replace x u q).
Parameter open_type_e_app : forall k U p q, open_type k U (e_app p q) = e_app (open_type k U p) (open_type k U q).
Parameter body_e_app : forall p q, Body p -> Body q -> Body (fun u=>e_app (p u) (q u)).
Parameter replace_e_merge : forall x u p q, replace x u (e_merge p q) = e_merge (replace x u p) (replace x u q).
Parameter open_type_e_merge : forall k U p q, open_type k U (e_merge p q) = e_merge (open_type k U p) (open_type k U q).
Parameter body_e_merge : forall p q, Body p -> Body q -> Body (fun u=>e_merge (p u) (q u)).
Parameter replace_e_anno : forall x u p q, replace x u (e_anno p q) = e_anno (replace x u p) q.
Parameter open_type_e_anno : forall k U p q, open_type k U (e_anno p q) = e_anno (open_type k U p) (open_typ_wrt_typ_rec k U q).
Parameter body_e_anno : forall p q, Body p -> Body (fun u=>e_anno (p u) q).
Parameter replace_e_rcd : forall x u p q, replace x u (e_rcd p q) = e_rcd p (replace x u q).
Parameter open_type_e_rcd : forall k U p q, open_type k U (e_rcd p q) = e_rcd p (open_type k U q).
Parameter body_e_rcd : forall p q, Body q -> Body (fun u=>e_rcd p (q u)).
Parameter replace_e_proj : forall x u p q, replace x u (e_proj p q) = e_proj (replace x u p) q.
Parameter open_type_e_proj : forall k U p q, open_type k U (e_proj p q) = e_proj (open_type k U p) q.
Parameter body_e_proj : forall p q, Body p -> Body (fun u=>e_proj (p u) q).
Parameter replace_e_tabs : forall x u p, replace x u (e_tabs p) = e_tabs (replace x u p).
Parameter open_type_e_tabs : forall k U p, open_type k U (e_tabs p) = e_tabs (open_type (S k) U p).
Parameter body_e_tabs : forall p, Body p -> Body (fun u=>e_tabs (p u)).
Parameter replace_e_tapp : forall x u p q, replace x u (e_tapp p q) = e_tapp (replace x u p) q.
Parameter open_type_e_tapp : forall k U p q, open_type k U (e_tapp p q) = e_tapp (open_type k U p) (open_typ_wrt_typ_rec k U q).
Parameter body_e_tapp : forall p q, Body p -> Body (fun u=>e_tapp (p u) q).
Parameter scoped : nat -> exp -> Prop.
Parameter scoped_body : nat -> binder -> Prop.
Parameter scoped_view : forall k e,scoped k e <-> match view e with
 | v_e_var_b p => p < k
 | v_e_var_f p => True
 | v_e_top  => True
 | v_e_lit p => True
 | v_e_abs p q => scoped_body k q
 | v_e_fixpoint p q => scoped_body k q
 | v_e_app p q => scoped k p /\ scoped k q
 | v_e_merge p q => scoped k p /\ scoped k q
 | v_e_anno p q => scoped k p
 | v_e_rcd p q => scoped k q
 | v_e_proj p q => scoped k p
 | v_e_tabs p => scoped k p
 | v_e_tapp p q => scoped k p
 end.
Parameter scoped_run : forall k b x,scoped_body k b <-> scoped k (run b (e_var_f x)).
Parameter body_const : forall e,Body (fun _=>e).
Parameter under_replace_fresh : forall x u b z,z<>x -> z \notin binder_names b -> z \notin names u -> scoped 0 u ->
 under_replace x u b=abstract z (replace x u (run b (e_var_f z))).
Parameter under_replace_run : forall x u b a, scoped 0 u -> run (under_replace x u b) (replace x u a) = replace x u (run b a).
End HigherOrder.

Module Export Syntax : HigherOrder.
Inductive raw : Set :=
 | r_e_var_b : nat -> raw
 | r_e_var_f : termvar -> raw
 | r_e_top : raw
 | r_e_lit : int -> raw
 | r_e_abs : typ -> raw -> raw
 | r_e_fixpoint : typ -> raw -> raw
 | r_e_app : raw -> raw -> raw
 | r_e_merge : raw -> raw -> raw
 | r_e_anno : raw -> typ -> raw
 | r_e_rcd : label -> raw -> raw
 | r_e_proj : raw -> label -> raw
 | r_e_tabs : raw -> raw
 | r_e_tapp : raw -> typ -> raw.
Definition exp:=raw.
Definition binder:=raw.
Definition e_var_b := r_e_var_b.
Definition e_var_f := r_e_var_f.
Definition e_top := r_e_top.
Definition e_lit := r_e_lit.
Definition e_abs := r_e_abs.
Definition e_fixpoint := r_e_fixpoint.
Definition e_app := r_e_app.
Definition e_merge := r_e_merge.
Definition e_anno := r_e_anno.
Definition e_rcd := r_e_rcd.
Definition e_proj := r_e_proj.
Definition e_tabs := r_e_tabs.
Definition e_tapp := r_e_tapp.
Definition view (e:exp) : shape exp binder := match e with
 | r_e_var_b p => v_e_var_b p
 | r_e_var_f p => v_e_var_f p
 | r_e_top  => v_e_top 
 | r_e_lit p => v_e_lit p
 | r_e_abs p q => v_e_abs p q
 | r_e_fixpoint p q => v_e_fixpoint p q
 | r_e_app p q => v_e_app p q
 | r_e_merge p q => v_e_merge p q
 | r_e_anno p q => v_e_anno p q
 | r_e_rcd p q => v_e_rcd p q
 | r_e_proj p q => v_e_proj p q
 | r_e_tabs p => v_e_tabs p
 | r_e_tapp p q => v_e_tapp p q
 end.
Definition pack (s:shape exp binder) : exp := match s with
 | v_e_var_b p => e_var_b p
 | v_e_var_f p => e_var_f p
 | v_e_top  => e_top 
 | v_e_lit p => e_lit p
 | v_e_abs p q => e_abs p q
 | v_e_fixpoint p q => e_fixpoint p q
 | v_e_app p q => e_app p q
 | v_e_merge p q => e_merge p q
 | v_e_anno p q => e_anno p q
 | v_e_rcd p q => e_rcd p q
 | v_e_proj p q => e_proj p q
 | v_e_tabs p => e_tabs p
 | v_e_tapp p q => e_tapp p q
 end.
Fixpoint open_type (k:nat) (A5:typ) (e_5:raw) {struct e_5}: raw :=
  match e_5 with
  | (r_e_var_b nat) => r_e_var_b nat
  | (r_e_var_f x) => r_e_var_f x
  | r_e_top => r_e_top
  | (r_e_lit i) => r_e_lit i
  | (r_e_abs A e) => r_e_abs (open_typ_wrt_typ_rec k A5 A) (open_type k A5 e)
  | (r_e_fixpoint A e) => r_e_fixpoint (open_typ_wrt_typ_rec k A5 A) (open_type k A5 e)
  | (r_e_app e1 e2) => r_e_app (open_type k A5 e1) (open_type k A5 e2)
  | (r_e_merge e1 e2) => r_e_merge (open_type k A5 e1) (open_type k A5 e2)
  | (r_e_anno e A) => r_e_anno (open_type k A5 e) (open_typ_wrt_typ_rec k A5 A)
  | (r_e_rcd l e) => r_e_rcd l (open_type k A5 e)
  | (r_e_proj e l) => r_e_proj (open_type k A5 e) l
  | (r_e_tabs e) => r_e_tabs (open_type (S k) A5 e)
  | (r_e_tapp e A) => r_e_tapp (open_type k A5 e) (open_typ_wrt_typ_rec k A5 A)
end.

Fixpoint fill (k:nat) (e_5:raw) (e__6:raw) {struct e__6}: raw :=
  match e__6 with
  | (r_e_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => r_e_var_b nat
        | inleft (right _) => e_5
        | inright _ => r_e_var_b (nat - 1)
      end
  | (r_e_var_f x) => r_e_var_f x
  | r_e_top => r_e_top
  | (r_e_lit i) => r_e_lit i
  | (r_e_abs A e) => r_e_abs A (fill (S k) e_5 e)
  | (r_e_fixpoint A e) => r_e_fixpoint A (fill (S k) e_5 e)
  | (r_e_app e1 e2) => r_e_app (fill k e_5 e1) (fill k e_5 e2)
  | (r_e_merge e1 e2) => r_e_merge (fill k e_5 e1) (fill k e_5 e2)
  | (r_e_anno e A) => r_e_anno (fill k e_5 e) A
  | (r_e_rcd l e) => r_e_rcd l (fill k e_5 e)
  | (r_e_proj e l) => r_e_proj (fill k e_5 e) l
  | (r_e_tabs e) => r_e_tabs (fill k e_5 e)
  | (r_e_tapp e A) => r_e_tapp (fill k e_5 e) A
end.

Definition under_type k U (b:binder) := open_type k U b.
Fixpoint height  (e:raw) : nat := match e with
 | r_e_var_b p => S (0)
 | r_e_var_f p => S (0)
 | r_e_top  => S (0)
 | r_e_lit p => S (0)
 | r_e_abs p q => S ((Nat.max 0 (height q)))
 | r_e_fixpoint p q => S ((Nat.max 0 (height q)))
 | r_e_app p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | r_e_merge p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | r_e_anno p q => S ((Nat.max 0 (height p)))
 | r_e_rcd p q => S ((Nat.max 0 (height q)))
 | r_e_proj p q => S ((Nat.max 0 (height p)))
 | r_e_tabs p => S ((Nat.max 0 (height p)))
 | r_e_tapp p q => S ((Nat.max 0 (height p)))
 end.
Definition binder_height:=height.
Fixpoint names  (e:raw) : atoms := match e with
 | r_e_var_b p => {}
 | r_e_var_f p => singleton p
 | r_e_top  => {}
 | r_e_lit p => {}
 | r_e_abs p q => (union {} (names q))
 | r_e_fixpoint p q => (union {} (names q))
 | r_e_app p q => (union (union {} (names p)) (names q))
 | r_e_merge p q => (union (union {} (names p)) (names q))
 | r_e_anno p q => (union {} (names p))
 | r_e_rcd p q => (union {} (names q))
 | r_e_proj p q => (union {} (names p))
 | r_e_tabs p => (union {} (names p))
 | r_e_tapp p q => (union {} (names p))
 end.
Definition binder_names:=names.
Fixpoint close (k:nat) (x:atom) (e:raw) : raw := match e with
 | r_e_var_b p => if le_dec k p then r_e_var_b (S p) else r_e_var_b p
 | r_e_var_f p => if Atom.eq_dec x p then r_e_var_b k else r_e_var_f p
 | r_e_top  => r_e_top 
 | r_e_lit p => r_e_lit p
 | r_e_abs p q => r_e_abs p (close (S k) x q)
 | r_e_fixpoint p q => r_e_fixpoint p (close (S k) x q)
 | r_e_app p q => r_e_app (close k x p) (close k x q)
 | r_e_merge p q => r_e_merge (close k x p) (close k x q)
 | r_e_anno p q => r_e_anno (close k x p) q
 | r_e_rcd p q => r_e_rcd p (close k x q)
 | r_e_proj p q => r_e_proj (close k x p) q
 | r_e_tabs p => r_e_tabs (close k x p)
 | r_e_tapp p q => r_e_tapp (close k x p) q
 end.
Fixpoint replace (x:atom) (u:exp) (e:raw) : raw := match e with
 | r_e_var_b p => r_e_var_b p
 | r_e_var_f p => if Atom.eq_dec x p then u else r_e_var_f p
 | r_e_top  => r_e_top 
 | r_e_lit p => r_e_lit p
 | r_e_abs p q => r_e_abs p (replace x u q)
 | r_e_fixpoint p q => r_e_fixpoint p (replace x u q)
 | r_e_app p q => r_e_app (replace x u p) (replace x u q)
 | r_e_merge p q => r_e_merge (replace x u p) (replace x u q)
 | r_e_anno p q => r_e_anno (replace x u p) q
 | r_e_rcd p q => r_e_rcd p (replace x u q)
 | r_e_proj p q => r_e_proj (replace x u p) q
 | r_e_tabs p => r_e_tabs (replace x u p)
 | r_e_tapp p q => r_e_tapp (replace x u p) q
 end.
Definition under_replace x u (b:binder):=replace x u b.
Definition run (b:binder) (u:exp) := fill 0 u b.
Local Lemma open_type_fill : forall b p k U u,
  (forall j, open_type j U u = u) ->
  open_type k U (fill p u b) = fill p u (open_type k U b).
Proof.
  induction b; intros; simpl; try reflexivity; try solve [f_equal; eauto].
  repeat destruct lt_eq_lt_dec; simpl; auto.
  destruct s; simpl; auto.
Qed.
Lemma open_type_run k U b u :
  (forall j, open_type j U u = u) ->
  open_type k U (run b u) = run (under_type k U b) u.
Proof. apply open_type_fill. Qed.
Definition abstract x (e:exp) := close 0 x e.
Definition bind (f:exp->exp) := let x:=proj1_sig (atom_fresh (names (f e_top))) in abstract x (f (e_var_f x)).
Definition Body (f:exp->exp) := exists b,forall u,f u=run b u.
Ltac cmp := repeat match goal with |- context [lt_eq_lt_dec ?i ?k] => destructive_cmp i k end
with destructive_cmp i k := destruct (lt_eq_lt_dec i k) as [[?|?]|?]; cbn.
Lemma probe : forall e k,names (fill k e_top e)=names e.
Proof. induction e; intros; cbn; cmp; try reflexivity; repeat match goal with IH:forall k:nat, _=_ |- _ => progress rewrite IH end; reflexivity. Qed.
Lemma size_open : forall e k x,height (fill k (e_var_f x) e)=height e.
Proof. induction e; intros; cbn; cmp; try reflexivity; repeat match goal with IH:forall k x, _=_ |- _ => progress rewrite IH end; reflexivity. Qed.
Lemma recover : forall e k x,x \notin names e -> close k x (fill k (e_var_f x) e)=e.
Proof. induction e; intros k x F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d end;
 try solve [subst; reflexivity|congruence|f_equal; lia|subst; exfalso; fsetdec];
 f_equal; match goal with IH:forall k x, _ -> _ = ?v |- _ = ?v => apply IH end; fsetdec. Qed.
Lemma replace_open : forall e k x u,x \notin names e -> replace x u (fill k (e_var_f x) e)=fill k u e.
Proof. induction e; intros k x u F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d end;
 try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec];
 f_equal; match goal with IH:forall k x u, _ -> _ = _ |- _ => apply IH end; fsetdec. Qed.
Lemma type_under_close : forall e k j x U,x \notin names e ->
 close k x (open_type j U (fill k (e_var_f x) e))=open_type j U e.
Proof. induction e; intros k j x U F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d end;
 try solve [subst; reflexivity|congruence|f_equal; lia|subst; exfalso; fsetdec];
 f_equal; match goal with IH:forall k j x U, _ -> _ = _ |- _ => apply IH end; fsetdec. Qed.
Lemma view_e_var_b : forall p, view (e_var_b p) = v_e_var_b p.
Proof. reflexivity. Qed.
Lemma view_e_var_f : forall p, view (e_var_f p) = v_e_var_f p.
Proof. reflexivity. Qed.
Lemma view_e_top : view (e_top ) = v_e_top .
Proof. reflexivity. Qed.
Lemma view_e_lit : forall p, view (e_lit p) = v_e_lit p.
Proof. reflexivity. Qed.
Lemma view_e_abs : forall p q, view (e_abs p q) = v_e_abs p q.
Proof. reflexivity. Qed.
Lemma view_e_fixpoint : forall p q, view (e_fixpoint p q) = v_e_fixpoint p q.
Proof. reflexivity. Qed.
Lemma view_e_app : forall p q, view (e_app p q) = v_e_app p q.
Proof. reflexivity. Qed.
Lemma view_e_merge : forall p q, view (e_merge p q) = v_e_merge p q.
Proof. reflexivity. Qed.
Lemma view_e_anno : forall p q, view (e_anno p q) = v_e_anno p q.
Proof. reflexivity. Qed.
Lemma view_e_rcd : forall p q, view (e_rcd p q) = v_e_rcd p q.
Proof. reflexivity. Qed.
Lemma view_e_proj : forall p q, view (e_proj p q) = v_e_proj p q.
Proof. reflexivity. Qed.
Lemma view_e_tabs : forall p, view (e_tabs p) = v_e_tabs p.
Proof. reflexivity. Qed.
Lemma view_e_tapp : forall p q, view (e_tapp p q) = v_e_tapp p q.
Proof. reflexivity. Qed.
Lemma pack_view : forall e,pack(view e)=e.
Proof. destruct e; reflexivity. Qed.
Lemma height_view : forall e,height e=match view e with
 | v_e_var_b p => S (0)
 | v_e_var_f p => S (0)
 | v_e_top  => S (0)
 | v_e_lit p => S (0)
 | v_e_abs p q => S ((Nat.max 0 (binder_height q)))
 | v_e_fixpoint p q => S ((Nat.max 0 (binder_height q)))
 | v_e_app p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | v_e_merge p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | v_e_anno p q => S ((Nat.max 0 (height p)))
 | v_e_rcd p q => S ((Nat.max 0 (height q)))
 | v_e_proj p q => S ((Nat.max 0 (height p)))
 | v_e_tabs p => S ((Nat.max 0 (height p)))
 | v_e_tapp p q => S ((Nat.max 0 (height p)))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma names_view : forall e,names e=match view e with
 | v_e_var_b p => {}
 | v_e_var_f p => singleton p
 | v_e_top  => {}
 | v_e_lit p => {}
 | v_e_abs p q => (union {} (binder_names q))
 | v_e_fixpoint p q => (union {} (binder_names q))
 | v_e_app p q => (union (union {} (names p)) (names q))
 | v_e_merge p q => (union (union {} (names p)) (names q))
 | v_e_anno p q => (union {} (names p))
 | v_e_rcd p q => (union {} (names q))
 | v_e_proj p q => (union {} (names p))
 | v_e_tabs p => (union {} (names p))
 | v_e_tapp p q => (union {} (names p))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma bind_ext : forall f g,(forall u,f u=g u)->bind f=bind g.
Proof. intros f g E; unfold bind; rewrite !E; reflexivity. Qed.
Lemma bind_run : forall b,bind (run b)=b.
Proof. intro b; unfold bind,abstract,run; rewrite probe. apply recover, (proj2_sig (atom_fresh _)). Qed.
Lemma run_bind : forall f, Body f -> forall u,run (bind f) u=f u.
Proof. intros f [b B] u; rewrite (bind_ext f (run b) B),bind_run,B; reflexivity. Qed.
Lemma run_height : forall b x,height (run b (e_var_f x))=binder_height b.
Proof. intros; apply size_open. Qed.
Lemma probe_names : forall b,names (run b e_top)=binder_names b.
Proof. intros; apply probe. Qed.
Lemma abstract_run : forall b x,x \notin binder_names b -> abstract x (run b (e_var_f x))=b.
Proof. intros; apply recover; assumption. Qed.
Lemma run_with_fresh : forall b x u,x \notin binder_names b -> run b u=replace x u (run b (e_var_f x)).
Proof. intros; symmetry; apply replace_open; assumption. Qed.
Lemma type_under_fresh : forall b x k U,x \notin binder_names b -> under_type k U b=abstract x (open_type k U (run b (e_var_f x))).
Proof. intros; symmetry; apply type_under_close; assumption. Qed.
Lemma uniform : forall f,Body f -> (forall u,f u=u) \/ (forall u v,tag (view (f u))=tag (view (f v))).
Proof. intros f [b B]; destruct b; try solve [right; intros; rewrite !B; reflexivity]. destruct (lt_eq_lt_dec n 0) as [[?|?]|?]; try lia; [left|right]; intros; rewrite !B; unfold run; cbn [fill]; cmp; try lia; reflexivity. Qed.
Lemma body_id : Body (fun u=>u).
Proof. exists (r_e_var_b 0); reflexivity. Qed.
Lemma replace_e_var_b : forall x u p, replace x u (e_var_b p) = e_var_b p.
Proof. reflexivity. Qed.
Lemma open_type_e_var_b : forall k U p, open_type k U (e_var_b p) = e_var_b p.
Proof. reflexivity. Qed.
Lemma replace_e_var_f : forall x u p, replace x u (e_var_f p) = if Atom.eq_dec x p then u else e_var_f p.
Proof. reflexivity. Qed.
Lemma open_type_e_var_f : forall k U p, open_type k U (e_var_f p) = e_var_f p.
Proof. reflexivity. Qed.
Lemma body_e_var_f : forall p, Body (fun u=>e_var_f p).
Proof. intros p . exists (r_e_var_f p); intro u. reflexivity. Qed.
Lemma replace_e_top : forall x u , replace x u (e_top ) = e_top .
Proof. reflexivity. Qed.
Lemma open_type_e_top : forall k U , open_type k U (e_top ) = e_top .
Proof. reflexivity. Qed.
Lemma body_e_top : Body (fun u=>e_top ).
Proof. exists (r_e_top ); intro u. reflexivity. Qed.
Lemma replace_e_lit : forall x u p, replace x u (e_lit p) = e_lit p.
Proof. reflexivity. Qed.
Lemma open_type_e_lit : forall k U p, open_type k U (e_lit p) = e_lit p.
Proof. reflexivity. Qed.
Lemma body_e_lit : forall p, Body (fun u=>e_lit p).
Proof. intros p . exists (r_e_lit p); intro u. reflexivity. Qed.
Lemma replace_e_abs : forall x u p q, replace x u (e_abs p q) = e_abs p (under_replace x u q).
Proof. reflexivity. Qed.
Lemma open_type_e_abs : forall k U p q, open_type k U (e_abs p q) = e_abs (open_typ_wrt_typ_rec k U p) (under_type k U q).
Proof. reflexivity. Qed.
Lemma replace_e_fixpoint : forall x u p q, replace x u (e_fixpoint p q) = e_fixpoint p (under_replace x u q).
Proof. reflexivity. Qed.
Lemma open_type_e_fixpoint : forall k U p q, open_type k U (e_fixpoint p q) = e_fixpoint (open_typ_wrt_typ_rec k U p) (under_type k U q).
Proof. reflexivity. Qed.
Lemma replace_e_app : forall x u p q, replace x u (e_app p q) = e_app (replace x u p) (replace x u q).
Proof. reflexivity. Qed.
Lemma open_type_e_app : forall k U p q, open_type k U (e_app p q) = e_app (open_type k U p) (open_type k U q).
Proof. reflexivity. Qed.
Lemma body_e_app : forall p q, Body p -> Body q -> Body (fun u=>e_app (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_e_app bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma replace_e_merge : forall x u p q, replace x u (e_merge p q) = e_merge (replace x u p) (replace x u q).
Proof. reflexivity. Qed.
Lemma open_type_e_merge : forall k U p q, open_type k U (e_merge p q) = e_merge (open_type k U p) (open_type k U q).
Proof. reflexivity. Qed.
Lemma body_e_merge : forall p q, Body p -> Body q -> Body (fun u=>e_merge (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_e_merge bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma replace_e_anno : forall x u p q, replace x u (e_anno p q) = e_anno (replace x u p) q.
Proof. reflexivity. Qed.
Lemma open_type_e_anno : forall k U p q, open_type k U (e_anno p q) = e_anno (open_type k U p) (open_typ_wrt_typ_rec k U q).
Proof. reflexivity. Qed.
Lemma body_e_anno : forall p q, Body p -> Body (fun u=>e_anno (p u) q).
Proof. intros p q [bp Hp]. exists (r_e_anno bp q); intro u. rewrite Hp. reflexivity. Qed.
Lemma replace_e_rcd : forall x u p q, replace x u (e_rcd p q) = e_rcd p (replace x u q).
Proof. reflexivity. Qed.
Lemma open_type_e_rcd : forall k U p q, open_type k U (e_rcd p q) = e_rcd p (open_type k U q).
Proof. reflexivity. Qed.
Lemma body_e_rcd : forall p q, Body q -> Body (fun u=>e_rcd p (q u)).
Proof. intros p q [bq Hq]. exists (r_e_rcd p bq); intro u. rewrite Hq. reflexivity. Qed.
Lemma replace_e_proj : forall x u p q, replace x u (e_proj p q) = e_proj (replace x u p) q.
Proof. reflexivity. Qed.
Lemma open_type_e_proj : forall k U p q, open_type k U (e_proj p q) = e_proj (open_type k U p) q.
Proof. reflexivity. Qed.
Lemma body_e_proj : forall p q, Body p -> Body (fun u=>e_proj (p u) q).
Proof. intros p q [bp Hp]. exists (r_e_proj bp q); intro u. rewrite Hp. reflexivity. Qed.
Lemma replace_e_tabs : forall x u p, replace x u (e_tabs p) = e_tabs (replace x u p).
Proof. reflexivity. Qed.
Lemma open_type_e_tabs : forall k U p, open_type k U (e_tabs p) = e_tabs (open_type (S k) U p).
Proof. reflexivity. Qed.
Lemma body_e_tabs : forall p, Body p -> Body (fun u=>e_tabs (p u)).
Proof. intros p [bp Hp]. exists (r_e_tabs bp); intro u. rewrite Hp. reflexivity. Qed.
Lemma replace_e_tapp : forall x u p q, replace x u (e_tapp p q) = e_tapp (replace x u p) q.
Proof. reflexivity. Qed.
Lemma open_type_e_tapp : forall k U p q, open_type k U (e_tapp p q) = e_tapp (open_type k U p) (open_typ_wrt_typ_rec k U q).
Proof. reflexivity. Qed.
Lemma body_e_tapp : forall p q, Body p -> Body (fun u=>e_tapp (p u) q).
Proof. intros p q [bp Hp]. exists (r_e_tapp bp q); intro u. rewrite Hp. reflexivity. Qed.
Fixpoint scoped (k:nat) (e:raw) : Prop := match e with
 | r_e_var_b p => p < k
 | r_e_var_f p => True
 | r_e_top  => True
 | r_e_lit p => True
 | r_e_abs p q => scoped (S k) q
 | r_e_fixpoint p q => scoped (S k) q
 | r_e_app p q => scoped k p /\ scoped k q
 | r_e_merge p q => scoped k p /\ scoped k q
 | r_e_anno p q => scoped k p
 | r_e_rcd p q => scoped k q
 | r_e_proj p q => scoped k p
 | r_e_tabs p => scoped k p
 | r_e_tapp p q => scoped k p
 end.
Definition scoped_body k (b:binder) := scoped (S k) b.
Lemma scoped_view : forall k e,scoped k e <-> match view e with
 | v_e_var_b p => p < k
 | v_e_var_f p => True
 | v_e_top  => True
 | v_e_lit p => True
 | v_e_abs p q => scoped_body k q
 | v_e_fixpoint p q => scoped_body k q
 | v_e_app p q => scoped k p /\ scoped k q
 | v_e_merge p q => scoped k p /\ scoped k q
 | v_e_anno p q => scoped k p
 | v_e_rcd p q => scoped k q
 | v_e_proj p q => scoped k p
 | v_e_tabs p => scoped k p
 | v_e_tapp p q => scoped k p
 end.
Proof. destruct e; reflexivity. Qed.
Lemma shifted_scope : forall e i k x, i<=k -> (scoped (S k) e <-> scoped k (fill i (e_var_f x) e)).
Proof. induction e; intros j k x L; cbn; cmp; try (cbn; lia); try tauto;
 repeat match goal with IH:forall i k x, i<=k -> _ |- context [scoped ?dep (fill ?h (e_var_f ?z) ?e)] =>
   progress rewrite <- (IH h dep z ltac:(lia)) end; tauto. Qed.
Lemma scoped_run : forall k b x,scoped_body k b <-> scoped k (run b (e_var_f x)).
Proof. intros; apply shifted_scope; lia. Qed.
Lemma constant_open : forall e k x u,x \notin names e -> fill k u (close k x e)=e.
Proof. induction e; intros k x u F.
 { cbn [close]. destruct (le_dec k n); cbn [fill];
   destruct (lt_eq_lt_dec _ k) as [[?|?]|?]; try lia; f_equal; lia. }
 all: cbn in *; repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|f_equal; lia|subst; exfalso; fsetdec]; f_equal;
 match goal with IH:forall k x u, _ -> _ = ?v |- _ = ?v => apply IH end; fsetdec. Qed.
Lemma body_const : forall e,Body (fun _=>e).
Proof. intro e; destruct (atom_fresh (names e)) as [x F]; exists (abstract x e); intro u; symmetry; apply constant_open; exact F. Qed.
Lemma closed_in_larger : forall e i k, i<=k -> scoped i e -> scoped k e.
Proof. induction e; intros j k L C; cbn in *; try lia; try tauto; intuition eauto with arith. Qed.
Lemma close_scoped : forall e k z,scoped k e -> z \notin names e -> close k z e=e.
Proof. induction e; intros k z C F; cbn in *;
 repeat match goal with |- context [if ?d then _ else _] => destruct d end;
 try solve [reflexivity|congruence|exfalso; lia|subst; exfalso; fsetdec]; f_equal;
 match goal with IH:forall k z, _ -> _ -> _ = ?v |- _ = ?v => apply IH end; first [tauto|fsetdec]. Qed.
Lemma close_replaced : forall e k z x u,z<>x -> z \notin names e -> z \notin names u -> scoped 0 u ->
 close k z (replace x u (fill k (e_var_f z) e))=replace x u e.
Proof. induction e; intros k z x u N F G C; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|f_equal; lia|subst; exfalso; fsetdec|apply close_scoped; [eapply closed_in_larger; [|exact C]; lia|assumption]];
 f_equal; match goal with IH:forall k z x u, _ -> _ -> _ -> _ -> _ = ?r |- _ = _ => apply IH end; first [assumption|fsetdec]. Qed.
Lemma under_replace_fresh : forall x u b z,z<>x -> z \notin binder_names b -> z \notin names u -> scoped 0 u ->
 under_replace x u b=abstract z (replace x u (run b (e_var_f z))).
Proof. intros; symmetry; apply close_replaced; assumption. Qed.

Local Lemma fill_scoped e : forall j a, scoped j e -> fill j a e = e.
Proof.
  induction e; intros j a C; simpl in *; try reflexivity.
  all: try solve [destruct (lt_eq_lt_dec n j) as [[?|?]|?]; [reflexivity|lia|lia]].
  all: f_equal; match goal with IH : forall j a, _ -> _ = ?v |- _ = ?v =>
    apply IH; tauto end.
Qed.
Local Lemma replace_fill e : forall k x u a, scoped 0 u ->
  fill k (replace x u a) (replace x u e) = replace x u (fill k a e).
Proof.
  induction e; intros k z u a C; simpl; cmp; simpl; try reflexivity.
  all: try solve [match goal with |- context [Atom.eq_dec ?z ?y] =>
    destruct (Atom.eq_dec z y); simpl; [apply fill_scoped; eapply closed_in_larger; [|exact C]; lia|reflexivity] end].
  all: f_equal; auto.
Qed.
Lemma under_replace_run : forall x u b a, scoped 0 u -> run (under_replace x u b) (replace x u a) = replace x u (run b a).
Proof. intros; apply replace_fill; assumption. Qed.
End Syntax.
