(* Based on the System F-sub development by Brian Aydemir and Arthur
   Charguéraud, with Aaron Bohannon, Jeffrey Vaughan, and Dimitrios Vytiniotis. *)

Require Export Fsub.FmMeta.Metatheory.

Require Export String.

Require Export Fsub.Label.

Require Export Fsub.Signatures.

Require Export Fsub.LabelMap.

Require Export Coq.Program.Equality.


Inductive mut : Set :=
  | mut_readonly : mut
.

Inductive typ : Set :=
  | typ_top : typ
  | typ_bvar : nat -> typ
  | typ_fvar : atom -> typ
  | typ_arrow : typ -> typ -> typ
  | typ_all : typ -> typ -> typ

  | typ_box : typ -> typ

  | typ_mut : mut -> typ -> typ

  | typ_int : typ -> typ -> typ

  | typ_record : atom -> typ -> typ
.

Coercion typ_bvar : nat >-> typ.

Coercion typ_fvar : atom >-> typ.

Fixpoint open_tt_rec (K : nat) (U : typ) (T : typ)  {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => if K == J then U else (typ_bvar J)
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (open_tt_rec K U T1) (open_tt_rec K U T2)
  | typ_all T1 T2 => typ_all (open_tt_rec K U T1) (open_tt_rec (S K) U T2)
  | typ_box T => typ_box (open_tt_rec K U T)
  | typ_mut M T => typ_mut M (open_tt_rec K U T)
  | typ_int T1 T2 => typ_int (open_tt_rec K U T1) (open_tt_rec K U T2)
  | typ_record a T1 => typ_record a (open_tt_rec K U T1)
  end.

Inductive eshape (E R:Set) : Type :=
| v_exp_bvar (i:nat) : eshape E R
| v_exp_fvar (x:atom) : eshape E R
| v_exp_abs (T:typ) (b:(E->E)) : eshape E R
| v_exp_app (a:E) (b:E) : eshape E R
| v_exp_tabs (T:typ) (a:E) : eshape E R
| v_exp_tapp (a:E) (T:typ) : eshape E R
| v_exp_let (a:E) (b:(E->E)) : eshape E R
| v_exp_box (a:E) : eshape E R
| v_exp_unbox (a:E) : eshape E R
| v_exp_set_box (a:E) (b:E) : eshape E R
| v_exp_ref (l:label) : eshape E R
| v_exp_seal (a:E) : eshape E R
| v_exp_record (r:R) : eshape E R
| v_exp_record_read (a:E) (x:atom) : eshape E R
| v_exp_record_write (a:E) (x:atom) (b:E) : eshape E R.
Arguments v_exp_bvar {E R}.
Arguments v_exp_fvar {E R}.
Arguments v_exp_abs {E R}.
Arguments v_exp_app {E R}.
Arguments v_exp_tabs {E R}.
Arguments v_exp_tapp {E R}.
Arguments v_exp_let {E R}.
Arguments v_exp_box {E R}.
Arguments v_exp_unbox {E R}.
Arguments v_exp_set_box {E R}.
Arguments v_exp_ref {E R}.
Arguments v_exp_seal {E R}.
Arguments v_exp_record {E R}.
Arguments v_exp_record_read {E R}.
Arguments v_exp_record_write {E R}.
Inductive rshape (E R:Set) : Type :=
| v_rec_empty  : rshape E R
| v_rec_exp (x:atom) (a:E) (r:R) : rshape E R
| v_rec_ref (x:atom) (l:label) (r:R) : rshape E R.
Arguments v_rec_empty {E R}.
Arguments v_rec_exp {E R}.
Arguments v_rec_ref {E R}.
From Stdlib Require Import Lia.
Definition term_head {E R:Set} (v:eshape E R) : nat :=match v with
| v_exp_bvar _ => 0
| v_exp_fvar _ => 1
| v_exp_abs _ _ => 2
| v_exp_app _ _ => 3
| v_exp_tabs _ _ => 4
| v_exp_tapp _ _ => 5
| v_exp_let _ _ => 6
| v_exp_box _ => 7
| v_exp_unbox _ => 8
| v_exp_set_box _ _ => 9
| v_exp_ref _ => 10
| v_exp_seal _ => 11
| v_exp_record _ => 12
| v_exp_record_read _ _ => 13
| v_exp_record_write _ _ _ => 14
end.
Module Type TermBinding.
Parameter exp rec_comp : Set.
Parameter Body : (exp->exp)->Prop.
Parameter RecordBody : (exp->rec_comp)->Prop.
Parameter view : exp -> eshape exp rec_comp.
Parameter rview : rec_comp -> rshape exp rec_comp.
Parameter open_te_rec : nat -> typ -> exp -> exp.
Parameter record_dom : rec_comp -> atoms.
Parameter record_lookup_ref : atom -> rec_comp -> option label.
Parameter exp_bvar : nat -> exp.
Parameter exp_fvar : atom -> exp.
Parameter exp_abs : typ -> (exp->exp) -> exp.
Parameter exp_app : exp -> exp -> exp.
Parameter exp_tabs : typ -> exp -> exp.
Parameter exp_tapp : exp -> typ -> exp.
Parameter exp_let : exp -> (exp->exp) -> exp.
Parameter exp_box : exp -> exp.
Parameter exp_unbox : exp -> exp.
Parameter exp_set_box : exp -> exp -> exp.
Parameter exp_ref : label -> exp.
Parameter exp_seal : exp -> exp.
Parameter exp_record : rec_comp -> exp.
Parameter exp_record_read : exp -> atom -> exp.
Parameter exp_record_write : exp -> atom -> exp -> exp.
Parameter rec_empty : rec_comp.
Parameter rec_exp : atom -> exp -> rec_comp -> rec_comp.
Parameter rec_ref : atom -> label -> rec_comp -> rec_comp.
Definition pack (v:eshape exp rec_comp) : exp :=match v with
| v_exp_bvar i=>exp_bvar i
| v_exp_fvar x=>exp_fvar x
| v_exp_abs T b=>exp_abs T b
| v_exp_app a b=>exp_app a b
| v_exp_tabs T a=>exp_tabs T a
| v_exp_tapp a T=>exp_tapp a T
| v_exp_let a b=>exp_let a b
| v_exp_box a=>exp_box a
| v_exp_unbox a=>exp_unbox a
| v_exp_set_box a b=>exp_set_box a b
| v_exp_ref l=>exp_ref l
| v_exp_seal a=>exp_seal a
| v_exp_record r=>exp_record r
| v_exp_record_read a x=>exp_record_read a x
| v_exp_record_write a x b=>exp_record_write a x b
end.
Definition rpack (v:rshape exp rec_comp) : rec_comp :=match v with
| v_rec_empty =>rec_empty 
| v_rec_exp x a r=>rec_exp x a r
| v_rec_ref x l r=>rec_ref x l r
end.
Parameter view_exp_bvar : forall (i:nat), view (exp_bvar i)=v_exp_bvar i.
Parameter view_exp_fvar : forall (x:atom), view (exp_fvar x)=v_exp_fvar x.
Parameter context_exp_fvar : forall (x:atom), Body (fun u=>exp_fvar x).
Parameter view_exp_abs : forall (T:typ) (b:(exp->exp)), Body b -> exists g, view (exp_abs T b)=v_exp_abs T g /\ forall u,g u=b u.
Parameter valid_exp_abs : forall t (T:typ) (b:(exp->exp)), view t=v_exp_abs T b -> Body b.
Parameter view_exp_app : forall (a:exp) (b:exp), view (exp_app a b)=v_exp_app a b.
Parameter context_exp_app : forall (a:(exp->exp)) (b:(exp->exp)), Body a -> Body b -> Body (fun u=>exp_app (a u) (b u)).
Parameter view_exp_tabs : forall (T:typ) (a:exp), view (exp_tabs T a)=v_exp_tabs T a.
Parameter context_exp_tabs : forall (T:typ) (a:(exp->exp)), Body a -> Body (fun u=>exp_tabs T (a u)).
Parameter view_exp_tapp : forall (a:exp) (T:typ), view (exp_tapp a T)=v_exp_tapp a T.
Parameter context_exp_tapp : forall (a:(exp->exp)) (T:typ), Body a -> Body (fun u=>exp_tapp (a u) T).
Parameter view_exp_let : forall (a:exp) (b:(exp->exp)), Body b -> exists g, view (exp_let a b)=v_exp_let a g /\ forall u,g u=b u.
Parameter valid_exp_let : forall t (a:exp) (b:(exp->exp)), view t=v_exp_let a b -> Body b.
Parameter view_exp_box : forall (a:exp), view (exp_box a)=v_exp_box a.
Parameter context_exp_box : forall (a:(exp->exp)), Body a -> Body (fun u=>exp_box (a u)).
Parameter view_exp_unbox : forall (a:exp), view (exp_unbox a)=v_exp_unbox a.
Parameter context_exp_unbox : forall (a:(exp->exp)), Body a -> Body (fun u=>exp_unbox (a u)).
Parameter view_exp_set_box : forall (a:exp) (b:exp), view (exp_set_box a b)=v_exp_set_box a b.
Parameter context_exp_set_box : forall (a:(exp->exp)) (b:(exp->exp)), Body a -> Body b -> Body (fun u=>exp_set_box (a u) (b u)).
Parameter view_exp_ref : forall (l:label), view (exp_ref l)=v_exp_ref l.
Parameter context_exp_ref : forall (l:label), Body (fun u=>exp_ref l).
Parameter view_exp_seal : forall (a:exp), view (exp_seal a)=v_exp_seal a.
Parameter context_exp_seal : forall (a:(exp->exp)), Body a -> Body (fun u=>exp_seal (a u)).
Parameter view_exp_record : forall (r:rec_comp), view (exp_record r)=v_exp_record r.
Parameter context_exp_record : forall (r:(exp->rec_comp)), RecordBody r -> Body (fun u=>exp_record (r u)).
Parameter view_exp_record_read : forall (a:exp) (x:atom), view (exp_record_read a x)=v_exp_record_read a x.
Parameter context_exp_record_read : forall (a:(exp->exp)) (x:atom), Body a -> Body (fun u=>exp_record_read (a u) x).
Parameter view_exp_record_write : forall (a:exp) (x:atom) (b:exp), view (exp_record_write a x b)=v_exp_record_write a x b.
Parameter context_exp_record_write : forall (a:(exp->exp)) (x:atom) (b:(exp->exp)), Body a -> Body b -> Body (fun u=>exp_record_write (a u) x (b u)).
Parameter view_rec_empty : rview (rec_empty )=v_rec_empty .
Parameter context_rec_empty : RecordBody (fun u=>rec_empty ).
Parameter view_rec_exp : forall (x:atom) (a:exp) (r:rec_comp), rview (rec_exp x a r)=v_rec_exp x a r.
Parameter context_rec_exp : forall (x:atom) (a:(exp->exp)) (r:(exp->rec_comp)), Body a -> RecordBody r -> RecordBody (fun u=>rec_exp x (a u) (r u)).
Parameter view_rec_ref : forall (x:atom) (l:label) (r:rec_comp), rview (rec_ref x l r)=v_rec_ref x l r.
Parameter context_rec_ref : forall (x:atom) (l:label) (r:(exp->rec_comp)), RecordBody r -> RecordBody (fun u=>rec_ref x l (r u)).
Parameter pack_view : forall e,pack(view e)=e.
Parameter pack_rview : forall r,rpack(rview r)=r.
Parameter body_id : Body (fun u=>u).
Parameter size : exp -> nat.
Parameter rsize : rec_comp -> nat.
Parameter from_atom : atom -> exp -> exp -> exp.
Parameter scoped : nat -> exp -> Prop.
Parameter scoped_record : nat -> rec_comp -> Prop.
Parameter free_names : exp -> atoms.
Parameter free_names_ref : forall l, free_names (exp_ref l) = {}.
Parameter free_names_seal : forall e, free_names (exp_seal e) = free_names e.
Parameter free_names_empty : free_names (exp_record rec_empty) = {}.
Parameter from_atom_fvar : forall x y u,
  from_atom x (exp_fvar y) u = if y == x then u else exp_fvar y.
Parameter from_atom_abs : forall x y T e u,
  x <> y -> scoped 0 e -> y `notin` free_names u ->
  from_atom x (exp_abs T (from_atom y e)) u =
    exp_abs T (from_atom y (from_atom x e u)).
Parameter from_atom_let : forall x y a e u,
  x <> y -> scoped 0 e -> y `notin` free_names u ->
  from_atom x (exp_let a (from_atom y e)) u =
    exp_let (from_atom x a u) (from_atom y (from_atom x e u)).
Parameter scoped_view : forall k e, scoped k e <-> match view e with
 | v_exp_bvar i => i < k
 | v_exp_abs _ f => forall x, scoped (S k) (f (exp_fvar x))
 | v_exp_let a f => scoped k a /\ forall x, scoped (S k) (f (exp_fvar x))
 | v_exp_app a b | v_exp_set_box a b | v_exp_record_write a _ b => scoped k a /\ scoped k b
 | v_exp_tabs _ a | v_exp_tapp a _ | v_exp_box a | v_exp_unbox a | v_exp_seal a
 | v_exp_record_read a _ => scoped k a
 | v_exp_record r => scoped_record k r
 | _ => True
 end.
Parameter scoped_rview : forall k r, scoped_record k r <-> match rview r with
 | v_rec_empty => True
 | v_rec_exp _ e r => scoped k e /\ scoped_record k r
 | v_rec_ref _ _ r => scoped_record k r
 end.
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=from_atom x t u.
(* An admissible body is determined by its instance at any fresh name. *)
Parameter instantiate_fresh : forall f, Body f -> exists L:atoms, forall x, x `notin` L -> forall u, f u = from_atom x (f (exp_fvar x)) u.
Parameter exp_abs_ext : forall T f g, (forall u, f u = g u) -> exp_abs T f = exp_abs T g.
Parameter size_view : forall t,match view t with
| v_exp_bvar i => True
| v_exp_fvar x => True
| v_exp_abs T b => (forall x,size (b (exp_fvar x)) < size t)
| v_exp_app a b => size a < size t /\ size b < size t
| v_exp_tabs T a => size a < size t
| v_exp_tapp a T => size a < size t
| v_exp_let a b => size a < size t /\ (forall x,size (b (exp_fvar x)) < size t)
| v_exp_box a => size a < size t
| v_exp_unbox a => size a < size t
| v_exp_set_box a b => size a < size t /\ size b < size t
| v_exp_ref l => True
| v_exp_seal a => size a < size t
| v_exp_record r => rsize r < size t
| v_exp_record_read a x => size a < size t
| v_exp_record_write a x b => size a < size t /\ size b < size t
end.
Parameter rsize_view : forall t,match rview t with
| v_rec_empty  => True
| v_rec_exp x a r => size a < rsize t /\ rsize r < rsize t
| v_rec_ref x l r => rsize r < rsize t
end.
Parameter dom_rec_empty : record_dom (rec_empty )={}.
Parameter lookup_rec_empty : forall y , record_lookup_ref y (rec_empty )=None.
Parameter dom_rec_exp : forall x a r,  record_dom (rec_exp x a r)={{ x }} `union` record_dom r.
Parameter lookup_rec_exp : forall y x a r, record_lookup_ref y (rec_exp x a r)=None.
Parameter dom_rec_ref : forall x l r,  record_dom (rec_ref x l r)={{ x }} `union` record_dom r.
Parameter lookup_rec_ref : forall y x l r, record_lookup_ref y (rec_ref x l r)=(if y === x then Some l else record_lookup_ref y r).
Parameter open_te_record_rec : nat -> typ -> rec_comp -> rec_comp.
Parameter tyopen_exp_bvar : forall k U i, open_te_rec k U (exp_bvar i)=exp_bvar i.
Parameter tyopen_exp_fvar : forall k U x, open_te_rec k U (exp_fvar x)=exp_fvar x.
Parameter tyopen_exp_abs : forall k U T b, Body b -> exists g, Body g /\ open_te_rec k U (exp_abs T b)=exp_abs (open_tt_rec k U T) g /\ (forall x,g (exp_fvar x)=open_te_rec k U (b (exp_fvar x))).
Parameter tyopen_exp_app : forall k U a b, open_te_rec k U (exp_app a b)=exp_app (open_te_rec k U a) (open_te_rec k U b).
Parameter tyopen_exp_tabs : forall k U T a, open_te_rec k U (exp_tabs T a)=exp_tabs (open_tt_rec k U T) (open_te_rec (S k) U a).
Parameter tyopen_exp_tapp : forall k U a T, open_te_rec k U (exp_tapp a T)=exp_tapp (open_te_rec k U a) (open_tt_rec k U T).
Parameter tyopen_exp_let : forall k U a b, Body b -> exists g, Body g /\ open_te_rec k U (exp_let a b)=exp_let (open_te_rec k U a) g /\ (forall x,g (exp_fvar x)=open_te_rec k U (b (exp_fvar x))).
Parameter tyopen_exp_box : forall k U a, open_te_rec k U (exp_box a)=exp_box (open_te_rec k U a).
Parameter tyopen_exp_unbox : forall k U a, open_te_rec k U (exp_unbox a)=exp_unbox (open_te_rec k U a).
Parameter tyopen_exp_set_box : forall k U a b, open_te_rec k U (exp_set_box a b)=exp_set_box (open_te_rec k U a) (open_te_rec k U b).
Parameter tyopen_exp_ref : forall k U l, open_te_rec k U (exp_ref l)=exp_ref l.
Parameter tyopen_exp_seal : forall k U a, open_te_rec k U (exp_seal a)=exp_seal (open_te_rec k U a).
Parameter tyopen_exp_record : forall k U r, open_te_rec k U (exp_record r)=exp_record (open_te_record_rec k U r).
Parameter tyopen_exp_record_read : forall k U a x, open_te_rec k U (exp_record_read a x)=exp_record_read (open_te_rec k U a) x.
Parameter tyopen_exp_record_write : forall k U a x b, open_te_rec k U (exp_record_write a x b)=exp_record_write (open_te_rec k U a) x (open_te_rec k U b).
Parameter tyopen_rec_empty : forall k U , open_te_record_rec k U (rec_empty )=rec_empty .
Parameter tyopen_rec_exp : forall k U x a r, open_te_record_rec k U (rec_exp x a r)=rec_exp x (open_te_rec k U a) (open_te_record_rec k U r).
Parameter tyopen_rec_ref : forall k U x l r, open_te_record_rec k U (rec_ref x l r)=rec_ref x l (open_te_record_rec k U r).
Parameter body_uniform : forall f,Body f -> (forall u,f u=u) \/ forall u v,term_head (view(f u))=term_head(view(f v)).
Parameter fresh_eta : forall f g, Body f -> Body g -> exists L:atoms,
 forall x, x `notin` L -> f (exp_fvar x)=g (exp_fvar x) -> forall u, f u=g u.
Parameter subst_fields : atom -> exp -> rec_comp -> rec_comp.
Parameter subst_exp_app : forall x u a b, from_atom x (exp_app a b) u = exp_app (from_atom x a u) (from_atom x b u).
Parameter subst_exp_tapp : forall x u a T, from_atom x (exp_tapp a T) u = exp_tapp (from_atom x a u) T.
Parameter subst_exp_tabs : forall x u T a, from_atom x (exp_tabs T a) u = exp_tabs T (from_atom x a u).
Parameter subst_exp_box : forall x u a, from_atom x (exp_box a) u = exp_box (from_atom x a u).
Parameter subst_exp_unbox : forall x u a, from_atom x (exp_unbox a) u = exp_unbox (from_atom x a u).
Parameter subst_exp_set_box : forall x u a b, from_atom x (exp_set_box a b) u = exp_set_box (from_atom x a u) (from_atom x b u).
Parameter subst_exp_ref : forall x u l, from_atom x (exp_ref l) u = exp_ref l.
Parameter subst_exp_seal : forall x u a, from_atom x (exp_seal a) u = exp_seal (from_atom x a u).
Parameter subst_exp_record_read : forall x u a l, from_atom x (exp_record_read a l) u = exp_record_read (from_atom x a u) l.
Parameter subst_exp_record_write : forall x u a l b, from_atom x (exp_record_write a l b) u = exp_record_write (from_atom x a u) l (from_atom x b u).
Parameter subst_record : forall x r u, from_atom x (exp_record r) u = exp_record (subst_fields x u r).
Parameter subst_empty : forall x u, subst_fields x u rec_empty = rec_empty.
Parameter subst_field : forall x u l a r, subst_fields x u (rec_exp l a r) = rec_exp l (from_atom x a u) (subst_fields x u r).
Parameter subst_ref_field : forall x u l p r, subst_fields x u (rec_ref l p r) = rec_ref l p (subst_fields x u r).
Parameter subst_slot : forall x u i, from_atom x (exp_bvar i) u = if 0 == i then u else exp_bvar i.
Parameter exp_let_ext : forall a f g, (forall u, f u = g u) -> exp_let a f = exp_let a g.
End TermBinding.
Module Export Syntax : TermBinding.
Inductive raw : Set :=
  | r_exp_bvar : nat -> raw
  | r_exp_fvar : atom -> raw
  | r_exp_abs : typ -> raw -> raw
  | r_exp_app : raw -> raw -> raw
  | r_exp_tabs : typ -> raw -> raw
  | r_exp_tapp : raw -> typ -> raw
  | r_exp_let : raw -> raw -> raw

  | r_exp_box : raw -> raw
  | r_exp_unbox : raw -> raw
  | r_exp_set_box : raw -> raw -> raw
  | r_exp_ref : label -> raw

  | r_exp_seal : raw -> raw

  | r_exp_record : rawrec -> raw
  | r_exp_record_read : raw -> atom -> raw
  | r_exp_record_write: raw -> atom -> raw -> raw
with rawrec : Set :=


  | r_rec_empty : rawrec
  | r_rec_exp : atom -> raw -> rawrec -> rawrec
  | r_rec_ref : atom -> label -> rawrec -> rawrec
.

Fixpoint open_te_rec (K : nat) (U : typ) (e : raw) {struct e} : raw :=
  match e with
  | r_exp_bvar i => r_exp_bvar i
  | r_exp_fvar x => r_exp_fvar x
  | r_exp_abs V e1 => r_exp_abs  (open_tt_rec K U V)  (open_te_rec K U e1)
  | r_exp_app e1 e2 => r_exp_app  (open_te_rec K U e1) (open_te_rec K U e2)
  | r_exp_tabs V e1 => r_exp_tabs (open_tt_rec K U V)  (open_te_rec (S K) U e1)
  | r_exp_tapp e1 V => r_exp_tapp (open_te_rec K U e1) (open_tt_rec K U V)
  | r_exp_let e1 e2 => r_exp_let (open_te_rec K U e1) (open_te_rec K U e2)
  | r_exp_box e => r_exp_box (open_te_rec K U e)
  | r_exp_unbox e => r_exp_unbox (open_te_rec K U e)
  | r_exp_set_box b e => r_exp_set_box (open_te_rec K U b) (open_te_rec K U e)
  | r_exp_ref l => r_exp_ref l
  | r_exp_seal e => r_exp_seal (open_te_rec K U e)
  | r_exp_record r => r_exp_record (open_te_record_rec K U r)
  | r_exp_record_read e a => r_exp_record_read (open_te_rec K U e) a
  | r_exp_record_write e1 a e2 => r_exp_record_write (open_te_rec K U e1) a (open_te_rec K U e2)
  end
with
  open_te_record_rec (K : nat) (U : typ) (r : rawrec) {struct r} : rawrec :=
  match r with
  | r_rec_empty => r_rec_empty
  | r_rec_exp a e r => r_rec_exp a (open_te_rec K U e) (open_te_record_rec K U r)
  | r_rec_ref a l r => r_rec_ref a l (open_te_record_rec K U r)
  end.

Fixpoint open_ee_rec (k : nat) (f : raw) (e : raw)  {struct e} : raw :=
  match e with
  | r_exp_bvar i => if k == i then f else (r_exp_bvar i)
  | r_exp_fvar x => r_exp_fvar x
  | r_exp_abs V e1 => r_exp_abs V (open_ee_rec (S k) f e1)
  | r_exp_app e1 e2 => r_exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | r_exp_tabs V e1 => r_exp_tabs V (open_ee_rec k f e1)
  | r_exp_tapp e1 V => r_exp_tapp (open_ee_rec k f e1) V
  | r_exp_let e1 e2 => r_exp_let (open_ee_rec k f e1) (open_ee_rec (S k) f e2)
  | r_exp_box e => r_exp_box (open_ee_rec k f e)
  | r_exp_unbox e => r_exp_unbox (open_ee_rec k f  e)
  | r_exp_set_box b e => r_exp_set_box (open_ee_rec k f b) (open_ee_rec k f e)
  | r_exp_ref l => r_exp_ref l
  | r_exp_seal e => r_exp_seal (open_ee_rec k f e)
  | r_exp_record r => r_exp_record (open_ee_record_rec k f r)
  | r_exp_record_read e a => r_exp_record_read (open_ee_rec k f e) a
  | r_exp_record_write e1 a e2 => r_exp_record_write (open_ee_rec k f e1) a (open_ee_rec k f e2)
  end
with
  open_ee_record_rec (k : nat) (f : raw) (r : rawrec)  {struct r} : rawrec :=
  match r with
  | r_rec_empty => r_rec_empty
  | r_rec_exp a e r => r_rec_exp a (open_ee_rec k f e) (open_ee_record_rec k f r)
  | r_rec_ref a l r => r_rec_ref a l (open_ee_record_rec k f r)
  end.

Fixpoint fv  (t:raw) {struct t} : atoms := match t with
| r_exp_bvar i => {}
| r_exp_fvar x => {{ x }}
| r_exp_abs T b => (fv b)
| r_exp_app a b => ((fv a) `union` (fv b))
| r_exp_tabs T a => (fv a)
| r_exp_tapp a T => (fv a)
| r_exp_let a b => ((fv a) `union` (fv b))
| r_exp_box a => (fv a)
| r_exp_unbox a => (fv a)
| r_exp_set_box a b => ((fv a) `union` (fv b))
| r_exp_ref l => {}
| r_exp_seal a => (fv a)
| r_exp_record r => (fv_r r)
| r_exp_record_read a x => (fv a)
| r_exp_record_write a x b => ((fv a) `union` (fv b))
end
with fv_r  (t:rawrec) {struct t} : atoms := match t with
| r_rec_empty  => {}
| r_rec_exp x a r => ((fv a) `union` (fv_r r))
| r_rec_ref x l r => (fv_r r)
end.
Fixpoint close (k:nat) (y:atom) (t:raw) {struct t} : raw := match t with
| r_exp_bvar i => r_exp_bvar i
| r_exp_fvar x => if x == y then r_exp_bvar k else r_exp_fvar x
| r_exp_abs T b => r_exp_abs T (close (S k) y b)
| r_exp_app a b => r_exp_app (close k y a) (close k y b)
| r_exp_tabs T a => r_exp_tabs T (close k y a)
| r_exp_tapp a T => r_exp_tapp (close k y a) T
| r_exp_let a b => r_exp_let (close k y a) (close (S k) y b)
| r_exp_box a => r_exp_box (close k y a)
| r_exp_unbox a => r_exp_unbox (close k y a)
| r_exp_set_box a b => r_exp_set_box (close k y a) (close k y b)
| r_exp_ref l => r_exp_ref l
| r_exp_seal a => r_exp_seal (close k y a)
| r_exp_record r => r_exp_record (close_r k y r)
| r_exp_record_read a x => r_exp_record_read (close k y a) x
| r_exp_record_write a x b => r_exp_record_write (close k y a) x (close k y b)
end
with close_r (k:nat) (y:atom) (t:rawrec) {struct t} : rawrec := match t with
| r_rec_empty  => r_rec_empty 
| r_rec_exp x a r => r_rec_exp x (close k y a) (close_r k y r)
| r_rec_ref x l r => r_rec_ref x l (close_r k y r)
end.
Scheme mutual_exp := Induction for raw Sort Prop with mutual_rec := Induction for rawrec Sort Prop.
Combined Scheme raw_induction from mutual_exp,mutual_rec.
Lemma probe_vars :
 (forall e k, fv (open_ee_rec k (r_exp_record r_rec_empty) e)=fv e) /\
 (forall r k, fv_r (open_ee_record_rec k (r_exp_record r_rec_empty) r)=fv_r r).
Proof. apply raw_induction; simpl; intros; try reflexivity;
 try solve [repeat match goal with H : forall _, _ |- _ => progress rewrite H end; reflexivity].
 destruct (k == n); reflexivity.
Qed.
Lemma cancel :
 (forall e k x, x `notin` fv e -> close k x (open_ee_rec k (r_exp_fvar x) e)=e) /\
 (forall r k x, x `notin` fv_r r -> close_r k x (open_ee_record_rec k (r_exp_fvar x) r)=r).
Proof. apply raw_induction; simpl; intros; try reflexivity;
 try solve [f_equal; match goal with H : forall _ _, _ -> _ = _ |- _ => apply H; fsetdec end].
 - destruct (k == n); subst; simpl; try reflexivity; destruct (x == x); congruence.
 - destruct (a == x); subst; [exfalso; fsetdec|reflexivity].
Qed.
Definition exp := raw.
Definition rec_comp := rawrec.
Definition inst b u := open_ee_rec 0 u b.
Definition Body (f:exp->exp) := exists w,forall u,f u=inst w u.
Definition RecordBody (f:exp->rec_comp) := exists w,forall u,f u=open_ee_record_rec 0 u w.
Definition quote (f:exp->exp) :=
 let x:=proj1_sig (atom_fresh (fv (f (r_exp_record r_rec_empty)))) in close 0 x (f (r_exp_fvar x)).
Lemma quote_ext f g : (forall u,f u=g u)->quote f=quote g.
Proof. intros H; unfold quote; repeat rewrite H; reflexivity. Qed.
Lemma quote_inst w : quote (inst w)=w.
Proof. unfold quote, inst. apply (proj1 cancel). rewrite <- (proj1 probe_vars w 0). apply (proj2_sig (atom_fresh _)). Qed.
Definition exp_bvar := r_exp_bvar.
Definition exp_fvar := r_exp_fvar.
Definition exp_abs (T:typ) (b:(exp->exp)) :=r_exp_abs T (quote b).
Definition exp_app := r_exp_app.
Definition exp_tabs := r_exp_tabs.
Definition exp_tapp := r_exp_tapp.
Definition exp_let (a:exp) (b:(exp->exp)) :=r_exp_let a (quote b).
Definition exp_box := r_exp_box.
Definition exp_unbox := r_exp_unbox.
Definition exp_set_box := r_exp_set_box.
Definition exp_ref := r_exp_ref.
Definition exp_seal := r_exp_seal.
Definition exp_record := r_exp_record.
Definition exp_record_read := r_exp_record_read.
Definition exp_record_write := r_exp_record_write.
Definition rec_empty := r_rec_empty.
Definition rec_exp := r_rec_exp.
Definition rec_ref := r_rec_ref.
Definition view (t:exp) : eshape exp rec_comp := match t with
| r_exp_bvar i => v_exp_bvar i
| r_exp_fvar x => v_exp_fvar x
| r_exp_abs T b => v_exp_abs T (inst b)
| r_exp_app a b => v_exp_app a b
| r_exp_tabs T a => v_exp_tabs T a
| r_exp_tapp a T => v_exp_tapp a T
| r_exp_let a b => v_exp_let a (inst b)
| r_exp_box a => v_exp_box a
| r_exp_unbox a => v_exp_unbox a
| r_exp_set_box a b => v_exp_set_box a b
| r_exp_ref l => v_exp_ref l
| r_exp_seal a => v_exp_seal a
| r_exp_record r => v_exp_record r
| r_exp_record_read a x => v_exp_record_read a x
| r_exp_record_write a x b => v_exp_record_write a x b
end.
Definition rview (t:rec_comp) : rshape exp rec_comp := match t with
| r_rec_empty  => v_rec_empty 
| r_rec_exp x a r => v_rec_exp x a r
| r_rec_ref x l r => v_rec_ref x l r
end.
Definition pack (v:eshape exp rec_comp) : exp :=match v with
| v_exp_bvar i=>exp_bvar i
| v_exp_fvar x=>exp_fvar x
| v_exp_abs T b=>exp_abs T b
| v_exp_app a b=>exp_app a b
| v_exp_tabs T a=>exp_tabs T a
| v_exp_tapp a T=>exp_tapp a T
| v_exp_let a b=>exp_let a b
| v_exp_box a=>exp_box a
| v_exp_unbox a=>exp_unbox a
| v_exp_set_box a b=>exp_set_box a b
| v_exp_ref l=>exp_ref l
| v_exp_seal a=>exp_seal a
| v_exp_record r=>exp_record r
| v_exp_record_read a x=>exp_record_read a x
| v_exp_record_write a x b=>exp_record_write a x b
end.
Definition rpack (v:rshape exp rec_comp) : rec_comp :=match v with
| v_rec_empty =>rec_empty 
| v_rec_exp x a r=>rec_exp x a r
| v_rec_ref x l r=>rec_ref x l r
end.
Fixpoint record_dom (r : rawrec)  {struct r} : atoms :=
    match r with
    | r_rec_empty => {}
    | r_rec_exp a e r => {{ a }} `union` record_dom r
    | r_rec_ref a l r => {{ a }} `union` record_dom r
    end.

Fixpoint record_lookup_ref (a : atom) (r : rawrec) : option label :=
    match r with
    | r_rec_ref a' l r => if (a === a') then Some l else record_lookup_ref a r
    | _ => None
    end.

Lemma view_exp_bvar : forall (i:nat), view (exp_bvar i)=v_exp_bvar i.
Proof. intros; reflexivity. Qed.
Lemma view_exp_fvar : forall (x:atom), view (exp_fvar x)=v_exp_fvar x.
Proof. intros; reflexivity. Qed.
Lemma context_exp_fvar : forall (x:atom), Body (fun u=>exp_fvar x).
Proof. intros x ; exists (r_exp_fvar x); intro u; reflexivity. Qed.
Lemma view_exp_abs : forall (T:typ) (b:(exp->exp)), Body b -> exists g, view (exp_abs T b)=v_exp_abs T g /\ forall u,g u=b u.
Proof. intros T b [w H]. exists (inst w); split; [|intro; symmetry; apply H]. unfold exp_abs; rewrite (quote_ext _ _ H), quote_inst; reflexivity. Qed.
Lemma valid_exp_abs : forall t (T:typ) (b:(exp->exp)), view t=v_exp_abs T b -> Body b.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma view_exp_app : forall (a:exp) (b:exp), view (exp_app a b)=v_exp_app a b.
Proof. intros; reflexivity. Qed.
Lemma context_exp_app : forall (a:(exp->exp)) (b:(exp->exp)), Body a -> Body b -> Body (fun u=>exp_app (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]; exists (r_exp_app wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_exp_tabs : forall (T:typ) (a:exp), view (exp_tabs T a)=v_exp_tabs T a.
Proof. intros; reflexivity. Qed.
Lemma context_exp_tabs : forall (T:typ) (a:(exp->exp)), Body a -> Body (fun u=>exp_tabs T (a u)).
Proof. intros T a [wa Ha]; exists (r_exp_tabs T wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_exp_tapp : forall (a:exp) (T:typ), view (exp_tapp a T)=v_exp_tapp a T.
Proof. intros; reflexivity. Qed.
Lemma context_exp_tapp : forall (a:(exp->exp)) (T:typ), Body a -> Body (fun u=>exp_tapp (a u) T).
Proof. intros a T [wa Ha]; exists (r_exp_tapp wa T); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_exp_let : forall (a:exp) (b:(exp->exp)), Body b -> exists g, view (exp_let a b)=v_exp_let a g /\ forall u,g u=b u.
Proof. intros a b [w H]. exists (inst w); split; [|intro; symmetry; apply H]. unfold exp_let; rewrite (quote_ext _ _ H), quote_inst; reflexivity. Qed.
Lemma valid_exp_let : forall t (a:exp) (b:(exp->exp)), view t=v_exp_let a b -> Body b.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma view_exp_box : forall (a:exp), view (exp_box a)=v_exp_box a.
Proof. intros; reflexivity. Qed.
Lemma context_exp_box : forall (a:(exp->exp)), Body a -> Body (fun u=>exp_box (a u)).
Proof. intros a [wa Ha]; exists (r_exp_box wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_exp_unbox : forall (a:exp), view (exp_unbox a)=v_exp_unbox a.
Proof. intros; reflexivity. Qed.
Lemma context_exp_unbox : forall (a:(exp->exp)), Body a -> Body (fun u=>exp_unbox (a u)).
Proof. intros a [wa Ha]; exists (r_exp_unbox wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_exp_set_box : forall (a:exp) (b:exp), view (exp_set_box a b)=v_exp_set_box a b.
Proof. intros; reflexivity. Qed.
Lemma context_exp_set_box : forall (a:(exp->exp)) (b:(exp->exp)), Body a -> Body b -> Body (fun u=>exp_set_box (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]; exists (r_exp_set_box wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_exp_ref : forall (l:label), view (exp_ref l)=v_exp_ref l.
Proof. intros; reflexivity. Qed.
Lemma context_exp_ref : forall (l:label), Body (fun u=>exp_ref l).
Proof. intros l ; exists (r_exp_ref l); intro u; reflexivity. Qed.
Lemma view_exp_seal : forall (a:exp), view (exp_seal a)=v_exp_seal a.
Proof. intros; reflexivity. Qed.
Lemma context_exp_seal : forall (a:(exp->exp)), Body a -> Body (fun u=>exp_seal (a u)).
Proof. intros a [wa Ha]; exists (r_exp_seal wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_exp_record : forall (r:rec_comp), view (exp_record r)=v_exp_record r.
Proof. intros; reflexivity. Qed.
Lemma context_exp_record : forall (r:(exp->rec_comp)), RecordBody r -> Body (fun u=>exp_record (r u)).
Proof. intros r [wr Hr]; exists (r_exp_record wr); intro u; rewrite Hr; reflexivity. Qed.
Lemma view_exp_record_read : forall (a:exp) (x:atom), view (exp_record_read a x)=v_exp_record_read a x.
Proof. intros; reflexivity. Qed.
Lemma context_exp_record_read : forall (a:(exp->exp)) (x:atom), Body a -> Body (fun u=>exp_record_read (a u) x).
Proof. intros a x [wa Ha]; exists (r_exp_record_read wa x); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_exp_record_write : forall (a:exp) (x:atom) (b:exp), view (exp_record_write a x b)=v_exp_record_write a x b.
Proof. intros; reflexivity. Qed.
Lemma context_exp_record_write : forall (a:(exp->exp)) (x:atom) (b:(exp->exp)), Body a -> Body b -> Body (fun u=>exp_record_write (a u) x (b u)).
Proof. intros a x b [wa Ha] [wb Hb]; exists (r_exp_record_write wa x wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_rec_empty : rview (rec_empty )=v_rec_empty .
Proof. intros; reflexivity. Qed.
Lemma context_rec_empty : RecordBody (fun u=>rec_empty ).
Proof. intros  ; exists (r_rec_empty ); intro u; reflexivity. Qed.
Lemma view_rec_exp : forall (x:atom) (a:exp) (r:rec_comp), rview (rec_exp x a r)=v_rec_exp x a r.
Proof. intros; reflexivity. Qed.
Lemma context_rec_exp : forall (x:atom) (a:(exp->exp)) (r:(exp->rec_comp)), Body a -> RecordBody r -> RecordBody (fun u=>rec_exp x (a u) (r u)).
Proof. intros x a r [wa Ha] [wr Hr]; exists (r_rec_exp x wa wr); intro u; rewrite Ha; rewrite Hr; reflexivity. Qed.
Lemma view_rec_ref : forall (x:atom) (l:label) (r:rec_comp), rview (rec_ref x l r)=v_rec_ref x l r.
Proof. intros; reflexivity. Qed.
Lemma context_rec_ref : forall (x:atom) (l:label) (r:(exp->rec_comp)), RecordBody r -> RecordBody (fun u=>rec_ref x l (r u)).
Proof. intros x l r [wr Hr]; exists (r_rec_ref x l wr); intro u; rewrite Hr; reflexivity. Qed.
Lemma pack_view : forall e,pack(view e)=e.
Proof. intros e; destruct e; simpl; unfold exp_abs,exp_let; try rewrite quote_inst; reflexivity. Qed.
Lemma pack_rview : forall r,rpack(rview r)=r.
Proof. destruct r; reflexivity. Qed.
Lemma body_id : Body (fun u=>u).
Proof. exists (r_exp_bvar 0); reflexivity. Qed.
Definition from_atom x t u := inst (close 0 x t) u.
Lemma body_template : forall f, Body f <-> exists x t, forall u,f u=from_atom x t u.
Proof.
 intros f; split; [intros [w H]|intros [x [t H]]].
 - destruct (atom_fresh (fv w)) as [x Fresh]. exists x, (inst w (r_exp_fvar x)).
   intros u; rewrite H; unfold from_atom,inst; rewrite (proj1 cancel w 0 x Fresh); reflexivity.
 - exists (close 0 x t); exact H.
Qed.
Lemma instantiate_fresh : forall f, Body f -> exists L:atoms, forall x, x `notin` L -> forall u, f u = from_atom x (f (exp_fvar x)) u.
Proof.
  intros f [w H]. exists (fv w). intros x Fresh u.
  rewrite (H u), (H (exp_fvar x)). unfold from_atom, inst, exp_fvar.
  now rewrite (proj1 cancel w 0 x Fresh).
Qed.
Lemma exp_abs_ext T f g : (forall u, f u = g u) -> exp_abs T f = exp_abs T g.
Proof. intro H; unfold exp_abs; now rewrite (quote_ext _ _ H). Qed.
Fixpoint size (e:raw) : nat := match e with
| r_exp_bvar i => S (0)
| r_exp_fvar x => S (0)
| r_exp_abs T b => S ((size b))
| r_exp_app a b => S ((size a) + (size b))
| r_exp_tabs T a => S ((size a))
| r_exp_tapp a T => S ((size a))
| r_exp_let a b => S ((size a) + (size b))
| r_exp_box a => S ((size a))
| r_exp_unbox a => S ((size a))
| r_exp_set_box a b => S ((size a) + (size b))
| r_exp_ref l => S (0)
| r_exp_seal a => S ((size a))
| r_exp_record r => S ((rsize r))
| r_exp_record_read a x => S ((size a))
| r_exp_record_write a x b => S ((size a) + (size b))
end with rsize (e:rawrec) : nat := match e with
| r_rec_empty  => S (0)
| r_rec_exp x a r => S ((size a) + (rsize r))
| r_rec_ref x l r => S ((rsize r))
end.
Lemma open_sizes :
 (forall e k x,size (open_ee_rec k (r_exp_fvar x) e)=size e) /\
 (forall r k x,rsize (open_ee_record_rec k (r_exp_fvar x) r)=rsize r).
Proof. apply raw_induction; simpl; intros; try reflexivity;
 try solve [repeat match goal with H : forall _ _, _ |- _ => progress rewrite H end; reflexivity].
 destruct (k == n); reflexivity. Qed.
Lemma size_view : forall t,match view t with
| v_exp_bvar i => True
| v_exp_fvar x => True
| v_exp_abs T b => (forall x,size (b (exp_fvar x)) < size t)
| v_exp_app a b => size a < size t /\ size b < size t
| v_exp_tabs T a => size a < size t
| v_exp_tapp a T => size a < size t
| v_exp_let a b => size a < size t /\ (forall x,size (b (exp_fvar x)) < size t)
| v_exp_box a => size a < size t
| v_exp_unbox a => size a < size t
| v_exp_set_box a b => size a < size t /\ size b < size t
| v_exp_ref l => True
| v_exp_seal a => size a < size t
| v_exp_record r => rsize r < size t
| v_exp_record_read a x => size a < size t
| v_exp_record_write a x b => size a < size t /\ size b < size t
end.
Proof. intro t; destruct t; simpl; unfold inst,exp_fvar; repeat split; intros; try rewrite (proj1 open_sizes); lia. Qed.
Lemma rsize_view : forall t,match rview t with
| v_rec_empty  => True
| v_rec_exp x a r => size a < rsize t /\ rsize r < rsize t
| v_rec_ref x l r => rsize r < rsize t
end.
Proof. intro t; destruct t; simpl; unfold inst,exp_fvar; repeat split; intros; try rewrite (proj1 open_sizes); lia. Qed.
Lemma dom_rec_empty : record_dom (rec_empty )={}.
Proof. intros; reflexivity. Qed.
Lemma lookup_rec_empty : forall y , record_lookup_ref y (rec_empty )=None.
Proof. reflexivity. Qed.
Lemma dom_rec_exp : forall x a r,  record_dom (rec_exp x a r)={{ x }} `union` record_dom r.
Proof. intros; reflexivity. Qed.
Lemma lookup_rec_exp : forall y x a r, record_lookup_ref y (rec_exp x a r)=None.
Proof. reflexivity. Qed.
Lemma dom_rec_ref : forall x l r,  record_dom (rec_ref x l r)={{ x }} `union` record_dom r.
Proof. intros; reflexivity. Qed.
Lemma lookup_rec_ref : forall y x l r, record_lookup_ref y (rec_ref x l r)=(if y === x then Some l else record_lookup_ref y r).
Proof. reflexivity. Qed.
Lemma types_after_open :
 (forall e k j T x,open_te_rec k T (open_ee_rec j (r_exp_fvar x) e)=
                     open_ee_rec j (r_exp_fvar x) (open_te_rec k T e)) /\
 (forall r k j T x,open_te_record_rec k T (open_ee_record_rec j (r_exp_fvar x) r)=
                     open_ee_record_rec j (r_exp_fvar x) (open_te_record_rec k T r)).
Proof. apply raw_induction; simpl; intros; try reflexivity;
 try solve [f_equal; eauto]. destruct (j == n); reflexivity.
Qed.
Lemma tyopen_exp_bvar : forall k U i, open_te_rec k U (exp_bvar i)=exp_bvar i.
Proof. reflexivity. Qed.
Lemma tyopen_exp_fvar : forall k U x, open_te_rec k U (exp_fvar x)=exp_fvar x.
Proof. reflexivity. Qed.
Lemma tyopen_exp_abs : forall k U T b, Body b -> exists g, Body g /\ open_te_rec k U (exp_abs T b)=exp_abs (open_tt_rec k U T) g /\ (forall x,g (exp_fvar x)=open_te_rec k U (b (exp_fvar x))).
Proof. intros k U T b [w H]. exists (inst (open_te_rec k U w)). split; [eexists; reflexivity|]. split.
 - unfold exp_abs; rewrite (quote_ext _ _ H), !quote_inst; reflexivity.
 - intros x; rewrite H. unfold inst,exp_fvar; symmetry; apply (proj1 types_after_open). Qed.
Lemma tyopen_exp_app : forall k U a b, open_te_rec k U (exp_app a b)=exp_app (open_te_rec k U a) (open_te_rec k U b).
Proof. reflexivity. Qed.
Lemma tyopen_exp_tabs : forall k U T a, open_te_rec k U (exp_tabs T a)=exp_tabs (open_tt_rec k U T) (open_te_rec (S k) U a).
Proof. reflexivity. Qed.
Lemma tyopen_exp_tapp : forall k U a T, open_te_rec k U (exp_tapp a T)=exp_tapp (open_te_rec k U a) (open_tt_rec k U T).
Proof. reflexivity. Qed.
Lemma tyopen_exp_let : forall k U a b, Body b -> exists g, Body g /\ open_te_rec k U (exp_let a b)=exp_let (open_te_rec k U a) g /\ (forall x,g (exp_fvar x)=open_te_rec k U (b (exp_fvar x))).
Proof. intros k U a b [w H]. exists (inst (open_te_rec k U w)). split; [eexists; reflexivity|]. split.
 - unfold exp_let; rewrite (quote_ext _ _ H), !quote_inst; reflexivity.
 - intros x; rewrite H. unfold inst,exp_fvar; symmetry; apply (proj1 types_after_open). Qed.
Lemma tyopen_exp_box : forall k U a, open_te_rec k U (exp_box a)=exp_box (open_te_rec k U a).
Proof. reflexivity. Qed.
Lemma tyopen_exp_unbox : forall k U a, open_te_rec k U (exp_unbox a)=exp_unbox (open_te_rec k U a).
Proof. reflexivity. Qed.
Lemma tyopen_exp_set_box : forall k U a b, open_te_rec k U (exp_set_box a b)=exp_set_box (open_te_rec k U a) (open_te_rec k U b).
Proof. reflexivity. Qed.
Lemma tyopen_exp_ref : forall k U l, open_te_rec k U (exp_ref l)=exp_ref l.
Proof. reflexivity. Qed.
Lemma tyopen_exp_seal : forall k U a, open_te_rec k U (exp_seal a)=exp_seal (open_te_rec k U a).
Proof. reflexivity. Qed.
Lemma tyopen_exp_record : forall k U r, open_te_rec k U (exp_record r)=exp_record (open_te_record_rec k U r).
Proof. reflexivity. Qed.
Lemma tyopen_exp_record_read : forall k U a x, open_te_rec k U (exp_record_read a x)=exp_record_read (open_te_rec k U a) x.
Proof. reflexivity. Qed.
Lemma tyopen_exp_record_write : forall k U a x b, open_te_rec k U (exp_record_write a x b)=exp_record_write (open_te_rec k U a) x (open_te_rec k U b).
Proof. reflexivity. Qed.
Lemma tyopen_rec_empty : forall k U , open_te_record_rec k U (rec_empty )=rec_empty .
Proof. reflexivity. Qed.
Lemma tyopen_rec_exp : forall k U x a r, open_te_record_rec k U (rec_exp x a r)=rec_exp x (open_te_rec k U a) (open_te_record_rec k U r).
Proof. reflexivity. Qed.
Lemma tyopen_rec_ref : forall k U x l r, open_te_record_rec k U (rec_ref x l r)=rec_ref x l (open_te_record_rec k U r).
Proof. reflexivity. Qed.
Lemma body_uniform : forall f,Body f -> (forall u,f u=u) \/ forall u v,term_head (view(f u))=term_head(view(f v)).
Proof. intros f [w H]; destruct w; try solve [right; intros u v; rewrite (H u),(H v); reflexivity].
 destruct n; [left; exact H|right; intros u v; rewrite (H u),(H v); reflexivity].
Qed.
Lemma fresh_eta : forall f g, Body f -> Body g -> exists L:atoms,
 forall x, x `notin` L -> f (exp_fvar x)=g (exp_fvar x) -> forall u, f u=g u.
Proof.
 intros f g [b B] [c C]; exists (fv b `union` fv c); intros x F E u.
 rewrite (B (exp_fvar x)),(C (exp_fvar x)) in E.
 apply (f_equal (close 0 x)) in E; unfold inst,exp_fvar in E.
 assert (Fb:x `notin` fv b) by fsetdec. assert (Fc:x `notin` fv c) by fsetdec.
 rewrite (proj1 cancel b 0 x Fb),(proj1 cancel c 0 x Fc) in E.
 rewrite (B u),(C u); now subst.
Qed.

Fixpoint scoped (k:nat) (e:raw) : Prop := match e with
 | r_exp_bvar i => i < k
 | r_exp_abs _ b => scoped (S k) b
 | r_exp_let a b => scoped k a /\ scoped (S k) b
 | r_exp_app a b | r_exp_set_box a b | r_exp_record_write a _ b => scoped k a /\ scoped k b
 | r_exp_tabs _ a | r_exp_tapp a _ | r_exp_box a | r_exp_unbox a | r_exp_seal a
 | r_exp_record_read a _ => scoped k a
 | r_exp_record r => scoped_record k r
 | _ => True
 end
with scoped_record (k:nat) (r:rawrec) : Prop := match r with
 | r_rec_empty => True
 | r_rec_exp _ e r => scoped k e /\ scoped_record k r
 | r_rec_ref _ _ r => scoped_record k r
 end.
Definition free_names := fv.
Lemma free_names_ref l : free_names (exp_ref l) = {}.
Proof. reflexivity. Qed.
Lemma free_names_seal e : free_names (exp_seal e) = free_names e.
Proof. reflexivity. Qed.
Lemma free_names_empty : free_names (exp_record rec_empty) = {}.
Proof. reflexivity. Qed.
Lemma from_atom_fvar x y u :
  from_atom x (exp_fvar y) u = if y == x then u else exp_fvar y.
Proof.
  unfold from_atom, inst, exp_fvar. simpl.
  destruct (y == x); reflexivity.
Qed.

Local Lemma scoped_open_name :
  (forall e d k x, d < k -> scoped k e <-> scoped k (open_ee_rec d (exp_fvar x) e)) /\
  (forall r d k x, d < k -> scoped_record k r <-> scoped_record k (open_ee_record_rec d (exp_fvar x) r)).
Proof.
  apply raw_induction; intros; simpl; try reflexivity.
  { destruct (d == n); simpl; try reflexivity. subst; tauto. }
  all: repeat match goal with
    | H : forall d k x, d < k -> _ <-> _ |- context [scoped ?j (open_ee_rec ?i (exp_fvar ?x) _)] =>
        progress rewrite <- (H i j x) by lia
    | H : forall d k x, d < k -> _ <-> _ |- context [scoped_record ?j (open_ee_record_rec ?i (exp_fvar ?x) _)] =>
        progress rewrite <- (H i j x) by lia
    end; reflexivity.
Qed.
Local Lemma scoped_body_open k b :
  scoped (S k) b <-> forall x, scoped (S k) (inst b (exp_fvar x)).
Proof.
  split.
  - intros H x. apply (proj1 scoped_open_name b 0 (S k) x); [lia|exact H].
  - intro H. destruct (atom_fresh {}) as [x _].
    apply (proj1 scoped_open_name b 0 (S k) x); [lia|apply H].
Qed.
Lemma scoped_view k e : scoped k e <-> match view e with
 | v_exp_bvar i => i < k
 | v_exp_abs _ f => forall x, scoped (S k) (f (exp_fvar x))
 | v_exp_let a f => scoped k a /\ forall x, scoped (S k) (f (exp_fvar x))
 | v_exp_app a b | v_exp_set_box a b | v_exp_record_write a _ b => scoped k a /\ scoped k b
 | v_exp_tabs _ a | v_exp_tapp a _ | v_exp_box a | v_exp_unbox a | v_exp_seal a
 | v_exp_record_read a _ => scoped k a
 | v_exp_record r => scoped_record k r
 | _ => True
 end.
Proof. destruct e; simpl; try reflexivity; now rewrite scoped_body_open. Qed.
Lemma scoped_rview k r : scoped_record k r <-> match rview r with
 | v_rec_empty => True
 | v_rec_exp _ e r => scoped k e /\ scoped_record k r
 | v_rec_ref _ _ r => scoped_record k r
 end.
Proof. destruct r; reflexivity. Qed.

Local Lemma close_avoids_name :
  (forall e k y, y `notin` fv e -> close k y e = e) /\
  (forall r k y, y `notin` fv_r r -> close_r k y r = r).
Proof.
  apply raw_induction; intros; simpl in *; try reflexivity.
  { destruct (a == y); [subst; exfalso; fsetdec|reflexivity]. }
  all: f_equal; match goal with H : forall _ _, _ -> _ = _ |- _ => apply H; fsetdec end.
Qed.

Local Lemma open_under_close :
  (forall e k x y u, x <> y -> scoped k e -> y `notin` fv u ->
    open_ee_rec (S k) u (close (S k) x (close k y e)) =
      close k y (open_ee_rec k u (close k x e))) /\
  (forall r k x y u, x <> y -> scoped_record k r -> y `notin` fv u ->
    open_ee_record_rec (S k) u (close_r (S k) x (close_r k y r)) =
      close_r k y (open_ee_record_rec k u (close_r k x r))).
Proof.
  apply raw_induction; intros; try reflexivity.
  { cbn [scoped close open_ee_rec] in *. destruct (S k == n), (k == n); simpl; try reflexivity; lia. }
  { cbn [close]. destruct (a == y) as [->|F].
    - cbn [close]. destruct (y == x); [congruence|].
      cbn [open_ee_rec close]. destruct (S k == k); [lia|].
      destruct (y == y); congruence.
    - cbn [close]. destruct (a == x).
      + cbn [open_ee_rec]. destruct (S k == S k), (k == k); try congruence.
        symmetry. now apply (proj1 close_avoids_name).
      + cbn [open_ee_rec close]. destruct (a == y); congruence. }
  all: simpl in *; f_equal; intuition eauto.
Qed.

Lemma from_atom_abs x y T e u :
  x <> y -> scoped 0 e -> y `notin` free_names u ->
  from_atom x (exp_abs T (from_atom y e)) u =
    exp_abs T (from_atom y (from_atom x e u)).
Proof.
  intros. unfold from_atom, exp_abs. rewrite !quote_inst.
  unfold inst. simpl. f_equal. now apply (proj1 open_under_close).
Qed.
Lemma from_atom_let x y a e u :
  x <> y -> scoped 0 e -> y `notin` free_names u ->
  from_atom x (exp_let a (from_atom y e)) u =
    exp_let (from_atom x a u) (from_atom y (from_atom x e u)).
Proof.
  intros. unfold from_atom, exp_let. rewrite !quote_inst.
  unfold inst. simpl. f_equal. now apply (proj1 open_under_close).
Qed.
Definition subst_fields := fun x u r => open_ee_record_rec 0 u (close_r 0 x r).

Lemma subst_exp_app : forall x u a b, from_atom x (exp_app a b) u = exp_app (from_atom x a u) (from_atom x b u).
Proof. reflexivity. Qed.

Lemma subst_exp_tapp : forall x u a T, from_atom x (exp_tapp a T) u = exp_tapp (from_atom x a u) T.
Proof. reflexivity. Qed.

Lemma subst_exp_tabs : forall x u T a, from_atom x (exp_tabs T a) u = exp_tabs T (from_atom x a u).
Proof. reflexivity. Qed.

Lemma subst_exp_box : forall x u a, from_atom x (exp_box a) u = exp_box (from_atom x a u).
Proof. reflexivity. Qed.

Lemma subst_exp_unbox : forall x u a, from_atom x (exp_unbox a) u = exp_unbox (from_atom x a u).
Proof. reflexivity. Qed.

Lemma subst_exp_set_box : forall x u a b, from_atom x (exp_set_box a b) u = exp_set_box (from_atom x a u) (from_atom x b u).
Proof. reflexivity. Qed.

Lemma subst_exp_ref : forall x u l, from_atom x (exp_ref l) u = exp_ref l.
Proof. reflexivity. Qed.

Lemma subst_exp_seal : forall x u a, from_atom x (exp_seal a) u = exp_seal (from_atom x a u).
Proof. reflexivity. Qed.

Lemma subst_exp_record_read : forall x u a l, from_atom x (exp_record_read a l) u = exp_record_read (from_atom x a u) l.
Proof. reflexivity. Qed.

Lemma subst_exp_record_write : forall x u a l b, from_atom x (exp_record_write a l b) u = exp_record_write (from_atom x a u) l (from_atom x b u).
Proof. reflexivity. Qed.

Lemma subst_record : forall x r u, from_atom x (exp_record r) u = exp_record (subst_fields x u r).
Proof. reflexivity. Qed.

Lemma subst_empty : forall x u, subst_fields x u rec_empty = rec_empty.
Proof. reflexivity. Qed.

Lemma subst_field : forall x u l a r, subst_fields x u (rec_exp l a r) = rec_exp l (from_atom x a u) (subst_fields x u r).
Proof. reflexivity. Qed.

Lemma subst_ref_field : forall x u l p r, subst_fields x u (rec_ref l p r) = rec_ref l p (subst_fields x u r).
Proof. reflexivity. Qed.

Lemma subst_slot : forall x u i, from_atom x (exp_bvar i) u = if 0 == i then u else exp_bvar i.
Proof. reflexivity. Qed.
Lemma exp_let_ext a f g : (forall u, f u = g u) -> exp_let a f = exp_let a g.
Proof. intro H; unfold exp_let; now rewrite (quote_ext _ _ H). Qed.
End Syntax.
