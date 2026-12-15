Require Export Metalib.Metatheory.
From Stdlib Require Import Lia.

(* Bounds of forall and type abstractions are outside the scope of the binder. *)
Inductive typ_shape (T BT:Set) : Set :=
 | s_typ_nat : typ_shape T BT
 | s_typ_top : typ_shape T BT
 | s_typ_bvar : nat -> typ_shape T BT
 | s_typ_fvar : var -> typ_shape T BT
 | s_typ_arrow : T -> T -> typ_shape T BT
 | s_typ_all : T -> BT -> typ_shape T BT
 | s_typ_mu : BT -> typ_shape T BT
 | s_typ_label : var -> T -> typ_shape T BT
 | s_typ_rcd_nil : typ_shape T BT
 | s_typ_rcd_cons : var -> T -> T -> typ_shape T BT.
Arguments s_typ_nat {T BT}.
Arguments s_typ_top {T BT}.
Arguments s_typ_bvar {T BT}.
Arguments s_typ_fvar {T BT}.
Arguments s_typ_arrow {T BT}.
Arguments s_typ_all {T BT}.
Arguments s_typ_mu {T BT}.
Arguments s_typ_label {T BT}.
Arguments s_typ_rcd_nil {T BT}.
Arguments s_typ_rcd_cons {T BT}.
Inductive exp_shape (T E BE:Set) : Set :=
 | s_exp_bvar : nat -> exp_shape T E BE
 | s_exp_fvar : atom -> exp_shape T E BE
 | s_exp_abs : T -> E -> exp_shape T E BE
 | s_exp_app : E -> E -> exp_shape T E BE
 | s_exp_tabs : T -> BE -> exp_shape T E BE
 | s_exp_tapp : E -> T -> exp_shape T E BE
 | s_exp_nat : exp_shape T E BE
 | s_exp_unfold : T -> E -> exp_shape T E BE
 | s_exp_fold : T -> E -> exp_shape T E BE
 | s_exp_rcd_nil : exp_shape T E BE
 | s_exp_rcd_cons : var -> E -> E -> exp_shape T E BE
 | s_exp_rcd_proj : E -> var -> exp_shape T E BE.
Arguments s_exp_bvar {T E BE}.
Arguments s_exp_fvar {T E BE}.
Arguments s_exp_abs {T E BE}.
Arguments s_exp_app {T E BE}.
Arguments s_exp_tabs {T E BE}.
Arguments s_exp_tapp {T E BE}.
Arguments s_exp_nat {T E BE}.
Arguments s_exp_unfold {T E BE}.
Arguments s_exp_fold {T E BE}.
Arguments s_exp_rcd_nil {T E BE}.
Arguments s_exp_rcd_cons {T E BE}.
Arguments s_exp_rcd_proj {T E BE}.
Definition tag_typ {T:Set}{BT:Set} (a:typ_shape T BT) : nat := match a with
 | s_typ_nat  => 0
 | s_typ_top  => 1
 | s_typ_bvar _ => 2
 | s_typ_fvar _ => 3
 | s_typ_arrow _ _ => 4
 | s_typ_all _ _ => 5
 | s_typ_mu _ => 6
 | s_typ_label _ _ => 7
 | s_typ_rcd_nil  => 8
 | s_typ_rcd_cons _ _ _ => 9
 end.
Definition tag_exp {T:Set}{E:Set}{BE:Set} (a:exp_shape T E BE) : nat := match a with
 | s_exp_bvar _ => 0
 | s_exp_fvar _ => 1
 | s_exp_abs _ _ => 2
 | s_exp_app _ _ => 3
 | s_exp_tabs _ _ => 4
 | s_exp_tapp _ _ => 5
 | s_exp_nat  => 6
 | s_exp_unfold _ _ => 7
 | s_exp_fold _ _ => 8
 | s_exp_rcd_nil  => 9
 | s_exp_rcd_cons _ _ _ => 10
 | s_exp_rcd_proj _ _ => 11
 end.

Module Type HigherOrder.
Parameter typ exp tbinder ebinder : Set.
Parameter run_t : tbinder -> typ -> typ.
Parameter run_e : ebinder -> typ -> exp.
Parameter bind_t : (typ -> typ) -> tbinder.
Parameter bind_e : (typ -> exp) -> ebinder.
Parameter abstract_t : atom -> typ -> tbinder.
Parameter abstract_e : atom -> exp -> ebinder.
Parameter view_typ : typ -> typ_shape typ tbinder.
Parameter typ_nat : typ.
Parameter typ_top : typ.
Parameter typ_bvar : nat -> typ.
Parameter typ_fvar : var -> typ.
Parameter typ_arrow : typ -> typ -> typ.
Parameter typ_all : typ -> tbinder -> typ.
Parameter typ_mu : tbinder -> typ.
Parameter typ_label : var -> typ -> typ.
Parameter typ_rcd_nil : typ.
Parameter typ_rcd_cons : var -> typ -> typ -> typ.
Definition pack_typ (v:typ_shape typ tbinder) : typ := match v with
 | s_typ_nat  => typ_nat 
 | s_typ_top  => typ_top 
 | s_typ_bvar p => typ_bvar p
 | s_typ_fvar p => typ_fvar p
 | s_typ_arrow p q => typ_arrow p q
 | s_typ_all p q => typ_all p q
 | s_typ_mu p => typ_mu p
 | s_typ_label p q => typ_label p q
 | s_typ_rcd_nil  => typ_rcd_nil 
 | s_typ_rcd_cons p q r => typ_rcd_cons p q r
 end.
Parameter pack_view_typ : forall a, pack_typ (view_typ a)=a.
Parameter view_typ_nat : view_typ (typ_nat ) = s_typ_nat .
Parameter view_typ_top : view_typ (typ_top ) = s_typ_top .
Parameter view_typ_bvar : forall p, view_typ (typ_bvar p) = s_typ_bvar p.
Parameter view_typ_fvar : forall p, view_typ (typ_fvar p) = s_typ_fvar p.
Parameter view_typ_arrow : forall p q, view_typ (typ_arrow p q) = s_typ_arrow p q.
Parameter view_typ_all : forall p q, view_typ (typ_all p q) = s_typ_all p q.
Parameter view_typ_mu : forall p, view_typ (typ_mu p) = s_typ_mu p.
Parameter view_typ_label : forall p q, view_typ (typ_label p q) = s_typ_label p q.
Parameter view_typ_rcd_nil : view_typ (typ_rcd_nil ) = s_typ_rcd_nil .
Parameter view_typ_rcd_cons : forall p q r, view_typ (typ_rcd_cons p q r) = s_typ_rcd_cons p q r.
Parameter view_exp : exp -> exp_shape typ exp ebinder.
Parameter exp_bvar : nat -> exp.
Parameter exp_fvar : atom -> exp.
Parameter exp_abs : typ -> exp -> exp.
Parameter exp_app : exp -> exp -> exp.
Parameter exp_tabs : typ -> ebinder -> exp.
Parameter exp_tapp : exp -> typ -> exp.
Parameter exp_nat : exp.
Parameter exp_unfold : typ -> exp -> exp.
Parameter exp_fold : typ -> exp -> exp.
Parameter exp_rcd_nil : exp.
Parameter exp_rcd_cons : var -> exp -> exp -> exp.
Parameter exp_rcd_proj : exp -> var -> exp.
Definition pack_exp (v:exp_shape typ exp ebinder) : exp := match v with
 | s_exp_bvar p => exp_bvar p
 | s_exp_fvar p => exp_fvar p
 | s_exp_abs p q => exp_abs p q
 | s_exp_app p q => exp_app p q
 | s_exp_tabs p q => exp_tabs p q
 | s_exp_tapp p q => exp_tapp p q
 | s_exp_nat  => exp_nat 
 | s_exp_unfold p q => exp_unfold p q
 | s_exp_fold p q => exp_fold p q
 | s_exp_rcd_nil  => exp_rcd_nil 
 | s_exp_rcd_cons p q r => exp_rcd_cons p q r
 | s_exp_rcd_proj p q => exp_rcd_proj p q
 end.
Parameter pack_view_exp : forall a, pack_exp (view_exp a)=a.
Parameter view_exp_bvar : forall p, view_exp (exp_bvar p) = s_exp_bvar p.
Parameter view_exp_fvar : forall p, view_exp (exp_fvar p) = s_exp_fvar p.
Parameter view_exp_abs : forall p q, view_exp (exp_abs p q) = s_exp_abs p q.
Parameter view_exp_app : forall p q, view_exp (exp_app p q) = s_exp_app p q.
Parameter view_exp_tabs : forall p q, view_exp (exp_tabs p q) = s_exp_tabs p q.
Parameter view_exp_tapp : forall p q, view_exp (exp_tapp p q) = s_exp_tapp p q.
Parameter view_exp_nat : view_exp (exp_nat ) = s_exp_nat .
Parameter view_exp_unfold : forall p q, view_exp (exp_unfold p q) = s_exp_unfold p q.
Parameter view_exp_fold : forall p q, view_exp (exp_fold p q) = s_exp_fold p q.
Parameter view_exp_rcd_nil : view_exp (exp_rcd_nil ) = s_exp_rcd_nil .
Parameter view_exp_rcd_cons : forall p q r, view_exp (exp_rcd_cons p q r) = s_exp_rcd_cons p q r.
Parameter view_exp_rcd_proj : forall p q, view_exp (exp_rcd_proj p q) = s_exp_rcd_proj p q.
Parameter open_ee_rec : nat -> exp -> exp -> exp.
Parameter term_under : nat -> exp -> ebinder -> ebinder.
Parameter type_open_t : nat -> typ -> typ -> typ.
Parameter type_open_e : nat -> typ -> exp -> exp.
Parameter type_open_under : nat -> typ -> ebinder -> ebinder.
Parameter type_open_t_nat : forall k U, type_open_t k U typ_nat = typ_nat.
Parameter type_open_t_top : forall k U, type_open_t k U typ_top = typ_top.
Parameter type_open_e_nat : forall k U, type_open_e k U exp_nat = exp_nat.
Parameter type_open_e_abs : forall k U T e,
  type_open_e k U (exp_abs T e) = exp_abs (type_open_t k U T) (type_open_e k U e).
Parameter type_open_e_tabs : forall k U T b,
  type_open_e k U (exp_tabs T b) = exp_tabs (type_open_t k U T) (type_open_under (S k) U b).
Parameter height_t : typ->nat.
Parameter height_bt : tbinder->nat.
Parameter names_t : typ->atoms.
Parameter type_open_under_abstract : forall k U x e,
  x \notin names_t U -> type_open_under (S k) U (abstract_e x e) =
    abstract_e x (type_open_e (S k) U e).
Parameter names_bt : tbinder->atoms.
Parameter names_view_t : forall a, names_t a = match view_typ a with
 | s_typ_nat  => {}
 | s_typ_top  => {}
 | s_typ_bvar p => {}
 | s_typ_fvar p => (union {} (singleton p))
 | s_typ_arrow p q => (union (union {} (names_t p)) (names_t q))
 | s_typ_all p q => (union (union {} (names_t p)) (names_bt q))
 | s_typ_mu p => (union {} (names_bt p))
 | s_typ_label p q => (union {} (names_t q))
 | s_typ_rcd_nil  => {}
 | s_typ_rcd_cons p q r => (union (union {} (names_t q)) (names_t r))
 end.
Parameter height_view_t : forall a, height_t a = match view_typ a with
 | s_typ_nat  => S (0)
 | s_typ_top  => S (0)
 | s_typ_bvar p => S (0)
 | s_typ_fvar p => S (0)
 | s_typ_arrow p q => S (Nat.max (Nat.max 0 (height_t p)) (height_t q))
 | s_typ_all p q => S (Nat.max (Nat.max 0 (height_t p)) (height_bt q))
 | s_typ_mu p => S (Nat.max 0 (height_bt p))
 | s_typ_label p q => S (Nat.max 0 (height_t q))
 | s_typ_rcd_nil  => S (0)
 | s_typ_rcd_cons p q r => S (Nat.max (Nat.max 0 (height_t q)) (height_t r))
 end.
Parameter height_e : exp->nat.
Parameter height_be : ebinder->nat.
Parameter names_e : exp->atoms.
Parameter names_be : ebinder->atoms.
Parameter names_view_e : forall a, names_e a = match view_exp a with
 | s_exp_bvar p => {}
 | s_exp_fvar p => {}
 | s_exp_abs p q => (union (union {} (names_t p)) (names_e q))
 | s_exp_app p q => (union (union {} (names_e p)) (names_e q))
 | s_exp_tabs p q => (union (union {} (names_t p)) (names_be q))
 | s_exp_tapp p q => (union (union {} (names_e p)) (names_t q))
 | s_exp_nat  => {}
 | s_exp_unfold p q => (union (union {} (names_t p)) (names_e q))
 | s_exp_fold p q => (union (union {} (names_t p)) (names_e q))
 | s_exp_rcd_nil  => {}
 | s_exp_rcd_cons p q r => (union (union {} (names_e q)) (names_e r))
 | s_exp_rcd_proj p q => (union {} (names_e p))
 end.
Parameter height_view_e : forall a, height_e a = match view_exp a with
 | s_exp_bvar p => S (0)
 | s_exp_fvar p => S (0)
 | s_exp_abs p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | s_exp_app p q => S (Nat.max (Nat.max 0 (height_e p)) (height_e q))
 | s_exp_tabs p q => S (Nat.max (Nat.max 0 (height_t p)) (height_be q))
 | s_exp_tapp p q => S (Nat.max (Nat.max 0 (height_e p)) (height_t q))
 | s_exp_nat  => S (0)
 | s_exp_unfold p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | s_exp_fold p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | s_exp_rcd_nil  => S (0)
 | s_exp_rcd_cons p q r => S (Nat.max (Nat.max 0 (height_e q)) (height_e r))
 | s_exp_rcd_proj p q => S (Nat.max 0 (height_e p))
 end.
Definition Body_t (f:typ->typ) := exists b, forall u,f u=run_t b u.
Parameter bind_t_ext : forall f g,(forall u,f u=g u)->bind_t f=bind_t g.
Parameter bind_run_t : forall b, bind_t (run_t b)=b.
Parameter run_bind_t : forall f, Body_t f -> forall u,run_t (bind_t f) u=f u.
Parameter run_height_t : forall b x,height_t (run_t b (typ_fvar x))=height_bt b.
Parameter run_probe_names_t : forall b,names_t (run_t b typ_nat)=names_bt b.
Parameter abstract_run_t : forall b x,x \notin names_bt b -> abstract_t x (run_t b (typ_fvar x))=b.
Definition Body_e (f:typ->exp) := exists b, forall u,f u=run_e b u.
Parameter bind_e_ext : forall f g,(forall u,f u=g u)->bind_e f=bind_e g.
Parameter bind_run_e : forall b, bind_e (run_e b)=b.
Parameter run_bind_e : forall f, Body_e f -> forall u,run_e (bind_e f) u=f u.
Parameter run_height_e : forall b x,height_e (run_e b (typ_fvar x))=height_be b.
Parameter run_probe_names_e : forall b,names_e (run_e b typ_nat)=names_be b.
Parameter abstract_run_e : forall b x,x \notin names_be b -> abstract_e x (run_e b (typ_fvar x))=b.
Parameter ee_exp_bvar : forall k f p, open_ee_rec k f (exp_bvar p) = (if k == p then f else exp_bvar p).
Parameter ee_exp_fvar : forall k f p, open_ee_rec k f (exp_fvar p) = exp_fvar p.
Parameter ee_exp_abs : forall k f p q, open_ee_rec k f (exp_abs p q) = exp_abs p (open_ee_rec (S k) f q).
Parameter ee_exp_app : forall k f p q, open_ee_rec k f (exp_app p q) = exp_app (open_ee_rec k f p) (open_ee_rec k f q).
Parameter ee_exp_tabs : forall k f p q, open_ee_rec k f (exp_tabs p q) = exp_tabs p (term_under k f q).
Parameter ee_exp_tapp : forall k f p q, open_ee_rec k f (exp_tapp p q) = exp_tapp (open_ee_rec k f p) q.
Parameter ee_exp_nat : forall k f , open_ee_rec k f (exp_nat ) = exp_nat .
Parameter ee_exp_unfold : forall k f p q, open_ee_rec k f (exp_unfold p q) = exp_unfold p (open_ee_rec k f q).
Parameter ee_exp_fold : forall k f p q, open_ee_rec k f (exp_fold p q) = exp_fold p (open_ee_rec k f q).
Parameter ee_exp_rcd_nil : forall k f , open_ee_rec k f (exp_rcd_nil ) = exp_rcd_nil .
Parameter ee_exp_rcd_cons : forall k f p q r, open_ee_rec k f (exp_rcd_cons p q r) = exp_rcd_cons p (open_ee_rec k f q) (open_ee_rec k f r).
Parameter ee_exp_rcd_proj : forall k f p q, open_ee_rec k f (exp_rcd_proj p q) = exp_rcd_proj (open_ee_rec k f p) q.
Parameter collectLabel : typ -> atoms.
Parameter collectLabel_view : forall b, collectLabel b = match view_typ b with
 | s_typ_rcd_cons l h t => {{l}} \u collectLabel t | _ => {} end.
Parameter Tlookup : var -> typ -> option typ.
Parameter Tlookup_view : forall i b, Tlookup i b = match view_typ b with
 | s_typ_rcd_cons l h t => if l == i then Some h else Tlookup i t | _ => None end.
Parameter collectLabele : exp -> atoms.
Parameter collectLabele_view : forall b, collectLabele b = match view_exp b with
 | s_exp_rcd_cons l h t => {{l}} \u collectLabele t | _ => {} end.
Parameter tlookup : var -> exp -> option exp.
Parameter tlookup_view : forall i b, tlookup i b = match view_exp b with
 | s_exp_rcd_cons l h t => if l == i then Some h else tlookup i t | _ => None end.
Parameter body_t_id : Body_t (fun u=>u).
Parameter body_typ_nat : Body_t (fun u=>typ_nat ).
Parameter body_typ_top : Body_t (fun u=>typ_top ).
Parameter body_typ_fvar : forall p, Body_t (fun u=>typ_fvar p).
Parameter body_typ_arrow : forall p q, Body_t p -> Body_t q -> Body_t (fun u=>typ_arrow (p u) (q u)).
Parameter body_typ_label : forall p q, Body_t q -> Body_t (fun u=>typ_label p (q u)).
Parameter body_typ_rcd_nil : Body_t (fun u=>typ_rcd_nil ).
Parameter body_typ_rcd_cons : forall p q r, Body_t q -> Body_t r -> Body_t (fun u=>typ_rcd_cons p (q u) (r u)).
Parameter uniform_t : forall f, Body_t f -> (forall u,f u=u) \/ (forall u v,tag_typ (view_typ (f u))=tag_typ (view_typ (f v))).
Parameter body_exp_bvar : forall p, Body_e (fun u=>exp_bvar p).
Parameter body_exp_fvar : forall p, Body_e (fun u=>exp_fvar p).
Parameter body_exp_abs : forall p q, Body_t p -> Body_e q -> Body_e (fun u=>exp_abs (p u) (q u)).
Parameter body_exp_app : forall p q, Body_e p -> Body_e q -> Body_e (fun u=>exp_app (p u) (q u)).
Parameter body_exp_tapp : forall p q, Body_e p -> Body_t q -> Body_e (fun u=>exp_tapp (p u) (q u)).
Parameter body_exp_nat : Body_e (fun u=>exp_nat ).
Parameter body_exp_unfold : forall p q, Body_t p -> Body_e q -> Body_e (fun u=>exp_unfold (p u) (q u)).
Parameter body_exp_fold : forall p q, Body_t p -> Body_e q -> Body_e (fun u=>exp_fold (p u) (q u)).
Parameter body_exp_rcd_nil : Body_e (fun u=>exp_rcd_nil ).
Parameter body_exp_rcd_cons : forall p q r, Body_e q -> Body_e r -> Body_e (fun u=>exp_rcd_cons p (q u) (r u)).
Parameter body_exp_rcd_proj : forall p q, Body_e p -> Body_e (fun u=>exp_rcd_proj (p u) q).
Parameter uniform_e : forall f, Body_e f -> forall u v,tag_exp (view_exp (f u))=tag_exp (view_exp (f v)).
Parameter term_under_fresh : forall k f b x, x \notin names_be b -> x \notin names_e f ->
 term_under k f b = abstract_e x (open_ee_rec k f (run_e b (typ_fvar x))).
Parameter replace_t : atom -> typ -> typ -> typ.
Parameter replace_bt : atom -> typ -> tbinder -> tbinder.
Parameter replace_e : atom -> typ -> exp -> exp.
Parameter replace_be : atom -> typ -> ebinder -> ebinder.
Parameter replace_typ_nat : forall x u ,replace_t x u (typ_nat ) = typ_nat .
Parameter replace_typ_top : forall x u ,replace_t x u (typ_top ) = typ_top .
Parameter replace_typ_bvar : forall x u p,replace_t x u (typ_bvar p) = typ_bvar p.
Parameter replace_typ_fvar : forall x u p,replace_t x u (typ_fvar p) = if Atom.eq_dec x p then u else typ_fvar p.
Parameter replace_typ_arrow : forall x u p q,replace_t x u (typ_arrow p q) = typ_arrow (replace_t x u p) (replace_t x u q).
Parameter replace_typ_all : forall x u p q,replace_t x u (typ_all p q) = typ_all (replace_t x u p) (replace_bt x u q).
Parameter replace_typ_mu : forall x u p,replace_t x u (typ_mu p) = typ_mu (replace_bt x u p).
Parameter replace_typ_label : forall x u p q,replace_t x u (typ_label p q) = typ_label p (replace_t x u q).
Parameter replace_typ_rcd_nil : forall x u ,replace_t x u (typ_rcd_nil ) = typ_rcd_nil .
Parameter replace_typ_rcd_cons : forall x u p q r,replace_t x u (typ_rcd_cons p q r) = typ_rcd_cons p (replace_t x u q) (replace_t x u r).
Parameter instantiate_t_fresh : forall b x u, x \notin names_bt b -> run_t b u=replace_t x u (run_t b (typ_fvar x)).
Parameter replace_bt_fresh : forall x u b y,y<>x -> y \notin names_bt b -> y \notin names_t u ->
 replace_bt x u b=abstract_t y (replace_t x u (run_t b (typ_fvar y))).
Parameter replace_exp_bvar : forall x u p,replace_e x u (exp_bvar p) = exp_bvar p.
Parameter replace_exp_fvar : forall x u p,replace_e x u (exp_fvar p) = exp_fvar p.
Parameter replace_exp_abs : forall x u p q,replace_e x u (exp_abs p q) = exp_abs (replace_t x u p) (replace_e x u q).
Parameter replace_exp_app : forall x u p q,replace_e x u (exp_app p q) = exp_app (replace_e x u p) (replace_e x u q).
Parameter replace_exp_tabs : forall x u p q,replace_e x u (exp_tabs p q) = exp_tabs (replace_t x u p) (replace_be x u q).
Parameter replace_exp_tapp : forall x u p q,replace_e x u (exp_tapp p q) = exp_tapp (replace_e x u p) (replace_t x u q).
Parameter replace_exp_nat : forall x u ,replace_e x u (exp_nat ) = exp_nat .
Parameter replace_exp_unfold : forall x u p q,replace_e x u (exp_unfold p q) = exp_unfold (replace_t x u p) (replace_e x u q).
Parameter replace_exp_fold : forall x u p q,replace_e x u (exp_fold p q) = exp_fold (replace_t x u p) (replace_e x u q).
Parameter replace_exp_rcd_nil : forall x u ,replace_e x u (exp_rcd_nil ) = exp_rcd_nil .
Parameter replace_exp_rcd_cons : forall x u p q r,replace_e x u (exp_rcd_cons p q r) = exp_rcd_cons p (replace_e x u q) (replace_e x u r).
Parameter replace_exp_rcd_proj : forall x u p q,replace_e x u (exp_rcd_proj p q) = exp_rcd_proj (replace_e x u p) q.
Parameter instantiate_e_fresh : forall b x u, x \notin names_be b -> run_e b u=replace_e x u (run_e b (typ_fvar x)).
Parameter replace_be_fresh : forall x u b y,y<>x -> y \notin names_be b -> y \notin names_t u ->
 replace_be x u b=abstract_e y (replace_e x u (run_e b (typ_fvar y))).
Parameter run_e_term_under : forall k f b U,
  (forall j, type_open_e j U f = f) ->
  run_e (term_under k f b) U = open_ee_rec k f (run_e b U).
Parameter open_type_binder : nat -> typ -> tbinder -> tbinder.
Parameter open_type_slot : forall k U i, type_open_t k U (typ_bvar i) = if k === i then U else typ_bvar i.
Parameter open_type_name : forall k U x, type_open_t k U (typ_fvar x) = typ_fvar x.
Parameter open_type_arrow : forall k U A B, type_open_t k U (typ_arrow A B) = typ_arrow (type_open_t k U A) (type_open_t k U B).
Parameter open_type_all : forall k U A b, type_open_t k U (typ_all A b) = typ_all (type_open_t k U A) (open_type_binder (S k) U b).
Parameter open_type_mu : forall k U b, type_open_t k U (typ_mu b) = typ_mu (open_type_binder (S k) U b).
Parameter run_fresh_type_abstraction : forall x e U, x \notin names_e e -> run_e (abstract_e x e) U = type_open_e 0 U e.
Parameter run_fresh_type_body : forall x T U, x \notin names_t T -> run_t (abstract_t x T) U = type_open_t 0 U T.
Parameter opening_typ_label : forall k U l T, type_open_t k U (typ_label l T) = typ_label l (type_open_t k U T).
Parameter opening_typ_rcd_nil : forall k U , type_open_t k U (typ_rcd_nil ) = typ_rcd_nil .
Parameter opening_typ_rcd_cons : forall k U l T B, type_open_t k U (typ_rcd_cons l T B) = typ_rcd_cons l (type_open_t k U T) (type_open_t k U B).
Parameter opening_exp_bvar : forall k U i, type_open_e k U (exp_bvar i) = exp_bvar i.
Parameter opening_exp_fvar : forall k U x, type_open_e k U (exp_fvar x) = exp_fvar x.
Parameter opening_exp_app : forall k U e a, type_open_e k U (exp_app e a) = exp_app (type_open_e k U e) (type_open_e k U a).
Parameter opening_exp_tapp : forall k U e T, type_open_e k U (exp_tapp e T) = exp_tapp (type_open_e k U e) (type_open_t k U T).
Parameter opening_exp_unfold : forall k U T e, type_open_e k U (exp_unfold T e) = exp_unfold (type_open_t k U T) (type_open_e k U e).
Parameter opening_exp_fold : forall k U T e, type_open_e k U (exp_fold T e) = exp_fold (type_open_t k U T) (type_open_e k U e).
Parameter opening_exp_rcd_nil : forall k U , type_open_e k U (exp_rcd_nil ) = exp_rcd_nil .
Parameter opening_exp_rcd_cons : forall k U l e a, type_open_e k U (exp_rcd_cons l e a) = exp_rcd_cons l (type_open_e k U e) (type_open_e k U a).
Parameter opening_exp_rcd_proj : forall k U e l, type_open_e k U (exp_rcd_proj e l) = exp_rcd_proj (type_open_e k U e) l.
Parameter open_type_binder_abstract : forall k U x T, x \notin names_t U -> open_type_binder (S k) U (abstract_t x T) = abstract_t x (type_open_t (S k) U T).
End HigherOrder.

Module Export Syntax : HigherOrder.
Inductive raw_typ : Set :=
 | r_typ_nat : raw_typ
 | r_typ_top : raw_typ
 | r_typ_bvar : nat -> raw_typ
 | r_typ_fvar : var -> raw_typ
 | r_typ_arrow : raw_typ -> raw_typ -> raw_typ
 | r_typ_all : raw_typ -> raw_typ -> raw_typ
 | r_typ_mu : raw_typ -> raw_typ
 | r_typ_label : var -> raw_typ -> raw_typ
 | r_typ_rcd_nil : raw_typ
 | r_typ_rcd_cons : var -> raw_typ -> raw_typ -> raw_typ.
Inductive raw_exp : Set :=
 | r_exp_bvar : nat -> raw_exp
 | r_exp_fvar : atom -> raw_exp
 | r_exp_abs : raw_typ -> raw_exp -> raw_exp
 | r_exp_app : raw_exp -> raw_exp -> raw_exp
 | r_exp_tabs : raw_typ -> raw_exp -> raw_exp
 | r_exp_tapp : raw_exp -> raw_typ -> raw_exp
 | r_exp_nat : raw_exp
 | r_exp_unfold : raw_typ -> raw_exp -> raw_exp
 | r_exp_fold : raw_typ -> raw_exp -> raw_exp
 | r_exp_rcd_nil : raw_exp
 | r_exp_rcd_cons : var -> raw_exp -> raw_exp -> raw_exp
 | r_exp_rcd_proj : raw_exp -> var -> raw_exp.
Definition typ := raw_typ.
Definition tbinder := raw_typ.
Definition typ_nat := r_typ_nat.
Definition typ_top := r_typ_top.
Definition typ_bvar := r_typ_bvar.
Definition typ_fvar := r_typ_fvar.
Definition typ_arrow := r_typ_arrow.
Definition typ_all := r_typ_all.
Definition typ_mu := r_typ_mu.
Definition typ_label := r_typ_label.
Definition typ_rcd_nil := r_typ_rcd_nil.
Definition typ_rcd_cons := r_typ_rcd_cons.
Definition view_typ (a:typ) : typ_shape typ tbinder := match a with
 | r_typ_nat  => s_typ_nat 
 | r_typ_top  => s_typ_top 
 | r_typ_bvar p => s_typ_bvar p
 | r_typ_fvar p => s_typ_fvar p
 | r_typ_arrow p q => s_typ_arrow p q
 | r_typ_all p q => s_typ_all p q
 | r_typ_mu p => s_typ_mu p
 | r_typ_label p q => s_typ_label p q
 | r_typ_rcd_nil  => s_typ_rcd_nil 
 | r_typ_rcd_cons p q r => s_typ_rcd_cons p q r
 end.
Definition pack_typ (v:typ_shape typ tbinder) : typ := match v with
 | s_typ_nat  => typ_nat 
 | s_typ_top  => typ_top 
 | s_typ_bvar p => typ_bvar p
 | s_typ_fvar p => typ_fvar p
 | s_typ_arrow p q => typ_arrow p q
 | s_typ_all p q => typ_all p q
 | s_typ_mu p => typ_mu p
 | s_typ_label p q => typ_label p q
 | s_typ_rcd_nil  => typ_rcd_nil 
 | s_typ_rcd_cons p q r => typ_rcd_cons p q r
 end.
Lemma pack_view_typ : forall a,pack_typ (view_typ a)=a.
Proof. destruct a; reflexivity. Qed.
Lemma view_typ_nat : view_typ (typ_nat ) = s_typ_nat .
Proof. reflexivity. Qed.
Lemma view_typ_top : view_typ (typ_top ) = s_typ_top .
Proof. reflexivity. Qed.
Lemma view_typ_bvar : forall p, view_typ (typ_bvar p) = s_typ_bvar p.
Proof. reflexivity. Qed.
Lemma view_typ_fvar : forall p, view_typ (typ_fvar p) = s_typ_fvar p.
Proof. reflexivity. Qed.
Lemma view_typ_arrow : forall p q, view_typ (typ_arrow p q) = s_typ_arrow p q.
Proof. reflexivity. Qed.
Lemma view_typ_all : forall p q, view_typ (typ_all p q) = s_typ_all p q.
Proof. reflexivity. Qed.
Lemma view_typ_mu : forall p, view_typ (typ_mu p) = s_typ_mu p.
Proof. reflexivity. Qed.
Lemma view_typ_label : forall p q, view_typ (typ_label p q) = s_typ_label p q.
Proof. reflexivity. Qed.
Lemma view_typ_rcd_nil : view_typ (typ_rcd_nil ) = s_typ_rcd_nil .
Proof. reflexivity. Qed.
Lemma view_typ_rcd_cons : forall p q r, view_typ (typ_rcd_cons p q r) = s_typ_rcd_cons p q r.
Proof. reflexivity. Qed.
Definition exp := raw_exp.
Definition ebinder := raw_exp.
Definition exp_bvar := r_exp_bvar.
Definition exp_fvar := r_exp_fvar.
Definition exp_abs := r_exp_abs.
Definition exp_app := r_exp_app.
Definition exp_tabs := r_exp_tabs.
Definition exp_tapp := r_exp_tapp.
Definition exp_nat := r_exp_nat.
Definition exp_unfold := r_exp_unfold.
Definition exp_fold := r_exp_fold.
Definition exp_rcd_nil := r_exp_rcd_nil.
Definition exp_rcd_cons := r_exp_rcd_cons.
Definition exp_rcd_proj := r_exp_rcd_proj.
Definition view_exp (a:exp) : exp_shape typ exp ebinder := match a with
 | r_exp_bvar p => s_exp_bvar p
 | r_exp_fvar p => s_exp_fvar p
 | r_exp_abs p q => s_exp_abs p q
 | r_exp_app p q => s_exp_app p q
 | r_exp_tabs p q => s_exp_tabs p q
 | r_exp_tapp p q => s_exp_tapp p q
 | r_exp_nat  => s_exp_nat 
 | r_exp_unfold p q => s_exp_unfold p q
 | r_exp_fold p q => s_exp_fold p q
 | r_exp_rcd_nil  => s_exp_rcd_nil 
 | r_exp_rcd_cons p q r => s_exp_rcd_cons p q r
 | r_exp_rcd_proj p q => s_exp_rcd_proj p q
 end.
Definition pack_exp (v:exp_shape typ exp ebinder) : exp := match v with
 | s_exp_bvar p => exp_bvar p
 | s_exp_fvar p => exp_fvar p
 | s_exp_abs p q => exp_abs p q
 | s_exp_app p q => exp_app p q
 | s_exp_tabs p q => exp_tabs p q
 | s_exp_tapp p q => exp_tapp p q
 | s_exp_nat  => exp_nat 
 | s_exp_unfold p q => exp_unfold p q
 | s_exp_fold p q => exp_fold p q
 | s_exp_rcd_nil  => exp_rcd_nil 
 | s_exp_rcd_cons p q r => exp_rcd_cons p q r
 | s_exp_rcd_proj p q => exp_rcd_proj p q
 end.
Lemma pack_view_exp : forall a,pack_exp (view_exp a)=a.
Proof. destruct a; reflexivity. Qed.
Lemma view_exp_bvar : forall p, view_exp (exp_bvar p) = s_exp_bvar p.
Proof. reflexivity. Qed.
Lemma view_exp_fvar : forall p, view_exp (exp_fvar p) = s_exp_fvar p.
Proof. reflexivity. Qed.
Lemma view_exp_abs : forall p q, view_exp (exp_abs p q) = s_exp_abs p q.
Proof. reflexivity. Qed.
Lemma view_exp_app : forall p q, view_exp (exp_app p q) = s_exp_app p q.
Proof. reflexivity. Qed.
Lemma view_exp_tabs : forall p q, view_exp (exp_tabs p q) = s_exp_tabs p q.
Proof. reflexivity. Qed.
Lemma view_exp_tapp : forall p q, view_exp (exp_tapp p q) = s_exp_tapp p q.
Proof. reflexivity. Qed.
Lemma view_exp_nat : view_exp (exp_nat ) = s_exp_nat .
Proof. reflexivity. Qed.
Lemma view_exp_unfold : forall p q, view_exp (exp_unfold p q) = s_exp_unfold p q.
Proof. reflexivity. Qed.
Lemma view_exp_fold : forall p q, view_exp (exp_fold p q) = s_exp_fold p q.
Proof. reflexivity. Qed.
Lemma view_exp_rcd_nil : view_exp (exp_rcd_nil ) = s_exp_rcd_nil .
Proof. reflexivity. Qed.
Lemma view_exp_rcd_cons : forall p q r, view_exp (exp_rcd_cons p q r) = s_exp_rcd_cons p q r.
Proof. reflexivity. Qed.
Lemma view_exp_rcd_proj : forall p q, view_exp (exp_rcd_proj p q) = s_exp_rcd_proj p q.
Proof. reflexivity. Qed.
Fixpoint height_t  (v:raw_typ) : nat := match v with
 | r_typ_nat  => S (0)
 | r_typ_top  => S (0)
 | r_typ_bvar p => S (0)
 | r_typ_fvar p => S (0)
 | r_typ_arrow p q => S (Nat.max (Nat.max 0 (height_t p)) (height_t q))
 | r_typ_all p q => S (Nat.max (Nat.max 0 (height_t p)) (height_t q))
 | r_typ_mu p => S (Nat.max 0 (height_t p))
 | r_typ_label p q => S (Nat.max 0 (height_t q))
 | r_typ_rcd_nil  => S (0)
 | r_typ_rcd_cons p q r => S (Nat.max (Nat.max 0 (height_t q)) (height_t r))
 end.
Definition height_bt := height_t.
Fixpoint names_t  (v:raw_typ) : atoms := match v with
 | r_typ_nat  => {}
 | r_typ_top  => {}
 | r_typ_bvar p => {}
 | r_typ_fvar p => (union {} (singleton p))
 | r_typ_arrow p q => (union (union {} (names_t p)) (names_t q))
 | r_typ_all p q => (union (union {} (names_t p)) (names_t q))
 | r_typ_mu p => (union {} (names_t p))
 | r_typ_label p q => (union {} (names_t q))
 | r_typ_rcd_nil  => {}
 | r_typ_rcd_cons p q r => (union (union {} (names_t q)) (names_t r))
 end.
Definition names_bt := names_t.
Fixpoint close_t (k:nat) (x:atom) (v:raw_typ) : raw_typ := match v with
 | r_typ_nat  => r_typ_nat 
 | r_typ_top  => r_typ_top 
 | r_typ_bvar p => r_typ_bvar p
 | r_typ_fvar p => if Atom.eq_dec x p then r_typ_bvar k else r_typ_fvar p
 | r_typ_arrow p q => r_typ_arrow (close_t k x p) (close_t k x q)
 | r_typ_all p q => r_typ_all (close_t k x p) (close_t (S k) x q)
 | r_typ_mu p => r_typ_mu (close_t (S k) x p)
 | r_typ_label p q => r_typ_label p (close_t k x q)
 | r_typ_rcd_nil  => r_typ_rcd_nil 
 | r_typ_rcd_cons p q r => r_typ_rcd_cons p (close_t k x q) (close_t k x r)
 end.
Fixpoint height_e  (v:raw_exp) : nat := match v with
 | r_exp_bvar p => S (0)
 | r_exp_fvar p => S (0)
 | r_exp_abs p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | r_exp_app p q => S (Nat.max (Nat.max 0 (height_e p)) (height_e q))
 | r_exp_tabs p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | r_exp_tapp p q => S (Nat.max (Nat.max 0 (height_e p)) (height_t q))
 | r_exp_nat  => S (0)
 | r_exp_unfold p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | r_exp_fold p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | r_exp_rcd_nil  => S (0)
 | r_exp_rcd_cons p q r => S (Nat.max (Nat.max 0 (height_e q)) (height_e r))
 | r_exp_rcd_proj p q => S (Nat.max 0 (height_e p))
 end.
Definition height_be := height_e.
Fixpoint names_e  (v:raw_exp) : atoms := match v with
 | r_exp_bvar p => {}
 | r_exp_fvar p => {}
 | r_exp_abs p q => (union (union {} (names_t p)) (names_e q))
 | r_exp_app p q => (union (union {} (names_e p)) (names_e q))
 | r_exp_tabs p q => (union (union {} (names_t p)) (names_e q))
 | r_exp_tapp p q => (union (union {} (names_e p)) (names_t q))
 | r_exp_nat  => {}
 | r_exp_unfold p q => (union (union {} (names_t p)) (names_e q))
 | r_exp_fold p q => (union (union {} (names_t p)) (names_e q))
 | r_exp_rcd_nil  => {}
 | r_exp_rcd_cons p q r => (union (union {} (names_e q)) (names_e r))
 | r_exp_rcd_proj p q => (union {} (names_e p))
 end.
Definition names_be := names_e.
Fixpoint close_e (k:nat) (x:atom) (v:raw_exp) : raw_exp := match v with
 | r_exp_bvar p => r_exp_bvar p
 | r_exp_fvar p => r_exp_fvar p
 | r_exp_abs p q => r_exp_abs (close_t k x p) (close_e k x q)
 | r_exp_app p q => r_exp_app (close_e k x p) (close_e k x q)
 | r_exp_tabs p q => r_exp_tabs (close_t k x p) (close_e (S k) x q)
 | r_exp_tapp p q => r_exp_tapp (close_e k x p) (close_t k x q)
 | r_exp_nat  => r_exp_nat 
 | r_exp_unfold p q => r_exp_unfold (close_t k x p) (close_e k x q)
 | r_exp_fold p q => r_exp_fold (close_t k x p) (close_e k x q)
 | r_exp_rcd_nil  => r_exp_rcd_nil 
 | r_exp_rcd_cons p q r => r_exp_rcd_cons p (close_e k x q) (close_e k x r)
 | r_exp_rcd_proj p q => r_exp_rcd_proj (close_e k x p) q
 end.
Lemma names_view_t : forall a, names_t a = match view_typ a with
 | s_typ_nat  => {}
 | s_typ_top  => {}
 | s_typ_bvar p => {}
 | s_typ_fvar p => (union {} (singleton p))
 | s_typ_arrow p q => (union (union {} (names_t p)) (names_t q))
 | s_typ_all p q => (union (union {} (names_t p)) (names_bt q))
 | s_typ_mu p => (union {} (names_bt p))
 | s_typ_label p q => (union {} (names_t q))
 | s_typ_rcd_nil  => {}
 | s_typ_rcd_cons p q r => (union (union {} (names_t q)) (names_t r))
 end.
Proof. destruct a; reflexivity. Qed.
Lemma height_view_t : forall a, height_t a = match view_typ a with
 | s_typ_nat  => S (0)
 | s_typ_top  => S (0)
 | s_typ_bvar p => S (0)
 | s_typ_fvar p => S (0)
 | s_typ_arrow p q => S (Nat.max (Nat.max 0 (height_t p)) (height_t q))
 | s_typ_all p q => S (Nat.max (Nat.max 0 (height_t p)) (height_bt q))
 | s_typ_mu p => S (Nat.max 0 (height_bt p))
 | s_typ_label p q => S (Nat.max 0 (height_t q))
 | s_typ_rcd_nil  => S (0)
 | s_typ_rcd_cons p q r => S (Nat.max (Nat.max 0 (height_t q)) (height_t r))
 end.
Proof. destruct a; reflexivity. Qed.
Lemma names_view_e : forall a, names_e a = match view_exp a with
 | s_exp_bvar p => {}
 | s_exp_fvar p => {}
 | s_exp_abs p q => (union (union {} (names_t p)) (names_e q))
 | s_exp_app p q => (union (union {} (names_e p)) (names_e q))
 | s_exp_tabs p q => (union (union {} (names_t p)) (names_be q))
 | s_exp_tapp p q => (union (union {} (names_e p)) (names_t q))
 | s_exp_nat  => {}
 | s_exp_unfold p q => (union (union {} (names_t p)) (names_e q))
 | s_exp_fold p q => (union (union {} (names_t p)) (names_e q))
 | s_exp_rcd_nil  => {}
 | s_exp_rcd_cons p q r => (union (union {} (names_e q)) (names_e r))
 | s_exp_rcd_proj p q => (union {} (names_e p))
 end.
Proof. destruct a; reflexivity. Qed.
Lemma height_view_e : forall a, height_e a = match view_exp a with
 | s_exp_bvar p => S (0)
 | s_exp_fvar p => S (0)
 | s_exp_abs p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | s_exp_app p q => S (Nat.max (Nat.max 0 (height_e p)) (height_e q))
 | s_exp_tabs p q => S (Nat.max (Nat.max 0 (height_t p)) (height_be q))
 | s_exp_tapp p q => S (Nat.max (Nat.max 0 (height_e p)) (height_t q))
 | s_exp_nat  => S (0)
 | s_exp_unfold p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | s_exp_fold p q => S (Nat.max (Nat.max 0 (height_t p)) (height_e q))
 | s_exp_rcd_nil  => S (0)
 | s_exp_rcd_cons p q r => S (Nat.max (Nat.max 0 (height_e q)) (height_e r))
 | s_exp_rcd_proj p q => S (Nat.max 0 (height_e p))
 end.
Proof. destruct a; reflexivity. Qed.
Fixpoint open_tt_rec (K : nat) (U : raw_typ) (T : raw_typ) {struct T} : raw_typ :=
  match T with
  | r_typ_nat         => r_typ_nat
  | r_typ_top         => r_typ_top
  | r_typ_bvar J      => if K === J then U else (r_typ_bvar J)
  | r_typ_fvar X      => r_typ_fvar X
  | r_typ_arrow T1 T2 => r_typ_arrow (open_tt_rec K U T1) (open_tt_rec K U T2)
  | r_typ_all T1 T2 => r_typ_all (open_tt_rec K U T1) (open_tt_rec (S K) U T2)
  | r_typ_mu T        => r_typ_mu (open_tt_rec (S K) U T)
  | r_typ_label l T        => r_typ_label l (open_tt_rec K U T)
  | r_typ_rcd_nil     => r_typ_rcd_nil
  | r_typ_rcd_cons i T1 T2  => r_typ_rcd_cons i (open_tt_rec K U T1) (open_tt_rec K U T2)
  end.

Fixpoint open_te_rec (K : nat) (U : raw_typ) (e : raw_exp) {struct e} : raw_exp :=
  match e with
  | r_exp_nat => r_exp_nat
  | r_exp_bvar i => r_exp_bvar i
  | r_exp_fvar x => r_exp_fvar x
  | r_exp_abs V e1 => r_exp_abs  (open_tt_rec K U V)  (open_te_rec K U e1)
  | r_exp_app e1 e2 => r_exp_app  (open_te_rec K U e1) (open_te_rec K U e2)
  | r_exp_tabs V e1 => r_exp_tabs (open_tt_rec K U V)  (open_te_rec (S K) U e1)
  | r_exp_tapp e1 V => r_exp_tapp (open_te_rec K U e1) (open_tt_rec K U V)
  | r_exp_unfold V e => r_exp_unfold (open_tt_rec K U V) (open_te_rec K U e)
  | r_exp_fold V e => r_exp_fold (open_tt_rec K U V) (open_te_rec K U e)
  | r_exp_rcd_nil => r_exp_rcd_nil
  | r_exp_rcd_cons i e1 e2 => r_exp_rcd_cons i (open_te_rec K U e1) (open_te_rec K U e2)
  | r_exp_rcd_proj e1 i => r_exp_rcd_proj (open_te_rec K U e1) i
  end.

Fixpoint open_ee_rec (k : nat) (f : raw_exp) (e : raw_exp)  {struct e} : raw_exp :=
  match e with
  | r_exp_nat => r_exp_nat
  | r_exp_bvar i => if k == i then f else (r_exp_bvar i)
  | r_exp_fvar x => r_exp_fvar x
  | r_exp_abs V e1 => r_exp_abs V (open_ee_rec (S k) f e1)
  | r_exp_app e1 e2 => r_exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | r_exp_tabs V e1 => r_exp_tabs V (open_ee_rec k f e1)
  | r_exp_tapp e1 V => r_exp_tapp (open_ee_rec k f e1) V
  | r_exp_unfold V e => r_exp_unfold V (open_ee_rec k f e)
  | r_exp_fold V e => r_exp_fold V (open_ee_rec k f e)
  | r_exp_rcd_nil => r_exp_rcd_nil
  | r_exp_rcd_cons i e1 e2 => r_exp_rcd_cons i (open_ee_rec k f e1) (open_ee_rec k f e2)
  | r_exp_rcd_proj e1 i => r_exp_rcd_proj (open_ee_rec k f e1) i
  end.

Definition run_t (b:tbinder) (u:typ) := open_tt_rec 0 u b.
Definition run_e (b:ebinder) (u:typ) := open_te_rec 0 u b.
Definition term_under k e (b:ebinder) := open_ee_rec k e b.
Definition type_open_t := open_tt_rec.
Definition type_open_e := open_te_rec.
Definition type_open_under k U (b:ebinder) : ebinder := open_te_rec k U b.
Lemma type_open_t_nat k U : type_open_t k U typ_nat = typ_nat.
Proof. reflexivity. Qed.
Lemma type_open_t_top k U : type_open_t k U typ_top = typ_top.
Proof. reflexivity. Qed.
Lemma type_open_e_nat k U : type_open_e k U exp_nat = exp_nat.
Proof. reflexivity. Qed.
Lemma type_open_e_abs k U T e :
  type_open_e k U (exp_abs T e) = exp_abs (type_open_t k U T) (type_open_e k U e).
Proof. reflexivity. Qed.
Lemma type_open_e_tabs k U T b :
  type_open_e k U (exp_tabs T b) = exp_tabs (type_open_t k U T) (type_open_under (S k) U b).
Proof. reflexivity. Qed.

Local Lemma type_open_term_open e : forall d k U f,
  (forall j, type_open_e j U f = f) ->
  type_open_e d U (open_ee_rec k f e) = open_ee_rec k f (type_open_e d U e).
Proof.
  induction e; intros; simpl; try reflexivity; try solve [f_equal; eauto].
  destruct (k == n); simpl; auto.
Qed.
Lemma run_e_term_under k f b U :
  (forall j, type_open_e j U f = f) ->
  run_e (term_under k f b) U = open_ee_rec k f (run_e b U).
Proof. apply type_open_term_open. Qed.
Definition abstract_t x (a:typ) := close_t 0 x a.
Definition bind_t (f:typ->typ) : tbinder := let x:=proj1_sig (atom_fresh (names_t (f typ_nat))) in abstract_t x (f (typ_fvar x)).
Definition Body_t (f:typ->typ) := exists b, forall u,f u=run_t b u.
Lemma probe_t : forall b k,names_t (open_tt_rec k typ_nat b)=names_t b.
Proof. induction b; intros; cbn in *; try destruct (k === n); try reflexivity;
 repeat match goal with I:forall k:nat, _ = _ |- _ => progress rewrite I end; reflexivity. Qed.
Lemma size_t : forall b k x,height_t (open_tt_rec k (typ_fvar x) b)=height_t b.
Proof. induction b; intros; cbn in *; try destruct (k === n); try reflexivity;
 repeat match goal with I:forall k x, _ = _ |- _ => progress rewrite I end; reflexivity. Qed.
Lemma recover_t : forall b k x, x \notin names_t b -> close_t k x (open_tt_rec k (typ_fvar x) b)=b.
Proof. induction b; intros k x F; cbn in *;
 try match goal with |- context [if ?d then _ else _] => destruct d end; cbn; try reflexivity;
 repeat match goal with |- context [if Atom.eq_dec ?x ?y then _ else _] => destruct (Atom.eq_dec x y) end; try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec];
 f_equal; first [match goal with I:forall k x, _ -> _ = ?v |- _ = ?v => apply I end]; fsetdec. Qed.
Definition abstract_e x (a:exp) := close_e 0 x a.
Local Lemma close_t_fresh T : forall k x, x \notin names_t T -> close_t k x T = T.
Proof.
  induction T; intros; simpl in *; try reflexivity.
  all: try solve [f_equal; eauto; fsetdec].
  destruct (Atom.eq_dec x a); [subst; exfalso; fsetdec|reflexivity].
Qed.
Local Lemma open_close_t_other T : forall d c U x, d <> c -> x \notin names_t U ->
  open_tt_rec d U (close_t c x T) = close_t c x (open_tt_rec d U T).
Proof.
  induction T; intros; simpl; try reflexivity; try solve [f_equal; eauto; f_equal; auto].
  - destruct (d === n); [symmetry; apply close_t_fresh; assumption|reflexivity].
  - destruct (Atom.eq_dec x a); simpl; try reflexivity.
    destruct (d === c); congruence.
Qed.
Local Lemma open_close_e_other e : forall d c U x, d <> c -> x \notin names_t U ->
  open_te_rec d U (close_e c x e) = close_e c x (open_te_rec d U e).
Proof.
  induction e; intros; simpl; try reflexivity;
    f_equal; eauto using open_close_t_other; f_equal; auto.
Qed.
Lemma type_open_under_abstract k U x e :
  x \notin names_t U -> type_open_under (S k) U (abstract_e x e) =
    abstract_e x (type_open_e (S k) U e).
Proof. apply open_close_e_other. discriminate. Qed.
Definition bind_e (f:typ->exp) : ebinder := let x:=proj1_sig (atom_fresh (names_e (f typ_nat))) in abstract_e x (f (typ_fvar x)).
Definition Body_e (f:typ->exp) := exists b, forall u,f u=run_e b u.
Lemma probe_e : forall b k,names_e (open_te_rec k typ_nat b)=names_e b.
Proof. induction b; intros; cbn in *; try destruct (k === n); try reflexivity;
 repeat match goal with I:forall k:nat, _ = _ |- _ => progress rewrite I end; repeat rewrite probe_t; reflexivity. Qed.
Lemma size_e : forall b k x,height_e (open_te_rec k (typ_fvar x) b)=height_e b.
Proof. induction b; intros; cbn in *; try destruct (k === n); try reflexivity;
 repeat match goal with I:forall k x, _ = _ |- _ => progress rewrite I end; repeat rewrite size_t; reflexivity. Qed.
Lemma recover_e : forall b k x, x \notin names_e b -> close_e k x (open_te_rec k (typ_fvar x) b)=b.
Proof. induction b; intros k x F; cbn in *;
 try match goal with |- context [if ?d then _ else _] => destruct d end; cbn; try reflexivity;
 repeat match goal with |- context [if Atom.eq_dec ?x ?y then _ else _] => destruct (Atom.eq_dec x y) end; try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec];
 f_equal; first [match goal with I:forall k x, _ -> _ = ?v |- _ = ?v => apply I end | apply recover_t]; fsetdec. Qed.
Fixpoint collectLabel (T : raw_typ) : atoms :=
  match T with
  | (r_typ_rcd_cons i T1 T2) => {{i}} \u collectLabel T2
  | _ => {}
  end.
Fixpoint Tlookup (i':var) (Tr:raw_typ) : option raw_typ :=
  match Tr with
  | (r_typ_rcd_cons i T1 T2) =>
      if i == i' then Some T1 else Tlookup i' T2
  | _ => None
  end.
Fixpoint collectLabele (e: raw_exp) : atoms :=
  match e with
  | (r_exp_rcd_cons i e1 e2) => {{i}} \u collectLabele e2
  | _ => {}
  end.
Fixpoint tlookup (i':var) (Er:raw_exp) : option raw_exp :=
  match Er with
  | (r_exp_rcd_cons i e1 e2) =>
      if i == i' then Some e1 else tlookup i' e2
  | _ => None
  end.
Lemma bind_t_ext : forall f g,(forall u,f u=g u)->bind_t f=bind_t g.
Proof. intros f g E; unfold bind_t; rewrite !E; reflexivity. Qed.
Lemma bind_run_t : forall b, bind_t (run_t b)=b.
Proof. intro b; unfold bind_t, abstract_t, run_t. rewrite probe_t. apply recover_t; apply (proj2_sig (atom_fresh _)). Qed.
Lemma run_bind_t : forall f, Body_t f -> forall u,run_t (bind_t f) u=f u.
Proof. intros f [b B] u. rewrite (bind_t_ext f (run_t b) B),bind_run_t,B; reflexivity. Qed.
Lemma run_height_t : forall b x,height_t (run_t b (typ_fvar x))=height_bt b.
Proof. apply (fun b x=>size_t b 0 x). Qed.
Lemma run_probe_names_t : forall b,names_t (run_t b typ_nat)=names_bt b.
Proof. intro b; apply probe_t. Qed.
Lemma abstract_run_t : forall b x,x \notin names_bt b -> abstract_t x (run_t b (typ_fvar x))=b.
Proof. intros; apply recover_t; assumption. Qed.
Lemma bind_e_ext : forall f g,(forall u,f u=g u)->bind_e f=bind_e g.
Proof. intros f g E; unfold bind_e; rewrite !E; reflexivity. Qed.
Lemma bind_run_e : forall b, bind_e (run_e b)=b.
Proof. intro b; unfold bind_e, abstract_e, run_e. rewrite probe_e. apply recover_e; apply (proj2_sig (atom_fresh _)). Qed.
Lemma run_bind_e : forall f, Body_e f -> forall u,run_e (bind_e f) u=f u.
Proof. intros f [b B] u. rewrite (bind_e_ext f (run_e b) B),bind_run_e,B; reflexivity. Qed.
Lemma run_height_e : forall b x,height_e (run_e b (typ_fvar x))=height_be b.
Proof. apply (fun b x=>size_e b 0 x). Qed.
Lemma run_probe_names_e : forall b,names_e (run_e b typ_nat)=names_be b.
Proof. intro b; apply probe_e. Qed.
Lemma abstract_run_e : forall b x,x \notin names_be b -> abstract_e x (run_e b (typ_fvar x))=b.
Proof. intros; apply recover_e; assumption. Qed.
Lemma ee_exp_bvar : forall k f p, open_ee_rec k f (exp_bvar p) = (if k == p then f else exp_bvar p).
Proof. reflexivity. Qed.
Lemma ee_exp_fvar : forall k f p, open_ee_rec k f (exp_fvar p) = exp_fvar p.
Proof. reflexivity. Qed.
Lemma ee_exp_abs : forall k f p q, open_ee_rec k f (exp_abs p q) = exp_abs p (open_ee_rec (S k) f q).
Proof. reflexivity. Qed.
Lemma ee_exp_app : forall k f p q, open_ee_rec k f (exp_app p q) = exp_app (open_ee_rec k f p) (open_ee_rec k f q).
Proof. reflexivity. Qed.
Lemma ee_exp_tabs : forall k f p q, open_ee_rec k f (exp_tabs p q) = exp_tabs p (term_under k f q).
Proof. reflexivity. Qed.
Lemma ee_exp_tapp : forall k f p q, open_ee_rec k f (exp_tapp p q) = exp_tapp (open_ee_rec k f p) q.
Proof. reflexivity. Qed.
Lemma ee_exp_nat : forall k f , open_ee_rec k f (exp_nat ) = exp_nat .
Proof. reflexivity. Qed.
Lemma ee_exp_unfold : forall k f p q, open_ee_rec k f (exp_unfold p q) = exp_unfold p (open_ee_rec k f q).
Proof. reflexivity. Qed.
Lemma ee_exp_fold : forall k f p q, open_ee_rec k f (exp_fold p q) = exp_fold p (open_ee_rec k f q).
Proof. reflexivity. Qed.
Lemma ee_exp_rcd_nil : forall k f , open_ee_rec k f (exp_rcd_nil ) = exp_rcd_nil .
Proof. reflexivity. Qed.
Lemma ee_exp_rcd_cons : forall k f p q r, open_ee_rec k f (exp_rcd_cons p q r) = exp_rcd_cons p (open_ee_rec k f q) (open_ee_rec k f r).
Proof. reflexivity. Qed.
Lemma ee_exp_rcd_proj : forall k f p q, open_ee_rec k f (exp_rcd_proj p q) = exp_rcd_proj (open_ee_rec k f p) q.
Proof. reflexivity. Qed.
Lemma collectLabel_view : forall b, collectLabel b = match view_typ b with
 | s_typ_rcd_cons l h t => {{l}} \u collectLabel t | _ => {} end.
Proof. intros; destruct b; reflexivity. Qed.
Lemma Tlookup_view : forall i b, Tlookup i b = match view_typ b with
 | s_typ_rcd_cons l h t => if l == i then Some h else Tlookup i t | _ => None end.
Proof. intros; destruct b; reflexivity. Qed.
Lemma collectLabele_view : forall b, collectLabele b = match view_exp b with
 | s_exp_rcd_cons l h t => {{l}} \u collectLabele t | _ => {} end.
Proof. intros; destruct b; reflexivity. Qed.
Lemma tlookup_view : forall i b, tlookup i b = match view_exp b with
 | s_exp_rcd_cons l h t => if l == i then Some h else tlookup i t | _ => None end.
Proof. intros; destruct b; reflexivity. Qed.
Lemma body_t_id : Body_t (fun u=>u).
Proof. exists (r_typ_bvar 0); reflexivity. Qed.
Lemma close_t_absent : forall b k x,x \notin names_t b -> close_t k x b=b.
Proof. induction b; intros k x F; cbn in *; try reflexivity;
 repeat match goal with |- context [if ?d then _ else _] => destruct d end;
 try solve [subst; exfalso; fsetdec | reflexivity]; f_equal;
 match goal with I:forall k x, _ -> _ = ?v |- _ = ?v => apply I end; fsetdec. Qed.
Lemma close_e_absent : forall b k x,x \notin names_e b -> close_e k x b=b.
Proof. induction b; intros k x F; cbn in *; try reflexivity; f_equal;
 first [match goal with I:forall k x, _ -> _ = ?v |- _ = ?v => apply I end | apply close_t_absent]; fsetdec. Qed.
Lemma term_inside : forall b j k f x,x \notin names_e b -> x \notin names_e f ->
 close_e k x (open_ee_rec j f (open_te_rec k (typ_fvar x) b))=open_ee_rec j f b.
Proof. induction b; intros j k f x F G; cbn in *; try reflexivity.
 all: try solve [destruct (j == n); cbn; [apply close_e_absent|reflexivity]; assumption].
 all: f_equal; first [apply recover_t | match goal with I:forall j k f x, _ -> _ -> _ = _ |- _ => apply I end]; fsetdec.
Qed.
Lemma body_typ_nat : Body_t (fun u=>typ_nat ).
Proof. exists (r_typ_nat ); intro u. reflexivity. Qed.
Lemma body_typ_top : Body_t (fun u=>typ_top ).
Proof. exists (r_typ_top ); intro u. reflexivity. Qed.
Lemma body_typ_fvar : forall p, Body_t (fun u=>typ_fvar p).
Proof. intros p . exists (r_typ_fvar p); intro u. reflexivity. Qed.
Lemma body_typ_arrow : forall p q, Body_t p -> Body_t q -> Body_t (fun u=>typ_arrow (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_typ_arrow bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma body_typ_label : forall p q, Body_t q -> Body_t (fun u=>typ_label p (q u)).
Proof. intros p q [bq Hq]. exists (r_typ_label p bq); intro u. rewrite Hq. reflexivity. Qed.
Lemma body_typ_rcd_nil : Body_t (fun u=>typ_rcd_nil ).
Proof. exists (r_typ_rcd_nil ); intro u. reflexivity. Qed.
Lemma body_typ_rcd_cons : forall p q r, Body_t q -> Body_t r -> Body_t (fun u=>typ_rcd_cons p (q u) (r u)).
Proof. intros p q r [bq Hq] [br Hr]. exists (r_typ_rcd_cons p bq br); intro u. rewrite Hq, Hr. reflexivity. Qed.
Lemma uniform_t : forall f, Body_t f -> (forall u,f u=u) \/ (forall u v,tag_typ (view_typ (f u))=tag_typ (view_typ (f v))).
Proof. intros f [b H]; destruct b; try solve [right; intros; rewrite !H; reflexivity]. destruct (0 === n); [left|right]; intros; rewrite !H; unfold run_t; cbn [open_tt_rec]; destruct (0 === n); congruence. Qed.
Lemma body_exp_bvar : forall p, Body_e (fun u=>exp_bvar p).
Proof. intros p . exists (r_exp_bvar p); intro u. reflexivity. Qed.
Lemma body_exp_fvar : forall p, Body_e (fun u=>exp_fvar p).
Proof. intros p . exists (r_exp_fvar p); intro u. reflexivity. Qed.
Lemma body_exp_abs : forall p q, Body_t p -> Body_e q -> Body_e (fun u=>exp_abs (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_exp_abs bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma body_exp_app : forall p q, Body_e p -> Body_e q -> Body_e (fun u=>exp_app (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_exp_app bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma body_exp_tapp : forall p q, Body_e p -> Body_t q -> Body_e (fun u=>exp_tapp (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_exp_tapp bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma body_exp_nat : Body_e (fun u=>exp_nat ).
Proof. exists (r_exp_nat ); intro u. reflexivity. Qed.
Lemma body_exp_unfold : forall p q, Body_t p -> Body_e q -> Body_e (fun u=>exp_unfold (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_exp_unfold bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma body_exp_fold : forall p q, Body_t p -> Body_e q -> Body_e (fun u=>exp_fold (p u) (q u)).
Proof. intros p q [bp Hp] [bq Hq]. exists (r_exp_fold bp bq); intro u. rewrite Hp, Hq. reflexivity. Qed.
Lemma body_exp_rcd_nil : Body_e (fun u=>exp_rcd_nil ).
Proof. exists (r_exp_rcd_nil ); intro u. reflexivity. Qed.
Lemma body_exp_rcd_cons : forall p q r, Body_e q -> Body_e r -> Body_e (fun u=>exp_rcd_cons p (q u) (r u)).
Proof. intros p q r [bq Hq] [br Hr]. exists (r_exp_rcd_cons p bq br); intro u. rewrite Hq, Hr. reflexivity. Qed.
Lemma body_exp_rcd_proj : forall p q, Body_e p -> Body_e (fun u=>exp_rcd_proj (p u) q).
Proof. intros p q [bp Hp]. exists (r_exp_rcd_proj bp q); intro u. rewrite Hp. reflexivity. Qed.
Lemma uniform_e : forall f, Body_e f -> forall u v,tag_exp (view_exp (f u))=tag_exp (view_exp (f v)).
Proof. intros f [b H]; destruct b; intros; rewrite !H; reflexivity. Qed.
Lemma term_under_fresh : forall k f b x, x \notin names_be b -> x \notin names_e f ->
 term_under k f b = abstract_e x (open_ee_rec k f (run_e b (typ_fvar x))).
Proof. intros; symmetry; apply term_inside; assumption. Qed.
Fixpoint replace_t (x:atom) (u:typ) (v:raw_typ) : raw_typ := match v with
 | r_typ_nat  => r_typ_nat 
 | r_typ_top  => r_typ_top 
 | r_typ_bvar p => r_typ_bvar p
 | r_typ_fvar p => if Atom.eq_dec x p then u else r_typ_fvar p
 | r_typ_arrow p q => r_typ_arrow (replace_t x u p) (replace_t x u q)
 | r_typ_all p q => r_typ_all (replace_t x u p) (replace_t x u q)
 | r_typ_mu p => r_typ_mu (replace_t x u p)
 | r_typ_label p q => r_typ_label p (replace_t x u q)
 | r_typ_rcd_nil  => r_typ_rcd_nil 
 | r_typ_rcd_cons p q r => r_typ_rcd_cons p (replace_t x u q) (replace_t x u r)
 end.
Definition replace_bt x u (b:tbinder) := replace_t x u b.
Lemma fill_t : forall b k x u,x \notin names_t b ->
 replace_t x u (open_tt_rec k (typ_fvar x) b)=open_tt_rec k u b.
Proof. induction b; intros k x u F; cbn in *;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [reflexivity|congruence|subst; exfalso; fsetdec]; f_equal;
 first [match goal with IH:forall k x u, _ -> _ = _ |- _ => apply IH end]; fsetdec. Qed.
Lemma close_replaced_t : forall b k y x u, y<>x -> y \notin names_t b -> y \notin names_t u ->
 close_t k y (replace_t x u (open_tt_rec k (typ_fvar y) b))=replace_t x u b.
Proof. induction b; intros k y x u N F G; cbn in *;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec|apply close_t_absent; assumption]; f_equal;
 first [match goal with IH:forall k y x u, _ -> _ -> _ -> _ = _ |- _ => apply IH end]; first [assumption|fsetdec]. Qed.
Fixpoint replace_e (x:atom) (u:typ) (v:raw_exp) : raw_exp := match v with
 | r_exp_bvar p => r_exp_bvar p
 | r_exp_fvar p => r_exp_fvar p
 | r_exp_abs p q => r_exp_abs (replace_t x u p) (replace_e x u q)
 | r_exp_app p q => r_exp_app (replace_e x u p) (replace_e x u q)
 | r_exp_tabs p q => r_exp_tabs (replace_t x u p) (replace_e x u q)
 | r_exp_tapp p q => r_exp_tapp (replace_e x u p) (replace_t x u q)
 | r_exp_nat  => r_exp_nat 
 | r_exp_unfold p q => r_exp_unfold (replace_t x u p) (replace_e x u q)
 | r_exp_fold p q => r_exp_fold (replace_t x u p) (replace_e x u q)
 | r_exp_rcd_nil  => r_exp_rcd_nil 
 | r_exp_rcd_cons p q r => r_exp_rcd_cons p (replace_e x u q) (replace_e x u r)
 | r_exp_rcd_proj p q => r_exp_rcd_proj (replace_e x u p) q
 end.
Definition replace_be x u (b:ebinder) := replace_e x u b.
Lemma fill_e : forall b k x u,x \notin names_e b ->
 replace_e x u (open_te_rec k (typ_fvar x) b)=open_te_rec k u b.
Proof. induction b; intros k x u F; cbn in *;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [reflexivity|congruence|subst; exfalso; fsetdec]; f_equal;
 first [match goal with IH:forall k x u, _ -> _ = _ |- _ => apply IH end | apply fill_t]; fsetdec. Qed.
Lemma close_replaced_e : forall b k y x u, y<>x -> y \notin names_e b -> y \notin names_t u ->
 close_e k y (replace_e x u (open_te_rec k (typ_fvar y) b))=replace_e x u b.
Proof. induction b; intros k y x u N F G; cbn in *;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec|apply close_t_absent; assumption]; f_equal;
 first [match goal with IH:forall k y x u, _ -> _ -> _ -> _ = _ |- _ => apply IH end | apply close_replaced_t]; first [assumption|fsetdec]. Qed.
Lemma replace_typ_nat : forall x u ,replace_t x u (typ_nat ) = typ_nat .
Proof. reflexivity. Qed.
Lemma replace_typ_top : forall x u ,replace_t x u (typ_top ) = typ_top .
Proof. reflexivity. Qed.
Lemma replace_typ_bvar : forall x u p,replace_t x u (typ_bvar p) = typ_bvar p.
Proof. reflexivity. Qed.
Lemma replace_typ_fvar : forall x u p,replace_t x u (typ_fvar p) = if Atom.eq_dec x p then u else typ_fvar p.
Proof. reflexivity. Qed.
Lemma replace_typ_arrow : forall x u p q,replace_t x u (typ_arrow p q) = typ_arrow (replace_t x u p) (replace_t x u q).
Proof. reflexivity. Qed.
Lemma replace_typ_all : forall x u p q,replace_t x u (typ_all p q) = typ_all (replace_t x u p) (replace_bt x u q).
Proof. reflexivity. Qed.
Lemma replace_typ_mu : forall x u p,replace_t x u (typ_mu p) = typ_mu (replace_bt x u p).
Proof. reflexivity. Qed.
Lemma replace_typ_label : forall x u p q,replace_t x u (typ_label p q) = typ_label p (replace_t x u q).
Proof. reflexivity. Qed.
Lemma replace_typ_rcd_nil : forall x u ,replace_t x u (typ_rcd_nil ) = typ_rcd_nil .
Proof. reflexivity. Qed.
Lemma replace_typ_rcd_cons : forall x u p q r,replace_t x u (typ_rcd_cons p q r) = typ_rcd_cons p (replace_t x u q) (replace_t x u r).
Proof. reflexivity. Qed.
Lemma instantiate_t_fresh : forall b x u, x \notin names_bt b -> run_t b u=replace_t x u (run_t b (typ_fvar x)).
Proof. intros; symmetry; apply fill_t; assumption. Qed.
Lemma replace_bt_fresh : forall x u b y,y<>x -> y \notin names_bt b -> y \notin names_t u ->
 replace_bt x u b=abstract_t y (replace_t x u (run_t b (typ_fvar y))).
Proof. intros; symmetry; apply close_replaced_t; assumption. Qed.
Lemma replace_exp_bvar : forall x u p,replace_e x u (exp_bvar p) = exp_bvar p.
Proof. reflexivity. Qed.
Lemma replace_exp_fvar : forall x u p,replace_e x u (exp_fvar p) = exp_fvar p.
Proof. reflexivity. Qed.
Lemma replace_exp_abs : forall x u p q,replace_e x u (exp_abs p q) = exp_abs (replace_t x u p) (replace_e x u q).
Proof. reflexivity. Qed.
Lemma replace_exp_app : forall x u p q,replace_e x u (exp_app p q) = exp_app (replace_e x u p) (replace_e x u q).
Proof. reflexivity. Qed.
Lemma replace_exp_tabs : forall x u p q,replace_e x u (exp_tabs p q) = exp_tabs (replace_t x u p) (replace_be x u q).
Proof. reflexivity. Qed.
Lemma replace_exp_tapp : forall x u p q,replace_e x u (exp_tapp p q) = exp_tapp (replace_e x u p) (replace_t x u q).
Proof. reflexivity. Qed.
Lemma replace_exp_nat : forall x u ,replace_e x u (exp_nat ) = exp_nat .
Proof. reflexivity. Qed.
Lemma replace_exp_unfold : forall x u p q,replace_e x u (exp_unfold p q) = exp_unfold (replace_t x u p) (replace_e x u q).
Proof. reflexivity. Qed.
Lemma replace_exp_fold : forall x u p q,replace_e x u (exp_fold p q) = exp_fold (replace_t x u p) (replace_e x u q).
Proof. reflexivity. Qed.
Lemma replace_exp_rcd_nil : forall x u ,replace_e x u (exp_rcd_nil ) = exp_rcd_nil .
Proof. reflexivity. Qed.
Lemma replace_exp_rcd_cons : forall x u p q r,replace_e x u (exp_rcd_cons p q r) = exp_rcd_cons p (replace_e x u q) (replace_e x u r).
Proof. reflexivity. Qed.
Lemma replace_exp_rcd_proj : forall x u p q,replace_e x u (exp_rcd_proj p q) = exp_rcd_proj (replace_e x u p) q.
Proof. reflexivity. Qed.
Lemma instantiate_e_fresh : forall b x u, x \notin names_be b -> run_e b u=replace_e x u (run_e b (typ_fvar x)).
Proof. intros; symmetry; apply fill_e; assumption. Qed.
Lemma replace_be_fresh : forall x u b y,y<>x -> y \notin names_be b -> y \notin names_t u ->
 replace_be x u b=abstract_e y (replace_e x u (run_e b (typ_fvar y))).
Proof. intros; symmetry; apply close_replaced_e; assumption. Qed.
Definition open_type_binder := open_tt_rec.

Lemma open_type_slot : forall k U i, type_open_t k U (typ_bvar i) = if k === i then U else typ_bvar i.
Proof. reflexivity. Qed.

Lemma open_type_name : forall k U x, type_open_t k U (typ_fvar x) = typ_fvar x.
Proof. reflexivity. Qed.

Lemma open_type_arrow : forall k U A B, type_open_t k U (typ_arrow A B) = typ_arrow (type_open_t k U A) (type_open_t k U B).
Proof. reflexivity. Qed.

Lemma open_type_all : forall k U A b, type_open_t k U (typ_all A b) = typ_all (type_open_t k U A) (open_type_binder (S k) U b).
Proof. reflexivity. Qed.

Lemma open_type_mu : forall k U b, type_open_t k U (typ_mu b) = typ_mu (open_type_binder (S k) U b).
Proof. reflexivity. Qed.

Lemma run_fresh_type_abstraction : forall x e U, x \notin names_e e -> run_e (abstract_e x e) U = type_open_e 0 U e.
Proof. intros; unfold run_e, abstract_e; now rewrite close_e_absent. Qed.

Lemma run_fresh_type_body : forall x T U, x \notin names_t T -> run_t (abstract_t x T) U = type_open_t 0 U T.
Proof. intros; unfold run_t, abstract_t; now rewrite close_t_absent. Qed.


Lemma opening_typ_label : forall k U l T, type_open_t k U (typ_label l T) = typ_label l (type_open_t k U T).
Proof. reflexivity. Qed.

Lemma opening_typ_rcd_nil : forall k U , type_open_t k U (typ_rcd_nil ) = typ_rcd_nil .
Proof. reflexivity. Qed.

Lemma opening_typ_rcd_cons : forall k U l T B, type_open_t k U (typ_rcd_cons l T B) = typ_rcd_cons l (type_open_t k U T) (type_open_t k U B).
Proof. reflexivity. Qed.

Lemma opening_exp_bvar : forall k U i, type_open_e k U (exp_bvar i) = exp_bvar i.
Proof. reflexivity. Qed.

Lemma opening_exp_fvar : forall k U x, type_open_e k U (exp_fvar x) = exp_fvar x.
Proof. reflexivity. Qed.

Lemma opening_exp_app : forall k U e a, type_open_e k U (exp_app e a) = exp_app (type_open_e k U e) (type_open_e k U a).
Proof. reflexivity. Qed.

Lemma opening_exp_tapp : forall k U e T, type_open_e k U (exp_tapp e T) = exp_tapp (type_open_e k U e) (type_open_t k U T).
Proof. reflexivity. Qed.

Lemma opening_exp_unfold : forall k U T e, type_open_e k U (exp_unfold T e) = exp_unfold (type_open_t k U T) (type_open_e k U e).
Proof. reflexivity. Qed.

Lemma opening_exp_fold : forall k U T e, type_open_e k U (exp_fold T e) = exp_fold (type_open_t k U T) (type_open_e k U e).
Proof. reflexivity. Qed.

Lemma opening_exp_rcd_nil : forall k U , type_open_e k U (exp_rcd_nil ) = exp_rcd_nil .
Proof. reflexivity. Qed.

Lemma opening_exp_rcd_cons : forall k U l e a, type_open_e k U (exp_rcd_cons l e a) = exp_rcd_cons l (type_open_e k U e) (type_open_e k U a).
Proof. reflexivity. Qed.

Lemma opening_exp_rcd_proj : forall k U e l, type_open_e k U (exp_rcd_proj e l) = exp_rcd_proj (type_open_e k U e) l.
Proof. reflexivity. Qed.

Lemma open_type_binder_abstract : forall k U x T, x \notin names_t U -> open_type_binder (S k) U (abstract_t x T) = abstract_t x (type_open_t (S k) U T).
Proof. intros. apply open_close_t_other; [discriminate|assumption]. Qed.
End Syntax.
