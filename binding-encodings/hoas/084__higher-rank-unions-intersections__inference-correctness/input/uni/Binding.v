Require Import Bool.

Require Export Metalib.Metatheory.

Require Import List.

Definition typvar : Set := var.

Definition expvar : Set := var.

From Stdlib Require Import Lia.
Inductive typ_shape (T BT:Set) : Set :=
 | s_typ_unit : typ_shape T BT
 | s_typ_top : typ_shape T BT
 | s_typ_bot : typ_shape T BT
 | s_typ_var_b : nat -> typ_shape T BT
 | s_typ_var_f : typvar -> typ_shape T BT
 | s_typ_arrow : T -> T -> typ_shape T BT
 | s_typ_all : BT -> typ_shape T BT
 | s_typ_union : T -> T -> typ_shape T BT
 | s_typ_intersection : T -> T -> typ_shape T BT.
Arguments s_typ_unit {T BT}.
Arguments s_typ_top {T BT}.
Arguments s_typ_bot {T BT}.
Arguments s_typ_var_b {T BT}.
Arguments s_typ_var_f {T BT}.
Arguments s_typ_arrow {T BT}.
Arguments s_typ_all {T BT}.
Arguments s_typ_union {T BT}.
Arguments s_typ_intersection {T BT}.
Definition tag_typ {T BT} (s:typ_shape T BT) : nat := match s with
 | s_typ_unit  => 0
 | s_typ_top  => 1
 | s_typ_bot  => 2
 | s_typ_var_b _ => 3
 | s_typ_var_f _ => 4
 | s_typ_arrow _ _ => 5
 | s_typ_all _ => 6
 | s_typ_union _ _ => 7
 | s_typ_intersection _ _ => 8
 end.
Inductive exp_shape (T E BE:Set) : Set :=
 | s_exp_unit : exp_shape T E BE
 | s_exp_var_b : nat -> exp_shape T E BE
 | s_exp_var_f : expvar -> exp_shape T E BE
 | s_exp_abs : E -> exp_shape T E BE
 | s_exp_app : E -> E -> exp_shape T E BE
 | s_exp_tabs : BE -> exp_shape T E BE
 | s_exp_tapp : E -> T -> exp_shape T E BE
 | s_exp_anno : E -> T -> exp_shape T E BE.
Arguments s_exp_unit {T E BE}.
Arguments s_exp_var_b {T E BE}.
Arguments s_exp_var_f {T E BE}.
Arguments s_exp_abs {T E BE}.
Arguments s_exp_app {T E BE}.
Arguments s_exp_tabs {T E BE}.
Arguments s_exp_tapp {T E BE}.
Arguments s_exp_anno {T E BE}.
Definition tag_exp {T E BE} (s:exp_shape T E BE) : nat := match s with
 | s_exp_unit  => 0
 | s_exp_var_b _ => 1
 | s_exp_var_f _ => 2
 | s_exp_abs _ => 3
 | s_exp_app _ _ => 4
 | s_exp_tabs _ => 5
 | s_exp_tapp _ _ => 6
 | s_exp_anno _ _ => 7
 end.
Module Type HigherOrder.
Parameter typ exp tbinder ebinder : Set.
Parameter view_typ : typ->typ_shape typ tbinder.
Parameter typ_unit : typ.
Parameter typ_top : typ.
Parameter typ_bot : typ.
Parameter typ_var_b : nat -> typ.
Parameter typ_var_f : typvar -> typ.
Parameter typ_arrow : typ -> typ -> typ.
Parameter typ_all : tbinder -> typ.
Parameter typ_union : typ -> typ -> typ.
Parameter typ_intersection : typ -> typ -> typ.
Definition pack_typ (s:typ_shape typ tbinder) := match s with
 | s_typ_unit  => typ_unit 
 | s_typ_top  => typ_top 
 | s_typ_bot  => typ_bot 
 | s_typ_var_b p0 => typ_var_b p0
 | s_typ_var_f p0 => typ_var_f p0
 | s_typ_arrow p0 p1 => typ_arrow p0 p1
 | s_typ_all p0 => typ_all p0
 | s_typ_union p0 p1 => typ_union p0 p1
 | s_typ_intersection p0 p1 => typ_intersection p0 p1
 end.
Parameter pack_typ_view : forall e,pack_typ(view_typ e)=e.
Parameter view_typ_unit : view_typ (typ_unit )=s_typ_unit .
Parameter view_typ_top : view_typ (typ_top )=s_typ_top .
Parameter view_typ_bot : view_typ (typ_bot )=s_typ_bot .
Parameter view_typ_var_b : forall p0, view_typ (typ_var_b p0)=s_typ_var_b p0.
Parameter view_typ_var_f : forall p0, view_typ (typ_var_f p0)=s_typ_var_f p0.
Parameter view_typ_arrow : forall p0 p1, view_typ (typ_arrow p0 p1)=s_typ_arrow p0 p1.
Parameter view_typ_all : forall p0, view_typ (typ_all p0)=s_typ_all p0.
Parameter view_typ_union : forall p0 p1, view_typ (typ_union p0 p1)=s_typ_union p0 p1.
Parameter view_typ_intersection : forall p0 p1, view_typ (typ_intersection p0 p1)=s_typ_intersection p0 p1.
Parameter names_t : typ->atoms.
Parameter names_bt : tbinder->atoms.
Parameter names_view_t : forall e,names_t e=match view_typ e with
 | s_typ_unit  => {}
 | s_typ_top  => {}
 | s_typ_bot  => {}
 | s_typ_var_b p0 => {}
 | s_typ_var_f p0 => singleton p0
 | s_typ_arrow p0 p1 => (union (names_t p0) (names_t p1))
 | s_typ_all p0 => (names_bt p0)
 | s_typ_union p0 p1 => (union (names_t p0) (names_t p1))
 | s_typ_intersection p0 p1 => (union (names_t p0) (names_t p1))
 end.
Parameter height_t : typ->nat.
Parameter height_bt : tbinder->nat.
Parameter height_view_t : forall e,height_t e=match view_typ e with
 | s_typ_unit  => S (0)
 | s_typ_top  => S (0)
 | s_typ_bot  => S (0)
 | s_typ_var_b p0 => S (0)
 | s_typ_var_f p0 => S (0)
 | s_typ_arrow p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 | s_typ_all p0 => S ((Nat.max 0 (height_bt p0)))
 | s_typ_union p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 | s_typ_intersection p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 end.
Parameter run_t : tbinder->typ->typ.
Parameter bind_t : (typ->typ)->tbinder.
Parameter abstract_t : atom->typ->tbinder.
Definition Body_t (f:typ->typ) := exists b,forall u,f u=run_t b u.
Parameter view_exp : exp->exp_shape typ exp ebinder.
Parameter exp_unit : exp.
Parameter exp_var_b : nat -> exp.
Parameter exp_var_f : expvar -> exp.
Parameter exp_abs : exp -> exp.
Parameter exp_app : exp -> exp -> exp.
Parameter exp_tabs : ebinder -> exp.
Parameter exp_tapp : exp -> typ -> exp.
Parameter exp_anno : exp -> typ -> exp.
Definition pack_exp (s:exp_shape typ exp ebinder) := match s with
 | s_exp_unit  => exp_unit 
 | s_exp_var_b p0 => exp_var_b p0
 | s_exp_var_f p0 => exp_var_f p0
 | s_exp_abs p0 => exp_abs p0
 | s_exp_app p0 p1 => exp_app p0 p1
 | s_exp_tabs p0 => exp_tabs p0
 | s_exp_tapp p0 p1 => exp_tapp p0 p1
 | s_exp_anno p0 p1 => exp_anno p0 p1
 end.
Parameter pack_exp_view : forall e,pack_exp(view_exp e)=e.
Parameter view_exp_unit : view_exp (exp_unit )=s_exp_unit .
Parameter view_exp_var_b : forall p0, view_exp (exp_var_b p0)=s_exp_var_b p0.
Parameter view_exp_var_f : forall p0, view_exp (exp_var_f p0)=s_exp_var_f p0.
Parameter view_exp_abs : forall p0, view_exp (exp_abs p0)=s_exp_abs p0.
Parameter view_exp_app : forall p0 p1, view_exp (exp_app p0 p1)=s_exp_app p0 p1.
Parameter view_exp_tabs : forall p0, view_exp (exp_tabs p0)=s_exp_tabs p0.
Parameter view_exp_tapp : forall p0 p1, view_exp (exp_tapp p0 p1)=s_exp_tapp p0 p1.
Parameter view_exp_anno : forall p0 p1, view_exp (exp_anno p0 p1)=s_exp_anno p0 p1.
Parameter names_e : exp->atoms.
Parameter names_be : ebinder->atoms.
Parameter names_view_e : forall e,names_e e=match view_exp e with
 | s_exp_unit  => {}
 | s_exp_var_b p0 => {}
 | s_exp_var_f p0 => {}
 | s_exp_abs p0 => (names_e p0)
 | s_exp_app p0 p1 => (union (names_e p0) (names_e p1))
 | s_exp_tabs p0 => (names_be p0)
 | s_exp_tapp p0 p1 => (union (names_e p0) (names_t p1))
 | s_exp_anno p0 p1 => (union (names_e p0) (names_t p1))
 end.
Parameter height_e : exp->nat.
Parameter height_be : ebinder->nat.
Parameter height_view_e : forall e,height_e e=match view_exp e with
 | s_exp_unit  => S (0)
 | s_exp_var_b p0 => S (0)
 | s_exp_var_f p0 => S (0)
 | s_exp_abs p0 => S ((Nat.max 0 (height_e p0)))
 | s_exp_app p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_e p1)))
 | s_exp_tabs p0 => S ((Nat.max 0 (height_be p0)))
 | s_exp_tapp p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_t p1)))
 | s_exp_anno p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_t p1)))
 end.
Parameter run_e : ebinder->typ->exp.
Parameter bind_e : (typ->exp)->ebinder.
Parameter abstract_e : atom->exp->ebinder.
Definition Body_e (f:typ->exp) := exists b,forall u,f u=run_e b u.
Parameter open_exp_wrt_exp_rec : nat->exp->exp->exp.
Parameter term_under : nat->exp->ebinder->ebinder.
Parameter subst_typ_in_typ : typ->atom->typ->typ.
Parameter subst_typ_in_exp : typ->atom->exp->exp.
Parameter subst_tb : typ->atom->tbinder->tbinder.
Parameter subst_eb : typ->atom->ebinder->ebinder.
Parameter bind_t_ext : forall f h,(forall u,f u=h u)->bind_t f=bind_t h.
Parameter bind_run_t : forall b,bind_t (run_t b)=b.
Parameter run_bind_t : forall f,Body_t f -> forall u,run_t (bind_t f) u=f u.
Parameter run_fresh_t : forall b x u,x \notin names_bt b -> run_t b u=subst_typ_in_typ u x (run_t b (typ_var_f x)).
Parameter open_height_t : forall b x,height_t (run_t b (typ_var_f x))=height_bt b.
Parameter open_names_t : forall b,names_t (run_t b typ_unit)=names_bt b.
Parameter abstract_run_t : forall b x,x \notin names_bt b -> abstract_t x (run_t b (typ_var_f x))=b.
Parameter replace_typ_unit : forall u x ,subst_typ_in_typ u x (typ_unit )=typ_unit .
Parameter body_typ_unit : Body_t (fun u=>typ_unit ).
Parameter replace_typ_top : forall u x ,subst_typ_in_typ u x (typ_top )=typ_top .
Parameter body_typ_top : Body_t (fun u=>typ_top ).
Parameter replace_typ_bot : forall u x ,subst_typ_in_typ u x (typ_bot )=typ_bot .
Parameter body_typ_bot : Body_t (fun u=>typ_bot ).
Parameter replace_typ_var_b : forall u x p0,subst_typ_in_typ u x (typ_var_b p0)=typ_var_b p0.
Parameter replace_typ_var_f : forall u x p0,subst_typ_in_typ u x (typ_var_f p0)=if eq_var p0 x then u else typ_var_f p0.
Parameter body_typ_var_f : forall p0, Body_t (fun u=>typ_var_f p0).
Parameter replace_typ_arrow : forall u x p0 p1,subst_typ_in_typ u x (typ_arrow p0 p1)=typ_arrow (subst_typ_in_typ u x p0) (subst_typ_in_typ u x p1).
Parameter body_typ_arrow : forall p0 p1, Body_t p0 -> Body_t p1 -> Body_t (fun u=>typ_arrow (p0 u) (p1 u)).
Parameter replace_typ_all : forall u x p0,subst_typ_in_typ u x (typ_all p0)=typ_all (subst_tb u x p0).
Parameter replace_typ_union : forall u x p0 p1,subst_typ_in_typ u x (typ_union p0 p1)=typ_union (subst_typ_in_typ u x p0) (subst_typ_in_typ u x p1).
Parameter body_typ_union : forall p0 p1, Body_t p0 -> Body_t p1 -> Body_t (fun u=>typ_union (p0 u) (p1 u)).
Parameter replace_typ_intersection : forall u x p0 p1,subst_typ_in_typ u x (typ_intersection p0 p1)=typ_intersection (subst_typ_in_typ u x p0) (subst_typ_in_typ u x p1).
Parameter body_typ_intersection : forall p0 p1, Body_t p0 -> Body_t p1 -> Body_t (fun u=>typ_intersection (p0 u) (p1 u)).
Parameter bind_e_ext : forall f h,(forall u,f u=h u)->bind_e f=bind_e h.
Parameter bind_run_e : forall b,bind_e (run_e b)=b.
Parameter run_bind_e : forall f,Body_e f -> forall u,run_e (bind_e f) u=f u.
Parameter run_fresh_e : forall b x u,x \notin names_be b -> run_e b u=subst_typ_in_exp u x (run_e b (typ_var_f x)).
Parameter open_height_e : forall b x,height_e (run_e b (typ_var_f x))=height_be b.
Parameter open_names_e : forall b,names_e (run_e b typ_unit)=names_be b.
Parameter abstract_run_e : forall b x,x \notin names_be b -> abstract_e x (run_e b (typ_var_f x))=b.
Parameter replace_exp_unit : forall u x ,subst_typ_in_exp u x (exp_unit )=exp_unit .
Parameter body_exp_unit : Body_e (fun u=>exp_unit ).
Parameter ee_exp_unit : forall k f ,open_exp_wrt_exp_rec k f (exp_unit )=exp_unit .
Parameter replace_exp_var_b : forall u x p0,subst_typ_in_exp u x (exp_var_b p0)=exp_var_b p0.
Parameter body_exp_var_b : forall p0, Body_e (fun u=>exp_var_b p0).
Parameter ee_exp_var_b : forall k f p0,open_exp_wrt_exp_rec k f (exp_var_b p0)=match lt_eq_lt_dec p0 k with inleft (left _) => exp_var_b p0 | inleft (right _) => f | inright _ => exp_var_b (p0-1) end.
Parameter replace_exp_var_f : forall u x p0,subst_typ_in_exp u x (exp_var_f p0)=exp_var_f p0.
Parameter body_exp_var_f : forall p0, Body_e (fun u=>exp_var_f p0).
Parameter ee_exp_var_f : forall k f p0,open_exp_wrt_exp_rec k f (exp_var_f p0)=exp_var_f p0.
Parameter replace_exp_abs : forall u x p0,subst_typ_in_exp u x (exp_abs p0)=exp_abs (subst_typ_in_exp u x p0).
Parameter body_exp_abs : forall p0, Body_e p0 -> Body_e (fun u=>exp_abs (p0 u)).
Parameter ee_exp_abs : forall k f p0,open_exp_wrt_exp_rec k f (exp_abs p0)=exp_abs (open_exp_wrt_exp_rec (S k) f p0).
Parameter replace_exp_app : forall u x p0 p1,subst_typ_in_exp u x (exp_app p0 p1)=exp_app (subst_typ_in_exp u x p0) (subst_typ_in_exp u x p1).
Parameter body_exp_app : forall p0 p1, Body_e p0 -> Body_e p1 -> Body_e (fun u=>exp_app (p0 u) (p1 u)).
Parameter ee_exp_app : forall k f p0 p1,open_exp_wrt_exp_rec k f (exp_app p0 p1)=exp_app (open_exp_wrt_exp_rec k f p0) (open_exp_wrt_exp_rec k f p1).
Parameter replace_exp_tabs : forall u x p0,subst_typ_in_exp u x (exp_tabs p0)=exp_tabs (subst_eb u x p0).
Parameter ee_exp_tabs : forall k f p0,open_exp_wrt_exp_rec k f (exp_tabs p0)=exp_tabs (term_under k f p0).
Parameter replace_exp_tapp : forall u x p0 p1,subst_typ_in_exp u x (exp_tapp p0 p1)=exp_tapp (subst_typ_in_exp u x p0) (subst_typ_in_typ u x p1).
Parameter body_exp_tapp : forall p0 p1, Body_e p0 -> Body_t p1 -> Body_e (fun u=>exp_tapp (p0 u) (p1 u)).
Parameter ee_exp_tapp : forall k f p0 p1,open_exp_wrt_exp_rec k f (exp_tapp p0 p1)=exp_tapp (open_exp_wrt_exp_rec k f p0) p1.
Parameter replace_exp_anno : forall u x p0 p1,subst_typ_in_exp u x (exp_anno p0 p1)=exp_anno (subst_typ_in_exp u x p0) (subst_typ_in_typ u x p1).
Parameter body_exp_anno : forall p0 p1, Body_e p0 -> Body_t p1 -> Body_e (fun u=>exp_anno (p0 u) (p1 u)).
Parameter ee_exp_anno : forall k f p0 p1,open_exp_wrt_exp_rec k f (exp_anno p0 p1)=exp_anno (open_exp_wrt_exp_rec k f p0) p1.
Parameter scoped_t : nat -> typ -> Prop.
Parameter scoped_bt : nat -> tbinder -> Prop.
Parameter scoped_view_t : forall k e, scoped_t k e = match view_typ e with
  | s_typ_unit  => True
  | s_typ_top  => True
  | s_typ_bot  => True
  | s_typ_var_b i => i < k
  | s_typ_var_f x => True
  | s_typ_arrow a b => scoped_t k a /\ scoped_t k b
  | s_typ_all a => scoped_bt (S k) a
  | s_typ_union a b => scoped_t k a /\ scoped_t k b
  | s_typ_intersection a b => scoped_t k a /\ scoped_t k b
  end.
Parameter scoped_e : nat -> exp -> Prop.
Parameter scoped_be : nat -> ebinder -> Prop.
Parameter scoped_view_e : forall k e, scoped_e k e = match view_exp e with
  | s_exp_unit  => True
  | s_exp_var_b i => True
  | s_exp_var_f x => True
  | s_exp_abs e => scoped_e k e
  | s_exp_app e f => scoped_e k e /\ scoped_e k f
  | s_exp_tabs e => scoped_be (S k) e
  | s_exp_tapp e a => scoped_e k e /\ scoped_t k a
  | s_exp_anno e a => scoped_e k e /\ scoped_t k a
  end.
Parameter run_subst_tb : forall u x b z, z<>x -> scoped_t 0 u -> run_t (subst_tb u x b) (typ_var_f z) = subst_typ_in_typ u x (run_t b (typ_var_f z)).
Parameter run_subst_eb : forall u x b z, z<>x -> scoped_t 0 u -> run_e (subst_eb u x b) (typ_var_f z) = subst_typ_in_exp u x (run_e b (typ_var_f z)).
Parameter run_term_under : forall i f b u, scoped_e 0 f -> run_e (term_under i f b) u = open_exp_wrt_exp_rec i f (run_e b u).
Parameter scoped_bt_probe : forall k b, scoped_bt (S k) b <-> scoped_t k (run_t b typ_unit).
Parameter scoped_be_probe : forall k b, scoped_be (S k) b <-> scoped_e k (run_e b typ_unit).
Parameter body_const_t : forall t, Body_t (fun _ => t).
Parameter body_const_e : forall e, Body_e (fun _ => e).
Parameter body_t_id : Body_t (fun t=>t).
Parameter uniform_t : forall f,Body_t f -> (forall u,f u=u) \/ (forall u v,tag_typ (view_typ (f u))=tag_typ (view_typ (f v))).
Parameter uniform_e : forall f,Body_e f -> forall u v,tag_exp (view_exp (f u))=tag_exp (view_exp (f v)).
Definition annotated_body (e:ebinder) (a:tbinder) : ebinder := bind_e (fun u=>exp_anno (run_e e u) (run_t a u)).
Parameter annotated_apply : forall e a u,run_e (annotated_body e a) u=exp_anno (run_e e u) (run_t a u).
End HigherOrder.
Module Export Syntax : HigherOrder.
Module R.
Inductive typ : Set :=
 | typ_unit : typ
 | typ_top : typ
 | typ_bot : typ
 | typ_var_b (_:nat)
 | typ_var_f (X:typvar)
 | typ_arrow (A1:typ) (A2:typ)
 | typ_all (A:typ)
 | typ_union (A1:typ) (A2:typ)
 | typ_intersection (A1:typ) (A2:typ).

Inductive exp : Set :=
 | exp_unit : exp
 | exp_var_b (_:nat)
 | exp_var_f (x:expvar)
 | exp_abs (e:exp)
 | exp_app (e1:exp) (e2:exp)
 | exp_tabs (e:exp)
 | exp_tapp (e:exp) (A:typ)
 | exp_anno (e:exp) (A:typ).

Fixpoint open_typ_wrt_typ_rec (k:nat) (A_5:typ) (A__6:typ) {struct A__6}: typ :=
  match A__6 with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | (typ_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => typ_var_b nat
        | inleft (right _) => A_5
        | inright _ => typ_var_b (nat - 1)
      end
  | (typ_var_f X) => typ_var_f X
  | (typ_arrow A1 A2) => typ_arrow (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
  | (typ_all A) => typ_all (open_typ_wrt_typ_rec (S k) A_5 A)
  | (typ_union A1 A2) => typ_union (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
  | (typ_intersection A1 A2) => typ_intersection (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
end.

Fixpoint open_exp_wrt_exp_rec (k:nat) (e_5:exp) (e__6:exp) {struct e__6}: exp :=
  match e__6 with
  | exp_unit => exp_unit
  | (exp_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => exp_var_b nat
        | inleft (right _) => e_5
        | inright _ => exp_var_b (nat - 1)
      end
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_exp_rec (S k) e_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_exp_rec k e_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_exp_rec k e_5 e) A
  | (exp_anno e A) => exp_anno (open_exp_wrt_exp_rec k e_5 e) A
end.

Fixpoint open_exp_wrt_typ_rec (k:nat) (A_5:typ) (e_5:exp) {struct e_5}: exp :=
  match e_5 with
  | exp_unit => exp_unit
  | (exp_var_b nat) => exp_var_b nat
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_typ_rec k A_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_typ_rec k A_5 e1) (open_exp_wrt_typ_rec k A_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_typ_rec (S k) A_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A)
  | (exp_anno e A) => exp_anno (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A)
end.

Definition open_typ_wrt_typ A_5 A__6 := open_typ_wrt_typ_rec 0 A__6 A_5.

Definition open_exp_wrt_exp e_5 e__6 := open_exp_wrt_exp_rec 0 e__6 e_5.

Definition open_exp_wrt_typ A_5 e_5 := open_exp_wrt_typ_rec 0 e_5 A_5.

Fixpoint ftvar_in_typ (A_5:typ) : vars :=
  match A_5 with
  | typ_unit => {}
  | typ_top => {}
  | typ_bot => {}
  | (typ_var_b nat) => {}
  | (typ_var_f X) => {{X}}
  | (typ_arrow A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
  | (typ_all A) => (ftvar_in_typ A)
  | (typ_union A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
  | (typ_intersection A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
end.

Fixpoint subst_typ_in_typ (A_5:typ) (X5:typvar) (A__6:typ) {struct A__6} : typ :=
  match A__6 with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | (typ_var_b nat) => typ_var_b nat
  | (typ_var_f X) => (if eq_var X X5 then A_5 else (typ_var_f X))
  | (typ_arrow A1 A2) => typ_arrow (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (typ_all A) => typ_all (subst_typ_in_typ A_5 X5 A)
  | (typ_union A1 A2) => typ_union (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (typ_intersection A1 A2) => typ_intersection (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
end.

Fixpoint subst_typ_in_exp (A_5:typ) (X5:typvar) (e_5:exp) {struct e_5} : exp :=
  match e_5 with
  | exp_unit => exp_unit
  | (exp_var_b nat) => exp_var_b nat
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (subst_typ_in_exp A_5 X5 e)
  | (exp_app e1 e2) => exp_app (subst_typ_in_exp A_5 X5 e1) (subst_typ_in_exp A_5 X5 e2)
  | (exp_tabs e) => exp_tabs (subst_typ_in_exp A_5 X5 e)
  | (exp_tapp e A) => exp_tapp (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
  | (exp_anno e A) => exp_anno (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
end.

End R.
Definition typ:=R.typ. Definition tbinder:=R.typ.
Definition exp:=R.exp. Definition ebinder:=R.exp.
Definition typ_unit:=R.typ_unit.
Definition typ_top:=R.typ_top.
Definition typ_bot:=R.typ_bot.
Definition typ_var_b:=R.typ_var_b.
Definition typ_var_f:=R.typ_var_f.
Definition typ_arrow:=R.typ_arrow.
Definition typ_all:=R.typ_all.
Definition typ_union:=R.typ_union.
Definition typ_intersection:=R.typ_intersection.
Definition view_typ (e:typ) : typ_shape typ tbinder := match e with
 | R.typ_unit  => s_typ_unit 
 | R.typ_top  => s_typ_top 
 | R.typ_bot  => s_typ_bot 
 | R.typ_var_b p0 => s_typ_var_b p0
 | R.typ_var_f p0 => s_typ_var_f p0
 | R.typ_arrow p0 p1 => s_typ_arrow p0 p1
 | R.typ_all p0 => s_typ_all p0
 | R.typ_union p0 p1 => s_typ_union p0 p1
 | R.typ_intersection p0 p1 => s_typ_intersection p0 p1
 end.
Definition pack_typ (s:typ_shape typ tbinder) := match s with
 | s_typ_unit  => typ_unit 
 | s_typ_top  => typ_top 
 | s_typ_bot  => typ_bot 
 | s_typ_var_b p0 => typ_var_b p0
 | s_typ_var_f p0 => typ_var_f p0
 | s_typ_arrow p0 p1 => typ_arrow p0 p1
 | s_typ_all p0 => typ_all p0
 | s_typ_union p0 p1 => typ_union p0 p1
 | s_typ_intersection p0 p1 => typ_intersection p0 p1
 end.
Definition names_t:=R.ftvar_in_typ.
Definition names_bt:=names_t.
Fixpoint height_t  (e:R.typ) : nat := match e with
 | R.typ_unit  => S (0)
 | R.typ_top  => S (0)
 | R.typ_bot  => S (0)
 | R.typ_var_b p0 => S (0)
 | R.typ_var_f p0 => S (0)
 | R.typ_arrow p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 | R.typ_all p0 => S ((Nat.max 0 (height_t p0)))
 | R.typ_union p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 | R.typ_intersection p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 end.
Definition height_bt:=height_t.
Fixpoint close_t (k:nat) (x:atom) (e:R.typ) : R.typ := match e with
 | R.typ_unit  => R.typ_unit 
 | R.typ_top  => R.typ_top 
 | R.typ_bot  => R.typ_bot 
 | R.typ_var_b p0 => if le_dec k p0 then R.typ_var_b (S p0) else R.typ_var_b p0
 | R.typ_var_f p0 => if Atom.eq_dec x p0 then R.typ_var_b k else R.typ_var_f p0
 | R.typ_arrow p0 p1 => R.typ_arrow (close_t k x p0) (close_t k x p1)
 | R.typ_all p0 => R.typ_all (close_t (S k) x p0)
 | R.typ_union p0 p1 => R.typ_union (close_t k x p0) (close_t k x p1)
 | R.typ_intersection p0 p1 => R.typ_intersection (close_t k x p0) (close_t k x p1)
 end.
Definition run_t (b:tbinder)(u:typ):=R.open_typ_wrt_typ_rec 0 u b.
Definition abstract_t x (e:typ):=close_t 0 x e.
Definition bind_t (f:typ->typ) := let z:=proj1_sig (atom_fresh (names_t (f typ_unit))) in abstract_t z (f (typ_var_f z)).
Definition Body_t (f:typ->typ) := exists b,forall u,f u=run_t b u.
Definition exp_unit:=R.exp_unit.
Definition exp_var_b:=R.exp_var_b.
Definition exp_var_f:=R.exp_var_f.
Definition exp_abs:=R.exp_abs.
Definition exp_app:=R.exp_app.
Definition exp_tabs:=R.exp_tabs.
Definition exp_tapp:=R.exp_tapp.
Definition exp_anno:=R.exp_anno.
Definition view_exp (e:exp) : exp_shape typ exp ebinder := match e with
 | R.exp_unit  => s_exp_unit 
 | R.exp_var_b p0 => s_exp_var_b p0
 | R.exp_var_f p0 => s_exp_var_f p0
 | R.exp_abs p0 => s_exp_abs p0
 | R.exp_app p0 p1 => s_exp_app p0 p1
 | R.exp_tabs p0 => s_exp_tabs p0
 | R.exp_tapp p0 p1 => s_exp_tapp p0 p1
 | R.exp_anno p0 p1 => s_exp_anno p0 p1
 end.
Definition pack_exp (s:exp_shape typ exp ebinder) := match s with
 | s_exp_unit  => exp_unit 
 | s_exp_var_b p0 => exp_var_b p0
 | s_exp_var_f p0 => exp_var_f p0
 | s_exp_abs p0 => exp_abs p0
 | s_exp_app p0 p1 => exp_app p0 p1
 | s_exp_tabs p0 => exp_tabs p0
 | s_exp_tapp p0 p1 => exp_tapp p0 p1
 | s_exp_anno p0 p1 => exp_anno p0 p1
 end.
Fixpoint names_e  (e:R.exp) : atoms := match e with
 | R.exp_unit  => {}
 | R.exp_var_b p0 => {}
 | R.exp_var_f p0 => {}
 | R.exp_abs p0 => (names_e p0)
 | R.exp_app p0 p1 => (union (names_e p0) (names_e p1))
 | R.exp_tabs p0 => (names_e p0)
 | R.exp_tapp p0 p1 => (union (names_e p0) (names_t p1))
 | R.exp_anno p0 p1 => (union (names_e p0) (names_t p1))
 end.
Definition names_be:=names_e.
Fixpoint height_e  (e:R.exp) : nat := match e with
 | R.exp_unit  => S (0)
 | R.exp_var_b p0 => S (0)
 | R.exp_var_f p0 => S (0)
 | R.exp_abs p0 => S ((Nat.max 0 (height_e p0)))
 | R.exp_app p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_e p1)))
 | R.exp_tabs p0 => S ((Nat.max 0 (height_e p0)))
 | R.exp_tapp p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_t p1)))
 | R.exp_anno p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_t p1)))
 end.
Definition height_be:=height_e.
Fixpoint close_e (k:nat) (x:atom) (e:R.exp) : R.exp := match e with
 | R.exp_unit  => R.exp_unit 
 | R.exp_var_b p0 => R.exp_var_b p0
 | R.exp_var_f p0 => R.exp_var_f p0
 | R.exp_abs p0 => R.exp_abs (close_e k x p0)
 | R.exp_app p0 p1 => R.exp_app (close_e k x p0) (close_e k x p1)
 | R.exp_tabs p0 => R.exp_tabs (close_e (S k) x p0)
 | R.exp_tapp p0 p1 => R.exp_tapp (close_e k x p0) (close_t k x p1)
 | R.exp_anno p0 p1 => R.exp_anno (close_e k x p0) (close_t k x p1)
 end.
Definition run_e (b:ebinder)(u:typ):=R.open_exp_wrt_typ_rec 0 u b.
Definition abstract_e x (e:exp):=close_e 0 x e.
Definition bind_e (f:typ->exp) := let z:=proj1_sig (atom_fresh (names_e (f typ_unit))) in abstract_e z (f (typ_var_f z)).
Definition Body_e (f:typ->exp) := exists b,forall u,f u=run_e b u.
Definition open_exp_wrt_exp_rec:=R.open_exp_wrt_exp_rec.
Definition term_under:=R.open_exp_wrt_exp_rec.
Definition subst_typ_in_typ:=R.subst_typ_in_typ.
Definition subst_typ_in_exp:=R.subst_typ_in_exp.
Definition subst_tb:=R.subst_typ_in_typ.
Definition subst_eb:=R.subst_typ_in_exp.
Ltac cmp := repeat match goal with |- context [lt_eq_lt_dec ?n ?k] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]; cbn end.
Lemma names_probe_t : forall e k, names_t (R.open_typ_wrt_typ_rec k typ_unit e)=names_t e.
Proof. induction e; intros; cbn; cmp; try reflexivity;
 repeat match goal with IH:forall k, _ = _ |- _ => progress rewrite IH end;
 reflexivity. Qed.
Lemma height_probe_t : forall e k x, height_t (R.open_typ_wrt_typ_rec k (typ_var_f x) e)=height_t e.
Proof. induction e; intros; cbn; cmp; try reflexivity;
 repeat match goal with IH:forall k x, _ = _ |- _ => progress rewrite IH end;
 reflexivity. Qed.
Lemma recover_t : forall e k x,x \notin names_t e -> close_t k x (R.open_typ_wrt_typ_rec k (typ_var_f x) e)=e.
Proof. induction e; intros k x F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|f_equal; lia|subst; exfalso; fsetdec]; f_equal;
 first [match goal with IH:forall k x, _ -> _ = ?v |- _ = ?v => apply IH end]; fsetdec. Qed.
Lemma fill_fresh_t : forall e k x u,x \notin names_t e -> subst_typ_in_typ u x (R.open_typ_wrt_typ_rec k (typ_var_f x) e)=R.open_typ_wrt_typ_rec k u e.
Proof. induction e; intros k x u F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec]; f_equal;
 first [match goal with IH:forall k x u, _ -> _ = _ |- _ => apply IH end]; fsetdec. Qed.
Lemma names_probe_e : forall e k, names_e (R.open_exp_wrt_typ_rec k typ_unit e)=names_e e.
Proof. induction e; intros; cbn; cmp; try reflexivity;
 repeat match goal with IH:forall k, _ = _ |- _ => progress rewrite IH end;
 repeat rewrite names_probe_t; reflexivity. Qed.
Lemma height_probe_e : forall e k x, height_e (R.open_exp_wrt_typ_rec k (typ_var_f x) e)=height_e e.
Proof. induction e; intros; cbn; cmp; try reflexivity;
 repeat match goal with IH:forall k x, _ = _ |- _ => progress rewrite IH end;
 repeat rewrite height_probe_t; reflexivity. Qed.
Lemma recover_e : forall e k x,x \notin names_e e -> close_e k x (R.open_exp_wrt_typ_rec k (typ_var_f x) e)=e.
Proof. induction e; intros k z F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|f_equal; lia|subst; exfalso; fsetdec]; f_equal;
 first [match goal with IH:forall k x, _ -> _ = ?v |- _ = ?v => apply IH end | apply recover_t]; fsetdec. Qed.
Lemma fill_fresh_e : forall e k x u,x \notin names_e e -> subst_typ_in_exp u x (R.open_exp_wrt_typ_rec k (typ_var_f x) e)=R.open_exp_wrt_typ_rec k u e.
Proof. induction e; intros k z u F; cbn in *; cmp;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [subst; reflexivity|congruence|subst; exfalso; fsetdec]; f_equal;
 first [apply fill_fresh_t | match goal with IH:forall k x u, _ -> _ = _ |- _ => apply IH end]; fsetdec. Qed.
Definition annotated_body (e:ebinder) (a:tbinder) : ebinder := bind_e (fun u=>exp_anno (run_e e u) (run_t a u)).
Lemma pack_typ_view : forall e,pack_typ(view_typ e)=e.
Proof. destruct e; reflexivity. Qed.
Lemma view_typ_unit : view_typ (typ_unit )=s_typ_unit .
Proof. reflexivity. Qed.
Lemma view_typ_top : view_typ (typ_top )=s_typ_top .
Proof. reflexivity. Qed.
Lemma view_typ_bot : view_typ (typ_bot )=s_typ_bot .
Proof. reflexivity. Qed.
Lemma view_typ_var_b : forall p0, view_typ (typ_var_b p0)=s_typ_var_b p0.
Proof. reflexivity. Qed.
Lemma view_typ_var_f : forall p0, view_typ (typ_var_f p0)=s_typ_var_f p0.
Proof. reflexivity. Qed.
Lemma view_typ_arrow : forall p0 p1, view_typ (typ_arrow p0 p1)=s_typ_arrow p0 p1.
Proof. reflexivity. Qed.
Lemma view_typ_all : forall p0, view_typ (typ_all p0)=s_typ_all p0.
Proof. reflexivity. Qed.
Lemma view_typ_union : forall p0 p1, view_typ (typ_union p0 p1)=s_typ_union p0 p1.
Proof. reflexivity. Qed.
Lemma view_typ_intersection : forall p0 p1, view_typ (typ_intersection p0 p1)=s_typ_intersection p0 p1.
Proof. reflexivity. Qed.
Lemma names_view_t : forall e,names_t e=match view_typ e with
 | s_typ_unit  => {}
 | s_typ_top  => {}
 | s_typ_bot  => {}
 | s_typ_var_b p0 => {}
 | s_typ_var_f p0 => singleton p0
 | s_typ_arrow p0 p1 => (union (names_t p0) (names_t p1))
 | s_typ_all p0 => (names_bt p0)
 | s_typ_union p0 p1 => (union (names_t p0) (names_t p1))
 | s_typ_intersection p0 p1 => (union (names_t p0) (names_t p1))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma height_view_t : forall e,height_t e=match view_typ e with
 | s_typ_unit  => S (0)
 | s_typ_top  => S (0)
 | s_typ_bot  => S (0)
 | s_typ_var_b p0 => S (0)
 | s_typ_var_f p0 => S (0)
 | s_typ_arrow p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 | s_typ_all p0 => S ((Nat.max 0 (height_bt p0)))
 | s_typ_union p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 | s_typ_intersection p0 p1 => S ((Nat.max (Nat.max 0 (height_t p0)) (height_t p1)))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma pack_exp_view : forall e,pack_exp(view_exp e)=e.
Proof. destruct e; reflexivity. Qed.
Lemma view_exp_unit : view_exp (exp_unit )=s_exp_unit .
Proof. reflexivity. Qed.
Lemma view_exp_var_b : forall p0, view_exp (exp_var_b p0)=s_exp_var_b p0.
Proof. reflexivity. Qed.
Lemma view_exp_var_f : forall p0, view_exp (exp_var_f p0)=s_exp_var_f p0.
Proof. reflexivity. Qed.
Lemma view_exp_abs : forall p0, view_exp (exp_abs p0)=s_exp_abs p0.
Proof. reflexivity. Qed.
Lemma view_exp_app : forall p0 p1, view_exp (exp_app p0 p1)=s_exp_app p0 p1.
Proof. reflexivity. Qed.
Lemma view_exp_tabs : forall p0, view_exp (exp_tabs p0)=s_exp_tabs p0.
Proof. reflexivity. Qed.
Lemma view_exp_tapp : forall p0 p1, view_exp (exp_tapp p0 p1)=s_exp_tapp p0 p1.
Proof. reflexivity. Qed.
Lemma view_exp_anno : forall p0 p1, view_exp (exp_anno p0 p1)=s_exp_anno p0 p1.
Proof. reflexivity. Qed.
Lemma names_view_e : forall e,names_e e=match view_exp e with
 | s_exp_unit  => {}
 | s_exp_var_b p0 => {}
 | s_exp_var_f p0 => {}
 | s_exp_abs p0 => (names_e p0)
 | s_exp_app p0 p1 => (union (names_e p0) (names_e p1))
 | s_exp_tabs p0 => (names_be p0)
 | s_exp_tapp p0 p1 => (union (names_e p0) (names_t p1))
 | s_exp_anno p0 p1 => (union (names_e p0) (names_t p1))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma height_view_e : forall e,height_e e=match view_exp e with
 | s_exp_unit  => S (0)
 | s_exp_var_b p0 => S (0)
 | s_exp_var_f p0 => S (0)
 | s_exp_abs p0 => S ((Nat.max 0 (height_e p0)))
 | s_exp_app p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_e p1)))
 | s_exp_tabs p0 => S ((Nat.max 0 (height_be p0)))
 | s_exp_tapp p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_t p1)))
 | s_exp_anno p0 p1 => S ((Nat.max (Nat.max 0 (height_e p0)) (height_t p1)))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma bind_t_ext : forall f h,(forall u,f u=h u)->bind_t f=bind_t h.
Proof. intros f h E; unfold bind_t; rewrite !E; reflexivity. Qed.
Lemma bind_run_t : forall b,bind_t (run_t b)=b.
Proof. intro b; unfold bind_t,abstract_t,run_t; rewrite names_probe_t; apply recover_t, (proj2_sig (atom_fresh _)). Qed.
Lemma run_bind_t : forall f,Body_t f -> forall u,run_t (bind_t f) u=f u.
Proof. intros f [b E] u; rewrite (bind_t_ext f (run_t b) E),bind_run_t,E; reflexivity. Qed.
Lemma run_fresh_t : forall b x u,x \notin names_bt b -> run_t b u=subst_typ_in_typ u x (run_t b (typ_var_f x)).
Proof. intros; symmetry; apply fill_fresh_t; assumption. Qed.
Lemma open_height_t : forall b x,height_t (run_t b (typ_var_f x))=height_bt b.
Proof. intros; apply height_probe_t. Qed.
Lemma open_names_t : forall b,names_t (run_t b typ_unit)=names_bt b.
Proof. intros; apply names_probe_t. Qed.
Lemma abstract_run_t : forall b x,x \notin names_bt b -> abstract_t x (run_t b (typ_var_f x))=b.
Proof. intros; apply recover_t; assumption. Qed.
Lemma replace_typ_unit : forall u x ,subst_typ_in_typ u x (typ_unit )=typ_unit .
Proof. reflexivity. Qed.
Lemma body_typ_unit : Body_t (fun u=>typ_unit ).
Proof. exists (R.typ_unit ); intro u; reflexivity. Qed.
Lemma replace_typ_top : forall u x ,subst_typ_in_typ u x (typ_top )=typ_top .
Proof. reflexivity. Qed.
Lemma body_typ_top : Body_t (fun u=>typ_top ).
Proof. exists (R.typ_top ); intro u; reflexivity. Qed.
Lemma replace_typ_bot : forall u x ,subst_typ_in_typ u x (typ_bot )=typ_bot .
Proof. reflexivity. Qed.
Lemma body_typ_bot : Body_t (fun u=>typ_bot ).
Proof. exists (R.typ_bot ); intro u; reflexivity. Qed.
Lemma replace_typ_var_b : forall u x p0,subst_typ_in_typ u x (typ_var_b p0)=typ_var_b p0.
Proof. reflexivity. Qed.
Lemma replace_typ_var_f : forall u x p0,subst_typ_in_typ u x (typ_var_f p0)=if eq_var p0 x then u else typ_var_f p0.
Proof. reflexivity. Qed.
Lemma body_typ_var_f : forall p0, Body_t (fun u=>typ_var_f p0).
Proof. intros p0 . exists (R.typ_var_f p0); intro u; reflexivity. Qed.
Lemma replace_typ_arrow : forall u x p0 p1,subst_typ_in_typ u x (typ_arrow p0 p1)=typ_arrow (subst_typ_in_typ u x p0) (subst_typ_in_typ u x p1).
Proof. reflexivity. Qed.
Lemma body_typ_arrow : forall p0 p1, Body_t p0 -> Body_t p1 -> Body_t (fun u=>typ_arrow (p0 u) (p1 u)).
Proof. intros p0 p1 [bp0 Hp0] [bp1 Hp1]. exists (R.typ_arrow bp0 bp1); intro u; rewrite Hp0, Hp1; reflexivity. Qed.
Lemma replace_typ_all : forall u x p0,subst_typ_in_typ u x (typ_all p0)=typ_all (subst_tb u x p0).
Proof. reflexivity. Qed.
Lemma replace_typ_union : forall u x p0 p1,subst_typ_in_typ u x (typ_union p0 p1)=typ_union (subst_typ_in_typ u x p0) (subst_typ_in_typ u x p1).
Proof. reflexivity. Qed.
Lemma body_typ_union : forall p0 p1, Body_t p0 -> Body_t p1 -> Body_t (fun u=>typ_union (p0 u) (p1 u)).
Proof. intros p0 p1 [bp0 Hp0] [bp1 Hp1]. exists (R.typ_union bp0 bp1); intro u; rewrite Hp0, Hp1; reflexivity. Qed.
Lemma replace_typ_intersection : forall u x p0 p1,subst_typ_in_typ u x (typ_intersection p0 p1)=typ_intersection (subst_typ_in_typ u x p0) (subst_typ_in_typ u x p1).
Proof. reflexivity. Qed.
Lemma body_typ_intersection : forall p0 p1, Body_t p0 -> Body_t p1 -> Body_t (fun u=>typ_intersection (p0 u) (p1 u)).
Proof. intros p0 p1 [bp0 Hp0] [bp1 Hp1]. exists (R.typ_intersection bp0 bp1); intro u; rewrite Hp0, Hp1; reflexivity. Qed.
Lemma bind_e_ext : forall f h,(forall u,f u=h u)->bind_e f=bind_e h.
Proof. intros f h E; unfold bind_e; rewrite !E; reflexivity. Qed.
Lemma bind_run_e : forall b,bind_e (run_e b)=b.
Proof. intro b; unfold bind_e,abstract_e,run_e; rewrite names_probe_e; apply recover_e, (proj2_sig (atom_fresh _)). Qed.
Lemma run_bind_e : forall f,Body_e f -> forall u,run_e (bind_e f) u=f u.
Proof. intros f [b E] u; rewrite (bind_e_ext f (run_e b) E),bind_run_e,E; reflexivity. Qed.
Lemma run_fresh_e : forall b x u,x \notin names_be b -> run_e b u=subst_typ_in_exp u x (run_e b (typ_var_f x)).
Proof. intros; symmetry; apply fill_fresh_e; assumption. Qed.
Lemma open_height_e : forall b x,height_e (run_e b (typ_var_f x))=height_be b.
Proof. intros; apply height_probe_e. Qed.
Lemma open_names_e : forall b,names_e (run_e b typ_unit)=names_be b.
Proof. intros; apply names_probe_e. Qed.
Lemma abstract_run_e : forall b x,x \notin names_be b -> abstract_e x (run_e b (typ_var_f x))=b.
Proof. intros; apply recover_e; assumption. Qed.
Lemma replace_exp_unit : forall u x ,subst_typ_in_exp u x (exp_unit )=exp_unit .
Proof. reflexivity. Qed.
Lemma body_exp_unit : Body_e (fun u=>exp_unit ).
Proof. exists (R.exp_unit ); intro u; reflexivity. Qed.
Lemma ee_exp_unit : forall k f ,open_exp_wrt_exp_rec k f (exp_unit )=exp_unit .
Proof. reflexivity. Qed.
Lemma replace_exp_var_b : forall u x p0,subst_typ_in_exp u x (exp_var_b p0)=exp_var_b p0.
Proof. reflexivity. Qed.
Lemma body_exp_var_b : forall p0, Body_e (fun u=>exp_var_b p0).
Proof. intros p0 . exists (R.exp_var_b p0); intro u; reflexivity. Qed.
Lemma ee_exp_var_b : forall k f p0,open_exp_wrt_exp_rec k f (exp_var_b p0)=match lt_eq_lt_dec p0 k with inleft (left _) => exp_var_b p0 | inleft (right _) => f | inright _ => exp_var_b (p0-1) end.
Proof. reflexivity. Qed.
Lemma replace_exp_var_f : forall u x p0,subst_typ_in_exp u x (exp_var_f p0)=exp_var_f p0.
Proof. reflexivity. Qed.
Lemma body_exp_var_f : forall p0, Body_e (fun u=>exp_var_f p0).
Proof. intros p0 . exists (R.exp_var_f p0); intro u; reflexivity. Qed.
Lemma ee_exp_var_f : forall k f p0,open_exp_wrt_exp_rec k f (exp_var_f p0)=exp_var_f p0.
Proof. reflexivity. Qed.
Lemma replace_exp_abs : forall u x p0,subst_typ_in_exp u x (exp_abs p0)=exp_abs (subst_typ_in_exp u x p0).
Proof. reflexivity. Qed.
Lemma body_exp_abs : forall p0, Body_e p0 -> Body_e (fun u=>exp_abs (p0 u)).
Proof. intros p0 [bp0 Hp0]. exists (R.exp_abs bp0); intro u; rewrite Hp0; reflexivity. Qed.
Lemma ee_exp_abs : forall k f p0,open_exp_wrt_exp_rec k f (exp_abs p0)=exp_abs (open_exp_wrt_exp_rec (S k) f p0).
Proof. reflexivity. Qed.
Lemma replace_exp_app : forall u x p0 p1,subst_typ_in_exp u x (exp_app p0 p1)=exp_app (subst_typ_in_exp u x p0) (subst_typ_in_exp u x p1).
Proof. reflexivity. Qed.
Lemma body_exp_app : forall p0 p1, Body_e p0 -> Body_e p1 -> Body_e (fun u=>exp_app (p0 u) (p1 u)).
Proof. intros p0 p1 [bp0 Hp0] [bp1 Hp1]. exists (R.exp_app bp0 bp1); intro u; rewrite Hp0, Hp1; reflexivity. Qed.
Lemma ee_exp_app : forall k f p0 p1,open_exp_wrt_exp_rec k f (exp_app p0 p1)=exp_app (open_exp_wrt_exp_rec k f p0) (open_exp_wrt_exp_rec k f p1).
Proof. reflexivity. Qed.
Lemma replace_exp_tabs : forall u x p0,subst_typ_in_exp u x (exp_tabs p0)=exp_tabs (subst_eb u x p0).
Proof. reflexivity. Qed.
Lemma ee_exp_tabs : forall k f p0,open_exp_wrt_exp_rec k f (exp_tabs p0)=exp_tabs (term_under k f p0).
Proof. reflexivity. Qed.
Lemma replace_exp_tapp : forall u x p0 p1,subst_typ_in_exp u x (exp_tapp p0 p1)=exp_tapp (subst_typ_in_exp u x p0) (subst_typ_in_typ u x p1).
Proof. reflexivity. Qed.
Lemma body_exp_tapp : forall p0 p1, Body_e p0 -> Body_t p1 -> Body_e (fun u=>exp_tapp (p0 u) (p1 u)).
Proof. intros p0 p1 [bp0 Hp0] [bp1 Hp1]. exists (R.exp_tapp bp0 bp1); intro u; rewrite Hp0, Hp1; reflexivity. Qed.
Lemma ee_exp_tapp : forall k f p0 p1,open_exp_wrt_exp_rec k f (exp_tapp p0 p1)=exp_tapp (open_exp_wrt_exp_rec k f p0) p1.
Proof. reflexivity. Qed.
Lemma replace_exp_anno : forall u x p0 p1,subst_typ_in_exp u x (exp_anno p0 p1)=exp_anno (subst_typ_in_exp u x p0) (subst_typ_in_typ u x p1).
Proof. reflexivity. Qed.
Lemma body_exp_anno : forall p0 p1, Body_e p0 -> Body_t p1 -> Body_e (fun u=>exp_anno (p0 u) (p1 u)).
Proof. intros p0 p1 [bp0 Hp0] [bp1 Hp1]. exists (R.exp_anno bp0 bp1); intro u; rewrite Hp0, Hp1; reflexivity. Qed.
Lemma ee_exp_anno : forall k f p0 p1,open_exp_wrt_exp_rec k f (exp_anno p0 p1)=exp_anno (open_exp_wrt_exp_rec k f p0) p1.
Proof. reflexivity. Qed.
Fixpoint scoped_t (k:nat) (e:R.typ) : Prop := match e with
  | R.typ_unit  => True
  | R.typ_top  => True
  | R.typ_bot  => True
  | R.typ_var_b i => i < k
  | R.typ_var_f x => True
  | R.typ_arrow a b => scoped_t k a /\ scoped_t k b
  | R.typ_all a => scoped_t (S k) a
  | R.typ_union a b => scoped_t k a /\ scoped_t k b
  | R.typ_intersection a b => scoped_t k a /\ scoped_t k b
  end.
Definition scoped_bt := scoped_t.
Lemma scoped_view_t : forall k e, scoped_t k e = match view_typ e with
  | s_typ_unit  => True
  | s_typ_top  => True
  | s_typ_bot  => True
  | s_typ_var_b i => i < k
  | s_typ_var_f x => True
  | s_typ_arrow a b => scoped_t k a /\ scoped_t k b
  | s_typ_all a => scoped_bt (S k) a
  | s_typ_union a b => scoped_t k a /\ scoped_t k b
  | s_typ_intersection a b => scoped_t k a /\ scoped_t k b
  end.
Proof. intros k []; reflexivity. Qed.
Fixpoint scoped_e (k:nat) (e:R.exp) : Prop := match e with
  | R.exp_unit  => True
  | R.exp_var_b i => True
  | R.exp_var_f x => True
  | R.exp_abs e => scoped_e k e
  | R.exp_app e f => scoped_e k e /\ scoped_e k f
  | R.exp_tabs e => scoped_e (S k) e
  | R.exp_tapp e a => scoped_e k e /\ scoped_t k a
  | R.exp_anno e a => scoped_e k e /\ scoped_t k a
  end.
Definition scoped_be := scoped_e.
Lemma scoped_view_e : forall k e, scoped_e k e = match view_exp e with
  | s_exp_unit  => True
  | s_exp_var_b i => True
  | s_exp_var_f x => True
  | s_exp_abs e => scoped_e k e
  | s_exp_app e f => scoped_e k e /\ scoped_e k f
  | s_exp_tabs e => scoped_be (S k) e
  | s_exp_tapp e a => scoped_e k e /\ scoped_t k a
  | s_exp_anno e a => scoped_e k e /\ scoped_t k a
  end.
Proof. intros k []; reflexivity. Qed.
Lemma scoped_t_mono : forall t i k, i<=k -> scoped_t i t -> scoped_t k t.
Proof. induction t; intros j k L C; cbn in *; try lia; try tauto; intuition eauto with arith. Qed.
Lemma scoped_e_mono : forall e i k, i<=k -> scoped_e i e -> scoped_e k e.
Proof. induction e; intros j k L C; cbn in *; try tauto; intuition eauto using scoped_t_mono with arith. Qed.
Lemma scoped_open_t : forall t k u, scoped_t k t -> R.open_typ_wrt_typ_rec k u t=t.
Proof. induction t; intros k u S0; cbn in *; cmp; try lia; try reflexivity; f_equal; intuition. Qed.
Lemma scoped_open_e : forall e k u, scoped_e k e -> R.open_exp_wrt_typ_rec k u e=e.
Proof. induction e; intros k u S0; cbn in *; try reflexivity; f_equal; intuition eauto using scoped_open_t. Qed.
Lemma probe_subst_t : forall t k z x u, z<>x -> scoped_t 0 u ->
 R.open_typ_wrt_typ_rec k (typ_var_f z) (R.subst_typ_in_typ u x t)=
 R.subst_typ_in_typ u x (R.open_typ_wrt_typ_rec k (typ_var_f z) t).
Proof. induction t; intros k z x u N S0; cbn in *; cmp; cbn;
 repeat match goal with |- context [if ?d then _ else _] => destruct d; cbn end;
 try solve [reflexivity|congruence|apply scoped_open_t; eapply scoped_t_mono; [|exact S0]; lia];
 f_equal; auto. Qed.
Lemma probe_subst_e : forall e k z y u, z<>y -> scoped_t 0 u ->
 R.open_exp_wrt_typ_rec k (typ_var_f z) (R.subst_typ_in_exp u y e)=
 R.subst_typ_in_exp u y (R.open_exp_wrt_typ_rec k (typ_var_f z) e).
Proof. induction e; intros; cbn; try reflexivity; f_equal; eauto using probe_subst_t. Qed.
Lemma probe_term : forall e i k u f, scoped_e 0 f ->
 R.open_exp_wrt_typ_rec k u (R.open_exp_wrt_exp_rec i f e)=
 R.open_exp_wrt_exp_rec i f (R.open_exp_wrt_typ_rec k u e).
Proof. induction e; intros i k u f C; cbn; cmp; cbn;
 try solve [reflexivity|apply scoped_open_e; eapply scoped_e_mono; [|exact C]; lia];
 f_equal; eauto. Qed.
Lemma run_subst_tb : forall u x b z, z<>x -> scoped_t 0 u -> run_t (subst_tb u x b) (typ_var_f z) = subst_typ_in_typ u x (run_t b (typ_var_f z)).
Proof. intros; apply probe_subst_t; assumption. Qed.
Lemma run_subst_eb : forall u x b z, z<>x -> scoped_t 0 u -> run_e (subst_eb u x b) (typ_var_f z) = subst_typ_in_exp u x (run_e b (typ_var_f z)).
Proof. intros; apply probe_subst_e; assumption. Qed.
Lemma run_term_under : forall i f b u, scoped_e 0 f -> run_e (term_under i f b) u = open_exp_wrt_exp_rec i f (run_e b u).
Proof. intros; apply probe_term; assumption. Qed.
Lemma scoped_probe_t : forall t i k, i<=k ->
 scoped_t (S k) t <-> scoped_t k (R.open_typ_wrt_typ_rec i typ_unit t).
Proof. induction t; intros i k C; cbn; cmp; cbn; try lia; try tauto;
 repeat match goal with IH:forall i k, _ -> _ <-> _ |- _ =>
   progress rewrite <- IH by lia end; tauto. Qed.
Lemma scoped_probe_e : forall e i k, i<=k ->
 scoped_e (S k) e <-> scoped_e k (R.open_exp_wrt_typ_rec i typ_unit e).
Proof. induction e; intros i k C; cbn; try tauto;
 repeat rewrite <- scoped_probe_t by lia;
 repeat match goal with IH:forall i k, _ -> _ <-> _ |- _ =>
   progress rewrite <- IH by lia end; tauto. Qed.
Lemma scoped_bt_probe : forall k b, scoped_bt (S k) b <-> scoped_t k (run_t b typ_unit).
Proof. intros; apply scoped_probe_t; lia. Qed.
Lemma scoped_be_probe : forall k b, scoped_be (S k) b <-> scoped_e k (run_e b typ_unit).
Proof. intros; apply scoped_probe_e; lia. Qed.
Lemma constant_open_t : forall t k z u, z \notin names_t t ->
  R.open_typ_wrt_typ_rec k u (close_t k z t) = t.
Proof.
  induction t; intros k z u F; try reflexivity.
  { cbn [close_t]. destruct (le_dec k n); cbn [R.open_typ_wrt_typ_rec];
    destruct (lt_eq_lt_dec _ k) as [[?|?]|?]; try lia; f_equal; lia. }
  { cbn in *. destruct (Atom.eq_dec z X); [subst; exfalso; fsetdec|reflexivity]. }
  all: cbn in *; f_equal;
    match goal with IH:forall k z u, _ -> _ = ?t |- _ = ?t => apply IH end; fsetdec.
Qed.
Lemma constant_open_e : forall e k z u, z \notin names_e e ->
  R.open_exp_wrt_typ_rec k u (close_e k z e) = e.
Proof.
  induction e; intros k z u F; cbn in *; try reflexivity; f_equal;
    first [apply constant_open_t | match goal with IH:forall k z u, _ -> _ = ?e |- _ = ?e => apply IH end]; fsetdec.
Qed.
Lemma body_const_t : forall t, Body_t (fun _ => t).
Proof. intro t; destruct (atom_fresh (names_t t)) as [z F].
  exists (abstract_t z t); intro u; symmetry; apply constant_open_t, F. Qed.
Lemma body_const_e : forall e, Body_e (fun _ => e).
Proof. intro e; destruct (atom_fresh (names_e e)) as [z F].
  exists (abstract_e z e); intro u; symmetry; apply constant_open_e, F. Qed.
Lemma body_t_id : Body_t (fun t=>t).
Proof. exists (R.typ_var_b 0); reflexivity. Qed.
Lemma uniform_t : forall f,Body_t f -> (forall u,f u=u) \/ (forall u v,tag_typ (view_typ (f u))=tag_typ (view_typ (f v))).
Proof. intros f [b E]; destruct b; try solve [right; intros; rewrite !E; reflexivity]. destruct (lt_eq_lt_dec n 0) as [[?|?]|?]; try lia; [left|right]; intros; rewrite !E; unfold run_t; cbn [R.open_typ_wrt_typ_rec]; cmp; try lia; reflexivity. Qed.
Lemma uniform_e : forall f,Body_e f -> forall u v,tag_exp (view_exp (f u))=tag_exp (view_exp (f v)).
Proof. intros f [b H]; destruct b; intros; rewrite !H; reflexivity. Qed.
Lemma annotated_apply : forall e a u,run_e (annotated_body e a) u=exp_anno (run_e e u) (run_t a u).
Proof.
  intros e a u. unfold annotated_body.
  apply (run_bind_e (fun v => exp_anno (run_e e v) (run_t a v))).
  apply (body_exp_anno (run_e e) (run_t a)); [exists e | exists a]; reflexivity.
Qed.
End Syntax.
Definition ftvar_in_typ := names_t.
Definition open_typ_wrt_typ := run_t.
Definition open_exp_wrt_typ := run_e.
Definition open_exp_wrt_exp e u := open_exp_wrt_exp_rec 0 u e.
