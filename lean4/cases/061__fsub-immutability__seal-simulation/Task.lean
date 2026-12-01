namespace FsubImmutability
inductive Mutability where
  | mut_readonly : Mutability

inductive typ where
  | typ_top : typ
  | typ_bvar : Nat  →  typ
  | typ_fvar : Nat  →  typ
  | typ_arrow : typ  →  typ  →  typ
  | typ_all : typ  →  typ  →  typ
  | typ_box : typ  →  typ
  | typ_mut : Mutability  →  typ  →  typ
  | typ_int : typ  →  typ  →  typ
  | typ_record : Nat  →  typ  →  typ

mutual
inductive exp where
  | exp_bvar : Nat  →  exp
  | exp_fvar : Nat  →  exp
  | exp_abs : typ  →  exp  →  exp
  | exp_app : exp  →  exp  →  exp
  | exp_tabs : typ  →  exp  →  exp
  | exp_tapp : exp  →  typ  →  exp
  | exp_let : exp  →  exp  →  exp
  | exp_box : exp  →  exp
  | exp_unbox : exp  →  exp
  | exp_set_box : exp  →  exp  →  exp
  | exp_ref : Nat  →  exp
  | exp_seal : exp  →  exp
  | exp_record : rec_comp  →  exp
  | exp_record_read : exp  →  Nat  →  exp
  | exp_record_write : exp  →  Nat  →  exp  →  exp

inductive rec_comp where
  | rec_empty : rec_comp
  | rec_exp : Nat  →  exp  →  rec_comp  →  rec_comp
  | rec_ref : Nat  →  Nat  →  rec_comp  →  rec_comp
end

open Mutability typ exp rec_comp

def open_tt_rec (K : Nat) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => if K == J then U else (typ_bvar J)
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (open_tt_rec K U T1) (open_tt_rec K U T2)
  | typ_all T1 T2 => typ_all (open_tt_rec K U T1) (open_tt_rec (Nat.succ K) U T2)
  | typ_box T => typ_box (open_tt_rec K U T)
  | typ_mut M T => typ_mut M (open_tt_rec K U T)
  | typ_int T1 T2 => typ_int (open_tt_rec K U T1) (open_tt_rec K U T2)
  | typ_record a T1 => typ_record a (open_tt_rec K U T1)
mutual
def open_te_rec (K : Nat) (U : typ) (e : exp) : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs  (open_tt_rec K U V)  (open_te_rec K U e1)
  | exp_app e1 e2 => exp_app  (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_tabs V e1 => exp_tabs (open_tt_rec K U V)  (open_te_rec (Nat.succ K) U e1)
  | exp_tapp e1 V => exp_tapp (open_te_rec K U e1) (open_tt_rec K U V)
  | exp_let e1 e2 => exp_let (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_box e => exp_box (open_te_rec K U e)
  | exp_unbox e => exp_unbox (open_te_rec K U e)
  | exp_set_box b e => exp_set_box (open_te_rec K U b) (open_te_rec K U e)
  | exp_ref l => exp_ref l
  | exp_seal e => exp_seal (open_te_rec K U e)
  | exp_record r => exp_record (open_te_record_rec K U r)
  | exp_record_read e a => exp_record_read (open_te_rec K U e) a
  | exp_record_write e1 a e2 => exp_record_write (open_te_rec K U e1) a (open_te_rec K U e2)
def open_te_record_rec (K : Nat) (U : typ) (r : rec_comp) : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (open_te_rec K U e) (open_te_record_rec K U r)
  | rec_ref a l r => rec_ref a l (open_te_record_rec K U r)
end
mutual
def open_ee_rec (k : Nat) (f : exp) (e : exp) : exp :=
  match e with
  | exp_bvar i => if k == i then f else (exp_bvar i)
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs V (open_ee_rec (Nat.succ k) f e1)
  | exp_app e1 e2 => exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_tabs V e1 => exp_tabs V (open_ee_rec k f e1)
  | exp_tapp e1 V => exp_tapp (open_ee_rec k f e1) V
  | exp_let e1 e2 => exp_let (open_ee_rec k f e1) (open_ee_rec (Nat.succ k) f e2)
  | exp_box e => exp_box (open_ee_rec k f e)
  | exp_unbox e => exp_unbox (open_ee_rec k f  e)
  | exp_set_box b e => exp_set_box (open_ee_rec k f b) (open_ee_rec k f e)
  | exp_ref l => exp_ref l
  | exp_seal e => exp_seal (open_ee_rec k f e)
  | exp_record r => exp_record (open_ee_record_rec k f r)
  | exp_record_read e a => exp_record_read (open_ee_rec k f e) a
  | exp_record_write e1 a e2 => exp_record_write (open_ee_rec k f e1) a (open_ee_rec k f e2)
def open_ee_record_rec (k : Nat) (f : exp) (r : rec_comp) : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (open_ee_rec k f e) (open_ee_record_rec k f r)
  | rec_ref a l r => rec_ref a l (open_ee_record_rec k f r)
end

def open_tt (t u : typ) := open_tt_rec 0 u t
def open_te (e : exp) (t : typ) := open_te_rec 0 t e
def open_ee (e f : exp) := open_ee_rec 0 f e
inductive lcTyp : typ  →  Prop where
  | type_top : lcTyp typ_top
  | type_var : lcTyp (typ_fvar X)
  | type_arrow : lcTyp T1  →  lcTyp T2  →  lcTyp (typ_arrow T1 T2)
  | type_all : lcTyp T1  →  (∀ X : Nat, X ∉ (L : List Nat)  →  lcTyp (open_tt T2 (typ_fvar X)))  →  lcTyp (typ_all T1 T2)
  | type_box : lcTyp T  →  lcTyp (typ_box T)
  | type_readonly : lcTyp T  →  lcTyp (typ_mut mut_readonly T)
  | type_intersect : lcTyp T1  →  lcTyp T2  →  lcTyp (typ_int T1 T2)
  | type_record : lcTyp T1  →  lcTyp (typ_record a T1)
mutual
inductive expr : exp  →  Prop where
  | expr_var : expr (exp_fvar x)
  | expr_abs : lcTyp T  →  (∀ x : Nat, x ∉ (L : List Nat)  →  expr (open_ee e1 (exp_fvar x)))  →  expr (exp_abs T e1)
  | expr_app : expr e1  →  expr e2  →  expr (exp_app e1 e2)
  | expr_tabs : lcTyp T  →  (∀ X : Nat, X ∉ (L : List Nat)  →  expr (open_te e1 (typ_fvar X)))  →  expr (exp_tabs T e1)
  | expr_tapp : expr e1  →  lcTyp V  →  expr (exp_tapp e1 V)
  | expr_let : expr e1  →  (∀ x : Nat, x ∉ (L : List Nat)  →  expr (open_ee e2 (exp_fvar x)))  →  expr (exp_let e1 e2)
  | expr_box : expr e  →  expr (exp_box e)
  | expr_unbox : expr e  →  expr (exp_unbox e)
  | expr_set_box : expr e1  →  expr e2  →  expr (exp_set_box e1 e2)
  | expr_ref : expr (exp_ref l)
  | expr_seal : expr e  →  expr (exp_seal e)
  | expr_record : record_comp r  →  expr (exp_record r)
  | expr_record_read : expr e  →  expr (exp_record_read e a)
  | expr_record_write : expr e1  →  expr e2  →  expr (exp_record_write e1 a e2)
inductive record_comp : rec_comp  →  Prop where
  | record_comp_empty : record_comp (rec_empty)
  | record_comp_exp : expr e  →  record_comp r  →  record_comp (rec_exp a e r)
  | record_comp_ref : record_comp r  →  record_comp (rec_ref a e r)
end
def body_e (e : exp) := ∃ L : List Nat, ∀ x ∉ L, expr (open_ee e (exp_fvar x))
inductive binding where
  | bind_sub : typ  →  binding
  | bind_typ : typ  →  binding
inductive signature where
  | bind_sig : typ  →  signature
open binding signature
abbrev env := List (Nat × binding)
abbrev sig := List (Nat × signature)
def binds (x : Nat) (a : α) (e : List (Nat × α)) := (x,a) ∈ e
def dom (e : List (Nat × α)) := e.map Prod.fst
inductive wf_typ : env  →  typ  →  Prop where
  | wf_typ_top : wf_typ E typ_top
  | wf_typ_var : binds X (bind_sub U) E  →  wf_typ E (typ_fvar X)
  | wf_typ_arrow : wf_typ E T1  →  wf_typ E T2  →  wf_typ E (typ_arrow T1 T2)
  | wf_typ_all : wf_typ E T1  →  (∀ X : Nat, X ∉ (L : List Nat)  →  wf_typ ((X,bind_sub T1) :: E) (open_tt T2 (typ_fvar X)))  →  wf_typ E (typ_all T1 T2)
  | wf_typ_box : wf_typ E T  →  wf_typ E (typ_box T)
  | wf_typ_readonly : wf_typ E T  →  wf_typ E (typ_mut mut_readonly T)
  | wf_typ_intersect : wf_typ E T1  →  wf_typ E T2  →  wf_typ E (typ_int T1 T2)
  | wf_typ_record : wf_typ E T1  →  wf_typ E (typ_record a T1)
inductive wf_env : env  →  Prop where
  | wf_env_empty : wf_env []
  | wf_env_sub : wf_env E  →  wf_typ E T  →  X ∉ dom E  →  wf_env ((X,bind_sub T) :: E)
  | wf_env_typ : wf_env E  →  wf_typ E T  →  x ∉ dom E  →  wf_env ((x,bind_typ T) :: E)
inductive wf_sig : env  →  sig  →  Prop where
  | wf_sig_empty : wf_env E  →  wf_sig E []
  | wf_sig_typ : wf_sig E R  →  wf_typ E T  →  l ∉ dom R  →  wf_sig E ((l,bind_sig T) :: R)
def merge_mutability (t : typ) (m : Mutability) : typ :=
  match t with
  | typ_bvar j => typ_mut m (typ_bvar j)
  | typ_fvar x => typ_mut m (typ_fvar x)
  | typ_box a => typ_mut m (typ_box a)
  | typ_record a u => typ_mut m (typ_record a u)
  | typ_int a b => typ_int (merge_mutability a m) (merge_mutability b m)
  | typ_top => typ_top
  | typ_arrow a b => typ_arrow a b
  | typ_all a b => typ_all a b
  | typ_mut k a => typ_mut k a

def normal_form_typing : typ → typ
  | typ_top => typ_top
  | typ_bvar j => typ_bvar j
  | typ_fvar x => typ_fvar x
  | typ_arrow a b => typ_arrow (normal_form_typing a) (normal_form_typing b)
  | typ_all a b => typ_all (normal_form_typing a) (normal_form_typing b)
  | typ_box a => typ_box (normal_form_typing a)
  | typ_int a b => typ_int (normal_form_typing a) (normal_form_typing b)
  | typ_mut m a => merge_mutability (normal_form_typing a) m
  | typ_record k a => typ_record k (normal_form_typing a)
inductive sub : env  →  typ  →  typ  →  Prop where
  | sub_top : wf_env E  →  wf_typ E S  →  sub E S typ_top
  | sub_refl_tvar : wf_env E  →  wf_typ E (typ_fvar X)  →  sub E (typ_fvar X) (typ_fvar X)
  | sub_trans_tvar : binds X (bind_sub U) E  →  sub E U T  →  sub E (typ_fvar X) T
  | sub_arrow : sub E T1 S1  →  sub E S2 T2  →  sub E (typ_arrow S1 S2) (typ_arrow T1 T2)
  | sub_all : sub E T1 S1  →  (∀ X : Nat, X ∉ (L : List Nat)  →  sub ((X,bind_sub T1) :: E) (open_tt S2 (typ_fvar X)) (open_tt T2 (typ_fvar X)))  →  sub E (typ_all S1 S2) (typ_all T1 T2)
  | sub_box : sub E T1 T2  →  sub E T2 T1  →  sub E (typ_box T1) (typ_box T2)
  | sub_readonly : sub E T1 T2  →  sub E (typ_mut mut_readonly T1) (typ_mut mut_readonly T2)
  | sub_readonly_mutable : sub E T1 T2  →  sub E T1 (typ_mut mut_readonly T2)
  | sub_trans : sub E T1 T2  →  sub E T2 T3  →  sub E T1 T3
  | sub_inter_left : wf_env E  →  wf_typ E T1  →  wf_typ E T2  →  sub E (typ_int T1 T2) T1
  | sub_inter_right : wf_env E  →  wf_typ E T1  →  wf_typ E T2  →  sub E (typ_int T1 T2) T2
  | sub_inter : sub E T1 T2  →  sub E T1 T3  →  sub E T1 (typ_int T2 T3)
  | sub_record : sub E T1 T2  →  sub E T2 T1  →  sub E (typ_record a T1) (typ_record a T2)
  | sub_readonly_record : sub E T1 T2  →  sub E (typ_mut mut_readonly (typ_record a T1)) (typ_mut mut_readonly (typ_record a T2))
  | sub_denormalize : wf_typ E T1  →  wf_typ E T2  →  sub E (normal_form_typing T1) (normal_form_typing T2)  →  sub E T1 T2
def record_dom : rec_comp → List Nat
  | rec_empty => []
  | rec_exp a _ r | rec_ref a _ r => a :: record_dom r
mutual
inductive typing : env  →  sig  →  exp  →  typ  →  Prop where
  | typing_var : wf_env E  →  wf_sig E R  →  binds x (bind_typ T) E  →  typing E R (exp_fvar x) T
  | typing_abs : wf_sig E R  →  (∀ x : Nat, x ∉ (L : List Nat)  →  typing ((x,bind_typ V) :: E) R (open_ee e1 (exp_fvar x)) T1)  →  typing E R (exp_abs V e1) (typ_arrow V T1)
  | typing_app : wf_sig E R  →  typing E R e1 (typ_arrow T1 T2)  →  typing E R e2 T1  →  typing E R (exp_app e1 e2) T2
  | typing_tabs : wf_sig E R  →  (∀ X : Nat, X ∉ (L : List Nat)  →  typing ((X,bind_sub V) :: E) R (open_te e1 (typ_fvar X)) (open_tt T1 (typ_fvar X)))  →  typing E R (exp_tabs V e1) (typ_all V T1)
  | typing_tapp : wf_sig E R  →  typing E R e1 (typ_all T1 T2)  →  sub E T T1  →  typing E R (exp_tapp e1 T) (open_tt T2 T)
  | typing_sub : wf_sig E R  →  typing E R e S  →  sub E S T  →  typing E R e T
  | typing_let : wf_sig E R  →  typing E R e1 T1  →  (∀ x : Nat, x ∉ (L : List Nat)  →  typing ((x,bind_typ T1) :: E) R (open_ee e2 (exp_fvar x)) T2)  →  typing E R (exp_let e1 e2) T2
  | typing_box : wf_sig E R  →  typing E R e T  →  typing E R (exp_box e) (typ_box T)
  | typing_unbox : wf_sig E R  →  typing E R e (typ_box T)  →  typing E R (exp_unbox e) T
  | typing_set_box : wf_sig E R  →  typing E R e1 (typ_box T)  →  typing E R e2 T  →  typing E R (exp_set_box e1 e2) T
  | typing_ref : wf_env E  →  wf_sig E R  →  binds l (bind_sig T) R  →  typing E R (exp_ref l) (typ_box T)
  | typing_seal : typing E R e T  →  typing E R (exp_seal e) (typ_mut mut_readonly T)
  | typing_unbox_readonly : typing E R e (typ_mut mut_readonly (typ_box T))  →  typing E R (exp_unbox e) (typ_mut mut_readonly T)
  | typing_record : typing_record_comp E R r T  →  typing E R (exp_record r) T
  | typing_record_read : typing E R e (typ_record a T)  →  typing E R (exp_record_read e a) T
  | typing_record_read_readonly : typing E R e (typ_mut mut_readonly (typ_record a T))  →  typing E R (exp_record_read e a) (typ_mut mut_readonly T)
  | typing_record_write : typing E R e1 (typ_record a T)  →  typing E R e2 T  →  typing E R (exp_record_write e1 a e2) T
inductive typing_record_comp : env  →  sig  →  rec_comp  →  typ  →  Prop where
  | typing_record_empty : wf_env E  →  wf_sig E R  →  typing_record_comp E R rec_empty typ_top
  | typing_record_exp : a ∉ record_dom r  →  typing_record_comp E R r Tr  →  typing E R e T  →  typing_record_comp E R (rec_exp a e r) (typ_int (typ_record a T) Tr)
  | typing_record_ref : a ∉ record_dom r  →  typing_record_comp E R r Tr  →  binds l (bind_sig T) R  →  typing_record_comp E R (rec_ref a l r) (typ_int (typ_record a T) Tr)
end
mutual
inductive value : exp  →  Prop where
  | value_abs : expr (exp_abs T e1)  →  value (exp_abs T e1)
  | value_tabs : expr (exp_tabs T e1)  →  value (exp_tabs T e1)
  | value_ref : value (exp_ref l)
  | value_sealed_ref : value (exp_seal (exp_ref l))
  | value_record : value_record_comp r  →  value (exp_record r)
  | value_sealed_record : value_record_comp r  →  value (exp_seal (exp_record r))
inductive value_record_comp : rec_comp  →  Prop where
  | value_rec_empty : value_record_comp rec_empty
  | value_rec_ref : value_record_comp r  →  value_record_comp (rec_ref a l r)
end
-- Finite map in increasing address order. A node skips n absent addresses;
-- its tail starts immediately after its key. Each finite map has one encoding.
inductive store where
  | empty
  | cell : Nat → exp → store → store

def lookup (k : Nat) : store → Option exp
  | .empty => none
  | .cell n v rest =>
      if k < n then none else if k = n then some v else lookup (k - n - 1) rest

def mapsTo (k : Nat) (v : exp) (s : store) := lookup k s = some v
def put (k : Nat) (v : exp) : store → store
  | .empty => .cell k v .empty
  | .cell n w rest =>
      if k < n then .cell k v (.cell (n - k - 1) w rest)
      else if k = n then .cell n v rest
      else .cell n w (put (k - n - 1) v rest)

def well_formed_store (s : store) := ∀ l v, mapsTo l v s → value v
def addressKeys (start : Nat) : store → List Nat
  | .empty => []
  | .cell n _ rest => (start + n) :: addressKeys (start + n + 1) rest
def fresh_label_for_store (s : store) := (addressKeys 0 s).foldr Nat.max 0 + 1
def typing_store (E : env) (R : sig) (s : store) := ∀ l,
  (∀ T, binds l (bind_sig T) R → ∃ v, mapsTo l v s ∧ typing E R v T ∧ value v) ∧
  (∀ v, mapsTo l v s → ∃ T, value v ∧ typing E R v T ∧ binds l (bind_sig T) R)
def record_lookup_ref (a : Nat) : rec_comp → Option Nat
  | rec_ref b l r => if a = b then some l else record_lookup_ref a r
  | rec_empty => none
  | rec_exp _ _ _ => none

mutual
inductive red : exp  →  store  →  exp  →  store  →  Prop where
  | red_app_1 : expr e2  →  red e1 s1 e1' s1'  →  red (exp_app e1 e2) s1 (exp_app e1' e2) s1'
  | red_app_2 : value e1  →  red e2 s2 e2' s2'  →  red (exp_app e1 e2) s2 (exp_app e1 e2') s2'
  | red_tapp : lcTyp V  →  red e1 s1 e1' s1'  →  red (exp_tapp e1 V) s1 (exp_tapp e1' V) s1'
  | red_abs : well_formed_store s1  →  expr (exp_abs T e1)  →  value v2  →  red (exp_app (exp_abs T e1) v2) s1 (open_ee e1 v2) s1
  | red_tabs : well_formed_store s1  →  expr (exp_tabs T1 e1)  →  lcTyp T2  →  red (exp_tapp (exp_tabs T1 e1) T2) s1 (open_te e1 T2) s1
  | red_let_1 : red e1 s1 e1' s1'  →  body_e e2  →  red (exp_let e1 e2) s1 (exp_let e1' e2) s1'
  | red_let : well_formed_store s2  →  value v1  →  body_e e2  →  red (exp_let v1 e2) s2 (open_ee e2 v1) s2
  | red_box_1 : red e1 s1 e1' s1'  →  red (exp_box e1) s1 (exp_box e1') s1'
  | red_box_ref : well_formed_store s1  →  value v1  →  l = fresh_label_for_store s1  →  red (exp_box v1) s1 (exp_ref l) (put l v1 s1)
  | red_unbox_1 : red e1 s1 e1' s1'  →  red (exp_unbox e1) s1 (exp_unbox e1') s1'
  | red_unbox_ref : well_formed_store s1  →  value v1  →  mapsTo l v1 s1  →  red (exp_unbox (exp_ref l)) s1 v1 s1
  | red_unbox_sealed_ref : well_formed_store s1  →  value v1  →  mapsTo l v1 s1  →  red (exp_unbox (exp_seal (exp_ref l))) s1 (exp_seal v1) s1
  | red_set_box_1 : expr e2  →  red e1 s1 e1' s1'  →  red (exp_set_box e1 e2) s1 (exp_set_box e1' e2) s1'
  | red_set_box_2 : value v1  →  red e2 s2 e2' s2'  →  red (exp_set_box v1 e2) s2 (exp_set_box v1 e2') s2'
  | red_set_box_ref : well_formed_store s1  →  value v1  →  value v2  →  mapsTo l v1 s1  →  red (exp_set_box (exp_ref l) v2) s1 v1 (put l v2 s1)
  | red_seal_1 : red e1 s1 e1' s1'  →  red (exp_seal e1) s1 (exp_seal e1') s1'
  | red_seal_abs : well_formed_store s1  →  expr (exp_abs T e1)  →  red (exp_seal (exp_abs T e1)) s1 (exp_abs T e1) s1
  | red_seal_tabs : well_formed_store s1  →  expr (exp_tabs T e1)  →  red (exp_seal (exp_tabs T e1)) s1 (exp_tabs T e1) s1
  | red_seal_sealed_ref : well_formed_store s1  →  red (exp_seal (exp_seal (exp_ref l))) s1 (exp_seal (exp_ref l)) s1
  | red_seal_sealed_record : well_formed_store s1  →  value_record_comp r  →  red (exp_seal (exp_seal (exp_record r))) s1 (exp_seal (exp_record r)) s1
  | red_record : red_record_comp r1 s1 r1' s1'  →  red (exp_record r1) s1 (exp_record r1') s1'
  | red_record_read_1 : red e1 s1 e1' s1'  →  red (exp_record_read e1 a) s1 (exp_record_read e1' a) s1'
  | red_record_read_ref : well_formed_store s1  →  value_record_comp r  →  record_lookup_ref a r = some l  →  value v1  →  mapsTo l v1 s1  →  red (exp_record_read (exp_record r) a) s1 v1 s1
  | red_sealed_record_read_ref : well_formed_store s1  →  value_record_comp r  →  record_lookup_ref a r = some l  →  value v1  →  mapsTo l v1 s1  →  red (exp_record_read (exp_seal (exp_record r)) a) s1 (exp_seal v1) s1
  | red_record_write_1 : expr e2  →  red e1 s1 e1' s1'  →  red (exp_record_write e1 a e2) s1 (exp_record_write e1' a e2) s1'
  | red_record_write_2 : value v1  →  red e2 s2 e2' s2'  →  red (exp_record_write v1 a e2) s2 (exp_record_write v1 a e2') s2'
  | red_record_write_ref : well_formed_store s1  →  value_record_comp r  →  record_lookup_ref a r = some l  →  value v1  →  value v2  →  mapsTo l v1 s1  →  red (exp_record_write (exp_record r) a v2) s1 v1 (put l v2 s1)
inductive red_record_comp : rec_comp  →  store  →  rec_comp  →  store  →  Prop where
  | red_record_exp_1 : record_comp r1  →  red e1 s1 e1' s1'  →  red_record_comp (rec_exp a e1 r1) s1 (rec_exp a e1' r1) s1'
  | red_record_exp_2 : well_formed_store s1  →  record_comp r1  →  value v  →  l = fresh_label_for_store s1  →  red_record_comp (rec_exp a v r1) s1 (rec_ref a l r1) (put l v s1)
  | red_record_ref : red_record_comp r1 s1 r1' s1'  →  red_record_comp (rec_ref a l r1) s1 (rec_ref a l r1') s1'
end

inductive redm : exp → store → exp → store → Prop where
  | redm_eq : e = e' → s = s' → redm e s e' s'
  | redm_step : red e s e'' s'' → redm e'' s'' e' s' → redm e s e' s'
mutual
inductive sealcomp : exp → exp → Prop where
  | sealcomp_fvar : sealcomp (exp_fvar x) (exp_fvar x)
  | sealcomp_bvar : sealcomp (exp_bvar n) (exp_bvar n)
  | sealcomp_abs : sealcomp e1 e2 → sealcomp (exp_abs T e1) (exp_abs T e2)
  | sealcomp_app : sealcomp e1 f1 → sealcomp e2 f2 → sealcomp (exp_app e1 e2) (exp_app f1 f2)
  | sealcomp_tabs : sealcomp e1 e2 → sealcomp (exp_tabs T e1) (exp_tabs T e2)
  | sealcomp_tapp : sealcomp e1 e2 → sealcomp (exp_tapp e1 T) (exp_tapp e2 T)
  | sealcomp_let : sealcomp e1 f1 → sealcomp e2 f2 → sealcomp (exp_let e1 e2) (exp_let f1 f2)
  | sealcomp_box : sealcomp e1 e2 → sealcomp (exp_box e1) (exp_box e2)
  | sealcomp_unbox : sealcomp e1 e2 → sealcomp (exp_unbox e1) (exp_unbox e2)
  | sealcomp_set_box : sealcomp e1 f1 → sealcomp e2 f2 → sealcomp (exp_set_box e1 e2) (exp_set_box f1 f2)
  | sealcomp_ref : sealcomp (exp_ref l) (exp_ref l)
  | sealcomp_seal : sealcomp e1 e2 → sealcomp (exp_seal e1) (exp_seal e2)
  | sealcomp_record : sealcomp_rec_comp r1 r2 → sealcomp (exp_record r1) (exp_record r2)
  | sealcomp_record_read : sealcomp e1 e2 → sealcomp (exp_record_read e1 x) (exp_record_read e2 x)
  | sealcomp_record_write : sealcomp e1 f1 → sealcomp e2 f2 → sealcomp (exp_record_write e1 x e2) (exp_record_write f1 x f2)
  | sealcomp_multiple_seal : sealcomp e1 e2 → sealcomp e1 (exp_seal e2)
inductive sealcomp_rec_comp : rec_comp → rec_comp → Prop where
  | sealcomp_rec_empty : sealcomp_rec_comp (rec_empty) (rec_empty)
  | sealcomp_rec_exp : sealcomp_rec_comp r1 r2 → sealcomp e1 e2 → sealcomp_rec_comp (rec_exp a e1 r1) (rec_exp a e2 r2)
  | sealcomp_rec_ref : sealcomp_rec_comp r1 r2 → sealcomp_rec_comp (rec_ref a l r1) (rec_ref a l r2)
end

def sealcomp_store (s₁ s₂ : store) :=
  (∀ l v, mapsTo l v s₁ → ∃ v', mapsTo l v' s₂ ∧ sealcomp v v') ∧
  (∀ l v', mapsTo l v' s₂ → ∃ v, mapsTo l v s₁ ∧ sealcomp v v')

theorem safety_value_multistep {e s e' s' f ns R T} :
    sealcomp_store s ns → sealcomp e f → redm e s e' s' → value e' →
    typing_store [] R ns → typing [] R f T →
    ∃ f' ns', sealcomp e' f' ∧ sealcomp_store s' ns' ∧ value f' ∧ redm f ns f' ns' := by sorry

theorem safety_value_multistep' {e s f ns f' ns'} :
    expr f → expr e → well_formed_store s → sealcomp_store s ns → sealcomp e f →
    redm f ns f' ns' → value f' →
    ∃ e' s', redm e s e' s' ∧ sealcomp_store s' ns' ∧ sealcomp e' f' ∧ value e' := by sorry

end FsubImmutability
