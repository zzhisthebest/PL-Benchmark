namespace DisjointSwitch

axiom functionalExtensionality {α : Type u} {β : α → Type v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
abbrev Atom := Nat
abbrev Atoms := List Atom
inductive typ where
  | t_int | t_top | t_bot | t_arrow (a b : typ) | t_union (a b : typ) | t_and (a b : typ)
  | t_unit | t_prim (n : Atom)
open typ
abbrev envp := List (Atom × typ)
def dom (g : envp) := g.map Prod.fst

inductive wft (PG : envp) : typ  →  Prop where
  | wft_top :
      wft PG t_top
  | wft_bot :
      wft PG t_bot
  | wft_int :
      wft PG t_int
  | wft_arrow : ∀ A B,
      wft PG A  → 
      wft PG B  → 
      wft PG (t_arrow A B)
  | wft_or : ∀ A B,
      wft PG A  → 
      wft PG B  → 
      wft PG (t_union A B)
  | wft_and : ∀ A B,
      wft PG A  → 
      wft PG B  → 
      wft PG (t_and A B)
  | wft_unit :
      wft PG t_unit
  | wft_prim : ∀ i A,
      (i,A) ∈ PG  → 
      wft PG (t_prim i)

inductive okenvp : envp  →  Prop where
  | okenvp_empty :
      okenvp []
  | okenvp_cons : ∀ (PG : envp) (i : Atom),
      okenvp PG  → 
      i ∉ (dom PG)  → 
      okenvp ((i, t_top) :: PG)
  | okenvp_sub : ∀ (PG : envp) (i j : Atom),
      okenvp PG  → 
      wft PG (t_prim j)  → 
      i ∉ (dom PG)  → 
      okenvp ((i, (t_prim j)) :: PG)

inductive declarative_subtyping (PG: envp) : typ  →  typ  →  Prop where
 | DS_refl : ∀ (A : typ),
     okenvp PG  → 
     wft PG A  → 
     declarative_subtyping PG A A
 | DS_trans : ∀ (A C B : typ),
     declarative_subtyping PG A B  → 
     declarative_subtyping PG B C  → 
     declarative_subtyping PG A C
 | DS_top : ∀ (A : typ),
     okenvp PG  → 
     wft PG A  → 
     declarative_subtyping PG A t_top
 | DS_bot : ∀ (A : typ),
     okenvp PG  → 
     wft PG A  → 
     declarative_subtyping PG t_bot A
 | DS_arrow : ∀ (A C B D : typ),
     declarative_subtyping PG B A  → 
     declarative_subtyping PG C D  → 
     declarative_subtyping PG (t_arrow A C) (t_arrow B D)
 | DS_and : ∀ (A B C : typ),
     declarative_subtyping PG A B  → 
     declarative_subtyping PG A C  → 
     declarative_subtyping PG A (t_and B C)
 | DS_andl : ∀ (A B : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG (t_and A B) A
 | DS_andr : ∀ (A B : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG (t_and A B) B
 | DS_or : ∀ (A B C : typ),
     declarative_subtyping PG A C  → 
     declarative_subtyping PG B C  → 
     declarative_subtyping PG (t_union A B) C
 | DS_orl : ∀ (A B : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG A (t_union A B)
 | DS_orr : ∀ (B A : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG B (t_union A B)
 | DS_distArr : ∀ (A B1 B2 : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B1  →  wft PG B2  → 
     declarative_subtyping PG (t_and  (t_arrow A B1)   (t_arrow A B2) ) (t_arrow A (t_and B1 B2))
| DS_distArrU : ∀ (A1 B A2 : typ),
     okenvp PG  → 
     wft PG A1  →  wft PG A2  →  wft PG B  → 
     declarative_subtyping PG (t_and  (t_arrow A1 B)   (t_arrow A2 B) ) (t_arrow (t_union A1 A2) B)
 | DS_distOr : ∀ (A1 B A2 : typ),
     okenvp PG  → 
     wft PG A1  →  wft PG A2  →  wft PG B  → 
     declarative_subtyping PG (t_and  (t_union A1 B)   (t_union A2 B) ) (t_union  (t_and A1 A2)  B)
 | DS_prim : ∀ i A,
     okenvp PG  → 
     (i,A) ∈ PG  → 
     declarative_subtyping PG (t_prim i) A

inductive Ordinary : typ → Prop where
  | int : Ordinary t_int
  | arrow : Ordinary (t_arrow a b)
  | unit : Ordinary t_unit
  | prim : Ordinary (t_prim i)
def DisjSpec (pg : envp) (a b : typ) := ∀ c, Ordinary c → ¬ declarative_subtyping pg c (t_and a b)

inductive exp where
  | e_var_b (i : Nat) | e_var_f (x : Atom) | e_lit (i : Nat) | e_abs (e : exp)
  | e_app (a b : exp) | e_typeof (e : exp) (a : typ) (e1 : exp) (b : typ) (e2 : exp)
  | e_null | e_new (i : Atom)
open exp
abbrev env := List (Atom × typ)
def binds (x : Atom) (a : typ) (g : env) :=
  (g.lookup x) = some a
inductive ok : env → Prop where
  | empty : ok []
  | push : ok g → x ∉ dom g → ok ((x,v) :: g)
def openRec (k : Nat) (u : exp) : exp → exp
  | .e_var_b i => if k = i then u else e_var_b i
  | .e_var_f x => e_var_f x
  | .e_lit i => e_lit i
  | .e_abs e => e_abs (openRec (k+1) u e)
  | .e_app e f => e_app (openRec k u e) (openRec k u f)
  | .e_typeof e a p b q => e_typeof (openRec k u e) a (openRec (k+1) u p) b (openRec (k+1) u q)
  | .e_null => e_null
  | .e_new i => e_new i
def open_exp_wrt_exp (e u : exp) := openRec 0 u e

inductive lc_exp : exp  →  Prop where
 | lc_e_var_f : ∀ (x : Atom),
     (lc_exp (e_var_f x))
 | lc_e_lit : ∀ i5,
     (lc_exp (e_lit i5))
 | lc_e_abs : ∀ (L : Atoms) (e : exp),
      ( ∀ x , x ∉  L   →  lc_exp  ( open_exp_wrt_exp e (e_var_f x) )  )   → 
     (lc_exp (e_abs e))
 | lc_e_app : ∀ (e1 e2 : exp),
     (lc_exp e1)  → 
     (lc_exp e2)  → 
     (lc_exp (e_app e1 e2))
 | lc_e_typeof : ∀ (L : Atoms) (e : exp) (A : typ) (e1 : exp) (B : typ) (e2 : exp),
     (lc_exp e)  → 
     ( ∀ x , x ∉  L   →  lc_exp  ( open_exp_wrt_exp e1 (e_var_f x) )  )  → 
     ( ∀ x , x ∉  L   →  lc_exp  ( open_exp_wrt_exp e2 (e_var_f x) )  )  → 
     (lc_exp (e_typeof e A e1 B e2))
 | lec_e_null :
     lc_exp e_null
 | lc_e_new : ∀ A,
     lc_exp (e_new A)

inductive value : exp  →  Prop where
 | val_int : ∀ i5,
     value (e_lit i5)
 | val_abs : ∀ e,
     lc_exp (e_abs e)  → 
     value (e_abs e)
 | val_null :
     value e_null
 | val_new  : ∀ P,
     value  (e_new P)

inductive findtype : exp  →  typ  →  Prop where
 | findtype_int : ∀ i5,
     findtype (e_lit i5) t_int
 | findtype_arrow : ∀ (e : exp),
     lc_exp (e_abs e)  → 
     findtype  (e_abs e) (t_arrow t_top t_bot)
 | findtype_null :
     findtype e_null t_unit
 | find_type_new : ∀ P,
     findtype (e_new P) (t_prim P)

inductive typing (PG : envp) : env  →  exp  →  typ  →  Prop where
 | typ_lit : ∀ (G : env) i5,
      ok  G   → 
      okenvp PG  → 
     typing PG G (e_lit i5) t_int
 | typ_null : ∀ G,
      ok G  → 
      okenvp PG  → 
      typing PG G e_null t_unit
 | typ_var : ∀ (G : env) (x : Atom) (A : typ),
      ok  G   → 
      okenvp PG  → 
      wft PG A  → 
      binds  x A G   → 
     typing PG G (e_var_f x) A
 | typ_app : ∀ (G : env) (e1 e2 : exp) (B A : typ),
     okenvp PG  →  wft PG A  →  wft PG B  → 
     typing PG G e1 (t_arrow A B)  → 
     typing PG G e2 A  → 
     typing PG G (e_app e1 e2) B
 | typ_sub : ∀ (G : env) (e : exp) (A B : typ),
     typing PG G e B  → 
     declarative_subtyping PG B A  → 
     typing PG G e A
 | typ_abs : ∀ (L : Atoms) (G : env) (e : exp) (A B : typ),
      okenvp PG  →  wft PG A  →  wft PG B  → 
      ( ∀ x , x ∉  L   →  typing PG ((x,A) :: G )   ( open_exp_wrt_exp e (e_var_f x) ) B )   → 
     typing PG G (e_abs e) (t_arrow A B)
 | typ_typeof : ∀ (L : Atoms) (G : env) (e : exp) (A : typ) (e1 : exp) (B : typ) (e2 : exp) (C : typ),
     typing PG G e (t_union A B)  → 
     ( ∀ x , x ∉  L   →  typing PG  ((x,A) :: G )   ( open_exp_wrt_exp e1 (e_var_f x) ) C )  → 
     ( ∀ x , x ∉  L   →  typing PG  ((x,B) :: G )   ( open_exp_wrt_exp e2 (e_var_f x) ) C )  → 
     DisjSpec PG A B  → 
     typing PG G (e_typeof e A e1 B e2) C
 | typ_prim : ∀ i G,
    ok G  → 
    okenvp PG  →  wft PG (t_prim i)  → 
     typing PG G (e_new i) (t_prim i)

inductive step (PG : envp) : exp  →  exp  →  Prop where
 | step_appl : ∀ (e1 e2 e1' : exp),
     lc_exp e2  → 
     step PG (e1) (e1')  → 
     step PG ((e_app e1 e2)) ((e_app e1' e2))
 | step_appr : ∀ (v e e' : exp),
     value v  → 
     step PG (e) (e')  → 
     step PG ((e_app v e)) ((e_app v e'))
 | step_beta : ∀ (e : exp) (v : exp),
     lc_exp (e_abs e)  → 
     value v  → 
     step PG (e_app  (e_abs e) v) ((open_exp_wrt_exp e v))
 | step_typeof : ∀ (e : exp) (A : typ) (e1 : exp) (B : typ) (e2 e' : exp),
     lc_exp (e_typeof e A e1 B e2)  → 
     step PG (e) (e')  → 
     step PG ((e_typeof e A e1 B e2)) ((e_typeof e' A e1 B e2))
 | step_typeofl : ∀ (v : exp) (A : typ) (e1 : exp) (B : typ) (e2 : exp) (C : typ),
     lc_exp (e_typeof v A e1 B e2)  → 
     value v  → 
     findtype v C  → 
     declarative_subtyping PG C A  → 
     step PG ((e_typeof v A e1 B e2)) ((open_exp_wrt_exp e1 v))
 | step_typeofr : ∀ (v : exp) (A : typ) (e1 : exp) (B : typ) (e2 : exp) (C : typ),
    lc_exp (e_typeof v A e1 B e2)  → 
     value v  → 
     findtype v C  → 
     declarative_subtyping PG C B  → 
     step PG ((e_typeof v A e1 B e2)) ((open_exp_wrt_exp  e2 v ))

theorem preservation : ∀ pg g e e' t,
    typing pg g e t → step pg e e' → typing pg g e' t := by sorry

theorem progress : ∀ pg e t, typing pg [] e t → value e ∨ ∃ e', step pg e e' := by sorry
end DisjointSwitch
