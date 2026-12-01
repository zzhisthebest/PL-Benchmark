namespace Unified

axiom functionalExtensionality {α : Type u} {β : α → Type v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

abbrev Atom := Nat
inductive trm where
  | trm_var_b (i : Nat)
  | trm_var_f (x : Atom)
  | trm_star | trm_top
  | trm_app (e₁ e₂ : trm)
  | trm_abs (e₁ A e₂ : trm)
  | trm_prod (e A B : trm)
  | trm_castup (A e : trm)
  | trm_castdn (e : trm)
  | trm_anno (e A : trm)
open trm

inductive binding where
  | bind_sub (e A : trm)
open binding
abbrev env := List (Atom × binding)

def lookup (x : Atom) : env → Option binding
  | [] => none
  | (y,v) :: G => if x = y then some v else lookup x G

def binds (x : Atom) (v : binding) (G : env) := lookup x G = some v

def openRec (k : Nat) (u : trm) : trm → trm
  | .trm_var_b j => if k = j then u else .trm_var_b j
  | .trm_var_f x => .trm_var_f x
  | .trm_star => .trm_star
  | .trm_top => .trm_top
  | .trm_app f a => .trm_app (openRec k u f) (openRec k u a)
  | .trm_abs e A b => .trm_abs (openRec k u e) (openRec k u A) (openRec (k+1) u b)
  | .trm_prod e A B => .trm_prod (openRec k u e) (openRec k u A) (openRec (k+1) u B)
  | .trm_castup A e => .trm_castup (openRec k u A) (openRec k u e)
  | .trm_castdn e => .trm_castdn (openRec k u e)
  | .trm_anno e A => .trm_anno (openRec k u e) (openRec k u A)

def open_trm_wrt_trm (e u : trm) := openRec 0 u e

inductive lc_trm : trm → Prop where
 | lc_trm_var_f : ∀ (x5 : Atom),
     (lc_trm (trm_var_f x5))
 | lc_trm_star :
     (lc_trm trm_star)
 | lc_trm_top :
     (lc_trm trm_top)
 | lc_trm_app : ∀ (e1 e2 : trm),
     (lc_trm e1) →
     (lc_trm e2) →
     (lc_trm (trm_app e1 e2))
 | lc_trm_abs : ∀ (L : List Atom) (e1 A e2 : trm),
     (lc_trm e1) →
     (lc_trm A) →
      (∀ x5, x5 ∉ L → lc_trm (open_trm_wrt_trm e2 (trm_var_f x5))) →
     (lc_trm (trm_abs e1 A e2))
 | lc_trm_prod : ∀ (L : List Atom) (e A B : trm),
     (lc_trm e) →
     (lc_trm A) →
      (∀ x5, x5 ∉ L → lc_trm (open_trm_wrt_trm B (trm_var_f x5))) →
     (lc_trm (trm_prod e A B))
 | lc_trm_castup : ∀ (A e : trm),
     (lc_trm A) →
     (lc_trm e) →
     (lc_trm (trm_castup A e))
 | lc_trm_castdn : ∀ (e : trm),
     (lc_trm e) →
     (lc_trm (trm_castdn e))
 | lc_trm_anno : ∀ (e A : trm),
     (lc_trm e) →
     (lc_trm A) →
     (lc_trm (trm_anno e A))

inductive reduct : trm → trm → Prop where
 | reduct_beta : ∀ (e3 A e1 e2 : trm),
     lc_trm e3 →
     lc_trm A →
     lc_trm (trm_abs e3 A e1) →
     lc_trm e2 →
     reduct (trm_app (trm_abs e3 A e1) e2) (open_trm_wrt_trm e1 e2)
 | reduct_app : ∀ (e1 e2 e1' : trm),
     lc_trm e2 →
     reduct e1 e1' →
     reduct (trm_app e1 e2) (trm_app e1' e2)
 | reduct_castdn : ∀ (e1 e1' : trm),
     reduct e1 e1' →
     reduct (trm_castdn e1) (trm_castdn e1')
 | reduct_castelim : ∀ (A e : trm),
     lc_trm A →
     lc_trm e →
     reduct (trm_castdn (trm_castup A e)) e

mutual
inductive sub : env → trm → trm → trm → Prop where
 | sub_ax : ∀ (G : env),
     wf G →
     sub G trm_star trm_star trm_star
 | sub_var_refl : ∀ (G : env) (x5 : Atom) (A e : trm),
     wf G →
      binds x5 (bind_sub e A) G →
     sub G (trm_var_f x5) (trm_var_f x5) A
 | sub_var_trans : ∀ (G : env) (x5 : Atom) (e2 A e1 : trm),
      binds x5 (bind_sub e1 A) G →
     sub G e1 e2 A →
     sub G (trm_var_f x5) e2 A
 | sub_top : ∀ (G : env) (e A : trm),
      sub G e e A →
     sub G e trm_top A
 | sub_top_refl : ∀ (G : env) (A : trm),
      sub G A A trm_star →
     sub G trm_top trm_top A
 | sub_abs : ∀ (L : List Atom) (G : env) (e1 A e2 e2' B : trm),
      sub G e1 e1 A →
      sub G A A trm_star →
      (∀ x5, x5 ∉ L → sub ((x5, bind_sub e1 A) :: G) (open_trm_wrt_trm e2 (trm_var_f x5)) (open_trm_wrt_trm e2' (trm_var_f x5)) (open_trm_wrt_trm B (trm_var_f x5))) →
      (∀ x5, x5 ∉ L → sub ((x5, bind_sub e1 A) :: G) (open_trm_wrt_trm B (trm_var_f x5)) (open_trm_wrt_trm B (trm_var_f x5)) trm_star) →
     sub G (trm_abs e1 A e2) (trm_abs e1 A e2') (trm_prod e1 A B)
 | sub_app : ∀ (G : env) (e1 A e2 C e3 B : trm),
     sub G e1 e2 (trm_prod e3 B C) →
     sub G A e3 B →
     sub G (trm_app e1 A) (trm_app e2 A) (open_trm_wrt_trm C A)
 | sub_prod : ∀ (L : List Atom) (G : env) (e A B e' A' B' : trm),
     sub G A' A trm_star →
     sub G e' e A →
      sub G A A trm_star →
      (∀ x5, x5 ∉ L → sub ((x5, bind_sub e A) :: G) (open_trm_wrt_trm B (trm_var_f x5)) (open_trm_wrt_trm B (trm_var_f x5)) trm_star) →
      (∀ x5, x5 ∉ L → sub ((x5, bind_sub e' A') :: G)
        (open_trm_wrt_trm B (trm_var_f x5)) (open_trm_wrt_trm B' (trm_var_f x5)) trm_star) →
       sub G e e A →
      sub G e' e' A' →
     sub G (trm_prod e A B) (trm_prod e' A' B') trm_star
 | sub_castup : ∀ (G : env) (B e1 e2 A : trm),
      sub G B B trm_star →
     sub G e1 e2 A →
     reduct B A →
     sub G (trm_castup B e1) (trm_castup B e2) B
 | sub_castdn : ∀ (G : env) (e1 e2 B A : trm),
      sub G B B trm_star →
     sub G e1 e2 A →
     reduct A B →
     sub G (trm_castdn e1) (trm_castdn e2) B
 | sub_sub : ∀ (G : env) (e1 e2 B A : trm),
     sub G e1 e2 A →
     sub G A B trm_star →
     sub G e1 e2 B
inductive wf : env → Prop where
 | wf_nil :
     wf []
 | wf_cons : ∀ (G : env) (x5 : Atom) (e A : trm),
      sub G e e A →
      sub G A A trm_star →
      (x5 ∉ G.map Prod.fst) →
     wf ((x5, bind_sub e A) :: G)
end

inductive ivalue : trm → Prop where
 | ivalue_top :
     ivalue trm_top
 | ivalue_var : ∀ (x5 : Atom),
     ivalue (trm_var_f x5)
 | ivalue_app : ∀ (e1 e2 : trm),
     lc_trm e2 →
     ivalue e1 →
     ivalue (trm_app e1 e2)
 | ivalue_castdn : ∀ (e : trm),
     ivalue e →
     ivalue (trm_castdn e)

inductive value : trm → Prop where
 | value_star :
     value trm_star
 | value_ivalue : ∀ (e : trm),
     ivalue e →
     value e
 | value_abs : ∀ (e1 A e2 : trm),
     lc_trm e1 →
     lc_trm A →
     lc_trm (trm_abs e1 A e2) →
     value (trm_abs e1 A e2)
 | value_prod : ∀ (e A B : trm),
     lc_trm e →
     lc_trm A →
     lc_trm (trm_prod e A B) →
     value (trm_prod e A B)
 | value_castup : ∀ (A e : trm),
     lc_trm A →
     lc_trm e →
     value (trm_castup A e)

theorem subject_reduction_wh (E : env) (t t' T : trm) :
    sub E t t T → reduct t t' → sub E t' t' T := by
  sorry

theorem progress_empty_wh (t T : trm) :
    sub [] t t T → value t ∨ ∃ t', reduct t t' := by
  sorry

end Unified
