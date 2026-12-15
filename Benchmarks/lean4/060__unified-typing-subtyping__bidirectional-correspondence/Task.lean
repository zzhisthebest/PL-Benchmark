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
 | sub_prod (L : List Atom) (G : env) (e A B A' B' : trm) :
     sub G A' A trm_star → sub G e e A' → sub G A A trm_star →
     (∀ x, x ∉ L → sub ((x, bind_sub e A) :: G)
        (open_trm_wrt_trm B (trm_var_f x)) (open_trm_wrt_trm B (trm_var_f x)) trm_star) →
     (∀ x, x ∉ L → sub ((x, bind_sub e A') :: G)
        (open_trm_wrt_trm B (trm_var_f x)) (open_trm_wrt_trm B' (trm_var_f x)) trm_star) →
     sub G (trm_prod e A B) (trm_prod e A' B') trm_star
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


inductive Ok : env → Prop where
  | empty : Ok []
  | push : Ok g → x ∉ g.map Prod.fst → Ok ((x,v) :: g)

def remove_anno : trm → trm
  | .trm_var_b i => trm_var_b i
  | .trm_var_f x => trm_var_f x
  | .trm_star => trm_star
  | .trm_top => trm_top
  | .trm_app a b => trm_app (remove_anno a) (remove_anno b)
  | .trm_abs a b c => trm_abs (remove_anno a) (remove_anno b) (remove_anno c)
  | .trm_prod a b c => trm_prod (remove_anno a) (remove_anno b) (remove_anno c)
  | .trm_castup a e => trm_castup (remove_anno a) (remove_anno e)
  | .trm_castdn e => trm_castdn (remove_anno e)
  | .trm_anno e _ => remove_anno e

def eraseEnv (G : env) : env := G.map fun (x, bind_sub e a) =>
  (x, bind_sub (remove_anno e) (remove_anno a))

inductive dsub : env → trm → trm → Prop where
  | dsub_star : ∀ G, Ok G → dsub G trm_star trm_star
  | dsub_var_refl : ∀ G x e A,
      Ok G → binds x (bind_sub e A) G → dsub G (trm_var_f x) (trm_var_f x)
  | dsub_var_trans : ∀ e1 A G x e2,
      binds x (bind_sub e1 A) G → dsub G e1 e2 →
      dsub G (trm_var_f x) e2
  | dsub_top : ∀ G e,
      Ok G → lc_trm e → dsub G e trm_top
  | dsub_lam : ∀ (L : List Atom) G e1 e2 e3 A,
      Ok G →
      (∀ x, x ∉ L → dsub ((x, bind_sub (remove_anno e3) (remove_anno A)) :: G) (open_trm_wrt_trm e1 (trm_var_f x)) (open_trm_wrt_trm e2 (trm_var_f x))) →
      dsub G (trm_abs e3 A e1) (trm_abs e3 A e2)
  | dsub_app : ∀ G e1 e2 A,
      lc_trm A →
      dsub G e1 e2 → dsub G (trm_app e1 A) (trm_app e2 A)
  | dsub_pi : ∀ (L : List Atom) G e A B C D,
      dsub G C A →
      (∀ x, x ∉ L → dsub ((x, bind_sub (remove_anno e) (remove_anno C)) :: G) (open_trm_wrt_trm B (trm_var_f x)) (open_trm_wrt_trm D (trm_var_f x))) →
      dsub G (trm_prod e A B) (trm_prod e C D)
  | dsub_castup : ∀ G A e1 e2,
      lc_trm A → dsub G e1 e2 → dsub G (trm_castup A e1) (trm_castup A e2)
  | dsub_castdn : ∀ G e1 e2,
      dsub G e1 e2 → dsub G (trm_castdn e1) (trm_castdn e2)

inductive dir where
  | inf | chk
open dir

mutual

inductive dtyping : dir → env → trm → trm → Prop where
  | dtyping_star : ∀ G,
      dwf G → dtyping inf G trm_star trm_star
  | dtyping_var : ∀ e G x A,
      dwf G → binds x (bind_sub e A) G → dtyping inf G (trm_var_f x) A
  | dtyping_top : ∀ G A,
      dtyping chk G A trm_star → dtyping chk G trm_top A
  | dtyping_lam : ∀ (L : List Atom) G e1 e2 A B,
      dtyping chk G e1 (remove_anno A) →
      dtyping chk G A trm_star →
      (∀ x, x ∉ L →
                 dtyping inf ((x, bind_sub (remove_anno e1) (remove_anno A)) :: G) (open_trm_wrt_trm e2 (trm_var_f x)) (open_trm_wrt_trm B (trm_var_f x))) →
      dtyping inf G (trm_abs e1 A e2) (trm_prod (remove_anno e1) (remove_anno A) B)
  | dtyping_app : ∀ e3 G e A B C,
      dtyping chk G A B →
      dsub G (remove_anno A) e3 →
      dtyping inf G e (trm_prod e3 B C) →
      dtyping inf G (trm_app e A) (open_trm_wrt_trm C (remove_anno A))
  | dtyping_pi : ∀ (L : List Atom) G e A B,
      dtyping chk G e (remove_anno A) →
      dtyping chk G A trm_star →
      (∀ x, x ∉ L →
        dtyping chk ((x, bind_sub (remove_anno e) (remove_anno A)) :: G) (open_trm_wrt_trm B (trm_var_f x)) trm_star) →
      dtyping inf G (trm_prod e A B) trm_star
  | dtyping_castup : ∀ G e A B,
      dtyping chk G B trm_star →
      dtyping inf G e A →
      reduct (remove_anno B) (remove_anno A) →
      dtyping inf G (trm_castup B e) (remove_anno B)
  | dtyping_castdn : ∀ G e A B,
      dtyping chk G B trm_star →
      dtyping inf G e A →
      reduct (remove_anno A) (remove_anno B) →
      dtyping chk G (trm_castdn e) B
  | dtyping_anno : ∀ G e A,
      dtyping chk G e A →
      dtyping chk G A trm_star →
      dtyping inf G (trm_anno e A) (remove_anno A)
  | dtyping_sub : ∀ A G e B,
      dtyping inf G e A →
      dsub G A (remove_anno B) →
      dtyping chk G B trm_star →
      dtyping chk G e B
  | dtyping_chk : ∀ G e A,
      dtyping inf G e A →
      dtyping chk G e A

inductive dwf : env → Prop where
  | dwf_nil : dwf []
  | dwf_cons : ∀ G x e A,
      x ∉ G.map Prod.fst →
      dtyping chk G e (remove_anno A) →
      dtyping chk G A trm_star →
      dwf ((x, bind_sub (remove_anno e) (remove_anno A)) :: G)

end

theorem sub_to_bidir : ∀ G e1 e2 A, sub G e1 e2 A →
    dsub G e1 e2 ∧ ∃ e1' e2', dtyping inf G e1' A ∧ dtyping inf G e2' A ∧
      remove_anno e1' = e1 ∧ remove_anno e2' = e2 := by sorry

theorem bidir_to_sub : ∀ G d e1 e2 A, dtyping d G e1 A → dtyping d G e2 A →
    dsub G e1 e2 → sub (eraseEnv G) (remove_anno e1) (remove_anno e2) (remove_anno A) := by sorry
end Unified
