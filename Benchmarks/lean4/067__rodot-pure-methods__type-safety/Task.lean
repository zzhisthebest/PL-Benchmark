import Typing

namespace RoDOT

axiom functionalExtensionality {α : Type u} {β : α → Type v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
axiom excludedMiddle (P : Prop) : P ∨ ¬ P
open ctx trm typ dec objctx avar stack

def Closed (op : Nat → Var → α → α) (t : α) := ∀ n x, op n x t = t

inductive config_initial : trm → config → Prop where
  | mk : config_initial t ⟨t,stack_nil,[],[],lv⟩
inductive answer : config → Prop where
  | loc : answer ⟨trm_var (avar_f x),stack_nil,h,e,lv⟩

theorem soundness_initial (md : mode) (t : trm) (T : typ) :
    Closed open_rec_trm t → Closed open_rec_typ T →
    ty_trm md ctx_empty objctx_empty [] t T →
    ∃ c, config_initial t c ∧ ((∃ n ca, answer ca ∧ red_closure c n ca) ∨
                                 (∀ n : Nat, ∃ cn, red_closure c n cn)) := by sorry

end RoDOT
