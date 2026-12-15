import McTT

namespace McTT
open exp sub ne nf

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

theorem completeness {Γ M M' A} : wf_exp_eq Γ A M M' →
    ∃ W, nbe Γ M A W ∧ nbe Γ M' A W := by sorry

end McTT
