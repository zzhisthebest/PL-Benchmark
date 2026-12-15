import Eval
namespace P4Cub

theorem exp_big_step_preservation (ε : List Val) (e : Exp) (v : Val)
    (Δ : Nat) (Γ : List Typ) (τ : Typ) :
    Eval ε e v → All₂ TypeVal ε Γ → TypeExp Δ Γ e τ → TypeVal v τ := by
  sorry

theorem exp_big_step_progress (Δ : Nat) (Γ : List Typ) (e : Exp) (τ : Typ) (ε : List Val) :
    All₂ TypeVal ε Γ → TypeExp Δ Γ e τ → ∃ v, Eval ε e v := by
  sorry

end P4Cub
