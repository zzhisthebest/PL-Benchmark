From diris.lambdabar Require Export langdef.

Definition can_step (ρ : cfg) (i : nat) := ∃ ρ', step i ρ ρ'.

Definition inactive (ρ : cfg) (i : nat) := ρ !! i = None.

Definition global_progress (ρ : cfg) :=
  (∀ i, inactive ρ i) ∨ (∃ i, can_step ρ i).
