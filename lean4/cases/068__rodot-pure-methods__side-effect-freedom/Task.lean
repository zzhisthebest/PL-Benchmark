import ConfigTyping

namespace RoDOT

axiom functionalExtensionality {α : Type u} {β : α → Type v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
axiom excludedMiddle (P : Prop) : P ∨ ¬ P
open ctx trm typ dec objctx avar stack

def stack_append : stack → stack → stack
  | stack_nil, s => s
  | stack_cons f tail, s => stack_cons f (stack_append tail s)
def stack_suffix (s t : stack) := ∃ prefixFrames, t = stack_append prefixFrames s
def frame_within (c : config) (m : Nat) :=
  ∀ k c', k ≤ m → red_closure c k c' → stack_suffix c.frames c'.frames
def frame_end_in (c : config) (m : Nat) (c' : config) :=
  red_closure c m c' ∧ frame_within c m ∧ c'.frames = c.frames ∧
    ∃ w, c'.term = trm_var (avar_f w)
def subheap_unchanged (s t : heap) := ∀ y i, binds y i s → binds y i t

theorem SefG_I (md : mode) (w₁ : Var) (m : met_label) (w₂ : Var)
    (tz : typ) (c₁ : config) (g : ctx) (c₄ : config) (k : Nat) :
    mode_has_sef md → mode_has_mutability md → c₁.term = trm_call (avar_f w₁) m (avar_f w₂) →
    (ty_var md g objctx_empty c₁.refs w₁ (typ_rcd (dec_met m typ_nocap tz typ_top)) ∧
     ty_var md g objctx_empty c₁.refs w₂ tz ∧ subtyp md g objctx_empty c₁.refs typ_nocap tz) →
    (∃ t, ty_config md g c₁ t) → red_closure c₁ k c₄ →
    (∃ j c₃, frame_end_in c₁ j c₃ ∧ j < k) ∨ subheap_unchanged c₁.store c₄.store := by sorry

end RoDOT
