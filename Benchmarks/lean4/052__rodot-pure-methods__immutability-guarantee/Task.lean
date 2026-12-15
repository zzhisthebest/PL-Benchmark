import ConfigTyping

namespace RoDOT

axiom functionalExtensionality {α : Type u} {β : α → Type v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
open trm typ dec avar objctx item memberDef

inductive mut_reach (md : mode) : ctx → config → Var → Prop where
  | fld : inert md f → mut_reach md f ⟨t,fs,h,e,lv⟩ y₁ →
      binds y₁ (item_obj ds) h → defs_has ds (def_fld a (avar_f y₂)) →
      ty_trm md f objctx_empty e (trm_var (avar_f y₁)) (typ_rcd (dec_fld a typ_bot (typ_mut_marker typ_bot))) →
      mut_reach md f ⟨t,fs,h,e,lv⟩ y₂
  | term : inert md f → (tfree_trm w t ∨ tfree_stack w fs) → binds w y e →
      ty_trm md f objctx_empty e (trm_var (avar_f w)) (typ_mut_marker typ_bot) →
      mut_reach md f ⟨t,fs,h,e,lv⟩ y

theorem immutability_guarantee {md : mode} (hMut : mode_has_mutability md)
    {t₁ t₂ : trm} {s₁ s₂ : stack} {h₁ h₂ : heap} {e₁ e₂ : renv} {lv₁ lv₂ : VarSet}
    {f : ctx} {u : typ} {n y : Nat} {ds : defs} :
    binds y (item_obj ds) h₁ → ty_config md f ⟨t₁,s₁,h₁,e₁,lv₁⟩ u →
    red_closure ⟨t₁,s₁,h₁,e₁,lv₁⟩ n ⟨t₂,s₂,h₂,e₂,lv₂⟩ →
    binds y (item_obj ds) h₂ ∨ mut_reach md f ⟨t₁,s₁,h₁,e₁,lv₁⟩ y := by sorry

end RoDOT
