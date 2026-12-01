import Dynamics
namespace Scoped

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
open Tm

inductive disjointq (s s' : SEnv) : Qual → Qual → Prop
  | bot : disjointq s s' q q_empty
  | loc : closed_ty 0 0 s.length t → closedQ 0 0 s.length q → ¬ q.fresh →
      s' = [(t,q)]::s → disjointq s s' q' (qL s.length)

def CtxOK (_Γ : TEnv) (φ : Qual) (s : SEnv) (k : Qual) (σ : Store) : Prop :=
  Subq (qdom' σ) (qdom s) ∧ σ.length = s.length ∧ Subq φ (qdom s) ∧
  closedQ 0 0 s.length k ∧ kill_sep k φ ∧ ∀ l o cty t q,
    (k.loc l → indexr l σ = some none) ∧ (¬ k.loc l → φ.loc l → indexr l s = some cty →
      ∃ ctm, (indexr l σ = some (some ctm) ∧ cty.length = ctm.length) ∧
        (indexr o cty = some (t,q) → ∃ v, indexr o ctm = some v ∧ value v ∧
          (Subq q φ → vtp s k φ v t q)))

def wf_step : Tm → Prop
  | .ttabs t | .tabs t => local_locs t = q_empty
  | .ttapp t | .tref t | .tderef t | .twithc _ t => wf_step t
  | .tapp t u | .tassign t u => wf_step t ∧ wf_step u ∧ (value t ∨ local_locs u = q_empty)
  | .trefat t u => wf_step t ∧ wf_step u ∧ (local_locs t = q_empty ∨ value u)
  | .twithr t u => wf_step t ∧ wf_step u ∧ local_locs u = q_empty
  | .tunit | .tvar _ | .tloc _ _ => True
def wf_store (σ : Store) := ∀ l o v, sindexr' l o σ = some v → wf_step v ∧ value v

inductive envUpdate (s : SEnv) (φ k lc : Qual) : SEnv → Qual → Qual → Prop
  | phi : extends_2D s' s → s'.length = s.length → envUpdate s φ k lc s' φ k
  | fresh : kill_sep k q → envUpdate s φ k lc ([(t,q)]::s) (qor φ (qL s.length)) k
  | kill : l < s.length → lc.loc l → envUpdate s φ k lc s (q_remove s l φ) (qor k (qL l))

inductive preserve (Γ : TEnv) (s : SEnv) (k φ lc : Qual) (t' : Tm) (t : Ty) (d : Qual) (σ' : Store) : Prop
  | Preserve : extends_2D s' s → envUpdate s φ k lc s' φ' k' → Subq d' φ' →
      wf_senv s' → CtxOK Γ φ' s' k' σ' → disjointq s s' d d' →
      has_type Γ φ' s' t' t (qqplus d d') → wf_store σ' → wf_step t' →
      preserve Γ s k φ lc t' t d σ'

theorem type_safety {s : SEnv} {k : Qual} {t : Tm} {T : Ty} {d φ : Qual} :
    has_type [] φ s t T d → wf_senv s → wf_step t →
    value t ∨ (∀ {σ}, CtxOK [] φ s k σ → wf_store σ →
      ∃ t' σ', step t σ t' σ' ∧ preserve [] s k φ (local_locs t) t' T d σ') := by
  sorry

end Scoped
