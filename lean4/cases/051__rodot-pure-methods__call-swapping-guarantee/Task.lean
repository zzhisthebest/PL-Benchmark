import Lifting
import TypedSteps

namespace RoDOT

axiom functionalExtensionality {α : Type u} {β : α → Type v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
axiom excludedMiddle (P : Prop) : P ∨ ¬ P
open ctx trm avar stack

inductive config_initial : trm → config → Prop where
  | mk : config_initial t ⟨t,stack_nil,[],[],lv⟩
inductive answer : config → Prop where
  | loc : answer ⟨trm_var (avar_f x),stack_nil,h,e,lv⟩

inductive Iterate (cond : α → Prop) (r : α → α → Prop) : α → α → Prop where
  | zero : cond a → Iterate cond r a a
  | next : Iterate cond r a b → r b c → Iterate cond r a c
inductive similarity (md : mode) : ConfigTrf where
  | intro : ty_config md g a t → ty_config md g' b t → similar_conf_1to1 a b →
      similarity md ⟨g,t,a⟩ ⟨g',t,b⟩
def liftSim (md : mode) (TL : TermTrf) : ConfigTrf :=
  Iterate (fun a => ty_config md a.context a.elem a.type)
    (fun a b => similarity md a b ∨ LiftConfig md TL a b)

theorem swap_calls_transformation_guarantee {md : mode} (hSef : mode_has_sef md)
    (hMut : mode_has_mutability md) {ta tb : trm} {a b : typ} :
    LiftTrm md (swapLocal md) ⟨(ctx_empty,[]),a,ta⟩ ⟨(ctx_empty,[]),b,tb⟩ →
    Closed open_rec_trm ta → Closed open_rec_trm tb → Closed open_rec_typ a → Closed open_rec_typ b →
    ∃ ca cb, config_initial ta ca ∧ config_initial tb cb ∧
      ((∃ na nb ga gb ca' cb', nb ≤ na ∧
        typed_red_closure md ctx_empty ca a na ga ca' ∧ typed_red_closure md ctx_empty cb b nb gb cb' ∧
        answer ca' ∧ answer cb' ∧ liftSim md (swapLocal md) ⟨ga,a,ca'⟩ ⟨gb,b,cb'⟩) ∨
       (∀ n : Nat, ∃ ca' cb', red_closure ca n ca' ∧ red_closure cb n cb')) := by sorry

end RoDOT
