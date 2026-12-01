namespace DisjointSwitches

inductive Ty where
  | top | int | bot | arr (a b : Ty) | union (a b : Ty) | unit

inductive Sub : Ty → Ty → Prop where
  | top : Sub a .top
  | int : Sub .int .int
  | unit : Sub .unit .unit
  | arr : Sub b₁ a₁ → Sub a₂ b₂ → Sub (.arr a₁ a₂) (.arr b₁ b₂)
  | ora : Sub a₁ a → Sub a₂ a → Sub (.union a₁ a₂) a
  | orb : Sub a a₁ → Sub a (.union a₁ a₂)
  | orc : Sub a a₂ → Sub a (.union a₁ a₂)
  | bot : Sub .bot a

inductive Bottomlike : Ty → Prop where
  | bot : Bottomlike .bot
  | or : Bottomlike a → Bottomlike b → Bottomlike (.union a b)

def DisjSpec (a b : Ty) := ∀ c, Sub c a ∧ Sub c b → Bottomlike c

inductive Disjoint : Ty → Ty → Prop where
  | botR : Disjoint a .bot
  | botL : Disjoint .bot a
  | intL : Disjoint .int (.arr a b)
  | intR : Disjoint (.arr a b) .int
  | unitIntL : Disjoint .unit .int
  | unitIntR : Disjoint .int .unit
  | unitArrL : Disjoint .unit (.arr a b)
  | unitArrR : Disjoint (.arr a b) .unit
  | orL : Disjoint a c → Disjoint b c → Disjoint (.union a b) c
  | orR : Disjoint a c → Disjoint b c → Disjoint c (.union a b)

theorem Disj_soundness : ∀ a b, Disjoint a b → DisjSpec a b := by
  sorry

theorem Disj_completeness : ∀ a b, DisjSpec a b → Disjoint a b := by
  sorry

end DisjointSwitches
