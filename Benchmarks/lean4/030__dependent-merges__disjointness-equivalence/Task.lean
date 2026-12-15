namespace DependentMerges

inductive Ty where
  | int | top | inter (a b : Ty) | rcd (x : Nat) (a : Ty) | arr (a b : Ty)

inductive Sub : Ty → Ty → Prop where
  | int : Sub .int .int
  | top : Sub a .top
  | and : Sub a b → Sub a c → Sub a (.inter b c)
  | andL : Sub a c → Sub (.inter a b) c
  | andR : Sub b c → Sub (.inter a b) c
  | rcd : Sub a b → Sub (.rcd x a) (.rcd x b)
  | arr : Sub c a → Sub b d → Sub (.arr a b) (.arr c d)

inductive Gord : Ty → Prop where
  | int : Gord .int
  | arr : Gord b → Gord (.arr a b)
  | rcd : Gord b → Gord (.rcd x b)

def CostSpec (a b : Ty) := ∃ c, Gord c ∧ Sub a c ∧ Sub b c
def Disjoint (a b : Ty) := ¬ CostSpec a b

inductive AlgoCost : Ty → Ty → Prop where
  | int : AlgoCost .int .int
  | andL : AlgoCost a c → AlgoCost (.inter a b) c
  | andR : AlgoCost b c → AlgoCost (.inter a b) c
  | rightAndL : AlgoCost a b → AlgoCost a (.inter b c)
  | rightAndR : AlgoCost a c → AlgoCost a (.inter b c)
  | arr : AlgoCost b d → AlgoCost (.arr a b) (.arr c d)
  | rcd : AlgoCost a b → AlgoCost (.rcd l a) (.rcd l b)

def AlgoDis (a b : Ty) := ¬ AlgoCost a b

theorem algo_dis_eqv : ∀ a b, Disjoint a b ↔ AlgoDis a b := by
  sorry

end DependentMerges
