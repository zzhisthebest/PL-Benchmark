import Language

namespace DependentHaskell
open relflag tm brs co constraint sort sig_sort

inductive erased_sort : sort → Prop where
| erased_Tm : ∀ a, erased_tm a → erased_sort (Tm a)
| erased_Co : ∀ a b A, erased_tm a → erased_tm b → erased_tm A → erased_sort (Co (cEq a b A))

def erased_context : context → Prop :=
  fun g => ∀ p ∈ g, erased_sort p.2

def Good (G : context) (D : available_props):=
  erased_context G ∧
  ∀ c1 A B1 T1,
    binds c1 (Co (cEq A B1 T1)) G
    → c1 ∈ D
    → ∃ C, Par G D A C ∧ Par G D B1 C

def AnnGood G D := Good (erase_context G) D

def irrelevant G D (a : tm) :=
  (∀ x A, binds x (Tm A) G → x ∉ fv_tm_tm_tm (erase_tm a)) ∧ AnnGood G D

theorem preservation : ∀ G a A, AnnTyping G a A → ∀ a', head_reduction G a a' → AnnTyping G a' A := by sorry

theorem progress : ∀ G a A, irrelevant G (dom G) a → AnnTyping G a A → CoercedValue a ∨ ∃ a', head_reduction G a a' := by sorry

end DependentHaskell
