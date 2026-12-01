import Typing

namespace PDOT
variable {S : Signature}

inductive Star (r : α → α → Prop) : α → α → Prop
  | refl : Star r a a
  | step : r a b → Star r b c → Star r a c

coinductive InfSeq (r : α → α → Prop) : α → Prop where
  | step : r a b → InfSeq r b → InfSeq r a

inductive LookupStep (g : Sta S) : Rhs S → Rhs S → Prop
  | var : Binds (S := S) x v g → LookupStep g (.path (pvar x)) (.val v)
  | selP : LookupStep g (.path p) (.path q) → LookupStep g (.path (selField p a)) (.path (selField q a))
  | selV : LookupStep g (.path p) (.val (.new t ds)) → defsHas ds (.trm a rhs) →
      LookupStep g (.path (selField p a)) (open_defrhs_p p rhs)

inductive Red : (Sta S × Trm S) → (Sta S × Trm S) → Prop
  | app : Star (LookupStep g) (.path q) (.val (.lam t e)) → Red (g,.app q p) (g,open_trm_p p e)
  | letVal : Fresh (S := S) x g → Red (g,.letE (.val v) t) ((x,v)::g,open_trm x t)
  | letPath : Red (g,.letE (.path p) t) (g,open_trm_p p t)
  | letTgt : Red (g,t) (g',t') → Red (g,.letE t e) (g',.letE t' e)

inductive NormForm : Trm S → Prop
  | path : NormForm (.path p)
  | val : NormForm (.val v)

inductive WellTyped : Ctx S → Sta S → Prop
  | empty : WellTyped [] []
  | push : WellTyped g h → Fresh (S := S) x g → Fresh (S := S) x h → TyTrm g (.val v) t →
      WellTyped ((x,t)::g) ((x,v)::h)

inductive PreciseFlow : Ctx S → Path S → Typ S → Typ S → Prop
  | bind : (g.map Prod.fst).Nodup → Binds (S := S) x t g → PreciseFlow g (pvar x) t t
  | fld : PreciseFlow g p t (.rcd (.trm a u)) → PreciseFlow g (selField p a) u u
  | openBnd : PreciseFlow g p t (.bnd u) → PreciseFlow g p t (open_typ_p p u)
  | and1 : PreciseFlow g p t (.and u v) → PreciseFlow g p t u
  | and2 : PreciseFlow g p t (.and u v) → PreciseFlow g p t v

inductive PreciseTyping2 : Ctx S → Path S → Typ S → Prop
  | pt2 : PreciseFlow g p t u → PreciseTyping2 g p u
  | snglTrans : PreciseTyping2 g p (.sngl q) → PreciseTyping2 g (selField q a) u →
      PreciseTyping2 g (selField p a) (.sngl (selField q a))

inductive Wf : Ctx S → Prop
  | empty : Wf []
  | push : Wf g → Fresh (S := S) x g →
      (∀ bs q, PreciseFlow ((x,t)::g) ⟨.f x,bs⟩ (.sngl q) (.sngl q) →
        ∃ u, PreciseTyping2 ((x,t)::g) q u) → Wf ((x,t)::g)

theorem safety (t : Trm S) (T : Typ S) : TyTrm [] t T →
    InfSeq Red ([], t) ∨ ∃ h u G, Star Red ([], t) (h,u) ∧
      NormForm u ∧ TyTrm G u T ∧ WellTyped G h ∧ Wf G ∧ Inert G := by
  sorry

end PDOT
