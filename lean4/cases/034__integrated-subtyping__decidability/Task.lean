namespace IntegratedSubtyping

inductive Ty (L : Type) where
  | top | bot | uni : Ty L → Ty L → Ty L | inter : Ty L → Ty L → Ty L | lit : L → Ty L
open Ty
abbrev Rel (A : Type) := A → A → Prop
structure Rules (L : Type) where
  rule : L → L → Type
  prem : ∀ {a b}, rule a b → Rel (Ty L)

inductive Decl (D : Rules L) (A : Rel (Ty L)) : Rel (Ty L) where
  | refl : Decl D A t t
  | trans : Decl D A x y → Decl D A y z → Decl D A x z
  | assume : A x y → Decl D A x y
  | literal (r : D.rule x y) : (∀ p q, D.prem r p q → Decl D A p q) → Decl D A (lit x) (lit y)
  | topR : Decl D A t top
  | botL : Decl D A bot t
  | uniL : Decl D A p t → Decl D A q t → Decl D A (uni p q) t
  | uniR₁ : Decl D A p (uni p q)
  | uniR₂ : Decl D A q (uni p q)
  | interR : Decl D A t p → Decl D A t q → Decl D A t (inter p q)
  | interL₁ : Decl D A (inter p q) p
  | interL₂ : Decl D A (inter p q) q

mutual
inductive RSub (R : Rules L) : Rel (Ty L) where
  | mk : UILayer R a b → RSub R a b

inductive UILayer (R : Rules L) : Rel (Ty L) where
  | literal : LitLayer R x y → UILayer R (lit x) (lit y)
  | topR : UILayer R t top
  | interL₁ : UILayer R p t → UILayer R (inter p q) t
  | interL₂ : UILayer R q t → UILayer R (inter p q) t
  | interR : UILayer R t p → UILayer R t q → UILayer R t (inter p q)
  | botL : UILayer R bot t
  | uniR₁ : UILayer R t p → UILayer R t (uni p q)
  | uniR₂ : UILayer R t q → UILayer R t (uni p q)
  | uniL : UILayer R p t → UILayer R q t → UILayer R (uni p q) t

inductive LitLayer (R : Rules L) : Rel L where
  | mk (r : R.rule x y) : (∀ p q, R.prem r p q → RSub R p q) → LitLayer R x y
end

inductive Mono (R : Rules L) (A : Rel (Ty L)) : Rel (Ty L) where
  | assume : A x y → Mono R A x y
  | mono : RSub R x x' → Mono R A x' y' → RSub R y' y → Mono R A x y
  | literal (r : R.rule x y) : (∀ p q, R.prem r p q → Mono R A p q) → Mono R A (lit x) (lit y)
  | topR : Mono R A t top
  | interL₁ : Mono R A p t → Mono R A (inter p q) t
  | interL₂ : Mono R A q t → Mono R A (inter p q) t
  | interR : Mono R A t p → Mono R A t q → Mono R A t (inter p q)
  | botL : Mono R A bot t
  | uniR₁ : Mono R A t p → Mono R A t (uni p q)
  | uniR₂ : Mono R A t q → Mono R A t (uni p q)
  | uniL : Mono R A p t → Mono R A q t → Mono R A (uni p q) t

inductive Part : Rel (Ty L) where
  | u₁ : Part p (uni p q)
  | u₂ : Part q (uni p q)
  | i₁ : Part p (inter p q)
  | i₂ : Part q (inter p q)

inductive RTC (r : Rel A) : Rel A where
  | step : r x y → RTC r x y
  | refl : RTC r x x
  | trans : RTC r x y → RTC r y z → RTC r x z

structure Traditional (L : Type) where
  D : Rules L
  R : Rules L
  rules : ∀ x y, {rs : List (R.rule x y) // ∀ r, r ∈ rs}
  premises : ∀ {x y} (r : R.rule x y), {ps : List (Ty L × Ty L) // ∀ p q, R.prem r p q ↔ (p,q) ∈ ps}
  M : Type
  lt : Rel M
  wf : WellFounded lt
  measure : Ty L → Ty L → M
  uiL : ∀ a b t, Part a b → RTC lt (measure a t) (measure b t)
  uiR : ∀ t a b, Part a b → RTC lt (measure t a) (measure t b)
  decrease : ∀ {x y} (r : R.rule x y) p q, R.prem r p q → lt (measure p q) (measure (lit x) (lit y))
  reflLit : ∀ x, ∃ r : R.rule x x, ∀ p q, R.prem r p q → p = q
  rToD : ∀ {x y} (r : R.rule x y), Decl D (R.prem r) (lit x) (lit y)
  dToR : ∀ {x y} (r : D.rule x y), Mono R (D.prem r) (lit x) (lit y)
  transLit : ∀ {x y z} (u : R.rule x y) (v : R.rule y z), ∃ w : R.rule x z,
    ∀ p q, R.prem w p q → ∃ m, (Mono R (R.prem u) p m ∧ Mono R (R.prem v) m q) ∨
                                 (Mono R (R.prem v) p m ∧ Mono R (R.prem u) m q)

def intersectList (ls : List L) : Ty L := ls.foldr (fun l t => inter (lit l) t) top

def integrate (f : List L → Ty L) : Ty L → Ty L
  | bot => bot
  | top => f []
  | uni a b => uni (integrate f a) (integrate f b)
  | inter a b => integrate (fun l => integrate (fun l' => f (l ++ l')) b) a
  | lit l => f [l]

def integratedInt (P : List L → Prop) : Ty L → Prop
  | bot => False
  | top => P []
  | uni _ _ => False
  | inter a b => integratedInt (fun l => integratedInt (fun l' => P (l ++ l')) b) a
  | lit l => P [l]

def integrated (P : List L → Prop) : Ty L → Prop
  | bot => True
  | top => P []
  | uni a b => integrated P a ∧ integrated P b
  | inter a b => integratedInt P (inter a b)
  | lit l => P [l]

def existsIntersection (P : List L → Prop) : Ty L → Prop
  | bot => False
  | top => P []
  | uni a b => existsIntersection P a ∨ existsIntersection P b
  | inter a b => integratedInt P (inter a b)
  | lit l => P [l]

inductive Extended (D : Rules L) (A : Rel (Ty L)) : Rel (Ty L) where
  | refl : Extended D A t t
  | trans : Extended D A x y → Extended D A y z → Extended D A x z
  | assume : A x y → Extended D A x y
  | literal (r : D.rule x y) : (∀ p q, D.prem r p q → Extended D A p q) → Extended D A (lit x) (lit y)
  | topR : Extended D A t top
  | botL : Extended D A bot t
  | uniL : Extended D A p t → Extended D A q t → Extended D A (uni p q) t
  | uniR₁ : Extended D A p (uni p q)
  | uniR₂ : Extended D A q (uni p q)
  | interR : Extended D A t p → Extended D A t q → Extended D A t (inter p q)
  | interL₁ : Extended D A (inter p q) p
  | interL₂ : Extended D A (inter p q) q

  | dist : Extended D A (inter p (uni q r)) (uni (inter p q) (inter p r))

structure Packed (R : Rules L) where
  lhs : L
  rhs : L
  rule : R.rule lhs rhs

def incl (a b : List L) := ∀ x, x ∈ a → x ∈ b

structure Intersector (S : Traditional L) where
  ext : Rel (Ty L)
  meet : List L → Ty L
  complete : ∀ a b, ext a b → Decl S.D (fun _ _ => False) (integrate meet a) b
  sound : ∀ ls, Extended S.D ext (intersectList ls) (meet ls)
  measurePres : ∀ a b, RTC S.lt (S.measure (integrate meet a) b) (S.measure a b)
  dereliction : ∀ ls, RSub S.R (meet ls) (intersectList ls)
  intersected : List L → Prop
  integratedMeet : ∀ ls, integrated intersected (meet ls)
  promotion : ∀ ls ls' (rs : List (Packed S.R)),
    (∀ x ∈ ls', ∃ r ∈ rs, Packed.rhs r = x) → incl (rs.map Packed.lhs) ls → intersected ls →
    ∃ rs' : List (Packed S.R), existsIntersection (fun ls'' =>
      ls'' = rs'.map Packed.rhs ∧ incl (rs'.map Packed.lhs) ls ∧
      ∀ r' ∈ rs', ∀ a b, S.R.prem (Packed.rule r') a b →
        Mono S.R (fun p q => ∃ r ∈ rs, S.R.prem (Packed.rule r) p q) a b) (meet ls')

inductive IPremise {S : Traditional L} (I : Intersector S) {x y : L} (r : S.R.rule x y) : Rel (Ty L) where
  | mk : S.R.prem r a b → IPremise I r (integrate I.meet a) b

def isub {S : Traditional L} (I : Intersector S) (a b : Ty L) :=
  RSub (Rules.mk S.R.rule (fun r => IPremise I r)) (integrate I.meet a) b

abbrev esub {S : Traditional L} (I : Intersector S) := Extended S.D I.ext

theorem IntegratedSoundness {S : Traditional L} (I : Intersector S) (a b : Ty L) : isub I a b → esub I a b := by
  sorry

def IntegratedDecidability {S : Traditional L} (I : Intersector S) (a b : Ty L) : Decidable (isub I a b) := by
  sorry

theorem IntegratedCompleteness {S : Traditional L} (I : Intersector S) (a b : Ty L) : esub I a b → isub I a b := by
  sorry

def DecidabilityOfExtendedSubtyping {S : Traditional L} (I : Intersector S) (a b : Ty L) : Decidable (esub I a b) := by
  sorry

end IntegratedSubtyping
