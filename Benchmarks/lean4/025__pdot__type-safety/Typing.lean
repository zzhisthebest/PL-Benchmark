import Syntax
namespace PDOT
variable {S : Signature}

abbrev Env (S : Signature) (α : Type) := List (S.Var × α)
abbrev Ctx (S : Signature) := Env S (Typ S)
abbrev Sta (S : Signature) := Env S (Val S)
def Fresh (x : S.Var) (g : Env S α) := x ∉ g.map Prod.fst
def Binds (x : S.Var) (v : α) (g : Env S α) : Prop :=
  ∃ pre post, g = pre ++ (x,v) :: post ∧ Fresh (S := S) x pre
def pvar (x : S.Var) : Path S := ⟨.f x, []⟩

mutual
  inductive RecordDec : Dec S → Prop
    | typ : RecordDec (.typ a t t)
    | trm : InertTyp t → RecordDec (.trm a t)
    | sngl : RecordDec (.trm a (.sngl p))
  inductive RecordTyp : Typ S → (Label S → Prop) → Prop
    | one : RecordDec d → l = labelOfDec d → RecordTyp (.rcd d) (fun k => k = l)
    | cons : RecordTyp t ls → RecordDec d → l = labelOfDec d → ¬ ls l →
        RecordTyp (.and t (.rcd d)) (fun k => ls k ∨ k = l)
  inductive InertTyp : Typ S → Prop
    | all : InertTyp (.all t u)
    | bnd : RecordTyp t ls → InertTyp (.bnd t)
end

inductive Inert : Ctx S → Prop
  | empty : Inert []
  | push : Inert g → InertTyp t → Fresh (S := S) x g → Inert ((x,t)::g)

mutual
  inductive TyTrm : Ctx S → Trm S → Typ S → Prop
    | var : Binds (S := S) x t g → TyTrm g (.path (pvar x)) t
    | allIntro (L : List S.Var) : (∀ z, z ∉ L → TyTrm ((z,t)::g) (open_trm z e) (open_typ z u)) →
        TyTrm g (.val (.lam t e)) (.all t u)
    | allElim : TyTrm g (.path p) (.all t u) → TyTrm g (.path q) t → TyTrm g (.app p q) (open_typ_p q u)
    | newIntro (L : List S.Var) : (∀ z, z ∉ L → TyDefs z [] ((z,open_typ z t)::g) (open_defs z ds) (open_typ z t)) →
        TyTrm g (.val (.new t ds)) (.bnd t)
    | newElim : TyTrm g (.path p) (.rcd (.trm a t)) → TyTrm g (.path (selField p a)) t
    | rcdIntro : TyTrm g (.path (selField p a)) t → TyTrm g (.path p) (.rcd (.trm a t))
    | letE (L : List S.Var) : TyTrm g e t → (∀ x, x ∉ L → TyTrm ((x,t)::g) (open_trm x f) u) → TyTrm g (.letE e f) u
    | sngl : TyTrm g (.path p) (.sngl q) → TyTrm g (.path q) t → TyTrm g (.path p) t
    | pathElim : TyTrm g (.path p) (.sngl q) → TyTrm g (.path (selField q a)) t →
        TyTrm g (.path (selField p a)) (.sngl (selField q a))
    | recIntro : TyTrm g (.path p) (open_typ_p p t) → TyTrm g (.path p) (.bnd t)
    | recElim : TyTrm g (.path p) (.bnd t) → TyTrm g (.path p) (open_typ_p p t)
    | andIntro : TyTrm g (.path p) t → TyTrm g (.path p) u → TyTrm g (.path p) (.and t u)
    | sub : TyTrm g e t → Subtyp g t u → TyTrm g e u
  inductive TyDef : S.Var → List S.TrmLabel → Ctx S → MemberDef S → Dec S → Prop
    | typ : TyDef x bs g (.typ a t) (.typ a t t)
    | all : TyTrm g (.val (.lam t e)) (.all u v) → TyDef x bs g (.trm b (.val (.lam t e))) (.trm b (.all u v))
    | new : p = (⟨.f x, bs⟩ : Path S) → tightBounds (.bnd t) →
        TyDefs x (b::bs) g (open_defs_p (selField p b) ds) (open_typ_p (selField p b) t) →
        TyDef x bs g (.trm b (.val (.new t ds))) (.trm b (.bnd t))
    | path : TyTrm g (.path q) t → TyDef x bs g (.trm b (.path q)) (.trm b (.sngl q))
  inductive TyDefs : S.Var → List S.TrmLabel → Ctx S → Defs S → Typ S → Prop
    | one : TyDef x bs g d a → TyDefs x bs g (.cons .nil d) (.rcd a)
    | cons : TyDefs x bs g ds t → TyDef x bs g d a → defsHasnt ds (labelOfDef d) →
        TyDefs x bs g (.cons ds d) (.and t (.rcd a))
  inductive Subtyp : Ctx S → Typ S → Typ S → Prop
    | top : Subtyp g t .top
    | bot : Subtyp g .bot t
    | refl : Subtyp g t t
    | trans : Subtyp g s t → Subtyp g t u → Subtyp g s u
    | and11 : Subtyp g (.and t u) t
    | and12 : Subtyp g (.and t u) u
    | and2 : Subtyp g s t → Subtyp g s u → Subtyp g s (.and t u)
    | fld : Subtyp g t u → Subtyp g (.rcd (.trm a t)) (.rcd (.trm a u))
    | typ : Subtyp g s₂ s₁ → Subtyp g t₁ t₂ → Subtyp g (.rcd (.typ a s₁ t₁)) (.rcd (.typ a s₂ t₂))
    | snglPQ : TyTrm g (.path p) (.sngl q) → TyTrm g (.path q) u → ReplTyp p q t t' → Subtyp g t t'
    | snglQP : TyTrm g (.path p) (.sngl q) → TyTrm g (.path q) u → ReplTyp q p t t' → Subtyp g t t'
    | sel2 : TyTrm g (.path p) (.rcd (.typ a s t)) → Subtyp g s (.path p a)
    | sel1 : TyTrm g (.path p) (.rcd (.typ a s t)) → Subtyp g (.path p a) t
    | all (L : List S.Var) : Subtyp g s₂ s₁ → (∀ x, x ∉ L → Subtyp ((x,s₂)::g) (open_typ x t₁) (open_typ x t₂)) →
        Subtyp g (.all s₁ t₁) (.all s₂ t₂)
end

end PDOT
