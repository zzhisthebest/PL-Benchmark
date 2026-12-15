namespace KernelFsub

abbrev Atom := Nat

inductive Typ where
  | nat | top
  | bvar (j : Nat) | fvar (x : Atom)
  | arrow (a b : Typ) | all (a b : Typ) | mu (a : Typ)
  | label (x : Atom) (a : Typ)
  | rnil | rcons (x : Atom) (a b : Typ)

def openRec (k : Nat) (u : Typ) : Typ → Typ
  | .nat => .nat
  | .top => .top
  | .bvar j => if k = j then u else .bvar j
  | .fvar x => .fvar x
  | .arrow a b => .arrow (openRec k u a) (openRec k u b)
  | .all a b => .all (openRec k u a) (openRec (k+1) u b)
  | .mu a => .mu (openRec (k+1) u a)
  | .label x a => .label x (openRec k u a)
  | .rnil => .rnil
  | .rcons x a b => .rcons x (openRec k u a) (openRec k u b)

def openTT (t u : Typ) := openRec 0 u t

inductive RtType : Typ → Prop where
  | nil : RtType .rnil
  | cons : RtType (.rcons x a b)

inductive Binding where
  | sub (a : Typ) | typ (a : Typ)

abbrev Env := List (Atom × Binding)

def tlookup (key : Atom) : Typ → Option Typ
  | .rcons x a b => if x = key then some a else tlookup key b
  | .nat | .top | .bvar _ | .fvar _ | .arrow _ _ | .all _ _ | .mu _ | .label _ _ | .rnil => none

def labels : Typ → List Atom
  | .rcons x _ b => x :: labels b
  | .nat | .top | .bvar _ | .fvar _ | .arrow _ _ | .all _ _ | .mu _ | .label _ _ | .rnil => []

inductive WF : Env → Typ → Prop where
  | top : WF e .top
  | nat : WF e .nat
  | var : (x, Binding.sub u) ∈ e → WF e (.fvar x)
  | arrow : WF e a → WF e b → WF e (.arrow a b)
  | all (L : List Atom) : WF e a →
      (∀ x, x ∉ L → WF ((x, .sub a) :: e) (openTT b (.fvar x))) → WF e (.all a b)
  | recTy (L : List Atom) :
      (∀ x, x ∉ L → WF ((x, .sub .top) :: e) (openTT a (.fvar x))) →
      (∀ x, x ∉ L → WF ((x, .sub .top) :: e) (openTT a (.label x (openTT a (.fvar x))))) →
      WF e (.mu a)
  | label : WF e a → WF e (.label x a)
  | rnil : WF e .rnil
  | rcons : WF e a → WF e b → RtType b → x ∉ labels b → WF e (.rcons x a b)

inductive WfEnv : Env → Prop where
  | empty : WfEnv []
  | sub : WfEnv e → WF e t → x ∉ e.map Prod.fst → WfEnv ((x, .sub t) :: e)
  | typ : WfEnv e → WF e t → x ∉ e.map Prod.fst → WfEnv ((x, .typ t) :: e)

inductive Sub : Env → Typ → Typ → Prop where
  | nat : WfEnv e → Sub e .nat .nat
  | fvar : WfEnv e → WF e (.fvar x) → Sub e (.fvar x) (.fvar x)
  | top : WfEnv e → WF e a → Sub e a .top
  | transVar : (x, Binding.sub u) ∈ e → Sub e u t → Sub e (.fvar x) t
  | arrow : Sub e b₁ a₁ → Sub e a₂ b₂ → Sub e (.arrow a₁ a₂) (.arrow b₁ b₂)
  | all (L : List Atom) : Sub e s₁ s₂ → Sub e s₂ s₁ →
      (∀ x, x ∉ L → Sub ((x, .sub s₂) :: e) (openTT t₁ (.fvar x)) (openTT t₂ (.fvar x))) →
      Sub e (.all s₁ t₁) (.all s₂ t₂)
  | recTy (L : List Atom) :
      (∀ x, x ∉ L → WF ((x, .sub .top) :: e) (openTT a₁ (.fvar x))) →
      (∀ x, x ∉ L → WF ((x, .sub .top) :: e) (openTT a₂ (.fvar x))) →
      (∀ x, x ∉ L → Sub ((x, .sub .top) :: e)
        (openTT a₁ (.label x (openTT a₁ (.fvar x))))
        (openTT a₂ (.label x (openTT a₂ (.fvar x))))) →
      Sub e (.mu a₁) (.mu a₂)
  | label : Sub e a b → Sub e (.label x a) (.label x b)
  | rcd : WfEnv e → RtType a₁ → RtType a₂ → (∀ i, i ∈ labels a₂ → i ∈ labels a₁) →
      WF e a₁ → WF e a₂ →
      (∀ i t₁ t₂, tlookup i a₁ = some t₁ → tlookup i a₂ = some t₂ → Sub e t₁ t₂) →
      Sub e a₁ a₂

def decidability (a b : Typ) (e : Env) : Decidable (Sub e a b) := by
  sorry

end KernelFsub
