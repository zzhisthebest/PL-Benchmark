namespace DSub
abbrev Atom := Nat
-- Finite sets as characteristic bits, ending at the greatest member.
inductive Bits where
  | last
  | next (bit : Bool) (tail : Bits)
abbrev Atoms := Option Bits
def emp : Atoms := none
def oneBits : Nat → Bits
  | 0 => .last
  | n+1 => .next false (oneBits n)
def one (x : Atom) : Atoms := some (oneBits x)
def joinBits : Bits → Bits → Bits
  | .last, .last => .last
  | .last, .next _ bs => .next true bs
  | .next _ as, .last => .next true as
  | .next a as, .next b bs => .next (a || b) (joinBits as bs)
def union : Atoms → Atoms → Atoms
  | none, s | s, none => s
  | some a, some b => some (joinBits a b)
def bitAt : Bits → Nat → Bool
  | .last, 0 => true
  | .last, _+1 => false
  | .next b _, 0 => b
  | .next _ bs, n+1 => bitAt bs n
def hasBit : Atoms → Nat → Bool
  | none, _ => false
  | some bs, n => bitAt bs n
instance : Membership Atom Atoms := ⟨fun s x => hasBit s x = true⟩
instance (x : Atom) (s : Atoms) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (hasBit s x = true))
def subset (a b : Atoms) := ∀ x, x ∈ a → x ∈ b
inductive avar where
  | bound (i : Nat) | free (x : Atom)
inductive typ where
  | top | bot | sel (v : avar) | all (t u : typ) | bnd (s u : typ)
abbrev env := List (Atom × typ)
inductive lcA : Nat → avar → Prop where
  | bound : n < m → lcA m (.bound n)
  | free : lcA n (.free x)
inductive lcT : Nat → typ → Prop where
  | top : lcT n .top
  | bot : lcT n .bot
  | sel : lcA n x → lcT n (.sel x)
  | all : lcT n t → lcT (n+1) u → lcT n (.all t u)
  | bnd : lcT n s → lcT n u → lcT n (.bnd s u)
def openA (k x : Nat) : avar → avar
  | .bound i => if k = i then .free x else .bound i
  | .free y => .free y
def openRec (k x : Nat) : typ → typ
  | .top => .top
  | .bot => .bot
  | .sel v => .sel (openA k x v)
  | .all t u => .all (openRec k x t) (openRec (k+1) x u)
  | .bnd s u => .bnd (openRec k x s) (openRec k x u)
def openTy := openRec 0
def fvA : avar → Atoms
  | .bound _ => emp
  | .free x => one x
def fv : typ → Atoms
  | .sel x => fvA x
  | .all t u => union (fv t) (fv u)
  | .bnd t u => union (fv t) (fv u)
  | .top => emp
  | .bot => emp
def dom : env → Atoms
  | [] => emp
  | (x,_)::g => union (one x) (dom g)
def fvValues : env → Atoms
  | [] => emp
  | (_,t)::g => union (fvValues g) (fv t)
def fvEnv (g : env) := union (dom g) (fvValues g)
inductive wf_env : env → Prop where
  | nil : wf_env []
  | cons : x ∉ union (fv t) (fvEnv g) → subset (fv t) (dom g) →
      wf_env g → lcT 0 t → wf_env ((x,t)::g)
def isSel : typ → Prop
  | .sel _ => True
  | .top => False
  | .bot => False
  | .all _ _ => False
  | .bnd _ _ => False

inductive revealing : env → typ → env → typ → Prop where
  | stop : ¬ isSel t → revealing g t g t
  | top : revealing g t [] .top
  | bot : revealing g₁ t g' .bot → revealing (g₂ ++ (x,t)::g₁) (.sel (.free x)) [] .bot
  | bnd : revealing g₁ t g' (.bnd l u) → revealing g' u g'' u' →
      revealing (g₂ ++ (x,t)::g₁) (.sel (.free x)) g'' u'
inductive upcast : env → avar → env → typ → Prop where
  | top : upcast g x [] .top
  | bot : revealing g₁ t g' .bot → upcast (g₂ ++ (x,t)::g₁) (.free x) [] .bot
  | bnd : revealing g₁ t g' (.bnd l u) → upcast (g₂ ++ (x,t)::g₁) (.free x) g' u
inductive downcast : env → avar → env → typ → Prop where
  | bot : downcast g x [] .bot
  | top : revealing g₁ t g' .bot → downcast (g₂ ++ (x,t)::g₁) (.free x) [] .top
  | bnd : revealing g₁ t g' (.bnd l u) → downcast (g₂ ++ (x,t)::g₁) (.free x) g' l

inductive stareat : Atoms → env → typ → typ → env → Prop where
  | bot : stareat L g₁ .bot t g₂
  | top : stareat L g₁ t .top g₂
  | refl : stareat L g₁ (.sel x) (.sel x) g₂
  | left : upcast g₁ x g' t → stareat L g' t u g₂ → stareat L g₁ (.sel x) u g₂
  | right : downcast g₂ x g' u → stareat L g₁ t u g' → stareat L g₁ t (.sel x) g₂
  | all : x ∉ union (fvEnv g₁) (union (fv t₁) (union (fv t₂)
        (union (fv u₁) (union (fv u₂) (union (fvEnv g₂) L))))) →
      stareat L g₂ t₂ t₁ g₁ →
      stareat (union L (union (one x) (fv t₂))) ((x,t₁)::g₁) (openTy x u₁) (openTy x u₂) ((x,t₂)::g₂) →
      stareat L g₁ (.all t₁ u₁) (.all t₂ u₂) g₂
  | bnd : stareat L g₂ s₂ s₁ g₁ → stareat L g₁ u₁ u₂ g₂ →
      stareat L g₁ (.bnd s₁ u₁) (.bnd s₂ u₂) g₂

inductive subtysk : Atoms → env → typ → typ → env → Prop where
  | refl : subtysk L g₁ (.sel x) (.sel x) g₂
  | top : subtysk L g₁ t .top g₂
  | bot : subtysk L g₁ .bot t g₂
  | bnd : subtysk L g₂ s t₁ g₁ → subtysk L g₁ t₂ u g₂ →
      subtysk L g₁ (.bnd t₁ t₂) (.bnd s u) g₂
  | all : x ∉ union (fvEnv g₁) (union (fv t₁) (union (fv t₂)
        (union (fv u₁) (union (fv u₂) (union (fvEnv g₂) L))))) →
      subtysk L g₂ t₂ t₁ g₁ →
      subtysk (union L (union (one x) (fv t₂))) ((x,t₁)::g₁) (openTy x u₁) (openTy x u₂) ((x,t₂)::g₂) →
      subtysk L g₁ (.all t₁ u₁) (.all t₂ u₂) g₂
  | sel1 : (x,t) ∈ g₂ → subtysk L g₂ t (.bnd s .top) g₁ → subtysk L g₁ s (.sel (.free x)) g₂
  | sel2 : (x,t) ∈ g₁ → subtysk L g₁ t (.bnd .bot u) g₂ → subtysk L g₁ (.sel (.free x)) u g₂

theorem subtysk_equiv_stareat : ∀ L g₁ s u g₂, wf_env g₁ → wf_env g₂ →
    subset (fv s) (dom g₁) → lcT 0 s → subset (fv u) (dom g₂) → lcT 0 u →
    (subtysk (union L (union (fvEnv g₁) (union (fvEnv g₂) (union (fv s) (fv u))))) g₁ s u g₂ ↔
     stareat (union L (union (fvEnv g₁) (union (fvEnv g₂) (union (fv s) (fv u))))) g₁ s u g₂) := by sorry
end DSub
