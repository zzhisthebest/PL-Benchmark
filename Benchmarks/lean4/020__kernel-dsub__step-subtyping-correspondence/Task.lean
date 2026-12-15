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

inductive exposure : env → typ → typ → Prop where
  | stop : ¬ isSel t → exposure g t t
  | top : exposure g t .top
  | bot : exposure g₁ t .bot → exposure (g₂ ++ (x,t)::g₁) (.sel (.free x)) .bot
  | bnd : exposure g₁ t (.bnd l u) → exposure g₁ u u' →
      exposure (g₂ ++ (x,t)::g₁) (.sel (.free x)) u'
inductive upcast : env → avar → typ → Prop where
  | top : upcast g x .top
  | bot : exposure g₁ t .bot → upcast (g₂ ++ (x,t)::g₁) (.free x) .bot
  | bnd : exposure g₁ t (.bnd l u) → upcast (g₂ ++ (x,t)::g₁) (.free x) u
inductive downcast : env → avar → typ → Prop where
  | bot : downcast g x .bot
  | top : exposure g₁ t .bot → downcast (g₂ ++ (x,t)::g₁) (.free x) .top
  | bnd : exposure g₁ t (.bnd l u) → downcast (g₂ ++ (x,t)::g₁) (.free x) l

inductive stp_subty : Atoms → env → typ → typ → Prop where
  | top : stp_subty L g t .top
  | bot : stp_subty L g .bot t
  | refl : stp_subty L g (.sel x) (.sel x)
  | left : upcast g x t → stp_subty L g t u → stp_subty L g (.sel x) u
  | right : downcast g x t → stp_subty L g u t → stp_subty L g u (.sel x)
  | bnd : stp_subty L g s₂ s₁ → stp_subty L g u₁ u₂ → stp_subty L g (.bnd s₁ u₁) (.bnd s₂ u₂)
  | all : x ∉ union (fvEnv g) (union (fv t) (union (fv u₁) (union (fv u₂) L))) →
      stp_subty (union L (union (one x) (fv t))) ((x,t)::g) (openTy x u₁) (openTy x u₂) →
      stp_subty L g (.all t u₁) (.all t u₂)

inductive subtykn : Atoms → env → typ → typ → Prop where
  | refl : subtykn L g (.sel x) (.sel x)
  | top : subtykn L g t .top
  | bot : subtykn L g .bot t
  | bnd : subtykn L g s t₁ → subtykn L g t₂ u → subtykn L g (.bnd t₁ t₂) (.bnd s u)
  | all : x ∉ union (fvEnv g) (union (fv t) (union (fv u₁) (union (fv u₂) L))) →
      subtykn (union L (union (one x) (fv t))) ((x,t)::g) (openTy x u₁) (openTy x u₂) →
      subtykn L g (.all t u₁) (.all t u₂)
  | sel1 : (x,t) ∈ g → subtykn L g t (.bnd s .top) → subtykn L g s (.sel (.free x))
  | sel2 : (x,t) ∈ g → subtykn L g t (.bnd .bot u) → subtykn L g (.sel (.free x)) u

theorem subtykn_equiv_stp_subty : ∀ L g s u, wf_env g →
    subset (fv s) (dom g) → lcT 0 s → subset (fv u) (dom g) → lcT 0 u →
    (subtykn L g s u ↔ stp_subty L g s u) := by sorry
end DSub
