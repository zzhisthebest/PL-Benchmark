namespace CBPV

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

structure Spec where
  Q : Type
  E : Type
  zero : Q
  one : Q
  add : Q → Q → Q
  mult : Q → Q → Q
  add_lident : ∀ a, add zero a = a
  add_rident : ∀ a, add a zero = a
  mult_lident : ∀ a, mult one a = a
  mult_rident : ∀ a, mult a one = a
  zero_rannihilates : ∀ a, mult a zero = zero
  zero_lannihilates : ∀ a, mult zero a = zero
  le : Q → Q → Prop
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  eqb : Q → Q → Bool
  eqb_eq : ∀ a b, a = b ↔ eqb a b = true
  le_addl : ∀ a b c, le a b → le (add c a) (add c b)
  le_addr : ∀ a b c, le a b → le (add a c) (add b c)
  nontrivial : one ≠ zero
  sumzero : ∀ a b, le zero (add a b) → a = zero ∧ b = zero
  prodzero : ∀ a b, mult a b = zero → a = zero ∨ b = zero
  pureEff : E
  tick : E
  effAdd : E → E → E
  eff_idL : ∀ a, effAdd pureEff a = a
  eff_idR : ∀ a, effAdd a pureEff = a
  eff_assoc : ∀ a b c, effAdd (effAdd a b) c = effAdd a (effAdd b c)

def Ix : Nat → Type
  | 0 => Empty
  | n+1 => Option (Ix n)

variable (s : Spec)
abbrev gradeVec (n : Nat) := Ix n → s.Q
def gradeAdd (a b : gradeVec s n) := fun i => s.add (a i) (b i)
def gradeScale (q : s.Q) (a : gradeVec s n) := fun i => s.mult q (a i)
def gradeLe (a b : gradeVec s n) := ∀ i, s.le (a i) (b i)
def gradeZero (n : Nat) : gradeVec s n := fun _ => s.zero
def q_or_1 (q : s.Q) := if s.eqb q s.zero then s.one else q
def scons (x : α) (f : Ix n → α) : Ix (n+1) → α 
  | none => x
  | some i => f i
def null : Ix 0 → α := Empty.elim
local infixr:65 " .: " => scons

inductive subeff (s : Spec) : s.E → s.E → Prop where
  | refl : subeff s a a
  | trans : subeff s a b → subeff s b c → subeff s a c
  | right : subeff s a b → subeff s (s.effAdd a c) (s.effAdd b c)
  | left : subeff s a b → subeff s (s.effAdd c a) (s.effAdd c b)

mutual
inductive ValTy (s : Spec) : Type where
  | VUnit : ValTy s
  | VThunk : s.E → CompTy s → ValTy s
  | VPair : ValTy s → ValTy s → ValTy s
  | VSum : ValTy s → ValTy s → ValTy s
inductive CompTy (s : Spec) : Type where
  | CAbs : s.Q → ValTy s → CompTy s → CompTy s
  | CF : s.Q → ValTy s → CompTy s
  | CPair : CompTy s → CompTy s → CompTy s 
end
open ValTy CompTy

mutual
inductive Val (s : Spec) : Nat → Type where
  | var_Val : Ix n → Val s n
  | vUnit : Val s n
  | vThunk : Comp s n → Val s n
  | vPair : Val s n → Val s n → Val s n
  | vInl : Val s n → Val s n
  | vInr : Val s n → Val s n
inductive Comp (s : Spec) : Nat → Type where
  | cAbs : s.Q → Comp s (n+1) → Comp s n
  | cApp : Comp s n → Val s n → Comp s n
  | cForce : Val s n → Comp s n
  | cSplit : s.Q → Val s n → Comp s (n+2) → Comp s n
  | cRet : s.Q → Val s n → Comp s n
  | cLet : s.Q → Comp s n → Comp s (n+1) → Comp s n
  | cPair : Comp s n → Comp s n → Comp s n
  | cFst : Comp s n → Comp s n
  | cSnd : Comp s n → Comp s n
  | cSeq : Val s n → Comp s n → Comp s n
  | cCase : s.Q → Val s n → Comp s (n+1) → Comp s (n+1) → Comp s n
  | cTick : Comp s n
  | cLet0 : Comp s n → Comp s (n+1) → Comp s n
end
open Val Comp

abbrev context (n : Nat) := Ix n → ValTy s

mutual
inductive VWt (s : Spec) : {n : Nat} → gradeVec s n → context s n → Val s n → ValTy s → Prop where
  | T_Var {n : Nat} {γ : gradeVec s n} {Γ : context s n} {i : Ix n} : γ i = s.one →
      (∀ (j : Ix n), j ≠ i → γ j = s.zero) →
      VWt s γ Γ (var_Val i) (Γ i)
  | T_Thunk {n : Nat} {γ : gradeVec s n} {Γ : context s n} {M B ϕ} : CWt s γ Γ M B ϕ →
      VWt s γ Γ (vThunk M) (VThunk ϕ B)
  | T_Unit {n : Nat} {γ : gradeVec s n} {Γ : context s n} : γ = (gradeZero s n) →
      VWt s γ Γ vUnit VUnit
  | T_VPair {n : Nat} {γ : gradeVec s n} {Γ : context s n} {V1 V2 A1 A2 γ1 γ2} : VWt s γ1 Γ V1 A1 →
      VWt s γ2 Γ V2 A2 →
      γ = (gradeAdd s γ1 γ2) →
      VWt s γ Γ (vPair V1 V2) (VPair A1 A2)
  | T_Inl {n : Nat} {γ : gradeVec s n} {Γ : context s n} {V A1 A2} : VWt s γ Γ V A1 →
      VWt s γ Γ (vInl V) (VSum A1 A2)
  | T_Inr {n : Nat} {γ : gradeVec s n} {Γ : context s n} {V A1 A2} : VWt s γ Γ V A2 →
      VWt s γ Γ (vInr V) (VSum A1 A2)
  | T_VSub {n : Nat} {γ : gradeVec s n} {Γ : context s n} {V A γ'} : VWt s γ' Γ V A →
      gradeLe s γ γ' →
      VWt s γ Γ V A
inductive CWt (s : Spec) : {n : Nat} → gradeVec s n → context s n → Comp s n → CompTy s → s.E → Prop where
  | T_Abs {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q q' M A B ϕ} : CWt s (q .: γ) (A .: Γ) M B ϕ →
      s.le q' q →
      CWt s γ Γ (cAbs q M) (CAbs q' A B) ϕ
  | T_App {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q M V A B γ1 γ2 ϕ} : CWt s γ1 Γ M (CAbs q A B) ϕ →
      VWt s γ2 Γ V A →
      γ = (gradeAdd s γ1 (gradeScale s q γ2)) →
      CWt s γ Γ (cApp M V) B ϕ
  | T_Force {n : Nat} {γ : gradeVec s n} {Γ : context s n} {V B ϕ} : VWt s γ Γ V (VThunk ϕ B) →
      CWt s γ Γ (cForce V) B ϕ
  | T_Split {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q V N A1 A2 B γ1 γ2 ϕ} : VWt s γ1 Γ V (VPair A1 A2) →
      CWt s (q .: (q .: γ2)) (A1 .: (A2 .: Γ)) N B ϕ →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      CWt s γ Γ (cSplit q V N) B ϕ
  | T_Ret {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q V A γ1 ϕ} : VWt s γ1 Γ V A →
      γ = (gradeScale s q γ1) →
      ϕ = s.pureEff →
      CWt s γ Γ (cRet q V) (CF q A) ϕ
  | T_Let {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q1 q2 q' M N A B γ1 γ2 ϕ1 ϕ2 ϕ} : q' = q_or_1 s q2 →
      CWt s γ1 Γ M (CF q1 A) ϕ1 →
      CWt s ((s.mult q1 q') .: γ2) (A .: Γ) N B ϕ2 →
      γ = (gradeAdd s (gradeScale s q' γ1) γ2) →
      ϕ = s.effAdd ϕ1 ϕ2 →
      CWt s γ Γ (cLet q2 M N) B ϕ
  | T_CPair {n : Nat} {γ : gradeVec s n} {Γ : context s n} {M1 M2 B1 B2 ϕ} : CWt s γ Γ M1 B1 ϕ →
      CWt s γ Γ M2 B2 ϕ →
      CWt s γ Γ (cPair M1 M2) (CPair B1 B2) ϕ
  | T_Fst {n : Nat} {γ : gradeVec s n} {Γ : context s n} {M B1 B2 ϕ} : CWt s γ Γ M (CPair B1 B2) ϕ →
      CWt s γ Γ (cFst M) B1 ϕ
  | T_Snd {n : Nat} {γ : gradeVec s n} {Γ : context s n} {M B1 B2 ϕ} : CWt s γ Γ M (CPair B1 B2) ϕ →
      CWt s γ Γ (cSnd M) B2 ϕ
  | T_Seq {n : Nat} {γ : gradeVec s n} {Γ : context s n} {V N B γ1 γ2 ϕ} : VWt s γ1 Γ V VUnit →
      CWt s γ2 Γ N B ϕ →
      γ = (gradeAdd s γ1 γ2) →
      CWt s γ Γ (cSeq V N) B ϕ
  | T_Case {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q V M1 M2 A1 A2 B γ1 γ2 ϕ} : VWt s γ1 Γ V (VSum A1 A2) →
      CWt s (q .: γ2) (A1 .: Γ) M1 B ϕ →
      CWt s (q .: γ2) (A2 .: Γ) M2 B ϕ →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      s.le q s.one →
      CWt s γ Γ (cCase q V M1 M2) B ϕ
  | T_Tick {n : Nat} {γ : gradeVec s n} {Γ : context s n} {ϕ} : γ = (gradeZero s n) →
      ϕ = s.tick →
      CWt s γ Γ cTick (CF s.one VUnit) ϕ
  | T_CSub {n : Nat} {γ : gradeVec s n} {Γ : context s n} {M B γ' ϕ} : CWt s γ' Γ M B ϕ →
      gradeLe s γ γ' →
      CWt s γ Γ M B ϕ
  | T_SubEff {n : Nat} {γ : gradeVec s n} {Γ : context s n} {M B ϕ ϕ'} : CWt s γ Γ M B ϕ →
      subeff s ϕ ϕ' →
      CWt s γ Γ M B ϕ'
  | T_LetZero {n : Nat} {γ : gradeVec s n} {Γ : context s n} {q1 M N A B γ1 γ2 ϕ2 ϕ} : CWt s γ1 Γ M (CF q1 A) s.pureEff →
      CWt s (s.zero .: γ2) (A .: Γ) N B ϕ2 →
      γ = γ2 →
      ϕ = ϕ2 →
      CWt s γ Γ (cLet0 M N) B ϕ
end

inductive VClos (s : Spec) where
  | VClosUnit
  | VClosThunk (m : Nat) (γ : gradeVec s m) (ρ : Ix m → VClos s) (M : Comp s m)
  | VClosPair (a b : VClos s)
  | VClosInl (a : VClos s)
  | VClosInr (b : VClos s)
  | JUNK
open VClos
abbrev env (n : Nat) := Ix n → VClos s
inductive CClos (s : Spec) where
  | CClosRet (q : s.Q) (w : VClos s)
  | CClosAbs (m : Nat) (q : s.Q) (γ : gradeVec s m) (ρ : env s m) (M : Comp s (m+1))
  | CClosPair (m : Nat) (γ : gradeVec s m) (ρ : env s m) (M N : Comp s m)
open CClos

inductive EvalVal (s : Spec) : {n : Nat} → gradeVec s n → env s n → Val s n → VClos s → Prop where
  | E_Var {n : Nat} {γ : gradeVec s n} {ρ : env s n} {i W} : W = ρ i →
      γ i = s.one →
      (∀ (j : Ix n), j ≠ i → γ j = s.zero) →
      EvalVal s γ ρ (var_Val i) W
  | E_Unit {n : Nat} {γ : gradeVec s n} {ρ : env s n} : γ = (gradeZero s n) →
      EvalVal s γ ρ (vUnit) VClosUnit
  | E_Thunk {n : Nat} {γ : gradeVec s n} {ρ : env s n} {M γ'} : γ = γ' →
      EvalVal s γ ρ (vThunk M) (VClosThunk n γ' ρ M)
  | E_VPair {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V1 V2 W1 W2 γ1 γ2} : EvalVal s γ1 ρ V1 W1 →
      EvalVal s γ2 ρ V2 W2 →
      γ = (gradeAdd s γ1 γ2) →
      EvalVal s γ ρ (vPair V1 V2) (VClosPair W1 W2)
  | E_Inl {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V W} : EvalVal s γ ρ V W →
      EvalVal s γ ρ (vInl V) (VClosInl W)
  | E_Inr {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V W} : EvalVal s γ ρ V W →
      EvalVal s γ ρ (vInr V) (VClosInr W)
  | E_VSub {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V W γ'} : EvalVal s γ' ρ V W →
      gradeLe s γ γ' →
      EvalVal s γ ρ V W

inductive EvalComp (s : Spec) : {n : Nat} → gradeVec s n → env s n → Comp s n → CClos s → s.E → Prop where
  | E_Abs {n : Nat} {γ : gradeVec s n} {ρ : env s n} {q q' M ϕ} : s.le q' q →
      ϕ = s.pureEff →
      EvalComp s γ ρ (cAbs q M) (CClosAbs n q' γ ρ M) ϕ
  | E_CPair {n : Nat} {γ : gradeVec s n} {ρ : env s n} {M1 M2 ϕ} : ϕ = s.pureEff →
      EvalComp s γ ρ (cPair M1 M2) (CClosPair n γ ρ M1 M2) ϕ
  | E_AppAbs {n : Nat} {γ : gradeVec s n} {ρ : env s n} {m q M M' V T W γ' γ1 γ2 ρ' ϕ1 ϕ2 ϕ} : EvalComp s γ1 ρ M (CClosAbs m q γ' ρ' M') ϕ1 →
      EvalVal s γ2 ρ V W →
      EvalComp s (q .: γ') (W .: ρ') M' T ϕ2 →
      γ = (gradeAdd s γ1 (gradeScale s q γ2)) →
      q ≠ s.zero →
      ϕ = s.effAdd ϕ1 ϕ2 →
      EvalComp s γ ρ (cApp M V) T ϕ
  | E_Split {n : Nat} {γ : gradeVec s n} {ρ : env s n} {q V N W1 W2 T γ1 γ2 ϕ} : EvalVal s γ1 ρ V (VClosPair W1 W2) →
      EvalComp s (q .: (q .: γ2)) (W1 .: (W2 .: ρ)) N T ϕ →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      q ≠ s.zero →
      EvalComp s γ ρ (cSplit q V N) T ϕ
  | E_Ret {n : Nat} {γ : gradeVec s n} {ρ : env s n} {q V W γ' ϕ} : EvalVal s γ' ρ V W →
      γ = (gradeScale s q γ') →
      q ≠ s.zero →
      ϕ = s.pureEff →
      EvalComp s γ ρ (cRet q V) (CClosRet q W) ϕ
  | E_LetRet {n : Nat} {γ : gradeVec s n} {ρ : env s n} {q1 q2 q' M N W T γ1 γ2 ϕ1 ϕ2 ϕ} : q' = q_or_1 s q2 →
      EvalComp s γ1 ρ M (CClosRet q1 W) ϕ1 →
      EvalComp s (s.mult q1 q' .: γ2) (W .: ρ) N T ϕ2 →
      γ = (gradeAdd s (gradeScale s q' γ1) γ2) →
      ϕ = s.effAdd ϕ1 ϕ2 →
      EvalComp s γ ρ (cLet q2 M N) T ϕ
  | E_ForceThunk {n : Nat} {γ : gradeVec s n} {ρ : env s n} {m V M T γ' ρ' ϕ} : EvalVal s γ ρ V (VClosThunk m γ' ρ' M) →
      EvalComp s γ' ρ' M T ϕ →
      EvalComp s γ ρ (cForce V) T ϕ
  | E_Fst {n : Nat} {γ : gradeVec s n} {ρ : env s n} {m M M1 M2 T γ' ρ' ϕ1 ϕ2 ϕ} : EvalComp s γ ρ M (CClosPair m γ' ρ' M1 M2) ϕ1 →
      EvalComp s γ' ρ' M1 T ϕ2 →
      ϕ = s.effAdd ϕ1 ϕ2 →
      EvalComp s γ ρ (cFst M) T ϕ
  | E_Snd {n : Nat} {γ : gradeVec s n} {ρ : env s n} {m M M1 M2 T γ' ρ' ϕ1 ϕ2 ϕ} : EvalComp s γ ρ M (CClosPair m γ' ρ' M1 M2) ϕ1 →
      EvalComp s γ' ρ' M2 T ϕ2 →
      ϕ = s.effAdd ϕ1 ϕ2 →
      EvalComp s γ ρ (cSnd M) T ϕ
  | E_Seq {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V N T γ1 γ2 ϕ} : EvalVal s γ1 ρ V VClosUnit →
      EvalComp s γ2 ρ N T ϕ →
      γ = (gradeAdd s γ1 γ2) →
      EvalComp s γ ρ (cSeq V N) T ϕ
  | E_Casel {n : Nat} {γ : gradeVec s n} {ρ : env s n} {q V M1 M2 W T γ1 γ2 ϕ} : EvalVal s γ1 ρ V (VClosInl W) →
      EvalComp s (q .: γ2) (W .: ρ) M1 T ϕ →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      s.le q s.one →
      EvalComp s γ ρ (cCase q V M1 M2) T ϕ
  | E_Caser {n : Nat} {γ : gradeVec s n} {ρ : env s n} {q V M1 M2 W T γ1 γ2 ϕ} : EvalVal s γ1 ρ V (VClosInr W) →
      EvalComp s (q .: γ2) (W .: ρ) M2 T ϕ →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      s.le q s.one →
      EvalComp s γ ρ (cCase q V M1 M2) T ϕ
  | E_AppAbsZero {n : Nat} {γ : gradeVec s n} {ρ : env s n} {m M M' V T ρ' γ1 ϕ1 ϕ2 ϕ} : EvalComp s γ ρ M (CClosAbs m s.zero γ1 ρ' M') ϕ1 →
      EvalComp s (s.zero .: γ1) (JUNK .: ρ') M' T ϕ2 →
      ϕ = s.effAdd ϕ1 ϕ2 →
      EvalComp s γ ρ (cApp M V) T ϕ
  | E_SplitZero {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V N T ϕ} : EvalComp s (s.zero .: (s.zero .: γ)) (JUNK .: (JUNK .: ρ)) N T ϕ →
      EvalComp s γ ρ (cSplit s.zero V N) T ϕ
  | E_RetZero {n : Nat} {γ : gradeVec s n} {ρ : env s n} {V ϕ} : γ = (gradeZero s n) →
      ϕ = s.pureEff →
      EvalComp s γ ρ (cRet s.zero V) (CClosRet s.zero JUNK) ϕ
  | E_Tick {n : Nat} {γ : gradeVec s n} {ρ : env s n} {ϕ} : γ = (gradeZero s n) →
      ϕ = s.tick →
      EvalComp s γ ρ cTick (CClosRet s.one VClosUnit) s.tick
  | E_CSub {n : Nat} {γ : gradeVec s n} {ρ : env s n} {M T γ' ϕ} : EvalComp s γ' ρ M T ϕ →
      gradeLe s γ γ' →
      EvalComp s γ ρ M T ϕ
  | E_LetRetZero {n : Nat} {γ : gradeVec s n} {ρ : env s n} {M N T γ' ϕ} : EvalComp s (s.zero .: γ') (JUNK .: ρ) N T ϕ →
      γ = γ' →
      EvalComp s γ ρ (cLet0 M N) T ϕ

theorem soundness :
    (∀ (V : Val s 0) A, VWt s null null V A → ∃ W, EvalVal s null null V W) ∧
    (∀ (M : Comp s 0) q A ϕ, CWt s null null M (CF q A) ϕ →
      ∃ T ϕ₁, EvalComp s null null M T ϕ₁ ∧ subeff s ϕ₁ ϕ) := by
  sorry

end CBPV
