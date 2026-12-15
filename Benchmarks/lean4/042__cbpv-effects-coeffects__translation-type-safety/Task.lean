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

def upRen (f : Ix m → Ix n) : Ix (m+1) → Ix (n+1)
  | none => none
  | some i => some (f i)

mutual
def ren_Val {s : Spec} {m n : Nat} (f : Ix m → Ix n) (t : Val s m) : Val s n :=
  match t with
  | .var_Val s => var_Val (f s)
  | .vUnit  => vUnit
  | .vThunk s0 => vThunk ((ren_Comp f) s0)
  | .vPair s0 s1 => vPair ((ren_Val f) s0) ((ren_Val f) s1)
  | .vInl s0 => vInl ((ren_Val f) s0)
  | .vInr s0 => vInr ((ren_Val f) s0)
termination_by structural t
def ren_Comp {s : Spec} {m n : Nat} (f : Ix m → Ix n) (t : Comp s m) : Comp s n :=
  match t with
  | .cAbs s0 s1 => cAbs s0 ((ren_Comp (upRen f)) s1)
  | .cApp s0 s1 => cApp ((ren_Comp f) s0) ((ren_Val f) s1)
  | .cForce s0 => cForce ((ren_Val f) s0)
  | .cSplit s0 s1 s2 => cSplit s0 ((ren_Val f) s1) ((ren_Comp (upRen (upRen f))) s2)
  | .cRet s0 s1 => cRet s0 ((ren_Val f) s1)
  | .cLet s0 s1 s2 => cLet s0 ((ren_Comp f) s1) ((ren_Comp (upRen f)) s2)
  | .cPair s0 s1 => cPair ((ren_Comp f) s0) ((ren_Comp f) s1)
  | .cFst s0 => cFst ((ren_Comp f) s0)
  | .cSnd s0 => cSnd ((ren_Comp f) s0)
  | .cSeq s0 s1 => cSeq ((ren_Val f) s0) ((ren_Comp f) s1)
  | .cCase s0 s1 s2 s3 => cCase s0 ((ren_Val f) s1) ((ren_Comp (upRen f)) s2) ((ren_Comp (upRen f)) s3)
  | .cTick  => cTick
  | .cLet0 s0 s1 => cLet0 ((ren_Comp f) s0) ((ren_Comp (upRen f)) s1)
termination_by structural t
end

namespace CBN
inductive Tm (s : Spec) : Nat → Type where
  | var_Tm : Ix n → Tm s n
  | abs : s.Q → Tm s (n+1) → Tm s n
  | app : Tm s n → Tm s n → Tm s n
  | unit : Tm s n
  | seqTm : Tm s n → Tm s n → Tm s n
  | inl : Tm s n → Tm s n
  | inr : Tm s n → Tm s n
  | prod : Tm s n → Tm s n → Tm s n
  | fst : Tm s n → Tm s n
  | snd : Tm s n → Tm s n
  | caseTm : s.Q → Tm s n → Tm s (n+1) → Tm s (n+1) → Tm s n
  | box : s.Q → Tm s n → Tm s n
  | unbox : s.Q → Tm s n → Tm s (n+1) → Tm s n
  | ret : Tm s n → Tm s n
  | bindTm : s.Q → Tm s n → Tm s (n+1) → Tm s n
  | coerce : Tm s n → Tm s n
  | tickT : Tm s n
open Tm
inductive Ty (s : Spec) : Type where
  | unitTy : Ty s
  | sumTy : Ty s → Ty s → Ty s
  | With : Ty s → Ty s → Ty s
  | Abs : s.Q → Ty s → Ty s → Ty s
  | Box : s.Q → Ty s → Ty s
  | Mon : s.E → Ty s → Ty s 
open Ty

abbrev contextL (n : Nat) := Ix n → Ty s
inductive Wt (s : Spec) : {n : Nat} → gradeVec s n → contextL s n → Tm s n → Ty s → Prop where
  | T_var {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {i} : γ i = s.one →
      (∀ (j : Ix n), j ≠ i → γ j = s.zero) →
      Wt s γ Γ (var_Tm i) (Γ i)
  | T_abs {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q q' e T1 T2} : Wt s (q .: γ) (T1 .: Γ) e T2 →
      s.le q' q →
      Wt s γ Γ (abs q e) (Abs q' T1 T2)
  | T_app {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q e1 e2 T1 T2 γ1 γ2} : Wt s γ1 Γ e1 (Abs q T1 T2) →
      Wt s γ2 Γ e2 T1 →
      γ = (gradeAdd s γ1 (gradeScale s q γ2)) →
      Wt s γ Γ (app e1 e2) T2
  | T_unit {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} : γ = (gradeZero s n) →
      Wt s γ Γ unit unitTy
  | T_seq {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e1 e2 T γ1 γ2} : Wt s γ1 Γ e1 unitTy →
      Wt s γ2 Γ e2 T →
      γ = (gradeAdd s γ1 γ2) →
      Wt s γ Γ (seqTm e1 e2) T
  | T_inl {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T1 T2} : Wt s γ Γ e T1 →
      Wt s γ Γ (inl e) (sumTy T1 T2)
  | T_inr {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T1 T2} : Wt s γ Γ e T2 →
      Wt s γ Γ (inr e) (sumTy T1 T2)
  | T_prod {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e1 e2 T1 T2} : Wt s γ Γ e1 T1 →
      Wt s γ Γ e2 T2 →
      Wt s γ Γ (prod e1 e2) (With T1 T2)
  | T_fst {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T1 T2} : Wt s γ Γ e (With T1 T2) →
      Wt s γ Γ (fst e) T1
  | T_snd {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T1 T2} : Wt s γ Γ e (With T1 T2) →
      Wt s γ Γ (snd e) T2
  | T_case {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q e e1 e2 T1 T2 T γ1 γ2} : Wt s γ1 Γ e (sumTy T1 T2) →
      Wt s (q .: γ2) (T1 .: Γ) e1 T →
      Wt s (q .: γ2) (T2 .: Γ) e2 T →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      s.le q s.one →
      Wt s γ Γ (caseTm q e e1 e2) T
  | T_box {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q e T γ1} : Wt s γ1 Γ e T →
      γ = (gradeScale s q γ1) →
      Wt s γ Γ (box q e) (Box q T)
  | T_unbox {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q1 q2 q2' e1 e2 T1 T2 γ1 γ2} : q2' = q_or_1 s q2 →
      Wt s γ1 Γ e1 (Box q1 T1) →
      Wt s ((s.mult q1 q2') .: γ2) (T1 .: Γ) e2 T2 →
      γ = (gradeAdd s (gradeScale s q2' γ1) γ2) →
      Wt s γ Γ (unbox q2 e1 e2) T2
  | T_sub {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T γ'} : Wt s γ' Γ e T →
      gradeLe s γ γ' →
      Wt s γ Γ e T
  | T_ret {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T} : Wt s γ Γ e T →
      Wt s γ Γ (ret e) (Mon s.pureEff T)
  | T_bind {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q' q e1 e2 T1 T2 γ1 γ2 ϕ1 ϕ2 ϕ} : q' = q_or_1 s q →
      Wt s γ1 Γ e1 (Mon ϕ1 T1) →
      Wt s (q' .: γ2) (T1 .: Γ) e2 (Mon ϕ2 T2) →
      γ = (gradeAdd s (gradeScale s q' γ1) γ2) →
      s.effAdd ϕ1 ϕ2 = ϕ →
      Wt s γ Γ (bindTm q e1 e2) (Mon ϕ T2)
  | T_coerce {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T ϕ ϕ'} : Wt s γ Γ e (Mon ϕ T) →
      subeff s ϕ ϕ' →
      Wt s γ Γ (coerce e) (Mon ϕ' T)
  | T_tickT {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} : γ = (gradeZero s n) →
      Wt s γ Γ tickT (Mon s.tick unitTy)

def translateType (s : Spec) : Ty s → CompTy s
  | .unitTy => CF s.one VUnit
  | .sumTy T1 T2 => CF s.one (VSum (VThunk s.pureEff (translateType s T1)) (VThunk s.pureEff (translateType s T2)))
  | .Abs q T1 T2 => CAbs q (VThunk s.pureEff (translateType s T1)) (translateType s T2)
  | .Box q T => CF q (VThunk s.pureEff (translateType s T))
  | .With T1 T2 => CPair (translateType s T1) (translateType s T2)
  | .Mon ϕ T => CF s.one (VThunk ϕ (CF s.one (VThunk s.pureEff (translateType s T))))

def translateTerm (s : Spec) {n : Nat} : Tm s n → Comp s n
  | .var_Tm i => cForce (var_Val i)
  | .abs q e => cAbs q (translateTerm s e)
  | .app e1 e2 => cApp (translateTerm s e1) (vThunk (translateTerm s e2))
  | .unit => cRet s.one vUnit
  | .seqTm e1 e2 => cLet s.one (translateTerm s e1) (cSeq (var_Val none) ((ren_Comp some) (translateTerm s e2)))
  | .prod e1 e2 => cPair (translateTerm s e1) (translateTerm s e2)
  | .fst e => cFst (translateTerm s e)
  | .snd e => cSnd (translateTerm s e)
  | .inl e => cRet s.one (vInl (vThunk (translateTerm s e)))
  | .inr e => cRet s.one (vInr (vThunk (translateTerm s e)))
  | .caseTm q e e1 e2 => cLet q (translateTerm s e) (cCase q (var_Val none) ((ren_Comp (upRen some)) (translateTerm s e1)) ((ren_Comp (upRen some)) (translateTerm s e2)))
  | .box q e => cRet q (vThunk (translateTerm s e))
  | .unbox q e1 e2 => cLet q (translateTerm s e1) (translateTerm s e2)
  | .ret e => cRet s.one (vThunk (cRet s.one (vThunk (translateTerm s e))))
  | .bindTm q' e1 e2 => let q := q_or_1 s q'; cRet s.one (vThunk (cLet q (cLet s.one (translateTerm s e1) (cForce (var_Val none))) (cLet s.one (translateTerm s e2) (cForce (var_Val none)))))
  | .coerce e => cRet s.one (vThunk (cLet s.one (translateTerm s e) (cForce (var_Val none))))
  | .tickT => cRet s.one (vThunk (cLet s.one cTick (cRet s.one (vThunk (cRet s.one (var_Val none))))))

def translateContext {n} (Γ : contextL s n) : context s n :=
  fun i => VThunk s.pureEff (translateType s (Γ i))

end CBN

namespace CBV
inductive Tm (s : Spec) : Nat → Type where
  | var_Tm : Ix n → Tm s n
  | abs : s.Q → Tm s (n+1) → Tm s n
  | app : s.Q → Tm s n → Tm s n → Tm s n
  | unit : Tm s n
  | seqTm : Tm s n → Tm s n → Tm s n
  | pair : Tm s n → Tm s n → Tm s n
  | split : s.Q → Tm s n → Tm s (n+2) → Tm s n
  | inl : Tm s n → Tm s n
  | inr : Tm s n → Tm s n
  | caseTm : s.Q → Tm s n → Tm s (n+1) → Tm s (n+1) → Tm s n
  | box : s.Q → Tm s n → Tm s n
  | unbox : s.Q → Tm s n → Tm s (n+1) → Tm s n
  | ret : Tm s n → Tm s n
  | bindTm : s.Q → Tm s n → Tm s (n+1) → Tm s n
  | coerce : Tm s n → Tm s n
  | tickT : Tm s n
open Tm
inductive Ty (s : Spec) : Type where
  | unitTy : Ty s
  | Pair : Ty s → Ty s → Ty s
  | sumTy : Ty s → Ty s → Ty s
  | Abs : s.Q → Ty s → Ty s → Ty s
  | Box : s.Q → Ty s → Ty s
  | Mon : s.E → Ty s → Ty s 
open Ty

abbrev contextL (n : Nat) := Ix n → Ty s
inductive Wt (s : Spec) : {n : Nat} → gradeVec s n → contextL s n → Tm s n → Ty s → Prop where
  | T_var {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {i} : γ i = s.one →
      (∀ (j : Ix n), j ≠ i → γ j = s.zero) →
      Wt s γ Γ (var_Tm i) (Γ i)
  | T_abs {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q q' e T1 T2} : Wt s (q .: γ) (T1 .: Γ) e T2 →
      s.le q' q →
      Wt s γ Γ (abs q e) (Abs q' T1 T2)
  | T_app {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q q' e1 e2 T1 T2 γ1 γ2} : q' = q_or_1 s q →
      Wt s γ1 Γ e1 (Abs q' T1 T2) →
      Wt s γ2 Γ e2 T1 →
      γ = (gradeAdd s γ1 (gradeScale s q' γ2)) →
      Wt s γ Γ (app q e1 e2) T2
  | T_unit {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} : γ = (gradeZero s n) →
      Wt s γ Γ unit unitTy
  | T_seq {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e1 e2 T γ1 γ2} : Wt s γ1 Γ e1 unitTy →
      Wt s γ2 Γ e2 T →
      γ = (gradeAdd s γ1 γ2) →
      Wt s γ Γ (seqTm e1 e2) T
  | T_pair {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e1 e2 T1 T2 γ1 γ2} : Wt s γ1 Γ e1 T1 →
      Wt s γ2 Γ e2 T2 →
      γ = (gradeAdd s γ1 γ2) →
      Wt s γ Γ (pair e1 e2) (Pair T1 T2)
  | T_split {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q q' e1 e2 T1 T2 γ1 γ2} : q' = q_or_1 s q →
      Wt s γ1 Γ e1 (Pair T1 T2) →
      Wt s (q' .: (q' .: γ2)) (T1 .: (T2 .: Γ)) e2 T2 →
      γ = (gradeAdd s (gradeScale s q' γ1) γ2) →
      Wt s γ Γ (split q e1 e2) T2
  | T_inl {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T1 T2} : Wt s γ Γ e T1 →
      Wt s γ Γ (inl e) (sumTy T1 T2)
  | T_inr {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T1 T2} : Wt s γ Γ e T2 →
      Wt s γ Γ (inr e) (sumTy T1 T2)
  | T_case {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q e e1 e2 T1 T2 T γ1 γ2} : Wt s γ1 Γ e (sumTy T1 T2) →
      Wt s (q .: γ2) (T1 .: Γ) e1 T →
      Wt s (q .: γ2) (T2 .: Γ) e2 T →
      γ = (gradeAdd s (gradeScale s q γ1) γ2) →
      s.le q s.one →
      Wt s γ Γ (caseTm q e e1 e2) T
  | T_box {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q q' e T γ1} : q' = q_or_1 s q →
      Wt s γ1 Γ e T →
      γ = (gradeScale s q' γ1) →
      Wt s γ Γ (box q e) (Box q' T)
  | T_unbox {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q1 q2 q' e1 e2 T1 T2 γ1 γ2} : q' = q_or_1 s q2 →
      Wt s γ1 Γ e1 (Box q1 T1) →
      Wt s ((s.mult q1 q') .: γ2) (T1 .: Γ) e2 T2 →
      γ = (gradeAdd s (gradeScale s q' γ1) γ2) →
      Wt s γ Γ (unbox q2 e1 e2) T2
  | T_sub {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T γ'} : Wt s γ' Γ e T →
      gradeLe s γ γ' →
      Wt s γ Γ e T
  | T_ret {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T ϕ} : Wt s γ Γ e T →
      ϕ = s.pureEff →
      Wt s γ Γ (ret e) (Mon ϕ T)
  | T_bind {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {q' q e1 e2 T1 T2 γ1 γ2 ϕ1 ϕ2 ϕ} : q' = q_or_1 s q →
      Wt s γ1 Γ e1 (Mon ϕ1 T1) →
      Wt s (q' .: γ2) (T1 .: Γ) e2 (Mon ϕ2 T2) →
      γ = (gradeAdd s (gradeScale s q' γ1) γ2) →
      ϕ = s.effAdd ϕ1 ϕ2 →
      Wt s γ Γ (bindTm q e1 e2) (Mon ϕ T2)
  | T_coerce {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} {e T ϕ ϕ'} : Wt s γ Γ e (Mon ϕ T) →
      subeff s ϕ ϕ' →
      Wt s γ Γ (coerce e) (Mon ϕ' T)
  | T_tickT {n : Nat} {γ : gradeVec s n} {Γ : contextL s n} : γ = (gradeZero s n) →
      Wt s γ Γ tickT (Mon s.tick unitTy)

def translateType (s : Spec) : Ty s → ValTy s
  | .unitTy => VUnit
  | .Pair T1 T2 => VPair (translateType s T1) (translateType s T2)
  | .sumTy T1 T2 => VSum (translateType s T1) (translateType s T2)
  | .Abs q T1 T2 => VThunk s.pureEff (CAbs q (translateType s T1) (CF s.one (translateType s T2)))
  | .Box q T => VThunk s.pureEff (CF q (translateType s T))
  | .Mon ϕ T => VThunk ϕ (CF s.one (translateType s T))

def translateTerm (s : Spec) {n : Nat} : Tm s n → Comp s n
  | .var_Tm i => cRet s.one (var_Val i)
  | .abs q e => cRet s.one (vThunk (cAbs q (translateTerm s e)))
  | .app q e1 e2 => cLet s.one (translateTerm s e1) (cLet q ((ren_Comp some) (translateTerm s e2)) (cApp (cForce (var_Val (some none))) (var_Val none)))
  | .unit => cRet s.one vUnit
  | .seqTm e1 e2 => cLet s.one (translateTerm s e1) (cSeq (var_Val none) ((ren_Comp some) (translateTerm s e2)))
  | .pair e1 e2 => cLet s.one (translateTerm s e1) (cLet s.one ((ren_Comp some) (translateTerm s e2)) (cRet s.one (vPair (var_Val (some none)) (var_Val none))))
  | .split q' e1 e2 => let q := q_or_1 s q'; cLet q (translateTerm s e1) (cSplit q (var_Val none) ((ren_Comp (upRen (upRen some))) (translateTerm s e2)))
  | .inl e => cLet s.one (translateTerm s e) (cRet s.one (vInl (var_Val none)))
  | .inr e => cLet s.one (translateTerm s e) (cRet s.one (vInr (var_Val none)))
  | .caseTm q e e1 e2 => cLet q (translateTerm s e) (cCase q (var_Val none) ((ren_Comp (upRen some)) (translateTerm s e1)) ((ren_Comp (upRen some)) (translateTerm s e2)))
  | .box q e => let q' := q_or_1 s q; cLet q (translateTerm s e) (cRet s.one (vThunk (cRet q' (var_Val none))))
  | .unbox q e1 e2 => cLet q (translateTerm s e1) (cLet q (cForce (var_Val none)) ((ren_Comp (upRen some)) (translateTerm s e2)))
  | .ret e => cRet s.one (vThunk (translateTerm s e))
  | .bindTm q e1 e2 => cRet s.one (vThunk (cLet q (cLet s.one (translateTerm s e1) (cForce (var_Val none))) (cLet s.one (translateTerm s e2) (cForce (var_Val none)))))
  | .coerce e => cRet s.one (vThunk (cLet s.one (translateTerm s e) (cForce (var_Val none))))
  | .tickT => cRet s.one (vThunk (cLet s.one cTick (cRet s.one (var_Val none))))

def translateContext {n} (Γ : contextL s n) : context s n :=
  fun i => translateType s (Γ i)

end CBV

theorem cbn_translation_correct (n : Nat) (γ : gradeVec s n) (Γ : CBN.contextL s n) (e : CBN.Tm s n) (T : CBN.Ty s) :
    CBN.Wt s γ Γ e T → CWt s γ (CBN.translateContext s Γ)
      (CBN.translateTerm s e) (CBN.translateType s T) s.pureEff := by
  sorry

theorem cbv_translation_correct (n : Nat) (γ : gradeVec s n) (Γ : CBV.contextL s n) (e : CBV.Tm s n) (T : CBV.Ty s) :
    CBV.Wt s γ Γ e T → CWt s γ (CBV.translateContext s Γ)
      (CBV.translateTerm s e) (CF s.one (CBV.translateType s T)) s.pureEff := by
  sorry

end CBPV
