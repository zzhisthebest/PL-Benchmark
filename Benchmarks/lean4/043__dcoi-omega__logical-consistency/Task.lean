namespace DCOI

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

structure Lattice where
  T : Type
  meet : T → T → T
  join : T → T → T
  eqb : T → T → Bool
  meet_comm : ∀ a b, meet a b = meet b a
  meet_assoc : ∀ a b c, meet (meet a b) c = meet a (meet b c)
  meet_absorb : ∀ a b, meet a (join a b) = a
  meet_idem : ∀ a, meet a a = a
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_absorb : ∀ a b, join a (meet a b) = a
  join_idem : ∀ a, join a a = a
  eqb_spec : ∀ a b, eqb a b = true ↔ a = b

inductive Tm (L : Lattice) where
  | var_tm : Nat → Tm L
  | tAbs : L.T → Tm L → Tm L
  | tApp : Tm L → L.T → Tm L → Tm L
  | tPi : L.T → Tm L → Tm L → Tm L
  | tUniv : Nat → Tm L
  | tVoid : Tm L
  | tAbsurd : Tm L → Tm L
  | tEq : L.T → Tm L → Tm L → Tm L
  | tJ : L.T → Tm L → Tm L → Tm L
  | tRefl : Tm L
  | tSig : L.T → Tm L → Tm L → Tm L
  | tPack : L.T → Tm L → Tm L → Tm L
  | tLet : L.T → L.T → Tm L → Tm L → Tm L
  | tZero : Tm L
  | tSuc : Tm L → Tm L
  | tInd : L.T → Tm L → Tm L → Tm L → Tm L
  | tNat : Tm L
  | tTT : Tm L
  | tSeq : L.T → Tm L → Tm L → Tm L
  | tUnit : Tm L

variable {L : Lattice}
open Tm

def upRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def ren (f : Nat → Nat) : Tm L → Tm L
  | .var_tm x0 => var_tm (f x0)
  | .tAbs x0 x1 => tAbs x0 (ren (upRen f) x1)
  | .tApp x0 x1 x2 => tApp (ren f x0) x1 (ren f x2)
  | .tPi x0 x1 x2 => tPi x0 (ren f x1) (ren (upRen f) x2)
  | .tUniv x0 => tUniv x0
  | .tVoid => tVoid
  | .tAbsurd x0 => tAbsurd (ren f x0)
  | .tEq x0 x1 x2 => tEq x0 (ren f x1) (ren f x2)
  | .tJ x0 x1 x2 => tJ x0 (ren f x1) (ren f x2)
  | .tRefl => tRefl
  | .tSig x0 x1 x2 => tSig x0 (ren f x1) (ren (upRen f) x2)
  | .tPack x0 x1 x2 => tPack x0 (ren f x1) (ren f x2)
  | .tLet x0 x1 x2 x3 => tLet x0 x1 (ren f x2) (ren (upRen (upRen f)) x3)
  | .tZero => tZero
  | .tSuc x0 => tSuc (ren f x0)
  | .tInd x0 x1 x2 x3 => tInd x0 (ren f x1) (ren (upRen (upRen f)) x2) (ren f x3)
  | .tNat => tNat
  | .tTT => tTT
  | .tSeq x0 x1 x2 => tSeq x0 (ren f x1) (ren f x2)
  | .tUnit => tUnit

def upSub (f : Nat → Tm L) : Nat → Tm L
  | 0 => var_tm 0
  | n+1 => ren Nat.succ (f n)

def sub (f : Nat → Tm L) : Tm L → Tm L
  | .var_tm x0 => f x0
  | .tAbs x0 x1 => tAbs x0 (sub (upSub f) x1)
  | .tApp x0 x1 x2 => tApp (sub f x0) x1 (sub f x2)
  | .tPi x0 x1 x2 => tPi x0 (sub f x1) (sub (upSub f) x2)
  | .tUniv x0 => tUniv x0
  | .tVoid => tVoid
  | .tAbsurd x0 => tAbsurd (sub f x0)
  | .tEq x0 x1 x2 => tEq x0 (sub f x1) (sub f x2)
  | .tJ x0 x1 x2 => tJ x0 (sub f x1) (sub f x2)
  | .tRefl => tRefl
  | .tSig x0 x1 x2 => tSig x0 (sub f x1) (sub (upSub f) x2)
  | .tPack x0 x1 x2 => tPack x0 (sub f x1) (sub f x2)
  | .tLet x0 x1 x2 x3 => tLet x0 x1 (sub f x2) (sub (upSub (upSub f)) x3)
  | .tZero => tZero
  | .tSuc x0 => tSuc (sub f x0)
  | .tInd x0 x1 x2 x3 => tInd x0 (sub f x1) (sub (upSub (upSub f)) x2) (sub f x3)
  | .tNat => tNat
  | .tTT => tTT
  | .tSeq x0 x1 x2 => tSeq x0 (sub f x1) (sub f x2)
  | .tUnit => tUnit

def scons {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n+1 => f n

def one (a b : Tm L) := sub (scons b var_tm) a
def two (a b c : Tm L) := sub (scons b (scons c var_tm)) a

inductive Par : Tm L → Tm L → Prop where
  | P_Var : Par (var_tm i) (var_tm i)
  | P_Univ : Par (tUniv n) (tUniv n)
  | P_Pi : (Par A0 A1) → (Par B0 B1) → Par (tPi ℓ0 A0 B0) (tPi ℓ0 A1 B1)
  | P_Abs : (Par a0 a1) → Par (tAbs ℓ0 a0) (tAbs ℓ0 a1)
  | P_App : (Par a0 a1) → (Par b0 b1) → Par (tApp a0 ℓ0 b0) (tApp a1 ℓ0 b1)
  | P_AppAbs : (Par a a0) → (Par b0 b1) → Par (tApp (tAbs ℓ0 a) ℓ0 b0) (one a0 b1)
  | P_Void : Par tVoid tVoid
  | P_Absurd : Par a b → Par (tAbsurd a) (tAbsurd b)
  | P_Refl : Par tRefl tRefl
  | P_Eq : (Par a0 a1) → (Par b0 b1) → Par (tEq ℓ0 a0 b0) (tEq ℓ0 a1 b1)
  | P_J : (Par t0 t1) → (Par p0 p1) → Par (tJ ℓp t0 p0) (tJ ℓp t1 p1)
  | P_JRefl : (Par t0 t1) → Par (tJ ℓp t0 tRefl) t1
  | P_Sig : (Par A0 A1) → (Par B0 B1) → Par (tSig ℓ A0 B0) (tSig ℓ A1 B1)
  | P_Pack : (Par a0 a1) → (Par b0 b1) → Par (tPack ℓ a0 b0) (tPack ℓ a1 b1)
  | P_Let : Par a0 a1 → Par b0 b1 → Par (tLet ℓ0 ℓ1 a0 b0) (tLet ℓ0 ℓ1 a1 b1)
  | P_LetPack : Par a0 a1 → Par b0 b1 → Par c0 c1 → Par (tLet ℓ0 ℓ1 (tPack ℓ0 a0 b0) c0) (two c1 b1 a1)
  | P_Zero : Par tZero tZero
  | P_Suc : Par a b → Par (tSuc a) (tSuc b)
  | P_Ind : Par a0 a1 → Par b0 b1 → Par c0 c1 → Par (tInd ℓ a0 b0 c0) (tInd ℓ a1 b1 c1)
  | P_IndZero : Par a0 a1 → Par (tInd ℓ a0 b tZero) a1
  | P_IndSuc : Par a0 a1 → Par b0 b1 → Par c0 c1 → Par (tInd ℓ a0 b0 (tSuc c0)) (two b1 (tInd ℓ a1 b1 c1) c1)
  | P_Nat : Par tNat tNat
  | P_TT : Par tTT tTT
  | P_Seq : Par a0 a1 → Par b0 b1 → Par (tSeq ℓ a0 b0) (tSeq ℓ a1 b1)
  | P_SeqTT : Par b0 b1 → Par (tSeq ℓ tTT b0) b1
  | P_Unit : Par tUnit tUnit

inductive RTC (r : α → α → Prop) : α → α → Prop where
  | refl : RTC r a a
  | step : r a b → RTC r b c → RTC r a c

def elookup (i : Nat) (Ξ : List L.T) (ℓ : L.T) := Ξ[i]? = some ℓ

mutual
inductive IEq : List L.T → L.T → Tm L → Tm L → Prop where
  | I_Var : elookup (L := L) i Ξ ℓ0 → (L.meet ℓ0 ℓ = ℓ0) → IEq Ξ ℓ (var_tm i) (var_tm i)
  | I_Univ : IEq Ξ ℓ (tUniv i) (tUniv i)
  | I_Pi : IEq Ξ ℓ A0 A1 → IEq (ℓ0 :: Ξ) ℓ B0 B1 → IEq Ξ ℓ (tPi ℓ0 A0 B0) (tPi ℓ0 A1 B1)
  | I_Abs : IEq (ℓ0 :: Ξ) ℓ a0 a1 → IEq Ξ ℓ (tAbs ℓ0 a0) (tAbs ℓ0 a1)
  | I_App : IEq Ξ ℓ a0 a1 → GIEq Ξ ℓ ℓ0 b0 b1 → IEq Ξ ℓ (tApp a0 ℓ0 b0) (tApp a1 ℓ0 b1)
  | I_Void : IEq Ξ ℓ tVoid tVoid
  | I_Absurd : IEq Ξ ℓ (tAbsurd a) (tAbsurd b)
  | I_Refl : IEq Ξ ℓ tRefl tRefl
  | I_Eq : (L.meet ℓ0 ℓ = ℓ0) → IEq Ξ ℓ a0 a1 → IEq Ξ ℓ b0 b1 → IEq Ξ ℓ (tEq ℓ0 a0 b0) (tEq ℓ0 a1 b1)
  | I_J : (L.meet ℓp ℓ = ℓp) → IEq Ξ ℓ t0 t1 → IEq Ξ ℓ p0 p1 → IEq Ξ ℓ (tJ ℓp t0 p0) (tJ ℓp t1 p1)
  | I_Sig : IEq Ξ ℓ A0 A1 → IEq (ℓ0 :: Ξ) ℓ B0 B1 → IEq Ξ ℓ (tSig ℓ0 A0 B0) (tSig ℓ0 A1 B1)
  | I_Pack : GIEq Ξ ℓ ℓ0 a0 a1 → IEq Ξ ℓ b0 b1 → IEq Ξ ℓ (tPack ℓ0 a0 b0) (tPack ℓ0 a1 b1)
  | I_Let : (L.meet ℓ1 ℓ = ℓ1) → IEq Ξ ℓ a0 a1 → IEq (ℓ1::ℓ0::Ξ) ℓ b0 b1 → IEq Ξ ℓ (tLet ℓ0 ℓ1 a0 b0) (tLet ℓ0 ℓ1 a1 b1)
  | I_Zero : IEq Ξ ℓ tZero tZero
  | I_Suc : IEq Ξ ℓ a0 a1 → IEq Ξ ℓ (tSuc a0) (tSuc a1)
  | I_Ind : (L.meet ℓ0 ℓ = ℓ0) → IEq Ξ ℓ a0 a1 → IEq (ℓ0 :: ℓ0 :: Ξ) ℓ b0 b1 → IEq Ξ ℓ c0 c1 → IEq Ξ ℓ (tInd ℓ0 a0 b0 c0) (tInd ℓ0 a1 b1 c1)
  | I_Nat : IEq Ξ ℓ tNat tNat
  | I_Unit : IEq Ξ ℓ tUnit tUnit
  | I_TT : IEq Ξ ℓ tTT tTT
  | I_Seq : (L.meet ℓ0 ℓ = ℓ0) → IEq Ξ ℓ a0 a1 → IEq Ξ ℓ b0 b1 → IEq Ξ ℓ (tSeq ℓ0 a0 b0) (tSeq ℓ0 a1 b1)
inductive GIEq : List L.T → L.T → L.T → Tm L → Tm L → Prop where
  | GI_Dist : (L.meet ℓ0 ℓ = ℓ0) → IEq Ξ ℓ A B → GIEq Ξ ℓ ℓ0 A B
  | GI_InDist : ¬ (L.meet ℓ0 ℓ = ℓ0) → GIEq Ξ ℓ ℓ0 A B
end

def iconv (Ξ : List L.T) (ℓ : L.T) (a b : Tm L) :=
  ∃ c d, RTC Par a c ∧ RTC Par b d ∧ IEq Ξ ℓ c d
def conv (Ξ : List L.T) (a b : Tm L) := ∃ ℓ, iconv Ξ ℓ a b

abbrev Ctx (L : Lattice) := List (L.T × Tm L)
inductive Lookup : Nat → Ctx L → L.T → Tm L → Prop where
  | here : Lookup 0 ((ℓ, A) :: Γ) ℓ (ren Nat.succ A)
  | there : Lookup n Γ ℓ A → Lookup (n+1) (B :: Γ) ℓ (ren Nat.succ A)

def c2e (Γ : Ctx L) := Γ.map Prod.fst

mutual
inductive Wt : Ctx L → L.T → Tm L → Tm L → Prop where
  | T_Var : Wff Γ → Lookup i Γ ℓ0 A → (L.meet ℓ0 ℓ = ℓ0) → Wt Γ ℓ (var_tm i) A
  | T_Pi : Wt Γ ℓ A (tUniv i) → Wt ((ℓ0, A) :: Γ) ℓ B (tUniv j) → Wt Γ ℓ (tPi ℓ0 A B) (tUniv (max i j))
  | T_Abs : Wt Γ ℓ1 (tPi ℓ0 A B) (tUniv i) → Wt ((ℓ0, A) :: Γ) ℓ a B → Wt Γ ℓ (tAbs ℓ0 a) (tPi ℓ0 A B)
  | T_App : Wt Γ ℓ a (tPi ℓ0 A B) → Wt Γ ℓ0 b A → Wt Γ ℓ (tApp a ℓ0 b) (one B b)
  | T_Conv : Wt Γ ℓ a A → Wt Γ ℓ0 B (tUniv i) → conv (c2e Γ) A B → Wt Γ ℓ a B
  | T_Zero : Wff Γ → Wt Γ ℓ tZero tNat
  | T_Suc : Wt Γ ℓ a tNat → Wt Γ ℓ (tSuc a) tNat
  | T_Ind : (L.meet ℓ0 ℓ = ℓ0) → Wt ((ℓ0, tNat) :: Γ) ℓA A (tUniv i) → Wt Γ ℓ0 a (one A tZero) → Wt ((ℓ0, A) :: (ℓ0, tNat) :: Γ) ℓ0 b (ren Nat.succ (sub (scons (tSuc (var_tm 0)) (fun n => var_tm (n+1))) A)) → Wt Γ ℓ0 c tNat → Wt Γ ℓ (tInd ℓ0 a b c) (one A c)
  | T_Nat : Wff Γ → Wt Γ ℓ tNat (tUniv i)
  | T_Univ : Wff Γ → Wt Γ ℓ (tUniv i) (tUniv (Nat.succ i))
  | T_Void : Wff Γ → Wt Γ ℓ tVoid (tUniv i)
  | T_Absurd : Wt Γ ℓ0 a tVoid → Wt Γ ℓ1 A (tUniv i) → Wt Γ ℓ (tAbsurd a) A
  | T_Refl : Wt Γ ℓ0 a A → Wt Γ ℓ tRefl (tEq ℓ0 a a)
  | T_Eq : (L.meet ℓ0 ℓ = ℓ0) → Wt Γ ℓ0 a A → Wt Γ ℓ0 b A → Wt Γ ℓ (tEq ℓ0 a b) (tUniv i)
  | T_J : (L.meet ℓ1 ℓ0 = ℓ1) → (L.meet ℓp ℓ = ℓp) → Wt Γ ℓ1 a A → Wt Γ ℓ1 b A → Wt Γ ℓT A (tUniv j) → Wt Γ ℓp p (tEq ℓ0 a b) → Wt ((ℓp, tEq ℓ0 (ren Nat.succ a) (var_tm 0)) :: (ℓ1, A) :: Γ) ℓ0 C (tUniv i) → Wt Γ ℓ t (two C tRefl a) → Wt Γ ℓ (tJ ℓp t p) (two C p b)
  | T_Sig : Wt Γ ℓ A (tUniv i) → Wt ((ℓ0, A) :: Γ) ℓ B (tUniv j) → Wt Γ ℓ (tSig ℓ0 A B) (tUniv (max i j))
  | T_Pack : Wt Γ ℓ0 a A → Wt Γ ℓ b (one B a) → Wt Γ ℓT (tSig ℓ0 A B) (tUniv i) → Wt Γ ℓ (tPack ℓ0 a b) (tSig ℓ0 A B)
  | T_Let : (L.meet ℓp ℓ = ℓp) → Wt Γ ℓT A (tUniv j) → Wt ((ℓ0, A) :: Γ) ℓT B (tUniv k) → Wt Γ ℓp a (tSig ℓ0 A B) → Wt ((ℓp, B) :: (ℓ0, A) :: Γ) ℓ b (sub (scons (tPack ℓ0 (var_tm 1) (var_tm 0)) (fun n => var_tm (n+2))) C) → Wt ((ℓp, tSig ℓ0 A B) :: Γ) ℓT C (tUniv i) → Wt Γ ℓ (tLet ℓ0 ℓp a b) (one C a)
  | T_TT : Wff Γ → Wt Γ ℓ tTT tUnit
  | T_Unit : Wff Γ → Wt Γ ℓ tUnit (tUniv i)
  | T_Seq : (L.meet ℓ0 ℓ = ℓ0) → Wt Γ ℓ0 a tUnit → Wt Γ ℓ b (one C tTT) → Wt ((ℓ0, tUnit) :: Γ) ℓC C (tUniv i) → Wt Γ ℓ (tSeq ℓ0 a b) (one C a)
inductive Wff : Ctx L → Prop where
  | Wff_nil : Wff []
  | Wff_cons : Wff Γ → Wt Γ ℓ A (tUniv i) → Wff ((ℓ0, A) :: Γ)
end

theorem consistency (a : Tm L) (ℓ : L.T) : ¬ Wt [] ℓ a tVoid := by
  sorry

end DCOI
