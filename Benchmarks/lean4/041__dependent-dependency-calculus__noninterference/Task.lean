namespace DDC
structure Spec where
  grade : Type
  top : grade
  bot : grade
  c : grade
  r : grade
  eqb : grade → grade → Bool
  le : grade → grade → Bool
  join : grade → grade → grade
  meet : grade → grade → grade
  eqGrade : grade → grade
  decEq : DecidableEq grade
  eqb_spec : ∀ x y, eqb x y = true ↔ x = y
  join_assoc : ∀ x y z, join x (join y z) = join (join x y) z
  meet_assoc : ∀ x y z, meet x (meet y z) = meet (meet x y) z
  join_comm : ∀ x y, join x y = join y x
  meet_comm : ∀ x y, meet x y = meet y x
  absorb_meet : ∀ x y, join x (meet x y) = x
  absorb_join : ∀ x y, meet x (join x y) = x
  join_idem : ∀ x, join x x = x
  meet_idem : ∀ x, meet x x = x
  join_top : ∀ x, join x top = top
  meet_bot : ∀ x, meet x bot = bot
  cmp_c : ∀ x, Sum (PLift (le x c = true)) (PLift (le c x = true ∧ c ≠ x))
  le_join : ∀ x y, le x y = true ↔ join x y = y
  le_meet : ∀ x y, le x y = true ↔ meet x y = x
  sortTy : Type
  ax : sortTy → sortTy → Prop
  rule_pi : sortTy → sortTy → sortTy → Prop
  rule_sig : sortTy → sortTy → sortTy → Prop
  star : sortTy
  regular : ∀ x, ∃ y, ax x y

abbrev tmvar := Nat
abbrev vars := List Nat
inductive tm (cfg : Spec) where
  | a_TyUnit : tm cfg
  | a_TmUnit : tm cfg
  | a_Pi : cfg.grade → tm cfg → tm cfg → tm cfg
  | a_Abs : cfg.grade → tm cfg → tm cfg → tm cfg
  | a_App : tm cfg → cfg.grade → tm cfg → tm cfg
  | a_Type : cfg.sortTy → tm cfg
  | a_Var_b : Nat → tm cfg
  | a_Var_f : tmvar → tm cfg
  | a_Sum : tm cfg → tm cfg → tm cfg
  | a_Inj1 : tm cfg → tm cfg
  | a_Inj2 : tm cfg → tm cfg
  | a_Case : cfg.grade → tm cfg → tm cfg → tm cfg → tm cfg
  | a_WSigma : cfg.grade → tm cfg → tm cfg → tm cfg
  | a_WPair : tm cfg → cfg.grade → tm cfg → tm cfg
  | a_LetPair : cfg.grade → tm cfg → tm cfg → tm cfg
  | a_SSigma : cfg.grade → tm cfg → tm cfg → tm cfg
  | a_SPair : tm cfg → cfg.grade → tm cfg → tm cfg
  | a_Proj1 : cfg.grade → tm cfg → tm cfg
  | a_Proj2 : cfg.grade → tm cfg → tm cfg
open tm
abbrev econtext (cfg : Spec) := List (Nat × cfg.grade)
def uniq (w : List (Nat × α)) := (w.map Prod.fst).Nodup
def binds (x : Nat) (v : α) (w : List (Nat × α)) := (x,v) ∈ w
local infix:65 " ~: " => fun x v => [(x,v)]

def openRec {cfg : Spec} (k : Nat) (a5 : tm cfg) : tm cfg → tm cfg
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (openRec k a5 A) (openRec (k+1) a5 B)
  | a_Abs psi A a => a_Abs psi (openRec k a5 A) (openRec (k+1) a5 a)
  | a_App a psi b => a_App (openRec k a5 a) psi (openRec k a5 b)
  | a_Type s => a_Type s
  | a_Var_b j => if j < k then a_Var_b j else if j = k then a5 else a_Var_b (Nat.pred j)
  | a_Var_f x => a_Var_f x
  | a_Sum A1 A2 => a_Sum (openRec k a5 A1) (openRec k a5 A2)
  | a_Inj1 a => a_Inj1 (openRec k a5 a)
  | a_Inj2 a => a_Inj2 (openRec k a5 a)
  | a_Case psi a b1 b2 => a_Case psi (openRec k a5 a) (openRec k a5 b1) (openRec k a5 b2)
  | a_WSigma psi A B => a_WSigma psi (openRec k a5 A) (openRec (k+1) a5 B)
  | a_WPair a psi b => a_WPair (openRec k a5 a) psi (openRec k a5 b)
  | a_LetPair psi a b => a_LetPair psi (openRec k a5 a) (openRec (k+1) a5 b)
  | a_SSigma psi A B => a_SSigma psi (openRec k a5 A) (openRec (k+1) a5 B)
  | a_SPair a psi b => a_SPair (openRec k a5 a) psi (openRec k a5 b)
  | a_Proj1 psi a => a_Proj1 psi (openRec k a5 a)
  | a_Proj2 psi a => a_Proj2 psi (openRec k a5 a)
def open_tm_wrt_tm {cfg : Spec} (body arg : tm cfg) := openRec 0 arg body

inductive lc_tm (cfg : Spec) : (tm cfg) → Prop where
  | lc_a_TyUnit :
     (lc_tm cfg a_TyUnit)
  | lc_a_TmUnit :
     (lc_tm cfg a_TmUnit)
  | lc_a_Pi : ∀ (psi:cfg.grade) (A B:(tm cfg)),
     (lc_tm cfg A) →
     ( ∀ x , lc_tm cfg ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     (lc_tm cfg (a_Pi psi A B))
  | lc_a_Abs : ∀ (psi:cfg.grade) (A a:(tm cfg)),
     (lc_tm cfg A) →
     ( ∀ x , lc_tm cfg ( open_tm_wrt_tm a (a_Var_f x) ) ) →
     (lc_tm cfg (a_Abs psi A a))
  | lc_a_App : ∀ (a:(tm cfg)) (psi:cfg.grade) (b:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg b) →
     (lc_tm cfg (a_App a psi b))
  | lc_a_Type : ∀ (s:cfg.sortTy),
     (lc_tm cfg (a_Type s))
  | lc_a_Var_f : ∀ (x:tmvar),
     (lc_tm cfg (a_Var_f x))
  | lc_a_Sum : ∀ (A1 A2:(tm cfg)),
     (lc_tm cfg A1) →
     (lc_tm cfg A2) →
     (lc_tm cfg (a_Sum A1 A2))
  | lc_a_Inj1 : ∀ (a:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg (a_Inj1 a))
  | lc_a_Inj2 : ∀ (a:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg (a_Inj2 a))
  | lc_a_Case : ∀ (psi:cfg.grade) (a b1 b2:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg b1) →
     (lc_tm cfg b2) →
     (lc_tm cfg (a_Case psi a b1 b2))
  | lc_a_WSigma : ∀ (psi:cfg.grade) (A B:(tm cfg)),
     (lc_tm cfg A) →
     ( ∀ x , lc_tm cfg ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     (lc_tm cfg (a_WSigma psi A B))
  | lc_a_WPair : ∀ (a:(tm cfg)) (psi:cfg.grade) (b:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg b) →
     (lc_tm cfg (a_WPair a psi b))
  | lc_a_LetPair : ∀ (psi:cfg.grade) (a b:(tm cfg)),
     (lc_tm cfg a) →
     ( ∀ x , lc_tm cfg ( open_tm_wrt_tm b (a_Var_f x) ) ) →
     (lc_tm cfg (a_LetPair psi a b))
  | lc_a_SSigma : ∀ (psi:cfg.grade) (A B:(tm cfg)),
     (lc_tm cfg A) →
     ( ∀ x , lc_tm cfg ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     (lc_tm cfg (a_SSigma psi A B))
  | lc_a_SPair : ∀ (a:(tm cfg)) (psi:cfg.grade) (b:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg b) →
     (lc_tm cfg (a_SPair a psi b))
  | lc_a_Proj1 : ∀ (psi:cfg.grade) (a:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg (a_Proj1 psi a))
  | lc_a_Proj2 : ∀ (psi:cfg.grade) (a:(tm cfg)),
     (lc_tm cfg a) →
     (lc_tm cfg (a_Proj2 psi a))

inductive Step (cfg : Spec) : (tm cfg) → (tm cfg) → Prop where
  | S_AppCong : ∀ (a:(tm cfg)) (psi:cfg.grade) (b a':(tm cfg)),
     lc_tm cfg b →
     Step cfg a a' →
     Step cfg (a_App a psi b) (a_App a' psi b)
  | S_Beta : ∀ (psi:cfg.grade) (A a b:(tm cfg)),
     lc_tm cfg A →
     lc_tm cfg (a_Abs psi A a) →
     lc_tm cfg b →
     Step cfg (a_App ( (a_Abs psi A a) ) psi b) (open_tm_wrt_tm a b )
  | S_CaseCong : ∀ (psi:cfg.grade) (a b1 b2 a':(tm cfg)),
     lc_tm cfg b1 →
     lc_tm cfg b2 →
     Step cfg a a' →
     Step cfg (a_Case psi a b1 b2) (a_Case psi a' b1 b2)
  | S_Case1Beta : ∀ (psi:cfg.grade) (a b1 b2:(tm cfg)),
     lc_tm cfg b2 →
     lc_tm cfg b1 →
     lc_tm cfg a →
     Step cfg (a_Case psi ( (a_Inj1 a) ) b1 b2) (a_App b1 psi a)
  | S_Case2Beta : ∀ (psi:cfg.grade) (a b1 b2:(tm cfg)),
     lc_tm cfg b1 →
     lc_tm cfg b2 →
     lc_tm cfg a →
     Step cfg (a_Case psi ( (a_Inj2 a) ) b1 b2) (a_App b2 psi a)
  | S_Proj1Cong : ∀ (psi:cfg.grade) (a a':(tm cfg)),
     Step cfg a a' →
     Step cfg (a_Proj1 psi a) (a_Proj1 psi a')
  | S_Proj2Cong : ∀ (psi:cfg.grade) (a a':(tm cfg)),
     Step cfg a a' →
     Step cfg (a_Proj2 psi a) (a_Proj2 psi a')
  | S_Proj1Beta : ∀ (psi:cfg.grade) (a1 a2:(tm cfg)),
     lc_tm cfg a2 →
     lc_tm cfg a1 →
     Step cfg (a_Proj1 psi (a_SPair a1 psi a2)) a1
  | S_Proj2Beta : ∀ (psi:cfg.grade) (a1 a2:(tm cfg)),
     lc_tm cfg a1 →
     lc_tm cfg a2 →
     Step cfg (a_Proj2 psi (a_SPair a1 psi a2)) a2
  | S_LetPairCong : ∀ (psi:cfg.grade) (a b a':(tm cfg)),
     lc_tm cfg (a_LetPair psi a b) →
     Step cfg a a' →
     Step cfg (a_LetPair psi a b) (a_LetPair psi a' b)
  | S_LetPairBeta : ∀ (psi:cfg.grade) (a1 a2 b:(tm cfg)),
     lc_tm cfg (a_LetPair psi (a_WPair a1 psi a2) b) →
     lc_tm cfg a1 →
     lc_tm cfg a2 →
     Step cfg (a_LetPair psi (a_WPair a1 psi a2) b) (a_App (open_tm_wrt_tm b a1 ) cfg.bot a2)

mutual
inductive CGrade (cfg : Spec) : (econtext cfg) → cfg.grade → cfg.grade → (tm cfg) → Prop where
  | CG_Leq : ∀ (P:(econtext cfg)) (phi phi0:cfg.grade) (a:(tm cfg)),
     ( cfg.le phi0 phi = true ) →
     Grade cfg P phi a →
     CGrade cfg P phi phi0 a
  | CG_Nleq : ∀ (P:(econtext cfg)) (phi phi0:cfg.grade) (a:(tm cfg)),
     lc_tm cfg a →
     Not ( ( ( cfg.le phi0 phi = true ) ) ) →
     uniq P →
     CGrade cfg P phi phi0 a

inductive Grade (cfg : Spec) : (econtext cfg) → cfg.grade → (tm cfg) → Prop where
  | G_Type : ∀ (P:(econtext cfg)) (psi:cfg.grade) (s:cfg.sortTy),
     uniq P →
     Grade cfg P psi (a_Type s)
  | G_Var : ∀ (P:(econtext cfg)) (psi:cfg.grade) (x:tmvar) (psi0:cfg.grade),
     uniq P →
     ( cfg.le psi0 psi = true ) →
     binds x psi0 P →
     Grade cfg P psi (a_Var_f x)
  | G_Pi : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A B:(tm cfg)),
     Grade cfg P psi A →
     ( ∀ x , x ∉ L → Grade cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     Grade cfg P psi (a_Pi psi0 A B)
  | G_Abs : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A b:(tm cfg)),
     ( ∀ x , x ∉ L → Grade cfg ( ( x ~: psi0 ) ++ P ) psi ( open_tm_wrt_tm b (a_Var_f x) ) ) →
     CGrade cfg P psi cfg.top A →
     Grade cfg P psi (a_Abs psi0 A b)
  | G_App : ∀ (P:(econtext cfg)) (psi:cfg.grade) (b:(tm cfg)) (psi0:cfg.grade) (a:(tm cfg)),
     Grade cfg P psi b →
     CGrade cfg P psi psi0 a →
     Grade cfg P psi (a_App b psi0 a)
  | G_WSigma : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A B:(tm cfg)),
     Grade cfg P psi A →
     ( ∀ x , x ∉ L → Grade cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     Grade cfg P psi (a_WSigma psi0 A B)
  | G_WPair : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a:(tm cfg)) (psi0:cfg.grade) (b:(tm cfg)),
     CGrade cfg P psi psi0 a →
     Grade cfg P psi b →
     Grade cfg P psi (a_WPair a psi0 b)
  | G_LetPair : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (a c:(tm cfg)),
     Grade cfg P psi a →
     ( ∀ x , x ∉ L → Grade cfg ( ( ( x ~: psi0 ) ++ P ) ) psi ( open_tm_wrt_tm c (a_Var_f x) ) ) →
     Grade cfg P psi (a_LetPair psi0 a c)
  | G_SSigma : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A B:(tm cfg)),
     Grade cfg P psi A →
     ( ∀ x , x ∉ L → Grade cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     Grade cfg P psi (a_SSigma psi0 A B)
  | G_SPair : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a:(tm cfg)) (psi0:cfg.grade) (b:(tm cfg)),
     CGrade cfg P psi psi0 a →
     Grade cfg P psi b →
     Grade cfg P psi (a_SPair a psi0 b)
  | G_Proj1 : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a:(tm cfg)),
     Grade cfg P psi a →
     ( cfg.le psi0 psi = true ) →
     Grade cfg P psi (a_Proj1 psi0 a)
  | G_Proj2 : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a:(tm cfg)),
     Grade cfg P psi a →
     Grade cfg P psi (a_Proj2 psi0 a)
  | G_Sum : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A B:(tm cfg)),
     Grade cfg P psi A →
     Grade cfg P psi B →
     Grade cfg P psi (a_Sum A B)
  | G_Inj1 : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1:(tm cfg)),
     Grade cfg P psi a1 →
     Grade cfg P psi (a_Inj1 a1)
  | G_Inj2 : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a2:(tm cfg)),
     Grade cfg P psi a2 →
     Grade cfg P psi (a_Inj2 a2)
  | G_Case : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a b1 b2:(tm cfg)),
     Grade cfg P psi a →
     Grade cfg P psi b1 →
     Grade cfg P psi b2 →
     ( cfg.le psi0 psi = true ) →
     Grade cfg P psi (a_Case psi0 a b1 b2)
  | G_TyUnit : ∀ (P:(econtext cfg)) (psi:cfg.grade),
     uniq P →
     Grade cfg P psi a_TyUnit
  | G_TmUnit : ∀ (P:(econtext cfg)) (psi:cfg.grade),
     uniq P →
     Grade cfg P psi a_TmUnit
end

mutual
inductive CEq (cfg : Spec) : (econtext cfg) → cfg.grade → cfg.grade → (tm cfg) → (tm cfg) → Prop where
  | CEq_Leq : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 a2:(tm cfg)),
     ( cfg.le psi0 psi = true ) →
     GEq cfg P psi a1 a2 →
     CEq cfg P psi psi0 a1 a2
  | CEq_Nleq : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 a2:(tm cfg)),
     lc_tm cfg a1 →
     lc_tm cfg a2 →
     Not ( ( ( cfg.le psi0 psi = true ) ) ) →
     uniq P →
     CEq cfg P psi psi0 a1 a2

inductive GEq (cfg : Spec) : (econtext cfg) → cfg.grade → (tm cfg) → (tm cfg) → Prop where
  | GEq_Var : ∀ (P:(econtext cfg)) (psi:cfg.grade) (x:tmvar) (psi0:cfg.grade),
     uniq P →
     binds x psi0 P →
     ( cfg.le psi0 psi = true ) →
     GEq cfg P psi (a_Var_f x) (a_Var_f x)
  | GEq_Type : ∀ (P:(econtext cfg)) (psi:cfg.grade) (s:cfg.sortTy),
     uniq P →
     GEq cfg P psi (a_Type s) (a_Type s)
  | GEq_Pi : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 B1 A2 B2:(tm cfg)),
     GEq cfg P psi A1 A2 →
     ( ∀ x , x ∉ L → GEq cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B1 (a_Var_f x) ) ( open_tm_wrt_tm B2 (a_Var_f x) ) ) →
     GEq cfg P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2)
  | GEq_Abs : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 b1 A2 b2:(tm cfg)),
     ( ∀ x , x ∉ L → GEq cfg ( ( x ~: psi0 ) ++ P ) psi ( open_tm_wrt_tm b1 (a_Var_f x) ) ( open_tm_wrt_tm b2 (a_Var_f x) ) ) →
     CEq cfg P psi cfg.top A1 A2 →
     GEq cfg P psi (a_Abs psi0 A1 b1) (a_Abs psi0 A2 b2)
  | GEq_App : ∀ (P:(econtext cfg)) (psi:cfg.grade) (b1:(tm cfg)) (psi0:cfg.grade) (a1 b2 a2:(tm cfg)),
     GEq cfg P psi b1 b2 →
     CEq cfg P psi psi0 a1 a2 →
     GEq cfg P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)
  | GEq_WSigma : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 B1 A2 B2:(tm cfg)),
     GEq cfg P psi A1 A2 →
     ( ∀ x , x ∉ L → GEq cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B1 (a_Var_f x) ) ( open_tm_wrt_tm B2 (a_Var_f x) ) ) →
     GEq cfg P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2)
  | GEq_WPair : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1:(tm cfg)) (psi0:cfg.grade) (b1 a2 b2:(tm cfg)),
     CEq cfg P psi psi0 a1 a2 →
     GEq cfg P psi b1 b2 →
     GEq cfg P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)
  | GEq_LetPair : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 b1 a2 b2:(tm cfg)),
     GEq cfg P psi a1 a2 →
     ( ∀ x , x ∉ L → GEq cfg ( ( x ~: psi0 ) ++ P ) psi ( open_tm_wrt_tm b1 (a_Var_f x) ) ( open_tm_wrt_tm b2 (a_Var_f x) ) ) →
     GEq cfg P psi (a_LetPair psi0 a1 b1) (a_LetPair psi0 a2 b2)
  | GEq_SSigma : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 B1 A2 B2:(tm cfg)),
     GEq cfg P psi A1 A2 →
     ( ∀ x , x ∉ L → GEq cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B1 (a_Var_f x) ) ( open_tm_wrt_tm B2 (a_Var_f x) ) ) →
     GEq cfg P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2)
  | GEq_SPair : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1:(tm cfg)) (psi0:cfg.grade) (b1 a2 b2:(tm cfg)),
     CEq cfg P psi psi0 a1 a2 →
     GEq cfg P psi b1 b2 →
     GEq cfg P psi (a_SPair a1 psi0 b1) (a_SPair a2 psi0 b2)
  | GEq_Proj1 : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 a2:(tm cfg)),
     GEq cfg P psi a1 a2 →
     ( cfg.le psi0 psi = true ) →
     GEq cfg P psi (a_Proj1 psi0 a1) (a_Proj1 psi0 a2)
  | GEq_Proj2 : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 a2:(tm cfg)),
     GEq cfg P psi a1 a2 →
     GEq cfg P psi (a_Proj2 psi0 a1) (a_Proj2 psi0 a2)
  | GEq_Sum : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A1 A2 A1' A2':(tm cfg)),
     GEq cfg P psi A1 A1' →
     GEq cfg P psi A2 A2' →
     GEq cfg P psi (a_Sum A1 A2) (a_Sum A1' A2')
  | GEq_Inj1 : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1 a1':(tm cfg)),
     GEq cfg P psi a1 a1' →
     GEq cfg P psi (a_Inj1 a1) (a_Inj1 a1')
  | GEq_Inj2 : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a2 a2':(tm cfg)),
     GEq cfg P psi a2 a2' →
     GEq cfg P psi (a_Inj2 a2) (a_Inj2 a2')
  | GEq_Case : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a b1 b2 a' b1' b2':(tm cfg)),
     GEq cfg P psi a a' →
     GEq cfg P psi b1 b1' →
     GEq cfg P psi b2 b2' →
     ( cfg.le psi0 psi = true ) →
     GEq cfg P psi (a_Case psi0 a b1 b2) (a_Case psi0 a' b1' b2')
  | GEq_TyUnit : ∀ (P:(econtext cfg)) (psi:cfg.grade),
     uniq P →
     GEq cfg P psi a_TyUnit a_TyUnit
  | GEq_TmUnit : ∀ (P:(econtext cfg)) (psi:cfg.grade),
     uniq P →
     GEq cfg P psi a_TmUnit a_TmUnit
end

def erasure {cfg : Spec} (phi : cfg.grade) : tm cfg → tm cfg
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (erasure phi A) (erasure phi B)
  | a_Abs psi A a =>
      if cfg.le cfg.top phi then
        a_Abs psi (erasure phi A) (erasure phi a)
      else
        a_Abs psi a_TmUnit (erasure phi a)
  | a_App a psi b =>
      if cfg.le psi phi then
        a_App (erasure phi a) psi (erasure phi b)
      else
        a_App (erasure phi a) psi a_TmUnit
  | a_Type s => a_Type s
  | a_Var_b j => a_Var_b j
  | a_Var_f x => a_Var_f x
  | a_Sum A1 A2 => a_Sum (erasure phi A1) (erasure phi A2)
  | a_Inj1 a => a_Inj1 (erasure phi a)
  | a_Inj2 a => a_Inj2 (erasure phi a)
  | a_Case psi a b1 b2 => a_Case psi (erasure phi a) (erasure phi b1) (erasure phi b2)
  | a_WSigma psi A B => a_WSigma psi (erasure phi A) (erasure phi B)
  | a_WPair a psi b =>
      if cfg.le psi phi then
        a_WPair (erasure phi a) psi (erasure phi b)
      else
        a_WPair a_TmUnit psi (erasure phi b)
  | a_LetPair psi a b => a_LetPair psi (erasure phi a) (erasure phi b)
  | a_SSigma psi A B => a_SSigma psi (erasure phi A) (erasure phi B)
  | a_SPair a psi b =>
      if cfg.le psi phi then
        a_SPair (erasure phi a) psi (erasure phi b)
      else
        a_SPair a_TmUnit psi (erasure phi b)
  | a_Proj1 psi a => a_Proj1 psi (erasure phi a)
  | a_Proj2 psi a => a_Proj2 psi (erasure phi a)

theorem CEq_GEq_respects_Step (cfg : Spec) :
    (∀ P phi phi0 b1 b1',
     CEq cfg P phi phi0 b1 b1' → ∀ b2, Step cfg b1 b2 →
     ∃ b2', (cfg.le phi0 phi = true → Step cfg b1' b2') ∧ CEq cfg P phi phi0 b2 b2') ∧
     (∀ P phi b1 b1',
     GEq cfg P phi b1 b1' → ∀ b2, Step cfg b1 b2 →
     ∃ b2', Step cfg b1' b2' ∧ GEq cfg P phi b2 b2') := by
  sorry

theorem Erasure_Indistinguishability (cfg : Spec) :
    (∀ P phi psi a, CGrade cfg P phi psi a → CEq cfg P phi psi a (erasure phi a)) ∧
     (∀ P phi a, Grade cfg P phi a → GEq cfg P phi a (erasure phi a)) := by
  sorry

end DDC
