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

abbrev context (cfg : Spec) := List (Nat × (cfg.grade × tm cfg))
def labels {cfg : Spec} (w : context cfg) : econtext cfg := w.map (fun p => (p.1,p.2.1))
def meet_ctx_l {cfg : Spec} (ψ : cfg.grade) (w : context cfg) : context cfg := w.map (fun p => (p.1,cfg.meet ψ p.2.1,p.2.2))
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

def closeRec {cfg : Spec} (n1 x1 : Nat) : tm cfg → tm cfg
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi1 A1 B1 => a_Pi psi1 (closeRec n1 x1 A1) (closeRec (n1+1) x1 B1)
  | a_Abs psi1 A1 a2 => a_Abs psi1 (closeRec n1 x1 A1) (closeRec (n1+1) x1 a2)
  | a_App a2 psi1 b1 => a_App (closeRec n1 x1 a2) psi1 (closeRec n1 x1 b1)
  | a_Type s => a_Type s
  | a_Var_f x2 => if (x1 == x2) then (a_Var_b n1) else (a_Var_f x2)
  | a_Var_b n2 => if (n2 < n1) then (a_Var_b n2) else (a_Var_b (n2+1))
  | a_Sum A1 A2 => a_Sum (closeRec n1 x1 A1) (closeRec n1 x1 A2)
  | a_Inj1 a2 => a_Inj1 (closeRec n1 x1 a2)
  | a_Inj2 a2 => a_Inj2 (closeRec n1 x1 a2)
  | a_Case psi a2 b1 b2 => a_Case psi (closeRec n1 x1 a2) (closeRec n1 x1 b1) (closeRec n1 x1 b2)
  | a_WSigma psi1 A1 B1 => a_WSigma psi1 (closeRec n1 x1 A1) (closeRec (n1+1) x1 B1)
  | a_WPair a2 psi1 b1 => a_WPair (closeRec n1 x1 a2) psi1 (closeRec n1 x1 b1)
  | a_LetPair psi1 a2 b1 => a_LetPair psi1 (closeRec n1 x1 a2) (closeRec (n1+1) x1 b1)
  | a_SSigma psi1 A1 B1 => a_SSigma psi1 (closeRec n1 x1 A1) (closeRec (n1+1) x1 B1)
  | a_SPair a2 psi1 b1 => a_SPair (closeRec n1 x1 a2) psi1 (closeRec n1 x1 b1)
  | a_Proj1 psi1 a2 => a_Proj1 psi1 (closeRec n1 x1 a2)
  | a_Proj2 psi1 a2 => a_Proj2 psi1 (closeRec n1 x1 a2)
def close_tm_wrt_tm {cfg : Spec} (x : Nat) (a : tm cfg) := closeRec 0 x a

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
inductive CDefEq (cfg : Spec) : (econtext cfg) → cfg.grade → cfg.grade → (tm cfg) → (tm cfg) → Prop where
  | CDefEq_Leq : ∀ (P:(econtext cfg)) (phi phi0:cfg.grade) (a b:(tm cfg)),
     ( cfg.le phi0 phi = true ) →
     DefEq cfg P phi a b →
     CDefEq cfg P phi phi0 a b
  | CDefEq_Nleq : ∀ (P:(econtext cfg)) (phi phi0:cfg.grade) (a b:(tm cfg)),
     lc_tm cfg a →
     lc_tm cfg b →
     Not ( ( ( cfg.le phi0 phi = true ) ) ) →
     uniq P →
     CDefEq cfg P phi phi0 a b

inductive DefEq (cfg : Spec) : (econtext cfg) → cfg.grade → (tm cfg) → (tm cfg) → Prop where
  | Eq_Refl : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a:(tm cfg)),
     Grade cfg P psi a →
     DefEq cfg P psi a a
  | Eq_Trans : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a c b:(tm cfg)),
     DefEq cfg P psi a b →
     DefEq cfg P psi b c →
     DefEq cfg P psi a c
  | Eq_Sym : ∀ (P:(econtext cfg)) (psi:cfg.grade) (b a:(tm cfg)),
     DefEq cfg P psi a b →
     DefEq cfg P psi b a
  | Eq_Beta : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a b:(tm cfg)),
     Grade cfg P psi a →
     Step cfg a b →
     Grade cfg P psi b →
     DefEq cfg P psi a b
  | Eq_Pi : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 B1 A2 B2:(tm cfg)),
     DefEq cfg P psi A1 A2 →
     ( ∀ x , x ∉ L → DefEq cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B1 (a_Var_f x) ) ( open_tm_wrt_tm B2 (a_Var_f x) ) ) →
     DefEq cfg P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2)
  | Eq_Abs : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 b1 A2 b2:(tm cfg)),
     CDefEq cfg P psi cfg.top A1 A2 →
     ( ∀ x , x ∉ L → DefEq cfg ( ( x ~: psi0 ) ++ P ) psi ( open_tm_wrt_tm b1 (a_Var_f x) ) ( open_tm_wrt_tm b2 (a_Var_f x) ) ) →
     DefEq cfg P psi (a_Abs psi0 A1 b1) (a_Abs psi0 A2 b2)
  | Eq_App : ∀ (P:(econtext cfg)) (psi:cfg.grade) (b1:(tm cfg)) (psi0:cfg.grade) (a1 b2 a2:(tm cfg)),
     DefEq cfg P psi b1 b2 →
     CDefEq cfg P psi psi0 a1 a2 →
     DefEq cfg P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)
  | Eq_PiFst : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A1 A2:(tm cfg)) (psi0:cfg.grade) (B1 B2:(tm cfg)),
     DefEq cfg P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) →
     DefEq cfg P psi A1 A2
  | Eq_PiSnd : ∀ (P:(econtext cfg)) (psi:cfg.grade) (B1 a1 B2 a2:(tm cfg)) (psi0:cfg.grade) (A1 A2:(tm cfg)),
     DefEq cfg P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) →
     DefEq cfg P psi a1 a2 →
     DefEq cfg P psi (open_tm_wrt_tm B1 a1 ) (open_tm_wrt_tm B2 a2 )
  | Eq_WSigma : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 B1 A2 B2:(tm cfg)),
     DefEq cfg P psi A1 A2 →
     ( ∀ x , x ∉ L → DefEq cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B1 (a_Var_f x) ) ( open_tm_wrt_tm B2 (a_Var_f x) ) ) →
     DefEq cfg P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2)
  | Eq_WSigmaFst : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A1 A2:(tm cfg)) (psi0:cfg.grade) (B1 B2:(tm cfg)),
     DefEq cfg P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) →
     DefEq cfg P psi A1 A2
  | Eq_WSigmaSnd : ∀ (P:(econtext cfg)) (psi:cfg.grade) (B1 a B2:(tm cfg)) (psi0:cfg.grade) (A1 A2:(tm cfg)),
     DefEq cfg P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) →
     Grade cfg P psi a →
     DefEq cfg P psi (open_tm_wrt_tm B1 a ) (open_tm_wrt_tm B2 a )
  | Eq_WPair : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1:(tm cfg)) (psi0:cfg.grade) (b1 a2 b2:(tm cfg)),
     CDefEq cfg P psi psi0 a1 a2 →
     DefEq cfg P psi b1 b2 →
     DefEq cfg P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)
  | Eq_LetPair : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 b1 a2 b2:(tm cfg)),
     DefEq cfg P psi a1 a2 →
     ( ∀ x , x ∉ L → DefEq cfg ( ( x ~: psi0 ) ++ P ) psi ( open_tm_wrt_tm b1 (a_Var_f x) ) ( open_tm_wrt_tm b2 (a_Var_f x) ) ) →
     DefEq cfg P psi (a_LetPair psi0 a1 b1) (a_LetPair psi0 a2 b2)
  | Eq_SSigma : ∀ (L:vars) (P:(econtext cfg)) (psi psi0:cfg.grade) (A1 B1 A2 B2:(tm cfg)),
     DefEq cfg P psi A1 A2 →
     ( ∀ x , x ∉ L → DefEq cfg ( ( x ~: psi ) ++ P ) psi ( open_tm_wrt_tm B1 (a_Var_f x) ) ( open_tm_wrt_tm B2 (a_Var_f x) ) ) →
     DefEq cfg P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2)
  | Eq_SSigmaFst : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A1 A2:(tm cfg)) (psi0:cfg.grade) (B1 B2:(tm cfg)),
     DefEq cfg P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) →
     DefEq cfg P psi A1 A2
  | Eq_SSigmaSnd : ∀ (P:(econtext cfg)) (psi:cfg.grade) (B1 a1 B2 a2:(tm cfg)) (psi0:cfg.grade) (A1 A2:(tm cfg)),
     DefEq cfg P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) →
     DefEq cfg P psi a1 a2 →
     DefEq cfg P psi (open_tm_wrt_tm B1 a1 ) (open_tm_wrt_tm B2 a2 )
  | Eq_SPair : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1:(tm cfg)) (psi0:cfg.grade) (b1 a2 b2:(tm cfg)),
     CDefEq cfg P psi psi0 a1 a2 →
     DefEq cfg P psi b1 b2 →
     DefEq cfg P psi (a_SPair a1 psi0 b1) (a_SPair a2 psi0 b2)
  | Eq_Proj1 : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 a2:(tm cfg)),
     DefEq cfg P psi a1 a2 →
     ( cfg.le psi0 psi = true ) →
     DefEq cfg P psi (a_Proj1 psi0 a1) (a_Proj1 psi0 a2)
  | Eq_Proj2 : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a1 a2:(tm cfg)),
     DefEq cfg P psi a1 a2 →
     DefEq cfg P psi (a_Proj2 psi0 a1) (a_Proj2 psi0 a2)
  | Eq_Sum : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A1 A2 A1' A2':(tm cfg)),
     DefEq cfg P psi A1 A1' →
     DefEq cfg P psi A2 A2' →
     DefEq cfg P psi (a_Sum A1 A2) (a_Sum A1' A2')
  | Eq_SumFst : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A1 A1' A2 A2':(tm cfg)),
     DefEq cfg P psi (a_Sum A1 A2) (a_Sum A1' A2') →
     DefEq cfg P psi A1 A1'
  | Eq_SumSnd : ∀ (P:(econtext cfg)) (psi:cfg.grade) (A2 A2' A1 A1':(tm cfg)),
     DefEq cfg P psi (a_Sum A1 A2) (a_Sum A1' A2') →
     DefEq cfg P psi A2 A2'
  | Eq_Inj1 : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a1 a1':(tm cfg)),
     DefEq cfg P psi a1 a1' →
     DefEq cfg P psi (a_Inj1 a1) (a_Inj1 a1')
  | Eq_Inj2 : ∀ (P:(econtext cfg)) (psi:cfg.grade) (a2 a2':(tm cfg)),
     DefEq cfg P psi a2 a2' →
     DefEq cfg P psi (a_Inj2 a2) (a_Inj2 a2')
  | Eq_Case : ∀ (P:(econtext cfg)) (psi psi0:cfg.grade) (a b1 b2 a' b1' b2':(tm cfg)),
     DefEq cfg P psi a a' →
     DefEq cfg P psi b1 b1' →
     DefEq cfg P psi b2 b2' →
     ( cfg.le psi0 psi = true ) →
     DefEq cfg P psi (a_Case psi0 a b1 b2) (a_Case psi0 a' b1' b2')
  | Eq_TyUnit : ∀ (P:(econtext cfg)) (psi:cfg.grade),
     uniq P →
     DefEq cfg P psi a_TyUnit a_TyUnit
  | Eq_TmUnit : ∀ (P:(econtext cfg)) (psi:cfg.grade),
     uniq P →
     DefEq cfg P psi a_TmUnit a_TmUnit
  | Eq_SubstIrrel : ∀ (L:vars) (P:(econtext cfg)) (phi:cfg.grade) (b1 a1 b2 a2:(tm cfg)) (psi:cfg.grade),
     lc_tm cfg a1 →
     lc_tm cfg a2 →
     True →
     True →
     ( ∀ x , x ∉ L → DefEq cfg ( ( x ~: psi ) ++ P ) phi ( open_tm_wrt_tm b1 (a_Var_f x) ) ( open_tm_wrt_tm b2 (a_Var_f x) ) ) →
     Not ( ( ( cfg.le psi phi = true ) ) ) →
     DefEq cfg P phi (open_tm_wrt_tm b1 a1 ) (open_tm_wrt_tm b2 a2 )
end

inductive Typing (cfg : Spec) : (context cfg) → cfg.grade → (tm cfg) → (tm cfg) → Prop where
  | T_Type : ∀ (W:(context cfg)) (psi:cfg.grade) (s1 s2:cfg.sortTy),
     uniq W →
     ( cfg.le psi cfg.c = true ) →
     cfg.ax s1 s2 →
     Typing cfg W psi (a_Type s1) (a_Type s2)
  | T_Conv : ∀ (W:(context cfg)) (psi:cfg.grade) (a B A:(tm cfg)) (s:cfg.sortTy),
     Typing cfg W psi a A →
     DefEq cfg (labels (meet_ctx_l cfg.c W ) ) cfg.c A B →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c B (a_Type s) →
     Typing cfg W psi a B
  | T_Var : ∀ (W:(context cfg)) (psi:cfg.grade) (x:tmvar) (A:(tm cfg)) (psi0:cfg.grade),
     uniq W →
     ( cfg.le psi0 psi = true ) →
     binds x ( psi0 , A ) W →
     ( cfg.le psi cfg.c = true ) →
     Typing cfg W psi (a_Var_f x) A
  | T_Pi : ∀ (L:vars) (W:(context cfg)) (psi psi0:cfg.grade) (A B:(tm cfg)) (s3 s1 s2:cfg.sortTy),
     Typing cfg W psi A (a_Type s1) →
     ( ∀ x , x ∉ L → Typing cfg ( ( x ~: ( psi , A )) ++ W ) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) →
     cfg.rule_pi s1 s2 s3 →
     Typing cfg W psi (a_Pi psi0 A B) (a_Type s3)
  | T_Abs : ∀ (L:vars) (W:(context cfg)) (psi psi0:cfg.grade) (A b B:(tm cfg)) (s:cfg.sortTy),
     ( ∀ x , x ∉ L → Typing cfg ( ( x ~: ( (cfg.join psi0 psi ) , A )) ++ W ) psi ( open_tm_wrt_tm b (a_Var_f x) ) ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c ( (a_Pi psi0 A B) ) (a_Type s) →
     Typing cfg W psi (a_Abs psi0 A b) (a_Pi psi0 A B)
  | T_App : ∀ (W:(context cfg)) (psi:cfg.grade) (b:(tm cfg)) (psi0:cfg.grade) (a B A:(tm cfg)),
     Typing cfg W psi b (a_Pi psi0 A B) →
     Typing cfg W (cfg.join psi0 psi ) a A →
     ( cfg.le psi0 cfg.c = true ) →
     Typing cfg W psi (a_App b psi0 a) (open_tm_wrt_tm B a )
  | T_AppIrrel : ∀ (W:(context cfg)) (psi:cfg.grade) (b:(tm cfg)) (psi0:cfg.grade) (a B A:(tm cfg)),
     Typing cfg W psi b (a_Pi psi0 A B) →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c a A →
     ( cfg.le cfg.c psi0 = true ∧ cfg.c ≠ psi0 ) →
     Typing cfg W psi (a_App b psi0 a) (open_tm_wrt_tm B a )
  | T_WSigma : ∀ (L:vars) (W:(context cfg)) (psi psi0:cfg.grade) (A B:(tm cfg)) (s3 s1 s2:cfg.sortTy),
     Typing cfg W psi A (a_Type s1) →
     ( ∀ x , x ∉ L → Typing cfg ( ( x ~: ( psi , A )) ++ W ) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) →
     cfg.rule_sig s1 s2 s3 →
     Typing cfg W psi (a_WSigma psi0 A B) (a_Type s3)
  | T_WPair : ∀ (W:(context cfg)) (psi:cfg.grade) (a:(tm cfg)) (psi0:cfg.grade) (b A B:(tm cfg)) (s:cfg.sortTy),
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c ( (a_WSigma psi0 A B) ) (a_Type s) →
     Typing cfg W (cfg.join psi0 psi ) a A →
     Typing cfg W psi b (open_tm_wrt_tm B a ) →
     ( cfg.le psi0 cfg.c = true ) →
     Typing cfg W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)
  | T_WPairIrrel : ∀ (W:(context cfg)) (psi:cfg.grade) (a:(tm cfg)) (psi0:cfg.grade) (b A B:(tm cfg)) (s:cfg.sortTy),
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c ( (a_WSigma psi0 A B) ) (a_Type s) →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c a A →
     ( cfg.le cfg.c psi0 = true ∧ cfg.c ≠ psi0 ) →
     Typing cfg W psi b (open_tm_wrt_tm B a ) →
     Typing cfg W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)
  | T_LetPair : ∀ (L:vars) (W:(context cfg)) (psi psi0:cfg.grade) (a c C B A:(tm cfg)) (s:cfg.sortTy),
     ( ∀ x , x ∉ L →
     Typing cfg ((x ~: (cfg.c, a_WSigma psi0 A B)) ++ meet_ctx_l cfg.c W) cfg.c (open_tm_wrt_tm C (a_Var_f x)) (a_Type s)) →
     Typing cfg W psi a (a_WSigma psi0 A B) →
     ( ∀ x , x ∉ L →
     ∀ y, y ∉ (x :: L) →
     Typing cfg ((x ~: ((cfg.join psi0 psi), A)) ++ W) psi (open_tm_wrt_tm c (a_Var_f x))
     (a_Pi cfg.bot (open_tm_wrt_tm B (a_Var_f x))
     (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y)))))) →
     (Typing cfg W psi (a_LetPair psi0 a c) (open_tm_wrt_tm C a))
  | T_SSigma : ∀ (L:vars) (W:(context cfg)) (psi psi0:cfg.grade) (A B:(tm cfg)) (s3 s1 s2:cfg.sortTy),
     Typing cfg W psi A (a_Type s1) →
     ( ∀ x , x ∉ L → Typing cfg ( ( x ~: ( psi , A )) ++ W ) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) →
     cfg.rule_sig s1 s2 s3 →
     Typing cfg W psi (a_SSigma psi0 A B) (a_Type s3)
  | T_SPair : ∀ (W:(context cfg)) (psi:cfg.grade) (a:(tm cfg)) (psi0:cfg.grade) (b A B:(tm cfg)) (s:cfg.sortTy),
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c (a_SSigma psi0 A B) (a_Type s) →
     Typing cfg W (cfg.join psi0 psi ) a A →
     Typing cfg W psi b (open_tm_wrt_tm B a ) →
     ( cfg.le psi0 cfg.c = true ) →
     Typing cfg W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)
  | T_Proj1 : ∀ (W:(context cfg)) (psi psi0:cfg.grade) (a A B:(tm cfg)),
     Typing cfg W psi a (a_SSigma psi0 A B) →
     ( cfg.le psi0 psi = true ) →
     Typing cfg W psi (a_Proj1 psi0 a) A
  | T_Proj2 : ∀ (W:(context cfg)) (psi psi0:cfg.grade) (a B A:(tm cfg)),
     Typing cfg W psi a (a_SSigma psi0 A B) →
     ( cfg.le psi0 cfg.c = true ) →
     Typing cfg W psi (a_Proj2 psi0 a) (open_tm_wrt_tm B (a_Proj1 psi0 a) )
  | T_Sum : ∀ (W:(context cfg)) (psi:cfg.grade) (A B:(tm cfg)) (s:cfg.sortTy),
     Typing cfg W psi A (a_Type s) →
     Typing cfg W psi B (a_Type s) →
     Typing cfg W psi (a_Sum A B) (a_Type s)
  | T_Inj1 : ∀ (W:(context cfg)) (psi:cfg.grade) (a1 A1 A2:(tm cfg)) (s:cfg.sortTy),
     Typing cfg W psi a1 A1 →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c (a_Sum A1 A2) (a_Type s) →
     Typing cfg W psi (a_Inj1 a1) (a_Sum A1 A2)
  | T_Inj2 : ∀ (W:(context cfg)) (psi:cfg.grade) (a2 A1 A2:(tm cfg)) (s:cfg.sortTy),
     Typing cfg W psi a2 A2 →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c (a_Sum A1 A2) (a_Type s) →
     Typing cfg W psi (a_Inj2 a2) (a_Sum A1 A2)
  | T_Case : ∀ (L:vars) (W:(context cfg)) (psi psi0:cfg.grade) (a b1 b2 B:(tm cfg)) (A1 A2 B1 B2:(tm cfg)) s,
     ( ∀ z, z ∉ L → Typing cfg ( ( ( z ~: ( cfg.c , (a_Sum A1 A2) )) ++ ( (meet_ctx_l cfg.c W ) ) ) ) cfg.c (open_tm_wrt_tm B (a_Var_f z)) (a_Type s)) →
     Typing cfg W psi a (a_Sum A1 A2) →
     ( ∀ x , x ∉ L → ( open_tm_wrt_tm B1 (a_Var_f x) ) = (open_tm_wrt_tm B (a_Inj1 (a_Var_f x)) ) ) →
     ( ∀ y , y ∉ L → ( open_tm_wrt_tm B2 (a_Var_f y) ) = (open_tm_wrt_tm B (a_Inj2 (a_Var_f y)) ) ) →
     Typing cfg W psi b1 (a_Pi psi0 A1 B1) →
     Typing cfg W psi b2 (a_Pi psi0 A2 B2) →
     ( cfg.le psi0 psi = true ) →
     Typing cfg W psi (a_Case psi0 a b1 b2) (open_tm_wrt_tm B a )
  | T_TmUnit : ∀ (W:(context cfg)) (psi:cfg.grade) (s:cfg.sortTy),
     uniq W →
     ( cfg.le psi cfg.c = true ) →
     Typing cfg W psi a_TyUnit (a_Type s)
  | T_TyUnit : ∀ (W:(context cfg)) (psi:cfg.grade),
     uniq W →
     ( cfg.le psi cfg.c = true ) →
     Typing cfg W psi a_TmUnit a_TyUnit

inductive Ctx (cfg : Spec) : (context cfg) → Prop where
  | Ctx_Empty :
     Ctx cfg []
  | Ctx_Cons : ∀ (W:(context cfg)) (x:tmvar) (psi0:cfg.grade) (A:(tm cfg)) (s:cfg.sortTy),
     Ctx cfg W →
     Typing cfg (meet_ctx_l cfg.c W ) cfg.c A (a_Type s) →
     x ∉ (W.map Prod.fst) →
     Ctx cfg ( ( x ~: ( psi0 , A )) ++ W )

inductive ValueType (cfg : Spec) : (tm cfg) → Prop where
  | ValueType_Type : ∀ (s:cfg.sortTy),
     ValueType cfg (a_Type s)
  | ValueType_Unit :
     ValueType cfg a_TyUnit
  | ValueType_Pi : ∀ (psi:cfg.grade) (A B:(tm cfg)),
     lc_tm cfg A →
     lc_tm cfg (a_Pi psi A B) →
     ValueType cfg (a_Pi psi A B)
  | ValueType_WSigma : ∀ (psi:cfg.grade) (A B:(tm cfg)),
     lc_tm cfg A →
     lc_tm cfg (a_WSigma psi A B) →
     ValueType cfg (a_WSigma psi A B)
  | ValueType_SSigma : ∀ (psi:cfg.grade) (A B:(tm cfg)),
     lc_tm cfg A →
     lc_tm cfg (a_SSigma psi A B) →
     ValueType cfg (a_SSigma psi A B)
  | ValueType_Sum : ∀ (A B:(tm cfg)),
     lc_tm cfg A →
     lc_tm cfg B →
     ValueType cfg (a_Sum A B)

inductive Value (cfg : Spec) : (tm cfg) → Prop where
  | V_ValueType : ∀ (a:(tm cfg)),
     ValueType cfg a →
     Value cfg a
  | V_TmUnit :
     Value cfg a_TmUnit
  | V_Abs : ∀ (psi:cfg.grade) (A a:(tm cfg)),
     lc_tm cfg A →
     lc_tm cfg (a_Abs psi A a) →
     Value cfg (a_Abs psi A a)
  | V_WPair : ∀ (a:(tm cfg)) (psi:cfg.grade) (b:(tm cfg)),
     lc_tm cfg a →
     lc_tm cfg b →
     Value cfg (a_WPair a psi b)
  | V_SPair : ∀ (a:(tm cfg)) (psi:cfg.grade) (b:(tm cfg)),
     lc_tm cfg a →
     lc_tm cfg b →
     Value cfg (a_SPair a psi b)
  | V_Inj1 : ∀ (a:(tm cfg)),
     lc_tm cfg a →
     Value cfg (a_Inj1 a)
  | V_Inj2 : ∀ (a:(tm cfg)),
     lc_tm cfg a →
     Value cfg (a_Inj2 a)

theorem Typing_preservation (cfg : Spec) :
    ∀ W psi a A, Typing cfg W psi a A → Ctx cfg W →
     ∀ b, Step cfg a b → Typing cfg W psi b A := by
  sorry

theorem Typing_progress (cfg : Spec) :
    ∀ psi a A, Typing cfg [] psi a A → (∃ a', Step cfg a a') ∨ Value cfg a := by
  sorry

end DDC
