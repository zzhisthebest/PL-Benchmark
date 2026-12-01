namespace Qualitative
structure Spec where
  grade : Type
  sortTy : Type
  gradeEq : DecidableEq grade
  le : grade → grade → Bool
  meet : grade → grade → grade
  join : grade → grade → grade
  refl : ∀ x, le x x = true
  antisymm : ∀ x y, le x y = true → le y x = true → x = y
  trans : ∀ x y z, le x y = true → le y z = true → le x z = true
  glb : ∀ x y z, le z (meet x y) = true ↔ le z x = true ∧ le z y = true
  lub : ∀ x y z, le (join x y) z = true ↔ le x z = true ∧ le y z = true
  ax : sortTy → sortTy → Prop
  rule_pi : sortTy → sortTy → sortTy → Prop
  rule_sig : sortTy → sortTy → sortTy → Prop
  rule_eq : sortTy → sortTy → Prop
  rule_t : sortTy → sortTy → Prop
  rule_unit : sortTy → Prop
  rule_bool : sortTy → Prop
  regular : ∀ s, ∃ t, ax s t

abbrev tmvar := Nat
abbrev vars := List Nat
inductive tm (s : Spec) where
  | a_TyUnit : tm s
  | a_TmUnit : tm s
  | a_Pi : s.grade → tm s → tm s → tm s
  | a_Abs : s.grade → tm s → tm s → tm s
  | a_App : tm s → s.grade → tm s → tm s
  | a_Type : s.sortTy → tm s
  | a_Var_b : Nat → tm s
  | a_Var_f : tmvar → tm s
  | a_CEq : s.grade → tm s → tm s → s.grade → tm s → tm s
  | a_Refl : tm s
  | a_Transp : tm s → tm s → tm s
  | a_T : s.grade → tm s → tm s
  | a_Box : s.grade → tm s → tm s
  | a_Unbox : s.grade → tm s → tm s
  | a_SSigma : s.grade → tm s → tm s → tm s
  | a_SPair : tm s → s.grade → tm s → tm s
  | a_Proj1 : s.grade → tm s → tm s
  | a_Proj2 : s.grade → tm s → tm s
  | a_Bool : tm s
  | a_True : tm s
  | a_False : tm s
  | a_If : tm s → tm s → tm s → tm s
open tm
abbrev context (s : Spec) := List (Nat × (s.grade × tm s))
abbrev econtext (s : Spec) := List (Nat × s.grade)
def labels {s : Spec} (W : context s) : econtext s := W.map (fun p => (p.1, p.2.1))
def uniq (W : List (Nat × α)) := (W.map Prod.fst).Nodup
def binds (x : Nat) (v : α) (W : List (Nat × α)) := (x,v) ∈ W

def openRec {s : Spec} (k : Nat) (a5 : tm s) : tm s → tm s
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (openRec k a5 A) (openRec (k+1) a5 B)
  | a_Abs psi A a => a_Abs psi (openRec k a5 A) (openRec (k+1) a5 a)
  | a_App a psi b => a_App (openRec k a5 a) psi (openRec k a5 b)
  | a_Type s => a_Type s
  | a_Var_b j => if j < k then a_Var_b j else if j = k then a5 else a_Var_b (Nat.pred j)
  | a_Var_f x => a_Var_f x
  | a_CEq psi a b psi0 A => a_CEq psi (openRec k a5 a) (openRec k a5 b) psi0 (openRec k a5 A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (openRec k a5 a) (openRec k a5 b)
  | a_T psi A => a_T psi (openRec k a5 A)
  | a_Box psi a => a_Box psi (openRec k a5 a)
  | a_Unbox psi a => a_Unbox psi (openRec k a5 a)
  | a_SSigma psi A B => a_SSigma psi (openRec k a5 A) (openRec (k+1) a5 B)
  | a_SPair a psi b => a_SPair (openRec k a5 a) psi (openRec k a5 b)
  | a_Proj1 psi a => a_Proj1 psi (openRec k a5 a)
  | a_Proj2 psi a => a_Proj2 psi (openRec k a5 a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (openRec k a5 a) (openRec k a5 b0) (openRec k a5 b1)
def open_tm_wrt_tm {s : Spec} (body arg : tm s) := openRec 0 arg body

def Value {s : Spec} : tm s → Bool
  | a_SPair _ _ _ => true
  | a_SSigma _ _ _ => true
  | a_Pi _ _ _ => true
  | a_Abs _ _ _ => true
  | a_Type _ => true
  | a_CEq _ _ _ _ _ => true
  | a_Refl => true
  | a_Box _ _ => true
  | a_T _ _ => true
  | a_TyUnit => true
  | a_TmUnit => true
  | a_Bool => true
  | a_True => true
  | a_False => true
  | a_App _ _ _ => false
  | a_Var_b _ => false
  | a_Var_f _ => false
  | a_Transp _ _ => false
  | a_Unbox _ _ => false
  | a_Proj1 _ _ => false
  | a_Proj2 _ _ => false
  | a_If _ _ _ => false

inductive lc_tm (s : Spec) : (tm s) → Prop where
  | lc_a_TyUnit :
     (lc_tm s a_TyUnit)
  | lc_a_TmUnit :
     (lc_tm s a_TmUnit)
  | lc_a_Pi : ∀ (psi:s.grade) (A B:(tm s)),
     (lc_tm s A) →
     ( ∀ x , lc_tm s ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     (lc_tm s (a_Pi psi A B))
  | lc_a_Abs : ∀ (psi:s.grade) (A a:(tm s)),
     (lc_tm s A) →
     ( ∀ x , lc_tm s ( open_tm_wrt_tm a (a_Var_f x) ) ) →
     (lc_tm s (a_Abs psi A a))
  | lc_a_App : ∀ (a:(tm s)) (psi:s.grade) (b:(tm s)),
     (lc_tm s a) →
     (lc_tm s b) →
     (lc_tm s (a_App a psi b))
  | lc_a_Type : ∀ (univ:s.sortTy),
     (lc_tm s (a_Type univ))
  | lc_a_Var_f : ∀ (x:tmvar),
     (lc_tm s (a_Var_f x))
  | lc_a_CEq : ∀ (psi:s.grade) (a b:(tm s)) (psi0:s.grade) (A:(tm s)),
     (lc_tm s a) →
     (lc_tm s b) →
     (lc_tm s A) →
     (lc_tm s (a_CEq psi a b psi0 A))
  | lc_a_Refl :
     (lc_tm s a_Refl)
  | lc_a_Transp : ∀ (a b:(tm s)),
     (lc_tm s a) →
     (lc_tm s b) →
     (lc_tm s (a_Transp a b))
  | lc_a_T : ∀ (psi:s.grade) (A:(tm s)),
     (lc_tm s A) →
     (lc_tm s (a_T psi A))
  | lc_a_Box : ∀ (psi:s.grade) (a:(tm s)),
     (lc_tm s a) →
     (lc_tm s (a_Box psi a))
  | lc_a_Unbox : ∀ (psi:s.grade) (a:(tm s)),
     (lc_tm s a) →
     (lc_tm s (a_Unbox psi a))
  | lc_a_SSigma : ∀ (psi:s.grade) (A B:(tm s)),
     (lc_tm s A) →
     ( ∀ x , lc_tm s ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     (lc_tm s (a_SSigma psi A B))
  | lc_a_SPair : ∀ (a:(tm s)) (psi:s.grade) (b:(tm s)),
     (lc_tm s a) →
     (lc_tm s b) →
     (lc_tm s (a_SPair a psi b))
  | lc_a_Proj1 : ∀ (psi:s.grade) (a:(tm s)),
     (lc_tm s a) →
     (lc_tm s (a_Proj1 psi a))
  | lc_a_Proj2 : ∀ (psi:s.grade) (a:(tm s)),
     (lc_tm s a) →
     (lc_tm s (a_Proj2 psi a))
  | lc_a_Bool :
     (lc_tm s a_Bool)
  | lc_a_True :
     (lc_tm s a_True)
  | lc_a_False :
     (lc_tm s a_False)
  | lc_a_If : ∀ (a b0 b1:(tm s)),
     (lc_tm s a) →
     (lc_tm s b0) →
     (lc_tm s b1) →
     (lc_tm s (a_If a b0 b1))

mutual
inductive GDefEq (s : Spec) : (econtext s) → s.grade → (tm s) → (tm s) → Prop where
  | GE_Var : ∀ (P:(econtext s)) (psi:s.grade) (x:tmvar) (psi0:s.grade),
     uniq P →
     ( s.le psi0 psi = true ) →
     binds x psi0 P →
     GDefEq s P psi (a_Var_f x) (a_Var_f x)
  | GE_Type : ∀ (P:(econtext s)) (psi:s.grade) (univ:s.sortTy),
     uniq P →
     GDefEq s P psi (a_Type univ) (a_Type univ)
  | GE_Sym : ∀ (P:(econtext s)) (psi:s.grade) (b a:(tm s)),
     GDefEq s P psi a b →
     GDefEq s P psi b a
  | GE_Trans : ∀ (P:(econtext s)) (psi:s.grade) (a b b0:(tm s)),
     GDefEq s P psi a b0 →
     GDefEq s P psi b0 b →
     GDefEq s P psi a b
  | GE_App : ∀ (P:(econtext s)) (psi:s.grade) (b0:(tm s)) (psi0:s.grade) (a0 b1 a1:(tm s)),
     GDefEq s P psi b0 b1 →
     CGDefEq s P psi psi0 a0 a1 →
     GDefEq s P psi (a_App b0 psi0 a0) (a_App b1 psi0 a1)
  | GE_Abs : ∀ (L:vars) (P:(econtext s)) (psi psi0:s.grade) (A0 b0 A1 b1:(tm s)),
     lc_tm s A0 →
     lc_tm s A1 →
     ( ∀ x , x ∉ L → GDefEq s ( (x,psi0) :: P ) psi ( open_tm_wrt_tm b0 (a_Var_f x) ) ( open_tm_wrt_tm b1 (a_Var_f x) ) ) →
     GDefEq s P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1)
  | GE_Pi : ∀ (L:vars) (P:(econtext s)) (psi psi0:s.grade) (A0 B0 A1 B1:(tm s)),
     GDefEq s P psi A0 A1 →
     ( ∀ x , x ∉ L → GDefEq s ( (x,psi0) :: P ) psi ( open_tm_wrt_tm B0 (a_Var_f x) ) ( open_tm_wrt_tm B1 (a_Var_f x) ) ) →
     GDefEq s P psi (a_Pi psi0 A0 B0) (a_Pi psi0 A1 B1)
  | GE_AppAbs : ∀ (P:(econtext s)) (psi:s.grade) (a:(tm s)) (psi0:s.grade) (b0 a0 b1 A:(tm s)),
     GDefEq s P psi a (a_Abs psi0 A a0) →
     CGDefEq s P psi psi0 b0 b1 →
     GDefEq s P psi (a_App a psi0 b0) (open_tm_wrt_tm a0 b1 )
  | GE_Refl : ∀ (P:(econtext s)) (psi:s.grade),
     uniq P →
     GDefEq s P psi a_Refl a_Refl
  | GE_Transp : ∀ (P:(econtext s)) (psi:s.grade) (a0 b0 a1 b1:(tm s)),
     GDefEq s P psi a0 a1 →
     GDefEq s P psi b0 b1 →
     GDefEq s P psi (a_Transp a0 b0) (a_Transp a1 b1)
  | GE_CEq : ∀ (P:(econtext s)) (psi psi0:s.grade) (a0 b0:(tm s)) (psi1:s.grade) (A0 a1 b1 A1:(tm s)),
     lc_tm s A0 →
     lc_tm s A1 →
     GDefEq s P psi a0 a1 →
     GDefEq s P psi b0 b1 →
     ( s.le psi0 psi = true ) →
     GDefEq s P psi (a_CEq psi0 a0 b0 psi1 A0) (a_CEq psi0 a1 b1 psi1 A1)
  | GE_TranspRefl : ∀ (P:(econtext s)) (psi:s.grade) (a0 b0 b1:(tm s)),
     GDefEq s P psi a0 a_Refl →
     GDefEq s P psi b0 b1 →
     GDefEq s P psi (a_Transp a0 b0) b1
  | GE_T : ∀ (P:(econtext s)) (psi psi0:s.grade) (A B:(tm s)),
     GDefEq s P psi A B →
     GDefEq s P psi (a_T psi0 A) (a_T psi0 B)
  | GE_Box : ∀ (P:(econtext s)) (psi psi0:s.grade) (a b:(tm s)),
     CGDefEq s P psi psi0 a b →
     GDefEq s P psi (a_Box psi0 a) (a_Box psi0 b)
  | GE_Unbox : ∀ (P:(econtext s)) (psi psi0:s.grade) (a b:(tm s)),
     GDefEq s P psi a b →
     ( s.le psi0 psi = true ) →
     GDefEq s P psi (a_Unbox psi0 a) (a_Unbox psi0 b)
  | GE_UnboxBox : ∀ (P:(econtext s)) (psi psi0:s.grade) (a b:(tm s)),
     GDefEq s P psi a (a_Box psi0 b) →
     ( s.le psi0 psi = true ) →
     GDefEq s P psi (a_Unbox psi0 a) b
  | GE_Proj1Cong : ∀ (P:(econtext s)) (psi psi0:s.grade) (a0 a1:(tm s)),
     GDefEq s P psi a0 a1 →
     ( s.le psi0 psi = true ) →
     GDefEq s P psi (a_Proj1 psi0 a0) (a_Proj1 psi0 a1)
  | GE_Proj2Cong : ∀ (P:(econtext s)) (psi psi0:s.grade) (a0 a1:(tm s)),
     GDefEq s P psi a0 a1 →
     GDefEq s P psi (a_Proj2 psi0 a0) (a_Proj2 psi0 a1)
  | GE_Proj1Beta : ∀ (P:(econtext s)) (psi psi0:s.grade) (b a1 a2:(tm s)),
     GDefEq s P psi b (a_SPair a1 psi0 a2) →
     ( s.le psi0 psi = true ) →
     GDefEq s P psi (a_Proj1 psi0 b) a1
  | GE_Proj2Beta : ∀ (P:(econtext s)) (psi psi0:s.grade) (b a2 a1:(tm s)),
     GDefEq s P psi b (a_SPair a1 psi0 a2) →
     GDefEq s P psi (a_Proj2 psi0 b) a2
  | GE_SPair : ∀ (P:(econtext s)) (psi:s.grade) (a0:(tm s)) (psi0:s.grade) (b0 a1 b1:(tm s)),
     CGDefEq s P psi psi0 a0 a1 →
     GDefEq s P psi b0 b1 →
     GDefEq s P psi (a_SPair a0 psi0 b0) (a_SPair a1 psi0 b1)
  | GE_SSigma : ∀ (L:vars) (P:(econtext s)) (psi psi0:s.grade) (A0 B0 A1 B1:(tm s)),
     GDefEq s P psi A0 A1 →
     ( ∀ x , x ∉ L → GDefEq s ( (x,psi0) :: P ) psi ( open_tm_wrt_tm B0 (a_Var_f x) ) ( open_tm_wrt_tm B1 (a_Var_f x) ) ) →
     GDefEq s P psi (a_SSigma psi0 A0 B0) (a_SSigma psi0 A1 B1)
  | GE_TyUnit : ∀ (P:(econtext s)) (psi:s.grade),
     uniq P →
     GDefEq s P psi a_TyUnit a_TyUnit
  | GE_TmUnit : ∀ (P:(econtext s)) (psi:s.grade),
     uniq P →
     GDefEq s P psi a_TmUnit a_TmUnit
  | GE_Bool : ∀ (P:(econtext s)) (psi:s.grade),
     uniq P →
     GDefEq s P psi a_Bool a_Bool
  | GE_True : ∀ (P:(econtext s)) (psi:s.grade),
     uniq P →
     GDefEq s P psi a_True a_True
  | GE_False : ∀ (P:(econtext s)) (psi:s.grade),
     uniq P →
     GDefEq s P psi a_False a_False
  | GE_If : ∀ (P:(econtext s)) (psi:s.grade) (a0 b0 b1 a1 b2 b3:(tm s)),
     GDefEq s P psi a0 a1 →
     GDefEq s P psi b0 b2 →
     GDefEq s P psi b1 b3 →
     GDefEq s P psi (a_If a0 b0 b1) (a_If a1 b2 b3)
  | GE_IfTrue : ∀ (P:(econtext s)) (psi:s.grade) (a0 b0 b1 b2 b3:(tm s)),
     GDefEq s P psi a0 a_True →
     GDefEq s P psi b0 b2 →
     GDefEq s P psi b1 b3 →
     GDefEq s P psi (a_If a0 b0 b1) b2
  | GE_IfFalse : ∀ (P:(econtext s)) (psi:s.grade) (a0 b0 b1 b3 b2:(tm s)),
     GDefEq s P psi a0 a_False →
     GDefEq s P psi b0 b2 →
     GDefEq s P psi b1 b3 →
     GDefEq s P psi (a_If a0 b0 b1) b3

inductive CGDefEq (s : Spec) : (econtext s) → s.grade → s.grade → (tm s) → (tm s) → Prop where
  | CGE_Leq : ∀ (P:(econtext s)) (psi psi0:s.grade) (a b:(tm s)),
     ( s.le psi0 psi = true ) →
     GDefEq s P psi a b →
     CGDefEq s P psi psi0 a b
  | CGE_NLeq : ∀ (P:(econtext s)) (psi psi0:s.grade) (a b:(tm s)),
     lc_tm s a →
     lc_tm s b →
     Not ( s.le psi0 psi = true ) →
     uniq P →
     CGDefEq s P psi psi0 a b
end

inductive DefEq (s : Spec) : (econtext s) → (tm s) → (tm s) → Prop where
  | E_One : ∀ (P:(econtext s)) (a b:(tm s)) (psi:s.grade),
     GDefEq s P psi a b →
     DefEq s P a b
  | E_Trans : ∀ (P:(econtext s)) (a b b0:(tm s)),
     DefEq s P a b0 →
     DefEq s P b0 b →
     DefEq s P a b

mutual
inductive Ctx (s : Spec) : (context s) → Prop where
  | Ctx_Empty :
     Ctx s []
  | Ctx_Cons : ∀ (W:(context s)) (x:tmvar) (psi0:s.grade) (A:(tm s)) (psi:s.grade) (univ:s.sortTy),
     Ctx s W →
     Typing s W psi A (a_Type univ) →
     x ∉ (W.map Prod.fst) →
     Ctx s ( (x,psi0,A) :: W )

inductive Typing (s : Spec) : (context s) → s.grade → (tm s) → (tm s) → Prop where
  | T_Type : ∀ (W:(context s)) (psi:s.grade) (s1 s2:s.sortTy),
     Ctx s W →
     s.ax s1 s2 →
     Typing s W psi (a_Type s1) (a_Type s2)
  | T_Var : ∀ (W:(context s)) (psi:s.grade) (x:tmvar) (A:(tm s)) (psi0:s.grade),
     Ctx s W →
     ( s.le psi0 psi = true ) →
     binds x ( psi0 , A ) W →
     Typing s W psi (a_Var_f x) A
  | T_Pi : ∀ (L:vars) (W:(context s)) (psi psi0:s.grade) (A B:(tm s)) (s3 s1 s2:s.sortTy),
     Typing s W psi A (a_Type s1) →
     ( ∀ x , x ∉ L → Typing s ( (x,psi0,A) :: W ) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) →
     s.rule_pi s1 s2 s3 →
     Typing s W psi (a_Pi psi0 A B) (a_Type s3)
  | T_Abs : ∀ (L:vars) (W:(context s)) (psi psi0:s.grade) (A b B:(tm s)) (psi1:s.grade) (univ:s.sortTy),
     ( ∀ x , x ∉ L → Typing s ( (x,psi0,A) :: W ) psi ( open_tm_wrt_tm b (a_Var_f x) ) ( open_tm_wrt_tm B (a_Var_f x) ) ) →
     Typing s W psi1 ( (a_Pi psi0 A B) ) (a_Type univ) →
     Typing s W psi (a_Abs psi0 A b) (a_Pi psi0 A B)
  | T_App : ∀ (W:(context s)) (psi:s.grade) (b:(tm s)) (psi0:s.grade) (a B A:(tm s)),
     Typing s W psi b (a_Pi psi0 A B) →
     Typing s W psi0 a A →
     Typing s W psi (a_App b psi0 a) (open_tm_wrt_tm B a )
  | T_Conv : ∀ (W:(context s)) (psi:s.grade) (a B A:(tm s)) (psi0:s.grade) (univ:s.sortTy),
     Typing s W psi a A →
     Typing s W psi0 B (a_Type univ) →
     DefEq s (labels W ) A B →
     Typing s W psi a B
  | T_Refl : ∀ (W:(context s)) (psi psi0:s.grade) (a:(tm s)) (psi1:s.grade) (A:(tm s)) (psi2:s.grade) (univ:s.sortTy),
     Typing s W psi2 (a_CEq psi0 a a psi1 A) (a_Type univ) →
     Typing s W psi a_Refl (a_CEq psi0 a a psi1 A)
  | T_CEq : ∀ (W:(context s)) (psi psi0:s.grade) (a b:(tm s)) (psi1:s.grade) (A:(tm s)) (s2:s.sortTy) (psi2:s.grade) (s1:s.sortTy),
     Typing s W psi1 a A →
     Typing s W psi1 b A →
     Typing s W psi2 A (a_Type s1) →
     s.rule_eq s1 s2 →
     ( s.le psi1 psi0 = true ) →
     ( s.le psi0 psi = true ) →
     Typing s W psi (a_CEq psi0 a b psi1 A) (a_Type s2)
  | T_Transp : ∀ (L:vars) (W:(context s)) (psi:s.grade) (a b B a1:(tm s)) (psi0:s.grade) (A:(tm s)) (psi1:s.grade) (univ:s.sortTy) (a0:(tm s)) (psi2:s.grade) (s1:s.sortTy),
     ( ∀ x , x ∉ L → Typing s ( (x,psi1,A) :: W ) psi0 ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type univ) ) →
     Typing s W psi a (a_CEq psi0 a0 a1 psi1 A) →
     Typing s W psi b (open_tm_wrt_tm B a0 ) →
     Typing s W psi2 A (a_Type s1) →
     Typing s W psi (a_Transp a b) (open_tm_wrt_tm B a1 )
  | T_T : ∀ (W:(context s)) (psi psi0:s.grade) (A:(tm s)) (s2 s1:s.sortTy),
     Typing s W psi A (a_Type s1) →
     s.rule_t s1 s2 →
     Typing s W psi (a_T psi0 A) (a_Type s2)
  | T_Box : ∀ (W:(context s)) (psi psi0:s.grade) (a A:(tm s)) (psi1:s.grade) (univ:s.sortTy),
     Typing s W psi0 a A →
     Typing s W psi1 (a_T psi0 A) (a_Type univ) →
     Typing s W psi (a_Box psi0 a) (a_T psi0 A)
  | T_Unbox : ∀ (W:(context s)) (psi psi0:s.grade) (a A:(tm s)),
     Typing s W psi a (a_T psi0 A) →
     ( s.le psi0 psi = true ) →
     Typing s W psi (a_Unbox psi0 a) A
  | T_SSigma : ∀ (L:vars) (W:(context s)) (psi psi0:s.grade) (A B:(tm s)) (s3 s1 s2:s.sortTy),
     Typing s W psi A (a_Type s1) →
     ( ∀ x , x ∉ L → Typing s ( (x,psi0,A) :: W ) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) →
     s.rule_sig s1 s2 s3 →
     Typing s W psi (a_SSigma psi0 A B) (a_Type s3)
  | T_SPair : ∀ (W:(context s)) (psi:s.grade) (a:(tm s)) (psi0:s.grade) (b A B:(tm s)) (psi1:s.grade) (univ:s.sortTy),
     Typing s W psi1 (a_SSigma psi0 A B) (a_Type univ) →
     Typing s W psi0 a A →
     Typing s W psi b (open_tm_wrt_tm B a ) →
     Typing s W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)
  | T_Proj1 : ∀ (W:(context s)) (psi psi0:s.grade) (a A B:(tm s)),
     Typing s W psi a (a_SSigma psi0 A B) →
     ( s.le psi0 psi = true ) →
     Typing s W psi (a_Proj1 psi0 a) A
  | T_Proj2 : ∀ (W:(context s)) (psi psi0:s.grade) (a B A:(tm s)),
     Typing s W psi a (a_SSigma psi0 A B) →
     Typing s W psi0 (a_Proj1 psi0 a) A →
     Typing s W psi (a_Proj2 psi0 a) (open_tm_wrt_tm B (a_Proj1 psi0 a) )
  | T_TyUnit : ∀ (W:(context s)) (psi:s.grade) (univ:s.sortTy),
     Ctx s W →
     s.rule_unit univ →
     Typing s W psi a_TyUnit (a_Type univ)
  | T_TmUnit : ∀ (W:(context s)) (psi psi0:s.grade) (univ:s.sortTy),
     Typing s W psi0 a_TyUnit (a_Type univ) →
     Typing s W psi a_TmUnit a_TyUnit
  | T_Bool : ∀ (W:(context s)) (psi:s.grade) (univ:s.sortTy),
     Ctx s W →
     s.rule_bool univ →
     Typing s W psi a_Bool (a_Type univ)
  | T_True : ∀ (W:(context s)) (psi psi0:s.grade) (univ:s.sortTy),
     Typing s W psi0 a_Bool (a_Type univ) →
     Typing s W psi a_True a_Bool
  | T_False : ∀ (W:(context s)) (psi psi0:s.grade) (univ:s.sortTy),
     Typing s W psi0 a_Bool (a_Type univ) →
     Typing s W psi a_False a_Bool
  | T_If : ∀ (W:(context s)) (psi:s.grade) (a b0 b1 A:(tm s)),
     Typing s W psi a a_Bool →
     Typing s W psi b0 A →
     Typing s W psi b1 A →
     Typing s W psi (a_If a b0 b1) A
end

inductive Red (s : Spec) : (tm s) → (tm s) → Prop where
  | R_App : ∀ (a0:(tm s)) (psi0:s.grade) (b a1:(tm s)),
     lc_tm s b →
     Red s a0 a1 →
     Red s (a_App a0 psi0 b) (a_App a1 psi0 b)
  | R_AppAbs : ∀ (psi0:s.grade) (A a b:(tm s)),
     lc_tm s A →
     lc_tm s (a_Abs psi0 A a) →
     lc_tm s b →
     Red s (a_App ( (a_Abs psi0 A a) ) psi0 b) (open_tm_wrt_tm a b )
  | R_Transp : ∀ (a b a0:(tm s)),
     lc_tm s b →
     Red s a a0 →
     Red s (a_Transp a b) (a_Transp a0 b)
  | R_TranspRefl : ∀ (a:(tm s)),
     lc_tm s a →
     Red s (a_Transp a_Refl a) a
  | R_Unbox : ∀ (psi0:s.grade) (a a0:(tm s)),
     Red s a a0 →
     Red s (a_Unbox psi0 a) (a_Unbox psi0 a0)
  | R_UnboxBox : ∀ (psi0:s.grade) (a:(tm s)),
     lc_tm s a →
     Red s (a_Unbox psi0 ( (a_Box psi0 a) ) ) a
  | R_Proj1Cong : ∀ (psi:s.grade) (a a':(tm s)),
     Red s a a' →
     Red s (a_Proj1 psi a) (a_Proj1 psi a')
  | R_Proj2Cong : ∀ (psi:s.grade) (a a':(tm s)),
     Red s a a' →
     Red s (a_Proj2 psi a) (a_Proj2 psi a')
  | R_Proj1Beta : ∀ (psi:s.grade) (a1 a2:(tm s)),
     lc_tm s a2 →
     lc_tm s a1 →
     Red s (a_Proj1 psi (a_SPair a1 psi a2)) a1
  | R_Proj2Beta : ∀ (psi:s.grade) (a1 a2:(tm s)),
     lc_tm s a1 →
     lc_tm s a2 →
     Red s (a_Proj2 psi (a_SPair a1 psi a2)) a2
  | R_If : ∀ (a b0 b1 a':(tm s)),
     lc_tm s b0 →
     lc_tm s b1 →
     Red s a a' →
     Red s (a_If a b0 b1) (a_If a' b0 b1)
  | R_IfTrue : ∀ (b0 b1:(tm s)),
     lc_tm s b1 →
     lc_tm s b0 →
     Red s (a_If a_True b0 b1) b0
  | R_IfFalse : ∀ (b0 b1:(tm s)),
     lc_tm s b0 →
     lc_tm s b1 →
     Red s (a_If a_False b0 b1) b1

inductive Reds (s : Spec) : (tm s) → (tm s) → Prop where
  | Rs_Refl : ∀ (a:(tm s)),
     lc_tm s a →
     Reds s a a
  | Rs_Step : ∀ (a0 a1 b:(tm s)),
     Red s a0 b →
     Reds s b a1 →
     Reds s a0 a1

theorem non_interference (s : Spec) (ψ : s.grade) (a₀ b₀ v₀ v₁ : tm s) :
    GDefEq s [] ψ a₀ b₀ → Typing s [] ψ a₀ a_Bool → Typing s [] ψ b₀ a_Bool →
    Reds s a₀ v₀ → Reds s b₀ v₁ → Value v₀ = true → Value v₁ = true → v₀ = v₁ := by
  sorry
end Qualitative
