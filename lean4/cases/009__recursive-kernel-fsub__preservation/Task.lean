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


inductive exp where
  | exp_bvar (i : Nat) | exp_fvar (x : Atom)
  | exp_abs (t : Typ) (e : exp) | exp_app (e f : exp)
  | exp_tabs (t : Typ) (e : exp) | exp_tapp (e : exp) (t : Typ)
  | exp_nat | exp_unfold (t : Typ) (e : exp) | exp_fold (t : Typ) (e : exp)
  | exp_rcd_nil | exp_rcd_cons (i : Atom) (e f : exp) | exp_rcd_proj (e : exp) (i : Atom)
open exp

def expLabels : exp → List Atom
  | .exp_rcd_cons i _ e => i :: expLabels e
  | .exp_bvar _ | .exp_fvar _ | .exp_abs _ _ | .exp_app _ _ | .exp_tabs _ _ | .exp_tapp _ _ | .exp_nat | .exp_unfold _ _ | .exp_fold _ _ | .exp_rcd_nil | .exp_rcd_proj _ _ => []

inductive LcTy : Typ  →  Prop where
  | type_top :
      LcTy Typ.top
  | type_nat :
      LcTy Typ.nat
  | type_var : ∀ X,
      LcTy (Typ.fvar X)
  | type_arrow : ∀ T1 T2,
      LcTy T1  → 
      LcTy T2  → 
      LcTy (Typ.arrow T1 T2)
  | type_mu : ∀ (L : List Atom) T,
      (∀ X, X ∉ L  →  LcTy (openTT T (Typ.fvar X)))  → 
      LcTy (Typ.mu T)
  | type_all : ∀ (L : List Atom) T1 T2,
      LcTy T1  → 
      (∀ X, X ∉ L  →  LcTy (openTT T2 (Typ.fvar X)))  → 
      LcTy (Typ.all T1 T2)
  | type_label: ∀ l A,
      LcTy A  → 
      LcTy (Typ.label l A)
  | type_rcd_nil :
      LcTy Typ.rnil
  | type_rcd_cons : ∀ i T1 T2,
      LcTy T1  → 
      LcTy T2  → 
      RtType T2  → 
      LcTy (Typ.rcons i T1 T2)

def open_te_rec (K : Nat) (U : Typ) : exp → exp
  | exp_nat => exp_nat
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs  (openRec K U V)  (open_te_rec K U e1)
  | exp_app e1 e2 => exp_app  (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_tabs V e1 => exp_tabs (openRec K U V)  (open_te_rec (K+1) U e1)
  | exp_tapp e1 V => exp_tapp (open_te_rec K U e1) (openRec K U V)
  | exp_unfold V e => exp_unfold (openRec K U V) (open_te_rec K U e)
  | exp_fold V e => exp_fold (openRec K U V) (open_te_rec K U e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (open_te_rec K U e1) i


def open_ee_rec (k : Nat) (f : exp) : exp → exp
  | exp_nat => exp_nat
  | exp_bvar i => if k = i then f else (exp_bvar i)
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs V (open_ee_rec (k+1) f e1)
  | exp_app e1 e2 => exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_tabs V e1 => exp_tabs V (open_ee_rec k f e1)
  | exp_tapp e1 V => exp_tapp (open_ee_rec k f e1) V
  | exp_unfold V e => exp_unfold V (open_ee_rec k f e)
  | exp_fold V e => exp_fold V (open_ee_rec k f e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (open_ee_rec k f e1) i



def open_te (e : exp) (u : Typ) := open_te_rec 0 u e
def open_ee (e u : exp) := open_ee_rec 0 u e
inductive rt_expr : exp  →  Prop where
  | rt_expr_rcd_nil :
      rt_expr exp_rcd_nil
  | rt_expr_rcd_cons : ∀ i e1 e2,
      rt_expr (exp_rcd_cons i e1 e2)


inductive expr : exp  →  Prop where
  | expr_nat : expr exp_nat
  | expr_var : ∀ x,
      expr (exp_fvar x)
  | expr_abs : ∀ (L : List Atom) T e1,
      LcTy T  → 
      (∀ (x : Atom), x ∉ L  →  expr (open_ee e1 (exp_fvar x)))  → 
      expr (exp_abs T e1)
  | expr_app : ∀ e1 e2,
      expr e1  → 
      expr e2  → 
      expr (exp_app e1 e2)
  | expr_tabs : ∀ (L : List Atom) T e1,
      LcTy T  → 
      (∀ (X : Atom), X ∉ L  →  expr (open_te e1 (Typ.fvar X)))  → 
      expr (exp_tabs T e1)
  | expr_tapp : ∀ e1 V,
      expr e1  → 
      LcTy V  → 
      expr (exp_tapp e1 V)
  | expr_unfold: ∀ T e,
     LcTy T  → 
     expr e  → 
     expr (exp_unfold T e)
  | expr_fold: ∀ T e,
     LcTy T  → 
     expr e  → 
     expr (exp_fold T e)
  | expr_rcd_nil :
     expr exp_rcd_nil
  | expr_rcd_cons : ∀ i e1 e2,
     expr e1  → 
     expr e2  → 
     rt_expr e2  → 
     expr (exp_rcd_cons i e1 e2)
  | expr_rcd_proj : ∀ i e,
     expr e  → 
     expr (exp_rcd_proj e i)



def elookup (i : Atom) : exp → Option exp
  | .exp_rcd_cons j a b => if j = i then some a else elookup i b
  | .exp_bvar _ | .exp_fvar _ | .exp_abs _ _ | .exp_app _ _ | .exp_tabs _ _ | .exp_tapp _ _ | .exp_nat | .exp_unfold _ _ | .exp_fold _ _ | .exp_rcd_nil | .exp_rcd_proj _ _ => none

inductive typing : Env  →  exp  →  Typ  →  Prop where
  | typing_nat: ∀ G,
    WfEnv G  → 
    typing G (exp_nat) (Typ.nat)
  | typing_var : ∀ E x T,
      WfEnv E  → 
      (x, Binding.typ T) ∈ E  → 
      typing E (exp_fvar x) T
  | typing_abs : ∀ (L : List Atom) E V e1 T1,
      (∀ (x : Atom), x ∉ L  → 
        typing ((x, Binding.typ V) :: E) (open_ee e1 (exp_fvar x)) T1)  → 
      typing E (exp_abs V e1) (Typ.arrow V T1)
  | typing_app : ∀ T1 E e1 e2 T2,
      typing E e1 (Typ.arrow T1 T2)  → 
      typing E e2 T1  → 
      typing E (exp_app e1 e2) T2
  | typing_tabs : ∀ (L : List Atom) E V e1 T1,
      (∀ (X : Atom), X ∉ L  → 
        typing ((X, Binding.sub V) :: E) (open_te e1 (Typ.fvar X)) (openTT T1 (Typ.fvar X)))  → 
      typing E (exp_tabs V e1) (Typ.all V T1)
  | typing_tapp : ∀ T1 E e1 T T2,
      typing E e1 (Typ.all T1 T2)  → 
      Sub E T T1  → 
      typing E (exp_tapp e1 T) (openTT T2 T)
  | typing_fold : ∀ G A T e ,
      Sub G (Typ.mu A) T  → 
      typing G e (openTT A T)   → 
      typing G (exp_fold T e) T
  | typing_unfold : ∀ G A T e,
     typing G e A  →  Sub G A (Typ.mu T)  → 
     typing G (exp_unfold A e)  (openTT T A)
  | typing_sub : ∀ S E e T,
      typing E e S  → 
      Sub E S T  → 
      typing E e T
  | typing_proj : ∀ G e T i Ti,
      typing G e T  → 
      tlookup i T = some Ti  → 
      typing G (exp_rcd_proj e i) Ti
  | typing_rcd_nil : ∀ G,
      WfEnv G  → 
      typing G exp_rcd_nil Typ.rnil
  | typing_rcd_cons: ∀ G e1 e2 T1 T2 i,
      typing G e1 T1  → 
      typing G e2 T2  → 
      RtType T2  → 
      rt_expr e2  → 
      i ∉ (expLabels e2)  → 
      typing G (exp_rcd_cons i e1 e2) (Typ.rcons i T1 T2)


inductive value : exp  →  Prop where
  | value_abs : ∀ t1 T,
      expr (exp_abs T t1)  → 
      value (exp_abs T t1)
  | value_tabs : ∀ t1 T,
      expr (exp_tabs T t1)  → 
      value (exp_tabs T t1)
  | value_nat:
      value exp_nat
  | value_fold: ∀ T e,
      LcTy T  → 
      value e  → 
      value (exp_fold T e)
  | value_rcd_nil:
      value exp_rcd_nil
 | value_rcd_cons : ∀ i e1 e2,
      value e1  → 
      value e2  → 
      rt_expr e2  → 
      value (exp_rcd_cons i e1 e2)


inductive step : exp  →  exp  →  Prop where
 | step_beta : ∀ (e1 e2 : exp) T,
     expr (exp_abs T e1)  → 
     value e2  → 
     step (exp_app  (exp_abs T e1) e2)  (open_ee e1 e2)
 | step_app1 : ∀ (e1 e2 e1':exp),
     expr e2  → 
     step e1 e1'  → 
     step (exp_app e1 e2) (exp_app e1' e2)
 | step_app2 : ∀ v1 e2 e2',
     value v1  → 
     step e2 e2'  → 
     step (exp_app v1 e2) (exp_app v1 e2')
 | step_tapp : ∀ e1 e1' V,
      LcTy V  → 
      step e1 e1'  → 
      step (exp_tapp e1 V) (exp_tapp e1' V)
 | step_tabs : ∀ T1 e1 T2,
      expr (exp_tabs T1 e1)  → 
      LcTy T2  → 
      step (exp_tapp (exp_tabs T1 e1) T2) (open_te e1 T2)
 | step_fld: ∀ S T v,
     value v  → 
     LcTy T  → 
     LcTy S  → 
     step (exp_unfold S (exp_fold T v)) v
 | step_fold: ∀ e e' T,
     step e e'  → 
     LcTy T  → 
     step (exp_fold T e) (exp_fold T e')
 | step_unfold: ∀ e e' T,
     step e e'  → 
     LcTy T  → 
     step (exp_unfold T e) (exp_unfold T e')
 | step_projrcd: ∀ e i vi ,
     value e  → 
     elookup i e = some vi → 
     step (exp_rcd_proj e i) vi
 | step_proj: ∀ e1 e2 i,
     step e1 e2  → 
     step (exp_rcd_proj e1 i) (exp_rcd_proj e2 i)
 | step_rcd_head: ∀ e1 e2 e i,
     step e1 e2  → 
     step (exp_rcd_cons i e1 e) (exp_rcd_cons i e2 e)
 | step_rcd_cons: ∀ v1 e1 e2 i,
     value v1  → 
     step e1 e2  → 
     step (exp_rcd_cons i v1 e1) (exp_rcd_cons i v1 e2)


theorem preservation (e e' : exp) (t : Typ) : typing [] e t → step e e' → typing [] e' t := by sorry
end KernelFsub
