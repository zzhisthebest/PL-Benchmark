namespace CompCalc

abbrev atom := Nat
abbrev vars := List atom
abbrev typevar := atom
abbrev termvar := atom
abbrev label := Nat
abbrev int := Nat

inductive typ where
  | t_tvar_b : Nat → typ
  | t_tvar_f : typevar → typ
  | t_int : typ
  | t_top : typ
  | t_bot : typ
  | t_forall : typ → typ → typ
  | t_arrow : typ → typ → typ
  | t_and : typ → typ → typ
  | t_rcd : label → typ → typ
open typ

inductive exp where
  | e_var_b : Nat → exp
  | e_var_f : termvar → exp
  | e_top : exp
  | e_lit : int → exp
  | e_abs : typ → exp → exp
  | e_fixpoint : typ → exp → exp
  | e_app : exp → exp → exp
  | e_merge : exp → exp → exp
  | e_anno : exp → typ → exp
  | e_rcd : label → exp → exp
  | e_proj : exp → label → exp
  | e_tabs : exp → exp
  | e_tapp : exp → typ → exp
open exp

inductive dirflag where
  | Inf : dirflag
  | Chk : dirflag
open dirflag

inductive arg where
  | arg_exp : exp → arg
  | arg_la : label → arg
  | arg_typ : typ → arg
open arg

abbrev ctx := List (atom × typ)
abbrev tctx := ctx
def binds (x : atom) (A : typ) (Γ : ctx) := (x,A) ∈ Γ
def uniq (Γ : ctx) := (Γ.map Prod.fst).Nodup

def open_typ_wrt_typ_rec (k : Nat) (A5 : typ) : typ → typ
  | .t_tvar_b nat => if nat < k then t_tvar_b nat else if nat = k then A5 else t_tvar_b (nat - 1)
  | .t_tvar_f X => t_tvar_f X
  | .t_int => t_int
  | .t_top => t_top
  | .t_bot => t_bot
  | .t_forall A B => t_forall (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec (k+1) A5 B)
  | .t_arrow A B => t_arrow (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)
  | .t_and A B => t_and (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)
  | .t_rcd l A => t_rcd l (open_typ_wrt_typ_rec k A5 A)

def open_exp_wrt_typ_rec (k : Nat) (A5 : typ) : exp → exp
  | .e_var_b nat => e_var_b nat
  | .e_var_f x => e_var_f x
  | .e_top => e_top
  | .e_lit i => e_lit i
  | .e_abs A e => e_abs (open_typ_wrt_typ_rec k A5 A) (open_exp_wrt_typ_rec k A5 e)
  | .e_fixpoint A e => e_fixpoint (open_typ_wrt_typ_rec k A5 A) (open_exp_wrt_typ_rec k A5 e)
  | .e_app e1 e2 => e_app (open_exp_wrt_typ_rec k A5 e1) (open_exp_wrt_typ_rec k A5 e2)
  | .e_merge e1 e2 => e_merge (open_exp_wrt_typ_rec k A5 e1) (open_exp_wrt_typ_rec k A5 e2)
  | .e_anno e A => e_anno (open_exp_wrt_typ_rec k A5 e) (open_typ_wrt_typ_rec k A5 A)
  | .e_rcd l e => e_rcd l (open_exp_wrt_typ_rec k A5 e)
  | .e_proj e l => e_proj (open_exp_wrt_typ_rec k A5 e) l
  | .e_tabs e => e_tabs (open_exp_wrt_typ_rec (k+1) A5 e)
  | .e_tapp e A => e_tapp (open_exp_wrt_typ_rec k A5 e) (open_typ_wrt_typ_rec k A5 A)

def open_exp_wrt_exp_rec (k : Nat) (e_5 : exp) : exp → exp
  | .e_var_b nat => if nat < k then e_var_b nat else if nat = k then e_5 else e_var_b (nat - 1)
  | .e_var_f x => e_var_f x
  | .e_top => e_top
  | .e_lit i => e_lit i
  | .e_abs A e => e_abs A (open_exp_wrt_exp_rec (k+1) e_5 e)
  | .e_fixpoint A e => e_fixpoint A (open_exp_wrt_exp_rec (k+1) e_5 e)
  | .e_app e1 e2 => e_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | .e_merge e1 e2 => e_merge (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | .e_anno e A => e_anno (open_exp_wrt_exp_rec k e_5 e) A
  | .e_rcd l e => e_rcd l (open_exp_wrt_exp_rec k e_5 e)
  | .e_proj e l => e_proj (open_exp_wrt_exp_rec k e_5 e) l
  | .e_tabs e => e_tabs (open_exp_wrt_exp_rec k e_5 e)
  | .e_tapp e A => e_tapp (open_exp_wrt_exp_rec k e_5 e) A

def open_exp_wrt_exp (e v : exp) := open_exp_wrt_exp_rec 0 v e
def open_exp_wrt_typ (e : exp) (A : typ) := open_exp_wrt_typ_rec 0 A e
def open_typ_wrt_typ (A B : typ) := open_typ_wrt_typ_rec 0 B A

inductive lc_typ : typ → Prop where
  | lc_t_tvar_f : ∀ (X : typevar),
      (lc_typ (t_tvar_f X))
  | lc_t_int :
      (lc_typ t_int)
  | lc_t_top :
      (lc_typ t_top)
  | lc_t_bot :
      (lc_typ t_bot)
  | lc_t_forall : ∀ (A B : typ),
      (lc_typ A) →
      (∀ X, lc_typ (open_typ_wrt_typ B (t_tvar_f X))) →
      (lc_typ (t_forall A B))
  | lc_t_arrow : ∀ (A B : typ),
      (lc_typ A) →
      (lc_typ B) →
      (lc_typ (t_arrow A B))
  | lc_t_and : ∀ (A B : typ),
      (lc_typ A) →
      (lc_typ B) →
      (lc_typ (t_and A B))
  | lc_t_rcd : ∀ (l : label) (A : typ),
      (lc_typ A) →
      (lc_typ (t_rcd l A))

inductive lc_exp : exp → Prop where
  | lc_e_var_f : ∀ (x : termvar),
      (lc_exp (e_var_f x))
  | lc_e_top :
      (lc_exp e_top)
  | lc_e_lit : ∀ (i : int),
      (lc_exp (e_lit i))
  | lc_e_abs : ∀ (A : typ) (e : exp),
      (lc_typ A) →
      (∀ x, lc_exp (open_exp_wrt_exp e (e_var_f x))) →
      (lc_exp (e_abs A e))
  | lc_e_fixpoint : ∀ (A : typ) (e : exp),
      (lc_typ A) →
      (∀ x, lc_exp (open_exp_wrt_exp e (e_var_f x))) →
      (lc_exp (e_fixpoint A e))
  | lc_e_app : ∀ (e1 e2 : exp),
      (lc_exp e1) →
      (lc_exp e2) →
      (lc_exp (e_app e1 e2))
  | lc_e_merge : ∀ (e1 e2 : exp),
      (lc_exp e1) →
      (lc_exp e2) →
      (lc_exp (e_merge e1 e2))
  | lc_e_anno : ∀ (e : exp) (A : typ),
      (lc_exp e) →
      (lc_typ A) →
      (lc_exp (e_anno e A))
  | lc_e_rcd : ∀ (l : label) (e : exp),
      (lc_exp e) →
      (lc_exp (e_rcd l e))
  | lc_e_proj : ∀ (e : exp) (l : label),
      (lc_exp e) →
      (lc_exp (e_proj e l))
  | lc_e_tabs : ∀ (e : exp),
      (∀ X, lc_exp (open_exp_wrt_typ e (t_tvar_f X))) →
      (lc_exp (e_tabs e))
  | lc_e_tapp : ∀ (e : exp) (A : typ),
      (lc_exp e) →
      (lc_typ A) →
      (lc_exp (e_tapp e A))

inductive TWell : tctx → typ → Prop where
  | TW_top : ∀ (D : tctx),
      TWell D t_top
  | TW_bot : ∀ (D : tctx),
      TWell D t_bot
  | TW_int : ∀ (D : tctx),
      TWell D t_int
  | TW_var : ∀ (D : tctx) (X : typevar) (A : typ),
      binds X A D →
      TWell D (t_tvar_f X)
  | TW_rcd : ∀ (D : tctx) (l : label) (A : typ),
      TWell D A →
      TWell D (t_rcd l A)
  | TW_arrow : ∀ (D : tctx) (A B : typ),
      TWell D A →
      TWell D B →
      TWell D (t_arrow A B)
  | TW_and : ∀ (D : tctx) (A B : typ),
      TWell D A →
      TWell D B →
      TWell D (t_and A B)
  | TW_all : ∀ (L : vars) (D : tctx) (A B : typ),
      TWell D A →
      (∀ X, X ∉ L → TWell (List.cons (X, A) D) (open_typ_wrt_typ B (t_tvar_f X))) →
      TWell D (t_forall A B)

inductive CWell : tctx → ctx → Prop where
  | CW_empty : ∀ (D : tctx),
      CWell D []
  | CW_cons : ∀ (D : tctx) (G : ctx) (x : termvar) (A : typ),
      CWell D G →
      TWell D A →
      CWell D (List.cons (x, A) G)

inductive TCWell : tctx → Prop where
  | TCW_empty :
      TCWell []
  | TCW_cons : ∀ (D : tctx) (X : typevar) (A : typ),
      TCWell D →
      TWell D A →
      uniq (List.cons (X, A) D) →
      TCWell (List.cons (X, A) D)

inductive botLike : typ → Prop where
  | BL_bot :
      botLike t_bot
  | BL_andl : ∀ (A B : typ),
      lc_typ B →
      botLike A →
      botLike (t_and A B)
  | BL_andr : ∀ (A B : typ),
      lc_typ A →
      botLike B →
      botLike (t_and A B)

inductive topLike : tctx → typ → Prop where
  | TL_top : ∀ (D : tctx),
      TCWell D →
      topLike D t_top
  | TL_and : ∀ (D : tctx) (A B : typ),
      topLike D A →
      topLike D B →
      topLike D (t_and A B)
  | TL_arrow : ∀ (D : tctx) (A B : typ),
      TWell D A →
      topLike D B →
      topLike D (t_arrow A B)
  | TL_rcd : ∀ (D : tctx) (l : label) (B : typ),
      topLike D B →
      topLike D (t_rcd l B)
  | TL_all : ∀ (L : vars) (D : tctx) (A B : typ),
      (∀ X, X ∉ L → topLike (List.cons (X, A) D) (open_typ_wrt_typ B (t_tvar_f X))) →
      topLike D (t_forall A B)
  | TL_var : ∀ (D : tctx) (X : typevar) (A : typ),
      TCWell D →
      binds X A D →
      botLike A →
      topLike D (t_tvar_f X)

inductive notTopLike : tctx → typ → Prop where
  | NTL : ∀ (D : tctx) (A : typ),
      TCWell D →
      TWell D A →
      Not (topLike D A) →
      notTopLike D A

inductive ord : typ → Prop where
  | O_var : ∀ (X : typevar),
      ord (t_tvar_f X)
  | O_top :
      ord t_top
  | O_bot :
      ord t_bot
  | O_int :
      ord t_int
  | O_arrow : ∀ (A B : typ),
      lc_typ A →
      ord B →
      ord (t_arrow A B)
  | O_all : ∀ (L : vars) (A B : typ),
      lc_typ A →
      (∀ X, X ∉ L → ord (open_typ_wrt_typ B (t_tvar_f X))) →
      ord (t_forall A B)
  | O_rcd : ∀ (l : label) (B : typ),
      ord B →
      ord (t_rcd l B)

inductive spl : typ → typ → typ → Prop where
  | Sp_arrow : ∀ (A B C1 C2 : typ),
      lc_typ A →
      spl B C1 C2 →
      spl (t_arrow A B) (t_arrow A C1) (t_arrow A C2)
  | Sp_all : ∀ (L : vars) (A B C1 C2 : typ),
      lc_typ A →
      (∀ X, X ∉ L → spl (open_typ_wrt_typ B (t_tvar_f X)) (open_typ_wrt_typ C1 (t_tvar_f X)) (open_typ_wrt_typ C2 (t_tvar_f X))) →
      spl (t_forall A B) (t_forall A C1) (t_forall A C2)
  | Sp_rcd : ∀ (l : label) (B C1 C2 : typ),
      spl B C1 C2 →
      spl (t_rcd l B) (t_rcd l C1) (t_rcd l C2)
  | Sp_and : ∀ (A B : typ),
      lc_typ A →
      lc_typ B →
      spl (t_and A B) A B

inductive algo_sub : tctx → typ → typ → Prop where
  | S_var : ∀ (D : tctx) (X : typevar),
      TCWell D →
      TWell D (t_tvar_f X) →
      algo_sub D (t_tvar_f X) (t_tvar_f X)
  | S_int : ∀ (D : tctx),
      TCWell D →
      algo_sub D t_int t_int
  | S_top : ∀ (D : tctx) (A B : typ),
      TWell D A →
      ord B →
      topLike D B →
      algo_sub D A B
  | S_bot : ∀ (D : tctx) (A : typ),
      TCWell D →
      TWell D A →
      ord A →
      algo_sub D t_bot A
  | S_andl : ∀ (D : tctx) (A B C : typ),
      TWell D B →
      ord C →
      algo_sub D A C →
      algo_sub D (t_and A B) C
  | S_andr : ∀ (D : tctx) (A B C : typ),
      TWell D A →
      ord C →
      algo_sub D B C →
      algo_sub D (t_and A B) C
  | S_arrow : ∀ (D : tctx) (A1 B1 A2 B2 : typ),
      ord B2 →
      algo_sub D A2 A1 →
      algo_sub D B1 B2 →
      algo_sub D (t_arrow A1 B1) (t_arrow A2 B2)
  | S_all : ∀ (L : vars) (D : tctx) (A1 A2 B1 B2 : typ),
      (∀ X, X ∉ L → ord (open_typ_wrt_typ B2 (t_tvar_f X))) →
      algo_sub D B1 A1 →
      (∀ X, X ∉ L → algo_sub (List.cons (X, B1) D) (open_typ_wrt_typ A2 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) →
      algo_sub D (t_forall A1 A2) (t_forall B1 B2)
  | S_rcd : ∀ (D : tctx) (l : label) (A B : typ),
      ord B →
      algo_sub D A B →
      algo_sub D (t_rcd l A) (t_rcd l B)
  | S_and : ∀ (D : tctx) (A B B1 B2 : typ),
      spl B B1 B2 →
      algo_sub D A B1 →
      algo_sub D A B2 →
      algo_sub D A B

inductive disjoint_axiom : typ → typ → Prop where
  | Dax_intArrow : ∀ (A1 A2 : typ),
      lc_typ A1 →
      lc_typ A2 →
      disjoint_axiom t_int (t_arrow A1 A2)
  | Dax_intRcd : ∀ (l : label) (A : typ),
      lc_typ A →
      disjoint_axiom t_int (t_rcd l A)
  | Dax_intAll : ∀ (A B : typ),
      lc_typ A →
      lc_typ (t_forall A B) →
      disjoint_axiom t_int (t_forall A B)
  | Dax_arrowRcd : ∀ (A1 A2 : typ) (l : label) (A : typ),
      lc_typ A1 →
      lc_typ A2 →
      lc_typ A →
      disjoint_axiom (t_arrow A1 A2) (t_rcd l A)
  | Dax_arrowAll : ∀ (A1 A2 A B : typ),
      lc_typ A1 →
      lc_typ A2 →
      lc_typ A →
      lc_typ (t_forall A B) →
      disjoint_axiom (t_arrow A1 A2) (t_forall A B)
  | Dax_rcdAll : ∀ (l : label) (C A B : typ),
      lc_typ C →
      lc_typ A →
      lc_typ (t_forall A B) →
      disjoint_axiom (t_rcd l C) (t_forall A B)
  | Dax_arrowInt : ∀ (A1 A2 : typ),
      lc_typ A1 →
      lc_typ A2 →
      disjoint_axiom (t_arrow A1 A2) t_int
  | Dax_rcdInt : ∀ (l : label) (A : typ),
      lc_typ A →
      disjoint_axiom (t_rcd l A) t_int
  | Dax_allInt : ∀ (A B : typ),
      lc_typ A →
      lc_typ (t_forall A B) →
      disjoint_axiom (t_forall A B) t_int
  | Dax_rcdArrow : ∀ (l : label) (A A1 A2 : typ),
      lc_typ A →
      lc_typ A1 →
      lc_typ A2 →
      disjoint_axiom (t_rcd l A) (t_arrow A1 A2)
  | Dax_allArrow : ∀ (A B A1 A2 : typ),
      lc_typ A →
      lc_typ (t_forall A B) →
      lc_typ A1 →
      lc_typ A2 →
      disjoint_axiom (t_forall A B) (t_arrow A1 A2)
  | Dax_allRcd : ∀ (A B : typ) (l : label) (C : typ),
      lc_typ A →
      lc_typ (t_forall A B) →
      lc_typ C →
      disjoint_axiom (t_forall A B) (t_rcd l C)
  | Dax_rcdNeq : ∀ (l1 : label) (A : typ) (l2 : label) (B : typ),
      lc_typ A →
      lc_typ B →
      l1 ≠ l2 →
      disjoint_axiom (t_rcd l1 A) (t_rcd l2 B)

inductive disjoint : tctx → typ → typ → Prop where
  | D_ax : ∀ (D : tctx) (A B : typ),
      TCWell D →
      TWell D A →
      TWell D B →
      disjoint_axiom A B →
      disjoint D A B
  | D_topl : ∀ (D : tctx) (A B : typ),
      TWell D B →
      topLike D A →
      disjoint D A B
  | D_topr : ∀ (D : tctx) (A B : typ),
      TWell D A →
      topLike D B →
      disjoint D A B
  | D_arrow : ∀ (D : tctx) (A1 A2 B1 B2 : typ),
      TWell D (t_arrow A1 A2) →
      TWell D (t_arrow B1 B2) →
      disjoint D A2 B2 →
      disjoint D (t_arrow A1 A2) (t_arrow B1 B2)
  | D_rcdEq : ∀ (D : tctx) (l : label) (A B : typ),
      disjoint D A B →
      disjoint D (t_rcd l A) (t_rcd l B)
  | D_all : ∀ (L : vars) (D : tctx) (A1 B1 A2 B2 : typ),
      TWell D A1 →
      TWell D A2 →
      (∀ X, X ∉ L → disjoint (List.cons (X, (t_and A1 A2)) D) (open_typ_wrt_typ B1 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) →
      disjoint D (t_forall A1 B1) (t_forall A2 B2)
  | D_varl : ∀ (D : tctx) (X : typevar) (B A : typ),
      binds X A D →
      algo_sub D A B →
      disjoint D (t_tvar_f X) B
  | D_varr : ∀ (D : tctx) (B : typ) (X : typevar) (A : typ),
      binds X A D →
      algo_sub D A B →
      disjoint D B (t_tvar_f X)
  | D_andl : ∀ (D : tctx) (A B A1 A2 : typ),
      spl A A1 A2 →
      disjoint D A1 B →
      disjoint D A2 B →
      disjoint D A B
  | D_andr : ∀ (D : tctx) (A B B1 B2 : typ),
      spl B B1 B2 →
      disjoint D A B1 →
      disjoint D A B2 →
      disjoint D A B

inductive appDist : typ → typ → Prop where
  | AD_andArrow : ∀ (A1 A2 B1 B2 C1 C2 : typ),
      appDist A1 (t_arrow B1 C1) →
      appDist A2 (t_arrow B2 C2) →
      appDist (t_and A1 A2) (t_arrow (t_and B1 B2) (t_and C1 C2))
  | AD_andRcd : ∀ (A1 A2 : typ) (l : label) (B1 B2 : typ),
      appDist A1 (t_rcd l B1) →
      appDist A2 (t_rcd l B2) →
      appDist (t_and A1 A2) (t_rcd l (t_and B1 B2))
  | AD_andAll : ∀ (A1 A2 B1 B2 C1 C2 : typ),
      appDist A1 (t_forall B1 C1) →
      appDist A2 (t_forall B2 C2) →
      appDist (t_and A1 A2) (t_forall (t_and B1 B2) (t_and C1 C2))
  | AD_refl : ∀ (A : typ),
      lc_typ A →
      appDist A A

inductive value : exp → Prop where
  | V_unit :
      value e_top
  | V_lit : ∀ (i : int),
      value (e_lit i)
  | V_abs : ∀ (A : typ) (e : exp) (B : typ),
      lc_typ A →
      lc_exp (e_abs A e) →
      lc_typ B →
      value (e_anno ((e_abs A e)) B)
  | V_bareAbs : ∀ (A : typ) (e : exp),
      lc_typ A →
      lc_exp (e_abs A e) →
      value ((e_abs A e))
  | V_tabs : ∀ (e : exp) (B : typ),
      lc_exp (e_tabs e) →
      lc_typ B →
      value (e_anno ((e_tabs e)) B)
  | V_bareTabs : ∀ (e : exp),
      lc_exp (e_tabs e) →
      value ((e_tabs e))
  | V_rcd : ∀ (l : label) (e : exp) (B : typ),
      lc_exp e →
      lc_typ B →
      value (e_anno (e_rcd l e) B)
  | V_bareRcd : ∀ (l : label) (e : exp),
      lc_exp e →
      value (e_rcd l e)
  | V_merge : ∀ (v1 v2 : exp),
      value v1 →
      value v2 →
      value (e_merge v1 v2)

inductive casting : exp → typ → exp → Prop where
  | Cast_int : ∀ (i : int),
      casting (e_lit i) t_int (e_lit i)
  | Cast_top : ∀ (v : exp),
      lc_exp v →
      casting v t_top e_top
  | Cast_topArrow : ∀ (v : exp) (A1 A2 : typ),
      lc_exp v →
      ord (t_arrow A1 A2) →
      topLike [] (t_arrow A1 A2) →
      casting v (t_arrow A1 A2) (e_anno ((e_abs t_top e_top)) (t_arrow A1 A2))
  | Cast_topAll : ∀ (v : exp) (A1 A2 : typ),
      lc_exp v →
      ord (t_forall A1 A2) →
      topLike [] (t_forall A1 A2) →
      casting v (t_forall A1 A2) (e_anno ((e_tabs e_top)) (t_forall A1 A2))
  | Cast_topRcd : ∀ (v : exp) (l : label) (A : typ),
      lc_exp v →
      ord (t_rcd l A) →
      topLike [] (t_rcd l A) →
      casting v (t_rcd l A) (e_anno (e_rcd l e_top) (t_rcd l A))
  | Cast_anno : ∀ (e : exp) (A B : typ),
      lc_exp e →
      ord B →
      notTopLike [] B →
      algo_sub [] A B →
      casting (e_anno e A) B (e_anno e B)
  | Cast_mergel : ∀ (v1 v2 : exp) (A : typ) (v1' : exp),
      lc_exp v2 →
      ord A →
      casting v1 A v1' →
      casting (e_merge v1 v2) A v1'
  | Cast_merger : ∀ (v1 v2 : exp) (A : typ) (v2' : exp),
      lc_exp v1 →
      ord A →
      casting v2 A v2' →
      casting (e_merge v1 v2) A v2'
  | Cast_and : ∀ (v : exp) (A : typ) (v1 v2 : exp) (B C : typ),
      spl A B C →
      casting v B v1 →
      casting v C v2 →
      casting v A (e_merge v1 v2)

inductive wrapping : exp → typ → exp → Prop where
  | EW_top : ∀ (e : exp),
      lc_exp e →
      wrapping e t_top e_top
  | EW_topArrow : ∀ (e : exp) (A1 A2 : typ),
      lc_exp e →
      ord (t_arrow A1 A2) →
      topLike [] (t_arrow A1 A2) →
      wrapping e (t_arrow A1 A2) (e_anno ((e_abs t_top e_top)) (t_arrow A1 A2))
  | EW_topAll : ∀ (e : exp) (A1 A2 : typ),
      lc_exp e →
      ord (t_forall A1 A2) →
      topLike [] (t_forall A1 A2) →
      wrapping e (t_forall A1 A2) (e_anno ((e_tabs e_top)) (t_forall A1 A2))
  | EW_topRcd : ∀ (e : exp) (l : label) (A : typ),
      lc_exp e →
      ord (t_rcd l A) →
      topLike [] (t_rcd l A) →
      wrapping e (t_rcd l A) (e_anno (e_rcd l e_top) (t_rcd l A))
  | EW_anno : ∀ (e : exp) (A : typ),
      lc_exp e →
      ord A →
      notTopLike [] A →
      wrapping e A (e_anno e A)
  | EW_and : ∀ (e : exp) (A : typ) (e1 e2 : exp) (B C : typ),
      spl A B C →
      wrapping e B e1 →
      wrapping e C e2 →
      wrapping e A (e_merge e1 e2)

inductive papp : exp → arg → exp → Prop where
  | PApp_abs : ∀ (A : typ) (e1 : exp) (B : typ) (e2 e2' : exp) (C2 C1 : typ),
      lc_exp (e_abs A e1) →
      appDist B (t_arrow C1 C2) →
      wrapping e2 A e2' →
      papp (e_anno ((e_abs A e1)) B) (arg_exp e2) (e_anno ((open_exp_wrt_exp e1 e2')) C2)
  | PApp_tabs : ∀ (e : exp) (A C B2 B1 : typ),
      lc_exp (e_tabs e) →
      lc_typ C →
      appDist A (t_forall B1 B2) →
      papp (e_anno ((e_tabs e)) A) (arg_typ C) (e_anno ((open_exp_wrt_typ e C)) (open_typ_wrt_typ B2 C))
  | PApp_proj : ∀ (l : label) (e : exp) (A B : typ),
      lc_exp e →
      appDist A (t_rcd l B) →
      papp (e_anno (e_rcd l e) A) (arg_la l) (e_anno e B)
  | PApp_merge : ∀ (v1 v2 : exp) (arg5 : arg) (e1 e2 : exp),
      papp v1 arg5 e1 →
      papp v2 arg5 e2 →
      papp (e_merge v1 v2) arg5 (e_merge e1 e2)

inductive prevalue : exp → Prop where
  | PV_int : ∀ (i : int),
      prevalue (e_lit i)
  | PV_top :
      prevalue e_top
  | PV_anno : ∀ (e : exp) (A : typ),
      lc_exp e →
      lc_typ A →
      prevalue (e_anno e A)
  | PV_merge : ∀ (u1 u2 : exp),
      prevalue u1 →
      prevalue u2 →
      prevalue (e_merge u1 u2)

inductive pType : exp → typ → Prop where
  | PT_top :
      pType e_top t_top
  | PT_int : ∀ (i : int),
      pType (e_lit i) t_int
  | PT_anno : ∀ (e : exp) (A : typ),
      lc_exp e →
      lc_typ A →
      pType ((e_anno e A)) A
  | PT_merge : ∀ (u1 u2 : exp) (A B : typ),
      pType u1 A →
      pType u2 B →
      pType ((e_merge u1 u2)) (t_and A B)

inductive consistent : exp → exp → Prop where
  | C_lit : ∀ (i : int),
      consistent (e_lit i) (e_lit i)
  | C_anno : ∀ (e : exp) (A B : typ),
      lc_typ A →
      lc_exp e →
      lc_typ B →
      consistent (e_anno e A) (e_anno e B)
  | C_disjoint : ∀ (u1 u2 : exp) (A B : typ),
      pType u1 A →
      pType u2 B →
      disjoint [] A B →
      prevalue u1 →
      prevalue u2 →
      consistent u1 u2
  | C_mergel : ∀ (u1 u2 u : exp),
      consistent u1 u →
      consistent u2 u →
      consistent (e_merge u1 u2) u
  | C_merger : ∀ (u u1 u2 : exp),
      consistent u u1 →
      consistent u u2 →
      consistent u (e_merge u1 u2)

inductive Typing : tctx → ctx → exp → dirflag → typ → Prop where
  | Typ_top : ∀ (D : tctx) (G : ctx),
      TCWell D →
      CWell D G →
      uniq G →
      Typing D G e_top Inf t_top
  | Typ_lit : ∀ (D : tctx) (G : ctx) (i : int),
      TCWell D →
      CWell D G →
      uniq G →
      Typing D G (e_lit i) Inf t_int
  | Typ_var : ∀ (D : tctx) (G : ctx) (x : termvar) (A : typ),
      TCWell D →
      CWell D G →
      binds x A G →
      uniq G →
      Typing D G (e_var_f x) Inf A
  | Typ_abs : ∀ (L : vars) (D : tctx) (G : ctx) (A : typ) (e : exp) (B1 B2 : typ),
      algo_sub D B1 A →
      (∀ x, x ∉ L → Typing D (List.cons (x, A) G) (open_exp_wrt_exp e (e_var_f x)) Chk B2) →
      Typing D G (e_abs A e) Chk (t_arrow B1 B2)
  | Typ_app : ∀ (D : tctx) (G : ctx) (e1 e2 : exp) (C A B : typ),
      Typing D G e1 Inf A →
      appDist A (t_arrow B C) →
      Typing D G e2 Chk B →
      Typing D G (e_app e1 e2) Inf C
  | Typ_tabs : ∀ (L : vars) (D : tctx) (G : ctx) (e : exp) (A B : typ),
      CWell D G →
      (∀ X, X ∉ L → Typing (List.cons (X, A) D) G (open_exp_wrt_typ e (t_tvar_f X)) Chk (open_typ_wrt_typ B (t_tvar_f X))) →
      Typing D G (e_tabs e) Chk (t_forall A B)
  | Typ_tapp : ∀ (D : tctx) (G : ctx) (e : exp) (A C2 B C1 : typ),
      Typing D G e Inf B →
      appDist B (t_forall C1 C2) →
      disjoint D A C1 →
      Typing D G (e_tapp e A) Inf (open_typ_wrt_typ C2 A)
  | Typ_proj : ∀ (D : tctx) (G : ctx) (e : exp) (l : label) (C A : typ),
      Typing D G e Inf A →
      appDist A (t_rcd l C) →
      Typing D G (e_proj e l) Inf C
  | Typ_rcd : ∀ (D : tctx) (G : ctx) (l : label) (e : exp) (A : typ),
      Typing D G e Chk A →
      Typing D G (e_rcd l e) Chk (t_rcd l A)
  | Typ_merge : ∀ (D : tctx) (G : ctx) (e1 e2 : exp) (A B : typ),
      Typing D G e1 Inf A →
      Typing D G e2 Inf B →
      disjoint D A B →
      Typing D G (e_merge e1 e2) Inf (t_and A B)
  | Typ_inter : ∀ (D : tctx) (G : ctx) (e : exp) (A B : typ),
      Typing D G e Chk A →
      Typing D G e Chk B →
      Typing D G e Chk (t_and A B)
  | Typ_anno : ∀ (D : tctx) (G : ctx) (e : exp) (A : typ),
      Typing D G e Chk A →
      Typing D G ((e_anno e A)) Inf A
  | Typ_fix : ∀ (L : vars) (D : tctx) (G : ctx) (A : typ) (e : exp),
      (∀ x, x ∉ L → Typing D (List.cons (x, A) G) (open_exp_wrt_exp e (e_var_f x)) Chk A) →
      Typing D G (e_fixpoint A e) Inf A
  | Typ_mergev : ∀ (D : tctx) (G : ctx) (u1 u2 : exp) (A B : typ),
      TCWell D →
      CWell D G →
      uniq G →
      Typing [] [] u1 Inf A →
      Typing [] [] u2 Inf B →
      consistent u1 u2 →
      Typing D G (e_merge u1 u2) Inf (t_and A B)
  | Typ_sub : ∀ (D : tctx) (G : ctx) (e : exp) (B A : typ),
      Typing D G e Inf A →
      algo_sub D A B →
      Typing D G e Chk B

inductive step : exp → exp → Prop where
  | Step_papp : ∀ (v e e' : exp),
      value v →
      papp v (arg_exp e) e' →
      step (e_app v e) e'
  | Step_pproj : ∀ (v : exp) (l : label) (e : exp),
      value v →
      papp v (arg_la l) e →
      step (e_proj v l) e
  | Step_ptapp : ∀ (v : exp) (A : typ) (e : exp),
      value v →
      papp v (arg_typ A) e →
      step (e_tapp v A) e
  | Step_annov : ∀ (v : exp) (A : typ) (v' : exp),
      value v →
      prevalue v →
      casting v A v' →
      step (e_anno v A) v'
  | Step_appl : ∀ (e1 e2 e1' : exp),
      lc_exp e2 →
      step e1 e1' →
      step (e_app e1 e2) (e_app e1' e2)
  | Step_merge : ∀ (e1 e2 e1' e2' : exp),
      step e1 e1' →
      step e2 e2' →
      step (e_merge e1 e2) (e_merge e1' e2')
  | Step_mergel : ∀ (e1 v2 e1' : exp),
      value v2 →
      step e1 e1' →
      step (e_merge e1 v2) (e_merge e1' v2)
  | Step_merger : ∀ (v1 e2 e2' : exp),
      value v1 →
      step e2 e2' →
      step (e_merge v1 e2) (e_merge v1 e2')
  | Step_anno : ∀ (e : exp) (A : typ) (e' : exp),
      lc_typ A →
      step e e' →
      step (e_anno e A) (e_anno e' A)
  | Step_fix : ∀ (A : typ) (e : exp),
      lc_exp (e_fixpoint A e) →
      lc_typ A →
      step (e_fixpoint A e) (e_anno (open_exp_wrt_exp e (e_fixpoint A e)) A)
  | Step_proj : ∀ (e : exp) (l : label) (e' : exp),
      step e e' →
      step (e_proj e l) (e_proj e' l)
  | Step_tapp : ∀ (e : exp) (A : typ) (e' : exp),
      lc_typ A →
      step e e' →
      step (e_tapp e A) (e_tapp e' A)

inductive star (r : exp → exp → Prop) : exp → exp → Prop where
  | refl : star r a a
  | step : r a b → star r b c → star r a c

theorem type_safety (e e' : exp) (A : typ) :
    Typing [] [] e Inf A → star step e e' → value e' ∨ ∃ e'', step e' e'' := by
  sorry

end CompCalc
