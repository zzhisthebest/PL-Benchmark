namespace NeColus
abbrev Atom := Nat

inductive co where
  | co_id : co
  | co_trans : co → co → co
  | co_top : co
  | co_arr : co → co → co
  | co_pair : co → co → co
  | co_proj1 : co
  | co_proj2 : co
  | co_distArr : co
  | co_distRcd : Nat → co
  | co_rcd : Nat → co → co
  | co_topArr : co
  | co_topRcd : Nat → co
open co

inductive styp where
  | styp_top : styp
  | styp_nat : styp
  | styp_and : styp → styp → styp
  | styp_arrow : styp → styp → styp
  | styp_rcd : Nat → styp → styp
open styp

inductive exp where
  | trm_var_b : Nat → exp
  | trm_var_f : Atom → exp
  | trm_unit : exp
  | trm_lit : Nat → exp
  | trm_abs : exp → exp
  | trm_app : exp → exp → exp
  | trm_pair : exp → exp → exp
  | trm_rcd : Nat → exp → exp
  | trm_proj : exp → Nat → exp
  | trm_capp : co → exp → exp
open exp

inductive sexp where
  | e_var_b : Nat → sexp
  | e_var_f : Atom → sexp
  | e_top : sexp
  | e_lit : Nat → sexp
  | e_abs : sexp → sexp
  | e_app : sexp → sexp → sexp
  | e_merge : sexp → sexp → sexp
  | e_anno : sexp → styp → sexp
  | e_rcd : Nat → sexp → sexp
  | e_proj : sexp → Nat → sexp
open sexp

inductive cc where
  | cc_Empty : cc
  | cc_Lam : Atom → cc → cc
  | cc_AppL : cc → exp → cc
  | cc_AppR : exp → cc → cc
  | cc_PairL : cc → exp → cc
  | cc_PairR : exp → cc → cc
  | cc_Co : co → cc → cc
  | cc_Rcd : Nat → cc → cc
  | cc_Proj : cc → Nat → cc
open cc

inductive dirflag where
  | Inf : dirflag
  | Chk : dirflag
open dirflag

inductive C where
  | C_Empty : C
  | C_Lam : Atom → C → C
  | C_AppL : C → sexp → C
  | C_AppRd : sexp → C → C
  | C_MergeL : C → sexp → C
  | C_MergeR : sexp → C → C
  | C_Anno : C → styp → C
  | C_Rcd : Nat → C → C
  | C_Proj : C → Nat → C
open C

abbrev sctx := List (Atom × styp)
def uniq (g : sctx) := (g.map Prod.fst).Nodup
def binds (x : Atom) (a : styp) (g : sctx) := (x,a) ∈ g

def open_exp_wrt_exp_rec (k : Nat) (u : exp) : exp → exp
  | trm_var_b v0 => if v0 < k then trm_var_b v0 else if v0 = k then u else trm_var_b (v0-1)
  | trm_var_f v0 => trm_var_f v0
  | trm_unit => trm_unit
  | trm_lit v0 => trm_lit v0
  | trm_abs v0 => trm_abs (open_exp_wrt_exp_rec (k+1) u v0)
  | trm_app v0 v1 => trm_app (open_exp_wrt_exp_rec k u v0) (open_exp_wrt_exp_rec k u v1)
  | trm_pair v0 v1 => trm_pair (open_exp_wrt_exp_rec k u v0) (open_exp_wrt_exp_rec k u v1)
  | trm_rcd v0 v1 => trm_rcd v0 (open_exp_wrt_exp_rec k u v1)
  | trm_proj v0 v1 => trm_proj (open_exp_wrt_exp_rec k u v0) v1
  | trm_capp v0 v1 => trm_capp v0 (open_exp_wrt_exp_rec k u v1)
def open_exp_wrt_exp (body arg : exp) := open_exp_wrt_exp_rec 0 arg body

def open_sexp_wrt_sexp_rec (k : Nat) (u : sexp) : sexp → sexp
  | e_var_b v0 => if v0 < k then e_var_b v0 else if v0 = k then u else e_var_b (v0-1)
  | e_var_f v0 => e_var_f v0
  | e_top => e_top
  | e_lit v0 => e_lit v0
  | e_abs v0 => e_abs (open_sexp_wrt_sexp_rec (k+1) u v0)
  | e_app v0 v1 => e_app (open_sexp_wrt_sexp_rec k u v0) (open_sexp_wrt_sexp_rec k u v1)
  | e_merge v0 v1 => e_merge (open_sexp_wrt_sexp_rec k u v0) (open_sexp_wrt_sexp_rec k u v1)
  | e_anno v0 v1 => e_anno (open_sexp_wrt_sexp_rec k u v0) v1
  | e_rcd v0 v1 => e_rcd v0 (open_sexp_wrt_sexp_rec k u v1)
  | e_proj v0 v1 => e_proj (open_sexp_wrt_sexp_rec k u v0) v1
def open_sexp_wrt_sexp (body arg : sexp) := open_sexp_wrt_sexp_rec 0 arg body

def close_exp_wrt_exp_rec (k : Nat) (u : Atom) : exp → exp
  | trm_var_b v0 => if v0 < k then trm_var_b v0 else trm_var_b (v0+1)
  | trm_var_f v0 => if u = v0 then trm_var_b k else trm_var_f v0
  | trm_unit => trm_unit
  | trm_lit v0 => trm_lit v0
  | trm_abs v0 => trm_abs (close_exp_wrt_exp_rec (k+1) u v0)
  | trm_app v0 v1 => trm_app (close_exp_wrt_exp_rec k u v0) (close_exp_wrt_exp_rec k u v1)
  | trm_pair v0 v1 => trm_pair (close_exp_wrt_exp_rec k u v0) (close_exp_wrt_exp_rec k u v1)
  | trm_rcd v0 v1 => trm_rcd v0 (close_exp_wrt_exp_rec k u v1)
  | trm_proj v0 v1 => trm_proj (close_exp_wrt_exp_rec k u v0) v1
  | trm_capp v0 v1 => trm_capp v0 (close_exp_wrt_exp_rec k u v1)
def close_exp_wrt_exp := close_exp_wrt_exp_rec 0

inductive lc_exp : exp → Prop
  | lc_trm_var_f : (lc_exp (trm_var_f x))
  | lc_trm_unit : (lc_exp trm_unit)
  | lc_trm_lit : (lc_exp (trm_lit i5))
  | lc_trm_abs : ( ∀ x, lc_exp ( open_exp_wrt_exp e (trm_var_f x) ) ) → (lc_exp (trm_abs e))
  | lc_trm_app : (lc_exp e1) → (lc_exp e2) → (lc_exp (trm_app e1 e2))
  | lc_trm_pair : (lc_exp e1) → (lc_exp e2) → (lc_exp (trm_pair e1 e2))
  | lc_trm_rcd : (lc_exp e) → (lc_exp (trm_rcd l e))
  | lc_trm_proj : (lc_exp e) → (lc_exp (trm_proj e l))
  | lc_trm_capp : (lc_exp e) → (lc_exp (trm_capp c e))

inductive sub : styp → styp → co → Prop
  | S_refl : sub A A co_id
  | S_trans : sub A2 A3 c1 → sub A1 A2 c2 → sub A1 A3 (co_trans c1 c2)
  | S_top : sub A styp_top co_top
  | S_topArr : sub styp_top (styp_arrow styp_top styp_top) co_topArr
  | S_topRcd : sub styp_top (styp_rcd l styp_top) (co_topRcd l)
  | S_arr : sub B1 A1 c1 → sub A2 B2 c2 → sub (styp_arrow A1 A2) (styp_arrow B1 B2) (co_arr c1 c2)
  | S_and : sub A1 A2 c1 → sub A1 A3 c2 → sub A1 (styp_and A2 A3) (co_pair c1 c2)
  | S_andl : sub (styp_and A1 A2) A1 co_proj1
  | S_andr : sub (styp_and A1 A2) A2 co_proj2
  | S_distArr : sub (styp_and (styp_arrow A1 A2) (styp_arrow A1 A3) ) (styp_arrow A1 (styp_and A2 A3)) co_distArr
  | S_rcd : sub A B c → sub (styp_rcd l A) (styp_rcd l B) (co_rcd l c)
  | S_distRcd : sub (styp_and (styp_rcd l A) (styp_rcd l B)) (styp_rcd l (styp_and A B)) (co_distRcd l)

inductive disjoint : styp → styp → Prop
  | D_topL : disjoint styp_top A
  | D_topR : disjoint A styp_top
  | D_arr : disjoint A2 B2 → disjoint (styp_arrow A1 A2) (styp_arrow B1 B2)
  | D_andL : disjoint A1 B → disjoint A2 B → disjoint (styp_and A1 A2) B
  | D_andR : disjoint A B1 → disjoint A B2 → disjoint A (styp_and B1 B2)
  | D_rcdEq : disjoint A B → disjoint (styp_rcd l A) (styp_rcd l B)
  | D_rcdNeq : l1 ≠ l2 → disjoint (styp_rcd l1 A) (styp_rcd l2 B)
  | D_axNatArr : disjoint styp_nat (styp_arrow A1 A2)
  | D_axArrNat : disjoint (styp_arrow A1 A2) styp_nat
  | D_axNatRcd : disjoint styp_nat (styp_rcd l A)
  | D_axRcdNat : disjoint (styp_rcd l A) styp_nat
  | D_axArrRcd : disjoint (styp_arrow A1 A2) (styp_rcd l A)
  | D_axRcdArr : disjoint (styp_rcd l A) (styp_arrow A1 A2)

inductive has_type : sctx → sexp → dirflag → styp → exp → Prop
  | T_top : uniq GG → has_type GG e_top Inf styp_top trm_unit
  | T_lit : uniq GG → has_type GG (e_lit i5) Inf styp_nat (trm_lit i5)
  | T_var : uniq GG → binds x A GG → has_type GG (e_var_f x) Inf A (trm_var_f x)
  | T_app : has_type GG ee1 Inf (styp_arrow A1 A2) e1 → has_type GG ee2 Chk A1 e2 → has_type GG (e_app ee1 ee2) Inf A2 (trm_app e1 e2)
  | T_merge : has_type GG ee1 Inf A1 e1 → has_type GG ee2 Inf A2 e2 → disjoint A1 A2 → has_type GG (e_merge ee1 ee2) Inf (styp_and A1 A2) (trm_pair e1 e2)
  | T_rcd : has_type GG ee Inf A e → has_type GG (e_rcd l ee) Inf (styp_rcd l A) (trm_rcd l e)
  | T_proj : has_type GG ee Inf (styp_rcd l A) e → has_type GG (e_proj ee l) Inf A (trm_proj e l)
  | T_anno : has_type GG ee Chk A e → has_type GG (e_anno ee A) Inf A e
  | T_abs (L : List Atom) : ( ∀ x, x ∉ L → has_type ((x,A) :: GG) ( open_sexp_wrt_sexp ee (e_var_f x) ) Chk B ( open_exp_wrt_exp e (trm_var_f x) ) ) → has_type GG (e_abs ee) Chk (styp_arrow A B) (trm_abs e)
  | T_sub : has_type GG ee Inf B e → sub B A c → has_type GG ee Chk A (trm_capp c e)

inductive CTyp : C → sctx → dirflag → styp → sctx → dirflag → styp → cc → Prop
  | CTyp_empty1 : CTyp C_Empty GG Inf A GG Inf A cc_Empty
  | CTyp_empty2 : CTyp C_Empty GG Chk A GG Chk A cc_Empty
  | CTyp_appL1 : CTyp C5 GG Inf A GG' Inf (styp_arrow A1 A2) cc5 → has_type GG' ee2 Chk A1 e → CTyp (C_AppL C5 ee2) GG Inf A GG' Inf A2 (cc_AppL cc5 e)
  | CTyp_appL2 : CTyp C5 GG Chk A GG' Inf (styp_arrow A1 A2) cc5 → has_type GG' ee2 Chk A1 e → CTyp (C_AppL C5 ee2) GG Chk A GG' Inf A2 (cc_AppL cc5 e)
  | CTyp_appR1 : has_type GG' ee1 Inf (styp_arrow A1 A2) e → CTyp C5 GG Inf A GG' Chk A1 cc5 → CTyp (C_AppRd ee1 C5) GG Inf A GG' Inf A2 (cc_AppR e cc5)
  | CTyp_appR2 : has_type GG' ee1 Inf (styp_arrow A1 A2) e → CTyp C5 GG Chk A GG' Chk A1 cc5 → CTyp (C_AppRd ee1 C5) GG Chk A GG' Inf A2 (cc_AppR e cc5)
  | CTyp_mergeL1 : CTyp C5 GG Inf A GG' Inf A1 cc5 → has_type GG' ee2 Inf A2 e → disjoint A1 A2 → CTyp (C_MergeL C5 ee2) GG Inf A GG' Inf (styp_and A1 A2) (cc_PairL cc5 e)
  | CTyp_mergeL2 : CTyp C5 GG Chk A GG' Inf A1 cc5 → has_type GG' ee2 Inf A2 e → disjoint A1 A2 → CTyp (C_MergeL C5 ee2) GG Chk A GG' Inf (styp_and A1 A2) (cc_PairL cc5 e)
  | CTyp_mergeR1 : has_type GG' ee1 Inf A1 e → CTyp C5 GG Inf A GG' Inf A2 cc5 → disjoint A1 A2 → CTyp (C_MergeR ee1 C5) GG Inf A GG' Inf (styp_and A1 A2) (cc_PairR e cc5)
  | CTyp_mergeR2 : has_type GG' ee1 Inf A1 e → CTyp C5 GG Chk A GG' Inf A2 cc5 → disjoint A1 A2 → CTyp (C_MergeR ee1 C5) GG Chk A GG' Inf (styp_and A1 A2) (cc_PairR e cc5)
  | CTyp_rcd1 : CTyp C5 GG Inf A GG' Inf B cc5 → CTyp (C_Rcd l C5) GG Inf A GG' Inf (styp_rcd l B) (cc_Rcd l cc5)
  | CTyp_rcd2 : CTyp C5 GG Chk A GG' Inf B cc5 → CTyp (C_Rcd l C5) GG Chk A GG' Inf (styp_rcd l B) (cc_Rcd l cc5)
  | CTyp_proj1 : CTyp C5 GG Inf A GG' Inf (styp_rcd l B) cc5 → CTyp (C_Proj C5 l) GG Inf A GG' Inf B (cc_Proj cc5 l)
  | CTyp_proj2 : CTyp C5 GG Chk A GG' Inf (styp_rcd l B) cc5 → CTyp (C_Proj C5 l) GG Chk A GG' Inf B (cc_Proj cc5 l)
  | CTyp_anno1 : CTyp C5 GG Inf B GG' Chk A cc5 → CTyp (C_Anno C5 A) GG Inf B GG' Inf A cc5
  | CTyp_anno2 : CTyp C5 GG Chk B GG' Chk A cc5 → CTyp (C_Anno C5 A) GG Chk B GG' Inf A cc5
  | CTyp_abs1 : CTyp C5 GG Inf A ((x,A1) :: GG') Chk A2 cc5 → x ∉ GG'.map Prod.fst →
      CTyp (C_Lam x C5) GG Inf A GG' Chk (styp_arrow A1 A2) (cc_Lam x cc5)
  | CTyp_abs2 : CTyp C5 GG Chk A ((x,A1) :: GG') Chk A2 cc5 → x ∉ GG'.map Prod.fst →
      CTyp (C_Lam x C5) GG Chk A GG' Chk (styp_arrow A1 A2) (cc_Lam x cc5)

inductive value : exp → Prop
  | value_unit : value trm_unit
  | value_lit : value (trm_lit i5)
  | value_abs : lc_exp (trm_abs e) → value (trm_abs e)
  | value_pair : value v1 → value v2 → value (trm_pair v1 v2)
  | value_rcd : value v → value (trm_rcd l v)
  | value_cabs : value v → value (trm_capp ( (co_arr c1 c2) ) v)
  | value_cpair : value v → value (trm_capp co_distArr v)
  | value_topArr : value v → value (trm_capp co_topArr v)

inductive step : exp → exp → Prop
  | step_id : value v → step (trm_capp co_id v) v
  | step_trans : value v → step (trm_capp ( (co_trans c1 c2) ) v) (trm_capp c1 ( (trm_capp c2 v) ) )
  | step_top : value v → step (trm_capp co_top v) trm_unit
  | step_topArr : step (trm_app ( (trm_capp co_topArr trm_unit) ) trm_unit) trm_unit
  | step_arr : value v1 → value v2 → step (trm_app ( (trm_capp ( (co_arr c1 c2) ) v1) ) v2) (trm_capp c2 ( (trm_app v1 ( (trm_capp c1 v2) ) ) ) )
  | step_pair : value v → step (trm_capp (co_pair c1 c2) v) (trm_pair (trm_capp c1 v) (trm_capp c2 v))
  | step_distArr : value v1 → value v2 → value v3 → step (trm_app ( (trm_capp co_distArr (trm_pair v1 v2)) ) v3) (trm_pair (trm_app v1 v3) (trm_app v2 v3))
  | step_projl : value v1 → value v2 → step (trm_capp co_proj1 (trm_pair v1 v2)) v1
  | step_projr : value v1 → value v2 → step (trm_capp co_proj2 (trm_pair v1 v2)) v2
  | step_crcd : value v → step (trm_capp (co_rcd l c) (trm_rcd l v)) (trm_rcd l (trm_capp c v))
  | step_topRcd : step (trm_capp (co_topRcd l) trm_unit) (trm_rcd l trm_unit)
  | step_distRcd : value v1 → value v2 → step (trm_capp (co_distRcd l) (trm_pair (trm_rcd l v1) (trm_rcd l v2))) (trm_rcd l (trm_pair v1 v2))
  | step_projRcd : value v → step (trm_proj (trm_rcd l v) l) v
  | step_beta : lc_exp (trm_abs e) → value v → step (trm_app ( (trm_abs e) ) v) (open_exp_wrt_exp e v )
  | step_app1 : lc_exp e2 → step e1 e1' → step (trm_app e1 e2) (trm_app e1' e2)
  | step_app2 : value v1 → step e2 e2' → step (trm_app v1 e2) (trm_app v1 e2')
  | step_pair1 : lc_exp e2 → step e1 e1' → step (trm_pair e1 e2) (trm_pair e1' e2)
  | step_pair2 : value v1 → step e2 e2' → step (trm_pair v1 e2) (trm_pair v1 e2')
  | step_capp : step e e' → step (trm_capp c e) (trm_capp c e')
  | step_rcd1 : step e e' → step (trm_rcd l e) (trm_rcd l e')
  | step_rcd2 : step e e' → step (trm_proj e l) (trm_proj e' l)

inductive star (R : exp → exp → Prop) : exp → exp → Prop
  | refl : star R a a
  | next : R a b → star R b c → star R a c
def kleene_equiv (a b : exp) := ∃ k, star step a (trm_lit k) ∧ star step b (trm_lit k)
def appctx : cc → exp → exp
  | cc_Empty, t => t
  | cc_Lam x c, t => trm_abs (close_exp_wrt_exp x (appctx c t))
  | cc_AppL c u, t => trm_app (appctx c t) u
  | cc_AppR u c, t => trm_app u (appctx c t)
  | cc_PairL c u, t => trm_pair (appctx c t) u
  | cc_PairR u c, t => trm_pair u (appctx c t)
  | cc_Co a c, t => trm_capp a (appctx c t)
  | cc_Rcd l c, t => trm_rcd l (appctx c t)
  | cc_Proj c l, t => trm_proj (appctx c t) l

def ctx_equiv (Γ : sctx) (E1 E2 : sexp) (A : styp) := ∀ e1 e2 dir dir' C₀ c,
  has_type Γ E1 dir A e1 → has_type Γ E2 dir A e2 →
  CTyp C₀ Γ dir A [] dir' styp_nat c → kleene_equiv (appctx c e1) (appctx c e2)

theorem coherence_thm (Γ : sctx) (E : sexp) (A : styp) : ctx_equiv Γ E E A := by
  sorry

end NeColus
