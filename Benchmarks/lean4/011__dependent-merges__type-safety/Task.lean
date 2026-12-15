namespace DependentMerges
inductive typ where
  | int | top | inter (a b : typ) | rcd (x : Nat) (a : typ) | arr (a b : typ)
open typ
inductive mode where
  | inf | chk
open mode
inductive fmode where
  | bl | wh
open fmode
inductive exp where
  | lit (i : Nat) | unit | ctx | merge (a b : exp) | ann (e : exp) (a : typ)
  | record (x : Nat) (e : exp) | proj (e : exp) (x : Nat)
  | lam (m : fmode) (e : exp) | app (a b : exp) | box (a b : exp)
open exp

inductive sub : typ  →  typ  →  Prop where
  | sint  : sub int int
  | stop  : ∀ A, sub A top
  | sand  : ∀ A B C, sub A B  →  sub A C  →  sub A (inter B C)
  | sandl : ∀ A B C, sub A C  →  sub (inter A B) C
  | sandr : ∀ A B C, sub B C  →  sub (inter A B) C
  | srcd  : ∀ x A B, sub A B  →  sub (rcd x A) (rcd x B)
  | sarr  : ∀ A B C D, sub C A  →  sub B D  →  sub (arr A B) (arr C D)

inductive gord : typ  →  Prop where
  | GO_int :
      gord int
  | GO_arrow : ∀ A B,
      gord B  → 
      gord (arr A B)
  | GO_rcd : ∀ x B,
      gord B  → 
      gord (rcd x B)

def cost_spec (A B : typ) := ∃ C, gord C ∧ sub A C ∧ sub B C

def disjoint (A B : typ) := ¬ (cost_spec A B)

inductive value : exp  →  Prop where
  | vlit : ∀ i, value (lit i)
  | vunit : value unit
  | vmrg : ∀ e1 e2, value e1  →  value e2  →  value (merge e1 e2)
  | vrec : ∀ x e, value e  →  value (record x e)
  | vclos : ∀ e1 e A B, value e1  →  value (box e1 (ann (lam bl e) (arr A B)))
  | vsclos : ∀ e1 e A B l, value e1  →  value (box e1 (ann (lam wh e) (arr (rcd l A) B)))

inductive genv : typ  →  exp  →  Prop where
  | genv_top : genv top unit
  | genv_arr : ∀ A B v,
      genv B v  → 
      genv (arr A B) (box unit (ann (lam bl v) (arr A B)))
  | genv_and : ∀ A B v1 v2, genv A v1  →  genv B v2  →  genv (inter A B) (merge v1 v2)
  | genv_rcd : ∀ A l v, genv A v  →  genv (rcd l A) (record l v)

inductive ord : typ  →  Prop where
  | O_int :
      ord int
  | O_arrow : ∀ A B,
      ord (arr A B)
  | O_rcd : ∀ x B,
      ord (rcd x B)

inductive toplike : typ  →  Prop where
  | TL_top :
      toplike top
  | TL_and : ∀ A B,
      toplike A  → 
      toplike B  → 
      toplike (inter A B)
  | TL_arr : ∀ (A B : typ),
      toplike B  → 
      toplike (arr A B)
  | TL_rcd : ∀ x (B : typ),
      toplike B  → 
      toplike (rcd x B)

inductive Ext : typ  →  fmode  →  typ  →  Prop where
  | ext_bl: ∀ A, Ext A bl A
  | ext_wh: ∀ x A, Ext (rcd x A) wh A

inductive casting : exp  →  typ  →  exp  →  Prop where
  | cast_top  : ∀ v, casting v top unit
  | cast_int  : ∀ i, casting (lit i) int (lit i)
  | cast_mrgl : ∀ v1 v2 A v1',
      casting v1 A v1'  → 
      ord A  → 
      casting (merge v1 v2) A v1'
  | cast_mrgr : ∀ v1 v2 A v2',
      casting v2 A v2'  → 
      ord A  → 
      casting (merge v1 v2) A v2'
  | cast_and : ∀ v v1 v2 A B,
      casting v A v1  → 
      casting v B v2  → 
      casting v (inter A B) (merge v1 v2)
  | cast_rcd : ∀ v A v' x,
      casting v A v'  → 
      casting (record x v) (rcd x A) (record x v')
  | cast_arr : ∀ e v A B C D A' fm,
      value v  → 
      ¬ toplike D  → 
      Ext A fm A'  → 
      sub C A'  → 
      sub B D  → 
      casting (box v (ann (lam fm e) (arr A B))) (arr C D) (box v (ann (lam fm e) (arr A D)))
  | cast_arr_tl : ∀ e v A B C D v' fm A',
      value v  → 
      toplike D  → 
      Ext A fm A'  → 
      sub C A'  → 
      sub B D  → 
      genv (arr C D) v'  → 
      casting (box v (ann (lam fm e) (arr A B))) (arr C D) v'

def consistencySpec (v1 v2 : exp) :=
  ∀ A v1' v2', casting v1 A v1'  →  casting v2 A v2'  →  v1' = v2'

inductive has_type : typ  →  exp  →  mode  →  typ  →  Prop where
  | tlit : ∀ G i, has_type G (lit i) inf int
  | tunit : ∀ G, has_type G unit inf top
  | tctx : ∀ G, has_type G ctx inf G
  | tmrg : ∀ G e1 e2 A B,
      has_type G e1 inf A  → 
      has_type (inter G A) e2 inf B  → 
      disjoint A B  → 
      disjoint G A  → 
      has_type G (merge e1 e2) inf (inter A B)
  | tcon : ∀ G v1 v2 A B,
      has_type G v1 inf A  → 
      has_type G v2 inf B  → 
      value v1  → 
      value v2  → 
      consistencySpec v1 v2 → 
      has_type G (merge v1 v2) inf (inter A B)
  | tann : ∀ G e A,
      has_type G e chk A  → 
      has_type G (ann e A) inf A
  | tlam : ∀ A e B G C fm A',
      disjoint G A  → 
      Ext A fm A'  → 
      sub C A'  → 
      has_type (inter G A) e chk B  → 
      has_type G (ann (lam fm e) (arr A B)) inf (arr C B)
  | tapp : ∀ G e1 e2 A B,
      has_type G e1 inf (arr A B)  → 
      has_type G e2 chk A  → 
      has_type G (app e1 e2) inf B
  | tbox : ∀ e1 e2 A B G,
      has_type G e1 inf B  → 
      has_type B e2 inf A  → 
      has_type G (box e1 e2) inf A
  | tsub : ∀ G e A B,
      has_type G e inf A  → 
      sub A B  → 
      has_type G e chk B
  | trec : ∀ G e x A,
      has_type G e inf A  → 
      has_type G (record x e) inf (rcd x A)
  | tproj : ∀ G e x A,
      has_type G e inf (rcd x A)  → 
      has_type G (proj e x) inf A

inductive Constr : typ  →  exp  →  fmode  →  exp  →  Prop where
  | constr_bl: ∀ A v, Constr A v bl v
  | constr_wh: ∀ x A v, Constr (rcd x A) v wh (record x v)

inductive step : exp  →  exp  →  exp  →  Prop where
  | step_ctx : ∀ v, value v  →  step v ctx v
  | step_annv : ∀ v v1 A v1', value v  →  casting v1 A v1'  →  value v1  →  step v (ann v1 A) v1'
  | step_anne : ∀ v e e' A, step v e e'  →  step v (ann e A) (ann e' A)
  | step_mrgr : ∀ v e e' v1, step (merge v v1)  e e'  →  value v1  →  step v (merge v1 e) (merge v1 e')
  | step_mrgl : ∀ v e1 e1' e2, step v e1 e1'  →  step v (merge e1 e2) (merge e1' e2)
  | step_rcde : ∀ v e' e x, step v e e'  →  step v (record x e) (record x e')
  | step_projv : ∀ v v1 x, value v  →  value v1  →  step v (proj (record x v1) x) v1
  | step_proje : ∀ v e' e x, step v e e'  →  step v (proj e x) (proj e' x)
  | step_switch : ∀ v e A B fm,
      value v  → 
      step v (ann (lam fm e) (arr A B)) (box v (ann (lam fm e) (arr A B)))
  | step_beta : ∀ v v1 A B v1' e v2 A' fm v3,
      Ext A fm A'  → 
      casting v1 A' v1'  → 
      value v  → 
      value v1  → 
      value v2  → 
      Constr A v1' fm v3  → 
      step v (app (box v2 (ann (lam fm e) (arr A B))) v1) (box (merge v2 v3) (ann e B))
  | step_appl : ∀ v e1 e1' e2, step v e1 e1'  →  step v (app e1 e2) (app e1' e2)
  | step_appr : ∀ v v1 e2 e2', step v e2 e2'  →  value v1  →  step v (app v1 e2) (app v1 e2')
  | step_boxv : ∀ v v1 v2, value v  →  value v1  →  value v2  →  step v (box v1 v2) v2
  | step_boxe : ∀ e e' v v1,
      step v1 e e'  → 
      value v  → 
      ¬ value (box v1 e)  → 
      step v (box v1 e) (box v1 e')
  | step_boxc : ∀ e1 e2 v e,
      step v e1 e2  → 
      value v  → 
      step v (box e1 e) (box e2 e)

inductive Star (r : α → α → Prop) : α → α → Prop where
  | refl : Star r a a
  | step : r a b → Star r b c → Star r a c

theorem gen_type_safety : ∀ G e m A, has_type G e m A → ∀ v e',
    value v → has_type top v inf G → Star (step v) e e' →
    value e' ∨ ∃ e'', step v e' e'' := by sorry
end DependentMerges
