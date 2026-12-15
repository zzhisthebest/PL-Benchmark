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


abbrev i := Nat
abbrev sctx := List (i × typ)
inductive sexp where
  | se_i (x : Nat) | se_lit (n : Nat) | se_unit | se_abs (x : Nat) (e : sexp)
  | se_app (e f : sexp) | se_merge (e f : sexp)
open sexp

inductive lityp : typ  →  Prop where
  | li_int : lityp int
  | li_top : lityp top
  | li_arr : ∀ (A B : typ),
      lityp A  → 
      lityp B  → 
      lityp (arr A B)
  | li_and : ∀ (A B : typ),
      lityp A  → 
      lityp B  → 
      lityp (inter A B)


def sbinds (x : i) (A : typ) (E : sctx) := (x,A) ∈ E
def sdom (E : sctx) := E.map Prod.fst
inductive suniq : sctx → Prop where
  | suniq_nil : suniq []
  | suniq_push : suniq E → x ∉ sdom E → suniq ((x,A) :: E)
def ctx_sw : sctx → typ
  | [] => top
  | (x,A) :: E => inter (ctx_sw E) (rcd x A)

inductive contains : Nat  →  typ  →  Prop where
  | ct_rcd : ∀ x A,
      contains x (rcd x A)
  | ct_andl : ∀ x A B,
      contains x A  → 
      contains x (inter A B)
  | ct_andr : ∀ x A B,
      contains x B  → 
      contains x (inter A B)

def fresh (x : Nat) (A : typ) := ¬ (contains x A)

inductive styping : sctx  →  sexp  →  typ  →  exp  →  Prop where
  | styping_lit : ∀ (G : sctx) (i5 : i),
      suniq  G   → 
      styping G (se_lit i5) int (lit i5)
  | styping_top : ∀ (G : sctx),
      suniq  G   → 
      styping G se_unit top unit
  | styping_var : ∀ (G : sctx) (x : i) (A : typ),
      suniq G   → 
      sbinds  x A G   → 
      lityp A  → 
      styping G (se_i x) A (proj  ( (ann ctx (rcd x A)) )  x)
  | styping_abs : ∀ (G : sctx) (x : i) (A : typ) (ee : sexp) (B : typ) (e : exp),
      styping  (List.cons ( x , A )  G )  ee B e  → 
      lityp A  → 
      lityp B  → 
      styping G (se_abs x ee) (arr A B) (ann (lam wh e) (arr (rcd x A) B))
  | styping_app : ∀ (G : sctx) (ee1 ee2 : sexp) (B : typ) (e1 e2 : exp) (A : typ),
      styping G ee1 (arr A B) e1  → 
      styping G ee2 A e2  → 
      lityp A  → 
      lityp B  → 
      styping G (se_app ee1 ee2) B (app e1 e2)
  | styping_merge : ∀ (G : sctx) (ee1 ee2 : sexp) (B : typ) (e1 e2 : exp) (A : typ) (m : Nat),
    styping G ee1 A e1  → 
    styping G ee2 B e2  → 
    lityp A  → 
    lityp B  → 
    disjoint A B  → 
    fresh m A  → 
    styping G (se_merge ee1 ee2) (inter A B) (box (record m ctx) (merge (box (proj ctx m) e1) (box (proj (ann ctx (rcd m (ctx_sw G))) m) e2)))
  | styping_sub : ∀ (G : sctx) (ee1 ee2 : sexp) (B : typ) (e1 e2 : exp) (A : typ) (m : Nat),
    styping G ee1 A e1  → 
    lityp A  → 
    lityp B  → 
    sub A B  → 
    styping G ee1 B (ann e1 B)


theorem encoding_complete : ∀ G A ee e, styping G ee A e → has_type (ctx_sw G) e inf A := by sorry
end DependentMerges
