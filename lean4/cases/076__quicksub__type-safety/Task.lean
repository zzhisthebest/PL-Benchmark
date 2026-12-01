namespace QuickSub
abbrev Atom := Nat
-- Finite sets as characteristic bits, ending at the greatest member.
inductive Bits where
  | last
  | next (bit : Bool) (tail : Bits)
abbrev atoms := Option Bits
def emp : atoms := none
def oneBits : Nat → Bits
  | 0 => .last
  | n+1 => .next false (oneBits n)
def one (x : Atom) : atoms := some (oneBits x)
def joinBits : Bits → Bits → Bits
  | .last, .last => .last
  | .last, .next _ bs => .next true bs
  | .next _ as, .last => .next true as
  | .next a as, .next b bs => .next (a || b) (joinBits as bs)
def union : atoms → atoms → atoms
  | none, s | s, none => s
  | some a, some b => some (joinBits a b)
def bitAt : Bits → Nat → Bool
  | .last, 0 => true
  | .last, _+1 => false
  | .next b _, 0 => b
  | .next _ bs, n+1 => bitAt bs n
def hasBit : atoms → Nat → Bool
  | none, _ => false
  | some bs, n => bitAt bs n
instance : Membership Atom atoms := ⟨fun s x => hasBit s x = true⟩
instance (x : Atom) (s : atoms) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (hasBit s x = true))
inductive typ where
  | typ_top | typ_nat | typ_bvar (j : Nat) | typ_fvar (x : Atom)
  | typ_mu (a : typ) | typ_arrow (a b : typ)
open typ

def openRec (k : Nat) (u : typ) : typ → typ
  | .typ_bvar j => if k = j then u else typ_bvar j
  | .typ_fvar x => typ_fvar x
  | .typ_nat => typ_nat
  | .typ_top => typ_top
  | .typ_arrow a b => typ_arrow (openRec k u a) (openRec k u b)
  | .typ_mu a => typ_mu (openRec (k+1) u a)
def open_tt (a u : typ) := openRec 0 u a
inductive LcTy : typ → Prop where
  | type_top :
      LcTy typ_top
  | type_nat :
      LcTy typ_nat
  | type_var : ∀ X,
      LcTy (typ_fvar X)
  | type_arrow : ∀ T1 T2,
      LcTy T1 →
      LcTy T2 →
      LcTy (typ_arrow T1 T2)
  | type_mu : ∀ (L : atoms) T,
      (∀ X, X ∉ L → LcTy (open_tt T (typ_fvar X))) →
      LcTy (typ_mu T)


def fv_tt : typ → atoms
  | .typ_fvar x => one x
  | .typ_arrow a b => union (fv_tt a) (fv_tt b)
  | .typ_mu a => fv_tt a
  | .typ_nat | .typ_top | .typ_bvar _ => emp
inductive IsoMode where
  | Neg | Pos
open IsoMode
inductive CmpMode where
  | lt | eq
inductive binding where
  | bind_sub (m : IsoMode) | bind_typ (a : typ)
open binding
abbrev env := List (Atom × binding)
def dom (e : List (Atom × α)) := e.map Prod.fst

inductive WFS : env → typ → Prop where
| WFS_top : ∀ E, WFS E typ_top
| WFS_nat : ∀ E, WFS E typ_nat
| WFS_fvar : ∀ X E im,
    (X,bind_sub im) ∈ E →
    WFS E (typ_fvar X)
| WFS_arrow : ∀ E A B,
    WFS E A →
    WFS E B →
    WFS E (typ_arrow A B)
| WFS_rec : ∀ (L : atoms) E A im,

      (∀  X , X ∉ L →
        WFS ((X, bind_sub im) :: E) (open_tt A (typ_fvar X))) →
      WFS E (typ_mu A)

inductive wf_env : env → Prop where
  | wf_env_empty :
      wf_env []
  | wf_env_sub : ∀ (E : env) (X : Atom) im,
      wf_env E →
      X ∉ dom E →
      wf_env ((X, bind_sub im) :: E)
  | wf_env_typ : ∀ (E : env) (x : Atom) (T : typ),
      wf_env E →
      WFS E T →
      x ∉ dom E →
      wf_env ((x, bind_typ T) :: E)


def flip_im : IsoMode → IsoMode
  | .Neg => .Pos
  | .Pos => .Neg
def compose_cm (a b : CmpMode) (s t : atoms) : Option CmpMode :=
  match a,b with
  | .lt,.lt => some .lt
  | .eq,.lt => if s.isNone then some .lt else none
  | .lt,.eq => if t.isNone then some .lt else none
  | .eq,.eq => some .eq
inductive Sub : IsoMode → CmpMode → atoms → env → typ → typ → Prop where

| Sa_nat: ∀ E im,
    wf_env E →
    Sub im CmpMode.eq emp E typ_nat typ_nat

| Sa_top_eq: ∀ E im,
    wf_env E →
    Sub im CmpMode.eq emp E typ_top typ_top

| Sa_top_lt: ∀ E im A,
    wf_env E → WFS E A → A ≠ typ_top →
    Sub im CmpMode.lt emp E A typ_top
| Sa_fvar_pos: ∀ E X im,
    wf_env E → (X,bind_sub im) ∈ E →
    Sub im CmpMode.eq emp E (typ_fvar X) (typ_fvar X)
| Sa_fvar_neg: ∀ E X im,
    wf_env E → (X,bind_sub (flip_im im)) ∈ E →
    Sub im CmpMode.eq (one X) E (typ_fvar X) (typ_fvar X)
| Sa_arrow: ∀ E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im,
    Sub (flip_im im) cm1 evs1 E B1 A1 →
    Sub im cm2 evs2 E A2 B2 →
    compose_cm cm1 cm2 evs1 evs2 = some cm →
    Sub im cm (union evs1 evs2) E (typ_arrow A1 A2) (typ_arrow B1 B2)
| Sa_rec_lt: ∀ (L : atoms) A1 A2 evs E im,
    (∀ X,  X ∉ L →
        Sub im CmpMode.lt evs ((X, bind_sub im) :: E) (open_tt A1 (typ_fvar X)) (open_tt A2 (typ_fvar X))) →

    Sub im CmpMode.lt evs E (typ_mu A1) (typ_mu A2)
| Sa_rec_eq_notin: ∀ (L : atoms) A1 A2 evs E im,
    (∀ X,  X ∉ L →
        Sub im CmpMode.eq evs ((X, bind_sub im) :: E) (open_tt A1 (typ_fvar X)) (open_tt A2 (typ_fvar X))) →
    Sub im CmpMode.eq evs E (typ_mu A1) (typ_mu A2)

| Sa_rec_eq_in: ∀ (L : atoms) A1 A2 (evs : atoms) E im,
    (∀ X,  X ∉ L →
        Sub im CmpMode.eq (union (one X) evs) ((X, bind_sub im) :: E) (open_tt A1 (typ_fvar X)) (open_tt A2 (typ_fvar X))) →
    Sub im CmpMode.eq (union evs (fv_tt A1)) E (typ_mu A1) (typ_mu A2)
| Sa_evs_proper: ∀ im cm evs evs' E A1 A2,
    Sub im cm evs E A1 A2 →
    (∀ x, x ∈ evs ↔ x ∈ evs') →
    Sub im cm evs' E A1 A2


inductive exp where
  | exp_bvar (i : Nat) | exp_fvar (x : Atom) | exp_abs (t : typ) (e : exp)
  | exp_app (e f : exp) | exp_nat | exp_unfold (t : typ) (e : exp) | exp_fold (t : typ) (e : exp)
open exp
def openERec (k : Nat) (u : exp) : exp → exp
  | .exp_bvar i => if k = i then u else exp_bvar i
  | .exp_fvar x => exp_fvar x
  | .exp_abs t e => exp_abs t (openERec (k+1) u e)
  | .exp_app e f => exp_app (openERec k u e) (openERec k u f)
  | .exp_nat => exp_nat
  | .exp_unfold t e => exp_unfold t (openERec k u e)
  | .exp_fold t e => exp_fold t (openERec k u e)
def open_ee (e u : exp) := openERec 0 u e
inductive expr : exp → Prop where
 | lc_fvar : ∀ (x : Atom),
     expr (exp_fvar x)
 | lc_abs : ∀ (e : exp) (L : atoms) T,
     (∀ x, x ∉ L → expr (open_ee e (exp_fvar x)))  →
     LcTy T →
     expr (exp_abs T e)
 | lc_app : ∀ (e1 e2 : exp),
     expr e1 →
     expr e2 →
     expr (exp_app e1 e2)
 | lc_nat :
     expr exp_nat
 | lc_unfold: ∀ T e,
     LcTy T →
     expr e →
     expr (exp_unfold T e)
 | lc_fold: ∀ T e,
     LcTy T →
     expr e →
     expr (exp_fold T e)

inductive typing : env → exp → typ → Prop where
| typing_nat: ∀ G,
    wf_env G →
    typing G (exp_nat) (typ_nat)
| typing_var : ∀ (G : env) (x : Atom) (T : typ),
     wf_env G →
     (x, bind_typ T) ∈ G  →
     typing G (exp_fvar x) T
 | typing_abs : ∀ (L : atoms) (G : env) (T1 : typ) (e : exp) (T2 : typ),
     (∀ x , x ∉ L → typing ((x, bind_typ T1) :: G) (open_ee e (exp_fvar x)) T2)  →
     typing G (exp_abs T1 e) (typ_arrow T1 T2)
 | typing_app : ∀ (G : env) (e1 e2 : exp) (T2 T1 : typ),
     typing G e1 (typ_arrow T1 T2) →
     typing G e2 T1 →
     typing G (exp_app e1 e2) T2
 | typing_fold : ∀ G A e ,
     typing G e  (open_tt A  (typ_mu A))    →
     WFS G (typ_mu A) →
     typing G (exp_fold (typ_mu A) e) (typ_mu A)
 | typing_unfold : ∀ G T e,
     typing G e (typ_mu T) →
     typing G (exp_unfold (typ_mu T) e)  (open_tt T  (typ_mu T))
 | typing_sub: ∀ G T e S evs cm,
     typing G e S →
     Sub Pos cm evs G S T →

     typing G e T

inductive value : exp → Prop where
  | value_abs : ∀ t1 T,
      expr (exp_abs T t1) →
      value (exp_abs T t1)
  | value_nat:
      value exp_nat
  | value_fold: ∀ T e,
      LcTy T →
      value e →
      value (exp_fold T e)

inductive step : exp → exp → Prop where
 | step_beta : ∀ (e1 e2 : exp) T,
     expr (exp_abs T e1) →
     value e2 →
     step (exp_app  (exp_abs T e1) e2)  (open_ee e1 e2)
 | step_app1 : ∀ (e1 e2 e1' : exp),
     expr e2 →
     step e1 e1' →
     step (exp_app e1 e2) (exp_app e1' e2)
 | step_app2 : ∀ v1 e2 e2',
     value v1 →
     step e2 e2' →
     step (exp_app v1 e2) (exp_app v1 e2')
 | step_fld: ∀ S T v,
     value v →
     LcTy T →
     LcTy S →
     step (exp_unfold S (exp_fold T v)) v
 | step_fold: ∀ e e' T,
     step e e' →
     LcTy T →
     step (exp_fold T e) (exp_fold T e')
 | step_unfold: ∀ e e' T,
     step e e' →
     LcTy T →
     step (exp_unfold T e) (exp_unfold T e')

theorem preservation : ∀ e e' T, typing [] e T → step e e' → typing [] e' T := by sorry

theorem progress : ∀ e T, typing [] e T → value e ∨ ∃ e', step e e' := by sorry
end QuickSub
