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

inductive posvar : IsoMode → Atom → typ → typ → Prop where
| pos_nat: ∀ X m,
    posvar m X typ_nat typ_nat
| pos_top: ∀ X A m,
    LcTy A →
    posvar m X A typ_top
| pos_top_flip: ∀ X A m,
    LcTy A →
    posvar m X typ_top A
| pos_fvar_x: ∀ X,
    posvar Pos X (typ_fvar X) (typ_fvar X)
| pos_fvar_y: ∀ X Y m,
    X ≠ Y →
    posvar m X (typ_fvar Y) (typ_fvar Y)
| pos_arrow: ∀ X m A1 A2 B1 B2,
    posvar (flip_im m) X B1 A1 →
    posvar m X A2 B2 →
    posvar m X (typ_arrow A1 A2) (typ_arrow B1 B2)
| pos_rec: ∀ X m A B (L : atoms),
    (∀ Y, Y ∉ (union (one X) L) →
               posvar m X (open_tt A (typ_fvar Y)) (open_tt B (typ_fvar Y))) →
     (∀ Y, Y ∉ (union (one X) L) →
               posvar Pos Y (open_tt A (typ_fvar Y)) (open_tt B (typ_fvar Y))) →
    posvar m X (typ_mu A) (typ_mu B)
| pos_rec_t : ∀ A X m (L : atoms),
    X ∉ fv_tt A →
    (∀ Y, Y ∉ (union (one X) L) →
               LcTy (open_tt A (typ_fvar Y))) →
    posvar m X (typ_mu A) (typ_mu A)

namespace Amber
inductive binding where
  | bind_sub | bind_typ (t : typ)
open binding
abbrev env := List (Atom × binding)
inductive WFS : env → typ → Prop where
| WFS_top : ∀ E, WFS E typ_top
| WFS_nat : ∀ E, WFS E typ_nat
| WFS_fvar : ∀ X E ,
    (X,Amber.binding.bind_sub) ∈ E →
    WFS E (typ_fvar X)
| WFS_arrow : ∀ E A B,
    WFS E A →
    WFS E B →
    WFS E (typ_arrow A B)
| WFS_rec : ∀ (L : atoms) E A,

      (∀  X , X ∉ L →
        WFS ((X, Amber.binding.bind_sub) :: E) (open_tt A (typ_fvar X))) →
      WFS E (typ_mu A)

inductive wf_env : env → Prop where
  | wf_env_empty :
      wf_env []
  | wf_env_sub : ∀ (E : env) (X : Atom) ,
      wf_env E →
      X ∉ dom E →
      wf_env ((X, Amber.binding.bind_sub) :: E)
  | wf_env_typ : ∀ (E : env) (x : Atom) (T : typ),
      wf_env E →
      WFS E T →
      x ∉ dom E →
      wf_env ((x, Amber.binding.bind_typ T) :: E)

inductive sub_amber2 : env → typ → typ → Prop where
| sam2_nat: ∀ E,
    wf_env E →
    sub_amber2 E typ_nat typ_nat
| sam2_top: ∀ E A,
    WFS E A →
    wf_env E →
    sub_amber2 E A typ_top
| sam2_fvar: ∀ E X,
    (X,Amber.binding.bind_sub) ∈ E →
    wf_env E →
    sub_amber2 E (typ_fvar X) (typ_fvar X)
| sam2_arrow: ∀ E A1 A2 B1 B2,
    sub_amber2 E B1 A1 →
    sub_amber2 E A2 B2 →
    sub_amber2 E (typ_arrow A1 A2) (typ_arrow B1 B2)
| sam2_rec: ∀ E A B (L : atoms),
    (∀ X , X ∉ L →
                sub_amber2 ((X, Amber.binding.bind_sub) :: E) (open_tt A (typ_fvar X)) (open_tt B (typ_fvar X))) →
    (∀ X , X ∉ L →
                posvar Pos X (typ_mu A) (typ_mu B)) →
    sub_amber2 E (typ_mu A) (typ_mu B)


end Amber
def drop_im : binding → Amber.binding
  | .bind_sub _ => .bind_sub
  | .bind_typ t => .bind_typ t
theorem pos_esa_sound : ∀ im cm evs E A B, Sub im cm evs E A B →
    Amber.sub_amber2 (E.map fun (x,b) => (x,drop_im b)) A B := by sorry

theorem pos_esa_complete_final : ∀ A B, Amber.sub_amber2 [] A B →
    ∃ cm evs, Sub Pos cm evs [] A B := by sorry
end QuickSub
