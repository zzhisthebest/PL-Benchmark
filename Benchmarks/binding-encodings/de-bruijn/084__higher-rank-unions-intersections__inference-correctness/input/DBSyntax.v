Require Import Bool.

Require Import Metalib.Metatheory.

Require Import List.

Definition typvar : Set := var.

Definition expvar : Set := var.

Inductive typ : Set :=
 | typ_unit : typ
 | typ_top : typ
 | typ_bot : typ
 | typ_index (_:nat)
 | typ_unknown (X:typvar)
 | typ_arrow (A1:typ) (A2:typ)
 | typ_all (A:typ)
 | typ_union (A1:typ) (A2:typ)
 | typ_intersection (A1:typ) (A2:typ).

Inductive exp : Set :=
 | exp_unit : exp
 | exp_var_b (_:nat)
 | exp_var_f (x:expvar)
 | exp_abs (e:exp)
 | exp_app (e1:exp) (e2:exp)
 | exp_tabs (e:exp)
 | exp_tapp (e:exp) (A:typ)
 | exp_anno (e:exp) (A:typ).

(* Lexical type variables have positions; algorithmic existentials have stable
   identities. Crossing a term lambda does not change type-variable depth. *)
Definition up (r : nat -> nat) i :=
  match i with 0 => 0 | S j => S (r j) end.

Fixpoint rename (r : nat -> nat) (A : typ) : typ :=
  match A with
  | typ_index i => typ_index (r i)
  | typ_arrow A B => typ_arrow (rename r A) (rename r B)
  | typ_union A B => typ_union (rename r A) (rename r B)
  | typ_intersection A B => typ_intersection (rename r A) (rename r B)
  | typ_all B => typ_all (rename (up r) B)
  | _ => A
  end.

Definition under (f : nat -> typ) i :=
  match i with 0 => typ_index 0 | S j => rename S (f j) end.
Definition under_meta (m : typvar -> typ) X := rename S (m X).

Fixpoint inst (f : nat -> typ) (m : typvar -> typ) (A : typ) : typ :=
  match A with
  | typ_unknown X => m X
  | typ_index i => f i
  | typ_arrow A B => typ_arrow (inst f m A) (inst f m B)
  | typ_union A B => typ_union (inst f m A) (inst f m B)
  | typ_intersection A B => typ_intersection (inst f m A) (inst f m B)
  | typ_all B => typ_all (inst (under f) (under_meta m) B)
  | _ => A
  end.

Fixpoint inst_exp (f : nat -> typ) (m : typvar -> typ) (e : exp) : exp :=
  match e with
  | exp_abs b => exp_abs (inst_exp f m b)
  | exp_tabs b => exp_tabs (inst_exp (under f) (under_meta m) b)
  | exp_anno b A => exp_anno (inst_exp f m b) (inst f m A)
  | exp_tapp b A => exp_tapp (inst_exp f m b) (inst f m A)
  | exp_app a b => exp_app (inst_exp f m a) (inst_exp f m b)
  | _ => e
  end.

Definition plug (A : typ) i :=
  match i with 0 => A | S j => typ_index j end.
Definition solve_slot (X : typvar) (A : typ) Y :=
  if eq_var X Y then A else typ_unknown Y.
