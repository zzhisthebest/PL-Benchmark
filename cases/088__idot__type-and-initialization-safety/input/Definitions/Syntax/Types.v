Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import LibExtra SyntaxClasses.

Require Import Vars.

Inductive init_typ : Set :=
  | committed : init_typ
  | free : init_typ
  | unspecified : init_typ.

Notation inits := (list init_typ).

Notation init_ctx := (env init_typ).

Inductive typ : Set :=
  | typ_top  : typ
  | typ_bot  : typ
  | typ_rcd  : dec -> typ
  | typ_and  : typ -> typ -> typ
  | typ_sel  : avar -> typ_label -> typ
  | typ_bnd  : typ -> typ
  | typ_all  : typ -> typ -> typ
  | typ_con  : typs -> inits -> typ -> typ

with typs : Set :=
  | typs_nil : typs
  | typs_cons : typ -> typs -> typs

with dec : Set :=
  | dec_typ  : typ_label -> typ -> typ -> dec
  | dec_trm  : trm_label -> typ -> typ -> dec.

Fixpoint typs_to_list (Ts : typs) : list typ :=
  match Ts with
  | typs_nil => nil
  | typs_cons T Ts' => (T :: typs_to_list Ts')%list
  end.

Instance TypsToList : ToList typ typs := typs_to_list.

Arguments TypsToList _ /.

Fixpoint open_rec_typ (k: nat) (u: var) (T: typ) {struct T} : typ :=
  match T with
  | typ_top        => typ_top
  | typ_bot        => typ_bot
  | typ_rcd D      => typ_rcd (open_rec_dec k u D)
  | typ_and T1 T2  => typ_and (open_rec_typ k u T1)
                             (open_rec_typ k u T2)
  | typ_sel x L    => typ_sel (open_rec k u x) L
  | typ_bnd T      => typ_bnd (open_rec_typ (S k) u T)
  | typ_all T1 T2  => typ_all (open_rec_typ k u T1)
                             (open_rec_typ (S k) u T2)
  | typ_con Ts is' T =>
    typ_con
      (open_rec_typs k u Ts)
      is'
      (open_rec_typ (S (length_s Ts) + k) u T)

  end with
open_rec_typs (k : nat) (u : var) (Ts : typs) : typs :=
  match Ts with
  | typs_nil => typs_nil
  | typs_cons T Ts =>
    typs_cons (open_rec_typ k u T)
              (open_rec_typs k u Ts)
  end with
open_rec_dec (k: nat) (u: var) (D: dec): dec :=
  match D with
  | dec_typ L T U => dec_typ L (open_rec_typ k u T)
                            (open_rec_typ k u U)
  | dec_trm m T U => dec_trm m (open_rec_typ k u T)
                            (open_rec_typ k u U)
  end.

Instance TypOpenable : Openable typ := open_rec_typ.

Instance TypsOpenable : Openable typs := open_rec_typs.

Fixpoint fv_typ (T: typ) : vars :=
  match T with
  | typ_top        => \{}
  | typ_bot        => \{}
  | typ_rcd D      => (fv_dec D)
  | typ_and T U    => (fv_typ T) \u (fv_typ U)
  | typ_sel x L    => (fv x)
  | typ_bnd T      => (fv_typ T)
  | typ_all T1 T2  => (fv_typ T1) \u (fv_typ T2)
  | typ_con Ts is' T   => (fv_typs Ts) \u (fv_typ T)
  end with
fv_typs (Ts : typs) : vars :=
  match Ts with
  | typs_nil => \{}
  | typs_cons T Ts => (fv_typ T) \u (fv_typs Ts)
  end with
fv_dec (D: dec) : vars :=
  match D with
  | dec_typ L T U => (fv_typ T) \u (fv_typ U)
  | dec_trm m T U => (fv_typ T) \u (fv_typ U)
  end.

Instance TypFreeVar : FreeVar typ := fv_typ.

Instance DecLabelOf : LabelOf dec :=
  fun D =>
      match D with
      | dec_typ L _ _ => label_typ L
      | dec_trm m _ _ => label_trm m
      end.
