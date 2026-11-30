Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import LibExtra SyntaxClasses.

Require Import Vars Types.

Inductive def : Set :=
  | def_typ  : typ_label -> typ -> def
  | def_trm  : trm_label -> def.

Notation defs := (list def).

Inductive trm : Set :=
  | trm_var  : avar -> trm
  | trm_sel  : avar -> trm_label -> trm
  | trm_app  : avar -> avar -> trm
  | trm_let  : typ -> trm -> trm -> trm
  | trm_lit  : typ -> lit -> trm -> trm
  | trm_asn  : avar -> trm_label -> avar -> trm
  | trm_new  : avar -> list avar -> trm
with lit : Set :=
  | lit_fun : typ -> trm -> lit
  | lit_con  : typs -> inits -> typ -> defs -> trm -> lit.

Definition open_rec_def (k: nat) (u: var) (d: def) : def :=
  match d with
  | def_typ L T => def_typ L (open_rec k u T)
  | def_trm m   => def_trm m
  end.

Instance DefOpenable : Openable def := open_rec_def.

Fixpoint open_rec_trm (k: nat) (u: var) (t: trm): trm :=
  match t with
  | trm_var a      => trm_var (open_rec k u a)
  | trm_sel v m    => trm_sel (open_rec k u v) m
  | trm_app f a    => trm_app (open_rec k u f) (open_rec k u a)
  | trm_let T t1 t2 =>
    trm_let (open_rec k u T) (open_rec_trm k u t1) (open_rec_trm (S k) u t2)
  | trm_lit T l t =>
    trm_lit (open_rec k u T) (open_rec_lit k u l) (open_rec_trm (S k) u t)
  | trm_asn v m v2 => trm_asn (open_rec k u v) m (open_rec k u v2)
  | trm_new a avs  => trm_new (open_rec k u a) (open_rec k u avs)
  end with
open_rec_lit (k: nat) (u: var) (l: lit): lit :=
  match l with
  | lit_fun T t => lit_fun (open_rec k u T) (open_rec_trm (S k) u t)
  | lit_con Ts is' T ds t =>
    lit_con
      (open_rec k u Ts)
      is'
      (open_rec (S (length_s Ts) + k) u T)
      (open_rec (S (length_s Ts) + k) u ds)
      (open_rec_trm (S (length_s Ts) + k) u t)

  end.

Instance TrmOpenable : Openable trm := open_rec_trm.

Definition fv_def (d: def) : vars :=
  match d with
  | def_typ _ T     => (fv T)
  | def_trm _       => \{}
  end.

Instance DefFreeVar : FreeVar def := fv_def.

Instance DefLabelOf : LabelOf def :=
  fun D =>
      match D with
      | def_typ L _ => label_typ L
      | def_trm m   => label_trm m
      end.
