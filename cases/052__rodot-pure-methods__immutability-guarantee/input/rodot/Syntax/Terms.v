Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import LibExtra SyntaxClasses.

Require Import Vars Labels Types.

Inductive trm : Set :=
  | trm_var  : avar -> trm
  | trm_read  : avar -> fld_label -> trm
  | trm_apply  : avar -> avar -> trm
  | trm_let  : trm -> trm -> trm
  | trm_lit  : lit -> trm -> trm
  | trm_write  : avar -> fld_label -> avar -> trm
  | trm_call: avar -> met_label -> avar -> trm

with lit : Set :=
  | lit_fun : typ -> trm -> lit
  | lit_obj  : typ -> defs -> lit

with def : Set :=
  | def_typ  : typ_label -> typ -> def
  | def_fld  : fld_label -> avar -> def
  | def_met  : met_label -> trm -> def

with defs : Set :=
  | defs_nil : defs
  | defs_cons : defs -> def -> defs.

Fixpoint open_rec_trm (k: nat) (u: var) (t: trm): trm :=
  match t with
  | trm_var a      => trm_var (open_rec k u a)
  | trm_read v m    => trm_read (open_rec k u v) m
  | trm_apply f a    => trm_apply (open_rec k u f) (open_rec k u a)
  | trm_let t1 t2  => trm_let (open_rec_trm k u t1) (open_rec_trm (S k) u t2)
  | trm_lit l t => trm_lit (open_rec_lit k u l) (open_rec_trm (S k) u t)
  | trm_write v m v2 => trm_write (open_rec k u v) m (open_rec k u v2)
  | trm_call v m v2 => trm_call (open_rec k u v) m (open_rec k u v2)
  end with
open_rec_lit (k: nat) (u: var) (l: lit): lit :=
  match l with
  | lit_fun T t => lit_fun (open_rec k u T) (open_rec_trm (S k) u t)
  | lit_obj T ds =>
    lit_obj
      (open_rec (S k) u T)
      (open_rec_defs (S k) u ds)

  end with
open_rec_def (k: nat) (u: var) (d: def): def :=
  match d with
  | def_typ L T => def_typ L (open_rec (S k) u T)
  | def_fld m v => def_fld m (open_rec k u v)
  | def_met m e => def_met m (open_rec_trm (S (S k)) u e)
  end with
open_rec_defs (k: nat) (u: var) (ds: defs): defs :=
  match ds with
  | defs_nil       => defs_nil
  | defs_cons tl d => defs_cons (open_rec_defs k u tl) (open_rec_def k u d)
  end.

Instance TrmOpenable : Openable trm := open_rec_trm.

Instance DefsOpenable : Openable defs := open_rec_defs.

Fixpoint fv_trm (t: trm) : vars :=
  match t with
  | trm_var a         => (fv a)
  | trm_read x m       => (fv x)
  | trm_apply f a       => (fv f) \u (fv a)
  | trm_let t1 t2     => (fv_trm t1) \u (fv_trm t2)
  | trm_lit l t       => (fv_lit l) \u (fv_trm t)
  | trm_write x m y     => (fv x) \u (fv y)
  | trm_call x m y => (fv x) \u (fv y)
  end with
fv_lit (l: lit) : vars :=
  match l with
  | lit_fun T e    => (fv T) \u (fv_trm e)
  | lit_obj T ds => (fv T) \u (fv_defs ds)
  end with
fv_def (d: def) : vars :=
  match d with
  | def_typ _ T     => (fv T)
  | def_fld _ v     => (fv v)
  | def_met _ t     => (fv_trm t)
  end with
fv_defs(ds: defs) : vars :=
  match ds with
  | defs_nil         => \{}
  | defs_cons tl d   => (fv_defs tl) \u (fv_def d)
  end.

Instance TrmFreeVar : FreeVar trm := fv_trm.

Instance DefsFreeVar : FreeVar defs := fv_defs.

Instance DefLabelOf : LabelOf def :=
  fun D =>
      match D with
      | def_typ L _ => label_typ L
      | def_fld m _ => label_fld m
      | def_met m _ => label_met m
      end.
