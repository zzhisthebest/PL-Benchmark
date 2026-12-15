Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import LibExtra SyntaxClasses.

Require Import Vars Types Terms.

Inductive heap_def : Set :=
  | heap_def_typ  : typ_label -> typ -> heap_def
  | heap_def_trm  : trm_label -> option var -> heap_def.

Notation heap_defs := (list heap_def).

Inductive item : Set :=
  | item_obj : typ -> heap_defs -> item
  | item_lit : lit -> item.

Definition heap_def_of_def (d : def) : heap_def :=
  match d with
  | def_typ A T => heap_def_typ A T
  | def_trm a   => heap_def_trm a None
  end.

Definition heap_defs_of_defs (ds : defs) : heap_defs :=
  List.map heap_def_of_def ds.

Instance HeapDefLabelOf : LabelOf heap_def | 1 :=
  fun hd =>
      match hd with
      | heap_def_typ L _ => label_typ L
      | heap_def_trm m _ => label_trm m
      end.

Fixpoint open_rec_heap_def (k: nat) (u: var) (hd: heap_def)
         {struct hd} : heap_def :=
  match hd with
  | heap_def_typ L T     => heap_def_typ L (open_rec k u T)
  | heap_def_trm m opt_x => heap_def_trm m opt_x
  end.

Instance HeapDefOpenable : Openable heap_def := open_rec_heap_def.
