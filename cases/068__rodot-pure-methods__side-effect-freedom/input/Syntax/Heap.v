Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import LibExtra SyntaxClasses.

Require Import Vars Types Terms.

Inductive item : Set :=
  | item_obj: defs -> item
  | item_fun: trm -> item.

Definition fv_item (v: item) : vars :=
  match v with
  | item_obj ds => (fv ds)
  | item_fun t => (fv t)
  end.

Instance ItemFreeVar : FreeVar item := fv_item.

Definition open_rec_item (n: nat) (x: var) (v: item) : item :=
  match v with
  | item_obj ds => item_obj (open_rec n x ds)
  | item_fun t => item_fun (open_rec (S n) x t)
  end.

Instance ItemOpenable : Openable item := open_rec_item.

Notation heap := (env item).

Notation fv_heap Sigma := ((@dom item Sigma) \u (fv_env Sigma)).

Notation subheap_unchanged S1 S2 :=
  (forall y itm, binds y itm S1 -> binds y itm S2) (only parsing).
