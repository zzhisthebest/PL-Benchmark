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

Notation heap := (env item).

Notation fv_heap Sigma := ((@dom item Sigma) \u (fv_env Sigma)).
