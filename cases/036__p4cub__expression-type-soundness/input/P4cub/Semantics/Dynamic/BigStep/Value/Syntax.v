From Coq Require Import Bool.Bool ZArith.BinInt.

Require Export Poulet4.P4cub.Syntax.AST.

Import String.

Module Val.

Inductive t : Set :=
  | Bool   (b : bool)
  | Bit    (width : N) (n : Z)
  | Int    (width : positive) (n : Z)
  | VarBit (max_width width : N) (n : Z)
  | Lists  (ls : Lst.t) (fields : list t)
  | Error  (err : string).

End Val.

Module Lval.

End  Lval.

Declare Scope val_scope.

Delimit Scope val_scope with val.

Notation "w 'VW' n" := (Val.Bit w n) (at level 0) : val_scope.

Notation "w 'VS' n" := (Val.Int w n) (at level 0) : val_scope.

Declare Scope lval_scope.

Delimit Scope lval_scope with lval.
