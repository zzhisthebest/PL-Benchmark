Require Import Coq.PArith.BinPos Coq.ZArith.BinInt.

Require Export Poulet4.P4cub.Syntax.P4Field.

Import String.

Module Typ.

Inductive t : Set :=
  | Bool
  | VarBit (max_width: N)
  | Bit    (width : N)
  | Int    (width : positive)
  | Error
  | Array  (size : N) (typ : t)
  | Struct (isheader : bool) (fields : list t)
  | Var    (type_name : nat)                   .

End Typ.

Module Una.

Variant t : Set :=
    | Not
    | BitNot
    | Minus
    | IsValid
    | SetValidity (validity : bool)  .

End Una.

Module Bin.

Variant t : Set :=
  | Plus
  | PlusSat
  | Minus
  | MinusSat
  | Times
  | Shl
  | Shr
  | Le
  | Ge
  | Lt
  | Gt
  | Eq
  | NotEq
  | BitAnd
  | BitXor
  | BitOr
  | PlusPlus
  | And
  | Or        .

End Bin.

Module Lst.

Variant t : Set :=
    | Struct
    | Array  (element_type : Typ.t)
    | Header (b : bool).

End Lst.

Module Exp.

Inductive t : Set :=
  | Bool   (b : bool)
  | VarBit (max_width : N) (width : N) (val : Z)
  | Bit    (width : N) (val : Z)
  | Int    (width : positive) (val : Z)
  | Var    (type : Typ.t) (original_name : string) (x : nat)
  | Slice  (hi lo : positive) (arg : t)
  | Cast   (type : Typ.t) (arg : t)
  | Uop    (result_type : Typ.t) (op : Una.t) (arg : t)
  | Bop    (result_type : Typ.t) (op : Bin.t) (lhs rhs : t)
  | Lists  (flag : Lst.t) (es : list t)
  | Index  (elem_type : Typ.t) (array index : t)
  | Member (result_type : Typ.t) (mem : nat) (arg : t)
  | Error  (err : string)                                    .

End Exp.

Module Lbl.

End Lbl.

Module Pat.

End Pat.

Module Trns.

End Trns.

Module Call.

End Call.

Module Stm.

End Stm.

Module Ctrl.

End Ctrl.

Module Cnstr.

End Cnstr.

Module InstTyp.

End InstTyp.

Module Top.

End Top.
