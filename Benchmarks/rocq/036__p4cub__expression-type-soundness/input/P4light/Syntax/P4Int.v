Require Import Coq.Numbers.BinNums.

Require Import Coq.Classes.EquivDec.

Require Import Coq.ZArith.BinInt.

Require Import Coq.NArith.BinNat.

Record t (tags_t: Type) :=
  { tags: tags_t;
    value: Z;
    width_signed: option (N * bool); }.

Arguments tags [tags_t] _.

Arguments value [tags_t] _.

Arguments width_signed [tags_t] _.

Module P4IntArithmetic.

End P4IntArithmetic.
