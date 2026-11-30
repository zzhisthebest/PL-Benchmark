Require Export Coq.Numbers.BinNums Coq.Bool.Bool Poulet4.Utils.Util.ListUtil.

Require Import Coq.micromega.Lia.

Require Import String.

Notation "a '&&&&' b"
  := (if a then if b then true else false else false)
       (at level 60, right associativity).

Notation "a '||||' b"
  := (if a then true else if b then true else false)
       (at level 70, right associativity).

Global Instance StringEqDec : EqDec String.string eq := { equiv_dec := string_dec }.
