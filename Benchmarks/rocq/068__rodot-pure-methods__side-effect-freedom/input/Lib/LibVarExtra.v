Set Implicit Arguments.

From TLC Require Import LibVar LibLN.

Notation "z '\[' x '->' y ']'" := (If z = x then y else z) (x at level 69, at level 7, left associativity).
