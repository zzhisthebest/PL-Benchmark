Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Export Coq.Program.Basics.

From TLC Require Export LibVar LibLN LibEnv.

Require Export LibNatExtra LibVarExtra LibListExtra LibListReorder.

Open Scope program_scope.

Module Nat := PeanoNat.Nat.

Notation "xs ~** vs" := (singles (List.rev xs) (List.rev vs))
  (at level 27, left associativity) : env_scope.
