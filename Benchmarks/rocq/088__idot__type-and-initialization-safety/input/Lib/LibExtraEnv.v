Set Implicit Arguments.

From TLC Require Import LibEnv LibTactics.

Notation "xs ~** vs" := (singles (List.rev xs) (List.rev vs))
  (at level 27, left associativity) : env_scope.
