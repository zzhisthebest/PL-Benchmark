Set Implicit Arguments.

Require Import LibExtra SyntaxClasses.

Require Import Vars Types Context.

Notation renv := (env var) (only parsing).

Notation renv_empty := (empty) (only parsing).

Notation renv_bind e v1 v2 := (e & v1 ~ v2) (only parsing).

Notation renv_binds v1 v2 e := (binds v1 v2 e) (only parsing).
