Set Implicit Arguments.

Require Import Logic List Classes.Morphisms.

Import List Notations.

Require Export Syntax Base AbstractReductionSystems.

Inductive valtype : Type :=
| zero: valtype
| one: valtype
| U: comptype -> valtype
| Sigma: valtype -> valtype -> valtype
| cross: valtype -> valtype -> valtype


with comptype : Type :=
| cone: comptype
| F: valtype -> comptype
| Pi: comptype -> comptype -> comptype
| arrow: valtype -> comptype -> comptype.

Notation "<{ c }>" := (thunk c).

Notation "c !" := (force c) (at level 50).

Notation "$ <- A ; B" := (letin A B) (at level 55).

Notation "⟨ A ; B ⟩" := (pair A B) (at level 52).

Notation "A → B" := (arrow A B) (at level 53).

Notation "A * B" := (cross A B).

Coercion app : comp >-> Funclass.
