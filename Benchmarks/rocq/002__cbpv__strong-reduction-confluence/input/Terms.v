Set Implicit Arguments.

Require Import Logic List Classes.Morphisms.

Import List Notations.

Require Export Syntax Base AbstractReductionSystems.

Notation "<{ c }>" := (thunk c).

Notation "c !" := (force c) (at level 50).

Notation "$ <- A ; B" := (letin A B) (at level 55).

Notation "⟨ A ; B ⟩" := (pair A B) (at level 52).

Coercion app : comp >-> Funclass.
