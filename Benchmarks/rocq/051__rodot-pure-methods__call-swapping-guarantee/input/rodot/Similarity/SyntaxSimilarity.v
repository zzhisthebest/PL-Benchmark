Set Implicit Arguments.

Require Import Coq.Init.Datatypes.

Require Import LibExtra DotTactics.

Require Import Coq.Program.Equality.

Require Import AbstractSyntax Similarity.

Require Import HeapUpdate Deref.

Instance similar_var: Similar var := similar_by_subst.
Instance similar_trm: Similar trm := (@similar_by_subst trm _ _).
Instance similar_item: Similar item := (@similar_by_subst item _ _).
Instance similar_stack: Similar stack := (@similar_by_subst stack _ _).
Instance similar_heap: Similar heap := similar_env.
Instance similar_renv: Similar renv := similar_env.
