Require Export NominalSurface.
From Stdlib Require Import List.
Import ListNotations.

(* Types in contexts are relative to the tail. Every crossed declaration
   contributes an object-language weakening, including the declaration found. *)
Inductive ctx_lookup : name -> exp -> list (name * exp) -> Prop :=
| lookup_here x A G : ctx_lookup x (explicit A weaken) ((x,A)::G)
| lookup_there x y A B G : x <> y -> ctx_lookup x A G ->
    ctx_lookup x (explicit A weaken) ((y,B)::G).
