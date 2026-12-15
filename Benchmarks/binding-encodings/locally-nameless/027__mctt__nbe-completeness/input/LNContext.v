Require Export LNSurface.
From Stdlib Require Import List Arith.
Import ListNotations.

(* Context types are stored relative to the tail. Named entries are the
   external problem context; lexical extensions form an anonymous prefix. *)
Inductive context :=
| root : list (nat * exp) -> context
| local : context -> exp -> context.

Fixpoint layout G :=
  match G with
  | root entries => Scope 0 (map fst entries)
  | local tail _ => enter (layout tail)
  end.

Definition under_local x :=
  match x with bound i => bound (S i) | free a => free a end.

(* Weakening is an observable object-language constructor, not a
   meta-level renaming: the returned type must contain the Wk nodes. *)
Inductive ctx_lookup : variable -> exp -> context -> Prop :=
| here_local G A :
    ctx_lookup (bound 0) (explicit A weaken) (local G A)
| there_local G A B x :
    ctx_lookup x A G ->
    ctx_lookup (under_local x) (explicit A weaken) (local G B)
| here_root G A a :
    ctx_lookup (free a) (explicit A weaken) (root ((a,A)::G))
| there_root G A B a b :
    a <> b -> ctx_lookup (free a) A (root G) ->
    ctx_lookup (free a) (explicit A weaken) (root ((b,B)::G)).
