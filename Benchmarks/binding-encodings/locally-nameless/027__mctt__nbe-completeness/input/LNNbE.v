Require Export LNReadback.
From Stdlib Require Import List.

Definition ctx := list (nat * exp).
Definition root_scope (G : ctx) := Scope 0 (map fst G).
Definition root_extend (G : ctx) name (r : env) (a : domain) : env :=
  (Scope 0 (name :: map fst G),
   snd (extend_env r (d_neut a (d_var (length G))))).

Inductive initial_env : ctx -> env -> Prop :=
| initial_env_nil : initial_env nil empty_env
| initial_env_cons G r x A a :
    ~ In x (map fst G) -> initial_env G r -> eval_exp A r a ->
    initial_env ((x,A)::G) (root_extend G x r a).

Inductive nbe : ctx -> exp -> exp -> nf -> Prop :=
| nbe_run G r A a M m W :
    initial_env G r -> eval_exp A r a -> eval_exp M r m ->
    read_nf (root_scope G) (d_dom a m) W -> nbe G M A W.
