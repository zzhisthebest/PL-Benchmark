Require Export Definitions.Syntax.

Inductive env := Empty | Cons (t : type) (g : env).
Fixpoint depth g := match g with Empty => 0 | Cons _ tail => S (depth tail) end.
Inductive fjenv := FEmpty | FCons (t : fjtype) (g : fjenv).

Fixpoint erase_env g :=
  match g with Empty => FEmpty | Cons t gs => FCons (erase t) (erase_env gs) end.

(* An entry stores its type relative to the tail of the context. *)
Definition weaken_type t := tinst (fun i => Var (S i)) t.
Fixpoint lookup_type i g : option type :=
  match g with
  | Empty => None
  | Cons t gs => option_map weaken_type
      (match i with 0 => Some t | S j => lookup_type j gs end)
  end.

Fixpoint lookup_fj i g : option fjtype :=
  match g with
  | FEmpty => None
  | FCons t gs => match i with 0 => Some t | S j => lookup_fj j gs end
  end.
