From Stdlib Require Import List Arith.
Import ListNotations.

Definition name := nat.
Definition scope := list name.

(* Arguments are written in object-language order. Binder names scope
   over the following body only, never over a domain, scrutinee or base. *)
Inductive exp : Set :=
| typ (level : nat) | nat_type | zero | succ (e : exp)
| natrec (x : name) (motive base : exp) (pred ih : name) (step arg : exp)
| pi (dom : exp) (x : name) (cod : exp)
| fn (dom : exp) (x : name) (body : exp) | app (f a : exp)
| sigma (dom : exp) (x : name) (cod : exp)
| pair (fst_val fst_ty snd_val : exp) (x : name) (snd_ty : exp)
| fst_tm (e : exp) | snd_tm (e : exp)
| eq_ty (ty left right : exp) | refl_tm (ty a : exp)
| eqrec (ty : exp) (left_name right_name equality_name : name) (motive : exp)
        (refl_name : name) (branch left right arg : exp)
| var (x : name) | explicit (e : exp) (s : sub)
with sub : Set :=
| identity | weaken | compose (f g : sub) | extend (f : sub) (x : name) (e : exp).

(* In M[f ∘ g], g acts first on the environment, then f. Extending
   f introduces x for M, but the image e is in the original scope. *)
Fixpoint subject_scope (G : scope) (s : sub) : scope :=
  match s with
  | identity => G | weaken => tl G
  | compose f g => subject_scope (subject_scope G g) f
  | extend f x _ => x :: subject_scope G f
  end.
Fixpoint lookup_name {A : Type} (x : name) (env : list (name * A)) : option A :=
  match env with
  | [] => None
  | (y, a) :: rest => if Nat.eqb x y then Some a else lookup_name x rest
  end.

(* Raw syntax is unrestricted. This predicate describes lexical scope;
   it neither evaluates explicit substitutions nor decides typing. *)
Fixpoint scoped (G : scope) (e : exp) : Prop :=
  match e with
  | typ _ | nat_type | zero => True
  | succ a | fst_tm a | snd_tm a => scoped G a
  | var x => In x G
  | fn a x b | pi a x b | sigma a x b => scoped G a /\ scoped (x::G) b
  | app a b | refl_tm a b => scoped G a /\ scoped G b
  | eq_ty a l r => scoped G a /\ scoped G l /\ scoped G r
  | pair a A b x B => scoped G a /\ scoped G A /\ scoped G b /\ scoped (x::G) B
  | natrec x A z p h s a => scoped (x::G) A /\ scoped G z /\
      scoped (h::p::G) s /\ scoped G a
  | eqrec A l r q B b br u v a => scoped G A /\ scoped (q::r::l::G) B /\
      scoped (b::G) br /\ scoped G u /\ scoped G v /\ scoped G a
  | explicit a s => scoped_sub G s /\ scoped (subject_scope G s) a
  end
with scoped_sub (G : scope) (s : sub) : Prop :=
  match s with
  | identity => True | weaken => G <> []
  | compose f g => scoped_sub G g /\ scoped_sub (subject_scope G g) f
  | extend f _ a => scoped_sub G f /\ scoped G a
  end.
