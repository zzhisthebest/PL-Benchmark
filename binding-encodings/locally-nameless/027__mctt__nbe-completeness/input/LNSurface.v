From Stdlib Require Import List Arith.
Import ListNotations.

Inductive variable := bound (index : nat) | free (name : nat).
Record scope := Scope { locals : nat; roots : list nat }.
Definition enter G := Scope (S (locals G)) (roots G).
Definition drop G :=
  match locals G with
  | S d => Scope d (roots G)
  | 0 => Scope 0 (tl (roots G))
  end.

(* A dangling index remains dangling; it is not interpreted as a free name. *)
Definition variable_at G i :=
  if i <? locals G then bound i else
  match nth_error (roots G) (i - locals G) with
  | Some x => free x
  | None => bound i
  end.

Inductive exp :=
| typ (i : nat) | nat_type | zero | succ (e : exp)
| natrec (motive base step arg : exp)
| pi (dom cod : exp) | fn (dom body : exp) | app (f a : exp)
| sigma (dom cod : exp) | pair (fst_val fst_ty snd_val snd_ty : exp)
| fst_tm (e : exp) | snd_tm (e : exp)
| eq_ty (ty left right : exp) | refl_tm (ty a : exp)
| eqrec (ty motive branch left right arg : exp)
| var (v : variable) | explicit (e : exp) (s : sub)
with sub :=
| identity | weaken | compose (s u : sub) | extend (s : sub) (e : exp)
| extend_free (name : nat) (s : sub) (e : exp).

Definition enter_free x G := Scope 0 (x :: roots G).

(* Which variable slots does the subject of M[s] see? This is not
   substitution execution: all explicit substitution nodes stay in the tree. *)
Fixpoint subject_scope G s :=
  match s with
  | identity => G
  | weaken => drop G
  | compose f g => subject_scope (subject_scope G g) f
  | extend f _ => enter (subject_scope G f)
  | extend_free x f _ => enter_free x (subject_scope G f)
  end.

Inductive nf : Set :=
| nf_typ : nat -> nf
| nf_nat : nf
| nf_zero : nf
| nf_succ : nf -> nf
| nf_pi : nf -> nf -> nf
| nf_fn : nf -> nf -> nf
| nf_sigma : nf -> nf -> nf
| nf_pair : nf -> nf -> nf -> nf -> nf
| nf_eq : nf -> nf -> nf -> nf
| nf_refl : nf -> nf -> nf
| nf_neut : ne -> nf
with ne : Set :=
| ne_natrec : nf -> nf -> nf -> ne -> ne
| ne_app : ne -> nf -> ne
| ne_fst : ne -> ne
| ne_snd : ne -> ne
| ne_var : variable -> ne
| ne_eqrec : nf -> nf -> nf -> nf -> nf -> ne -> ne
.
