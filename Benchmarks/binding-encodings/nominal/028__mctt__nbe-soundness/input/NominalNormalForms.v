Require Export NominalEvaluation.
From Stdlib Require Import List Arith.

Inductive nf : Set :=
| nf_typ : nat -> nf | nf_nat | nf_zero | nf_succ : nf -> nf
| nf_pi : nf -> name -> nf -> nf | nf_fn : nf -> name -> nf -> nf
| nf_sigma : nf -> name -> nf -> nf
| nf_pair : nf -> nf -> nf -> name -> nf -> nf
| nf_eq : nf -> nf -> nf -> nf | nf_refl : nf -> nf -> nf
| nf_neut : ne -> nf
with ne : Set :=
| ne_var : name -> ne | ne_app : ne -> nf -> ne
| ne_fst : ne -> ne | ne_snd : ne -> ne
| ne_natrec : name -> nf -> nf -> name -> name -> nf -> ne -> ne
| ne_eqrec : nf -> name -> name -> name -> nf -> name -> nf -> nf -> nf -> ne -> ne.

Fixpoint nf_to_exp (w : nf) : exp :=
 match w with
 | nf_typ i => typ i | nf_nat => nat_type | nf_zero => zero | nf_succ n => succ (nf_to_exp n)
 | nf_pi a x b => pi (nf_to_exp a) x (nf_to_exp b)
 | nf_fn a x b => fn (nf_to_exp a) x (nf_to_exp b)
 | nf_sigma a x b => sigma (nf_to_exp a) x (nf_to_exp b)
 | nf_pair m a n x b => pair (nf_to_exp m) (nf_to_exp a) (nf_to_exp n) x (nf_to_exp b)
 | nf_eq a m n => eq_ty (nf_to_exp a) (nf_to_exp m) (nf_to_exp n)
 | nf_refl a m => refl_tm (nf_to_exp a) (nf_to_exp m)
 | nf_neut n => ne_to_exp n
 end
with ne_to_exp (n : ne) : exp :=
 match n with
 | ne_var x => var x | ne_app f a => NominalSurface.app (ne_to_exp f) (nf_to_exp a)
 | ne_fst n => fst_tm (ne_to_exp n) | ne_snd n => snd_tm (ne_to_exp n)
 | ne_natrec x a z p h s n => natrec x (nf_to_exp a) (nf_to_exp z) p h (nf_to_exp s) (ne_to_exp n)
 | ne_eqrec a x y q b u br m n k => eqrec (nf_to_exp a) x y q (nf_to_exp b) u
      (nf_to_exp br) (nf_to_exp m) (nf_to_exp n) (ne_to_exp k)
 end.

(* Quotation chooses the binder name from the OUTPUT scope, never from the
   source closure. Alpha-renamed inputs can therefore yield the very same W. *)
Definition fresh (G : scope) := S (fold_right Nat.max 0 G).
Definition under (G : scope) := cons (fresh G) G.
Definition reflect_at a (G : scope) := d_neut a (d_var (length G)).
