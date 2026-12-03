From Mctt.Core.Syntactic Require Import Syntax.
Require Import LNSurface.
Module L := LNSurface.
Fixpoint show_exp G (e : Syntax.exp) : L.exp :=
  match e with
  | a_typ i => L.typ i | a_nat => L.nat_type | a_zero => L.zero
  | a_succ a => L.succ (show_exp G a)
  | a_natrec a z s n => L.natrec (show_exp (enter G) a) (show_exp G z)
      (show_exp (enter (enter G)) s) (show_exp G n)
  | a_pi a b => L.pi (show_exp G a) (show_exp (enter G) b)
  | a_fn a b => L.fn (show_exp G a) (show_exp (enter G) b)
  | a_app m n => L.app (show_exp G m) (show_exp G n)
  | a_sigma a b => L.sigma (show_exp G a) (show_exp (enter G) b)
  | a_pair m a n b => L.pair (show_exp G m) (show_exp G a) (show_exp G n) (show_exp (enter G) b)
  | a_fst m => L.fst_tm (show_exp G m)
  | a_snd m => L.snd_tm (show_exp G m)
  | a_eq a m n => L.eq_ty (show_exp G a) (show_exp G m) (show_exp G n)
  | a_refl a m => L.refl_tm (show_exp G a) (show_exp G m)
  | a_eqrec a b br m n p => L.eqrec (show_exp G a) (show_exp (enter (enter (enter G))) b)
      (show_exp (enter G) br) (show_exp G m) (show_exp G n) (show_exp G p)
  | a_var i => L.var (variable_at G i)
  | a_sub m s => L.explicit (show_exp (subject_scope G (show_sub G s)) m) (show_sub G s)
  end
with show_sub G (s : Syntax.sub) : L.sub :=
  match s with
  | a_id => L.identity | a_weaken => L.weaken
  | a_extend f n => L.extend (show_sub G f) (show_exp G n)
  | a_compose f g => L.compose (show_sub (subject_scope G (show_sub G g)) f) (show_sub G g)
  end.

From Stdlib Require Import List.
Import ListNotations.
Definition external := Scope 0 [47; 8].
Example weakening_exits_lambda :
  show_exp external (a_fn a_nat (a_sub (a_var 0) a_weaken)) =
  L.fn L.nat_type (L.explicit (L.var (free 47)) L.weaken).
Proof. reflexivity. Qed.
Example lifted_substitution :
  show_exp (enter external) (a_sub (a_app (a_var 0) (a_var 1)) (q a_id)) =
  L.explicit (L.app (L.var (bound 0)) (L.var (free 47)))
    (L.extend (L.compose L.identity L.weaken) (L.var (bound 0))).
Proof. reflexivity. Qed.
Example nested_motive :
  show_exp external (a_eqrec a_nat (a_app (a_var 2) (a_var 3)) (a_var 1) a_zero a_zero a_zero) =
  L.eqrec L.nat_type (L.app (L.var (bound 2)) (L.var (free 47)))
    (L.var (free 47)) L.zero L.zero L.zero.
Proof. reflexivity. Qed.
Example weakens_root :
  show_exp external (a_sub (a_var 0) a_weaken) = L.explicit (L.var (free 8)) L.weaken.
Proof. reflexivity. Qed.

Fixpoint show_nf G (n : Syntax.nf) : L.nf := match n with
| Syntax.nf_typ i => L.nf_typ i
| Syntax.nf_nat  => L.nf_nat 
| Syntax.nf_zero  => L.nf_zero 
| Syntax.nf_succ x => L.nf_succ (show_nf G x)
| Syntax.nf_pi x y => L.nf_pi (show_nf G x) (show_nf (enter G) y)
| Syntax.nf_fn x y => L.nf_fn (show_nf G x) (show_nf (enter G) y)
| Syntax.nf_sigma x y => L.nf_sigma (show_nf G x) (show_nf (enter G) y)
| Syntax.nf_pair m a n b => L.nf_pair (show_nf G m) (show_nf G a) (show_nf G n) (show_nf (enter G) b)
| Syntax.nf_eq a m n => L.nf_eq (show_nf G a) (show_nf G m) (show_nf G n)
| Syntax.nf_refl a m => L.nf_refl (show_nf G a) (show_nf G m)
| Syntax.nf_neut x => L.nf_neut (show_ne G x)
end
with show_ne G (n : Syntax.ne) : L.ne := match n with
| Syntax.ne_natrec a z s m => L.ne_natrec (show_nf (enter G) a) (show_nf G z) (show_nf (enter (enter G)) s) (show_ne G m)
| Syntax.ne_app m n => L.ne_app (show_ne G m) (show_nf G n)
| Syntax.ne_fst m => L.ne_fst (show_ne G m)
| Syntax.ne_snd m => L.ne_snd (show_ne G m)
| Syntax.ne_var i => L.ne_var (variable_at G i)
| Syntax.ne_eqrec a b r m n p => L.ne_eqrec (show_nf G a) (show_nf (enter (enter (enter G))) b) (show_nf (enter G) r) (show_nf G m) (show_nf G n) (show_ne G p)
end.
