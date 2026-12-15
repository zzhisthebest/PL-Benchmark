From Coq Require Import List String.

From Mctt.Core Require Import Base.

Module Cst.

End Cst.

From Stdlib Require Import Arith Lia.

Inductive shape_exp (exp sub nf ne : Set) (term_scope normal_scope : nat -> Set) : Set :=
| shape_a_typ : nat -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_nat : shape_exp exp sub nf ne term_scope normal_scope
| shape_a_zero : shape_exp exp sub nf ne term_scope normal_scope
| shape_a_succ : exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_natrec : (term_scope 1) -> exp -> (term_scope 2) -> exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_pi : exp -> (term_scope 1) -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_fn : exp -> (term_scope 1) -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_app : exp -> exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_sigma : exp -> (term_scope 1) -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_pair : exp -> exp -> exp -> (term_scope 1) -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_fst : exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_snd : exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_eq : exp -> exp -> exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_refl : exp -> exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_eqrec : exp -> (term_scope 3) -> (term_scope 1) -> exp -> exp -> exp -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_var : nat -> shape_exp exp sub nf ne term_scope normal_scope
| shape_a_sub : exp -> sub -> shape_exp exp sub nf ne term_scope normal_scope
.
Arguments shape_a_typ {exp sub nf ne term_scope normal_scope} _.
Arguments shape_a_nat {exp sub nf ne term_scope normal_scope} .
Arguments shape_a_zero {exp sub nf ne term_scope normal_scope} .
Arguments shape_a_succ {exp sub nf ne term_scope normal_scope} _.
Arguments shape_a_natrec {exp sub nf ne term_scope normal_scope} _ _ _ _.
Arguments shape_a_pi {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_a_fn {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_a_app {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_a_sigma {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_a_pair {exp sub nf ne term_scope normal_scope} _ _ _ _.
Arguments shape_a_fst {exp sub nf ne term_scope normal_scope} _.
Arguments shape_a_snd {exp sub nf ne term_scope normal_scope} _.
Arguments shape_a_eq {exp sub nf ne term_scope normal_scope} _ _ _.
Arguments shape_a_refl {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_a_eqrec {exp sub nf ne term_scope normal_scope} _ _ _ _ _ _.
Arguments shape_a_var {exp sub nf ne term_scope normal_scope} _.
Arguments shape_a_sub {exp sub nf ne term_scope normal_scope} _ _.

Inductive shape_sub (exp sub nf ne : Set) (term_scope normal_scope : nat -> Set) : Set :=
| shape_a_id : shape_sub exp sub nf ne term_scope normal_scope
| shape_a_weaken : shape_sub exp sub nf ne term_scope normal_scope
| shape_a_compose : sub -> sub -> shape_sub exp sub nf ne term_scope normal_scope
| shape_a_extend : sub -> exp -> shape_sub exp sub nf ne term_scope normal_scope
.
Arguments shape_a_id {exp sub nf ne term_scope normal_scope} .
Arguments shape_a_weaken {exp sub nf ne term_scope normal_scope} .
Arguments shape_a_compose {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_a_extend {exp sub nf ne term_scope normal_scope} _ _.

Inductive shape_nf (exp sub nf ne : Set) (term_scope normal_scope : nat -> Set) : Set :=
| shape_nf_typ : nat -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_nat : shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_zero : shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_succ : nf -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_pi : nf -> (normal_scope 1) -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_fn : nf -> (normal_scope 1) -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_sigma : nf -> (normal_scope 1) -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_pair : nf -> nf -> nf -> (normal_scope 1) -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_eq : nf -> nf -> nf -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_refl : nf -> nf -> shape_nf exp sub nf ne term_scope normal_scope
| shape_nf_neut : ne -> shape_nf exp sub nf ne term_scope normal_scope
.
Arguments shape_nf_typ {exp sub nf ne term_scope normal_scope} _.
Arguments shape_nf_nat {exp sub nf ne term_scope normal_scope} .
Arguments shape_nf_zero {exp sub nf ne term_scope normal_scope} .
Arguments shape_nf_succ {exp sub nf ne term_scope normal_scope} _.
Arguments shape_nf_pi {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_nf_fn {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_nf_sigma {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_nf_pair {exp sub nf ne term_scope normal_scope} _ _ _ _.
Arguments shape_nf_eq {exp sub nf ne term_scope normal_scope} _ _ _.
Arguments shape_nf_refl {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_nf_neut {exp sub nf ne term_scope normal_scope} _.

Inductive shape_ne (exp sub nf ne : Set) (term_scope normal_scope : nat -> Set) : Set :=
| shape_ne_natrec : (normal_scope 1) -> nf -> (normal_scope 2) -> ne -> shape_ne exp sub nf ne term_scope normal_scope
| shape_ne_app : ne -> nf -> shape_ne exp sub nf ne term_scope normal_scope
| shape_ne_fst : ne -> shape_ne exp sub nf ne term_scope normal_scope
| shape_ne_snd : ne -> shape_ne exp sub nf ne term_scope normal_scope
| shape_ne_var : nat -> shape_ne exp sub nf ne term_scope normal_scope
| shape_ne_eqrec : nf -> (normal_scope 3) -> (normal_scope 1) -> nf -> nf -> ne -> shape_ne exp sub nf ne term_scope normal_scope
.
Arguments shape_ne_natrec {exp sub nf ne term_scope normal_scope} _ _ _ _.
Arguments shape_ne_app {exp sub nf ne term_scope normal_scope} _ _.
Arguments shape_ne_fst {exp sub nf ne term_scope normal_scope} _.
Arguments shape_ne_snd {exp sub nf ne term_scope normal_scope} _.
Arguments shape_ne_var {exp sub nf ne term_scope normal_scope} _.
Arguments shape_ne_eqrec {exp sub nf ne term_scope normal_scope} _ _ _ _ _ _.

Module Type BindingInterface.
Parameter exp sub nf ne : Set.
Parameter term_scope normal_scope : nat -> Set.

Parameter scope_term : forall k, exp -> term_scope k.
Parameter inspect_term : forall {k}, term_scope k -> exp.
Parameter bind_term : forall k, ((nat -> exp) -> (nat -> exp) -> exp) -> term_scope k.
Parameter run_term : forall {k}, term_scope k -> (nat -> exp) -> (nat -> exp) -> exp.
Parameter term_body : forall k : nat, ((nat -> exp) -> (nat -> exp) -> exp) -> Prop.
Parameter lift_term : nat -> exp -> exp.

Parameter inspect_scope_term : forall k t, inspect_term (scope_term k t) = t.
Parameter scope_inspect_term : forall k (b:term_scope k), scope_term k (inspect_term b) = b.
Parameter bind_run_term : forall k (b:term_scope k), bind_term k (run_term b) = b.
Parameter run_bind_term : forall k f, term_body k f -> forall outer formals,
     run_term (bind_term k f) outer formals = f outer formals.
Parameter scope_normal : forall k, nf -> normal_scope k.
Parameter inspect_normal : forall {k}, normal_scope k -> nf.
Parameter bind_normal : forall k, ((nat -> ne) -> (nat -> ne) -> nf) -> normal_scope k.
Parameter run_normal : forall {k}, normal_scope k -> (nat -> ne) -> (nat -> ne) -> nf.
Parameter normal_body : forall k : nat, ((nat -> ne) -> (nat -> ne) -> nf) -> Prop.
Parameter lift_neutral : nat -> ne -> ne.

Parameter inspect_scope_normal : forall k t, inspect_normal (scope_normal k t) = t.
Parameter scope_inspect_normal : forall k (b:normal_scope k), scope_normal k (inspect_normal b) = b.
Parameter bind_run_normal : forall k (b:normal_scope k), bind_normal k (run_normal b) = b.
Parameter run_bind_normal : forall k f, normal_body k f -> forall outer formals,
     run_normal (bind_normal k f) outer formals = f outer formals.
Parameter a_typ : nat -> exp.
Parameter a_nat : exp.
Parameter a_zero : exp.
Parameter a_succ : exp -> exp.
Parameter a_natrec : (term_scope 1) -> exp -> (term_scope 2) -> exp -> exp.
Parameter a_pi : exp -> (term_scope 1) -> exp.
Parameter a_fn : exp -> (term_scope 1) -> exp.
Parameter a_app : exp -> exp -> exp.
Parameter a_sigma : exp -> (term_scope 1) -> exp.
Parameter a_pair : exp -> exp -> exp -> (term_scope 1) -> exp.
Parameter a_fst : exp -> exp.
Parameter a_snd : exp -> exp.
Parameter a_eq : exp -> exp -> exp -> exp.
Parameter a_refl : exp -> exp -> exp.
Parameter a_eqrec : exp -> (term_scope 3) -> (term_scope 1) -> exp -> exp -> exp -> exp.
Parameter a_var : nat -> exp.
Parameter a_sub : exp -> sub -> exp.
Parameter view_exp : exp -> shape_exp exp sub nf ne term_scope normal_scope.
Parameter make_exp : shape_exp exp sub nf ne term_scope normal_scope -> exp.
Parameter view_a_typ : forall x0, view_exp (a_typ x0) = shape_a_typ x0.
Parameter view_a_nat : view_exp (a_nat ) = shape_a_nat .
Parameter view_a_zero : view_exp (a_zero ) = shape_a_zero .
Parameter view_a_succ : forall x0, view_exp (a_succ x0) = shape_a_succ x0.
Parameter view_a_natrec : forall x0 x1 x2 x3, view_exp (a_natrec x0 x1 x2 x3) = shape_a_natrec x0 x1 x2 x3.
Parameter view_a_pi : forall x0 x1, view_exp (a_pi x0 x1) = shape_a_pi x0 x1.
Parameter view_a_fn : forall x0 x1, view_exp (a_fn x0 x1) = shape_a_fn x0 x1.
Parameter view_a_app : forall x0 x1, view_exp (a_app x0 x1) = shape_a_app x0 x1.
Parameter view_a_sigma : forall x0 x1, view_exp (a_sigma x0 x1) = shape_a_sigma x0 x1.
Parameter view_a_pair : forall x0 x1 x2 x3, view_exp (a_pair x0 x1 x2 x3) = shape_a_pair x0 x1 x2 x3.
Parameter view_a_fst : forall x0, view_exp (a_fst x0) = shape_a_fst x0.
Parameter view_a_snd : forall x0, view_exp (a_snd x0) = shape_a_snd x0.
Parameter view_a_eq : forall x0 x1 x2, view_exp (a_eq x0 x1 x2) = shape_a_eq x0 x1 x2.
Parameter view_a_refl : forall x0 x1, view_exp (a_refl x0 x1) = shape_a_refl x0 x1.
Parameter view_a_eqrec : forall x0 x1 x2 x3 x4 x5, view_exp (a_eqrec x0 x1 x2 x3 x4 x5) = shape_a_eqrec x0 x1 x2 x3 x4 x5.
Parameter view_a_var : forall x0, view_exp (a_var x0) = shape_a_var x0.
Parameter view_a_sub : forall x0 x1, view_exp (a_sub x0 x1) = shape_a_sub x0 x1.
Parameter make_view_exp : forall t, make_exp (view_exp t) = t.
Parameter view_make_exp : forall t, view_exp (make_exp t) = t.

Parameter a_id : sub.
Parameter a_weaken : sub.
Parameter a_compose : sub -> sub -> sub.
Parameter a_extend : sub -> exp -> sub.
Parameter view_sub : sub -> shape_sub exp sub nf ne term_scope normal_scope.
Parameter make_sub : shape_sub exp sub nf ne term_scope normal_scope -> sub.
Parameter view_a_id : view_sub (a_id ) = shape_a_id .
Parameter view_a_weaken : view_sub (a_weaken ) = shape_a_weaken .
Parameter view_a_compose : forall x0 x1, view_sub (a_compose x0 x1) = shape_a_compose x0 x1.
Parameter view_a_extend : forall x0 x1, view_sub (a_extend x0 x1) = shape_a_extend x0 x1.
Parameter make_view_sub : forall t, make_sub (view_sub t) = t.
Parameter view_make_sub : forall t, view_sub (make_sub t) = t.

Parameter nf_typ : nat -> nf.
Parameter nf_nat : nf.
Parameter nf_zero : nf.
Parameter nf_succ : nf -> nf.
Parameter nf_pi : nf -> (normal_scope 1) -> nf.
Parameter nf_fn : nf -> (normal_scope 1) -> nf.
Parameter nf_sigma : nf -> (normal_scope 1) -> nf.
Parameter nf_pair : nf -> nf -> nf -> (normal_scope 1) -> nf.
Parameter nf_eq : nf -> nf -> nf -> nf.
Parameter nf_refl : nf -> nf -> nf.
Parameter nf_neut : ne -> nf.
Parameter view_nf : nf -> shape_nf exp sub nf ne term_scope normal_scope.
Parameter make_nf : shape_nf exp sub nf ne term_scope normal_scope -> nf.
Parameter view_nf_typ : forall x0, view_nf (nf_typ x0) = shape_nf_typ x0.
Parameter view_nf_nat : view_nf (nf_nat ) = shape_nf_nat .
Parameter view_nf_zero : view_nf (nf_zero ) = shape_nf_zero .
Parameter view_nf_succ : forall x0, view_nf (nf_succ x0) = shape_nf_succ x0.
Parameter view_nf_pi : forall x0 x1, view_nf (nf_pi x0 x1) = shape_nf_pi x0 x1.
Parameter view_nf_fn : forall x0 x1, view_nf (nf_fn x0 x1) = shape_nf_fn x0 x1.
Parameter view_nf_sigma : forall x0 x1, view_nf (nf_sigma x0 x1) = shape_nf_sigma x0 x1.
Parameter view_nf_pair : forall x0 x1 x2 x3, view_nf (nf_pair x0 x1 x2 x3) = shape_nf_pair x0 x1 x2 x3.
Parameter view_nf_eq : forall x0 x1 x2, view_nf (nf_eq x0 x1 x2) = shape_nf_eq x0 x1 x2.
Parameter view_nf_refl : forall x0 x1, view_nf (nf_refl x0 x1) = shape_nf_refl x0 x1.
Parameter view_nf_neut : forall x0, view_nf (nf_neut x0) = shape_nf_neut x0.
Parameter make_view_nf : forall t, make_nf (view_nf t) = t.
Parameter view_make_nf : forall t, view_nf (make_nf t) = t.

Parameter ne_natrec : (normal_scope 1) -> nf -> (normal_scope 2) -> ne -> ne.
Parameter ne_app : ne -> nf -> ne.
Parameter ne_fst : ne -> ne.
Parameter ne_snd : ne -> ne.
Parameter ne_var : nat -> ne.
Parameter ne_eqrec : nf -> (normal_scope 3) -> (normal_scope 1) -> nf -> nf -> ne -> ne.
Parameter view_ne : ne -> shape_ne exp sub nf ne term_scope normal_scope.
Parameter make_ne : shape_ne exp sub nf ne term_scope normal_scope -> ne.
Parameter view_ne_natrec : forall x0 x1 x2 x3, view_ne (ne_natrec x0 x1 x2 x3) = shape_ne_natrec x0 x1 x2 x3.
Parameter view_ne_app : forall x0 x1, view_ne (ne_app x0 x1) = shape_ne_app x0 x1.
Parameter view_ne_fst : forall x0, view_ne (ne_fst x0) = shape_ne_fst x0.
Parameter view_ne_snd : forall x0, view_ne (ne_snd x0) = shape_ne_snd x0.
Parameter view_ne_var : forall x0, view_ne (ne_var x0) = shape_ne_var x0.
Parameter view_ne_eqrec : forall x0 x1 x2 x3 x4 x5, view_ne (ne_eqrec x0 x1 x2 x3 x4 x5) = shape_ne_eqrec x0 x1 x2 x3 x4 x5.
Parameter make_view_ne : forall t, make_ne (view_ne t) = t.
Parameter view_make_ne : forall t, view_ne (make_ne t) = t.

Parameter nf_to_exp : nf -> exp.
Parameter ne_to_exp : ne -> exp.
Parameter map_term : (nat -> nat -> exp) -> nat -> exp -> exp.
Parameter map_normal : (nat -> nat -> ne) -> nat -> nf -> nf.
Parameter map_sub : (nat -> nat -> exp) -> nat -> sub -> sub.
Parameter map_neutral : (nat -> nat -> ne) -> nat -> ne -> ne.
Parameter map_a_typ : forall f d x0, map_term f d (a_typ x0) = a_typ x0.
Parameter map_a_nat : forall f d, map_term f d (a_nat) = a_nat.
Parameter map_a_zero : forall f d, map_term f d (a_zero) = a_zero.
Parameter map_a_succ : forall f d x0, map_term f d (a_succ x0) = a_succ (map_term f d x0).
Parameter map_a_natrec : forall f d x0 x1 x2 x3, map_term f d (a_natrec x0 x1 x2 x3) = a_natrec (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x0))) (map_term f d x1) (scope_term 2 (map_term f (2 + d) (@inspect_term 2 x2))) (map_term f d x3).
Parameter map_a_pi : forall f d x0 x1, map_term f d (a_pi x0 x1) = a_pi (map_term f d x0) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x1))).
Parameter map_a_fn : forall f d x0 x1, map_term f d (a_fn x0 x1) = a_fn (map_term f d x0) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x1))).
Parameter map_a_app : forall f d x0 x1, map_term f d (a_app x0 x1) = a_app (map_term f d x0) (map_term f d x1).
Parameter map_a_sigma : forall f d x0 x1, map_term f d (a_sigma x0 x1) = a_sigma (map_term f d x0) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x1))).
Parameter map_a_pair : forall f d x0 x1 x2 x3, map_term f d (a_pair x0 x1 x2 x3) = a_pair (map_term f d x0) (map_term f d x1) (map_term f d x2) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x3))).
Parameter map_a_fst : forall f d x0, map_term f d (a_fst x0) = a_fst (map_term f d x0).
Parameter map_a_snd : forall f d x0, map_term f d (a_snd x0) = a_snd (map_term f d x0).
Parameter map_a_eq : forall f d x0 x1 x2, map_term f d (a_eq x0 x1 x2) = a_eq (map_term f d x0) (map_term f d x1) (map_term f d x2).
Parameter map_a_refl : forall f d x0 x1, map_term f d (a_refl x0 x1) = a_refl (map_term f d x0) (map_term f d x1).
Parameter map_a_eqrec : forall f d x0 x1 x2 x3 x4 x5, map_term f d (a_eqrec x0 x1 x2 x3 x4 x5) = a_eqrec (map_term f d x0) (scope_term 3 (map_term f (3 + d) (@inspect_term 3 x1))) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x2))) (map_term f d x3) (map_term f d x4) (map_term f d x5).
Parameter map_a_var : forall f d x0, map_term f d (a_var x0) = f d x0.
Parameter map_a_sub : forall f d x0 x1, map_term f d (a_sub x0 x1) = a_sub x0 (map_sub f d x1).
Parameter map_nf_typ : forall f d x0, map_normal f d (nf_typ x0) = nf_typ x0.
Parameter map_nf_nat : forall f d, map_normal f d (nf_nat) = nf_nat.
Parameter map_nf_zero : forall f d, map_normal f d (nf_zero) = nf_zero.
Parameter map_nf_succ : forall f d x0, map_normal f d (nf_succ x0) = nf_succ (map_normal f d x0).
Parameter map_nf_pi : forall f d x0 x1, map_normal f d (nf_pi x0 x1) = nf_pi (map_normal f d x0) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x1))).
Parameter map_nf_fn : forall f d x0 x1, map_normal f d (nf_fn x0 x1) = nf_fn (map_normal f d x0) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x1))).
Parameter map_nf_sigma : forall f d x0 x1, map_normal f d (nf_sigma x0 x1) = nf_sigma (map_normal f d x0) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x1))).
Parameter map_nf_pair : forall f d x0 x1 x2 x3, map_normal f d (nf_pair x0 x1 x2 x3) = nf_pair (map_normal f d x0) (map_normal f d x1) (map_normal f d x2) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x3))).
Parameter map_nf_eq : forall f d x0 x1 x2, map_normal f d (nf_eq x0 x1 x2) = nf_eq (map_normal f d x0) (map_normal f d x1) (map_normal f d x2).
Parameter map_nf_refl : forall f d x0 x1, map_normal f d (nf_refl x0 x1) = nf_refl (map_normal f d x0) (map_normal f d x1).
Parameter map_nf_neut : forall f d x0, map_normal f d (nf_neut x0) = nf_neut (map_neutral f d x0).
Parameter map_a_id : forall f d, map_sub f d (a_id) = a_id.
Parameter map_a_weaken : forall f d, map_sub f d (a_weaken) = a_weaken.
Parameter map_a_compose : forall f d x0 x1, map_sub f d (a_compose x0 x1) = a_compose (map_sub f d x0) (map_sub f d x1).
Parameter map_a_extend : forall f d x0 x1, map_sub f d (a_extend x0 x1) = a_extend (map_sub f d x0) (map_term f d x1).
Parameter map_ne_natrec : forall f d x0 x1 x2 x3, map_neutral f d (ne_natrec x0 x1 x2 x3) = ne_natrec (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x0))) (map_normal f d x1) (scope_normal 2 (map_normal f (2 + d) (@inspect_normal 2 x2))) (map_neutral f d x3).
Parameter map_ne_app : forall f d x0 x1, map_neutral f d (ne_app x0 x1) = ne_app (map_neutral f d x0) (map_normal f d x1).
Parameter map_ne_fst : forall f d x0, map_neutral f d (ne_fst x0) = ne_fst (map_neutral f d x0).
Parameter map_ne_snd : forall f d x0, map_neutral f d (ne_snd x0) = ne_snd (map_neutral f d x0).
Parameter map_ne_var : forall f d x0, map_neutral f d (ne_var x0) = f d x0.
Parameter map_ne_eqrec : forall f d x0 x1 x2 x3 x4 x5, map_neutral f d (ne_eqrec x0 x1 x2 x3 x4 x5) = ne_eqrec (map_normal f d x0) (scope_normal 3 (map_normal f (3 + d) (@inspect_normal 3 x1))) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x2))) (map_normal f d x3) (map_normal f d x4) (map_neutral f d x5).
(* Opening uses meta-level application. The explicit substitutions a_sub
   are syntax and are never contracted by these operations. *)
Definition term_slot (rho:nat -> exp) d i :=
  if i <? d then a_var i else lift_term d (rho (i-d)).
Definition neutral_slot (rho:nat -> ne) d i :=
  if i <? d then ne_var i else lift_neutral d (rho (i-d)).
Definition term_arguments k (outer formals:nat -> exp) i :=
  if i <? k then formals i else outer (i-k).
Definition neutral_arguments k (outer formals:nat -> ne) i :=
  if i <? k then formals i else outer (i-k).
Parameter run_term_map : forall k (b:term_scope k) outer formals, @run_term k b outer formals = map_term (term_slot (term_arguments k outer formals)) 0 (@inspect_term k b).
Parameter run_normal_map : forall k (b:normal_scope k) outer formals, @run_normal k b outer formals = map_normal (neutral_slot (neutral_arguments k outer formals)) 0 (@inspect_normal k b).
Parameter lift_term_map : forall k t, lift_term k t = map_term (fun d i => a_var (if i <? d then i else k+i)) 0 t.
Parameter lift_neutral_map : forall k t, lift_neutral k t = map_neutral (fun d i => ne_var (if i <? d then i else k+i)) 0 t.
Parameter bind_term_scope : forall k f, bind_term k f = scope_term k (f (fun i => a_var (k+i)) a_var).
Parameter bind_normal_scope : forall k f, bind_normal k f = scope_normal k (f (fun i => ne_var (k+i)) ne_var).
Parameter erase_nf_typ : forall i, nf_to_exp (nf_typ i) = a_typ i.
Parameter erase_nf_nat : nf_to_exp (nf_nat) = a_nat.
Parameter erase_nf_zero : nf_to_exp (nf_zero) = a_zero.
Parameter erase_nf_succ : forall M, nf_to_exp (nf_succ M) = a_succ (nf_to_exp M).
Parameter erase_nf_pi : forall A B, nf_to_exp (nf_pi A B) = a_pi (nf_to_exp A) (scope_term 1 (nf_to_exp (@inspect_normal 1 B))).
Parameter erase_nf_fn : forall A M, nf_to_exp (nf_fn A M) = a_fn (nf_to_exp A) (scope_term 1 (nf_to_exp (@inspect_normal 1 M))).
Parameter erase_nf_sigma : forall A B, nf_to_exp (nf_sigma A B) = a_sigma (nf_to_exp A) (scope_term 1 (nf_to_exp (@inspect_normal 1 B))).
Parameter erase_nf_pair : forall M A N B, nf_to_exp (nf_pair M A N B) = a_pair (nf_to_exp M) (nf_to_exp A) (nf_to_exp N) (scope_term 1 (nf_to_exp (@inspect_normal 1 B))).
Parameter erase_nf_eq : forall A M N, nf_to_exp (nf_eq A M N) = a_eq (nf_to_exp A) (nf_to_exp M) (nf_to_exp N).
Parameter erase_nf_refl : forall A M, nf_to_exp (nf_refl A M) = a_refl (nf_to_exp A) (nf_to_exp M).
Parameter erase_nf_neut : forall M, nf_to_exp (nf_neut M) = ne_to_exp M.
Parameter erase_ne_natrec : forall A MZ MS M, ne_to_exp (ne_natrec A MZ MS M) = a_natrec (scope_term 1 (nf_to_exp (@inspect_normal 1 A))) (nf_to_exp MZ) (scope_term 2 (nf_to_exp (@inspect_normal 2 MS))) (ne_to_exp M).
Parameter erase_ne_app : forall M N, ne_to_exp (ne_app M N) = a_app (ne_to_exp M) (nf_to_exp N).
Parameter erase_ne_fst : forall M, ne_to_exp (ne_fst M) = a_fst (ne_to_exp M).
Parameter erase_ne_snd : forall M, ne_to_exp (ne_snd M) = a_snd (ne_to_exp M).
Parameter erase_ne_eqrec : forall A B BR M M' N, ne_to_exp (ne_eqrec A B BR M M' N) = a_eqrec (nf_to_exp A) (scope_term 3 (nf_to_exp (@inspect_normal 3 B))) (scope_term 1 (nf_to_exp (@inspect_normal 1 BR))) (nf_to_exp M) (nf_to_exp M') (ne_to_exp N).
Parameter erase_ne_var : forall i, ne_to_exp (ne_var i) = a_var i.
Parameter syntax_exp_ind : forall (P : exp -> Prop) (Q : sub -> Prop),
  (forall (x0 : nat), P (a_typ x0)) ->
  (P (a_nat)) ->
  (P (a_zero)) ->
  (forall (x0 : exp), P x0 -> P (a_succ x0)) ->
  (forall (x0 : (term_scope 1)), P (@inspect_term 1 x0) -> forall (x1 : exp), P x1 -> forall (x2 : (term_scope 2)), P (@inspect_term 2 x2) -> forall (x3 : exp), P x3 -> P (a_natrec x0 x1 x2 x3)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 1)), P (@inspect_term 1 x1) -> P (a_pi x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 1)), P (@inspect_term 1 x1) -> P (a_fn x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> P (a_app x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 1)), P (@inspect_term 1 x1) -> P (a_sigma x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> forall (x2 : exp), P x2 -> forall (x3 : (term_scope 1)), P (@inspect_term 1 x3) -> P (a_pair x0 x1 x2 x3)) ->
  (forall (x0 : exp), P x0 -> P (a_fst x0)) ->
  (forall (x0 : exp), P x0 -> P (a_snd x0)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> forall (x2 : exp), P x2 -> P (a_eq x0 x1 x2)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> P (a_refl x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 3)), P (@inspect_term 3 x1) -> forall (x2 : (term_scope 1)), P (@inspect_term 1 x2) -> forall (x3 : exp), P x3 -> forall (x4 : exp), P x4 -> forall (x5 : exp), P x5 -> P (a_eqrec x0 x1 x2 x3 x4 x5)) ->
  (forall (x0 : nat), P (a_var x0)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : sub), Q x1 -> P (a_sub x0 x1)) ->
  (Q (a_id)) ->
  (Q (a_weaken)) ->
  (forall (x0 : sub), Q x0 -> forall (x1 : sub), Q x1 -> Q (a_compose x0 x1)) ->
  (forall (x0 : sub), Q x0 -> forall (x1 : exp), P x1 -> Q (a_extend x0 x1)) ->
  (forall t, P t) /\ (forall s, Q s).
Parameter syntax_nf_ind : forall (P : nf -> Prop) (Q : ne -> Prop),
  (forall (x0 : nat), P (nf_typ x0)) ->
  (P (nf_nat)) ->
  (P (nf_zero)) ->
  (forall (x0 : nf), P x0 -> P (nf_succ x0)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 1)), P (@inspect_normal 1 x1) -> P (nf_pi x0 x1)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 1)), P (@inspect_normal 1 x1) -> P (nf_fn x0 x1)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 1)), P (@inspect_normal 1 x1) -> P (nf_sigma x0 x1)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : nf), P x1 -> forall (x2 : nf), P x2 -> forall (x3 : (normal_scope 1)), P (@inspect_normal 1 x3) -> P (nf_pair x0 x1 x2 x3)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : nf), P x1 -> forall (x2 : nf), P x2 -> P (nf_eq x0 x1 x2)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : nf), P x1 -> P (nf_refl x0 x1)) ->
  (forall (x0 : ne), Q x0 -> P (nf_neut x0)) ->
  (forall (x0 : (normal_scope 1)), P (@inspect_normal 1 x0) -> forall (x1 : nf), P x1 -> forall (x2 : (normal_scope 2)), P (@inspect_normal 2 x2) -> forall (x3 : ne), Q x3 -> Q (ne_natrec x0 x1 x2 x3)) ->
  (forall (x0 : ne), Q x0 -> forall (x1 : nf), P x1 -> Q (ne_app x0 x1)) ->
  (forall (x0 : ne), Q x0 -> Q (ne_fst x0)) ->
  (forall (x0 : ne), Q x0 -> Q (ne_snd x0)) ->
  (forall (x0 : nat), Q (ne_var x0)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 3)), P (@inspect_normal 3 x1) -> forall (x2 : (normal_scope 1)), P (@inspect_normal 1 x2) -> forall (x3 : nf), P x3 -> forall (x4 : nf), P x4 -> forall (x5 : ne), Q x5 -> Q (ne_eqrec x0 x1 x2 x3 x4 x5)) ->
  (forall t, P t) /\ (forall s, Q s).
End BindingInterface.

Module Export Binding : BindingInterface.
Module R.
Reserved Notation "'typ'".

Inductive exp : Set :=

| a_typ : nat -> typ

| a_nat : typ
| a_zero : exp
| a_succ : exp -> exp
| a_natrec : exp -> typ -> exp -> exp -> exp

| a_pi : typ -> typ -> exp
| a_fn : typ -> exp -> exp
| a_app : exp -> exp -> exp

| a_sigma : exp -> exp -> exp
| a_pair : exp -> typ -> exp -> typ -> exp
| a_fst : exp -> exp
| a_snd : exp -> exp

| a_eq : typ -> exp -> exp -> exp
| a_refl : typ -> exp -> exp
| a_eqrec : exp -> typ -> exp -> exp -> typ -> exp -> exp

| a_var : nat -> exp

| a_sub : exp -> sub -> exp
with sub : Set :=
| a_id : sub
| a_weaken : sub
| a_compose : sub -> sub -> sub
| a_extend : sub -> exp -> sub
where "'typ'" := exp.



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
| ne_var : nat -> ne
| ne_eqrec : nf -> nf -> nf -> nf -> nf -> ne -> ne
.

Fixpoint nf_to_exp (M : nf) : exp :=
  match M with
  | nf_typ i => a_typ i
  | nf_nat => a_nat
  | nf_zero => a_zero
  | nf_succ M => a_succ (nf_to_exp M)
  | nf_pi A B => a_pi (nf_to_exp A) (nf_to_exp B)
  | nf_fn A M => a_fn (nf_to_exp A) (nf_to_exp M)
  | nf_sigma A B => a_sigma (nf_to_exp A) (nf_to_exp B)
  | nf_pair M A N B => a_pair (nf_to_exp M) (nf_to_exp A) (nf_to_exp N) (nf_to_exp B)
  | nf_eq A M N => a_eq (nf_to_exp A) (nf_to_exp M) (nf_to_exp N)
  | nf_refl A M => a_refl (nf_to_exp A) (nf_to_exp M)
  | nf_neut M => ne_to_exp M
  end
with ne_to_exp (M : ne) : exp :=
  match M with
  | ne_natrec A MZ MS M => a_natrec (nf_to_exp A) (nf_to_exp MZ) (nf_to_exp MS) (ne_to_exp M)
  | ne_app M N => a_app (ne_to_exp M) (nf_to_exp N)
  | ne_fst M => a_fst (ne_to_exp M)
  | ne_snd M => a_snd (ne_to_exp M)
  | ne_var x => a_var x
  | ne_eqrec A B BR M M' N =>
      a_eqrec (nf_to_exp A) (nf_to_exp B) (nf_to_exp BR) (nf_to_exp M) (nf_to_exp M') (ne_to_exp N)
  end
.





(* The subject of an explicit substitution lives in the substitution's
   source context. Only the substitution's images live in the current scope. *)

Fixpoint map_term (f : nat -> nat -> exp) (d : nat) (t : exp) : exp :=
  match t with
  | a_typ x0 => a_typ x0
  | a_nat => a_nat
  | a_zero => a_zero
  | a_succ x0 => a_succ (map_term f d x0)
  | a_natrec x0 x1 x2 x3 => a_natrec (map_term f (1 + d) x0) (map_term f d x1) (map_term f (2 + d) x2) (map_term f d x3)
  | a_pi x0 x1 => a_pi (map_term f d x0) (map_term f (1 + d) x1)
  | a_fn x0 x1 => a_fn (map_term f d x0) (map_term f (1 + d) x1)
  | a_app x0 x1 => a_app (map_term f d x0) (map_term f d x1)
  | a_sigma x0 x1 => a_sigma (map_term f d x0) (map_term f (1 + d) x1)
  | a_pair x0 x1 x2 x3 => a_pair (map_term f d x0) (map_term f d x1) (map_term f d x2) (map_term f (1 + d) x3)
  | a_fst x0 => a_fst (map_term f d x0)
  | a_snd x0 => a_snd (map_term f d x0)
  | a_eq x0 x1 x2 => a_eq (map_term f d x0) (map_term f d x1) (map_term f d x2)
  | a_refl x0 x1 => a_refl (map_term f d x0) (map_term f d x1)
  | a_eqrec x0 x1 x2 x3 x4 x5 => a_eqrec (map_term f d x0) (map_term f (3 + d) x1) (map_term f (1 + d) x2) (map_term f d x3) (map_term f d x4) (map_term f d x5)
  | a_var x0 => f d x0
  | a_sub x0 x1 => a_sub x0 (map_sub f d x1)
  end
with map_sub (f : nat -> nat -> exp) (d : nat) (t : sub) : sub :=
  match t with
  | a_id => a_id
  | a_weaken => a_weaken
  | a_compose x0 x1 => a_compose (map_sub f d x0) (map_sub f d x1)
  | a_extend x0 x1 => a_extend (map_sub f d x0) (map_term f d x1)
  end.
Fixpoint map_normal (f : nat -> nat -> ne) (d : nat) (t : nf) : nf :=
  match t with
  | nf_typ x0 => nf_typ x0
  | nf_nat => nf_nat
  | nf_zero => nf_zero
  | nf_succ x0 => nf_succ (map_normal f d x0)
  | nf_pi x0 x1 => nf_pi (map_normal f d x0) (map_normal f (1 + d) x1)
  | nf_fn x0 x1 => nf_fn (map_normal f d x0) (map_normal f (1 + d) x1)
  | nf_sigma x0 x1 => nf_sigma (map_normal f d x0) (map_normal f (1 + d) x1)
  | nf_pair x0 x1 x2 x3 => nf_pair (map_normal f d x0) (map_normal f d x1) (map_normal f d x2) (map_normal f (1 + d) x3)
  | nf_eq x0 x1 x2 => nf_eq (map_normal f d x0) (map_normal f d x1) (map_normal f d x2)
  | nf_refl x0 x1 => nf_refl (map_normal f d x0) (map_normal f d x1)
  | nf_neut x0 => nf_neut (map_neutral f d x0)
  end
with map_neutral (f : nat -> nat -> ne) (d : nat) (t : ne) : ne :=
  match t with
  | ne_natrec x0 x1 x2 x3 => ne_natrec (map_normal f (1 + d) x0) (map_normal f d x1) (map_normal f (2 + d) x2) (map_neutral f d x3)
  | ne_app x0 x1 => ne_app (map_neutral f d x0) (map_normal f d x1)
  | ne_fst x0 => ne_fst (map_neutral f d x0)
  | ne_snd x0 => ne_snd (map_neutral f d x0)
  | ne_var x0 => f d x0
  | ne_eqrec x0 x1 x2 x3 x4 x5 => ne_eqrec (map_normal f d x0) (map_normal f (3 + d) x1) (map_normal f (1 + d) x2) (map_normal f d x3) (map_normal f d x4) (map_neutral f d x5)
  end.

Definition shift_index (count depth index : nat) : nat :=
  if index <? depth then index else count + index.
Definition lift_term count t :=
  map_term (fun depth i => a_var (shift_index count depth i)) 0 t.
Definition lift_neutral count t :=
  map_neutral (fun depth i => ne_var (shift_index count depth i)) 0 t.

(* Substitutions for HOAS callbacks are distinct from object-level a_sub. *)
Definition term_slot (rho : nat -> exp) depth i :=
  if i <? depth then a_var i else lift_term depth (rho (i - depth)).
Definition neutral_slot (rho : nat -> ne) depth i :=
  if i <? depth then ne_var i else lift_neutral depth (rho (i - depth)).
Definition instantiate_term rho := map_term (term_slot rho) 0.
Definition instantiate_normal rho := map_normal (neutral_slot rho) 0.

(* Most-recent formal first. A callback may also reference outer variables. *)
Definition term_args arity (outer formals : nat -> exp) i :=
  if i <? arity then formals i else outer (i - arity).
Definition neutral_args arity (outer formals : nat -> ne) i :=
  if i <? arity then formals i else outer (i - arity).
Definition run_term arity (body : exp) outer formals :=
  instantiate_term (term_args arity outer formals) body.
Definition run_normal arity (body : nf) outer formals :=
  instantiate_normal (neutral_args arity outer formals) body.
Definition bind_term arity (f : (nat -> exp) -> (nat -> exp) -> exp) :=
  f (fun i => a_var (arity + i)) a_var.
Definition bind_normal arity (f : (nat -> ne) -> (nat -> ne) -> nf) :=
  f (fun i => ne_var (arity + i)) ne_var.

Scheme scope_term_ind := Induction for exp Sort Prop
  with scope_sub_ind := Induction for sub Sort Prop.
Combined Scheme term_sub_ind from scope_term_ind, scope_sub_ind.
Scheme normal_ind := Induction for nf Sort Prop
  with neutral_ind := Induction for ne Sort Prop.
Combined Scheme normal_neutral_ind from normal_ind, neutral_ind.

Lemma term_map_id f (H : forall d i, f d i = a_var i) :
  (forall t d, map_term f d t = t) /\ (forall s d, map_sub f d s = s).
Proof. apply term_sub_ind; intros; cbn; try rewrite H; f_equal; auto. Qed.
Lemma normal_map_id f (H : forall d i, f d i = ne_var i) :
  (forall t d, map_normal f d t = t) /\ (forall t d, map_neutral f d t = t).
Proof. apply normal_neutral_ind; intros; cbn; try rewrite H; f_equal; auto. Qed.

Lemma term_slot_id d i : term_slot a_var d i = a_var i.
Proof.
 unfold term_slot.
 destruct (i <? d) eqn:H; [reflexivity|].
 change (a_var (d + (i - d)) = a_var i).
 apply Nat.ltb_ge in H. f_equal. lia.
Qed.
Lemma neutral_slot_id d i : neutral_slot ne_var d i = ne_var i.
Proof.
 unfold neutral_slot.
 destruct (i <? d) eqn:H; [reflexivity|].
 change (ne_var (d + (i - d)) = ne_var i).
 apply Nat.ltb_ge in H. f_equal. lia.
Qed.
Lemma term_args_id k i : term_args k (fun n => a_var (k+n)) a_var i = a_var i.
Proof. unfold term_args; destruct (i <? k) eqn:H; [reflexivity|].
 apply Nat.ltb_ge in H; f_equal; lia. Qed.
Lemma neutral_args_id k i : neutral_args k (fun n => ne_var (k+n)) ne_var i = ne_var i.
Proof. unfold neutral_args; destruct (i <? k) eqn:H; [reflexivity|].
 apply Nat.ltb_ge in H; f_equal; lia. Qed.
Lemma bind_run_term k t : bind_term k (run_term k t) = t.
Proof.
 unfold bind_term,run_term,instantiate_term.
 assert (Id : forall d i,
   term_slot (term_args k (fun j => a_var (k+j)) a_var) d i = a_var i).
 { intros d i. transitivity (term_slot a_var d i).
   - unfold term_slot. now rewrite term_args_id.
   - apply term_slot_id. }
 apply (proj1 (term_map_id _ Id)).
Qed.
Lemma bind_run_normal k t : bind_normal k (run_normal k t) = t.
Proof.
 unfold bind_normal,run_normal,instantiate_normal.
 assert (Id : forall d i,
   neutral_slot (neutral_args k (fun j => ne_var (k+j)) ne_var) d i = ne_var i).
 { intros d i. transitivity (neutral_slot ne_var d i).
   - unfold neutral_slot. now rewrite neutral_args_id.
   - apply neutral_slot_id. }
 apply (proj1 (normal_map_id _ Id)).
Qed.

(* A callback denotes syntax only if it behaves like one fixed body on
   every collection of formal arguments and outer variables. *)
Definition term_body arity callback :=
  exists t, forall outer formals, callback outer formals = run_term arity t outer formals.
Definition normal_body arity callback :=
  exists t, forall outer formals, callback outer formals = run_normal arity t outer formals.

Lemma run_bind_term k callback :
  term_body k callback ->
  forall outer formals, run_term k (bind_term k callback) outer formals = callback outer formals.
Proof.
 intros [t H] outer formals.
 assert (B : bind_term k callback = t).
 { unfold bind_term at 1. rewrite H.
   change (bind_term k (run_term k t) = t). apply bind_run_term. }
 now rewrite B, H.
Qed.
Lemma run_bind_normal k callback :
  normal_body k callback ->
  forall outer formals, run_normal k (bind_normal k callback) outer formals = callback outer formals.
Proof.
 intros [t H] outer formals.
 assert (B : bind_normal k callback = t).
 { unfold bind_normal at 1. rewrite H.
   change (bind_normal k (run_normal k t) = t). apply bind_run_normal. }
 now rewrite B, H.
Qed.


End R.
Definition exp := R.exp.
Definition sub := R.sub.
Definition nf := R.nf.
Definition ne := R.ne.

Definition term_scope (_ : nat) := exp.
Definition scope_term (k:nat) (t:exp) : term_scope k := t.
Definition inspect_term {k} (b:term_scope k) : exp := b.
Definition bind_term (k:nat) f : term_scope k := R.bind_term k f.
Definition run_term {k} (b:term_scope k) := R.run_term k b.
Definition term_body := R.term_body.
Definition lift_term := R.lift_term.

Definition normal_scope (_ : nat) := nf.
Definition scope_normal (k:nat) (t:nf) : normal_scope k := t.
Definition inspect_normal {k} (b:normal_scope k) : nf := b.
Definition bind_normal (k:nat) f : normal_scope k := R.bind_normal k f.
Definition run_normal {k} (b:normal_scope k) := R.run_normal k b.
Definition normal_body := R.normal_body.
Definition lift_neutral := R.lift_neutral.

Definition a_typ := R.a_typ.
Definition a_nat := R.a_nat.
Definition a_zero := R.a_zero.
Definition a_succ := R.a_succ.
Definition a_natrec := R.a_natrec.
Definition a_pi := R.a_pi.
Definition a_fn := R.a_fn.
Definition a_app := R.a_app.
Definition a_sigma := R.a_sigma.
Definition a_pair := R.a_pair.
Definition a_fst := R.a_fst.
Definition a_snd := R.a_snd.
Definition a_eq := R.a_eq.
Definition a_refl := R.a_refl.
Definition a_eqrec := R.a_eqrec.
Definition a_var := R.a_var.
Definition a_sub := R.a_sub.
Definition view_exp (t : exp) : shape_exp exp sub nf ne term_scope normal_scope :=
  match t with
  | R.a_typ x0 => shape_a_typ x0
  | R.a_nat => shape_a_nat
  | R.a_zero => shape_a_zero
  | R.a_succ x0 => shape_a_succ x0
  | R.a_natrec x0 x1 x2 x3 => shape_a_natrec x0 x1 x2 x3
  | R.a_pi x0 x1 => shape_a_pi x0 x1
  | R.a_fn x0 x1 => shape_a_fn x0 x1
  | R.a_app x0 x1 => shape_a_app x0 x1
  | R.a_sigma x0 x1 => shape_a_sigma x0 x1
  | R.a_pair x0 x1 x2 x3 => shape_a_pair x0 x1 x2 x3
  | R.a_fst x0 => shape_a_fst x0
  | R.a_snd x0 => shape_a_snd x0
  | R.a_eq x0 x1 x2 => shape_a_eq x0 x1 x2
  | R.a_refl x0 x1 => shape_a_refl x0 x1
  | R.a_eqrec x0 x1 x2 x3 x4 x5 => shape_a_eqrec x0 x1 x2 x3 x4 x5
  | R.a_var x0 => shape_a_var x0
  | R.a_sub x0 x1 => shape_a_sub x0 x1
  end.
Definition make_exp (t : shape_exp exp sub nf ne term_scope normal_scope) : exp :=
  match t with
  | shape_a_typ x0 => a_typ x0
  | shape_a_nat => a_nat
  | shape_a_zero => a_zero
  | shape_a_succ x0 => a_succ x0
  | shape_a_natrec x0 x1 x2 x3 => a_natrec x0 x1 x2 x3
  | shape_a_pi x0 x1 => a_pi x0 x1
  | shape_a_fn x0 x1 => a_fn x0 x1
  | shape_a_app x0 x1 => a_app x0 x1
  | shape_a_sigma x0 x1 => a_sigma x0 x1
  | shape_a_pair x0 x1 x2 x3 => a_pair x0 x1 x2 x3
  | shape_a_fst x0 => a_fst x0
  | shape_a_snd x0 => a_snd x0
  | shape_a_eq x0 x1 x2 => a_eq x0 x1 x2
  | shape_a_refl x0 x1 => a_refl x0 x1
  | shape_a_eqrec x0 x1 x2 x3 x4 x5 => a_eqrec x0 x1 x2 x3 x4 x5
  | shape_a_var x0 => a_var x0
  | shape_a_sub x0 x1 => a_sub x0 x1
  end.

Definition a_id := R.a_id.
Definition a_weaken := R.a_weaken.
Definition a_compose := R.a_compose.
Definition a_extend := R.a_extend.
Definition view_sub (t : sub) : shape_sub exp sub nf ne term_scope normal_scope :=
  match t with
  | R.a_id => shape_a_id
  | R.a_weaken => shape_a_weaken
  | R.a_compose x0 x1 => shape_a_compose x0 x1
  | R.a_extend x0 x1 => shape_a_extend x0 x1
  end.
Definition make_sub (t : shape_sub exp sub nf ne term_scope normal_scope) : sub :=
  match t with
  | shape_a_id => a_id
  | shape_a_weaken => a_weaken
  | shape_a_compose x0 x1 => a_compose x0 x1
  | shape_a_extend x0 x1 => a_extend x0 x1
  end.

Definition nf_typ := R.nf_typ.
Definition nf_nat := R.nf_nat.
Definition nf_zero := R.nf_zero.
Definition nf_succ := R.nf_succ.
Definition nf_pi := R.nf_pi.
Definition nf_fn := R.nf_fn.
Definition nf_sigma := R.nf_sigma.
Definition nf_pair := R.nf_pair.
Definition nf_eq := R.nf_eq.
Definition nf_refl := R.nf_refl.
Definition nf_neut := R.nf_neut.
Definition view_nf (t : nf) : shape_nf exp sub nf ne term_scope normal_scope :=
  match t with
  | R.nf_typ x0 => shape_nf_typ x0
  | R.nf_nat => shape_nf_nat
  | R.nf_zero => shape_nf_zero
  | R.nf_succ x0 => shape_nf_succ x0
  | R.nf_pi x0 x1 => shape_nf_pi x0 x1
  | R.nf_fn x0 x1 => shape_nf_fn x0 x1
  | R.nf_sigma x0 x1 => shape_nf_sigma x0 x1
  | R.nf_pair x0 x1 x2 x3 => shape_nf_pair x0 x1 x2 x3
  | R.nf_eq x0 x1 x2 => shape_nf_eq x0 x1 x2
  | R.nf_refl x0 x1 => shape_nf_refl x0 x1
  | R.nf_neut x0 => shape_nf_neut x0
  end.
Definition make_nf (t : shape_nf exp sub nf ne term_scope normal_scope) : nf :=
  match t with
  | shape_nf_typ x0 => nf_typ x0
  | shape_nf_nat => nf_nat
  | shape_nf_zero => nf_zero
  | shape_nf_succ x0 => nf_succ x0
  | shape_nf_pi x0 x1 => nf_pi x0 x1
  | shape_nf_fn x0 x1 => nf_fn x0 x1
  | shape_nf_sigma x0 x1 => nf_sigma x0 x1
  | shape_nf_pair x0 x1 x2 x3 => nf_pair x0 x1 x2 x3
  | shape_nf_eq x0 x1 x2 => nf_eq x0 x1 x2
  | shape_nf_refl x0 x1 => nf_refl x0 x1
  | shape_nf_neut x0 => nf_neut x0
  end.

Definition ne_natrec := R.ne_natrec.
Definition ne_app := R.ne_app.
Definition ne_fst := R.ne_fst.
Definition ne_snd := R.ne_snd.
Definition ne_var := R.ne_var.
Definition ne_eqrec := R.ne_eqrec.
Definition view_ne (t : ne) : shape_ne exp sub nf ne term_scope normal_scope :=
  match t with
  | R.ne_natrec x0 x1 x2 x3 => shape_ne_natrec x0 x1 x2 x3
  | R.ne_app x0 x1 => shape_ne_app x0 x1
  | R.ne_fst x0 => shape_ne_fst x0
  | R.ne_snd x0 => shape_ne_snd x0
  | R.ne_var x0 => shape_ne_var x0
  | R.ne_eqrec x0 x1 x2 x3 x4 x5 => shape_ne_eqrec x0 x1 x2 x3 x4 x5
  end.
Definition make_ne (t : shape_ne exp sub nf ne term_scope normal_scope) : ne :=
  match t with
  | shape_ne_natrec x0 x1 x2 x3 => ne_natrec x0 x1 x2 x3
  | shape_ne_app x0 x1 => ne_app x0 x1
  | shape_ne_fst x0 => ne_fst x0
  | shape_ne_snd x0 => ne_snd x0
  | shape_ne_var x0 => ne_var x0
  | shape_ne_eqrec x0 x1 x2 x3 x4 x5 => ne_eqrec x0 x1 x2 x3 x4 x5
  end.

Lemma view_a_typ : forall x0, view_exp (a_typ x0) = shape_a_typ x0.
Proof. reflexivity. Qed.
Lemma view_a_nat : view_exp (a_nat ) = shape_a_nat .
Proof. reflexivity. Qed.
Lemma view_a_zero : view_exp (a_zero ) = shape_a_zero .
Proof. reflexivity. Qed.
Lemma view_a_succ : forall x0, view_exp (a_succ x0) = shape_a_succ x0.
Proof. reflexivity. Qed.
Lemma view_a_natrec : forall x0 x1 x2 x3, view_exp (a_natrec x0 x1 x2 x3) = shape_a_natrec x0 x1 x2 x3.
Proof. reflexivity. Qed.
Lemma view_a_pi : forall x0 x1, view_exp (a_pi x0 x1) = shape_a_pi x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_fn : forall x0 x1, view_exp (a_fn x0 x1) = shape_a_fn x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_app : forall x0 x1, view_exp (a_app x0 x1) = shape_a_app x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_sigma : forall x0 x1, view_exp (a_sigma x0 x1) = shape_a_sigma x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_pair : forall x0 x1 x2 x3, view_exp (a_pair x0 x1 x2 x3) = shape_a_pair x0 x1 x2 x3.
Proof. reflexivity. Qed.
Lemma view_a_fst : forall x0, view_exp (a_fst x0) = shape_a_fst x0.
Proof. reflexivity. Qed.
Lemma view_a_snd : forall x0, view_exp (a_snd x0) = shape_a_snd x0.
Proof. reflexivity. Qed.
Lemma view_a_eq : forall x0 x1 x2, view_exp (a_eq x0 x1 x2) = shape_a_eq x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_a_refl : forall x0 x1, view_exp (a_refl x0 x1) = shape_a_refl x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_eqrec : forall x0 x1 x2 x3 x4 x5, view_exp (a_eqrec x0 x1 x2 x3 x4 x5) = shape_a_eqrec x0 x1 x2 x3 x4 x5.
Proof. reflexivity. Qed.
Lemma view_a_var : forall x0, view_exp (a_var x0) = shape_a_var x0.
Proof. reflexivity. Qed.
Lemma view_a_sub : forall x0 x1, view_exp (a_sub x0 x1) = shape_a_sub x0 x1.
Proof. reflexivity. Qed.
Lemma make_view_exp : forall t, make_exp (view_exp t) = t.
Proof. destruct t; reflexivity. Qed.
Lemma view_make_exp : forall t, view_exp (make_exp t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma view_a_id : view_sub (a_id ) = shape_a_id .
Proof. reflexivity. Qed.
Lemma view_a_weaken : view_sub (a_weaken ) = shape_a_weaken .
Proof. reflexivity. Qed.
Lemma view_a_compose : forall x0 x1, view_sub (a_compose x0 x1) = shape_a_compose x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_extend : forall x0 x1, view_sub (a_extend x0 x1) = shape_a_extend x0 x1.
Proof. reflexivity. Qed.
Lemma make_view_sub : forall t, make_sub (view_sub t) = t.
Proof. destruct t; reflexivity. Qed.
Lemma view_make_sub : forall t, view_sub (make_sub t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma view_nf_typ : forall x0, view_nf (nf_typ x0) = shape_nf_typ x0.
Proof. reflexivity. Qed.
Lemma view_nf_nat : view_nf (nf_nat ) = shape_nf_nat .
Proof. reflexivity. Qed.
Lemma view_nf_zero : view_nf (nf_zero ) = shape_nf_zero .
Proof. reflexivity. Qed.
Lemma view_nf_succ : forall x0, view_nf (nf_succ x0) = shape_nf_succ x0.
Proof. reflexivity. Qed.
Lemma view_nf_pi : forall x0 x1, view_nf (nf_pi x0 x1) = shape_nf_pi x0 x1.
Proof. reflexivity. Qed.
Lemma view_nf_fn : forall x0 x1, view_nf (nf_fn x0 x1) = shape_nf_fn x0 x1.
Proof. reflexivity. Qed.
Lemma view_nf_sigma : forall x0 x1, view_nf (nf_sigma x0 x1) = shape_nf_sigma x0 x1.
Proof. reflexivity. Qed.
Lemma view_nf_pair : forall x0 x1 x2 x3, view_nf (nf_pair x0 x1 x2 x3) = shape_nf_pair x0 x1 x2 x3.
Proof. reflexivity. Qed.
Lemma view_nf_eq : forall x0 x1 x2, view_nf (nf_eq x0 x1 x2) = shape_nf_eq x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_nf_refl : forall x0 x1, view_nf (nf_refl x0 x1) = shape_nf_refl x0 x1.
Proof. reflexivity. Qed.
Lemma view_nf_neut : forall x0, view_nf (nf_neut x0) = shape_nf_neut x0.
Proof. reflexivity. Qed.
Lemma make_view_nf : forall t, make_nf (view_nf t) = t.
Proof. destruct t; reflexivity. Qed.
Lemma view_make_nf : forall t, view_nf (make_nf t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma view_ne_natrec : forall x0 x1 x2 x3, view_ne (ne_natrec x0 x1 x2 x3) = shape_ne_natrec x0 x1 x2 x3.
Proof. reflexivity. Qed.
Lemma view_ne_app : forall x0 x1, view_ne (ne_app x0 x1) = shape_ne_app x0 x1.
Proof. reflexivity. Qed.
Lemma view_ne_fst : forall x0, view_ne (ne_fst x0) = shape_ne_fst x0.
Proof. reflexivity. Qed.
Lemma view_ne_snd : forall x0, view_ne (ne_snd x0) = shape_ne_snd x0.
Proof. reflexivity. Qed.
Lemma view_ne_var : forall x0, view_ne (ne_var x0) = shape_ne_var x0.
Proof. reflexivity. Qed.
Lemma view_ne_eqrec : forall x0 x1 x2 x3 x4 x5, view_ne (ne_eqrec x0 x1 x2 x3 x4 x5) = shape_ne_eqrec x0 x1 x2 x3 x4 x5.
Proof. reflexivity. Qed.
Lemma make_view_ne : forall t, make_ne (view_ne t) = t.
Proof. destruct t; reflexivity. Qed.
Lemma view_make_ne : forall t, view_ne (make_ne t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma inspect_scope_term : forall k t, inspect_term (scope_term k t) = t.
Proof. reflexivity. Qed.
Lemma scope_inspect_term : forall k (b:term_scope k), scope_term k (inspect_term b) = b.
Proof. reflexivity. Qed.
Lemma bind_run_term : forall k (b:term_scope k), bind_term k (run_term b) = b.
Proof. apply R.bind_run_term. Qed.
Lemma run_bind_term : forall k f, term_body k f -> forall outer formals,
     run_term (bind_term k f) outer formals = f outer formals.
Proof. apply R.run_bind_term. Qed.
Lemma inspect_scope_normal : forall k t, inspect_normal (scope_normal k t) = t.
Proof. reflexivity. Qed.
Lemma scope_inspect_normal : forall k (b:normal_scope k), scope_normal k (inspect_normal b) = b.
Proof. reflexivity. Qed.
Lemma bind_run_normal : forall k (b:normal_scope k), bind_normal k (run_normal b) = b.
Proof. apply R.bind_run_normal. Qed.
Lemma run_bind_normal : forall k f, normal_body k f -> forall outer formals,
     run_normal (bind_normal k f) outer formals = f outer formals.
Proof. apply R.run_bind_normal. Qed.
Definition nf_to_exp := R.nf_to_exp.
Definition ne_to_exp := R.ne_to_exp.
Definition map_term := R.map_term.
Definition map_normal := R.map_normal.
Definition map_sub := R.map_sub.
Definition map_neutral := R.map_neutral.

(* Opening uses meta-level application. The explicit substitutions a_sub
   are syntax and are never contracted by these operations. *)
Definition term_slot (rho:nat -> exp) d i :=
  if i <? d then a_var i else lift_term d (rho (i-d)).
Definition neutral_slot (rho:nat -> ne) d i :=
  if i <? d then ne_var i else lift_neutral d (rho (i-d)).
Definition term_arguments k (outer formals:nat -> exp) i :=
  if i <? k then formals i else outer (i-k).
Definition neutral_arguments k (outer formals:nat -> ne) i :=
  if i <? k then formals i else outer (i-k).
Lemma map_a_typ : forall f d x0, map_term f d (a_typ x0) = a_typ x0.
Proof. reflexivity. Qed.
Lemma map_a_nat : forall f d, map_term f d (a_nat) = a_nat.
Proof. reflexivity. Qed.
Lemma map_a_zero : forall f d, map_term f d (a_zero) = a_zero.
Proof. reflexivity. Qed.
Lemma map_a_succ : forall f d x0, map_term f d (a_succ x0) = a_succ (map_term f d x0).
Proof. reflexivity. Qed.
Lemma map_a_natrec : forall f d x0 x1 x2 x3, map_term f d (a_natrec x0 x1 x2 x3) = a_natrec (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x0))) (map_term f d x1) (scope_term 2 (map_term f (2 + d) (@inspect_term 2 x2))) (map_term f d x3).
Proof. reflexivity. Qed.
Lemma map_a_pi : forall f d x0 x1, map_term f d (a_pi x0 x1) = a_pi (map_term f d x0) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x1))).
Proof. reflexivity. Qed.
Lemma map_a_fn : forall f d x0 x1, map_term f d (a_fn x0 x1) = a_fn (map_term f d x0) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x1))).
Proof. reflexivity. Qed.
Lemma map_a_app : forall f d x0 x1, map_term f d (a_app x0 x1) = a_app (map_term f d x0) (map_term f d x1).
Proof. reflexivity. Qed.
Lemma map_a_sigma : forall f d x0 x1, map_term f d (a_sigma x0 x1) = a_sigma (map_term f d x0) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x1))).
Proof. reflexivity. Qed.
Lemma map_a_pair : forall f d x0 x1 x2 x3, map_term f d (a_pair x0 x1 x2 x3) = a_pair (map_term f d x0) (map_term f d x1) (map_term f d x2) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x3))).
Proof. reflexivity. Qed.
Lemma map_a_fst : forall f d x0, map_term f d (a_fst x0) = a_fst (map_term f d x0).
Proof. reflexivity. Qed.
Lemma map_a_snd : forall f d x0, map_term f d (a_snd x0) = a_snd (map_term f d x0).
Proof. reflexivity. Qed.
Lemma map_a_eq : forall f d x0 x1 x2, map_term f d (a_eq x0 x1 x2) = a_eq (map_term f d x0) (map_term f d x1) (map_term f d x2).
Proof. reflexivity. Qed.
Lemma map_a_refl : forall f d x0 x1, map_term f d (a_refl x0 x1) = a_refl (map_term f d x0) (map_term f d x1).
Proof. reflexivity. Qed.
Lemma map_a_eqrec : forall f d x0 x1 x2 x3 x4 x5, map_term f d (a_eqrec x0 x1 x2 x3 x4 x5) = a_eqrec (map_term f d x0) (scope_term 3 (map_term f (3 + d) (@inspect_term 3 x1))) (scope_term 1 (map_term f (1 + d) (@inspect_term 1 x2))) (map_term f d x3) (map_term f d x4) (map_term f d x5).
Proof. reflexivity. Qed.
Lemma map_a_var : forall f d x0, map_term f d (a_var x0) = f d x0.
Proof. reflexivity. Qed.
Lemma map_a_sub : forall f d x0 x1, map_term f d (a_sub x0 x1) = a_sub x0 (map_sub f d x1).
Proof. reflexivity. Qed.
Lemma map_nf_typ : forall f d x0, map_normal f d (nf_typ x0) = nf_typ x0.
Proof. reflexivity. Qed.
Lemma map_nf_nat : forall f d, map_normal f d (nf_nat) = nf_nat.
Proof. reflexivity. Qed.
Lemma map_nf_zero : forall f d, map_normal f d (nf_zero) = nf_zero.
Proof. reflexivity. Qed.
Lemma map_nf_succ : forall f d x0, map_normal f d (nf_succ x0) = nf_succ (map_normal f d x0).
Proof. reflexivity. Qed.
Lemma map_nf_pi : forall f d x0 x1, map_normal f d (nf_pi x0 x1) = nf_pi (map_normal f d x0) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x1))).
Proof. reflexivity. Qed.
Lemma map_nf_fn : forall f d x0 x1, map_normal f d (nf_fn x0 x1) = nf_fn (map_normal f d x0) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x1))).
Proof. reflexivity. Qed.
Lemma map_nf_sigma : forall f d x0 x1, map_normal f d (nf_sigma x0 x1) = nf_sigma (map_normal f d x0) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x1))).
Proof. reflexivity. Qed.
Lemma map_nf_pair : forall f d x0 x1 x2 x3, map_normal f d (nf_pair x0 x1 x2 x3) = nf_pair (map_normal f d x0) (map_normal f d x1) (map_normal f d x2) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x3))).
Proof. reflexivity. Qed.
Lemma map_nf_eq : forall f d x0 x1 x2, map_normal f d (nf_eq x0 x1 x2) = nf_eq (map_normal f d x0) (map_normal f d x1) (map_normal f d x2).
Proof. reflexivity. Qed.
Lemma map_nf_refl : forall f d x0 x1, map_normal f d (nf_refl x0 x1) = nf_refl (map_normal f d x0) (map_normal f d x1).
Proof. reflexivity. Qed.
Lemma map_nf_neut : forall f d x0, map_normal f d (nf_neut x0) = nf_neut (map_neutral f d x0).
Proof. reflexivity. Qed.
Lemma map_a_id : forall f d, map_sub f d (a_id) = a_id.
Proof. reflexivity. Qed.
Lemma map_a_weaken : forall f d, map_sub f d (a_weaken) = a_weaken.
Proof. reflexivity. Qed.
Lemma map_a_compose : forall f d x0 x1, map_sub f d (a_compose x0 x1) = a_compose (map_sub f d x0) (map_sub f d x1).
Proof. reflexivity. Qed.
Lemma map_a_extend : forall f d x0 x1, map_sub f d (a_extend x0 x1) = a_extend (map_sub f d x0) (map_term f d x1).
Proof. reflexivity. Qed.
Lemma map_ne_natrec : forall f d x0 x1 x2 x3, map_neutral f d (ne_natrec x0 x1 x2 x3) = ne_natrec (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x0))) (map_normal f d x1) (scope_normal 2 (map_normal f (2 + d) (@inspect_normal 2 x2))) (map_neutral f d x3).
Proof. reflexivity. Qed.
Lemma map_ne_app : forall f d x0 x1, map_neutral f d (ne_app x0 x1) = ne_app (map_neutral f d x0) (map_normal f d x1).
Proof. reflexivity. Qed.
Lemma map_ne_fst : forall f d x0, map_neutral f d (ne_fst x0) = ne_fst (map_neutral f d x0).
Proof. reflexivity. Qed.
Lemma map_ne_snd : forall f d x0, map_neutral f d (ne_snd x0) = ne_snd (map_neutral f d x0).
Proof. reflexivity. Qed.
Lemma map_ne_var : forall f d x0, map_neutral f d (ne_var x0) = f d x0.
Proof. reflexivity. Qed.
Lemma map_ne_eqrec : forall f d x0 x1 x2 x3 x4 x5, map_neutral f d (ne_eqrec x0 x1 x2 x3 x4 x5) = ne_eqrec (map_normal f d x0) (scope_normal 3 (map_normal f (3 + d) (@inspect_normal 3 x1))) (scope_normal 1 (map_normal f (1 + d) (@inspect_normal 1 x2))) (map_normal f d x3) (map_normal f d x4) (map_neutral f d x5).
Proof. reflexivity. Qed.
Lemma run_term_map : forall k (b:term_scope k) outer formals, @run_term k b outer formals = map_term (term_slot (term_arguments k outer formals)) 0 (@inspect_term k b).
Proof. reflexivity. Qed.
Lemma run_normal_map : forall k (b:normal_scope k) outer formals, @run_normal k b outer formals = map_normal (neutral_slot (neutral_arguments k outer formals)) 0 (@inspect_normal k b).
Proof. reflexivity. Qed.
Lemma lift_term_map : forall k t, lift_term k t = map_term (fun d i => a_var (if i <? d then i else k+i)) 0 t.
Proof. reflexivity. Qed.
Lemma lift_neutral_map : forall k t, lift_neutral k t = map_neutral (fun d i => ne_var (if i <? d then i else k+i)) 0 t.
Proof. reflexivity. Qed.
Lemma bind_term_scope : forall k f, bind_term k f = scope_term k (f (fun i => a_var (k+i)) a_var).
Proof. reflexivity. Qed.
Lemma bind_normal_scope : forall k f, bind_normal k f = scope_normal k (f (fun i => ne_var (k+i)) ne_var).
Proof. reflexivity. Qed.
Lemma erase_nf_typ : forall i, nf_to_exp (nf_typ i) = a_typ i.
Proof. reflexivity. Qed.
Lemma erase_nf_nat : nf_to_exp (nf_nat) = a_nat.
Proof. reflexivity. Qed.
Lemma erase_nf_zero : nf_to_exp (nf_zero) = a_zero.
Proof. reflexivity. Qed.
Lemma erase_nf_succ : forall M, nf_to_exp (nf_succ M) = a_succ (nf_to_exp M).
Proof. reflexivity. Qed.
Lemma erase_nf_pi : forall A B, nf_to_exp (nf_pi A B) = a_pi (nf_to_exp A) (scope_term 1 (nf_to_exp (@inspect_normal 1 B))).
Proof. reflexivity. Qed.
Lemma erase_nf_fn : forall A M, nf_to_exp (nf_fn A M) = a_fn (nf_to_exp A) (scope_term 1 (nf_to_exp (@inspect_normal 1 M))).
Proof. reflexivity. Qed.
Lemma erase_nf_sigma : forall A B, nf_to_exp (nf_sigma A B) = a_sigma (nf_to_exp A) (scope_term 1 (nf_to_exp (@inspect_normal 1 B))).
Proof. reflexivity. Qed.
Lemma erase_nf_pair : forall M A N B, nf_to_exp (nf_pair M A N B) = a_pair (nf_to_exp M) (nf_to_exp A) (nf_to_exp N) (scope_term 1 (nf_to_exp (@inspect_normal 1 B))).
Proof. reflexivity. Qed.
Lemma erase_nf_eq : forall A M N, nf_to_exp (nf_eq A M N) = a_eq (nf_to_exp A) (nf_to_exp M) (nf_to_exp N).
Proof. reflexivity. Qed.
Lemma erase_nf_refl : forall A M, nf_to_exp (nf_refl A M) = a_refl (nf_to_exp A) (nf_to_exp M).
Proof. reflexivity. Qed.
Lemma erase_nf_neut : forall M, nf_to_exp (nf_neut M) = ne_to_exp M.
Proof. reflexivity. Qed.
Lemma erase_ne_natrec : forall A MZ MS M, ne_to_exp (ne_natrec A MZ MS M) = a_natrec (scope_term 1 (nf_to_exp (@inspect_normal 1 A))) (nf_to_exp MZ) (scope_term 2 (nf_to_exp (@inspect_normal 2 MS))) (ne_to_exp M).
Proof. reflexivity. Qed.
Lemma erase_ne_app : forall M N, ne_to_exp (ne_app M N) = a_app (ne_to_exp M) (nf_to_exp N).
Proof. reflexivity. Qed.
Lemma erase_ne_fst : forall M, ne_to_exp (ne_fst M) = a_fst (ne_to_exp M).
Proof. reflexivity. Qed.
Lemma erase_ne_snd : forall M, ne_to_exp (ne_snd M) = a_snd (ne_to_exp M).
Proof. reflexivity. Qed.
Lemma erase_ne_eqrec : forall A B BR M M' N, ne_to_exp (ne_eqrec A B BR M M' N) = a_eqrec (nf_to_exp A) (scope_term 3 (nf_to_exp (@inspect_normal 3 B))) (scope_term 1 (nf_to_exp (@inspect_normal 1 BR))) (nf_to_exp M) (nf_to_exp M') (ne_to_exp N).
Proof. reflexivity. Qed.
Lemma erase_ne_var : forall i, ne_to_exp (ne_var i) = a_var i.
Proof. reflexivity. Qed.
Lemma syntax_exp_ind : forall (P : exp -> Prop) (Q : sub -> Prop),
  (forall (x0 : nat), P (a_typ x0)) ->
  (P (a_nat)) ->
  (P (a_zero)) ->
  (forall (x0 : exp), P x0 -> P (a_succ x0)) ->
  (forall (x0 : (term_scope 1)), P (@inspect_term 1 x0) -> forall (x1 : exp), P x1 -> forall (x2 : (term_scope 2)), P (@inspect_term 2 x2) -> forall (x3 : exp), P x3 -> P (a_natrec x0 x1 x2 x3)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 1)), P (@inspect_term 1 x1) -> P (a_pi x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 1)), P (@inspect_term 1 x1) -> P (a_fn x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> P (a_app x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 1)), P (@inspect_term 1 x1) -> P (a_sigma x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> forall (x2 : exp), P x2 -> forall (x3 : (term_scope 1)), P (@inspect_term 1 x3) -> P (a_pair x0 x1 x2 x3)) ->
  (forall (x0 : exp), P x0 -> P (a_fst x0)) ->
  (forall (x0 : exp), P x0 -> P (a_snd x0)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> forall (x2 : exp), P x2 -> P (a_eq x0 x1 x2)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : exp), P x1 -> P (a_refl x0 x1)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : (term_scope 3)), P (@inspect_term 3 x1) -> forall (x2 : (term_scope 1)), P (@inspect_term 1 x2) -> forall (x3 : exp), P x3 -> forall (x4 : exp), P x4 -> forall (x5 : exp), P x5 -> P (a_eqrec x0 x1 x2 x3 x4 x5)) ->
  (forall (x0 : nat), P (a_var x0)) ->
  (forall (x0 : exp), P x0 -> forall (x1 : sub), Q x1 -> P (a_sub x0 x1)) ->
  (Q (a_id)) ->
  (Q (a_weaken)) ->
  (forall (x0 : sub), Q x0 -> forall (x1 : sub), Q x1 -> Q (a_compose x0 x1)) ->
  (forall (x0 : sub), Q x0 -> forall (x1 : exp), P x1 -> Q (a_extend x0 x1)) ->
  (forall t, P t) /\ (forall s, Q s).
Proof. apply R.term_sub_ind. Qed.
Lemma syntax_nf_ind : forall (P : nf -> Prop) (Q : ne -> Prop),
  (forall (x0 : nat), P (nf_typ x0)) ->
  (P (nf_nat)) ->
  (P (nf_zero)) ->
  (forall (x0 : nf), P x0 -> P (nf_succ x0)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 1)), P (@inspect_normal 1 x1) -> P (nf_pi x0 x1)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 1)), P (@inspect_normal 1 x1) -> P (nf_fn x0 x1)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 1)), P (@inspect_normal 1 x1) -> P (nf_sigma x0 x1)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : nf), P x1 -> forall (x2 : nf), P x2 -> forall (x3 : (normal_scope 1)), P (@inspect_normal 1 x3) -> P (nf_pair x0 x1 x2 x3)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : nf), P x1 -> forall (x2 : nf), P x2 -> P (nf_eq x0 x1 x2)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : nf), P x1 -> P (nf_refl x0 x1)) ->
  (forall (x0 : ne), Q x0 -> P (nf_neut x0)) ->
  (forall (x0 : (normal_scope 1)), P (@inspect_normal 1 x0) -> forall (x1 : nf), P x1 -> forall (x2 : (normal_scope 2)), P (@inspect_normal 2 x2) -> forall (x3 : ne), Q x3 -> Q (ne_natrec x0 x1 x2 x3)) ->
  (forall (x0 : ne), Q x0 -> forall (x1 : nf), P x1 -> Q (ne_app x0 x1)) ->
  (forall (x0 : ne), Q x0 -> Q (ne_fst x0)) ->
  (forall (x0 : ne), Q x0 -> Q (ne_snd x0)) ->
  (forall (x0 : nat), Q (ne_var x0)) ->
  (forall (x0 : nf), P x0 -> forall (x1 : (normal_scope 3)), P (@inspect_normal 3 x1) -> forall (x2 : (normal_scope 1)), P (@inspect_normal 1 x2) -> forall (x3 : nf), P x3 -> forall (x4 : nf), P x4 -> forall (x5 : ne), Q x5 -> Q (ne_eqrec x0 x1 x2 x3 x4 x5)) ->
  (forall t, P t) /\ (forall s, Q s).
Proof. apply R.normal_neutral_ind. Qed.
End Binding.

Notation "'typ'" := exp.
Notation ctx := (list exp).

Coercion nf_to_exp : nf >-> exp.
Coercion ne_to_exp : ne >-> exp.

Definition q σ := a_extend (a_compose σ a_weaken) (a_var 0).

Arguments q σ/.

#[global] Declare Custom Entry exp.

#[global] Declare Custom Entry nf.

#[global] Bind Scope mctt_scope with exp.

#[global] Bind Scope mctt_scope with sub.

#[global] Bind Scope mctt_scope with nf.

#[global] Bind Scope mctt_scope with ne.

Open Scope mctt_scope.

Module Syntax_Notations.

Notation "e [ s ]" := (a_sub e s) (in custom exp at level 0, e custom exp, s custom exp at level 60, left associativity, format "e [ s ]") : mctt_scope.

Notation "{{{ x }}}" := x (at level 0, x custom exp at level 99, format "'{{{'  x  '}}}'") : mctt_scope.

Notation "( x )" := x (in custom exp at level 0, x custom exp at level 60) : mctt_scope.

Notation "'^' x" := x (in custom exp at level 0, x constr at level 0) : mctt_scope.

Notation "x" := x (in custom exp at level 0, x ident) : mctt_scope.

Notation "'Type' @ n" := (a_typ n) (in custom exp at level 0, n constr at level 0, format "'Type' @ n") : mctt_scope.

Notation "'ℕ'" := a_nat (in custom exp) : mctt_scope.

Notation "'zero'" := a_zero (in custom exp at level 0) : mctt_scope.

Notation "'succ' e" := (a_succ e) (in custom exp at level 1, e custom exp at level 0) : mctt_scope.

Notation "'rec' e 'return' A | 'zero' -> ez | 'succ' -> es 'end'" := (a_natrec (scope_term 1 A) ez (scope_term 2 es) e) (in custom exp at level 0, A custom exp at level 60, ez custom exp at level 60, es custom exp at level 60, e custom exp at level 60) : mctt_scope.

Notation "'Π' A B" := (a_pi A (scope_term 1 B)) (in custom exp at level 1, A custom exp at level 0, B custom exp at level 60) : mctt_scope.

Notation "'λ' A e" := (a_fn A (scope_term 1 e)) (in custom exp at level 1, A custom exp at level 0, e custom exp at level 60) : mctt_scope.

Notation "'Σ' A B" := (a_sigma A (scope_term 1 B)) (in custom exp at level 1, A custom exp at level 0, B custom exp at level 60) : mctt_scope.

Notation "⟨ M : A ; N : B ⟩" := (a_pair M A N (scope_term 1 B)) (in custom exp at level 1, M custom exp at next level, A custom exp at next level, N custom exp at next level, B custom exp at next level) : mctt_scope.

Notation "'fst' M" := (a_fst M) (in custom exp at level 1, M custom exp at level 0) : mctt_scope.

Notation "'snd' M" := (a_snd M) (in custom exp at level 1, M custom exp at level 0) : mctt_scope.

Notation "f x .. y" := (a_app .. (a_app f x) .. y) (in custom exp at level 40, f custom exp, x custom exp at next level, y custom exp at next level) : mctt_scope.

Notation "'Eq' A M N" := (a_eq A M N) (in custom exp at level 1, A custom exp at level 30, M custom exp at level 35, N custom exp at level 40) : mctt_scope.

Notation "'refl' A M" := (a_refl A M) (in custom exp at level 1, A custom exp at level 30, M custom exp at level 40) : mctt_scope.

Notation "'eqrec' N 'as' 'Eq' A M1 M2 'return' B | 'refl' -> BR 'end'" := (a_eqrec A (scope_term 3 B) (scope_term 1 BR) M1 M2 N) (in custom exp at level 0, A custom exp at level 30, B custom exp at level 60, BR custom exp at level 60, M1 custom exp at level 35, M2 custom exp at level 40, N custom exp at level 60) : mctt_scope.

Notation "'#' n" := (a_var n) (in custom exp at level 0, n constr at level 0, format "'#' n") : mctt_scope.

Notation "'Id'" := a_id (in custom exp at level 0) : mctt_scope.

Notation "'Wk'" := a_weaken (in custom exp at level 0) : mctt_scope.

Notation "σ ∘ τ" := (a_compose σ τ) (in custom exp at level 40, right associativity, format "σ ∘ τ") : mctt_scope.

Notation "σ ,, e" := (a_extend σ e) (in custom exp at level 50, left associativity, format "σ ,, e") : mctt_scope.

Notation "'q' σ" := (q σ) (in custom exp at level 30) : mctt_scope.

Notation "⋅" := nil (in custom exp at level 0) : mctt_scope.

Notation "x , y" := (cons y x) (in custom exp at level 50, left associativity, format "x ,  y") : mctt_scope.

Notation "n{{{ x }}}" := x (at level 0, x custom nf at level 99, format "'n{{{'  x  '}}}'") : mctt_scope.

Notation "( x )" := x (in custom nf at level 0, x custom nf at level 60) : mctt_scope.

Notation "'^' x" := x (in custom nf at level 0, x constr at level 0) : mctt_scope.

Notation "x" := x (in custom nf at level 0, x ident) : mctt_scope.

Notation "'Type' @ n" := (nf_typ n) (in custom nf at level 0, n constr at level 0, format "'Type' @ n") : mctt_scope.

Notation "'ℕ'" := nf_nat (in custom nf) : mctt_scope.

Notation "'zero'" := nf_zero (in custom nf at level 0) : mctt_scope.

Notation "'succ' M" := (nf_succ M) (in custom nf at level 2, M custom nf at level 1) : mctt_scope.

Notation "'rec' M 'return' A | 'zero' -> MZ | 'succ' -> MS 'end'" := (ne_natrec (scope_normal 1 A) MZ (scope_normal 2 MS) M) (in custom nf at level 0, A custom nf at level 60, MZ custom nf at level 60, MS custom nf at level 60, M custom nf at level 60) : mctt_scope.

Notation "'Π' A B" := (nf_pi A (scope_normal 1 B)) (in custom nf at level 2, A custom nf at level 1, B custom nf at level 60) : mctt_scope.

Notation "'λ' A e" := (nf_fn A (scope_normal 1 e)) (in custom nf at level 2, A custom nf at level 1, e custom nf at level 60) : mctt_scope.

Notation "'Σ' A B" := (nf_sigma A (scope_normal 1 B)) (in custom nf at level 2, A custom nf at level 1, B custom nf at level 60) : mctt_scope.

Notation "⟨ M : A ; N : B ⟩" := (nf_pair M A N (scope_normal 1 B)) (in custom nf at level 2, M custom nf at level 1, A custom nf at level 60, N custom nf at level 60, B custom nf at level 60) : mctt_scope.

Notation "f x .. y" := (ne_app .. (ne_app f x) .. y) (in custom nf at level 40, f custom nf, x custom nf at next level, y custom nf at next level) : mctt_scope.

Notation "'fst' M" := (ne_fst M) (in custom nf at level 2, M custom nf at level 1) : mctt_scope.

Notation "'snd' M" := (ne_snd M) (in custom nf at level 2, M custom nf at level 1) : mctt_scope.

Notation "'Eq' A M N" := (nf_eq A M N) (in custom nf at level 1, A custom nf at level 30, M custom nf at level 35, N custom nf at level 40) : mctt_scope.

Notation "'refl' A M" := (nf_refl A M) (in custom nf at level 1, A custom nf at level 30, M custom nf at level 40) : mctt_scope.

Notation "'eqrec' N 'as' 'Eq' A M1 M2 'return' B | 'refl' -> BR 'end'" := (ne_eqrec A (scope_normal 3 B) (scope_normal 1 BR) M1 M2 N) (in custom nf at level 0, A custom nf at level 30, B custom nf at level 60, BR custom nf at level 60, M1 custom nf at level 35, M2 custom nf at level 40, N custom nf at level 60) : mctt_scope.

Notation "'#' n" := (ne_var n) (in custom nf at level 0, n constr at level 0, format "'#' n") : mctt_scope.

Notation "'⇑' M" := (nf_neut M) (in custom nf at level 0, M custom nf at level 99, format "'⇑'  M") : mctt_scope.

End Syntax_Notations.
