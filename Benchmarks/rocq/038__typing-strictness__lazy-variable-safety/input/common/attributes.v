Require Export strictness.common.fin_util.

From Coq Require Import FunctionalExtensionality.

Require Import Coq.Logic.Eqdep_dec.

Require Import Arith.

From Coq Require Export PeanoNat.

Require Import Psatz.

Inductive attr : Type :=
    | Lazy
    | Strict
    | Unknown.

Definition attr_le (c1 c2 : attr) :=
    match c1, c2 with
    | Unknown, _ => True
    | Lazy, Lazy => True
    | Strict, Strict => True
    | _, _ => False
    end.

Notation "c1 C<= c2" := (attr_le c1 c2) (at level 60).

Definition attr_stricter (c1 c2 : attr) :=
    match c1, c2 with
    | Strict, _ => True
    | Unknown, _ => True
    | _, Lazy => True
    | _, _ => False
    end.

Notation "c1 'S<=' c2" := (attr_stricter c1 c2) (at level 60).

Definition attr_add (c1 c2 : attr) : attr :=
    match c1, c2 with
    | Lazy, c2 => c2
    | c1, Lazy => c1
    | _, Strict => Strict
    | Strict, _ => Strict
    | _, _ => Unknown
    end.

Notation "c C+ d" := (attr_add c d) (at level 60).

Definition attrs n : Type := fin n -> attr.

Definition ren_env {A n n'} (γ : fin n -> A) (ξ : fin n' -> fin n) : fin n' -> A :=
    fun fn => γ (ξ fn).

Definition lazyvector {n} : attrs n := fun _ => Lazy.

Definition attr_vector_add {n} (γ1 γ2 : attrs n) : attrs n :=
    fun fn => γ1 fn C+ γ2 fn.

Notation "c γ+ d" := (attr_vector_add c d) (at level 60).

Definition attr_vector_le {n} (γ1 γ2 : attrs n) : Prop := forall fn,
    γ1 fn C<= γ2 fn.

Notation "γ1 γ<= γ2" := (attr_vector_le γ1 γ2) (at level 50).

Definition attr_vector_stricter {n} (γ1 γ2 : attrs n) : Prop := forall fn,
    γ1 fn S<= γ2 fn.

Notation "γ1 γS<= γ2" := (attr_vector_stricter γ1 γ2) (at level 50).

Definition env_set {n} {A : Type} (ϕ : fin n -> A) (i : fin n) (a : A) :=
    fun fn => if fin_eqb i fn then a else ϕ fn.

Notation "ϕ <- a @ i " := (env_set ϕ i a) (at level 70).

Definition le_minus_plus n m : n <= m -> m = m - n + n := ltac:(lia).
Definition le_succ_succ_diag_r m : m <= S (S m) := ltac:(lia).

Definition down_env_until' {A m} k (γ : fin (k + m) -> A) : fin m -> A :=
    ren_env γ (shift_p k).

Definition down_env_until : forall {A : Type} {n : nat},
       (fin n -> A) -> forall m : nat, m <= n -> fin m -> A :=
fun (A : Type) (n : nat) (γ : fin n -> A) (m : nat) (H : m <= n) =>
let H0 : n - m + m = n :=
  let H0 : n = n - m + m := le_minus_plus m n H in eq_sym H0 in
let γ0 := eq_rect_r (fun n0 : nat => fin n0 -> A) γ H0 in
down_env_until' (n - m) γ0.
Arguments down_env_until {A} {n} 
  γ m H _.
