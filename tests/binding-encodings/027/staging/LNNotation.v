From Mctt.Core Require Export Base.
Require Export LNSurface.
From Stdlib Require Import List.
Definition q s := extend (compose s weaken) (var (bound 0)).
#[global] Declare Custom Entry exp.

#[global] Declare Custom Entry nf.

#[global] Bind Scope mctt_scope with exp.

#[global] Bind Scope mctt_scope with sub.

#[global] Bind Scope mctt_scope with nf.

#[global] Bind Scope mctt_scope with ne.

Open Scope mctt_scope.

Module Syntax_Notations.

Notation "e [ s ]" := (explicit e s) (in custom exp at level 0, e custom exp, s custom exp at level 60, left associativity, format "e [ s ]") : mctt_scope.

Notation "{{{ x }}}" := x (at level 0, x custom exp at level 99, format "'{{{'  x  '}}}'") : mctt_scope.

Notation "( x )" := x (in custom exp at level 0, x custom exp at level 60) : mctt_scope.

Notation "'^' x" := x (in custom exp at level 0, x constr at level 0) : mctt_scope.

Notation "x" := x (in custom exp at level 0, x ident) : mctt_scope.

Notation "'Type' @ n" := (typ n) (in custom exp at level 0, n constr at level 0, format "'Type' @ n") : mctt_scope.

Notation "'ℕ'" := nat_type (in custom exp) : mctt_scope.

Notation "'zero'" := zero (in custom exp at level 0) : mctt_scope.

Notation "'succ' e" := (succ e) (in custom exp at level 1, e custom exp at level 0) : mctt_scope.

Notation "'rec' e 'return' A | 'zero' -> ez | 'succ' -> es 'end'" := (natrec A ez es e) (in custom exp at level 0, A custom exp at level 60, ez custom exp at level 60, es custom exp at level 60, e custom exp at level 60) : mctt_scope.

Notation "'Π' A B" := (pi A B) (in custom exp at level 1, A custom exp at level 0, B custom exp at level 60) : mctt_scope.

Notation "'λ' A e" := (fn A e) (in custom exp at level 1, A custom exp at level 0, e custom exp at level 60) : mctt_scope.

Notation "'Σ' A B" := (sigma A B) (in custom exp at level 1, A custom exp at level 0, B custom exp at level 60) : mctt_scope.

Notation "⟨ M : A ; N : B ⟩" := (pair M A N B) (in custom exp at level 1, M custom exp at next level, A custom exp at next level, N custom exp at next level, B custom exp at next level) : mctt_scope.

Notation "'fst' M" := (fst_tm M) (in custom exp at level 1, M custom exp at level 0) : mctt_scope.

Notation "'snd' M" := (snd_tm M) (in custom exp at level 1, M custom exp at level 0) : mctt_scope.

Notation "f x .. y" := (LNSurface.app .. (LNSurface.app f x) .. y) (in custom exp at level 40, f custom exp, x custom exp at next level, y custom exp at next level) : mctt_scope.

Notation "'Eq' A M N" := (eq_ty A M N) (in custom exp at level 1, A custom exp at level 30, M custom exp at level 35, N custom exp at level 40) : mctt_scope.

Notation "'refl' A M" := (refl_tm A M) (in custom exp at level 1, A custom exp at level 30, M custom exp at level 40) : mctt_scope.

Notation "'eqrec' N 'as' 'Eq' A M1 M2 'return' B | 'refl' -> BR 'end'" := (eqrec A B BR M1 M2 N) (in custom exp at level 0, A custom exp at level 30, B custom exp at level 60, BR custom exp at level 60, M1 custom exp at level 35, M2 custom exp at level 40, N custom exp at level 60) : mctt_scope.

Notation "'#' n" := (var n) (in custom exp at level 0, n constr at level 0, format "'#' n") : mctt_scope.

Notation "'Id'" := identity (in custom exp at level 0) : mctt_scope.

Notation "'Wk'" := weaken (in custom exp at level 0) : mctt_scope.

Notation "σ ∘ τ" := (compose σ τ) (in custom exp at level 40, right associativity, format "σ ∘ τ") : mctt_scope.

Notation "σ ,, e" := (extend σ e) (in custom exp at level 50, left associativity, format "σ ,, e") : mctt_scope.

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

Notation "'rec' M 'return' A | 'zero' -> MZ | 'succ' -> MS 'end'" := (ne_natrec A MZ MS M) (in custom nf at level 0, A custom nf at level 60, MZ custom nf at level 60, MS custom nf at level 60, M custom nf at level 60) : mctt_scope.

Notation "'Π' A B" := (nf_pi A B) (in custom nf at level 2, A custom nf at level 1, B custom nf at level 60) : mctt_scope.

Notation "'λ' A e" := (nf_fn A e) (in custom nf at level 2, A custom nf at level 1, e custom nf at level 60) : mctt_scope.

Notation "'Σ' A B" := (nf_sigma A B) (in custom nf at level 2, A custom nf at level 1, B custom nf at level 60) : mctt_scope.

Notation "⟨ M : A ; N : B ⟩" := (nf_pair M A N B) (in custom nf at level 2, M custom nf at level 1, A custom nf at level 60, N custom nf at level 60, B custom nf at level 60) : mctt_scope.

Notation "f x .. y" := (ne_app .. (ne_app f x) .. y) (in custom nf at level 40, f custom nf, x custom nf at next level, y custom nf at next level) : mctt_scope.

Notation "'fst' M" := (ne_fst M) (in custom nf at level 2, M custom nf at level 1) : mctt_scope.

Notation "'snd' M" := (ne_snd M) (in custom nf at level 2, M custom nf at level 1) : mctt_scope.

Notation "'Eq' A M N" := (nf_eq A M N) (in custom nf at level 1, A custom nf at level 30, M custom nf at level 35, N custom nf at level 40) : mctt_scope.

Notation "'refl' A M" := (nf_refl A M) (in custom nf at level 1, A custom nf at level 30, M custom nf at level 40) : mctt_scope.

Notation "'eqrec' N 'as' 'Eq' A M1 M2 'return' B | 'refl' -> BR 'end'" := (ne_eqrec A B BR M1 M2 N) (in custom nf at level 0, A custom nf at level 30, B custom nf at level 60, BR custom nf at level 60, M1 custom nf at level 35, M2 custom nf at level 40, N custom nf at level 60) : mctt_scope.

Notation "'#' n" := (ne_var n) (in custom nf at level 0, n constr at level 0, format "'#' n") : mctt_scope.

Notation "'⇑' M" := (nf_neut M) (in custom nf at level 0, M custom nf at level 99, format "'⇑'  M") : mctt_scope.

End Syntax_Notations.
