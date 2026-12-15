Require Export LNEvaluation.
From Stdlib Require Import List.
Definition width (s : scope) := locals s + length (roots s).
Import Domain_Notations.

Reserved Notation "'Rnf' m 'in' s ↘ M" (in custom judg at level 80, m custom domain, s constr, M custom nf).

Reserved Notation "'Rne' m 'in' s ↘ M" (in custom judg at level 80, m custom domain, s constr, M custom nf).

Reserved Notation "'Rtyp' m 'in' s ↘ M" (in custom judg at level 80, m custom domain, s constr, M custom nf).

Generalizable All Variables.

Inductive read_nf : scope -> domain_nf -> nf -> Prop :=
| read_nf_type :
  `( {{ Rtyp a in s ↘ A }} ->
     {{ Rnf ⇓ 𝕌@i a in s ↘ A }} )
| read_nf_zero :
  `( {{ Rnf ⇓ ℕ zero in s ↘ zero }} )
| read_nf_succ :
  `( {{ Rnf ⇓ ℕ m in s ↘ M }} ->
     {{ Rnf ⇓ ℕ (succ m) in s ↘ succ M }} )
| read_nf_nat_neut :
  `( {{ Rne m in s ↘ M }} ->
     {{ Rnf ⇓ ℕ (⇑ a m) in s ↘ ⇑ M }} )
| read_nf_fn :
  `(
     {{ Rtyp a in s ↘ A }} ->

     {{ $| m & ⇑! a (width s) |↘ m' }} ->
     {{ ⟦ B ⟧ ρ ↦ ⇑! a (width s) ↘ b }} ->
     {{ Rnf ⇓ b m' in enter s ↘ M }} ->
     {{ Rnf ⇓ (Π a ρ B) m in s ↘ λ A M }} )
| read_nf_sigma :
  `( {{ Rtyp a in s ↘ A }} ->

     {{ ⟦ B ⟧ ρ ↦ ⇑! a (width s) ↘ b }} ->
     {{ Rtyp b in enter s ↘ B' }} ->
     {{ π₁ m ↘ m' }} ->
     {{ π₂ m ↘ n }} ->
     {{ ⟦ B ⟧ ρ ↦ m' ↘ b' }} ->

     {{ Rnf ⇓ a m' in s ↘ M }} ->

     {{ Rnf ⇓ b' n in s ↘ N }} ->
     {{ Rnf ⇓ (Σ a ρ B) m in s ↘ ⟨M : A ; N : B'⟩}} )
| read_nf_refl :
  `( {{ Rtyp a in s ↘ A }} ->
     {{ Rnf ⇓ a m' in s ↘ M' }} ->
     {{ Rnf ⇓ (Eq a m1 m2) (refl m') in s ↘ refl A M' }} )
| read_nf_eq_neut :
  `( {{ Rne n in s ↘ N }} ->
     {{ Rnf ⇓ (Eq a m1 m2) (⇑ b n) in s ↘ ⇑ N }} )
| read_nf_neut :
  `( {{ Rne m in s ↘ M }} ->
     {{ Rnf ⇓ (⇑ a b) (⇑ c m) in s ↘ ⇑ M }} )
where "'Rnf' m 'in' s ↘ M" := (read_nf s m M) (in custom judg) : type_scope
with read_ne : scope -> domain_ne -> ne -> Prop :=
| read_ne_var :
  `( {{ Rne !x in s ↘ #(variable_at s (width s - x - 1)) }} )
| read_ne_natrec :
  `(
     {{ ⟦ B ⟧ ρ ↦ ⇑! ℕ (width s) ↘ b }} ->
     {{ Rtyp b in enter s ↘ B' }} ->

     {{ ⟦ B ⟧ ρ ↦ zero ↘ bz }} ->
     {{ Rnf ⇓ bz mz in s ↘ MZ }} ->

     {{ ⟦ B ⟧ ρ ↦ succ (⇑! ℕ (width s)) ↘ bs }} ->
     {{ ⟦ MS ⟧ ρ ↦ ⇑! ℕ (width s) ↦ ⇑! b (S (width s)) ↘ ms }} ->
     {{ Rnf ⇓ bs ms in enter (enter s) ↘ MS' }} ->

     {{ Rne m in s ↘ M }} ->
     {{ Rne rec m under ρ return B | zero -> mz | succ -> MS end in s ↘ rec M return B' | zero -> MZ | succ -> MS' end }} )
| read_ne_app :
  `( {{ Rne m in s ↘ M }} ->
     {{ Rnf n in s ↘ N }} ->
     {{ Rne m n in s ↘ M N }} )
| read_ne_fst :
  `( {{ Rne m in s ↘ M }} ->
     {{ Rne (fst m) in s ↘ fst M }} )
| read_ne_snd :
  `( {{ Rne m in s ↘ M }} ->
     {{ Rne (snd m) in s ↘ snd M }} )
| read_ne_eqrec :
  `(
     {{ Rtyp a in s ↘ A }} ->
     {{ Rnf ⇓ a m1 in s ↘ M1 }} ->
     {{ Rnf ⇓ a m2 in s ↘ M2 }} ->

     {{ ⟦ B ⟧ ρ ↦ ⇑! a (width s) ↦ ⇑! a (S (width s)) ↦ ⇑! (Eq a (⇑! a (width s)) (⇑! a (S (width s)))) (S (S (width s))) ↘ b }} ->
     {{ Rtyp b in enter (enter (enter s)) ↘ B' }} ->

     {{ ⟦ B ⟧ ρ ↦ ⇑! a (width s) ↦ ⇑! a (width s) ↦ refl (⇑! a (width s)) ↘ bbr }} ->
     {{ ⟦ BR ⟧ ρ ↦ ⇑! a (width s) ↘ br }} ->
     {{ Rnf ⇓ bbr br in enter s ↘ BR' }} ->

     {{ Rne n in s ↘ N }} ->
     {{ Rne eqrec n under ρ as Eq a m1 m2 return B | refl -> BR end in s ↘ eqrec N as Eq A M1 M2 return B' | refl -> BR' end }} )
where "'Rne' m 'in' s ↘ M" := (read_ne s m M) (in custom judg) : type_scope
with read_typ : scope -> domain -> nf -> Prop :=
| read_typ_univ :
  `( {{ Rtyp 𝕌@i in s ↘ Type@i }} )
| read_typ_nat :
  `( {{ Rtyp ℕ in s ↘ ℕ }} )
| read_typ_pi :
  `(
     {{ Rtyp a in s ↘ A }} ->

     {{ ⟦ B ⟧ ρ ↦ ⇑! a (width s) ↘ b }} ->
     {{ Rtyp b in enter s ↘ B' }} ->
     {{ Rtyp Π a ρ B in s ↘ Π A B' }})
| read_typ_sigma :
  `(
     {{ Rtyp a in s ↘ A }} ->
     {{ ⟦ B ⟧ ρ ↦ ⇑! a (width s) ↘ b }} ->
     {{ Rtyp b in enter s ↘ B' }} ->
     {{ Rtyp Σ a ρ B in s ↘ Σ A B' }})
| read_typ_eq :
  `(
     {{ Rtyp a in s ↘ A }} ->

     {{ Rnf ⇓ a m1 in s ↘ M1 }} ->

     {{ Rnf ⇓ a m2 in s ↘ M2 }} ->
     {{ Rtyp Eq a m1 m2 in s ↘ Eq A M1 M2 }})
| read_typ_neut :
  `( {{ Rne b in s ↘ B }} ->
     {{ Rtyp ⇑ a b in s ↘ ⇑ B }})
where "'Rtyp' m 'in' s ↘ M" := (read_typ s m M) (in custom judg) : type_scope
.
