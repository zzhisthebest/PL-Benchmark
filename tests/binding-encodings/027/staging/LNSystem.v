From Coq Require Import List Classes.RelationClasses Setoid Morphisms.

From Mctt.Core Require Import Base.

Require Export LNNotation LNContext.

Import Syntax_Notations.
Local Notation "x , y" := (local x y) (in custom exp at level 50, left associativity) : mctt_scope.

Reserved Notation "⊢ Γ" (in custom judg at level 80, Γ custom exp).

Reserved Notation "⊢ Γ ≈ Γ'" (in custom judg at level 80, Γ custom exp, Γ' custom exp).

Reserved Notation "Γ ⊢ M ≈ M' : A" (in custom judg at level 80, Γ custom exp, M custom exp, M' custom exp, A custom exp).

Reserved Notation "Γ ⊢ M : A" (in custom judg at level 80, Γ custom exp, M custom exp, A custom exp).

Reserved Notation "Γ ⊢s σ : Δ" (in custom judg at level 80, Γ custom exp, σ custom exp, Δ custom exp).

Reserved Notation "Γ ⊢s σ ≈ σ' : Δ" (in custom judg at level 80, Γ custom exp, σ custom exp, σ' custom exp, Δ custom exp).

Reserved Notation "⊢ Γ ⊆ Γ'" (in custom judg at level 80, Γ custom exp, Γ' custom exp).

Reserved Notation "Γ ⊢ A ⊆ A'" (in custom judg at level 80, Γ custom exp, A custom exp, A' custom exp).

Notation "'#' x : A ∈ Γ" := (ctx_lookup x A Γ) (in custom judg at level 80, x constr at level 0, A custom exp, Γ custom exp at level 50) : type_scope.
Generalizable All Variables.

Inductive wf_ctx : context -> Prop :=
| wf_ctx_empty : {{ ⊢ ^(root nil) }}
| wf_ctx_root_extend xs x A i :
    ~ In x (map Datatypes.fst xs) ->
    wf_ctx (root xs) -> wf_exp (root xs) (typ i) A ->
    wf_ctx (root ((x,A)::xs))
| wf_ctx_extend :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢ A : Type@i }} ->
     {{ ⊢ Γ, A }} )
where "⊢ Γ" := (wf_ctx Γ) (in custom judg) : type_scope

with wf_ctx_sub : context -> context -> Prop :=
| wf_ctx_sub_empty : {{ ⊢ ^(root nil) ⊆ ^(root nil) }}
| wf_ctx_sub_root xs ys x A B i :
    ~ In x (map Datatypes.fst xs) -> ~ In x (map Datatypes.fst ys) ->
    wf_ctx_sub (root xs) (root ys) ->
    wf_exp (root xs) (typ i) A -> wf_exp (root ys) (typ i) B ->
    wf_subtyp (root xs) A B ->
    wf_ctx_sub (root ((x,A)::xs)) (root ((x,B)::ys))
| wf_ctx_sub_extend :
  `( {{ ⊢ Γ ⊆ Δ }} ->
     {{ Γ ⊢ A : Type@i }} ->
     {{ Δ ⊢ A' : Type@i }} ->
     {{ Γ ⊢ A ⊆ A' }} ->
     {{ ⊢ Γ, A ⊆ Δ, A' }} )
where "⊢ Γ ⊆ Γ'" := (wf_ctx_sub Γ Γ') (in custom judg) : type_scope

with wf_exp : context -> exp -> exp -> Prop :=
| wf_typ :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢ Type@i : Type@(S i) }} )

| wf_nat :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢ ℕ : Type@0 }} )
| wf_zero :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢ zero : ℕ }} )
| wf_succ :
  `( {{ Γ ⊢ M : ℕ }} ->
     {{ Γ ⊢ succ M : ℕ }} )
| wf_natrec :
  `( {{ Γ, ℕ ⊢ A : Type@i }} ->
     {{ Γ ⊢ MZ : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #(bound 1)] }} ->
     {{ Γ ⊢ M : ℕ }} ->
     {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end : A[Id,,M] }} )

| wf_pi :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ Π A B : Type@i }} )
| wf_fn :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ M : B }} ->
     {{ Γ ⊢ λ A M : Π A B }} )
| wf_app :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : Π A B }} ->
     {{ Γ ⊢ N : A }} ->
     {{ Γ ⊢ M N : B[Id,,N] }} )

| wf_sigma :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ Σ A B : Type@i }} )
| wf_pair :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : A }} ->
     {{ Γ ⊢ N : B[Id,,M] }} ->
     {{ Γ ⊢ ⟨ M : A ; N : B ⟩ : Σ A B }} )
| wf_fst :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : Σ A B }} ->
     {{ Γ ⊢ fst M : A }} )
| wf_snd :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : Σ A B }} ->
     {{ Γ ⊢ snd M : B[Id,,fst M] }} )

| wf_vlookup :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ ⊢ #x : A }} )

| wf_eq :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M : A }} ->
     {{ Γ ⊢ N : A }} ->
     {{ Γ ⊢ Eq A M N : Type@i }})
| wf_refl :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M : A }} ->
     {{ Γ ⊢ refl A M : Eq A M M }})
| wf_eqrec :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M1 : A }} ->
     {{ Γ ⊢ M2 : A }} ->
     {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #(bound 1) #(bound 0) ⊢ B : Type@j }} ->
     {{ Γ, A ⊢ BR : B[Id,,#(bound 0),,refl A[Wk] #(bound 0)] }} ->
     {{ Γ ⊢ N : Eq A M1 M2 }} ->
     {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end : B[Id,,M1,,M2,,N] }} )

| wf_exp_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ M : A }} ->
     {{ Γ ⊢ M[σ] : A[σ] }} )
| wf_exp_subtyp :
  `( {{ Γ ⊢ M : A }} ->









     {{ Γ ⊢ A' : Type@i }} ->
     {{ Γ ⊢ A ⊆ A' }} ->
     {{ Γ ⊢ M : A' }} )
where "Γ ⊢ M : A" := (wf_exp Γ A M) (in custom judg) : type_scope

with wf_sub : context -> context -> sub -> Prop :=
| wf_sub_id :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢s Id : Γ }} )
| wf_sub_weaken :
  `( {{ ⊢ Γ, A }} ->
     {{ Γ, A ⊢s Wk : Γ }} )
| wf_sub_weaken_root xs b B :
    wf_ctx (root ((b,B)::xs)) -> wf_sub (root ((b,B)::xs)) (root xs) weaken
| wf_sub_compose :
  `( {{ Γ1 ⊢s σ2 : Γ2 }} ->
     {{ Γ2 ⊢s σ1 : Γ3 }} ->
     {{ Γ1 ⊢s σ1∘σ2 : Γ3 }} )
| wf_sub_extend :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M : A[σ] }} ->
     {{ Γ ⊢s σ,,M : Δ, A }} )
| wf_sub_subtyp :
  `( {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ' }} -> {{ ⊢ Δ ⊆ Δ' }} -> {{ Γ ⊢s σ : Δ' }} )
| wf_sub_extend_free G xs x A i s m :
    ~ In x (map Datatypes.fst xs) -> wf_sub G (root xs) s ->
    wf_exp (root xs) (typ i) A -> wf_exp G (explicit A s) m ->
    wf_sub G (root ((x,A)::xs)) (extend_free x s m)
where "Γ ⊢s σ : Δ" := (wf_sub Γ Δ σ) (in custom judg) : type_scope

with wf_exp_eq : context -> exp -> exp -> exp -> Prop :=
| wf_exp_eq_typ_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Γ ⊢ Type@i[σ] ≈ Type@i : Type@(S i) }} )

| wf_exp_eq_nat_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Γ ⊢ ℕ[σ] ≈ ℕ : Type@0 }} )
| wf_exp_eq_zero_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Γ ⊢ zero[σ] ≈ zero : ℕ }} )
| wf_exp_eq_succ_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ M : ℕ }} ->
     {{ Γ ⊢ (succ M)[σ] ≈ succ (M[σ]) : ℕ }} )
| wf_exp_eq_succ_cong :
  `( {{ Γ ⊢ M ≈ M' : ℕ }} ->
     {{ Γ ⊢ succ M ≈ succ M' : ℕ }} )
| wf_exp_eq_natrec_cong :
  `( {{ Γ, ℕ ⊢ A : Type@i }} ->
     {{ Γ, ℕ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ ⊢ MZ ≈ MZ' : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊢ MS ≈ MS' : A[Wk∘Wk,,succ #(bound 1)] }} ->
     {{ Γ ⊢ M ≈ M' : ℕ }} ->
     {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end ≈ rec M' return A' | zero -> MZ' | succ -> MS' end : A[Id,,M] }} )
| wf_exp_eq_natrec_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ, ℕ ⊢ A : Type@i }} ->
     {{ Δ ⊢ MZ : A[Id,,zero] }} ->
     {{ Δ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #(bound 1)] }} ->
     {{ Δ ⊢ M : ℕ }} ->
     {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end[σ] ≈ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end : A[σ,,M[σ]] }} )
| wf_exp_eq_nat_beta_zero :
  `( {{ Γ, ℕ ⊢ A : Type@i }} ->
     {{ Γ ⊢ MZ : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #(bound 1)] }} ->
     {{ Γ ⊢ rec zero return A | zero -> MZ | succ -> MS end ≈ MZ : A[Id,,zero] }} )
| wf_exp_eq_nat_beta_succ :
  `( {{ Γ, ℕ ⊢ A : Type@i }} ->
     {{ Γ ⊢ MZ : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #(bound 1)] }} ->
     {{ Γ ⊢ M : ℕ }} ->
     {{ Γ ⊢ rec succ M return A | zero -> MZ | succ -> MS end ≈ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] : A[Id,,succ M] }} )

| wf_exp_eq_pi_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ (Π A B)[σ] ≈ Π A[σ] B[q σ] : Type@i }} )
| wf_exp_eq_pi_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊢ B ≈ B' : Type@i }} ->
     {{ Γ ⊢ Π A B ≈ Π A' B' : Type@i }} )
| wf_exp_eq_fn_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊢ M ≈ M' : B }} ->
     {{ Γ ⊢ λ A M ≈ λ A' M' : Π A B }} )
| wf_exp_eq_fn_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ M : B }} ->
     {{ Γ ⊢ (λ A M)[σ] ≈ λ A[σ] M[q σ] : (Π A B)[σ] }} )
| wf_exp_eq_app_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : Π A B }} ->
     {{ Γ ⊢ N ≈ N' : A }} ->
     {{ Γ ⊢ M N ≈ M' N' : B[Id,,N] }} )
| wf_exp_eq_app_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ B : Type@i }} ->
     {{ Δ ⊢ M : Π A B }} ->
     {{ Δ ⊢ N : A }} ->
     {{ Γ ⊢ (M N)[σ] ≈ M[σ] N[σ] : B[σ,,N[σ]] }} )
| wf_exp_eq_pi_beta :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ, A ⊢ M : B }} ->
     {{ Γ ⊢ N : A }} ->
     {{ Γ ⊢ (λ A M) N ≈ M[Id,,N] : B[Id,,N] }} )
| wf_exp_eq_pi_eta :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : Π A B }} ->
     {{ Γ ⊢ M ≈ λ A (M[Wk] #(bound 0)) : Π A B }} )

| wf_exp_eq_sigma_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ (Σ A B)[σ] ≈ Σ A[σ] B[q σ] : Type@i }} )
| wf_exp_eq_sigma_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊢ B ≈ B' : Type@i }} ->
     {{ Γ ⊢ Σ A B ≈ Σ A' B' : Type@i }} )
| wf_exp_eq_pair_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊢ B ≈ B' : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ N ≈ N' : B[Id,,M] }} ->
     {{ Γ ⊢ ⟨ M : A ; N : B ⟩ ≈ ⟨ M' : A' ; N' : B' ⟩ : Σ A B }} )
| wf_exp_eq_pair_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ B : Type@i }} ->
     {{ Δ ⊢ M : A }} ->
     {{ Δ ⊢ N : B[Id,,M] }} ->
     {{ Γ ⊢ ⟨ M : A ; N : B ⟩[σ] ≈ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ : (Σ A B)[σ] }} )
| wf_exp_eq_fst_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : Σ A B }} ->
     {{ Γ ⊢ fst M ≈ fst M' : A }} )
| wf_exp_eq_fst_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ B : Type@i }} ->
     {{ Δ ⊢ M : Σ A B }} ->
     {{ Γ ⊢ (fst M)[σ] ≈ fst (M[σ]) : A[σ] }} )
| wf_exp_eq_snd_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : Σ A B }} ->
     {{ Γ ⊢ snd M ≈ snd M' : B[Id,,fst M] }} )
| wf_exp_eq_snd_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ, A ⊢ B : Type@i }} ->
     {{ Δ ⊢ M : Σ A B }} ->
     {{ Γ ⊢ (snd M)[σ] ≈ snd (M[σ]) : B[σ,,fst (M[σ])] }} )
| wf_exp_eq_fst_beta :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : A }} ->
     {{ Γ ⊢ N : B[Id,,M] }} ->
     {{ Γ ⊢ fst (⟨ M : A ; N : B⟩) ≈ M : A }} )
| wf_exp_eq_snd_beta :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : A }} ->
     {{ Γ ⊢ N : B[Id,,M] }} ->
     {{ Γ ⊢ snd ⟨ M : A ; N : B ⟩ ≈ N : B[Id,,M] }} )
| wf_exp_eq_sigma_eta :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ ⊢ M : Σ A B }} ->
     {{ Γ ⊢ M ≈ ⟨ fst M : A ; snd M : B ⟩ : Σ A B }} )

| wf_exp_eq_eq_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ ⊢ M : A }} ->
     {{ Δ ⊢ N : A }} ->
     {{ Γ ⊢ (Eq A M N)[σ] ≈ Eq A[σ] M[σ] N[σ] : Type@i }} )
| wf_exp_eq_refl_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ ⊢ M : A }} ->
     {{ Γ ⊢ (refl A M)[σ] ≈ refl A[σ] M[σ] : (Eq A M M)[σ] }} )
| wf_exp_eq_eqrec_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Δ ⊢ M1 : A }} ->
     {{ Δ ⊢ M2 : A }} ->
     {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #(bound 1) #(bound 0) ⊢ B : Type@j }} ->
     {{ Δ, A ⊢ BR : B[Id,,#(bound 0),,refl A[Wk] #(bound 0)] }} ->
     {{ Δ ⊢ N : Eq A M1 M2 }} ->
     {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ]
          ≈ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
         : B[σ,,M1[σ],,M2[σ],,N[σ]] }} )
| wf_exp_eq_eq_cong :
  `( {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ N ≈ N' : A }} ->
     {{ Γ ⊢ Eq A M N ≈ Eq A' M' N' : Type@i }})
| wf_exp_eq_refl_cong :
  `( {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ refl A M ≈ refl A' M' : Eq A M M }})
| wf_exp_eq_eqrec_cong :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M1 : A }} ->
     {{ Γ ⊢ M2 : A }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ ⊢ M1 ≈ M1' : A }} ->
     {{ Γ ⊢ M2 ≈ M2' : A }} ->
     {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #(bound 1) #(bound 0) ⊢ B ≈ B' : Type@j }} ->
     {{ Γ, A ⊢ BR ≈ BR' : B[Id,,#(bound 0),,refl A[Wk] #(bound 0)] }} ->
     {{ Γ ⊢ N ≈ N' : Eq A M1 M2 }} ->
     {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end
          ≈ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end
         : B[Id,,M1,,M2,,N] }} )
| wf_exp_eq_eqrec_beta :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M : A }} ->
     {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #(bound 1) #(bound 0) ⊢ B : Type@j }} ->
     {{ Γ, A ⊢ BR : B[Id,,#(bound 0),,refl A[Wk] #(bound 0)] }} ->
     {{ Γ ⊢ eqrec refl A M as Eq A M M return B | refl -> BR end
          ≈ BR[Id,,M]
         : B[Id,,M,,M,,refl A M] }} )

| wf_exp_eq_var :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ ⊢ #x ≈ #x : A }} )
| wf_exp_eq_var_0_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M : A[σ] }} ->
     {{ Γ ⊢ #(bound 0)[σ,,M] ≈ M : A[σ] }} )
| wf_exp_eq_var_S_sub :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M : A[σ] }} ->
     {{ #x : B ∈ Δ }} ->
     {{ Γ ⊢ #(under_local x)[σ,,M] ≈ #x[σ] : B[σ] }} )
| wf_exp_eq_var_weaken :
  `( {{ ⊢ Γ, B }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ, B ⊢ #x[Wk] ≈ #(under_local x) : A[Wk] }} )
| wf_exp_eq_var_weaken_root xs b B a A :
    wf_ctx (root ((b,B)::xs)) ->
    ctx_lookup (free a) A (root xs) ->
    wf_exp_eq (root ((b,B)::xs)) (explicit A weaken)
      (explicit (var (free a)) weaken) (var (free a))
| wf_exp_eq_sub_cong :
  `( {{ Δ ⊢ M ≈ M' : A }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} ->
     {{ Γ ⊢ M[σ] ≈ M'[σ'] : A[σ] }} )
| wf_exp_eq_free_here_sub G xs x A s m i :
    ~ In x (map Datatypes.fst xs) -> wf_sub G (root xs) s ->
    wf_exp (root xs) (typ i) A -> wf_exp G (explicit A s) m ->
    wf_exp_eq G (explicit A s) (explicit (var (free x)) (extend_free x s m)) m
| wf_exp_eq_free_there_sub G xs x y A B s m i :
    ~ In x (map Datatypes.fst xs) -> wf_sub G (root xs) s ->
    wf_exp (root xs) (typ i) A -> wf_exp G (explicit A s) m ->
    ctx_lookup (free y) B (root xs) ->
    wf_exp_eq G (explicit B s) (explicit (var (free y)) (extend_free x s m))
                               (explicit (var (free y)) s)
| wf_exp_eq_sub_id :
  `( {{ Γ ⊢ M : A }} ->
     {{ Γ ⊢ M[Id] ≈ M : A }} )
| wf_exp_eq_sub_compose :
  `( {{ Γ ⊢s τ : Γ' }} ->
     {{ Γ' ⊢s σ : Γ'' }} ->
     {{ Γ'' ⊢ M : A }} ->
     {{ Γ ⊢ M[σ∘τ] ≈ M[σ][τ] : A[σ∘τ] }} )
| wf_exp_eq_subtyp :
  `( {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ A' : Type@i }} ->



     {{ Γ ⊢ A ⊆ A' }} ->
     {{ Γ ⊢ M ≈ M' : A' }} )
| wf_exp_eq_sym :
  `( {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ M' ≈ M : A }} )
| wf_exp_eq_trans :
  `( {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ M' ≈ M'' : A }} ->
     {{ Γ ⊢ M ≈ M'' : A }} )
where "Γ ⊢ M ≈ M' : A" := (wf_exp_eq Γ A M M') (in custom judg) : type_scope

with wf_sub_eq : context -> context -> sub -> sub -> Prop :=
| wf_sub_eq_id :
  `( {{ ⊢ Γ }} ->
     {{ Γ ⊢s Id ≈ Id : Γ }} )
| wf_sub_eq_weaken :
  `( {{ ⊢ Γ, A }} ->
     {{ Γ, A ⊢s Wk ≈ Wk : Γ }} )
| wf_sub_eq_compose_cong :
  `( {{ Γ ⊢s τ ≈ τ' : Γ' }} ->
     {{ Γ' ⊢s σ ≈ σ' : Γ'' }} ->
     {{ Γ ⊢s σ∘τ ≈ σ'∘τ' : Γ'' }} )
| wf_sub_eq_extend_cong :
  `( {{ Γ ⊢s σ ≈ σ' : Δ }} ->
     {{ Δ ⊢ A : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : A[σ] }} ->
     {{ Γ ⊢s σ,,M ≈ σ',,M' : Δ, A }} )
| wf_sub_eq_id_compose_right :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Γ ⊢s Id∘σ ≈ σ : Δ }} )
| wf_sub_eq_id_compose_left :
  `( {{ Γ ⊢s σ : Δ }} ->
     {{ Γ ⊢s σ∘Id ≈ σ : Δ }} )
| wf_sub_eq_compose_assoc :
  `( {{ Γ' ⊢s σ : Γ }} ->
     {{ Γ'' ⊢s σ' : Γ' }} ->
     {{ Γ''' ⊢s σ'' : Γ'' }} ->
     {{ Γ''' ⊢s (σ∘σ')∘σ'' ≈ σ∘(σ'∘σ'') : Γ }} )
| wf_sub_eq_extend_compose :
  `( {{ Γ' ⊢s σ : Γ'' }} ->
     {{ Γ'' ⊢ A : Type@i }} ->
     {{ Γ' ⊢ M : A[σ] }} ->
     {{ Γ ⊢s τ : Γ' }} ->
     {{ Γ ⊢s (σ,,M)∘τ ≈ (σ∘τ),,M[τ] : Γ'', A }} )
| wf_sub_eq_p_extend :
  `( {{ Γ' ⊢s σ : Γ }} ->
     {{ Γ ⊢ A : Type@i }} ->
     {{ Γ' ⊢ M : A[σ] }} ->
     {{ Γ' ⊢s Wk∘(σ,,M) ≈ σ : Γ }} )
| wf_sub_eq_extend :
  `( {{ Γ' ⊢s σ : Γ, A }} ->
     {{ Γ' ⊢s σ ≈ (Wk∘σ),,#(bound 0)[σ] : Γ, A }} )
| wf_sub_eq_sym :
  `( {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' ≈ σ : Δ }} )
| wf_sub_eq_weaken_free xs x B :
    wf_ctx (root ((x,B)::xs)) -> wf_sub_eq (root ((x,B)::xs)) (root xs) weaken weaken
| wf_sub_eq_extend_free G xs x A s :
    wf_sub G (root ((x,A)::xs)) s ->
    wf_sub_eq G (root ((x,A)::xs)) s
      (extend_free x (compose weaken s) (explicit (var (free x)) s))
| wf_sub_eq_extend_free_cong G xs x A i s u m n :
    ~ In x (map Datatypes.fst xs) -> wf_sub_eq G (root xs) s u ->
    wf_exp (root xs) (typ i) A -> wf_exp_eq G (explicit A s) m n ->
    wf_sub_eq G (root ((x,A)::xs)) (extend_free x s m) (extend_free x u n)
| wf_sub_eq_drop_free G xs x A i s m :
    ~ In x (map Datatypes.fst xs) -> wf_sub G (root xs) s ->
    wf_exp (root xs) (typ i) A -> wf_exp G (explicit A s) m ->
    wf_sub_eq G (root xs) (compose weaken (extend_free x s m)) s
| wf_sub_eq_compose_free G D xs x A i s m u :
    ~ In x (map Datatypes.fst xs) -> wf_sub D (root xs) s ->
    wf_exp (root xs) (typ i) A -> wf_exp D (explicit A s) m ->
    wf_sub G D u -> wf_sub_eq G (root ((x,A)::xs))
        (compose (extend_free x s m) u) (extend_free x (compose s u) (explicit m u))
| wf_sub_eq_trans :
  `( {{ Γ ⊢s σ ≈ σ' : Δ }} ->
     {{ Γ ⊢s σ' ≈ σ'' : Δ }} ->
     {{ Γ ⊢s σ ≈ σ'' : Δ }} )
| wf_sub_eq_subtyp :
  `( {{ Γ ⊢s σ ≈ σ' : Δ }} ->



     {{ ⊢ Δ' }} ->
     {{ ⊢ Δ ⊆ Δ' }} ->
     {{ Γ ⊢s σ ≈ σ' : Δ' }} )
where "Γ ⊢s S1 ≈ S2 : Δ" := (wf_sub_eq Γ Δ S1 S2) (in custom judg) : type_scope

with wf_subtyp : context -> exp -> exp -> Prop :=
| wf_subtyp_refl :









  `( {{ Γ ⊢ M' : Type@i }} ->
     {{ Γ ⊢ M ≈ M' : Type@i }} ->
     {{ Γ ⊢ M ⊆ M' }} )
| wf_subtyp_trans :
  `( {{ Γ ⊢ M ⊆ M' }} ->
     {{ Γ ⊢ M' ⊆ M'' }} ->
     {{ Γ ⊢ M ⊆ M'' }} )
| wf_subtyp_univ :
  `( {{ ⊢ Γ }} ->
     i < j ->
     {{ Γ ⊢ Type@i ⊆ Type@j }} )
| wf_subtyp_pi :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ A' : Type@i }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ, A' ⊢ B' : Type@i }} ->
     {{ Γ, A' ⊢ B ⊆ B' }} ->
     {{ Γ ⊢ Π A B ⊆ Π A' B' }} )
| wf_subtyp_sigma :
  `( {{ Γ ⊢ A : Type@i }} ->
     {{ Γ ⊢ A' : Type@i }} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊢ B : Type@i }} ->
     {{ Γ, A' ⊢ B' : Type@i }} ->



     {{ Γ, A' ⊢ B ⊆ B' }} ->
     {{ Γ ⊢ Σ A B ⊆ Σ A' B' }} )
where "Γ ⊢ A ⊆ A'" := (wf_subtyp Γ A A') (in custom judg) : type_scope.
