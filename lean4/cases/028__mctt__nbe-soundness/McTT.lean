namespace McTT

mutual
inductive exp : Type where
  | a_typ : ∀ _ : Nat, exp
  | a_nat : exp
  | a_zero : exp
  | a_succ : ∀ _ : exp, exp
  | a_natrec : ∀
      (_ : exp)
      (_ : exp)
      (_ : exp)
      (_ : exp), exp
  | a_pi : ∀
      (_ : exp)
      (_ : exp), exp
  | a_fn : ∀
      (_ : exp)
      (_ : exp), exp
  | a_app : ∀
      (_ : exp)
      (_ : exp), exp
  | a_sigma : ∀
      (_ : exp)
      (_ : exp), exp
  | a_pair : ∀
      (_ : exp)
      (_ : exp)
      (_ : exp)
      (_ : exp), exp
  | a_fst : ∀ _ : exp, exp
  | a_snd : ∀ _ : exp, exp
  | a_eq : ∀
      (_ : exp)
      (_ : exp)
      (_ : exp), exp
  | a_refl : ∀
      (_ : exp)
      (_ : exp), exp
  | a_eqrec : ∀
      (_ : exp)
      (_ : exp)
      (_ : exp)
      (_ : exp)
      (_ : exp)
      (_ : exp), exp
  | a_var : ∀ _ : Nat, exp
  | a_sub : ∀
      (_ : exp)
      (_ : sub), exp
inductive sub : Type where
  | a_id : sub
  | a_weaken : sub
  | a_compose : ∀
      (_ : sub)
      (_ : sub), sub
  | a_extend : ∀
      (_ : sub)
      (_ : exp), sub
end
open exp sub

def q (σ : sub) := a_extend (a_compose σ a_weaken) (a_var 0)

mutual
inductive nf : Type where
  | nf_typ : ∀ _ : Nat, nf
  | nf_nat : nf
  | nf_zero : nf
  | nf_succ : ∀ _ : nf, nf
  | nf_pi : ∀
      (_ : nf)
      (_ : nf), nf
  | nf_fn : ∀
      (_ : nf)
      (_ : nf), nf
  | nf_sigma : ∀
      (_ : nf)
      (_ : nf), nf
  | nf_pair : ∀
      (_ : nf)
      (_ : nf)
      (_ : nf)
      (_ : nf), nf
  | nf_eq : ∀
      (_ : nf)
      (_ : nf)
      (_ : nf), nf
  | nf_refl : ∀
      (_ : nf)
      (_ : nf), nf
  | nf_neut : ∀ _ : ne, nf
inductive ne : Type where
  | ne_natrec : ∀
      (_ : nf)
      (_ : nf)
      (_ : nf)
      (_ : ne), ne
  | ne_app : ∀
      (_ : ne)
      (_ : nf), ne
  | ne_fst : ∀ _ : ne, ne
  | ne_snd : ∀ _ : ne, ne
  | ne_var : ∀ _ : Nat, ne
  | ne_eqrec : ∀
      (_ : nf)
      (_ : nf)
      (_ : nf)
      (_ : nf)
      (_ : nf)
      (_ : ne), ne
end
open nf ne

mutual
inductive domain : Type where
  | d_univ : (Nat → domain)
  | d_nat : domain
  | d_zero : domain
  | d_succ : ∀ _ : domain, domain
  | d_pi : ∀
      (_ : domain)
      (_ : (Nat → domain))
      (_ : exp), domain
  | d_fn : ∀
      (_ : (Nat → domain))
      (_ : exp), domain
  | d_sigma : ∀
      (_ : domain)
      (_ : (Nat → domain))
      (_ : exp), domain
  | d_pair : ∀
      (_ : domain)
      (_ : domain), domain
  | d_eq : ∀
      (_ : domain)
      (_ : domain)
      (_ : domain), domain
  | d_refl : ∀ _ : domain, domain
  | d_neut : ∀
      (_ : domain)
      (_ : domain_ne), domain
inductive domain_ne : Type where
  | d_var : Nat → domain_ne
  | d_app : ∀
      (_ : domain_ne)
      (_ : domain_nf), domain_ne
  | d_fst : ∀ _ : domain_ne, domain_ne
  | d_snd : ∀ _ : domain_ne, domain_ne
  | d_natrec : ∀
      (_ : (Nat → domain))
      (_ : exp)
      (_ : domain)
      (_ : exp)
      (_ : domain_ne), domain_ne
  | d_eqrec : ∀
      (_ : (Nat → domain))
      (_ : domain)
      (_ : exp)
      (_ : exp)
      (_ : domain)
      (_ : domain)
      (_ : domain_ne), domain_ne
inductive domain_nf : Type where
  | d_dom : ∀
      (_ : domain)
      (_ : domain), domain_nf
end
open domain domain_ne domain_nf

abbrev env := Nat → domain
def empty_env : env := fun _ => d_zero
def extend_env (ρ : env) (a : domain) : env
  | 0 => a
  | n+1 => ρ n
def drop_env (ρ : env) : env := fun n => ρ (n+1)

inductive ctx_lookup : ∀ (_ : Nat) (_ : exp) (_ : List exp), Prop where
  | here : ∀ (A : exp) (Γ : List exp), ctx_lookup 0 (a_sub A a_weaken) (List.cons A Γ)
  | there : ∀ (n : Nat) (A : exp) (Γ : List exp) (B : exp)
      (_ : ctx_lookup n A Γ), ctx_lookup (Nat.succ n) (a_sub A a_weaken) (List.cons B Γ)
open ctx_lookup

mutual
inductive wf_ctx : ∀ _ : List exp, Prop where
  | wf_ctx_empty : wf_ctx List.nil
  | wf_ctx_extend : ∀ (Γ : List exp) (i : Nat) (A : exp)
      (_ : wf_ctx Γ)
      (_ : wf_exp Γ (a_typ i) A), wf_ctx (List.cons A Γ)
inductive wf_ctx_sub : ∀ (_ : List exp) (_ : List exp), Prop where
  | wf_ctx_sub_empty : wf_ctx_sub List.nil List.nil
  | wf_ctx_sub_extend : ∀ (Γ Δ : List exp) (i : Nat) (A A' : exp)
      (_ : wf_ctx_sub Γ Δ)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Δ (a_typ i) A')
      (_ : wf_subtyp Γ A A'), wf_ctx_sub (List.cons A Γ) (List.cons A' Δ)
inductive wf_exp : ∀ (_ : List exp) (_ : exp) (_ : exp), Prop where
  | wf_typ : ∀ (Γ : List exp) (i : Nat)
      (_ : wf_ctx Γ), wf_exp Γ (a_typ (Nat.succ i)) (a_typ i)
  | wf_nat : ∀ (Γ : List exp)
      (_ : wf_ctx Γ), wf_exp Γ (a_typ 0) a_nat
  | wf_zero : ∀ (Γ : List exp)
      (_ : wf_ctx Γ), wf_exp Γ a_nat a_zero
  | wf_succ : ∀ (Γ : List exp) (M : exp)
      (_ : wf_exp Γ a_nat M), wf_exp Γ a_nat (a_succ M)
  | wf_natrec : ∀ (Γ : List exp) (i : Nat) (A MZ MS M : exp)
      (_ : wf_exp (List.cons a_nat Γ) (a_typ i) A)
      (_ : wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ)
      (_ : wf_exp (List.cons A (List.cons a_nat Γ)) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS)
      (_ : wf_exp Γ a_nat M), wf_exp Γ (a_sub A (a_extend a_id M)) (a_natrec A MZ MS M)
  | wf_pi : ∀ (Γ : List exp) (i : Nat) (A B : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B), wf_exp Γ (a_typ i) (a_pi A B)
  | wf_fn : ∀ (Γ : List exp) (i : Nat) (A B M : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) B M), wf_exp Γ (a_pi A B) (a_fn A M)
  | wf_app : ∀ (Γ : List exp) (i : Nat) (A B M N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ (a_pi A B) M)
      (_ : wf_exp Γ A N), wf_exp Γ (a_sub B (a_extend a_id N)) (a_app M N)
  | wf_sigma : ∀ (Γ : List exp) (i : Nat) (A B : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B), wf_exp Γ (a_typ i) (a_sigma A B)
  | wf_pair : ∀ (Γ : List exp) (i : Nat) (A B M N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ A M)
      (_ : wf_exp Γ (a_sub B (a_extend a_id M)) N), wf_exp Γ (a_sigma A B) (a_pair M A N B)
  | wf_fst : ∀ (Γ : List exp) (i : Nat) (A B M : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ (a_sigma A B) M), wf_exp Γ A (a_fst M)
  | wf_snd : ∀ (Γ : List exp) (i : Nat) (A B M : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ (a_sigma A B) M), wf_exp Γ (a_sub B (a_extend a_id (a_fst M))) (a_snd M)
  | wf_vlookup : ∀ (Γ : List exp) (x : Nat) (A : exp)
      (_ : wf_ctx Γ)
      (_ : ctx_lookup x A Γ), wf_exp Γ A (a_var x)
  | wf_eq : ∀ (Γ : List exp) (i : Nat) (A M N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ A M)
      (_ : wf_exp Γ A N), wf_exp Γ (a_typ i) (a_eq A M N)
  | wf_refl : ∀ (Γ : List exp) (i : Nat) (A M : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ A M), wf_exp Γ (a_eq A M M) (a_refl A M)
  | wf_eqrec : ∀ (Γ : List exp) (i : Nat) (A M1 M2 : exp) (j : Nat) (B BR N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ A M1)
      (_ : wf_exp Γ A M2)
      (_ : wf_exp (List.cons (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (List.cons (a_sub A a_weaken) (List.cons A Γ))) (a_typ j) B)
      (_ : wf_exp (List.cons A Γ) (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) BR)
      (_ : wf_exp Γ (a_eq A M1 M2) N), wf_exp Γ (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) (a_eqrec A B BR M1 M2 N)
  | wf_exp_sub : ∀ (Γ Δ : List exp) (σ : sub) (A M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ A M), wf_exp Γ (a_sub A σ) (a_sub M σ)
  | wf_exp_subtyp : ∀ (Γ : List exp) (A M : exp) (i : Nat) (A' : exp)
      (_ : wf_exp Γ A M)
      (_ : wf_exp Γ (a_typ i) A')
      (_ : wf_subtyp Γ A A'), wf_exp Γ A' M
inductive wf_sub : ∀ (_ : List exp) (_ : List exp) (_ : sub), Prop where
  | wf_sub_id : ∀ (Γ : List exp)
      (_ : wf_ctx Γ), wf_sub Γ Γ a_id
  | wf_sub_weaken : ∀ (A : exp) (Γ : List exp)
      (_ : wf_ctx (List.cons A Γ)), wf_sub (List.cons A Γ) Γ a_weaken
  | wf_sub_compose : ∀ (Γ1 Γ2 : List exp) (σ2 : sub) (Γ3 : List exp) (σ1 : sub)
      (_ : wf_sub Γ1 Γ2 σ2)
      (_ : wf_sub Γ2 Γ3 σ1), wf_sub Γ1 Γ3 (a_compose σ1 σ2)
  | wf_sub_extend : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp Γ (a_sub A σ) M), wf_sub Γ (List.cons A Δ) (a_extend σ M)
  | wf_sub_subtyp : ∀ (Γ Δ : List exp) (σ : sub) (Δ' : List exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_ctx Δ')
      (_ : wf_ctx_sub Δ Δ'), wf_sub Γ Δ' σ
inductive wf_exp_eq : ∀ (_ : List exp) (_ : exp) (_ : exp) (_ : exp), Prop where
  | wf_exp_eq_typ_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat)
      (_ : wf_sub Γ Δ σ), wf_exp_eq Γ (a_typ (Nat.succ i)) (a_sub (a_typ i) σ) (a_typ i)
  | wf_exp_eq_nat_sub : ∀ (Γ Δ : List exp) (σ : sub)
      (_ : wf_sub Γ Δ σ), wf_exp_eq Γ (a_typ 0) (a_sub a_nat σ) a_nat
  | wf_exp_eq_zero_sub : ∀ (Γ Δ : List exp) (σ : sub)
      (_ : wf_sub Γ Δ σ), wf_exp_eq Γ a_nat (a_sub a_zero σ) a_zero
  | wf_exp_eq_succ_sub : ∀ (Γ Δ : List exp) (σ : sub) (M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ a_nat M), wf_exp_eq Γ a_nat (a_sub (a_succ M) σ) (a_succ (a_sub M σ))
  | wf_exp_eq_succ_cong : ∀ (Γ : List exp) (M M' : exp)
      (_ : wf_exp_eq Γ a_nat M M'), wf_exp_eq Γ a_nat (a_succ M) (a_succ M')
  | wf_exp_eq_natrec_cong : ∀ (Γ : List exp) (i : Nat) (A A' MZ MZ' MS MS' M M' : exp)
      (_ : wf_exp (List.cons a_nat Γ) (a_typ i) A)
      (_ : wf_exp_eq (List.cons a_nat Γ) (a_typ i) A A')
      (_ : wf_exp_eq Γ (a_sub A (a_extend a_id a_zero)) MZ MZ')
      (_ : wf_exp_eq (List.cons A (List.cons a_nat Γ)) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS MS')
      (_ : wf_exp_eq Γ a_nat M M'), wf_exp_eq Γ (a_sub A (a_extend a_id M)) (a_natrec A MZ MS M) (a_natrec A' MZ' MS' M')
  | wf_exp_eq_natrec_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A MZ MS M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp (List.cons a_nat Δ) (a_typ i) A)
      (_ : wf_exp Δ (a_sub A (a_extend a_id a_zero)) MZ)
      (_ : wf_exp (List.cons A (List.cons a_nat Δ)) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS)
      (_ : wf_exp Δ a_nat M), wf_exp_eq Γ (a_sub A (a_extend σ (a_sub M σ))) (a_sub (a_natrec A MZ MS M) σ) (a_natrec (a_sub A (q σ)) (a_sub MZ σ) (a_sub MS (q (q σ))) (a_sub M σ))
  | wf_exp_eq_nat_beta_zero : ∀ (Γ : List exp) (i : Nat) (A MZ MS : exp)
      (_ : wf_exp (List.cons a_nat Γ) (a_typ i) A)
      (_ : wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ)
      (_ : wf_exp (List.cons A (List.cons a_nat Γ)) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS), wf_exp_eq Γ (a_sub A (a_extend a_id a_zero)) (a_natrec A MZ MS a_zero) MZ
  | wf_exp_eq_nat_beta_succ : ∀ (Γ : List exp) (i : Nat) (A MZ MS M : exp)
      (_ : wf_exp (List.cons a_nat Γ) (a_typ i) A)
      (_ : wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ)
      (_ : wf_exp (List.cons A (List.cons a_nat Γ)) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS)
      (_ : wf_exp Γ a_nat M), wf_exp_eq Γ (a_sub A (a_extend a_id (a_succ M))) (a_natrec A MZ MS (a_succ M)) (a_sub MS (a_extend (a_extend a_id M) (a_natrec A MZ MS M)))
  | wf_exp_eq_pi_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) (a_typ i) B), wf_exp_eq Γ (a_typ i) (a_sub (a_pi A B) σ) (a_pi (a_sub A σ) (a_sub B (q σ)))
  | wf_exp_eq_pi_cong : ∀ (Γ : List exp) (i : Nat) (A A' B B' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq (List.cons A Γ) (a_typ i) B B'), wf_exp_eq Γ (a_typ i) (a_pi A B) (a_pi A' B')
  | wf_exp_eq_fn_cong : ∀ (Γ : List exp) (i : Nat) (A A' B M M' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq (List.cons A Γ) B M M'), wf_exp_eq Γ (a_pi A B) (a_fn A M) (a_fn A' M')
  | wf_exp_eq_fn_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) B M), wf_exp_eq Γ (a_sub (a_pi A B) σ) (a_sub (a_fn A M) σ) (a_fn (a_sub A σ) (a_sub M (q σ)))
  | wf_exp_eq_app_cong : ∀ (Γ : List exp) (i : Nat) (A B M M' N N' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp_eq Γ (a_pi A B) M M')
      (_ : wf_exp_eq Γ A N N'), wf_exp_eq Γ (a_sub B (a_extend a_id N)) (a_app M N) (a_app M' N')
  | wf_exp_eq_app_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B M N : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) (a_typ i) B)
      (_ : wf_exp Δ (a_pi A B) M)
      (_ : wf_exp Δ A N), wf_exp_eq Γ (a_sub B (a_extend σ (a_sub N σ))) (a_sub (a_app M N) σ) (a_app (a_sub M σ) (a_sub N σ))
  | wf_exp_eq_pi_beta : ∀ (Γ : List exp) (i : Nat) (A B M N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp (List.cons A Γ) B M)
      (_ : wf_exp Γ A N), wf_exp_eq Γ (a_sub B (a_extend a_id N)) (a_app (a_fn A M) N) (a_sub M (a_extend a_id N))
  | wf_exp_eq_pi_eta : ∀ (Γ : List exp) (i : Nat) (A B M : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ (a_pi A B) M), wf_exp_eq Γ (a_pi A B) M (a_fn A (a_app (a_sub M a_weaken) (a_var 0)))
  | wf_exp_eq_sigma_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) (a_typ i) B), wf_exp_eq Γ (a_typ i) (a_sub (a_sigma A B) σ) (a_sigma (a_sub A σ) (a_sub B (q σ)))
  | wf_exp_eq_sigma_cong : ∀ (Γ : List exp) (i : Nat) (A A' B B' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq (List.cons A Γ) (a_typ i) B B'), wf_exp_eq Γ (a_typ i) (a_sigma A B) (a_sigma A' B')
  | wf_exp_eq_pair_cong : ∀ (Γ : List exp) (i : Nat) (A A' B B' M M' N N' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq (List.cons A Γ) (a_typ i) B B')
      (_ : wf_exp_eq Γ A M M')
      (_ : wf_exp_eq Γ (a_sub B (a_extend a_id M)) N N'), wf_exp_eq Γ (a_sigma A B) (a_pair M A N B) (a_pair M' A' N' B')
  | wf_exp_eq_pair_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B M N : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) (a_typ i) B)
      (_ : wf_exp Δ A M)
      (_ : wf_exp Δ (a_sub B (a_extend a_id M)) N), wf_exp_eq Γ (a_sub (a_sigma A B) σ) (a_sub (a_pair M A N B) σ) (a_pair (a_sub M σ) (a_sub A σ) (a_sub N σ) (a_sub B (q σ)))
  | wf_exp_eq_fst_cong : ∀ (Γ : List exp) (i : Nat) (A B M M' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp_eq Γ (a_sigma A B) M M'), wf_exp_eq Γ A (a_fst M) (a_fst M')
  | wf_exp_eq_fst_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) (a_typ i) B)
      (_ : wf_exp Δ (a_sigma A B) M), wf_exp_eq Γ (a_sub A σ) (a_sub (a_fst M) σ) (a_fst (a_sub M σ))
  | wf_exp_eq_snd_cong : ∀ (Γ : List exp) (i : Nat) (A B M M' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp_eq Γ (a_sigma A B) M M'), wf_exp_eq Γ (a_sub B (a_extend a_id (a_fst M))) (a_snd M) (a_snd M')
  | wf_exp_eq_snd_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A B M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp (List.cons A Δ) (a_typ i) B)
      (_ : wf_exp Δ (a_sigma A B) M), wf_exp_eq Γ (a_sub B (a_extend σ (a_fst (a_sub M σ)))) (a_sub (a_snd M) σ) (a_snd (a_sub M σ))
  | wf_exp_eq_fst_beta : ∀ (Γ : List exp) (i : Nat) (A B M N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ A M)
      (_ : wf_exp Γ (a_sub B (a_extend a_id M)) N), wf_exp_eq Γ A (a_fst (a_pair M A N B)) M
  | wf_exp_eq_snd_beta : ∀ (Γ : List exp) (i : Nat) (A B M N : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ A M)
      (_ : wf_exp Γ (a_sub B (a_extend a_id M)) N), wf_exp_eq Γ (a_sub B (a_extend a_id M)) (a_snd (a_pair M A N B)) N
  | wf_exp_eq_sigma_eta : ∀ (Γ : List exp) (i : Nat) (A B M : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp Γ (a_sigma A B) M), wf_exp_eq Γ (a_sigma A B) M (a_pair (a_fst M) A (a_snd M) B)
  | wf_exp_eq_eq_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A M N : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp Δ A M)
      (_ : wf_exp Δ A N), wf_exp_eq Γ (a_typ i) (a_sub (a_eq A M N) σ) (a_eq (a_sub A σ) (a_sub M σ) (a_sub N σ))
  | wf_exp_eq_refl_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp Δ A M), wf_exp_eq Γ (a_sub (a_eq A M M) σ) (a_sub (a_refl A M) σ) (a_refl (a_sub A σ) (a_sub M σ))
  | wf_exp_eq_eqrec_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A M1 M2 : exp) (j : Nat) (B BR N : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp Δ A M1)
      (_ : wf_exp Δ A M2)
      (_ : wf_exp (List.cons (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (List.cons (a_sub A a_weaken) (List.cons A Δ))) (a_typ j) B)
      (_ : wf_exp (List.cons A Δ) (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) BR)
      (_ : wf_exp Δ (a_eq A M1 M2) N), wf_exp_eq Γ (a_sub B (a_extend (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ))) (a_sub (a_eqrec A B BR M1 M2 N) σ) (a_eqrec (a_sub A σ) (a_sub B (q (q (q σ)))) (a_sub BR (q σ)) (a_sub M1 σ) (a_sub M2 σ) (a_sub N σ))
  | wf_exp_eq_eq_cong : ∀ (Γ : List exp) (i : Nat) (A A' M M' N N' : exp)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq Γ A M M')
      (_ : wf_exp_eq Γ A N N'), wf_exp_eq Γ (a_typ i) (a_eq A M N) (a_eq A' M' N')
  | wf_exp_eq_refl_cong : ∀ (Γ : List exp) (i : Nat) (A A' M M' : exp)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq Γ A M M'), wf_exp_eq Γ (a_eq A M M) (a_refl A M) (a_refl A' M')
  | wf_exp_eq_eqrec_cong : ∀ (Γ : List exp) (i : Nat) (A M1 M2 A' M1' M2' : exp) (j : Nat) (B B' BR BR' N N' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ A M1)
      (_ : wf_exp Γ A M2)
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp_eq Γ A M1 M1')
      (_ : wf_exp_eq Γ A M2 M2')
      (_ : wf_exp_eq (List.cons (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (List.cons (a_sub A a_weaken) (List.cons A Γ))) (a_typ j) B B')
      (_ : wf_exp_eq (List.cons A Γ) (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) BR BR')
      (_ : wf_exp_eq Γ (a_eq A M1 M2) N N'), wf_exp_eq Γ (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) (a_eqrec A B BR M1 M2 N) (a_eqrec A' B' BR' M1' M2' N')
  | wf_exp_eq_eqrec_beta : ∀ (Γ : List exp) (i : Nat) (A M : exp) (j : Nat) (B BR : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ A M)
      (_ : wf_exp (List.cons (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (List.cons (a_sub A a_weaken) (List.cons A Γ))) (a_typ j) B)
      (_ : wf_exp (List.cons A Γ) (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) BR), wf_exp_eq Γ (a_sub B (a_extend (a_extend (a_extend a_id M) M) (a_refl A M))) (a_eqrec A B BR M M (a_refl A M)) (a_sub BR (a_extend a_id M))
  | wf_exp_eq_var : ∀ (Γ : List exp) (x : Nat) (A : exp)
      (_ : wf_ctx Γ)
      (_ : ctx_lookup x A Γ), wf_exp_eq Γ A (a_var x) (a_var x)
  | wf_exp_eq_var_0_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A M : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp Γ (a_sub A σ) M), wf_exp_eq Γ (a_sub A σ) (a_sub (a_var 0) (a_extend σ M)) M
  | wf_exp_eq_var_S_sub : ∀ (Γ Δ : List exp) (σ : sub) (i : Nat) (A M : exp) (x : Nat) (B : exp)
      (_ : wf_sub Γ Δ σ)
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp Γ (a_sub A σ) M)
      (_ : ctx_lookup x B Δ), wf_exp_eq Γ (a_sub B σ) (a_sub (a_var (Nat.succ x)) (a_extend σ M)) (a_sub (a_var x) σ)
  | wf_exp_eq_var_weaken : ∀ (B : exp) (Γ : List exp) (x : Nat) (A : exp)
      (_ : wf_ctx (List.cons B Γ))
      (_ : ctx_lookup x A Γ), wf_exp_eq (List.cons B Γ) (a_sub A a_weaken) (a_sub (a_var x) a_weaken) (a_var (Nat.succ x))
  | wf_exp_eq_sub_cong : ∀ (Δ : List exp) (A M M' : exp) (Γ : List exp) (σ σ' : sub)
      (_ : wf_exp_eq Δ A M M')
      (_ : wf_sub_eq Γ Δ σ σ'), wf_exp_eq Γ (a_sub A σ) (a_sub M σ) (a_sub M' σ')
  | wf_exp_eq_sub_id : ∀ (Γ : List exp) (A M : exp)
      (_ : wf_exp Γ A M), wf_exp_eq Γ A (a_sub M a_id) M
  | wf_exp_eq_sub_compose : ∀ (Γ Γ' : List exp) (τ : sub) (Γ'' : List exp) (σ : sub) (A M : exp)
      (_ : wf_sub Γ Γ' τ)
      (_ : wf_sub Γ' Γ'' σ)
      (_ : wf_exp Γ'' A M), wf_exp_eq Γ (a_sub A (a_compose σ τ)) (a_sub M (a_compose σ τ)) (a_sub (a_sub M σ) τ)
  | wf_exp_eq_subtyp : ∀ (Γ : List exp) (A M M' : exp) (i : Nat) (A' : exp)
      (_ : wf_exp_eq Γ A M M')
      (_ : wf_exp Γ (a_typ i) A')
      (_ : wf_subtyp Γ A A'), wf_exp_eq Γ A' M M'
  | wf_exp_eq_sym : ∀ (Γ : List exp) (A M M' : exp)
      (_ : wf_exp_eq Γ A M M'), wf_exp_eq Γ A M' M
  | wf_exp_eq_trans : ∀ (Γ : List exp) (A M M' M'' : exp)
      (_ : wf_exp_eq Γ A M M')
      (_ : wf_exp_eq Γ A M' M''), wf_exp_eq Γ A M M''
inductive wf_sub_eq : ∀ (_ : List exp) (_ : List exp) (_ : sub) (_ : sub), Prop where
  | wf_sub_eq_id : ∀ (Γ : List exp)
      (_ : wf_ctx Γ), wf_sub_eq Γ Γ a_id a_id
  | wf_sub_eq_weaken : ∀ (A : exp) (Γ : List exp)
      (_ : wf_ctx (List.cons A Γ)), wf_sub_eq (List.cons A Γ) Γ a_weaken a_weaken
  | wf_sub_eq_compose_cong : ∀ (Γ Γ' : List exp) (τ τ' : sub) (Γ'' : List exp) (σ σ' : sub)
      (_ : wf_sub_eq Γ Γ' τ τ')
      (_ : wf_sub_eq Γ' Γ'' σ σ'), wf_sub_eq Γ Γ'' (a_compose σ τ) (a_compose σ' τ')
  | wf_sub_eq_extend_cong : ∀ (Γ Δ : List exp) (σ σ' : sub) (i : Nat) (A M M' : exp)
      (_ : wf_sub_eq Γ Δ σ σ')
      (_ : wf_exp Δ (a_typ i) A)
      (_ : wf_exp_eq Γ (a_sub A σ) M M'), wf_sub_eq Γ (List.cons A Δ) (a_extend σ M) (a_extend σ' M')
  | wf_sub_eq_id_compose_right : ∀ (Γ Δ : List exp) (σ : sub)
      (_ : wf_sub Γ Δ σ), wf_sub_eq Γ Δ (a_compose a_id σ) σ
  | wf_sub_eq_id_compose_left : ∀ (Γ Δ : List exp) (σ : sub)
      (_ : wf_sub Γ Δ σ), wf_sub_eq Γ Δ (a_compose σ a_id) σ
  | wf_sub_eq_compose_assoc : ∀ (Γ' Γ : List exp) (σ : sub) (Γ'' : List exp) (σ' : sub) (Γ''' : List exp) (σ'' : sub)
      (_ : wf_sub Γ' Γ σ)
      (_ : wf_sub Γ'' Γ' σ')
      (_ : wf_sub Γ''' Γ'' σ''), wf_sub_eq Γ''' Γ (a_compose (a_compose σ σ') σ'') (a_compose σ (a_compose σ' σ''))
  | wf_sub_eq_extend_compose : ∀ (Γ' Γ'' : List exp) (σ : sub) (i : Nat) (A M : exp) (Γ : List exp) (τ : sub)
      (_ : wf_sub Γ' Γ'' σ)
      (_ : wf_exp Γ'' (a_typ i) A)
      (_ : wf_exp Γ' (a_sub A σ) M)
      (_ : wf_sub Γ Γ' τ), wf_sub_eq Γ (List.cons A Γ'') (a_compose (a_extend σ M) τ) (a_extend (a_compose σ τ) (a_sub M τ))
  | wf_sub_eq_p_extend : ∀ (Γ' Γ : List exp) (σ : sub) (i : Nat) (A M : exp)
      (_ : wf_sub Γ' Γ σ)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ' (a_sub A σ) M), wf_sub_eq Γ' Γ (a_compose a_weaken (a_extend σ M)) σ
  | wf_sub_eq_extend : ∀ (Γ' : List exp) (A : exp) (Γ : List exp) (σ : sub)
      (_ : wf_sub Γ' (List.cons A Γ) σ), wf_sub_eq Γ' (List.cons A Γ) σ (a_extend (a_compose a_weaken σ) (a_sub (a_var 0) σ))
  | wf_sub_eq_sym : ∀ (Γ Δ : List exp) (σ σ' : sub)
      (_ : wf_sub_eq Γ Δ σ σ'), wf_sub_eq Γ Δ σ' σ
  | wf_sub_eq_trans : ∀ (Γ Δ : List exp) (σ σ' σ'' : sub)
      (_ : wf_sub_eq Γ Δ σ σ')
      (_ : wf_sub_eq Γ Δ σ' σ''), wf_sub_eq Γ Δ σ σ''
  | wf_sub_eq_subtyp : ∀ (Γ Δ : List exp) (σ σ' : sub) (Δ' : List exp)
      (_ : wf_sub_eq Γ Δ σ σ')
      (_ : wf_ctx Δ')
      (_ : wf_ctx_sub Δ Δ'), wf_sub_eq Γ Δ' σ σ'
inductive wf_subtyp : ∀ (_ : List exp) (_ : exp) (_ : exp), Prop where
  | wf_subtyp_refl : ∀ (Γ : List exp) (i : Nat) (M' M : exp)
      (_ : wf_exp Γ (a_typ i) M')
      (_ : wf_exp_eq Γ (a_typ i) M M'), wf_subtyp Γ M M'
  | wf_subtyp_trans : ∀ (Γ : List exp) (M M' M'' : exp)
      (_ : wf_subtyp Γ M M')
      (_ : wf_subtyp Γ M' M''), wf_subtyp Γ M M''
  | wf_subtyp_univ : ∀ (Γ : List exp) (i j : Nat)
      (_ : wf_ctx Γ)
      (_ : LT.lt i j), wf_subtyp Γ (a_typ i) (a_typ j)
  | wf_subtyp_pi : ∀ (Γ : List exp) (i : Nat) (A A' B B' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ (a_typ i) A')
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp (List.cons A' Γ) (a_typ i) B')
      (_ : wf_subtyp (List.cons A' Γ) B B'), wf_subtyp Γ (a_pi A B) (a_pi A' B')
  | wf_subtyp_sigma : ∀ (Γ : List exp) (i : Nat) (A A' B B' : exp)
      (_ : wf_exp Γ (a_typ i) A)
      (_ : wf_exp Γ (a_typ i) A')
      (_ : wf_exp_eq Γ (a_typ i) A A')
      (_ : wf_exp (List.cons A Γ) (a_typ i) B)
      (_ : wf_exp (List.cons A' Γ) (a_typ i) B')
      (_ : wf_subtyp (List.cons A' Γ) B B'), wf_subtyp Γ (a_sigma A B) (a_sigma A' B')
end
open wf_ctx wf_ctx_sub wf_exp wf_sub wf_exp_eq wf_sub_eq wf_subtyp

inductive eval_fst : ∀ (_ : domain) (_ : domain), Prop where
  | eval_fst_pair : ∀ a b : domain, eval_fst (d_pair a b) a
  | eval_fst_neut : ∀ (a : domain) (ρ : (Nat → domain)) (B : exp) (m : domain_ne), eval_fst (d_neut (d_sigma a ρ B) m) (d_neut a (d_fst m))
open eval_fst

mutual
inductive eval_exp : ∀ (_ : exp) (_ : (Nat → domain)) (_ : domain), Prop where
  | eval_exp_typ : ∀ (i : Nat) (ρ : (Nat → domain)), eval_exp (a_typ i) ρ (d_univ i)
  | eval_exp_var : ∀ (x : Nat) (ρ : (Nat → domain)), eval_exp (a_var x) ρ (ρ x)
  | eval_exp_nat : ∀ ρ : (Nat → domain), eval_exp a_nat ρ d_nat
  | eval_exp_zero : ∀ ρ : (Nat → domain), eval_exp a_zero ρ d_zero
  | eval_exp_succ : ∀ (M : exp) (ρ : (Nat → domain)) (m : domain)
      (_ : eval_exp M ρ m), eval_exp (a_succ M) ρ (d_succ m)
  | eval_exp_natrec : ∀ (M : exp) (ρ : (Nat → domain)) (m : domain) (A MZ MS : exp) (r : domain)
      (_ : eval_exp M ρ m)
      (_ : eval_natrec A MZ MS m ρ r), eval_exp (a_natrec A MZ MS M) ρ r
  | eval_exp_pi : ∀ (A : exp) (ρ : (Nat → domain)) (a : domain) (B : exp)
      (_ : eval_exp A ρ a), eval_exp (a_pi A B) ρ (d_pi a ρ B)
  | eval_exp_fn : ∀ (A M : exp) (ρ : (Nat → domain)), eval_exp (a_fn A M) ρ (d_fn ρ M)
  | eval_exp_app : ∀ (M : exp) (ρ : (Nat → domain)) (m : domain) (N : exp) (n r : domain)
      (_ : eval_exp M ρ m)
      (_ : eval_exp N ρ n)
      (_ : eval_app m n r), eval_exp (a_app M N) ρ r
  | eval_exp_sigma : ∀ (A : exp) (ρ : (Nat → domain)) (a : domain) (B : exp)
      (_ : eval_exp A ρ a), eval_exp (a_sigma A B) ρ (d_sigma a ρ B)
  | eval_exp_pair : ∀ (M : exp) (ρ : (Nat → domain)) (a : domain) (N : exp) (b : domain) (A B : exp)
      (_ : eval_exp M ρ a)
      (_ : eval_exp N ρ b), eval_exp (a_pair M A N B) ρ (d_pair a b)
  | eval_exp_fst : ∀ (M : exp) (ρ : (Nat → domain)) (m r : domain)
      (_ : eval_exp M ρ m)
      (_ : eval_fst m r), eval_exp (a_fst M) ρ r
  | eval_exp_snd : ∀ (M : exp) (ρ : (Nat → domain)) (m r : domain)
      (_ : eval_exp M ρ m)
      (_ : eval_snd m r), eval_exp (a_snd M) ρ r
  | eval_exp_eq : ∀ (A : exp) (ρ : (Nat → domain)) (a : domain) (M1 : exp) (m1 : domain) (M2 : exp) (m2 : domain)
      (_ : eval_exp A ρ a)
      (_ : eval_exp M1 ρ m1)
      (_ : eval_exp M2 ρ m2), eval_exp (a_eq A M1 M2) ρ (d_eq a m1 m2)
  | eval_exp_refl : ∀ (M : exp) (ρ : (Nat → domain)) (m : domain) (A : exp)
      (_ : eval_exp M ρ m), eval_exp (a_refl A M) ρ (d_refl m)
  | eval_exp_eqrec : ∀ (A : exp) (ρ : (Nat → domain)) (a : domain) (M1 : exp) (m1 : domain) (M2 : exp) (m2 : domain) (N : exp) (n : domain) (B BR : exp) (r : domain)
      (_ : eval_exp A ρ a)
      (_ : eval_exp M1 ρ m1)
      (_ : eval_exp M2 ρ m2)
      (_ : eval_exp N ρ n)
      (_ : eval_eqrec a B BR m1 m2 n ρ r), eval_exp (a_eqrec A B BR M1 M2 N) ρ r
  | eval_exp_sub : ∀ (σ : sub) (ρ ρ' : (Nat → domain)) (M : exp) (m : domain)
      (_ : eval_sub σ ρ ρ')
      (_ : eval_exp M ρ' m), eval_exp (a_sub M σ) ρ m
inductive eval_natrec : ∀ (_ : exp) (_ : exp) (_ : exp) (_ : domain) (_ : (Nat → domain)) (_ : domain), Prop where
  | eval_natrec_zero : ∀ (MZ : exp) (ρ : (Nat → domain)) (mz : domain) (A MS : exp)
      (_ : eval_exp MZ ρ mz), eval_natrec A MZ MS d_zero ρ mz
  | eval_natrec_succ : ∀ (A MZ MS : exp) (b : domain) (ρ : (Nat → domain)) (r ms : domain)
      (_ : eval_natrec A MZ MS b ρ r)
      (_ : eval_exp MS (extend_env (extend_env ρ b) r) ms), eval_natrec A MZ MS (d_succ b) ρ ms
  | eval_natrec_neut : ∀ (MZ : exp) (ρ : (Nat → domain)) (mz : domain) (A : exp) (b : domain) (m : domain_ne) (a : domain) (MS : exp)
      (_ : eval_exp MZ ρ mz)
      (_ : eval_exp A (extend_env ρ (d_neut b m)) a), eval_natrec A MZ MS (d_neut b m) ρ (d_neut a (d_natrec ρ A mz MS m))
inductive eval_app : ∀ (_ : domain) (_ : domain) (_ : domain), Prop where
  | eval_app_fn : ∀ (M : exp) (ρ : (Nat → domain)) (n m : domain)
      (_ : eval_exp M (extend_env ρ n) m), eval_app (d_fn ρ M) n m
  | eval_app_neut : ∀ (B : exp) (ρ : (Nat → domain)) (n b a : domain) (m : domain_ne)
      (_ : eval_exp B (extend_env ρ n) b), eval_app (d_neut (d_pi a ρ B) m) n (d_neut b (d_app m (d_dom a n)))
inductive eval_snd : ∀ (_ : domain) (_ : domain), Prop where
  | eval_snd_pair : ∀ a b : domain, eval_snd (d_pair a b) b
  | eval_snd_neut : ∀ (B : exp) (ρ : (Nat → domain)) (a : domain) (m : domain_ne) (b : domain)
      (_ : eval_exp B (extend_env ρ (d_neut a (d_fst m))) b), eval_snd (d_neut (d_sigma a ρ B) m) (d_neut b (d_snd m))
inductive eval_eqrec : ∀ (_ : domain) (_ : exp) (_ : exp) (_ : domain) (_ : domain) (_ : domain) (_ : (Nat → domain)) (_ : domain), Prop where
  | eval_eqrec_refl : ∀ (BR : exp) (ρ : (Nat → domain)) (n br a : domain) (B : exp) (m1 m2 : domain)
      (_ : eval_exp BR (extend_env ρ n) br), eval_eqrec a B BR m1 m2 (d_refl n) ρ br
  | eval_eqrec_neut : ∀ (B : exp) (ρ : (Nat → domain)) (m1 m2 c : domain) (n : domain_ne) (b a : domain) (BR : exp)
      (_ : eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) (d_neut c n)) b), eval_eqrec a B BR m1 m2 (d_neut c n) ρ (d_neut b (d_eqrec ρ a B BR m1 m2 n))
inductive eval_sub : ∀ (_ : sub) (_ : (Nat → domain)) (_ : (Nat → domain)), Prop where
  | eval_sub_id : ∀ ρ : (Nat → domain), eval_sub a_id ρ ρ
  | eval_sub_weaken : ∀ ρ : (Nat → domain), eval_sub a_weaken ρ (drop_env ρ)
  | eval_sub_extend : ∀ (σ : sub) (ρ ρσ : (Nat → domain)) (M : exp) (m : domain)
      (_ : eval_sub σ ρ ρσ)
      (_ : eval_exp M ρ m), eval_sub (a_extend σ M) ρ (extend_env ρσ m)
  | eval_sub_compose : ∀ (τ : sub) (ρ ρτ : (Nat → domain)) (σ : sub) (ρτσ : (Nat → domain))
      (_ : eval_sub τ ρ ρτ)
      (_ : eval_sub σ ρτ ρτσ), eval_sub (a_compose σ τ) ρ ρτσ
end
open eval_exp eval_natrec eval_app eval_snd eval_eqrec eval_sub

mutual
inductive read_nf : ∀ (_ : Nat) (_ : domain_nf) (_ : nf), Prop where
  | read_nf_type : ∀ (s : Nat) (a : domain) (A : nf) (i : Nat)
      (_ : read_typ s a A), read_nf s (d_dom (d_univ i) a) A
  | read_nf_zero : ∀ s : Nat, read_nf s (d_dom d_nat d_zero) nf_zero
  | read_nf_succ : ∀ (s : Nat) (m : domain) (M : nf)
      (_ : read_nf s (d_dom d_nat m) M), read_nf s (d_dom d_nat (d_succ m)) (nf_succ M)
  | read_nf_nat_neut : ∀ (s : Nat) (m : domain_ne) (M : ne) (a : domain)
      (_ : read_ne s m M), read_nf s (d_dom d_nat (d_neut a m)) (nf_neut M)
  | read_nf_fn : ∀ (s : Nat) (a : domain) (A : nf) (m m' : domain) (B : exp) (ρ : (Nat → domain)) (b : domain) (M : nf)
      (_ : read_typ s a A)
      (_ : eval_app m (d_neut a (d_var s)) m')
      (_ : eval_exp B (extend_env ρ (d_neut a (d_var s))) b)
      (_ : read_nf (Nat.succ s) (d_dom b m') M), read_nf s (d_dom (d_pi a ρ B) m) (nf_fn A M)
  | read_nf_sigma : ∀ (s : Nat) (a : domain) (A : nf) (B : exp) (ρ : (Nat → domain)) (b : domain) (B' : nf) (m m' n b' : domain) (M N : nf)
      (_ : read_typ s a A)
      (_ : eval_exp B (extend_env ρ (d_neut a (d_var s))) b)
      (_ : read_typ (Nat.succ s) b B')
      (_ : eval_fst m m')
      (_ : eval_snd m n)
      (_ : eval_exp B (extend_env ρ m') b')
      (_ : read_nf s (d_dom a m') M)
      (_ : read_nf s (d_dom b' n) N), read_nf s (d_dom (d_sigma a ρ B) m) (nf_pair M A N B')
  | read_nf_refl : ∀ (s : Nat) (a : domain) (A : nf) (m' : domain) (M' : nf) (m1 m2 : domain)
      (_ : read_typ s a A)
      (_ : read_nf s (d_dom a m') M'), read_nf s (d_dom (d_eq a m1 m2) (d_refl m')) (nf_refl A M')
  | read_nf_eq_neut : ∀ (s : Nat) (n : domain_ne) (N : ne) (a m1 m2 b : domain)
      (_ : read_ne s n N), read_nf s (d_dom (d_eq a m1 m2) (d_neut b n)) (nf_neut N)
  | read_nf_neut : ∀ (s : Nat) (m : domain_ne) (M : ne) (a : domain) (b : domain_ne) (c : domain)
      (_ : read_ne s m M), read_nf s (d_dom (d_neut a b) (d_neut c m)) (nf_neut M)
inductive read_ne : ∀ (_ : Nat) (_ : domain_ne) (_ : ne), Prop where
  | read_ne_var : ∀ s x : Nat, read_ne s (d_var x) (ne_var (Nat.sub (Nat.sub s x) 1))
  | read_ne_natrec : ∀ (B : exp) (ρ : (Nat → domain)) (s : Nat) (b : domain) (B' : nf) (bz mz : domain) (MZ : nf) (bs : domain) (MS : exp) (ms : domain) (MS' : nf) (m : domain_ne) (M : ne)
      (_ : eval_exp B (extend_env ρ (d_neut d_nat (d_var s))) b)
      (_ : read_typ (Nat.succ s) b B')
      (_ : eval_exp B (extend_env ρ d_zero) bz)
      (_ : read_nf s (d_dom bz mz) MZ)
      (_ : eval_exp B (extend_env ρ (d_succ (d_neut d_nat (d_var s)))) bs)
      (_ : eval_exp MS (extend_env (extend_env ρ (d_neut d_nat (d_var s))) (d_neut b (d_var (Nat.succ s)))) ms)
      (_ : read_nf (Nat.succ (Nat.succ s)) (d_dom bs ms) MS')
      (_ : read_ne s m M), read_ne s (d_natrec ρ B mz MS m) (ne_natrec B' MZ MS' M)
  | read_ne_app : ∀ (s : Nat) (m : domain_ne) (M : ne) (n : domain_nf) (N : nf)
      (_ : read_ne s m M)
      (_ : read_nf s n N), read_ne s (d_app m n) (ne_app M N)
  | read_ne_fst : ∀ (s : Nat) (m : domain_ne) (M : ne)
      (_ : read_ne s m M), read_ne s (d_fst m) (ne_fst M)
  | read_ne_snd : ∀ (s : Nat) (m : domain_ne) (M : ne)
      (_ : read_ne s m M), read_ne s (d_snd m) (ne_snd M)
  | read_ne_eqrec : ∀ (s : Nat) (a : domain) (A : nf) (m1 : domain) (M1 : nf) (m2 : domain) (M2 : nf) (B : exp) (ρ : (Nat → domain)) (b : domain) (B' : nf) (bbr : domain) (BR : exp) (br : domain) (BR' : nf) (n : domain_ne) (N : ne)
      (_ : read_typ s a A)
      (_ : read_nf s (d_dom a m1) M1)
      (_ : read_nf s (d_dom a m2) M2)
      (_ : eval_exp B (extend_env (extend_env (extend_env ρ (d_neut a (d_var s))) (d_neut a (d_var (Nat.succ s)))) (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (Nat.succ s)))) (d_var (Nat.succ (Nat.succ s))))) b)
      (_ : read_typ (Nat.succ (Nat.succ (Nat.succ s))) b B')
      (_ : eval_exp B (extend_env (extend_env (extend_env ρ (d_neut a (d_var s))) (d_neut a (d_var s))) (d_refl (d_neut a (d_var s)))) bbr)
      (_ : eval_exp BR (extend_env ρ (d_neut a (d_var s))) br)
      (_ : read_nf (Nat.succ s) (d_dom bbr br) BR')
      (_ : read_ne s n N), read_ne s (d_eqrec ρ a B BR m1 m2 n) (ne_eqrec A B' BR' M1 M2 N)
inductive read_typ : ∀ (_ : Nat) (_ : domain) (_ : nf), Prop where
  | read_typ_univ : ∀ s i : Nat, read_typ s (d_univ i) (nf_typ i)
  | read_typ_nat : ∀ s : Nat, read_typ s d_nat nf_nat
  | read_typ_pi : ∀ (s : Nat) (a : domain) (A : nf) (B : exp) (ρ : (Nat → domain)) (b : domain) (B' : nf)
      (_ : read_typ s a A)
      (_ : eval_exp B (extend_env ρ (d_neut a (d_var s))) b)
      (_ : read_typ (Nat.succ s) b B'), read_typ s (d_pi a ρ B) (nf_pi A B')
  | read_typ_sigma : ∀ (s : Nat) (a : domain) (A : nf) (B : exp) (ρ : (Nat → domain)) (b : domain) (B' : nf)
      (_ : read_typ s a A)
      (_ : eval_exp B (extend_env ρ (d_neut a (d_var s))) b)
      (_ : read_typ (Nat.succ s) b B'), read_typ s (d_sigma a ρ B) (nf_sigma A B')
  | read_typ_eq : ∀ (s : Nat) (a : domain) (A : nf) (m1 : domain) (M1 : nf) (m2 : domain) (M2 : nf)
      (_ : read_typ s a A)
      (_ : read_nf s (d_dom a m1) M1)
      (_ : read_nf s (d_dom a m2) M2), read_typ s (d_eq a m1 m2) (nf_eq A M1 M2)
  | read_typ_neut : ∀ (s : Nat) (b : domain_ne) (B : ne) (a : domain)
      (_ : read_ne s b B), read_typ s (d_neut a b) (nf_neut B)
end
open read_nf read_ne read_typ

inductive initial_env : ∀ (_ : List exp) (_ : (Nat → domain)), Prop where
  | initial_env_nil : initial_env List.nil empty_env
  | initial_env_cons : ∀ (Γ : List exp) (ρ : (Nat → domain)) (A : exp) (a : domain)
      (_ : initial_env Γ ρ)
      (_ : eval_exp A ρ a), initial_env (List.cons A Γ) (extend_env ρ (d_neut a (d_var (List.length Γ))))
open initial_env

inductive nbe : ∀ (_ : List exp) (_ : exp) (_ : exp) (_ : nf), Prop where
  | nbe_run : ∀ (Γ : List exp) (ρ : (Nat → domain)) (A : exp) (a : domain) (M : exp) (m : domain) (w : nf)
      (_ : initial_env Γ ρ)
      (_ : eval_exp A ρ a)
      (_ : eval_exp M ρ m)
      (_ : read_nf (List.length Γ) (d_dom a m) w), nbe Γ M A w
open nbe

end McTT
