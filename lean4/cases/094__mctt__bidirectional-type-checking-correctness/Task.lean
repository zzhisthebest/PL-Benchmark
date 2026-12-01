import McTT

namespace McTT
open exp sub nf ne domain domain_ne domain_nf

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

mutual
def nf_to_exp (M : nf) : exp :=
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
def ne_to_exp (M : ne) : exp :=
  match M with
  | ne_natrec A MZ MS M => a_natrec (nf_to_exp A) (nf_to_exp MZ) (nf_to_exp MS) (ne_to_exp M)
  | ne_app M N => a_app (ne_to_exp M) (nf_to_exp N)
  | ne_fst M => a_fst (ne_to_exp M)
  | ne_snd M => a_snd (ne_to_exp M)
  | ne_var x => a_var x
  | ne_eqrec A B BR M M' N =>
      a_eqrec (nf_to_exp A) (nf_to_exp B) (nf_to_exp BR) (nf_to_exp M) (nf_to_exp M') (ne_to_exp N)
end

instance : Coe nf exp := ⟨nf_to_exp⟩

inductive nbe_ty : ∀ (_ : List exp) (_ : exp) (_ : nf), Prop where
  | nbe_ty_run : ∀ (Γ : List exp) (ρ : (Nat → domain)) (M : exp) (m : domain) (W : nf)
      (_ : initial_env Γ ρ)
      (_ : eval_exp M ρ m)
      (_ : read_typ (List.length Γ) m W), nbe_ty Γ M W
open nbe_ty

def not_univ_pi_sigma : nf → Prop
  | nf_typ _ | nf_pi _ _ | nf_sigma _ _ => False
  | nf_nat | nf_zero | nf_succ _ | nf_fn _ _ | nf_pair _ _ _ _ | nf_eq _ _ _ | nf_refl _ _ | nf_neut _ => True

inductive alg_subtyping_nf : ∀ (_ : nf) (_ : nf), Prop where
  | asnf_refl : ∀ (A A' : nf)
      (_ : not_univ_pi_sigma A)
      (_ : Eq A A'), alg_subtyping_nf A A'
  | asnf_univ : ∀ (i j : Nat)
      (_ : LE.le i j), alg_subtyping_nf (nf_typ i) (nf_typ j)
  | asnf_pi : ∀ (A B A' B' : nf)
      (_ : Eq A A')
      (_ : alg_subtyping_nf B B'), alg_subtyping_nf (nf_pi A B) (nf_pi A' B')
  | asnf_sigma : ∀ (A B A' B' : nf)
      (_ : Eq A A')
      (_ : alg_subtyping_nf B B'), alg_subtyping_nf (nf_sigma A B) (nf_sigma A' B')
open alg_subtyping_nf

inductive alg_subtyping : ∀ (_ : List exp) (_ : exp) (_ : exp), Prop where
  | alg_subtyp_run : ∀ (Γ : List exp) (A B : exp) (A' B' : nf)
      (_ : nbe_ty Γ A A')
      (_ : nbe_ty Γ B B')
      (_ : alg_subtyping_nf A' B'), alg_subtyping Γ A B
open alg_subtyping

mutual
inductive alg_type_check : ∀ (_ : List exp) (_ : exp) (_ : exp), Prop where
  | atc_ati : ∀ (Γ : List exp) (A : nf) (M B : exp)
      (_ : alg_type_infer Γ A M)
      (_ : alg_subtyping Γ A B), alg_type_check Γ B M
inductive alg_type_infer : ∀ (_ : List exp) (_ : nf) (_ : exp), Prop where
  | ati_typ : ∀ (Γ : List exp) (i : Nat), alg_type_infer Γ (nf_typ (Nat.succ i)) (a_typ i)
  | ati_nat : ∀ Γ : List exp, alg_type_infer Γ (nf_typ 0) a_nat
  | ati_zero : ∀ Γ : List exp, alg_type_infer Γ nf_nat a_zero
  | ati_succ : ∀ (Γ : List exp) (M : exp)
      (_ : alg_type_check Γ a_nat M), alg_type_infer Γ nf_nat (a_succ M)
  | ati_natrec : ∀ (Γ : List exp) (i : Nat) (A MZ MS M : exp) (B : nf)
      (_ : alg_type_infer (List.cons a_nat Γ) (nf_typ i) A)
      (_ : alg_type_check Γ (a_sub A (a_extend a_id a_zero)) MZ)
      (_ : alg_type_check (List.cons A (List.cons a_nat Γ)) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS)
      (_ : alg_type_check Γ a_nat M)
      (_ : nbe_ty Γ (a_sub A (a_extend a_id M)) B), alg_type_infer Γ B (a_natrec A MZ MS M)
  | ati_pi : ∀ (Γ : List exp) (i : Nat) (A : exp) (j : Nat) (B : exp)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_infer (List.cons A Γ) (nf_typ j) B), alg_type_infer Γ (nf_typ (Nat.max i j)) (a_pi A B)
  | ati_fn : ∀ (Γ : List exp) (i : Nat) (A : exp) (B : nf) (M : exp) (C : nf)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_infer (List.cons A Γ) B M)
      (_ : nbe_ty Γ A C), alg_type_infer Γ (nf_pi C B) (a_fn A M)
  | ati_app : ∀ (Γ : List exp) (A B : nf) (M N : exp) (C : nf)
      (_ : alg_type_infer Γ (nf_pi A B) M)
      (_ : alg_type_check Γ A N)
      (_ : nbe_ty Γ (a_sub B (a_extend a_id N)) C), alg_type_infer Γ C (a_app M N)
  | ati_sigma : ∀ (Γ : List exp) (i : Nat) (A : exp) (j : Nat) (B : exp)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_infer (List.cons A Γ) (nf_typ j) B), alg_type_infer Γ (nf_typ (Nat.max i j)) (a_sigma A B)
  | ati_pair : ∀ (Γ : List exp) (i : Nat) (A : exp) (j : Nat) (B M1 M2 : exp) (A' C : nf)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_infer (List.cons A Γ) (nf_typ j) B)
      (_ : alg_type_check Γ A M1)
      (_ : alg_type_check Γ (a_sub B (a_extend a_id M1)) M2)
      (_ : nbe_ty Γ A A')
      (_ : nbe_ty (List.cons A Γ) B C), alg_type_infer Γ (nf_sigma A' C) (a_pair M1 A M2 B)
  | ati_fst : ∀ (Γ : List exp) (A B : nf) (M : exp)
      (_ : alg_type_infer Γ (nf_sigma A B) M), alg_type_infer Γ A (a_fst M)
  | ati_snd : ∀ (Γ : List exp) (A B : nf) (M : exp) (C : nf)
      (_ : alg_type_infer Γ (nf_sigma A B) M)
      (_ : nbe_ty Γ (a_sub B (a_extend a_id (a_fst M))) C), alg_type_infer Γ C (a_snd M)
  | ati_eq : ∀ (Γ : List exp) (i : Nat) (A M1 M2 : exp)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_check Γ A M1)
      (_ : alg_type_check Γ A M2), alg_type_infer Γ (nf_typ i) (a_eq A M1 M2)
  | ati_refl : ∀ (Γ : List exp) (i : Nat) (A M : exp) (C N : nf)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_check Γ A M)
      (_ : nbe_ty Γ A C)
      (_ : nbe Γ M A N), alg_type_infer Γ (nf_eq C N N) (a_refl A M)
  | ati_eqrec : ∀ (Γ : List exp) (i : Nat) (A M1 M2 : exp) (j : Nat) (B BR N : exp) (C : nf)
      (_ : alg_type_infer Γ (nf_typ i) A)
      (_ : alg_type_check Γ A M1)
      (_ : alg_type_check Γ A M2)
      (_ : alg_type_infer (List.cons (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (List.cons (a_sub A a_weaken) (List.cons A Γ))) (nf_typ j) B)
      (_ : alg_type_check (List.cons A Γ) (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) BR)
      (_ : alg_type_check Γ (a_eq A M1 M2) N)
      (_ : nbe_ty Γ (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) C), alg_type_infer Γ C (a_eqrec A B BR M1 M2 N)
  | ati_vlookup : ∀ (x : Nat) (A : exp) (Γ : List exp) (B : nf)
      (_ : ctx_lookup x A Γ)
      (_ : nbe_ty Γ A B), alg_type_infer Γ B (a_var x)
end
open alg_type_check alg_type_infer

inductive user_exp : ∀ _ : exp, Prop where
  | user_exp_typ : ∀ i : Nat, user_exp (a_typ i)
  | user_exp_nat : user_exp a_nat
  | user_exp_zero : user_exp a_zero
  | user_exp_succ : ∀ (M : exp)
      (_ : user_exp M), user_exp (a_succ M)
  | user_exp_natrec : ∀ (A MZ MS M : exp)
      (_ : user_exp A)
      (_ : user_exp MZ)
      (_ : user_exp MS)
      (_ : user_exp M), user_exp (a_natrec A MZ MS M)
  | user_exp_pi : ∀ (A B : exp)
      (_ : user_exp A)
      (_ : user_exp B), user_exp (a_pi A B)
  | user_exp_fn : ∀ (A M : exp)
      (_ : user_exp A)
      (_ : user_exp M), user_exp (a_fn A M)
  | user_exp_app : ∀ (M N : exp)
      (_ : user_exp M)
      (_ : user_exp N), user_exp (a_app M N)
  | user_exp_sigma : ∀ (A B : exp)
      (_ : user_exp A)
      (_ : user_exp B), user_exp (a_sigma A B)
  | user_exp_pair : ∀ (M A N B : exp)
      (_ : user_exp M)
      (_ : user_exp A)
      (_ : user_exp N)
      (_ : user_exp B), user_exp (a_pair M A N B)
  | user_exp_fst : ∀ (M : exp)
      (_ : user_exp M), user_exp (a_fst M)
  | user_exp_snd : ∀ (M : exp)
      (_ : user_exp M), user_exp (a_snd M)
  | user_exp_eq : ∀ (A M1 M2 : exp)
      (_ : user_exp A)
      (_ : user_exp M1)
      (_ : user_exp M2), user_exp (a_eq A M1 M2)
  | user_exp_refl : ∀ (A M : exp)
      (_ : user_exp A)
      (_ : user_exp M), user_exp (a_refl A M)
  | user_exp_eqrec : ∀ (A B BR M1 M2 N : exp)
      (_ : user_exp A)
      (_ : user_exp B)
      (_ : user_exp BR)
      (_ : user_exp M1)
      (_ : user_exp M2)
      (_ : user_exp N), user_exp (a_eqrec A B BR M1 M2 N)
  | user_exp_vlookup : ∀ x : Nat, user_exp (a_var x)
open user_exp


theorem alg_type_check_sound {Γ i A M} : alg_type_check Γ A M → wf_ctx Γ →
    wf_exp Γ (a_typ i) A → wf_exp Γ A M := by sorry

theorem alg_type_check_complete {Γ A M} : user_exp M → wf_exp Γ A M → alg_type_check Γ A M := by sorry

end McTT
