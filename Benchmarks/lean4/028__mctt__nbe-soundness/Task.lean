import McTT

namespace McTT
open exp sub ne nf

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

theorem soundness {Γ M A} : wf_exp Γ A M →
    ∃ W, nbe Γ M A W ∧ wf_exp_eq Γ A M (nf_to_exp W) := by sorry

end McTT
