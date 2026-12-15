theory Task
  imports Main
begin

datatype form = Var nat | Omega | Inter form form | Arr form form

(* The relations in the Rocq source are Type-valued. The last argument
   is their derivation, not an additional object-language index. *)
datatype bproof =
    BIdentity | BTrans form bproof bproof | BOmegaRight | BInterLeft1
  | BInterLeft2 | BInterRight | BInter bproof bproof | BArrow bproof bproof
  | BArrowInter | BArrowOmega | BAxiom nat nat

inductive bcd_sub :: "(nat \<Rightarrow> form \<times> form) list \<Rightarrow> form \<Rightarrow> form \<Rightarrow> bproof \<Rightarrow> bool"
  for lax where
  identity: "bcd_sub lax a a BIdentity"
| trans: "bcd_sub lax a b p \<Longrightarrow> bcd_sub lax b c q \<Longrightarrow> bcd_sub lax a c (BTrans b p q)"
| omega_right: "bcd_sub lax a Omega BOmegaRight"
| inter_left1: "bcd_sub lax (Inter a b) a BInterLeft1"
| inter_left2: "bcd_sub lax (Inter a b) b BInterLeft2"
| inter_right: "bcd_sub lax a (Inter a a) BInterRight"
| inter: "bcd_sub lax a c p \<Longrightarrow> bcd_sub lax b d q \<Longrightarrow> bcd_sub lax (Inter a b) (Inter c d) (BInter p q)"
| arrow: "bcd_sub lax c a p \<Longrightarrow> bcd_sub lax b d q \<Longrightarrow> bcd_sub lax (Arr a b) (Arr c d) (BArrow p q)"
| arrow_inter: "bcd_sub lax (Inter (Arr a b) (Arr a c)) (Arr a (Inter b c)) BArrowInter"
| arrow_omega: "bcd_sub lax Omega (Arr Omega Omega) BArrowOmega"
| axiom_rule: "i < length lax \<Longrightarrow> (lax ! i) x = (a,b) \<Longrightarrow> bcd_sub lax a b (BAxiom i x)"

datatype sproof = SIdentity | SOmegaRight | SInterLeft1 sproof | SInterLeft2 sproof
  | SInterRight sproof sproof | SArrowLeft sproof sproof | SArrowRight sproof

inductive sub :: "form list \<Rightarrow> form \<Rightarrow> form \<Rightarrow> sproof \<Rightarrow> bool" where
  identity: "sub [] a a SIdentity"
| omega_right: "sub l a Omega SOmegaRight"
| inter_left1: "sub l a c p \<Longrightarrow> sub l (Inter a b) c (SInterLeft1 p)"
| inter_left2: "sub l a c p \<Longrightarrow> sub l (Inter b a) c (SInterLeft2 p)"
| inter_right: "sub l c a p \<Longrightarrow> sub l c b q \<Longrightarrow> sub l c (Inter a b) (SInterRight p q)"
| arrow_left: "sub [] c a p \<Longrightarrow> sub l b d q \<Longrightarrow> sub (c # l) (Arr a b) d (SArrowLeft p q)"
| arrow_right: "sub (l @ [a]) c b p \<Longrightarrow> sub l c (Arr a b) (SArrowRight p)"

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition to_sequent :: "form \<Rightarrow> form \<Rightarrow> bproof \<Rightarrow> sproof" where
  "to_sequent a b p = SIdentity"

definition to_bcd :: "form \<Rightarrow> form \<Rightarrow> sproof \<Rightarrow> bproof" where
  "to_bcd a b q = BIdentity"

theorem is_bcd_equiv:
  "(\<forall>p. bcd_sub [] a b p \<longrightarrow> sub [] a b (to_sequent a b p)) \<and>
    (\<forall>q. sub [] a b q \<longrightarrow> bcd_sub [] a b (to_bcd a b q))"
  sorry

export_code to_sequent to_bcd checking SML

end
