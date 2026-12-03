Require Import Metalib.Metatheory.
Require Import Qual.typing.

(* A case arm is already a function, not a binder. The step selects it
   and applies it to the payload, preserving both free names. *)
Example case_does_not_bind (p:grade) (x y:tmvar) :
  Step (a_Case p (a_Inj1 (a_Var_f x)) (a_Var_f y) a_TmUnit)
       (a_App (a_Var_f y) p (a_Var_f x)).
Proof. apply S_Case1Beta; constructor. Qed.
Print Assumptions case_does_not_bind.

(* The first projection survives a different inner name, and the second
   projection is still passed as an argument rather than substituted here. *)
Example first_of_weak_pair (x y:atom) (Hxy:x <> y) :
  let branch := a_Abs q_Bot y a_TyUnit (a_Var_f x) in
  let first := a_TmUnit in let second := a_Inj1 a_TmUnit in
  exists z, let mid := a_App (a_Abs q_Bot z a_TyUnit first) q_Bot second in
    Step (a_LetPair q_Bot x (a_WPair first q_Bot second) branch) mid /\ Step mid first.
Proof.
  cbv zeta.
  set (branch := a_Abs q_Bot y a_TyUnit (a_Var_f x)).
  set (L := add x (union (names branch) (names a_TmUnit))).
  exists (proj1_sig (atom_fresh L)).
  assert (Hb : open_tm_wrt_tm x branch a_TmUnit = a_Abs q_Bot (proj1_sig (atom_fresh L)) a_TyUnit a_TmUnit).
  { unfold open_tm_wrt_tm; fold L; unfold branch.
    lazy beta iota zeta delta [walk swap_atom].
    destruct (atom_fresh L) as [z Hz].
    assert (z <> x) by (intro; subst; unfold L in Hz; fsetdec).
    cbn [proj1_sig]; repeat match goal with
      | |- context [Atom.eq_dec ?a ?b] => destruct (Atom.eq_dec a b); cbn [proj1_sig] in *
      | H : context [Atom.eq_dec ?a ?b] |- _ => destruct (Atom.eq_dec a b); cbn [proj1_sig] in *
      end; congruence. }
  split.
  - rewrite <- Hb; apply S_LetPairBeta; unfold branch; repeat constructor.
  - change (Step (a_App (a_Abs q_Bot (proj1_sig (atom_fresh L)) a_TyUnit a_TmUnit) q_Bot (a_Inj1 a_TmUnit))
                 (open_tm_wrt_tm (proj1_sig (atom_fresh L)) a_TmUnit (a_Inj1 a_TmUnit))).
    apply S_Beta; repeat constructor.
Qed.

Example dependent_instantiation p (x y:atom) (Hxy:x <> y) :
  let body := a_Pi p y (a_Var_f x) (a_App (a_Var_f x) p (a_Var_f y)) in
  match open_tm_wrt_tm x body (a_Var_f y) with
  | a_Pi _ z (a_Var_f domain) (a_App (a_Var_f outer) _ (a_Var_f inner)) =>
      domain = y /\ outer = y /\ inner = z /\ z <> y
  | _ => False
  end.
Proof.
  cbv zeta; unfold open_tm_wrt_tm; lazy beta iota zeta delta [walk swap_atom].
  match goal with |- context [atom_fresh ?s] =>
    destruct (atom_fresh s) as [z Hz];
    assert (z <> x) by (intro; subst; cbn [names] in Hz; fsetdec);
    assert (z <> y) by (intro; subst; cbn [names] in Hz; fsetdec)
  end.
  cbn [proj1_sig]; repeat match goal with
    | |- context [Atom.eq_dec ?a ?b] => destruct (Atom.eq_dec a b); cbn [proj1_sig] in *
    | H : context [Atom.eq_dec ?a ?b] |- _ => destruct (Atom.eq_dec a b); cbn [proj1_sig] in *
    end; intuition congruence.
Qed.
