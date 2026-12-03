Require Import Metalib.Metatheory.
Require Import dqtt_ott beta.

Example spread_order x :
  Step (a_Spread x (a_Tensor a_TmUnit a_Type) (a_Var_f x) a_TyUnit)
       (a_App a_TmUnit a_Type).
Proof.
  replace (a_App a_TmUnit a_Type) with
          (a_App (open_tm_wrt_tm x (a_Var_f x) a_TmUnit) a_Type).
  - apply S_SpreadBeta; repeat constructor.
  - unfold open_tm_wrt_tm; cbn [walk]; destruct (Atom.eq_dec x x); congruence.
Qed.

Example graded_identity x y :
 Typing nil nil (a_Lam x Lin a_Type (a_Var_f x)) (a_Pi y Lin a_Type a_Type).
Proof.
 apply T_lam with (L:=empty) (G2:=nil).
 - intros z Hz; unfold open_tm_wrt_tm; cbn [walk].
   destruct (Atom.eq_dec x x); [apply (T_var nil z a_Type nil); [exact Hz|apply T_type]|congruence].
 - apply T_type.
Qed.

(* The binding in Spread covers the branch but not the scrutinee or the
   result annotation. The inserted y must stay free inside the branch. *)
Example spread_scope x y (Hxy:x <> y) :
  let t:=a_Spread y (a_Var_f x) (a_App (a_Var_f x) (a_Var_f y)) (a_Var_f y) in
  match open_tm_wrt_tm x t (a_Var_f y) with
  | a_Spread z (a_Var_f scrut) (a_App (a_Var_f outer) (a_Var_f inner)) (a_Var_f annot) =>
      scrut=y /\ outer=y /\ inner=z /\ annot=y /\ z<>y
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
Example fresh_for_pi_body (x outer:atom) (H:outer <> x) :
 let b := a_App (a_Var_f x) (a_Var_f outer) in
 ~ AtomSetImpl.In x (remove x (fv_tm_tm b)) /\
   AtomSetImpl.In outer (remove x (fv_tm_tm b)).
Proof. cbn [fv_tm_tm]; split; fsetdec. Qed.

Example right_case_applies_its_branch (x:atom) q :
  Step (a_Case q (a_Inj2 a_TmUnit) a_Type (a_Var_f x) a_TyUnit)
       (a_App (a_Var_f x) a_TmUnit).
Proof. apply S_Case2Beta; repeat constructor. Qed.
