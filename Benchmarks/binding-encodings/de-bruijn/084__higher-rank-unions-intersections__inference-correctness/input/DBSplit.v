Require Export DBWork.
Require Import Metalib.Metatheory.

Fixpoint awl_app (Γ1 Γ2 : aworklist) :=
  match Γ1 with
    | aworklist_empty => Γ2
    | aworklist_cons_var Γ1' X b => aworklist_cons_var (awl_app Γ1' Γ2) X b
    | aworklist_cons_work Γ1' w => aworklist_cons_work (awl_app Γ1' Γ2) w
  end.


Fixpoint mentions_index (i : nat) (A : typ) : bool :=
  match A with
  | typ_index j => Nat.eqb i j
  | typ_all B => mentions_index (S i) B
  | typ_arrow B C | typ_union B C | typ_intersection B C =>
      orb (mentions_index i B) (mentions_index i C)
  | _ => false
  end.

Fixpoint mentions_unknown (X : typvar) (A : typ) : bool :=
  match A with
  | typ_unknown Y => if eq_var X Y then true else false
  | typ_all B => mentions_unknown X B
  | typ_arrow B C | typ_union B C | typ_intersection B C =>
      orb (mentions_unknown X B) (mentions_unknown X C)
  | _ => false
  end.

(* Used only after checking that slot zero is absent. *)
Definition lower := rename Nat.pred.

Inductive aworklist_subst : aworklist -> typvar -> typ -> aworklist -> aworklist -> Prop :=
  | a_ws__stop : forall Γ X A ,
      aworklist_subst (aworklist_cons_var Γ X (abind_etvar_empty)) X A Γ aworklist_empty
  | a_ws__var_stay : forall Γ X Y A B Γ1 Γ2,
      aworklist_subst Γ X A Γ1 Γ2 ->
      aworklist_subst (aworklist_cons_var Γ Y (abind_var_typ B)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_var_typ B))
  | a_ws__tvar_stay : forall Γ X Y A Γ1 Γ2,
      aworklist_subst Γ X (lower A) Γ1 Γ2 ->
      Y <> X ->
      mentions_index 0 A = false ->
      aworklist_subst (aworklist_cons_var Γ Y (abind_tvar_empty)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_tvar_empty))
  | a_ws__stvar_stay : forall Γ X Y A Γ1 Γ2,
      aworklist_subst Γ X (lower A) Γ1 Γ2 ->
      Y <> X ->
      mentions_index 0 A = false ->
      aworklist_subst (aworklist_cons_var Γ Y (abind_stvar_empty)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_stvar_empty))
  | a_ws__work_stay : forall Γ X A w Γ1 Γ2,
      aworklist_subst Γ X A Γ1 Γ2 ->
      aworklist_subst (aworklist_cons_work Γ w) X A  Γ1 (aworklist_cons_work Γ2 w)
  | a_ws__etvar_stay : forall Γ X Y A Γ1 Γ2,
      aworklist_subst Γ X A Γ1 Γ2 ->
      Y <> X ->
      mentions_unknown Y A = false ->
      aworklist_subst (aworklist_cons_var Γ Y (abind_etvar_empty)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_etvar_empty))
  | a_ws__etvar_move : forall Γ1 Γ2 X Y A  Γ'1 Γ'2,
      aworklist_subst (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty)) X A Γ'1 Γ'2 ->
      Y <> X ->
      mentions_unknown Y A = true ->
      aworklist_subst (aworklist_cons_var (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) Y (abind_etvar_empty)) X A Γ'1 Γ'2.

(* A is supplied at the top of the full worklist. A successful split has
   ruled out references to every intervening lexical binder. Rebase A at
   the split before traversing the suffix, then reattach the prefix. *)
Definition resume_solution (X : typvar) (A : typ) (prefix suffix : aworklist) :=
  let base := rename (fun i => Nat.sub i (width suffix)) A in
  awl_app (subst_typ_in_aworklist base X suffix) prefix.
