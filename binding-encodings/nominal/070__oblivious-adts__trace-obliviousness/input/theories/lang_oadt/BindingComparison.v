From oadt Require Import lang_oadt.base.
From Stdlib Require Import Strings.String.
From oadt Require Export lang_oadt.NominalSyntax.
Local Open Scope bool_scope.

(* secret=false compares syntax up to renaming. With secret=true, only
   boxed literals and the tag/payload of boxed injections are hidden. *)
Fixpoint compare_raw (secret : bool) (pa pb : atom -> atom) (n : nat) (a b : expr) {struct a} : bool :=
  match a,b with
  | EFVar x, EFVar x' => (String.eqb (pa x) (pb x'))
  | EGVar x, EGVar x' => (String.eqb x x')
  | EUnitT, EUnitT => true
  | EBool l, EBool l' => (Bool.eqb l l')
  | EProd τ1 τ2, EProd τ1' τ2' => (compare_raw secret pa pb n τ1 τ1') && (compare_raw secret pa pb n τ2 τ2')
  | ESum l τ1 τ2, ESum l' τ1' τ2' => (Bool.eqb l l') && (compare_raw secret pa pb n τ1 τ1') && (compare_raw secret pa pb n τ2 τ2')
  | EPi x l τ1 τ2, EPi x' l' τ1' τ2' => (Bool.eqb l l') && (compare_raw secret pa pb n τ1 τ1') && (compare_raw secret (fun z => swap (pa x) (fresh n) (pa z)) (fun z => swap (pb x') (fresh n) (pb z)) (S n) τ2 τ2')
  | EUnitV, EUnitV => true
  | ELit b, ELit b' => (Bool.eqb b b')
  | EAbs x l τ e, EAbs x' l' τ' e' => (Bool.eqb l l') && (compare_raw secret pa pb n τ τ') && (compare_raw secret (fun z => swap (pa x) (fresh n) (pa z)) (fun z => swap (pb x') (fresh n) (pb z)) (S n) e e')
  | EApp e1 e2, EApp e1' e2' => (compare_raw secret pa pb n e1 e1') && (compare_raw secret pa pb n e2 e2')
  | ELet x e1 e2, ELet x' e1' e2' => (compare_raw secret pa pb n e1 e1') && (compare_raw secret (fun z => swap (pa x) (fresh n) (pa z)) (fun z => swap (pb x') (fresh n) (pb z)) (S n) e2 e2')
  | EIte l e0 e1 e2, EIte l' e0' e1' e2' => (Bool.eqb l l') && (compare_raw secret pa pb n e0 e0') && (compare_raw secret pa pb n e1 e1') && (compare_raw secret pa pb n e2 e2')
  | EPair e1 e2, EPair e1' e2' => (compare_raw secret pa pb n e1 e1') && (compare_raw secret pa pb n e2 e2')
  | EProj b e, EProj b' e' => (Bool.eqb b b') && (compare_raw secret pa pb n e e')
  | EInj l b τ e, EInj l' b' τ' e' => (Bool.eqb l l') && (Bool.eqb b b') && (compare_raw secret pa pb n τ τ') && (compare_raw secret pa pb n e e')
  | ECase x y l e0 e1 e2, ECase x' y' l' e0' e1' e2' => (Bool.eqb l l') && (compare_raw secret pa pb n e0 e0') && (compare_raw secret (fun z => swap (pa x) (fresh n) (pa z)) (fun z => swap (pb x') (fresh n) (pb z)) (S n) e1 e1') && (compare_raw secret (fun z => swap (pa y) (fresh n) (pa z)) (fun z => swap (pb y') (fresh n) (pb z)) (S n) e2 e2')
  | EFold X e, EFold X' e' => (String.eqb X X') && (compare_raw secret pa pb n e e')
  | EUnfold X e, EUnfold X' e' => (String.eqb X X') && (compare_raw secret pa pb n e e')
  | ESec e, ESec e' => (compare_raw secret pa pb n e e')
  | ETape e, ETape e' => (compare_raw secret pa pb n e e')
  | EMux e0 e1 e2, EMux e0' e1' e2' => (compare_raw secret pa pb n e0 e0') && (compare_raw secret pa pb n e1 e1') && (compare_raw secret pa pb n e2 e2')
  | EBoxedLit b, EBoxedLit b' => if secret then true else (Bool.eqb b b')
  | EBoxedInj b τ e, EBoxedInj b' τ' e' => if secret then compare_raw false (fun z => z) (fun z => z) n τ τ' else (Bool.eqb b b') && (compare_raw false (fun z => z) (fun z => z) n τ τ') && (compare_raw false (fun z => z) (fun z => z) n e e')
  | _,_ => false end.
Definition alpha (a b : expr) := compare_raw false (fun z => z) (fun z => z) (S (Nat.max (max_name a) (max_name b))) a b = true.
Definition indistinguishable (a b : expr) := compare_raw true (fun z => z) (fun z => z) (S (Nat.max (max_name a) (max_name b))) a b = true.
