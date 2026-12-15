From oadt Require Import lang_oadt.base.
From Stdlib Require Import Strings.String Strings.Ascii.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Open Scope type_scope.

Notation olabel := bool (only parsing).

Notation LObliv := true (only parsing).

Notation LPub := false (only parsing).

Notation llabel := bool (only parsing).

Notation LLeak := true (only parsing).

Notation LSafe := false (only parsing).

Inductive expr :=

| EFVar (x : atom)

| EGVar (x : atom)

| EUnitT

| EBool (l : olabel)
| EProd (τ1 τ2 : expr)

| ESum (l : olabel) (τ1 τ2 : expr)

| EPi (x : atom) (l : llabel) (τ1 τ2: expr)

| EUnitV
| ELit (b : bool)

| EAbs (x : atom) (l : llabel) (τ e : expr)

| EApp (e1 e2 : expr)

| ELet (x : atom) (e1 e2 : expr)

| EIte (l : olabel) (e0 e1 e2 : expr)

| EPair (e1 e2 : expr)
| EProj (b : bool) (e : expr)

| EInj (l : olabel) (b : bool) (τ e : expr)

| ECase (x y : atom) (l : olabel) (e0 : expr) (e1 : expr) (e2 : expr)

| EFold (X : atom) (e : expr)
| EUnfold (X : atom) (e : expr)

| ESec (e : expr)

| ETape (e : expr)

| EMux (e0 e1 e2 : expr)

| EBoxedLit (b : bool)
| EBoxedInj (b : bool) (τ e : expr)
.

Definition lexpr := (llabel * expr).

Variant gdef :=
| DADT (e : expr)
| DFun (T : lexpr) (e : expr)
| DOADT (x : atom) (τ e : expr)
.

Notation gctx := (amap gdef).
(* Globally named definitions and lexical variables are separate namespaces.
   The fresh supply is longer than any name in the term or the argument. *)
Fixpoint max_name (t : expr) : nat :=
  match t with
  | EFVar x => Nat.max (String.length x) (0)
  | EGVar x => Nat.max (String.length x) (0)
  | EUnitT => 0
  | EBool l => 0
  | EProd τ1 τ2 => Nat.max (max_name τ2) (Nat.max (max_name τ1) (0))
  | ESum l τ1 τ2 => Nat.max (max_name τ2) (Nat.max (max_name τ1) (0))
  | EPi x l τ1 τ2 => Nat.max (max_name τ2) (Nat.max (max_name τ1) (Nat.max (String.length x) (0)))
  | EUnitV => 0
  | ELit b => 0
  | EAbs x l τ e => Nat.max (max_name e) (Nat.max (max_name τ) (Nat.max (String.length x) (0)))
  | EApp e1 e2 => Nat.max (max_name e2) (Nat.max (max_name e1) (0))
  | ELet x e1 e2 => Nat.max (max_name e2) (Nat.max (max_name e1) (Nat.max (String.length x) (0)))
  | EIte l e0 e1 e2 => Nat.max (max_name e2) (Nat.max (max_name e1) (Nat.max (max_name e0) (0)))
  | EPair e1 e2 => Nat.max (max_name e2) (Nat.max (max_name e1) (0))
  | EProj b e => Nat.max (max_name e) (0)
  | EInj l b τ e => Nat.max (max_name e) (Nat.max (max_name τ) (0))
  | ECase x y l e0 e1 e2 => Nat.max (max_name e2) (Nat.max (max_name e1) (Nat.max (max_name e0) (Nat.max (String.length y) (Nat.max (String.length x) (0)))))
  | EFold X e => Nat.max (max_name e) (Nat.max (String.length X) (0))
  | EUnfold X e => Nat.max (max_name e) (Nat.max (String.length X) (0))
  | ESec e => Nat.max (max_name e) (0)
  | ETape e => Nat.max (max_name e) (0)
  | EMux e0 e1 e2 => Nat.max (max_name e2) (Nat.max (max_name e1) (Nat.max (max_name e0) (0)))
  | EBoxedLit b => 0
  | EBoxedInj b τ e => Nat.max (max_name e) (Nat.max (max_name τ) (0))
  end.

Fixpoint fresh (n : nat) : atom :=
  match n with 0 => EmptyString | S j => String "a"%char (fresh j) end.
Definition swap (a b z : atom) : atom :=
  if String.eqb z a then b else if String.eqb z b then a else z.

(* Defer swaps to variable occurrences; global names do not participate.
   A fresh atom at each nested binder is outside both the original body and arg. *)
Fixpoint descend (x0 : atom) (arg : expr) (perm : atom -> atom) (n : nat) (t : expr) : expr :=
  match t with
  | EFVar x => if String.eqb (perm x) x0 then arg else EFVar (perm x)
  | EGVar x => EGVar x
  | EUnitT => EUnitT
  | EBool l => EBool l
  | EProd τ1 τ2 => EProd (descend x0 arg perm n τ1) (descend x0 arg perm n τ2)
  | ESum l τ1 τ2 => ESum l (descend x0 arg perm n τ1) (descend x0 arg perm n τ2)
  | EPi x l τ1 τ2 => EPi (fresh n) l (descend x0 arg perm n τ1) (descend x0 arg (fun z => swap (perm x) (fresh n) (perm z)) (S n) τ2)
  | EUnitV => EUnitV
  | ELit b => ELit b
  | EAbs x l τ e => EAbs (fresh n) l (descend x0 arg perm n τ) (descend x0 arg (fun z => swap (perm x) (fresh n) (perm z)) (S n) e)
  | EApp e1 e2 => EApp (descend x0 arg perm n e1) (descend x0 arg perm n e2)
  | ELet x e1 e2 => ELet (fresh n) (descend x0 arg perm n e1) (descend x0 arg (fun z => swap (perm x) (fresh n) (perm z)) (S n) e2)
  | EIte l e0 e1 e2 => EIte l (descend x0 arg perm n e0) (descend x0 arg perm n e1) (descend x0 arg perm n e2)
  | EPair e1 e2 => EPair (descend x0 arg perm n e1) (descend x0 arg perm n e2)
  | EProj b e => EProj b (descend x0 arg perm n e)
  | EInj l b τ e => EInj l b (descend x0 arg perm n τ) (descend x0 arg perm n e)
  | ECase x y l e0 e1 e2 => ECase (fresh n) (fresh n) l (descend x0 arg perm n e0) (descend x0 arg (fun z => swap (perm x) (fresh n) (perm z)) (S n) e1) (descend x0 arg (fun z => swap (perm y) (fresh n) (perm z)) (S n) e2)
  | EFold X e => EFold X (descend x0 arg perm n e)
  | EUnfold X e => EUnfold X (descend x0 arg perm n e)
  | ESec e => ESec (descend x0 arg perm n e)
  | ETape e => ETape (descend x0 arg perm n e)
  | EMux e0 e1 e2 => EMux (descend x0 arg perm n e0) (descend x0 arg perm n e1) (descend x0 arg perm n e2)
  | EBoxedLit b => EBoxedLit b
  | EBoxedInj b τ e => t
  end.
Definition subst (x : atom) (arg body : expr) : expr :=
  descend x arg (fun z => z)
       (S (Nat.max (String.length x) (Nat.max (max_name arg) (max_name body)))) body.
