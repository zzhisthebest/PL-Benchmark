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
Definition shadow (env : atom -> expr) (x y : atom) : atom -> expr :=
  fun z => if String.eqb z x then EFVar y else env z.

(* The original opening treats boxed injections as opaque runtime data. *)
Fixpoint walk (env : atom -> expr) (n : nat) (t : expr) : expr :=
  match t with
  | EFVar x => env x
  | EGVar x => EGVar x
  | EUnitT => EUnitT
  | EBool l => EBool l
  | EProd τ1 τ2 => EProd (walk env n τ1) (walk env n τ2)
  | ESum l τ1 τ2 => ESum l (walk env n τ1) (walk env n τ2)
  | EPi x l τ1 τ2 => EPi (fresh n) l (walk env n τ1) (walk (shadow env x (fresh n)) (S n) τ2)
  | EUnitV => EUnitV
  | ELit b => ELit b
  | EAbs x l τ e => EAbs (fresh n) l (walk env n τ) (walk (shadow env x (fresh n)) (S n) e)
  | EApp e1 e2 => EApp (walk env n e1) (walk env n e2)
  | ELet x e1 e2 => ELet (fresh n) (walk env n e1) (walk (shadow env x (fresh n)) (S n) e2)
  | EIte l e0 e1 e2 => EIte l (walk env n e0) (walk env n e1) (walk env n e2)
  | EPair e1 e2 => EPair (walk env n e1) (walk env n e2)
  | EProj b e => EProj b (walk env n e)
  | EInj l b τ e => EInj l b (walk env n τ) (walk env n e)
  | ECase x y l e0 e1 e2 => ECase (fresh n) (fresh n) l (walk env n e0) (walk (shadow env x (fresh n)) (S n) e1) (walk (shadow env y (fresh n)) (S n) e2)
  | EFold X e => EFold X (walk env n e)
  | EUnfold X e => EUnfold X (walk env n e)
  | ESec e => ESec (walk env n e)
  | ETape e => ETape (walk env n e)
  | EMux e0 e1 e2 => EMux (walk env n e0) (walk env n e1) (walk env n e2)
  | EBoxedLit b => EBoxedLit b
  | EBoxedInj b τ e => t
  end.
Definition subst (x : atom) (arg body : expr) : expr :=
  walk (fun y => if String.eqb y x then arg else EFVar y)
       (S (Nat.max (max_name arg) (max_name body))) body.
