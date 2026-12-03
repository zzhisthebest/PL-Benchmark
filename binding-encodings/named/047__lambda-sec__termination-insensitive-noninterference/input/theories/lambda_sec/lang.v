From logrel_ifc.prelude Require Export base.

From stdpp Require Import gmap countable.

Module lambda_sec.

Inductive binop := Add | Sub | Mult | Eq | Le | Lt.

Record loc := { loc_car : Z }.

Global Instance loc_eq_decision : EqDecision loc := ltac:(solve_decision).

Global Instance loc_countable : Countable loc :=
  ltac:(apply (inj_countable' loc_car (λ i, {| loc_car := i |})); intros []; done).

Inductive expr :=
  | Var (x : nat)
  | Lam (x : nat) (e : expr)
  | App (e1 e2 : expr)
  | LetIn (e1 : expr) (x : nat) (e2 : expr)
  | Seq (e1 e2 : expr)

  | Unit
  | Bool (b : bool)
  | Nat (n : nat)
  | BinOp (op : binop) (e1 e2 : expr)
  | If (e0 e1 e2 : expr)

  | Pair (e1 e2 : expr)
  | Proj1 (e : expr)
  | Proj2 (e : expr)

  | InjL (e : expr)
  | InjR (e : expr)
  | Case (e0 : expr) (x : nat) (e1 : expr) (y : nat) (e2 : expr)

  | Loc (l : loc)
  | Alloc (e : expr)
  | Store (e1 e2 : expr)
  | Load (e : expr)

  | TLam (e : expr)
  | TApp (e : expr)

  | TLLam (e : expr)
  | TLApp (e : expr)

  | Pack (e : expr)
  | Unpack (e1 : expr) (x : nat) (e2 : expr)

  | Fold (e : expr)
  | Unfold (e : expr)
  .

Fixpoint largest (e : expr) : nat := match e with
  | Var x => (Nat.max 0%nat x)
  | Lam x a => (Nat.max (Nat.max 0%nat x) (largest a))
  | App a b => (Nat.max (Nat.max 0%nat (largest a)) (largest b))
  | LetIn a x b => (Nat.max (Nat.max (Nat.max 0%nat (largest a)) x) (largest b))
  | Seq a b => (Nat.max (Nat.max 0%nat (largest a)) (largest b))
  | Unit => 0%nat
  | Bool b => 0%nat
  | Nat n => 0%nat
  | BinOp op a b => (Nat.max (Nat.max 0%nat (largest a)) (largest b))
  | If a b c => (Nat.max (Nat.max (Nat.max 0%nat (largest a)) (largest b)) (largest c))
  | Pair a b => (Nat.max (Nat.max 0%nat (largest a)) (largest b))
  | Proj1 a => (Nat.max 0%nat (largest a))
  | Proj2 a => (Nat.max 0%nat (largest a))
  | InjL a => (Nat.max 0%nat (largest a))
  | InjR a => (Nat.max 0%nat (largest a))
  | Case a x b y c => (Nat.max (Nat.max (Nat.max (Nat.max (Nat.max 0%nat (largest a)) x) (largest b)) y) (largest c))
  | Loc l => 0%nat
  | Alloc a => (Nat.max 0%nat (largest a))
  | Store a b => (Nat.max (Nat.max 0%nat (largest a)) (largest b))
  | Load a => (Nat.max 0%nat (largest a))
  | TLam a => (Nat.max 0%nat (largest a))
  | TApp a => (Nat.max 0%nat (largest a))
  | TLLam a => (Nat.max 0%nat (largest a))
  | TLApp a => (Nat.max 0%nat (largest a))
  | Pack a => (Nat.max 0%nat (largest a))
  | Unpack a x b => (Nat.max (Nat.max (Nat.max 0%nat (largest a)) x) (largest b))
  | Fold a => (Nat.max 0%nat (largest a))
  | Unfold a => (Nat.max 0%nat (largest a))
  end.

(* Rebuild under a simultaneous replacement. Binders get unused names,
   so a free name in a replacement cannot be captured. *)
Fixpoint walk (fresh : nat) (f : nat -> expr) (e : expr) : expr := match e with
  | Var x => f x
  | Lam x a => Lam fresh (walk (S fresh) (fun z => if Nat.eqb z x then Var fresh else f z) a)
  | App a b => App (walk fresh f a) (walk fresh f b)
  | LetIn a x b => LetIn (walk fresh f a) fresh (walk (S fresh) (fun z => if Nat.eqb z x then Var fresh else f z) b)
  | Seq a b => Seq (walk fresh f a) (walk fresh f b)
  | Unit => Unit
  | Bool b => Bool b
  | Nat n => Nat n
  | BinOp op a b => BinOp op (walk fresh f a) (walk fresh f b)
  | If a b c => If (walk fresh f a) (walk fresh f b) (walk fresh f c)
  | Pair a b => Pair (walk fresh f a) (walk fresh f b)
  | Proj1 a => Proj1 (walk fresh f a)
  | Proj2 a => Proj2 (walk fresh f a)
  | InjL a => InjL (walk fresh f a)
  | InjR a => InjR (walk fresh f a)
  | Case a x b y c => Case (walk fresh f a) fresh (walk (S fresh) (fun z => if Nat.eqb z x then Var fresh else f z) b) fresh (walk (S fresh) (fun z => if Nat.eqb z y then Var fresh else f z) c)
  | Loc l => Loc l
  | Alloc a => Alloc (walk fresh f a)
  | Store a b => Store (walk fresh f a) (walk fresh f b)
  | Load a => Load (walk fresh f a)
  | TLam a => TLam (walk fresh f a)
  | TApp a => TApp (walk fresh f a)
  | TLLam a => TLLam (walk fresh f a)
  | TLApp a => TLApp (walk fresh f a)
  | Pack a => Pack (walk fresh f a)
  | Unpack a x b => Unpack (walk fresh f a) fresh (walk (S fresh) (fun z => if Nat.eqb z x then Var fresh else f z) b)
  | Fold a => Fold (walk fresh f a)
  | Unfold a => Unfold (walk fresh f a)
  end.
Definition subst_name x u e :=
  walk (S (Nat.max (largest e) (largest u)))
       (fun z => if Nat.eqb z x then u else Var z) e.
Definition alpha e u :=
  let fresh := S (Nat.max (largest e) (largest u)) in
  walk fresh Var e = walk fresh Var u.

Inductive val :=
  | UnitV
  | BoolV (b : bool)
  | NatV (n : nat)
  | LamV (x : nat) (e : expr)
  | TLamV (e : expr)
  | TLLamV (e : expr)
  | PairV (l r: val)
  | InjLV (v: val)
  | InjRV (v: val)
  | LocV (l : loc)
  | FoldV (v : val)
  | PackV (v : val).

Fixpoint of_val (v : val) : expr :=
    match v with
    | UnitV => Unit
    | BoolV b => Bool b
    | NatV n => Nat n
    | LamV x e => Lam x e
    | TLamV e => TLam e
    | TLLamV e => TLLam e
    | PairV v1 v2 => Pair (of_val v1) (of_val v2)
    | InjLV v => InjL (of_val v)
    | InjRV v => InjR (of_val v)
    | LocV l => Loc l
    | FoldV v => Fold (of_val v)
    | PackV v => Pack (of_val v)
    end.

Notation "# v" := (of_val v) (at level 20).

Definition binop_eval (op : binop) (a b : nat) : val :=
    match op with
    | Add => NatV (a + b)
    | Sub => NatV (a - b)
    | Mult => NatV (a * b)
    | Eq => BoolV $ bool_decide (a = b)
    | Le => BoolV $ bool_decide (a ≤ b)
    | Lt => BoolV $ bool_decide (a < b)
    end.

Fixpoint to_val (e : expr) : option val :=
    match e with
    | Unit => Some UnitV
    | Bool b => Some $ BoolV b
    | Nat n => Some $ NatV n
    | Lam x e => Some $ LamV x e
    | TLam e => Some $ TLamV e
    | TLLam e => Some $ TLLamV e
    | Pair e1 e2 => v1 ← to_val e1; v2 ← to_val e2; Some $ PairV v1 v2
    | InjL e => InjLV <$> to_val e
    | InjR e => InjRV <$> to_val e
    | Loc l => Some $ LocV l
    | Fold e => v ← to_val e; Some (FoldV v)
    | Pack e => v ← to_val e; Some (PackV v)
    | _ => None
    end.

Inductive ectx_item :=
  | AppLCtx (e2 : expr)
  | AppRCtx (v1 : val)
  | LetInCtx (x : nat) (e2 : expr)
  | SeqCtx (e2 : expr)
  | TAppCtx
  | TLAppCtx
  | BinOpLCtx (op : binop) (e2 : expr)
  | BinOpRCtx (op : binop) (v1 : val)
  | IfCtx (e1 : {bind expr}) (e2 : {bind expr})
  | PairLCtx (e2 : expr)
  | PairRCtx (v1 : val)
  | InjLCtx | InjRCtx
  | Proj1Ctx | Proj2Ctx
  | CaseCtx (x : nat) (e1 : expr) (y : nat) (e2 : expr)
  | AllocCtx | LoadCtx
  | StoreLCtx (e2 : expr)
  | StoreRCtx (v1 : val)
  | FoldCtx
  | UnfoldCtx
  | PackCtx
  | UnpackCtx (x : nat) (e : expr)
  .

Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
    match Ki with
    | AppLCtx e2 => App e e2
    | AppRCtx v1 => App (# v1) e
    | LetInCtx x e2 => LetIn e x e2
    | SeqCtx e2 => Seq e e2
    | TAppCtx => TApp e
    | TLAppCtx => TLApp e
    | BinOpLCtx op e2 => BinOp op e e2
    | BinOpRCtx op v1 => BinOp op (# v1) e
    | IfCtx e1 e2 => If e e1 e2
    | PairLCtx e2 => Pair e e2
    | PairRCtx v1 => Pair (# v1) e
    | InjLCtx => InjL e | InjRCtx => InjR e
    | Proj1Ctx => Proj1 e | Proj2Ctx => Proj2 e
    | CaseCtx x e1 y e2 => Case e x e1 y e2
    | AllocCtx => Alloc e
    | LoadCtx => Load e
    | StoreLCtx e2 => Store e e2
    | StoreRCtx v1 => Store (# v1) e
    | FoldCtx => Fold e
    | UnfoldCtx => Unfold e
    | PackCtx => Pack e
    | UnpackCtx x e' => Unpack e x e'
    end.

Definition state : Type := gmap loc val.

Inductive head_step : expr → state → list Empty_set → expr → state → list expr → Prop :=

  | BetaS x e1 e2 v2 σ :
      to_val e2 = Some v2 →
      head_step (App (Lam x e1) e2) σ [] (subst_name x e2 e1) σ []

  | TBeta e σ :
      head_step (TApp (TLam e)) σ [] e σ []

  | LetInBetaS x e1 e2 v2 σ :
      to_val e1 = Some v2 →
      head_step (LetIn e1 x e2) σ [] (subst_name x e1 e2) σ []

  | SeqBetaS e1 e2 v2 σ :
      to_val e1 = Some v2 →
      head_step (Seq e1 e2) σ [] e2 σ []

  | LBeta e σ :
      head_step (TLApp (TLLam e)) σ [] e σ []

  | BinOpS op n1 n2 σ :
      head_step (BinOp op (Nat n1) (Nat n2)) σ [] (# (binop_eval op n1 n2)) σ []

  | IfFalseS e1 e2 σ :
      head_step (If (Bool false) e1 e2) σ [] e2 σ []
  | IfTrueS e1 e2 σ :
      head_step (If (Bool true) e1 e2) σ [] e1 σ []

  | Proj1S e1 e2 v1 v2 σ :
      to_val e1 = Some v1 →
      to_val e2 = Some v2 →
      head_step (Proj1 $ Pair e1 e2) σ [] (of_val v1) σ []
  | Proj2S e1 e2 v1 v2 σ :
      to_val e1 = Some v1 →
      to_val e2 = Some v2 →
      head_step (Proj2 $ Pair e1 e2) σ [] (of_val v2) σ []

  | CaseLS x y e0 e1 e2 v0 σ :
      to_val e0 = Some v0 →
      head_step (Case (InjL e0) x e1 y e2) σ [] (subst_name x e0 e1) σ []
  | CaseRS x y e0 e1 e2 v0 σ :
      to_val e0 = Some v0 →
      head_step (Case (InjR e0) x e1 y e2) σ [] (subst_name y e0 e2) σ []

  | AllocS e v l σ :
      to_val e = Some v →
      σ !! l = None →
      head_step (Alloc e) σ [] (Loc l) (<[l := v]>σ) []
  | StoreS e v l σ :
      to_val e = Some v →
      is_Some $ σ !! l →
      head_step (Store (Loc l) e) σ [] Unit (<[l := v]>σ) []
  | LoadS l v σ :
      σ !! l = Some v →
      head_step (Load $ Loc l) σ [] (of_val v) σ []

  | UnpackPackS x e1 e2 v1 σ :
      to_val e1 = Some v1 →
      head_step (Unpack (Pack e1) x e2) σ [] ((subst_name x e1 e2)) σ []

  | UnfoldFoldS e v σ :
      to_val e = Some v →
      head_step (Unfold (Fold e)) σ [] e σ []
  .

(* The Iris evaluation-context construction specialized to lambda_sec. *)
Definition fill (K : list ectx_item) (e : expr) : expr :=
  foldl (flip fill_item) e K.

Inductive prim_step (e1 : expr) (σ1 : state) (κ : list Empty_set)
    (e2 : expr) (σ2 : state) (efs : list expr) : Prop :=
| Ectx_step K e1' e2' :
    e1 = fill K e1' → e2 = fill K e2' →
    head_step e1' σ1 κ e2' σ2 efs →
    prim_step e1 σ1 κ e2 σ2 efs.

Notation pstep := (λ x1 x2, prim_step (fst x1) (snd x1) [] (fst x2) (snd x2) []).

End lambda_sec.

Export lambda_sec.
