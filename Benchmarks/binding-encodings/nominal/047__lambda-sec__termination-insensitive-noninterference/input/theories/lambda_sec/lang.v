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

Definition swap_atom (x y z : nat) : nat :=
  if Nat.eqb z x then y else if Nat.eqb z y then x else z.

Fixpoint permute (perm : nat -> nat) (e : expr) : expr := match e with
  | Var x => Var (perm x)
  | Lam x a => Lam (perm x) (permute perm a)
  | App a b => App (permute perm a) (permute perm b)
  | LetIn a x b => LetIn (permute perm a) (perm x) (permute perm b)
  | Seq a b => Seq (permute perm a) (permute perm b)
  | Unit => Unit
  | Bool b => Bool b
  | Nat n => Nat n
  | BinOp op a b => BinOp op (permute perm a) (permute perm b)
  | If a b c => If (permute perm a) (permute perm b) (permute perm c)
  | Pair a b => Pair (permute perm a) (permute perm b)
  | Proj1 a => Proj1 (permute perm a)
  | Proj2 a => Proj2 (permute perm a)
  | InjL a => InjL (permute perm a)
  | InjR a => InjR (permute perm a)
  | Case a x b y c => Case (permute perm a) (perm x) (permute perm b) (perm y) (permute perm c)
  | Loc l => Loc l
  | Alloc a => Alloc (permute perm a)
  | Store a b => Store (permute perm a) (permute perm b)
  | Load a => Load (permute perm a)
  | TLam a => TLam (permute perm a)
  | TApp a => TApp (permute perm a)
  | TLLam a => TLLam (permute perm a)
  | TLApp a => TLApp (permute perm a)
  | Pack a => Pack (permute perm a)
  | Unpack a x b => Unpack (permute perm a) (perm x) (permute perm b)
  | Fold a => Fold (permute perm a)
  | Unfold a => Unfold (permute perm a)
  end.

(* On crossing a binder, swap its atom with one fresh for the whole
   expression and the replacement. A shadowed target stops substitution. *)
Fixpoint descend (fresh : nat) (perm : nat -> nat) (target : nat) (u e : expr) : expr :=
  match e with
  | Var x => (if Nat.eqb (perm x) target then u else Var (perm x))
  | Lam x a => Lam fresh (let p := fun z => swap_atom (perm x) fresh (perm z) in
       if Nat.eqb (perm x) target then permute p a
       else descend (S fresh) p target u a)
  | App a b => App (descend fresh perm target u a) (descend fresh perm target u b)
  | LetIn a x b => LetIn (descend fresh perm target u a) fresh (let p := fun z => swap_atom (perm x) fresh (perm z) in
       if Nat.eqb (perm x) target then permute p b
       else descend (S fresh) p target u b)
  | Seq a b => Seq (descend fresh perm target u a) (descend fresh perm target u b)
  | Unit => Unit
  | Bool b => Bool b
  | Nat n => Nat n
  | BinOp op a b => BinOp op (descend fresh perm target u a) (descend fresh perm target u b)
  | If a b c => If (descend fresh perm target u a) (descend fresh perm target u b) (descend fresh perm target u c)
  | Pair a b => Pair (descend fresh perm target u a) (descend fresh perm target u b)
  | Proj1 a => Proj1 (descend fresh perm target u a)
  | Proj2 a => Proj2 (descend fresh perm target u a)
  | InjL a => InjL (descend fresh perm target u a)
  | InjR a => InjR (descend fresh perm target u a)
  | Case a x b y c => Case (descend fresh perm target u a) fresh (let p := fun z => swap_atom (perm x) fresh (perm z) in
       if Nat.eqb (perm x) target then permute p b
       else descend (S fresh) p target u b) fresh (let p := fun z => swap_atom (perm y) fresh (perm z) in
       if Nat.eqb (perm y) target then permute p c
       else descend (S fresh) p target u c)
  | Loc l => Loc l
  | Alloc a => Alloc (descend fresh perm target u a)
  | Store a b => Store (descend fresh perm target u a) (descend fresh perm target u b)
  | Load a => Load (descend fresh perm target u a)
  | TLam a => TLam (descend fresh perm target u a)
  | TApp a => TApp (descend fresh perm target u a)
  | TLLam a => TLLam (descend fresh perm target u a)
  | TLApp a => TLApp (descend fresh perm target u a)
  | Pack a => Pack (descend fresh perm target u a)
  | Unpack a x b => Unpack (descend fresh perm target u a) fresh (let p := fun z => swap_atom (perm x) fresh (perm z) in
       if Nat.eqb (perm x) target then permute p b
       else descend (S fresh) p target u b)
  | Fold a => Fold (descend fresh perm target u a)
  | Unfold a => Unfold (descend fresh perm target u a)
  end.
Definition subst_name x u e :=
  descend (S (Nat.max x (Nat.max (largest e) (largest u)))) (fun z => z) x u e.
(* Use an absent target: only the fresh swaps at binders take effect. *)
Definition alpha e u :=
  let absent := S (Nat.max (largest e) (largest u)) in
  descend (S absent) (fun z => z) absent Unit e =
  descend (S absent) (fun z => z) absent Unit u.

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
