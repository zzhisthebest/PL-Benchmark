From logrel_ifc.prelude Require Export base.

From stdpp Require Import gmap countable.



Inductive binop := Add | Sub | Mult | Eq | Le | Lt.

Record loc := { loc_car : Z }.

Global Instance loc_eq_decision : EqDecision loc := ltac:(solve_decision).

Global Instance loc_countable : Countable loc :=
  ltac:(apply (inj_countable' loc_car (λ i, {| loc_car := i |})); intros []; done).

(* The body of a term binder is used as a Rocq function. Its first input
   supplies the surrounding open variables; its second input is the actual
   argument. This also works when the argument is an open program. *)
Inductive form (E B : Type) : Type :=
| sVar : var -> form E B
| sLam : B -> form E B
| sApp : E -> E -> form E B
| sLetIn : E -> B -> form E B
| sSeq : E -> E -> form E B
| sUnit : form E B
| sBool : bool -> form E B
| sNat : nat -> form E B
| sBinOp : binop -> E -> E -> form E B
| sIf : E -> E -> E -> form E B
| sPair : E -> E -> form E B
| sProj1 : E -> form E B
| sProj2 : E -> form E B
| sInjL : E -> form E B
| sInjR : E -> form E B
| sCase : E -> B -> B -> form E B
| sLoc : loc -> form E B
| sAlloc : E -> form E B
| sStore : E -> E -> form E B
| sLoad : E -> form E B
| sTLam : E -> form E B
| sTApp : E -> form E B
| sTLLam : E -> form E B
| sTLApp : E -> form E B
| sPack : E -> form E B
| sUnpack : E -> B -> form E B
| sFold : E -> form E B
| sUnfold : E -> form E B.
Arguments sVar {E B} _.
Arguments sLam {E B} _.
Arguments sApp {E B} _ _.
Arguments sLetIn {E B} _ _.
Arguments sSeq {E B} _ _.
Arguments sUnit {E B} .
Arguments sBool {E B} _.
Arguments sNat {E B} _.
Arguments sBinOp {E B} _ _ _.
Arguments sIf {E B} _ _ _.
Arguments sPair {E B} _ _.
Arguments sProj1 {E B} _.
Arguments sProj2 {E B} _.
Arguments sInjL {E B} _.
Arguments sInjR {E B} _.
Arguments sCase {E B} _ _ _.
Arguments sLoc {E B} _.
Arguments sAlloc {E B} _.
Arguments sStore {E B} _ _.
Arguments sLoad {E B} _.
Arguments sTLam {E B} _.
Arguments sTApp {E B} _.
Arguments sTLLam {E B} _.
Arguments sTLApp {E B} _.
Arguments sPack {E B} _.
Arguments sUnpack {E B} _ _.
Arguments sFold {E B} _.
Arguments sUnfold {E B} _.
Inductive value (E B:Type) : Type :=
  | UnitV
  | BoolV (b : bool)
  | NatV (n : nat)
  | LamV (e : B)
  | TLamV (e : E)
  | TLLamV (e : E)
  | PairV (l r: (value E B))
  | InjLV (v: (value E B))
  | InjRV (v: (value E B))
  | LocV (l : loc)
  | FoldV (v : (value E B))
  | PackV (v : (value E B)).

Arguments UnitV {E B} .
Arguments BoolV {E B} _.
Arguments NatV {E B} _.
Arguments LamV {E B} _.
Arguments TLamV {E B} _.
Arguments TLLamV {E B} _.
Arguments PairV {E B} _ _.
Arguments InjLV {E B} _.
Arguments InjRV {E B} _.
Arguments LocV {E B} _.
Arguments FoldV {E B} _.
Arguments PackV {E B} _.
Definition head_tag {E B} (v:form E B) : nat := match v with
| sVar _ => 0
| sLam _ => 1
| sApp _ _ => 2
| sLetIn _ _ => 3
| sSeq _ _ => 4
| sUnit  => 5
| sBool _ => 6
| sNat _ => 7
| sBinOp _ _ _ => 8
| sIf _ _ _ => 9
| sPair _ _ => 10
| sProj1 _ => 11
| sProj2 _ => 12
| sInjL _ => 13
| sInjR _ => 14
| sCase _ _ _ => 15
| sLoc _ => 16
| sAlloc _ => 17
| sStore _ _ => 18
| sLoad _ => 19
| sTLam _ => 20
| sTApp _ => 21
| sTLLam _ => 22
| sTLApp _ => 23
| sPack _ => 24
| sUnpack _ _ => 25
| sFold _ => 26
| sUnfold _ => 27
end.
Module Type Interface.
Parameter expr binder : Type.
Parameter Var : var -> expr.
Parameter Lam : binder -> expr.
Parameter App : expr -> expr -> expr.
Parameter LetIn : expr -> binder -> expr.
Parameter Seq : expr -> expr -> expr.
Parameter Unit : expr.
Parameter Bool : bool -> expr.
Parameter Nat : nat -> expr.
Parameter BinOp : binop -> expr -> expr -> expr.
Parameter If : expr -> expr -> expr -> expr.
Parameter Pair : expr -> expr -> expr.
Parameter Proj1 : expr -> expr.
Parameter Proj2 : expr -> expr.
Parameter InjL : expr -> expr.
Parameter InjR : expr -> expr.
Parameter Case : expr -> binder -> binder -> expr.
Parameter Loc : loc -> expr.
Parameter Alloc : expr -> expr.
Parameter Store : expr -> expr -> expr.
Parameter Load : expr -> expr.
Parameter TLam : expr -> expr.
Parameter TApp : expr -> expr.
Parameter TLLam : expr -> expr.
Parameter TLApp : expr -> expr.
Parameter Pack : expr -> expr.
Parameter Unpack : expr -> binder -> expr.
Parameter Fold : expr -> expr.
Parameter Unfold : expr -> expr.
Parameter view : expr -> form expr binder.
Parameter subst_expr : (var -> expr) -> expr -> expr.
Parameter shift : expr -> expr.
Parameter shift_as_subst : forall e, shift e = subst_expr (fun i=>Var (S i)) e.
Parameter under : (var -> expr) -> binder -> binder.
Parameter run : binder -> (var -> expr) -> expr -> expr.
Parameter bind : ((var -> expr) -> expr -> expr) -> binder.
Definition Body (f:(var->expr)->expr->expr) := exists b, forall env u, f env u = run b env u.
Definition inspect b := run b (fun i => Var (S i)) (Var 0).
Definition apply_body b := run b Var.
Parameter uniform_argument : forall b, (forall u, apply_body b u = u) \/
  (forall u v, head_tag (view (apply_body b u)) = head_tag (view (apply_body b v))).
Parameter bind_run : forall b, bind (run b) = b.
Parameter inspect_injective : forall b c, inspect b = inspect c -> b = c.
Parameter run_bind : forall f, Body f -> forall env u, run (bind f) env u = f env u.
Parameter inspect_bind_subst : forall e, inspect (bind (fun env u => subst_expr (u .: env) e)) = e.
Parameter subst_id : forall e, subst_expr Var e=e.
Parameter height : expr -> nat.
Parameter to_val : expr -> option (value expr binder).
Definition pack (f : form expr binder) : expr := match f with
| sVar p0 => Var p0
| sLam p0 => Lam p0
| sApp p0 p1 => App p0 p1
| sLetIn p0 p1 => LetIn p0 p1
| sSeq p0 p1 => Seq p0 p1
| sUnit => Unit
| sBool p0 => Bool p0
| sNat p0 => Nat p0
| sBinOp p0 p1 p2 => BinOp p0 p1 p2
| sIf p0 p1 p2 => If p0 p1 p2
| sPair p0 p1 => Pair p0 p1
| sProj1 p0 => Proj1 p0
| sProj2 p0 => Proj2 p0
| sInjL p0 => InjL p0
| sInjR p0 => InjR p0
| sCase p0 p1 p2 => Case p0 p1 p2
| sLoc p0 => Loc p0
| sAlloc p0 => Alloc p0
| sStore p0 p1 => Store p0 p1
| sLoad p0 => Load p0
| sTLam p0 => TLam p0
| sTApp p0 => TApp p0
| sTLLam p0 => TLLam p0
| sTLApp p0 => TLApp p0
| sPack p0 => Pack p0
| sUnpack p0 p1 => Unpack p0 p1
| sFold p0 => Fold p0
| sUnfold p0 => Unfold p0
end.
Parameter view_Var : forall p0, view (Var p0) = sVar p0.
Parameter view_Lam : forall p0, view (Lam p0) = sLam p0.
Parameter view_App : forall p0 p1, view (App p0 p1) = sApp p0 p1.
Parameter view_LetIn : forall p0 p1, view (LetIn p0 p1) = sLetIn p0 p1.
Parameter view_Seq : forall p0 p1, view (Seq p0 p1) = sSeq p0 p1.
Parameter view_Unit : view (Unit) = sUnit.
Parameter view_Bool : forall p0, view (Bool p0) = sBool p0.
Parameter view_Nat : forall p0, view (Nat p0) = sNat p0.
Parameter view_BinOp : forall p0 p1 p2, view (BinOp p0 p1 p2) = sBinOp p0 p1 p2.
Parameter view_If : forall p0 p1 p2, view (If p0 p1 p2) = sIf p0 p1 p2.
Parameter view_Pair : forall p0 p1, view (Pair p0 p1) = sPair p0 p1.
Parameter view_Proj1 : forall p0, view (Proj1 p0) = sProj1 p0.
Parameter view_Proj2 : forall p0, view (Proj2 p0) = sProj2 p0.
Parameter view_InjL : forall p0, view (InjL p0) = sInjL p0.
Parameter view_InjR : forall p0, view (InjR p0) = sInjR p0.
Parameter view_Case : forall p0 p1 p2, view (Case p0 p1 p2) = sCase p0 p1 p2.
Parameter view_Loc : forall p0, view (Loc p0) = sLoc p0.
Parameter view_Alloc : forall p0, view (Alloc p0) = sAlloc p0.
Parameter view_Store : forall p0 p1, view (Store p0 p1) = sStore p0 p1.
Parameter view_Load : forall p0, view (Load p0) = sLoad p0.
Parameter view_TLam : forall p0, view (TLam p0) = sTLam p0.
Parameter view_TApp : forall p0, view (TApp p0) = sTApp p0.
Parameter view_TLLam : forall p0, view (TLLam p0) = sTLLam p0.
Parameter view_TLApp : forall p0, view (TLApp p0) = sTLApp p0.
Parameter view_Pack : forall p0, view (Pack p0) = sPack p0.
Parameter view_Unpack : forall p0 p1, view (Unpack p0 p1) = sUnpack p0 p1.
Parameter view_Fold : forall p0, view (Fold p0) = sFold p0.
Parameter view_Unfold : forall p0, view (Unfold p0) = sUnfold p0.
Parameter view_inverse : forall e, pack (view e)=e.
Parameter height_view : forall e,height e=match view e with
| sVar p0 => S (0)
| sLam p0 => S (Nat.max (0) (height (inspect p0)))
| sApp p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sLetIn p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height (inspect p1)))
| sSeq p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sUnit => S (0)
| sBool p0 => S (0)
| sNat p0 => S (0)
| sBinOp p0 p1 p2 => S (Nat.max (Nat.max (0) (height p1)) (height p2))
| sIf p0 p1 p2 => S (Nat.max (Nat.max (Nat.max (0) (height p0)) (height p1)) (height p2))
| sPair p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sProj1 p0 => S (Nat.max (0) (height p0))
| sProj2 p0 => S (Nat.max (0) (height p0))
| sInjL p0 => S (Nat.max (0) (height p0))
| sInjR p0 => S (Nat.max (0) (height p0))
| sCase p0 p1 p2 => S (Nat.max (Nat.max (Nat.max (0) (height p0)) (height (inspect p1))) (height (inspect p2)))
| sLoc p0 => S (0)
| sAlloc p0 => S (Nat.max (0) (height p0))
| sStore p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sLoad p0 => S (Nat.max (0) (height p0))
| sTLam p0 => S (Nat.max (0) (height p0))
| sTApp p0 => S (Nat.max (0) (height p0))
| sTLLam p0 => S (Nat.max (0) (height p0))
| sTLApp p0 => S (Nat.max (0) (height p0))
| sPack p0 => S (Nat.max (0) (height p0))
| sUnpack p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height (inspect p1)))
| sFold p0 => S (Nat.max (0) (height p0))
| sUnfold p0 => S (Nat.max (0) (height p0))
end.
Parameter body_arg : Body (fun env u => u).
Parameter body_outer : forall i, Body (fun env _ => env i).
Parameter value_view : forall e, to_val e =
    match view e with
    | sUnit => Some UnitV
    | sBool b => Some $ BoolV b
    | sNat n => Some $ NatV n
    | sLam e => Some $ LamV e
    | sTLam e => Some $ TLamV e
    | sTLLam e => Some $ TLLamV e
    | sPair e1 e2 => v1 ← to_val e1; v2 ← to_val e2; Some $ PairV v1 v2
    | sInjL e => InjLV <$> to_val e
    | sInjR e => InjRV <$> to_val e
    | sLoc l => Some $ LocV l
    | sFold e => v ← to_val e; Some (FoldV v)
    | sPack e => v ← to_val e; Some (PackV v)
    | _ => None
    end.
Parameter subst_Var : forall s p0, subst_expr s (Var p0) = s p0.
Parameter subst_Lam : forall s p0, subst_expr s (Lam p0) = Lam (under s p0).
Parameter subst_App : forall s p0 p1, subst_expr s (App p0 p1) = App (subst_expr s p0) (subst_expr s p1).
Parameter subst_LetIn : forall s p0 p1, subst_expr s (LetIn p0 p1) = LetIn (subst_expr s p0) (under s p1).
Parameter subst_Seq : forall s p0 p1, subst_expr s (Seq p0 p1) = Seq (subst_expr s p0) (subst_expr s p1).
Parameter subst_Unit : forall s , subst_expr s (Unit) = Unit.
Parameter subst_Bool : forall s p0, subst_expr s (Bool p0) = Bool p0.
Parameter subst_Nat : forall s p0, subst_expr s (Nat p0) = Nat p0.
Parameter subst_BinOp : forall s p0 p1 p2, subst_expr s (BinOp p0 p1 p2) = BinOp p0 (subst_expr s p1) (subst_expr s p2).
Parameter subst_If : forall s p0 p1 p2, subst_expr s (If p0 p1 p2) = If (subst_expr s p0) (subst_expr s p1) (subst_expr s p2).
Parameter subst_Pair : forall s p0 p1, subst_expr s (Pair p0 p1) = Pair (subst_expr s p0) (subst_expr s p1).
Parameter subst_Proj1 : forall s p0, subst_expr s (Proj1 p0) = Proj1 (subst_expr s p0).
Parameter subst_Proj2 : forall s p0, subst_expr s (Proj2 p0) = Proj2 (subst_expr s p0).
Parameter subst_InjL : forall s p0, subst_expr s (InjL p0) = InjL (subst_expr s p0).
Parameter subst_InjR : forall s p0, subst_expr s (InjR p0) = InjR (subst_expr s p0).
Parameter subst_Case : forall s p0 p1 p2, subst_expr s (Case p0 p1 p2) = Case (subst_expr s p0) (under s p1) (under s p2).
Parameter subst_Loc : forall s p0, subst_expr s (Loc p0) = Loc p0.
Parameter subst_Alloc : forall s p0, subst_expr s (Alloc p0) = Alloc (subst_expr s p0).
Parameter subst_Store : forall s p0 p1, subst_expr s (Store p0 p1) = Store (subst_expr s p0) (subst_expr s p1).
Parameter subst_Load : forall s p0, subst_expr s (Load p0) = Load (subst_expr s p0).
Parameter subst_TLam : forall s p0, subst_expr s (TLam p0) = TLam (subst_expr s p0).
Parameter subst_TApp : forall s p0, subst_expr s (TApp p0) = TApp (subst_expr s p0).
Parameter subst_TLLam : forall s p0, subst_expr s (TLLam p0) = TLLam (subst_expr s p0).
Parameter subst_TLApp : forall s p0, subst_expr s (TLApp p0) = TLApp (subst_expr s p0).
Parameter subst_Pack : forall s p0, subst_expr s (Pack p0) = Pack (subst_expr s p0).
Parameter subst_Unpack : forall s p0 p1, subst_expr s (Unpack p0 p1) = Unpack (subst_expr s p0) (under s p1).
Parameter subst_Fold : forall s p0, subst_expr s (Fold p0) = Fold (subst_expr s p0).
Parameter subst_Unfold : forall s p0, subst_expr s (Unfold p0) = Unfold (subst_expr s p0).
Parameter run_inspect : forall b env u, run b env u = subst_expr (u .: env) (inspect b).
Parameter inspect_bind : forall f, inspect (bind f) = f (fun i => Var (S i)) (Var 0).
Parameter inspect_under : forall s b, inspect (under s b)=subst_expr (Var 0 .: (fun i=>shift (s i))) (inspect b).
Parameter run_bind_as_subst : forall f env u, run (bind f) env u = subst_expr (u .: env) (f (fun i=>Var (S i)) (Var 0)).
End Interface.
Module Export Syntax : Interface.
Module R.
Inductive expr :=
  | Var (x : var)
  | Lam (e : {bind expr})
  | App (e1 e2 : expr)
  | LetIn (e1 : expr) (e2 : {bind expr})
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
  | Case (e0 : expr) (e1 e2 : {bind expr})

  | Loc (l : loc)
  | Alloc (e : expr)
  | Store (e1 e2 : expr)
  | Load (e : expr)

  | TLam (e : expr)
  | TApp (e : expr)

  | TLLam (e : expr)
  | TLApp (e : expr)

  | Pack (e : expr)
  | Unpack (e1 : expr) (e2 : {bind expr})

  | Fold (e : expr)
  | Unfold (e : expr)
  .

Instance Ids_expr : Ids expr := ltac:(derive).
Instance Rename_expr : Rename expr := ltac:(derive).
Instance Subst_expr : Subst expr := ltac:(derive).

Lemma subst_pointwise_id : forall (e:expr) (s:var->expr),
  (forall i, s i=Var i) -> subst s e=e.
Proof.
  induction e; intros s E; cbn; try reflexivity; try apply E; f_equal;
    match goal with IH:forall s, _ -> _ = ?a |- _ = ?a => apply IH end;
    try exact E; intros [|i]; try reflexivity;
    change (rename S (s i) = Var (S i)); rewrite E; reflexivity.
Qed.
Lemma subst_v_id : forall e:expr, subst Var e=e.
Proof. intro; apply subst_pointwise_id; reflexivity. Qed.
Lemma subst_pointwise_ren : forall (e:expr) (r:var->var) (s:var->expr),
  (forall i, s i=Var (r i)) -> subst s e=rename r e.
Proof.
  induction e; intros r s E; cbn; try reflexivity; try apply E; f_equal;
    match goal with IH:forall r s, _ -> _ = ?rhs |- _ = _ => apply IH end;
    try exact E; intros [|i]; try reflexivity;
    change (rename S (s i) = Var (S (r i))); rewrite E; reflexivity.
Qed.
End R.
Definition expr:=R.expr. Definition binder:=R.expr.
Definition Var := R.Var.
Definition Lam := R.Lam.
Definition App := R.App.
Definition LetIn := R.LetIn.
Definition Seq := R.Seq.
Definition Unit := R.Unit.
Definition Bool := R.Bool.
Definition Nat := R.Nat.
Definition BinOp := R.BinOp.
Definition If := R.If.
Definition Pair := R.Pair.
Definition Proj1 := R.Proj1.
Definition Proj2 := R.Proj2.
Definition InjL := R.InjL.
Definition InjR := R.InjR.
Definition Case := R.Case.
Definition Loc := R.Loc.
Definition Alloc := R.Alloc.
Definition Store := R.Store.
Definition Load := R.Load.
Definition TLam := R.TLam.
Definition TApp := R.TApp.
Definition TLLam := R.TLLam.
Definition TLApp := R.TLApp.
Definition Pack := R.Pack.
Definition Unpack := R.Unpack.
Definition Fold := R.Fold.
Definition Unfold := R.Unfold.
Definition view (e:R.expr) : form expr binder := match e with
| R.Var p0 => sVar p0
| R.Lam p0 => sLam p0
| R.App p0 p1 => sApp p0 p1
| R.LetIn p0 p1 => sLetIn p0 p1
| R.Seq p0 p1 => sSeq p0 p1
| R.Unit => sUnit
| R.Bool p0 => sBool p0
| R.Nat p0 => sNat p0
| R.BinOp p0 p1 p2 => sBinOp p0 p1 p2
| R.If p0 p1 p2 => sIf p0 p1 p2
| R.Pair p0 p1 => sPair p0 p1
| R.Proj1 p0 => sProj1 p0
| R.Proj2 p0 => sProj2 p0
| R.InjL p0 => sInjL p0
| R.InjR p0 => sInjR p0
| R.Case p0 p1 p2 => sCase p0 p1 p2
| R.Loc p0 => sLoc p0
| R.Alloc p0 => sAlloc p0
| R.Store p0 p1 => sStore p0 p1
| R.Load p0 => sLoad p0
| R.TLam p0 => sTLam p0
| R.TApp p0 => sTApp p0
| R.TLLam p0 => sTLLam p0
| R.TLApp p0 => sTLApp p0
| R.Pack p0 => sPack p0
| R.Unpack p0 p1 => sUnpack p0 p1
| R.Fold p0 => sFold p0
| R.Unfold p0 => sUnfold p0
end.
Definition subst_expr := @subst expr R.Subst_expr.
Definition shift := @rename expr R.Rename_expr S.
Lemma shift_as_subst : forall e, shift e = subst_expr (fun i=>Var (S i)) e.
Proof. intros; symmetry; apply R.subst_pointwise_ren; reflexivity. Qed.
Definition under (s : var -> expr) (b : binder) := subst_expr (Var 0 .: (fun i => shift (s i))) b.
Definition run (b:binder) (env:var->expr) (u:expr) := subst_expr (u .: env) b.
Definition bind (f:(var->expr)->expr->expr) := f (fun i=>Var (S i)) (Var 0).
Definition Body (f:(var->expr)->expr->expr) := exists b, forall env u, f env u = run b env u.
Definition inspect b := run b (fun i => Var (S i)) (Var 0).
Definition apply_body b := run b Var.
Lemma inspect_raw b : inspect b=b.
Proof. apply R.subst_pointwise_id; intros []; reflexivity. Qed.
Lemma uniform_argument : forall b, (forall u, apply_body b u = u) \/
  (forall u v, head_tag (view (apply_body b u)) = head_tag (view (apply_body b v))).
Proof. intro b; destruct b; try solve [right; reflexivity].
  destruct x; [left | right]; reflexivity. Qed.
Lemma bind_run : forall b, bind (run b) = b.
Proof. exact inspect_raw. Qed.
Lemma inspect_injective : forall b c, inspect b = inspect c -> b = c.
Proof. intros b c; rewrite !inspect_raw; auto. Qed.
Lemma run_bind : forall f, Body f -> forall env u, run (bind f) env u = f env u.
Proof. intros f [b E] env u. unfold bind. rewrite E. change (run (inspect b) env u = f env u). rewrite inspect_raw. symmetry; apply E. Qed.
Lemma inspect_bind_subst : forall e, inspect (bind (fun env u=>subst_expr (u .: env) e))=e.
Proof. intro e. change (inspect (bind (run e))=e). rewrite bind_run, inspect_raw; reflexivity. Qed.
Lemma subst_id : forall e, subst_expr Var e=e.
Proof. apply R.subst_v_id. Qed.
Fixpoint height (e:R.expr) : nat := match e with
| R.Var p0 => S (0)
| R.Lam p0 => S (Nat.max (0) (height p0))
| R.App p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| R.LetIn p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| R.Seq p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| R.Unit => S (0)
| R.Bool p0 => S (0)
| R.Nat p0 => S (0)
| R.BinOp p0 p1 p2 => S (Nat.max (Nat.max (0) (height p1)) (height p2))
| R.If p0 p1 p2 => S (Nat.max (Nat.max (Nat.max (0) (height p0)) (height p1)) (height p2))
| R.Pair p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| R.Proj1 p0 => S (Nat.max (0) (height p0))
| R.Proj2 p0 => S (Nat.max (0) (height p0))
| R.InjL p0 => S (Nat.max (0) (height p0))
| R.InjR p0 => S (Nat.max (0) (height p0))
| R.Case p0 p1 p2 => S (Nat.max (Nat.max (Nat.max (0) (height p0)) (height p1)) (height p2))
| R.Loc p0 => S (0)
| R.Alloc p0 => S (Nat.max (0) (height p0))
| R.Store p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| R.Load p0 => S (Nat.max (0) (height p0))
| R.TLam p0 => S (Nat.max (0) (height p0))
| R.TApp p0 => S (Nat.max (0) (height p0))
| R.TLLam p0 => S (Nat.max (0) (height p0))
| R.TLApp p0 => S (Nat.max (0) (height p0))
| R.Pack p0 => S (Nat.max (0) (height p0))
| R.Unpack p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| R.Fold p0 => S (Nat.max (0) (height p0))
| R.Unfold p0 => S (Nat.max (0) (height p0))
end.

Fixpoint to_val (e : expr) : option (value expr binder) :=
    match e with
    | R.Unit => Some UnitV
    | R.Bool b => Some $ BoolV b
    | R.Nat n => Some $ NatV n
    | R.Lam e => Some $ LamV e
    | R.TLam e => Some $ TLamV e
    | R.TLLam e => Some $ TLLamV e
    | R.Pair e1 e2 => v1 ← to_val e1; v2 ← to_val e2; Some $ PairV v1 v2
    | R.InjL e => InjLV <$> to_val e
    | R.InjR e => InjRV <$> to_val e
    | R.Loc l => Some $ LocV l
    | R.Fold e => v ← to_val e; Some (FoldV v)
    | R.Pack e => v ← to_val e; Some (PackV v)
    | _ => None
    end.


Definition pack (f : form expr binder) : expr := match f with
| sVar p0 => Var p0
| sLam p0 => Lam p0
| sApp p0 p1 => App p0 p1
| sLetIn p0 p1 => LetIn p0 p1
| sSeq p0 p1 => Seq p0 p1
| sUnit => Unit
| sBool p0 => Bool p0
| sNat p0 => Nat p0
| sBinOp p0 p1 p2 => BinOp p0 p1 p2
| sIf p0 p1 p2 => If p0 p1 p2
| sPair p0 p1 => Pair p0 p1
| sProj1 p0 => Proj1 p0
| sProj2 p0 => Proj2 p0
| sInjL p0 => InjL p0
| sInjR p0 => InjR p0
| sCase p0 p1 p2 => Case p0 p1 p2
| sLoc p0 => Loc p0
| sAlloc p0 => Alloc p0
| sStore p0 p1 => Store p0 p1
| sLoad p0 => Load p0
| sTLam p0 => TLam p0
| sTApp p0 => TApp p0
| sTLLam p0 => TLLam p0
| sTLApp p0 => TLApp p0
| sPack p0 => Pack p0
| sUnpack p0 p1 => Unpack p0 p1
| sFold p0 => Fold p0
| sUnfold p0 => Unfold p0
end.

Lemma view_Var : forall p0, view (Var p0) = sVar p0.
Proof. reflexivity. Qed.
Lemma view_Lam : forall p0, view (Lam p0) = sLam p0.
Proof. reflexivity. Qed.
Lemma view_App : forall p0 p1, view (App p0 p1) = sApp p0 p1.
Proof. reflexivity. Qed.
Lemma view_LetIn : forall p0 p1, view (LetIn p0 p1) = sLetIn p0 p1.
Proof. reflexivity. Qed.
Lemma view_Seq : forall p0 p1, view (Seq p0 p1) = sSeq p0 p1.
Proof. reflexivity. Qed.
Lemma view_Unit : view (Unit) = sUnit.
Proof. reflexivity. Qed.
Lemma view_Bool : forall p0, view (Bool p0) = sBool p0.
Proof. reflexivity. Qed.
Lemma view_Nat : forall p0, view (Nat p0) = sNat p0.
Proof. reflexivity. Qed.
Lemma view_BinOp : forall p0 p1 p2, view (BinOp p0 p1 p2) = sBinOp p0 p1 p2.
Proof. reflexivity. Qed.
Lemma view_If : forall p0 p1 p2, view (If p0 p1 p2) = sIf p0 p1 p2.
Proof. reflexivity. Qed.
Lemma view_Pair : forall p0 p1, view (Pair p0 p1) = sPair p0 p1.
Proof. reflexivity. Qed.
Lemma view_Proj1 : forall p0, view (Proj1 p0) = sProj1 p0.
Proof. reflexivity. Qed.
Lemma view_Proj2 : forall p0, view (Proj2 p0) = sProj2 p0.
Proof. reflexivity. Qed.
Lemma view_InjL : forall p0, view (InjL p0) = sInjL p0.
Proof. reflexivity. Qed.
Lemma view_InjR : forall p0, view (InjR p0) = sInjR p0.
Proof. reflexivity. Qed.
Lemma view_Case : forall p0 p1 p2, view (Case p0 p1 p2) = sCase p0 p1 p2.
Proof. reflexivity. Qed.
Lemma view_Loc : forall p0, view (Loc p0) = sLoc p0.
Proof. reflexivity. Qed.
Lemma view_Alloc : forall p0, view (Alloc p0) = sAlloc p0.
Proof. reflexivity. Qed.
Lemma view_Store : forall p0 p1, view (Store p0 p1) = sStore p0 p1.
Proof. reflexivity. Qed.
Lemma view_Load : forall p0, view (Load p0) = sLoad p0.
Proof. reflexivity. Qed.
Lemma view_TLam : forall p0, view (TLam p0) = sTLam p0.
Proof. reflexivity. Qed.
Lemma view_TApp : forall p0, view (TApp p0) = sTApp p0.
Proof. reflexivity. Qed.
Lemma view_TLLam : forall p0, view (TLLam p0) = sTLLam p0.
Proof. reflexivity. Qed.
Lemma view_TLApp : forall p0, view (TLApp p0) = sTLApp p0.
Proof. reflexivity. Qed.
Lemma view_Pack : forall p0, view (Pack p0) = sPack p0.
Proof. reflexivity. Qed.
Lemma view_Unpack : forall p0 p1, view (Unpack p0 p1) = sUnpack p0 p1.
Proof. reflexivity. Qed.
Lemma view_Fold : forall p0, view (Fold p0) = sFold p0.
Proof. reflexivity. Qed.
Lemma view_Unfold : forall p0, view (Unfold p0) = sUnfold p0.
Proof. reflexivity. Qed.
Lemma view_inverse : forall e, pack (view e)=e.
Proof. destruct e; reflexivity. Qed.
Lemma height_view : forall e,height e=match view e with
| sVar p0 => S (0)
| sLam p0 => S (Nat.max (0) (height (inspect p0)))
| sApp p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sLetIn p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height (inspect p1)))
| sSeq p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sUnit => S (0)
| sBool p0 => S (0)
| sNat p0 => S (0)
| sBinOp p0 p1 p2 => S (Nat.max (Nat.max (0) (height p1)) (height p2))
| sIf p0 p1 p2 => S (Nat.max (Nat.max (Nat.max (0) (height p0)) (height p1)) (height p2))
| sPair p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sProj1 p0 => S (Nat.max (0) (height p0))
| sProj2 p0 => S (Nat.max (0) (height p0))
| sInjL p0 => S (Nat.max (0) (height p0))
| sInjR p0 => S (Nat.max (0) (height p0))
| sCase p0 p1 p2 => S (Nat.max (Nat.max (Nat.max (0) (height p0)) (height (inspect p1))) (height (inspect p2)))
| sLoc p0 => S (0)
| sAlloc p0 => S (Nat.max (0) (height p0))
| sStore p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height p1))
| sLoad p0 => S (Nat.max (0) (height p0))
| sTLam p0 => S (Nat.max (0) (height p0))
| sTApp p0 => S (Nat.max (0) (height p0))
| sTLLam p0 => S (Nat.max (0) (height p0))
| sTLApp p0 => S (Nat.max (0) (height p0))
| sPack p0 => S (Nat.max (0) (height p0))
| sUnpack p0 p1 => S (Nat.max (Nat.max (0) (height p0)) (height (inspect p1)))
| sFold p0 => S (Nat.max (0) (height p0))
| sUnfold p0 => S (Nat.max (0) (height p0))
end.
Proof. intros []; cbn [view height]; repeat rewrite inspect_raw; reflexivity. Qed.
Lemma body_arg : Body (fun env u => u).
Proof. exists (R.Var 0); reflexivity. Qed.
Lemma body_outer : forall i, Body (fun env _ => env i).
Proof. intro i; exists (R.Var (S i)); reflexivity. Qed.
Lemma value_view : forall e, to_val e =
    match view e with
    | sUnit => Some UnitV
    | sBool b => Some $ BoolV b
    | sNat n => Some $ NatV n
    | sLam e => Some $ LamV e
    | sTLam e => Some $ TLamV e
    | sTLLam e => Some $ TLLamV e
    | sPair e1 e2 => v1 ← to_val e1; v2 ← to_val e2; Some $ PairV v1 v2
    | sInjL e => InjLV <$> to_val e
    | sInjR e => InjRV <$> to_val e
    | sLoc l => Some $ LocV l
    | sFold e => v ← to_val e; Some (FoldV v)
    | sPack e => v ← to_val e; Some (PackV v)
    | _ => None
    end.
Proof. destruct e; reflexivity. Qed.
Lemma subst_Var : forall s p0, subst_expr s (Var p0) = s p0.
Proof. reflexivity. Qed.
Lemma subst_Lam : forall s p0, subst_expr s (Lam p0) = Lam (under s p0).
Proof. reflexivity. Qed.
Lemma subst_App : forall s p0 p1, subst_expr s (App p0 p1) = App (subst_expr s p0) (subst_expr s p1).
Proof. reflexivity. Qed.
Lemma subst_LetIn : forall s p0 p1, subst_expr s (LetIn p0 p1) = LetIn (subst_expr s p0) (under s p1).
Proof. reflexivity. Qed.
Lemma subst_Seq : forall s p0 p1, subst_expr s (Seq p0 p1) = Seq (subst_expr s p0) (subst_expr s p1).
Proof. reflexivity. Qed.
Lemma subst_Unit : forall s , subst_expr s (Unit) = Unit.
Proof. reflexivity. Qed.
Lemma subst_Bool : forall s p0, subst_expr s (Bool p0) = Bool p0.
Proof. reflexivity. Qed.
Lemma subst_Nat : forall s p0, subst_expr s (Nat p0) = Nat p0.
Proof. reflexivity. Qed.
Lemma subst_BinOp : forall s p0 p1 p2, subst_expr s (BinOp p0 p1 p2) = BinOp p0 (subst_expr s p1) (subst_expr s p2).
Proof. reflexivity. Qed.
Lemma subst_If : forall s p0 p1 p2, subst_expr s (If p0 p1 p2) = If (subst_expr s p0) (subst_expr s p1) (subst_expr s p2).
Proof. reflexivity. Qed.
Lemma subst_Pair : forall s p0 p1, subst_expr s (Pair p0 p1) = Pair (subst_expr s p0) (subst_expr s p1).
Proof. reflexivity. Qed.
Lemma subst_Proj1 : forall s p0, subst_expr s (Proj1 p0) = Proj1 (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_Proj2 : forall s p0, subst_expr s (Proj2 p0) = Proj2 (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_InjL : forall s p0, subst_expr s (InjL p0) = InjL (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_InjR : forall s p0, subst_expr s (InjR p0) = InjR (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_Case : forall s p0 p1 p2, subst_expr s (Case p0 p1 p2) = Case (subst_expr s p0) (under s p1) (under s p2).
Proof. reflexivity. Qed.
Lemma subst_Loc : forall s p0, subst_expr s (Loc p0) = Loc p0.
Proof. reflexivity. Qed.
Lemma subst_Alloc : forall s p0, subst_expr s (Alloc p0) = Alloc (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_Store : forall s p0 p1, subst_expr s (Store p0 p1) = Store (subst_expr s p0) (subst_expr s p1).
Proof. reflexivity. Qed.
Lemma subst_Load : forall s p0, subst_expr s (Load p0) = Load (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_TLam : forall s p0, subst_expr s (TLam p0) = TLam (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_TApp : forall s p0, subst_expr s (TApp p0) = TApp (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_TLLam : forall s p0, subst_expr s (TLLam p0) = TLLam (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_TLApp : forall s p0, subst_expr s (TLApp p0) = TLApp (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_Pack : forall s p0, subst_expr s (Pack p0) = Pack (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_Unpack : forall s p0 p1, subst_expr s (Unpack p0 p1) = Unpack (subst_expr s p0) (under s p1).
Proof. reflexivity. Qed.
Lemma subst_Fold : forall s p0, subst_expr s (Fold p0) = Fold (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma subst_Unfold : forall s p0, subst_expr s (Unfold p0) = Unfold (subst_expr s p0).
Proof. reflexivity. Qed.
Lemma run_inspect : forall b env u, run b env u = subst_expr (u .: env) (inspect b).
Proof. intros; rewrite inspect_raw; reflexivity. Qed.
Lemma inspect_bind : forall f, inspect (bind f) = f (fun i => Var (S i)) (Var 0).
Proof. intros; rewrite inspect_raw; reflexivity. Qed.
Lemma inspect_under : forall s b, inspect (under s b)=subst_expr (Var 0 .: (fun i=>shift (s i))) (inspect b).
Proof. intros; rewrite !inspect_raw; reflexivity. Qed.
Lemma run_bind_as_subst : forall f env u, run (bind f) env u = subst_expr (u .: env) (f (fun i=>Var (S i)) (Var 0)).
Proof. reflexivity. Qed.
End Syntax.
