import Conversion
import Semantics
namespace TypeDis

def reachC (c : Constraints) := RTC (fun x y => (x,y) ∈ c.val)
def allReach (c xs : Constraints) := ∀ p ∈ xs.val, reachC c p.1 p.2

mutual
  inductive valid_variable_typ : Constraints → Name → Name → Typ → Name → Prop
    | WVar : (x=y → reachC Δ δ δ') → valid_variable_typ Δ x δ (.TVar y) δ'
    | WBase : valid_variable_typ Δ x δ (.TBase τ) δ'
    | WTYpat : valid_variable_typat Δ x δ σ δ' → valid_variable_typ Δ x δ (.TTypat σ δ') δ0
    | WTYForall : (y ≠ some x → valid_variable_typ Δ x δ ρ δ') → valid_variable_typ Δ x δ (.TForall y k ρ) δ'
    | WTRec : x ∉ (without (fvvTypat σ) [y]) → valid_variable_typ Δ x δ (.TRec y σ δ1) δ'
  inductive valid_variable_typat : Constraints → Name → Name → Typat → Name → Prop
    | WProd : valid_variable_typ Δ x δ ρ1 δ' → valid_variable_typ Δ x δ ρ2 δ' → valid_variable_typat Δ x δ (.TProd ρ1 ρ2) δ'
    | WSum : valid_variable_typ Δ x δ ρ1 δ' → valid_variable_typ Δ x δ ρ2 δ' → valid_variable_typat Δ x δ (.TSum ρ1 ρ2) δ'
    | WArray : x ∉ fvvTypat (.TArray ρ) → valid_variable_typat Δ x δ (.TArray ρ) δ'
    | WFun : x ∉ fvvTypat (.TArrow a1 a2 a3 a4 ρ) → valid_variable_typat Δ x δ (.TArrow a1 a2 a3 a4 ρ) δ'
end

mutual
  inductive subtime_typ  : Constraints → Name → Typ → Typ → Prop
    | SRefl : subtime_typ Δ δ ρ ρ
    | STypat : reachC Δ δ δ' → (δ ≠ δ' → reachC Δ δ' δ0) → subtime_typat Δ δ' σ σ' → subtime_typ Δ δ0 (.TTypat σ δ) (.TTypat σ' δ')
    | SForall : subtime_typ Δ δ0 ρ ρ' → subtime_typ Δ δ0 (.TForall x k ρ) (.TForall x k ρ')
    | SRec : reachC Δ δ δ' → valid_variable_typat Δ x δ' σ' δ' → (δ ≠ δ' → reachC Δ δ' δ0) → subtime_typat Δ δ' σ σ' → subtime_typ Δ δ0 (.TRec x σ δ) (.TRec x σ' δ')
  inductive subtime_typat  : Constraints → Name → Typat → Typat → Prop
    | SARefl : subtime_typat Δ δ σ σ
    | SAProd : subtime_typ Δ δ' ρ1 ρ1' → subtime_typ Δ δ' ρ2 ρ2' → subtime_typat Δ δ' (.TProd ρ1 ρ2) (.TProd ρ1' ρ2')
    | SASum : subtime_typ Δ δ' ρ1 ρ1' → subtime_typ Δ δ' ρ2 ρ2' → subtime_typat Δ δ' (.TSum ρ1 ρ2) (.TSum ρ1' ρ2')
    | SAFun : disjointN (binderNames δs) (fvConstraints Δ) → allReach (unionC Δ Δ2) Δ1 → subtime_forall2 (unionC Δ Δ2) δ ρs' ρs → subtime_typ (unionC Δ Δ2) δ ρ ρ' → subtime_typat Δ δ' (.TArrow δs Δ1 δ ρs ρ) (.TArrow δs Δ2 δ ρs' ρ')
  inductive subtime_forall2  : Constraints → Name → List Typ → List Typ → Prop
    | SFNil : subtime_forall2 Δ δ [] []
    | SFCons : subtime_typ Δ δ ρ ρ' → subtime_forall2 Δ δ ρs ρs' → subtime_forall2 Δ δ (ρ::ρs) (ρ'::ρs')
end

abbrev baseUnit := Typ.TBase .TBUnit
abbrev baseInt := Typ.TBase .TBInt
abbrev baseBool := Typ.TBase .TBBool
def primTyped (p : Prim) (a b r : Typ) := match p with
  | .PrimEq => a = b ∧ r = baseBool
  | .PrimBoolOp _ => a = baseBool ∧ b = baseBool ∧ r = baseBool
  | .PrimIntOp _ => a = baseInt ∧ b = baseInt ∧ r = baseInt
  | .PrimIntCmp _ => a = baseInt ∧ b = baseInt ∧ r = baseBool
def simpleRoot : Typ → Option Name
  | .TTypat _ d | .TRec _ _ d => some d
  | .TVar _ | .TBase _ | .TLam _ _ | .TApp _ _ | .TForall _ _ _ => none
def veryPure : Expr → Bool
  | .Val _ | .Clo _ | .Var _ => true
  | .Call _ _ | .Alloc _ _ | .Load _ _ | .Store _ _ _ | .Length _ | .Par _ _ | .RunPar _ _
  | .CAS _ _ _ _ | .Case _ _ _ _ _ | .Fst _ | .Snd _ => false
  | .CallPrim _ e f | .Let _ e f | .Prod e f => veryPure e && veryPure f
  | .InL e | .InR e | .Fold e | .Unfold e => veryPure e
  | .If e f g => veryPure e && veryPure f && veryPure g
def namesEnv (f : Typ → List Name) (g : NameMap Typ) := g.val.flatMap fun p => f p.2
def substEnv (m : NameMap Name) (g : NameMap Typ) := nameMap (g.val.map fun (x,t) => (x,tsubstTyp m t))
mutual
  inductive typed : Name → Constraints → NameMap Nat → NameMap Typ → Expr → Typ → Prop
    | TYVar : List.lookup x Γ.val = some ρ → typed δ Δ Ω Γ (.Var x) ρ
    | TYUnit : typed δ Δ Ω Γ (.Val .VUnit) baseUnit
    | TYInt : typed δ Δ Ω Γ (.Val (.VInt i)) baseInt
    | TYBool : typed δ Δ Ω Γ (.Val (.VBool b)) baseBool
    | TYAlloc : typed δ Δ Ω Γ e1 baseInt → typed δ Δ Ω Γ e2 ρ → typed δ Δ Ω Γ (.Alloc e1 e2) (.TTypat (.TArray ρ) δ)
    | TYGet : typed δ Δ Ω Γ e1 (.TTypat (.TArray ρ) δ') → typed δ Δ Ω Γ e2 baseInt → typed δ Δ Ω Γ (.Load e1 e2) ρ
    | TYSet : typed δ Δ Ω Γ e1 (.TTypat (.TArray ρ) δ') → typed δ Δ Ω Γ e2 baseInt → typed δ Δ Ω Γ e3 ρ → typed δ Δ Ω Γ (.Store e1 e2 e3) baseUnit
    | TYLength : typed δ Δ Ω Γ e (.TTypat (.TArray ρ) δ') → typed δ Δ Ω Γ (.Length e) baseInt
    | TYCas : typed δ Δ Ω Γ e1 (.TTypat (.TArray ρ) δ') → typed δ Δ Ω Γ e2 baseInt → typed δ Δ Ω Γ e3 ρ → typed δ Δ Ω Γ e4 ρ → typed δ Δ Ω Γ (.CAS e1 e2 e3 e4) baseBool
    | TYTAbs : veryPure e → disjointN x.toList (namesEnv fvvTyp Γ) → typed δ Δ (binsert x k Ω) Γ e ρ → typed δ Δ Ω Γ e (.TForall x k ρ)
    | TYTApp : disjointN (fvTyp ρ') (bvTyp ρ) → disjointN (fvvTyp ρ') (bvvTyp ρ) → wkTyp Ω ρ' k → typed δ Δ Ω Γ e (.TForall (some x) k ρ) → typed δ Δ Ω Γ e (vsubstTyp x ρ' ρ)
    | TYFold : δ' ∉ bvTypat σ → disjointN (fvTypat σ) (bvTypat σ) → x ∉ bvvTypat σ → disjointN (fvvTypat σ) (bvvTypat σ) → wkTypat (putName x 0 Ω) σ → typed δ Δ Ω Γ e (.TTypat (vsubstTypat x (.TRec x σ δ') σ) δ') → typed δ Δ Ω Γ (.Fold e) (.TRec x σ δ')
    | TYUnfold : δ' ∉ bvTypat σ → disjointN (fvTypat σ) (bvTypat σ) → x ∉ bvvTypat σ → wkTypat (putName x 0 Ω) σ → disjointN (fvvTypat σ) (bvvTypat σ) → typed δ Δ Ω Γ e (.TRec x σ δ') → typed δ Δ Ω Γ (.Unfold e) (.TTypat (vsubstTypat x (.TRec x σ δ') σ) δ')
    | TYCallPrim : primTyped p ρ1 ρ2 ρ → typed δ Δ Ω Γ e1 ρ1 → typed δ Δ Ω Γ e2 ρ2 → typed δ Δ Ω Γ (.CallPrim p e1 e2) ρ
    | TYApp : List.length δs = List.length δsi → m = extendMap δs δsi (nameMap []) → disjointN δsi (bvTyp ρf ++ bvList ρsf) → Δf' = tsubstConstraints m Δf → ρsf' = tsubstList m ρsf → ρf' = tsubstTyp m ρf → δ = findOpt m δf → allReach Δ Δf' → Forall2_typed δ Δ Ω Γ es ρsf' → typed δ Δ Ω Γ e (.TTypat (.TArrow δs Δf δf ρsf ρf) δe) → typed δ Δ Ω Γ (.Call e es) ρf'
    | TYAbs : List.length bs = List.length ρs → (δ ∉ binderNames δs) → (disjointN (binderNames δs) (fvConstraints Δ)) → (disjointN (binderNames δs) (namesEnv fvTyp Γ)) → ρself = .TTypat (.TArrow δs Δ' δ' ρs ρ) δ → typed δ' (unionC (unionC (constraints [(δ,δ')]) Δ') Δ) Ω (extendMap (self::bs) (ρself::ρs) Γ) e ρ → typed δ Δ Ω Γ (.Clo (.Lam self bs e)) ρself
    | TYLet : typed δ Δ Ω Γ e1 ρ' → typed δ Δ Ω (binsert x ρ' Γ) e2 ρ → typed δ Δ Ω Γ (.Let x e1 e2) ρ
    | TYIf : typed δ Δ Ω Γ e1 baseBool → typed δ Δ Ω Γ e2 ρ → typed δ Δ Ω Γ e3 ρ → typed δ Δ Ω Γ (.If e1 e2 e3) ρ
    | TYPar : δ' ∉ fvTyp ψ1 → δ' ∉ fvTyp ψ2 → typed δ Ω Δ Γ e1 (.TTypat (.TArrow [some δ'] (constraints [(δ,δ')]) δ' [baseUnit] (.TApp ψ1 δ')) δ1) → typed δ Ω Δ Γ e2 (.TTypat (.TArrow [some δ'] (constraints [(δ,δ')]) δ' [baseUnit] (.TApp ψ2 δ')) δ2) → typed δ Ω Δ Γ (.Par e1 e2) (.TTypat (.TProd (.TApp ψ1 δ) (.TApp ψ2 δ)) δ)
    | TYProd : typed δ Δ Ω Γ e1 ρ1 → typed δ Δ Ω Γ e2 ρ2 → typed δ Δ Ω Γ (.Prod e1 e2) (.TTypat (.TProd ρ1 ρ2) δ)
    | TYFst : typed δ Δ Ω Γ e (.TTypat (.TProd ρ1 ρ2) δ') → typed δ Δ Ω Γ (.Fst e) ρ1
    | TYSnd : typed δ Δ Ω Γ e (.TTypat (.TProd ρ1 ρ2) δ') → typed δ Δ Ω Γ (.Snd e) ρ2
    | TYInL : typed δ Δ Ω Γ e ρ1 → typed δ Δ Ω Γ (.InL e) (.TTypat (.TSum ρ1 ρ2) δ)
    | TYInR : typed δ Δ Ω Γ e ρ2 → typed δ Δ Ω Γ (.InR e) (.TTypat (.TSum ρ1 ρ2) δ)
    | TYCase : typed δ Δ Ω Γ e (.TTypat (.TSum ρ1 ρ2) δ') → typed δ Δ Ω (binsert x1 ρ1 Γ) e1 ρ → typed δ Δ Ω (binsert x2 ρ2 Γ) e2 ρ → typed δ Δ Ω Γ (.Case e x1 e1 x2 e2) ρ
    | TYBeta : (beta_typ ρ ρ' ∨ beta_typ ρ' ρ) → typed δ Δ Ω Γ e ρ' → typed δ Δ Ω Γ e ρ
    | TYAlpha : alpha_typ ρ ρ' → typed δ Δ Ω Γ e ρ' → typed δ Δ Ω Γ e ρ
    | TYAlphat : alphat_typ ρ ρ' → typed δ Δ Ω Γ e ρ' → typed δ Δ Ω Γ e ρ
    | TYAlphaJudg : δ' ∉ [δ] ++ fvConstraints Δ ++ namesEnv fvTyp Γ ++ fvTyp ρ → δ' ∉ namesEnv bvTyp Γ ++ bvTyp ρ → δ ∉ namesEnv bvTyp Γ ++ bvTyp ρ → typed δ' (tsubstConstraints (nameMap [(δ,δ')]) Δ) Ω (substEnv (nameMap [(δ,δ')]) Γ) e (tsubstTyp (nameMap [(δ,δ')]) ρ) → typed δ Δ Ω Γ e ρ
    | TYWeakCons : typed δ Δ Ω Γ e ρ → (∀ z ∈ Δ.val, z ∈ Δ'.val) → typed δ Δ' Ω Γ e ρ
    | TYWeakEnv : typed δ Δ Ω Γ e ρ → (∀ x t, List.lookup x Γ.val = some t → List.lookup x Γ'.val = some t) → typed δ Δ Ω Γ' e ρ
    | TYGetInfo : List.lookup x Γ.val = some ρ' → simpleRoot ρ' = some δ' → typed δ (unionC Δ (constraints [(δ',δ)])) Ω Γ e ρ → typed δ Δ Ω Γ e ρ
    | TYSubtime : typed δ Δ Ω Γ e ρ → subtime_typ Δ δ ρ ρ' → typed δ Δ Ω Γ e ρ'
  inductive Forall2_typed : Name → Constraints → NameMap Nat → NameMap Typ → List Expr → List Typ → Prop
    | FTNil : Forall2_typed δ Δ Ω Γ [] []
    | FTCons : typed δ Δ Ω Γ e ρ → Forall2_typed δ Δ Ω Γ es ρs → Forall2_typed δ Δ Ω Γ (e::es) (ρ::ρs)
end
end TypeDis
