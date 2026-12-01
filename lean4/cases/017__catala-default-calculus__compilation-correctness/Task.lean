namespace Catala

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
inductive op where
  | Add | Eq
mutual
inductive term where
  | Var (x : Nat) | App (t u : term) | Lam (t : term)
  | ErrorOnEmpty (t : term) | DefaultPure (t : term) | Default (ts : List term) (j c : term)
  | Empty | Conflict | Value (v : value) | Binop (o : op) (a b : term)
  | Match_ (u a b : term) | ENone | ESome (t : term)
  | Fold (f : term) (ts : List term) (acc : term) | If (t a b : term)
inductive value where
  | boolV (b : Bool) | intV (i : Int) | Closure (body : term) (env : List value)
  | VNone | VUnit | VSome (v : value) | VPure (v : value)
end
open term value

def liftRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1
mutual
def rename (r : Nat → Nat) : term → term
  | .Var x => Var (r x)
  | .App a b => App (rename r a) (rename r b)
  | .Lam a => Lam (rename (liftRen r) a)
  | .ErrorOnEmpty a => ErrorOnEmpty (rename r a)
  | .DefaultPure a => DefaultPure (rename r a)
  | .Default ts a b => Default (renameList r ts) (rename r a) (rename r b)
  | .Empty => Empty 
  | .Conflict => Conflict 
  | .Value v => Value v
  | .Binop o a b => Binop o (rename r a) (rename r b)
  | .Match_ a b c => Match_ (rename r a) (rename r b) (rename (liftRen r) c)
  | .ENone => ENone 
  | .ESome a => ESome (rename r a)
  | .Fold a ts b => Fold (rename r a) (renameList r ts) (rename r b)
  | .If a b c => If (rename r a) (rename r b) (rename r c)
def renameList (r : Nat → Nat) : List term → List term
  | [] => []
  | t :: ts => rename r t :: renameList r ts
end
def liftSub (s : Nat → term) : Nat → term
  | 0 => Var 0
  | n+1 => rename Nat.succ (s n)
mutual
def subst (s : Nat → term) : term → term
  | .Var x => s x
  | .App a b => App (subst s a) (subst s b)
  | .Lam a => Lam (subst (liftSub s) a)
  | .ErrorOnEmpty a => ErrorOnEmpty (subst s a)
  | .DefaultPure a => DefaultPure (subst s a)
  | .Default ts a b => Default (substList s ts) (subst s a) (subst s b)
  | .Empty => Empty 
  | .Conflict => Conflict 
  | .Value v => Value v
  | .Binop o a b => Binop o (subst s a) (subst s b)
  | .Match_ a b c => Match_ (subst s a) (subst s b) (subst (liftSub s) c)
  | .ENone => ENone 
  | .ESome a => ESome (subst s a)
  | .Fold a ts b => Fold (subst s a) (substList s ts) (subst s b)
  | .If a b c => If (subst s a) (subst s b) (subst s c)
def substList (s : Nat → term) : List term → List term
  | [] => []
  | t :: ts => subst s t :: substList s ts
end
def asInt : value → Option Int
  | .intV x => some x
  | .boolV _ | .Closure _ _ | .VNone | .VUnit | .VSome _ | .VPure _ => none
def get_op (o : op) (a b : value) : Option value := do
  let x ← asInt a
  let y ← asInt b
  return match o with
    | .Add => intV (x+y)
    | .Eq => boolV (x == y)
def nthValue : List value → Nat → Option value
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => nthValue xs n
def subst_of_env (s : List value) (n : Nat) := match nthValue s n with
  | some v => Value v
  | none => Var (n - s.length)
def single (u : term) : Nat → term
  | 0 => u
  | n+1 => Var n

inductive sred : term → term → Prop where
  | sred_lam:
    ∀ t,
      sred
        (Lam t)
        (Value (Closure t []))

  | sred_beta:
    ∀ t v sigma',
      sred
        (App (Value (Closure t sigma')) (Value v))
        (subst (subst_of_env (v :: sigma')) t)
  | sred_app_left_conflict:
      ∀ t sigma,
        sred
          (App (Value (Closure t sigma)) Conflict)
          Conflict
  | sred_app_right_conflict:
    ∀ u,
      sred (App Conflict u) Conflict
  | sred_app_right:
    ∀ t u1 u2 sigma,
      sred (u1) (u2) →
      sred
        (App (Value (Closure t sigma)) u1)
        (App (Value (Closure t sigma)) u2)
  | sred_app_left:
    ∀ t1 t2 u,
      sred (t1) (t2) →
      sred
        (App t1 u)
        (App t2 u)

  | sred_binop_finish:
    ∀ op v v1 v2,
    some v = get_op op v1 v2 →
    sred
      (Binop op (Value v1) (Value v2))
      (Value v)
  | sred_binop_right_conflict:
    ∀ op u,
      sred (Binop op Conflict u) Conflict
  | sred_binop_left_conflict:
    ∀ op v,
      sred
        (Binop op (Value v) Conflict)
        Conflict
  | sred_binop_right:
    ∀ op v u1 u2,
      sred (u1) (u2) →
      sred
        (Binop op (Value v) u1)
        (Binop op (Value v) u2)
  | sred_binop_left:
    ∀ op t1 t2 u,
      sred (t1) (t2) →
      sred
        (Binop op t1 u)
        (Binop op t2 u)

  | sred_default_JTrue:
    ∀ tc,
      sred (Default [] (Value (boolV true)) tc) tc
  | sred_default_JFalse:
    ∀ tc,
      sred (Default [] (Value (boolV false)) tc) Empty
  | sred_default_JConflict:
    ∀ tc,
      sred (Default [] Conflict tc) Conflict
  | sred_default_J:
    ∀ tj1 tj2 tc,
      sred tj1 tj2 →
      sred (Default [] tj1 tc) (Default [] tj2 tc)
  | sred_default_Conflict:
    ∀ ts vi vj tjust tcons,
      sred (Default ((Value (VPure vi))::(Value (VPure vj))::ts) tjust tcons) Conflict
  | sred_default_E_value:
    ∀ vi tjust tcons,
      sred (Default [Value (VPure vi)] tjust tcons) (Value (VPure vi))
  | sred_default_E_zero_conflict:
    ∀ ts2 tjust tcons,
      sred (Default (Conflict::ts2) tjust tcons) Conflict
  | sred_default_E_one_conflict:
    ∀ vi ts2 tjust tcons,
      sred (Default ((Value (VPure vi))::Conflict::ts2) tjust tcons) Conflict
  
  | sred_default_E_one_empty:
    ∀ vi ts tjust tcons,
      sred
        (Default ((Value (VPure vi))::Empty::ts) tjust tcons)
        (Default ((Value (VPure vi))::ts) tjust tcons)
  | sred_default_E_zero_empty:
    ∀ ts2 tj tc,
      sred (Default (Empty::ts2) tj tc) (Default ts2 tj tc)

  | sred_default_E_one:
    ∀ vi tj tj' ts3 tjust tcons,
      sred tj tj' →
      sred
        (Default ((Value (VPure vi))::tj::ts3) tjust tcons)
        (Default ((Value (VPure vi))::tj'::ts3) tjust tcons)
  | sred_default_E_zero:
    ∀ ti ti' ts2 tj tc,
      sred ti ti' →
      sred (Default (ti::ts2) tj tc) (Default (ti'::ts2) tj tc)

  | sred_match_None:
    ∀ t1 t2,
      sred (Match_ (Value (VNone)) t1 t2) t1
  | sred_match_Some:
    ∀ v t1 t2,
      sred (Match_ (Value (VSome v)) t1 t2) (subst (single (Value v)) t2)
  | sred_match_conflict:
    ∀ t1 t2,
      sred
        (Match_ Conflict t1 t2)
        Conflict
  | sred_match_cond:
    ∀ u1 u2 t1 t2,
      sred u1 u2 →
      sred (Match_ u1 t1 t2) (Match_ u2 t1 t2)

  | sred_None:
    sred ENone (Value VNone)

  | sred_Some_conflict:
    sred (ESome Conflict) Conflict
  | sred_Some:
    ∀ v,
      sred (ESome (Value v)) (Value (VSome v))
  | sred_Some_context:
    ∀ t1 t2,
      sred t1 t2 →
      sred (ESome t1) (ESome t2)

  | sred_if_cond_conflict:
    ∀ ta tb,
      sred (If Conflict ta tb) Conflict
  | sred_if_true:
    ∀ ta tb,
      sred (If (Value (boolV true)) ta tb) ta
  | sred_if_false:
    ∀ ta tb,
      sred (If (Value (boolV false)) ta tb) tb
  | sred_if_cond:
    ∀ u1 u2 ta tb,
      sred u1 u2 →
      sred (If u1 ta tb) (If u2 ta tb)

  | sred_ErrorOnEmpty:
    ∀ ta tb,
      sred ta tb →
      sred (ErrorOnEmpty ta) (ErrorOnEmpty tb)
  | sred_eoe_empty:
    sred (ErrorOnEmpty Empty) (Conflict)
  | sred_eoe_value:
    ∀ v,
      sred (ErrorOnEmpty (Value (VPure v))) (Value v)
  | sred_eoe_conflict:
    sred (ErrorOnEmpty Conflict) (Conflict)

  | sred_DefaultPure_value:
    ∀ v,
      sred (DefaultPure (Value v)) (Value (VPure v))
  | sred_DefaultPure:
    ∀ ta tb,
      sred ta tb →
      sred (DefaultPure ta) (DefaultPure tb)
  | sred_DefaultPure_conflit:
    sred (DefaultPure Conflict) Conflict

  | sred_Fold_rec:
    ∀ f h t v,
    sred
      (Fold f (h::t) (Value v))
      (Fold f (t) (App (App f h) (Value v)))
  | sred_Fold_init:
    ∀ f v,
    sred
      (Fold f ([]) (Value v))
      (Value v)
  | sred_Fold_step:
    ∀ f ts t1 t2,
    sred t1 t2 →
    sred
      (Fold f ts t1)
      (Fold f ts t2)
  | sred_Fold_Conflict:
    ∀ f ts ,
    sred
      (Fold f ts Conflict)
      (Conflict)


def process_exceptions := Lam (Lam (Match_ (Var 0) (Var 1) (Match_ (Var 2) (Var 1) Conflict)))
mutual
def trans : term → term
  | .Var x => Var x
  | .App a b => App (trans a) (trans b)
  | .Lam a => Lam (trans a)
  | .Value v => Value (transValue v)
  | .Binop o a b => Binop o (trans a) (trans b)
  | .Match_ u a b => Match_ (trans u) (trans a) (trans b)
  | .ENone => ENone
  | .ESome e => ESome (trans e)
  | .If e a b => If (trans e) (trans a) (trans b)
  | .Fold f ts acc => Fold (trans f) (transList ts) (trans acc)
  | .ErrorOnEmpty t => Match_ (trans t) Conflict (Var 0)
  | .DefaultPure t => ESome (trans t)
  | .Default ts j c => Match_ (Fold process_exceptions (transList ts) ENone)
      (If (trans j) (trans c) ENone) (ESome (Var 0))
  | .Empty => ENone
  | .Conflict => Conflict
def transValue : value → value
  | .boolV b => boolV b
  | .intV i => intV i
  | .Closure t s => Closure (trans t) (transEnv s)
  | .VNone => VNone
  | .VUnit => VUnit
  | .VSome v => VSome (transValue v)
  | .VPure v => VSome (transValue v)
def transList : List term → List term
  | [] => []
  | t :: ts => trans t :: transList ts
def transEnv : List value → List value
  | [] => []
  | v :: vs => transValue v :: transEnv vs
end

inductive star (r : α → α → Prop) : α → α → Prop where
  | refl : star r a a
  | step : r a b → star r b c → star r a c
theorem correction_small_steps : ∀ s1 s2, sred s1 s2 →
    ∃ target, star sred (trans s1) target ∧ star sred (trans s2) target := by sorry
end Catala
