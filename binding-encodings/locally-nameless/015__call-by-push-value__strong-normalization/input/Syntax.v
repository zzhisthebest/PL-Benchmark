Require Export fintype.

Inductive value (nvalue : Set) : Type :=
  | var_value : nvalue -> value (nvalue)
  | u : value (nvalue)
  | pair : value (nvalue) -> value (nvalue) -> value (nvalue)
  | inj : bool  -> value (nvalue) -> value (nvalue)
  | thunk : comp (nvalue) -> value (nvalue)
 with comp (nvalue : Set) : Type :=
  | cu : comp (nvalue)
  | force : value (nvalue) -> comp (nvalue)
  | lambda : comp (option nvalue) -> comp (nvalue)
  | app : comp (nvalue) -> value (nvalue) -> comp (nvalue)
  | tuple : comp (nvalue) -> comp (nvalue) -> comp (nvalue)
  | ret : value (nvalue) -> comp (nvalue)
  | letin : comp (nvalue) -> comp (option nvalue) -> comp (nvalue)
  | proj : bool  -> comp (nvalue) -> comp (nvalue)
  | caseZ : value (nvalue) -> comp (nvalue)
  | caseS : value (nvalue) -> comp (option nvalue) -> comp (option nvalue) -> comp (nvalue)
  | caseP : value (nvalue) -> comp (option (option nvalue)) -> comp (nvalue).

Definition upRen_value_value { m : Set } { n : Set } (xi : m -> n) : _ :=
  up_ren xi.

Fixpoint ren_value { mvalue : Set } { nvalue : Set } (xivalue : mvalue -> nvalue) (s : value (mvalue)) : _ :=
    match s with
    | var_value (_) s => (var_value (nvalue)) (xivalue s)
    | u (_)  => u (nvalue)
    | pair (_) s0 s1 => pair (nvalue) (ren_value xivalue s0) (ren_value xivalue s1)
    | inj (_) s0 s1 => inj (nvalue) s0 (ren_value xivalue s1)
    | thunk (_) s0 => thunk (nvalue) (ren_comp xivalue s0)
    end
 with ren_comp { mvalue : Set } { nvalue : Set } (xivalue : mvalue -> nvalue) (s : comp (mvalue)) : _ :=
    match s with
    | cu (_)  => cu (nvalue)
    | force (_) s0 => force (nvalue) (ren_value xivalue s0)
    | lambda (_) s0 => lambda (nvalue) (ren_comp (upRen_value_value xivalue) s0)
    | app (_) s0 s1 => app (nvalue) (ren_comp xivalue s0) (ren_value xivalue s1)
    | tuple (_) s0 s1 => tuple (nvalue) (ren_comp xivalue s0) (ren_comp xivalue s1)
    | ret (_) s0 => ret (nvalue) (ren_value xivalue s0)
    | letin (_) s0 s1 => letin (nvalue) (ren_comp xivalue s0) (ren_comp (upRen_value_value xivalue) s1)
    | proj (_) s0 s1 => proj (nvalue) s0 (ren_comp xivalue s1)
    | caseZ (_) s0 => caseZ (nvalue) (ren_value xivalue s0)
    | caseS (_) s0 s1 s2 => caseS (nvalue) (ren_value xivalue s0) (ren_comp (upRen_value_value xivalue) s1) (ren_comp (upRen_value_value xivalue) s2)
    | caseP (_) s0 s1 => caseP (nvalue) (ren_value xivalue s0) (ren_comp (upRen_value_value (upRen_value_value xivalue)) s1)
    end.

Definition up_value_value { m : Set } { nvalue : Set } (sigma : m -> value (nvalue)) : _ :=
  scons ((var_value (option nvalue)) var_zero) (funcomp (ren_value shift) sigma).

Fixpoint subst_value { mvalue : Set } { nvalue : Set } (sigmavalue : mvalue -> value (nvalue)) (s : value (mvalue)) : _ :=
    match s with
    | var_value (_) s => sigmavalue s
    | u (_)  => u (nvalue)
    | pair (_) s0 s1 => pair (nvalue) (subst_value sigmavalue s0) (subst_value sigmavalue s1)
    | inj (_) s0 s1 => inj (nvalue) s0 (subst_value sigmavalue s1)
    | thunk (_) s0 => thunk (nvalue) (subst_comp sigmavalue s0)
    end
 with subst_comp { mvalue : Set } { nvalue : Set } (sigmavalue : mvalue -> value (nvalue)) (s : comp (mvalue)) : _ :=
    match s with
    | cu (_)  => cu (nvalue)
    | force (_) s0 => force (nvalue) (subst_value sigmavalue s0)
    | lambda (_) s0 => lambda (nvalue) (subst_comp (up_value_value sigmavalue) s0)
    | app (_) s0 s1 => app (nvalue) (subst_comp sigmavalue s0) (subst_value sigmavalue s1)
    | tuple (_) s0 s1 => tuple (nvalue) (subst_comp sigmavalue s0) (subst_comp sigmavalue s1)
    | ret (_) s0 => ret (nvalue) (subst_value sigmavalue s0)
    | letin (_) s0 s1 => letin (nvalue) (subst_comp sigmavalue s0) (subst_comp (up_value_value sigmavalue) s1)
    | proj (_) s0 s1 => proj (nvalue) s0 (subst_comp sigmavalue s1)
    | caseZ (_) s0 => caseZ (nvalue) (subst_value sigmavalue s0)
    | caseS (_) s0 s1 s2 => caseS (nvalue) (subst_value sigmavalue s0) (subst_comp (up_value_value sigmavalue) s1) (subst_comp (up_value_value sigmavalue) s2)
    | caseP (_) s0 s1 => caseP (nvalue) (subst_value sigmavalue s0) (subst_comp (up_value_value (up_value_value sigmavalue)) s1)
    end.

Arguments var_value {nvalue}.

Arguments u {nvalue}.

Arguments pair {nvalue}.

Arguments inj {nvalue}.

Arguments thunk {nvalue}.

Arguments cu {nvalue}.

Arguments force {nvalue}.

Arguments lambda {nvalue}.

Arguments app {nvalue}.

Arguments tuple {nvalue}.

Arguments ret {nvalue}.

Arguments letin {nvalue}.

Arguments proj {nvalue}.

Arguments caseZ {nvalue}.

Arguments caseS {nvalue}.

Arguments caseP {nvalue}.

Instance Subst_comp : Subst1 value comp := @subst_comp .

Instance VarInstance_value : Var value := @var_value .

Notation "x '__value'" := (@ids value VarInstance_value (_) x) (at level 30, format "x __value") : subst_scope.

Notation "⇑__value" := (@up_value_value (_)) (only printing) : subst_scope.
