Require Export fintype.
Unset Implicit Arguments.
Inductive value_view (n:nat) (V C:Type) : Type :=
 | v_var_value : fin n -> value_view n V C
 | v_u : value_view n V C
 | v_pair : V -> V -> value_view n V C
 | v_inj : bool -> V -> value_view n V C
 | v_thunk : C -> value_view n V C.
Arguments v_var_value {n V C}.
Arguments v_u {n V C}.
Arguments v_pair {n V C}.
Arguments v_inj {n V C}.
Arguments v_thunk {n V C}.
Inductive comp_view (n:nat) (V C B D:Type) : Type :=
 | v_cu : comp_view n V C B D
 | v_force : V -> comp_view n V C B D
 | v_lambda : B -> comp_view n V C B D
 | v_app : C -> V -> comp_view n V C B D
 | v_tuple : C -> C -> comp_view n V C B D
 | v_ret : V -> comp_view n V C B D
 | v_letin : C -> B -> comp_view n V C B D
 | v_proj : bool -> C -> comp_view n V C B D
 | v_caseZ : V -> comp_view n V C B D
 | v_caseS : V -> B -> B -> comp_view n V C B D
 | v_caseP : V -> D -> comp_view n V C B D.
Arguments v_cu {n V C B D}.
Arguments v_force {n V C B D}.
Arguments v_lambda {n V C B D}.
Arguments v_app {n V C B D}.
Arguments v_tuple {n V C B D}.
Arguments v_ret {n V C B D}.
Arguments v_letin {n V C B D}.
Arguments v_proj {n V C B D}.
Arguments v_caseZ {n V C B D}.
Arguments v_caseS {n V C B D}.
Arguments v_caseP {n V C B D}.
Module Type HigherOrder.
Parameter value comp one_body two_body : nat -> Type.
Parameter var_value : forall {n}, fin n -> value n.
Parameter u : forall {n}, value n.
Parameter pair : forall {n}, value n -> value n -> value n.
Parameter inj : forall {n}, bool -> value n -> value n.
Parameter thunk : forall {n}, comp n -> value n.
Parameter view_value : forall {n}, value n -> value_view n (value n) (comp n).
Definition pack_value {n} (e:value_view n (value n) (comp n)) : value n := match e with
 | v_var_value p0 => var_value p0
 | v_u  => u 
 | v_pair p0 p1 => pair p0 p1
 | v_inj p0 p1 => inj p0 p1
 | v_thunk p0 => thunk p0
 end.
Parameter pack_value_view : forall n (e:value n),pack_value (view_value e)=e.
Parameter view_var_value : forall n p0, view_value (@var_value n p0)=v_var_value p0.
Parameter view_u : forall n , view_value (@u n )=v_u .
Parameter view_pair : forall n p0 p1, view_value (@pair n p0 p1)=v_pair p0 p1.
Parameter view_inj : forall n p0 p1, view_value (@inj n p0 p1)=v_inj p0 p1.
Parameter view_thunk : forall n p0, view_value (@thunk n p0)=v_thunk p0.
Parameter cu : forall {n}, comp n.
Parameter force : forall {n}, value n -> comp n.
Parameter lambda : forall {n}, one_body n -> comp n.
Parameter app : forall {n}, comp n -> value n -> comp n.
Parameter tuple : forall {n}, comp n -> comp n -> comp n.
Parameter ret : forall {n}, value n -> comp n.
Parameter letin : forall {n}, comp n -> one_body n -> comp n.
Parameter proj : forall {n}, bool -> comp n -> comp n.
Parameter caseZ : forall {n}, value n -> comp n.
Parameter caseS : forall {n}, value n -> one_body n -> one_body n -> comp n.
Parameter caseP : forall {n}, value n -> two_body n -> comp n.
Parameter view_comp : forall {n}, comp n -> comp_view n (value n) (comp n) (one_body n) (two_body n).
Definition pack_comp {n} (e:comp_view n (value n) (comp n) (one_body n) (two_body n)) : comp n := match e with
 | v_cu  => cu 
 | v_force p0 => force p0
 | v_lambda p0 => lambda p0
 | v_app p0 p1 => app p0 p1
 | v_tuple p0 p1 => tuple p0 p1
 | v_ret p0 => ret p0
 | v_letin p0 p1 => letin p0 p1
 | v_proj p0 p1 => proj p0 p1
 | v_caseZ p0 => caseZ p0
 | v_caseS p0 p1 p2 => caseS p0 p1 p2
 | v_caseP p0 p1 => caseP p0 p1
 end.
Parameter pack_comp_view : forall n (e:comp n),pack_comp (view_comp e)=e.
Parameter view_cu : forall n , view_comp (@cu n )=v_cu .
Parameter view_force : forall n p0, view_comp (@force n p0)=v_force p0.
Parameter view_lambda : forall n p0, view_comp (@lambda n p0)=v_lambda p0.
Parameter view_app : forall n p0 p1, view_comp (@app n p0 p1)=v_app p0 p1.
Parameter view_tuple : forall n p0 p1, view_comp (@tuple n p0 p1)=v_tuple p0 p1.
Parameter view_ret : forall n p0, view_comp (@ret n p0)=v_ret p0.
Parameter view_letin : forall n p0 p1, view_comp (@letin n p0 p1)=v_letin p0 p1.
Parameter view_proj : forall n p0 p1, view_comp (@proj n p0 p1)=v_proj p0 p1.
Parameter view_caseZ : forall n p0, view_comp (@caseZ n p0)=v_caseZ p0.
Parameter view_caseS : forall n p0 p1 p2, view_comp (@caseS n p0 p1 p2)=v_caseS p0 p1 p2.
Parameter view_caseP : forall n p0 p1, view_comp (@caseP n p0 p1)=v_caseP p0 p1.
Definition env n m := fin n -> value m.
Definition same_env n : env n n := @var_value n.
Definition fn1 n := forall m,env n m -> value m -> comp m.
Definition fn2 n := forall m,env n m -> value m -> value m -> comp m.
Parameter run1 : forall {n},one_body n -> fn1 n.
Parameter run2 : forall {n},two_body n -> fn2 n.
Parameter bind1 : forall {n},fn1 n -> one_body n.
Parameter bind2 : forall {n},fn2 n -> two_body n.
Parameter subst_value : forall {n m}, env n m -> value n -> value m.
Parameter subst_comp : forall {n m}, env n m -> comp n -> comp m.
Parameter weaken_env : forall {n m},env n m -> env (S n) (S m).
Parameter subst_one : forall {n m},env n m -> one_body n -> one_body m.
Parameter subst_two : forall {n m},env n m -> two_body n -> two_body m.
Definition outer1 n : env n (S n) := fun i=>@var_value (S n) (Some i).
Definition outer2 n : env n (S(S n)) := fun i=>@var_value (S(S n)) (Some (Some i)).
Definition first1 n := @var_value (S n) None.
Definition first2 n := @var_value (S(S n)) (Some None).
Definition second2 n := @var_value (S(S n)) None.
Definition fresh1 {n} (b:one_body n) := run1 b (S n) (outer1 n) (first1 n).
Definition fresh2 {n} (b:two_body n) := run2 b (S(S n)) (outer2 n) (first2 n) (second2 n).
Definition Body1 {n} (f:fn1 n) := exists b,forall m env x,f m env x=run1 b m env x.
Definition Body2 {n} (f:fn2 n) := exists b,forall m env x y,f m env x y=run2 b m env x y.
Parameter bind_run1 : forall n (b:one_body n), bind1 (run1 b)=b.
Parameter run_bind1 : forall n (f:fn1 n),Body1 f -> forall m s x,run1 (bind1 f) m s x=f m s x.
Parameter run1_from_fresh : forall n (b:one_body n) m s x,run1 b m s x=subst_comp (scons x s) (fresh1 b).
Parameter fresh1_bind : forall n (f:fn1 n),fresh1 (bind1 f)=f (S n) (outer1 n) (first1 n).
Parameter fresh1_subst : forall n m (s:env n m) (b:one_body n),fresh1 (subst_one s b)=subst_comp (weaken_env s) (fresh1 b).
Parameter bind_run2 : forall n (b:two_body n), bind2 (run2 b)=b.
Parameter run_bind2 : forall n (f:fn2 n),Body2 f -> forall m s x y,run2 (bind2 f) m s x y=f m s x y.
Parameter run2_from_fresh : forall n (b:two_body n) m s x y,run2 b m s x y=subst_comp (scons y (scons x s)) (fresh2 b).
Parameter fresh2_bind : forall n (f:fn2 n),fresh2 (bind2 f)=f (S(S n)) (outer2 n) (first2 n) (second2 n).
Parameter fresh2_subst : forall n m (s:env n m) (b:two_body n),fresh2 (subst_two s b)=subst_comp (weaken_env (weaken_env s)) (fresh2 b).
Parameter subst_var_value : forall n m (env0:env n m) p0,subst_value env0 (@var_value n p0)=env0 p0.
Parameter subst_u : forall n m (env0:env n m) ,subst_value env0 (@u n )=@u m .
Parameter subst_pair : forall n m (env0:env n m) p0 p1,subst_value env0 (@pair n p0 p1)=@pair m (subst_value env0 p0) (subst_value env0 p1).
Parameter subst_inj : forall n m (env0:env n m) p0 p1,subst_value env0 (@inj n p0 p1)=@inj m p0 (subst_value env0 p1).
Parameter subst_thunk : forall n m (env0:env n m) p0,subst_value env0 (@thunk n p0)=@thunk m (subst_comp env0 p0).
Parameter subst_cu : forall n m (env0:env n m) ,subst_comp env0 (@cu n )=@cu m .
Parameter subst_force : forall n m (env0:env n m) p0,subst_comp env0 (@force n p0)=@force m (subst_value env0 p0).
Parameter subst_lambda : forall n m (env0:env n m) p0,subst_comp env0 (@lambda n p0)=@lambda m (subst_one env0 p0).
Parameter subst_app : forall n m (env0:env n m) p0 p1,subst_comp env0 (@app n p0 p1)=@app m (subst_comp env0 p0) (subst_value env0 p1).
Parameter subst_tuple : forall n m (env0:env n m) p0 p1,subst_comp env0 (@tuple n p0 p1)=@tuple m (subst_comp env0 p0) (subst_comp env0 p1).
Parameter subst_ret : forall n m (env0:env n m) p0,subst_comp env0 (@ret n p0)=@ret m (subst_value env0 p0).
Parameter subst_letin : forall n m (env0:env n m) p0 p1,subst_comp env0 (@letin n p0 p1)=@letin m (subst_comp env0 p0) (subst_one env0 p1).
Parameter subst_proj : forall n m (env0:env n m) p0 p1,subst_comp env0 (@proj n p0 p1)=@proj m p0 (subst_comp env0 p1).
Parameter subst_caseZ : forall n m (env0:env n m) p0,subst_comp env0 (@caseZ n p0)=@caseZ m (subst_value env0 p0).
Parameter subst_caseS : forall n m (env0:env n m) p0 p1 p2,subst_comp env0 (@caseS n p0 p1 p2)=@caseS m (subst_value env0 p0) (subst_one env0 p1) (subst_one env0 p2).
Parameter subst_caseP : forall n m (env0:env n m) p0 p1,subst_comp env0 (@caseP n p0 p1)=@caseP m (subst_value env0 p0) (subst_two env0 p1).
Parameter syntax_ind : forall (Pvalue:forall n,value n->Prop) (Pcomp:forall n,comp n->Prop),
 (forall n (p0:fin n), Pvalue n (@var_value n p0)) ->
 (forall n , Pvalue n (@u n )) ->
 (forall n (p0:value n) (p1:value n), Pvalue n p0 -> Pvalue n p1 -> Pvalue n (@pair n p0 p1)) ->
 (forall n (p0:bool) (p1:value n), Pvalue n p1 -> Pvalue n (@inj n p0 p1)) ->
 (forall n (p0:comp n), Pcomp n p0 -> Pvalue n (@thunk n p0)) ->
 (forall n , Pcomp n (@cu n )) ->
 (forall n (p0:value n), Pvalue n p0 -> Pcomp n (@force n p0)) ->
 (forall n (p0:one_body n), Pcomp (S n) (fresh1 p0) -> Pcomp n (@lambda n p0)) ->
 (forall n (p0:comp n) (p1:value n), Pcomp n p0 -> Pvalue n p1 -> Pcomp n (@app n p0 p1)) ->
 (forall n (p0:comp n) (p1:comp n), Pcomp n p0 -> Pcomp n p1 -> Pcomp n (@tuple n p0 p1)) ->
 (forall n (p0:value n), Pvalue n p0 -> Pcomp n (@ret n p0)) ->
 (forall n (p0:comp n) (p1:one_body n), Pcomp n p0 -> Pcomp (S n) (fresh1 p1) -> Pcomp n (@letin n p0 p1)) ->
 (forall n (p0:bool) (p1:comp n), Pcomp n p1 -> Pcomp n (@proj n p0 p1)) ->
 (forall n (p0:value n), Pvalue n p0 -> Pcomp n (@caseZ n p0)) ->
 (forall n (p0:value n) (p1:one_body n) (p2:one_body n), Pvalue n p0 -> Pcomp (S n) (fresh1 p1) -> Pcomp (S n) (fresh1 p2) -> Pcomp n (@caseS n p0 p1 p2)) ->
 (forall n (p0:value n) (p1:two_body n), Pvalue n p0 -> Pcomp (S(S n)) (fresh2 p1) -> Pcomp n (@caseP n p0 p1)) ->
 forall n,(forall v,Pvalue n v) /\ (forall c,Pcomp n c).
Parameter weaken_outer : forall n m (s:env n m) (i:fin n),weaken_env s (Some i) = subst_value (outer1 m) (s i).
Parameter weaken_bound : forall n m (s:env n m),weaken_env s None=first1 m.
End HigherOrder.
Module Export Syntax : HigherOrder.
Module R.
Inductive value (nvalue : nat) : Type :=
  | var_value : fin (nvalue) -> value (nvalue)
  | u : value (nvalue)
  | pair : value (nvalue) -> value (nvalue) -> value (nvalue)
  | inj : bool  -> value (nvalue) -> value (nvalue)
  | thunk : comp (nvalue) -> value (nvalue)
 with comp (nvalue : nat) : Type :=
  | cu : comp (nvalue)
  | force : value (nvalue) -> comp (nvalue)
  | lambda : comp (S nvalue) -> comp (nvalue)
  | app : comp (nvalue) -> value (nvalue) -> comp (nvalue)
  | tuple : comp (nvalue) -> comp (nvalue) -> comp (nvalue)
  | ret : value (nvalue) -> comp (nvalue)
  | letin : comp (nvalue) -> comp (S nvalue) -> comp (nvalue)
  | proj : bool  -> comp (nvalue) -> comp (nvalue)
  | caseZ : value (nvalue) -> comp (nvalue)
  | caseS : value (nvalue) -> comp (S nvalue) -> comp (S nvalue) -> comp (nvalue)
  | caseP : value (nvalue) -> comp (S (S nvalue)) -> comp (nvalue).

Definition upRen_value_value { m : nat } { n : nat } (xi : fin (m) -> fin (n)) : _ :=
  up_ren xi.

Fixpoint ren_value { mvalue : nat } { nvalue : nat } (xivalue : fin (mvalue) -> fin (nvalue)) (s : value (mvalue)) : _ :=
    match s with
    | var_value (_) s => (var_value (nvalue)) (xivalue s)
    | u (_)  => u (nvalue)
    | pair (_) s0 s1 => pair (nvalue) (ren_value xivalue s0) (ren_value xivalue s1)
    | inj (_) s0 s1 => inj (nvalue) s0 (ren_value xivalue s1)
    | thunk (_) s0 => thunk (nvalue) (ren_comp xivalue s0)
    end
 with ren_comp { mvalue : nat } { nvalue : nat } (xivalue : fin (mvalue) -> fin (nvalue)) (s : comp (mvalue)) : _ :=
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

Definition up_value_value { m : nat } { nvalue : nat } (sigma : fin (m) -> value (nvalue)) : _ :=
  scons ((var_value (S nvalue)) var_zero) (funcomp (ren_value shift) sigma).

Fixpoint subst_value { mvalue : nat } { nvalue : nat } (sigmavalue : fin (mvalue) -> value (nvalue)) (s : value (mvalue)) : _ :=
    match s with
    | var_value (_) s => sigmavalue s
    | u (_)  => u (nvalue)
    | pair (_) s0 s1 => pair (nvalue) (subst_value sigmavalue s0) (subst_value sigmavalue s1)
    | inj (_) s0 s1 => inj (nvalue) s0 (subst_value sigmavalue s1)
    | thunk (_) s0 => thunk (nvalue) (subst_comp sigmavalue s0)
    end
 with subst_comp { mvalue : nat } { nvalue : nat } (sigmavalue : fin (mvalue) -> value (nvalue)) (s : comp (mvalue)) : _ :=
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
End R.
Definition value:=R.value.
Definition comp:=R.comp.
Definition one_body n:=comp (S n).
Definition two_body n:=comp (S(S n)).
Definition var_value {n} := @R.var_value n.
Definition u {n} := @R.u n.
Definition pair {n} := @R.pair n.
Definition inj {n} := @R.inj n.
Definition thunk {n} := @R.thunk n.
Definition view_value {n} (e:value n) : value_view n (value n) (comp n) := match e with
 | @R.var_value _ p0 => v_var_value p0
 | @R.u _  => v_u 
 | @R.pair _ p0 p1 => v_pair p0 p1
 | @R.inj _ p0 p1 => v_inj p0 p1
 | @R.thunk _ p0 => v_thunk p0
 end.
Definition pack_value {n} (e:value_view n (value n) (comp n)) : value n := match e with
 | v_var_value p0 => var_value p0
 | v_u  => u 
 | v_pair p0 p1 => pair p0 p1
 | v_inj p0 p1 => inj p0 p1
 | v_thunk p0 => thunk p0
 end.
Definition cu {n} := @R.cu n.
Definition force {n} := @R.force n.
Definition lambda {n} := @R.lambda n.
Definition app {n} := @R.app n.
Definition tuple {n} := @R.tuple n.
Definition ret {n} := @R.ret n.
Definition letin {n} := @R.letin n.
Definition proj {n} := @R.proj n.
Definition caseZ {n} := @R.caseZ n.
Definition caseS {n} := @R.caseS n.
Definition caseP {n} := @R.caseP n.
Definition view_comp {n} (e:comp n) : comp_view n (value n) (comp n) (one_body n) (two_body n) := match e with
 | @R.cu _  => v_cu 
 | @R.force _ p0 => v_force p0
 | @R.lambda _ p0 => v_lambda p0
 | @R.app _ p0 p1 => v_app p0 p1
 | @R.tuple _ p0 p1 => v_tuple p0 p1
 | @R.ret _ p0 => v_ret p0
 | @R.letin _ p0 p1 => v_letin p0 p1
 | @R.proj _ p0 p1 => v_proj p0 p1
 | @R.caseZ _ p0 => v_caseZ p0
 | @R.caseS _ p0 p1 p2 => v_caseS p0 p1 p2
 | @R.caseP _ p0 p1 => v_caseP p0 p1
 end.
Definition pack_comp {n} (e:comp_view n (value n) (comp n) (one_body n) (two_body n)) : comp n := match e with
 | v_cu  => cu 
 | v_force p0 => force p0
 | v_lambda p0 => lambda p0
 | v_app p0 p1 => app p0 p1
 | v_tuple p0 p1 => tuple p0 p1
 | v_ret p0 => ret p0
 | v_letin p0 p1 => letin p0 p1
 | v_proj p0 p1 => proj p0 p1
 | v_caseZ p0 => caseZ p0
 | v_caseS p0 p1 p2 => caseS p0 p1 p2
 | v_caseP p0 p1 => caseP p0 p1
 end.
Definition env n m := fin n -> value m.
Definition same_env n : env n n := @var_value n.
Definition fn1 n := forall m,env n m -> value m -> comp m.
Definition fn2 n := forall m,env n m -> value m -> value m -> comp m.
Definition run1 {n} (b:one_body n) : fn1 n := fun m env x => R.subst_comp (scons x env) b.
Definition run2 {n} (b:two_body n) : fn2 n := fun m env x y => R.subst_comp (scons y (scons x env)) b.
Definition outer1 n : env n (S n) := fun i=>@var_value (S n) (Some i).
Definition outer2 n : env n (S(S n)) := fun i=>@var_value (S(S n)) (Some (Some i)).
Definition first1 n := @var_value (S n) None.
Definition first2 n := @var_value (S(S n)) (Some None).
Definition second2 n := @var_value (S(S n)) None.
Definition fresh1 {n} (b:one_body n) := run1 b (S n) (outer1 n) (first1 n).
Definition fresh2 {n} (b:two_body n) := run2 b (S(S n)) (outer2 n) (first2 n) (second2 n).
Definition Body1 {n} (f:fn1 n) := exists b,forall m env x,f m env x=run1 b m env x.
Definition Body2 {n} (f:fn2 n) := exists b,forall m env x y,f m env x y=run2 b m env x y.
Definition bind1 {n} (f:fn1 n) : one_body n := f (S n) (outer1 n) (first1 n).
Definition bind2 {n} (f:fn2 n) : two_body n := f (S(S n)) (outer2 n) (first2 n) (second2 n).
Definition subst_value := @R.subst_value.
Definition subst_comp := @R.subst_comp.
Definition weaken_env := @R.up_value_value.
Arguments subst_value {n m} : rename.
Arguments subst_comp {n m} : rename.
Arguments weaken_env {n m} : rename.
Definition subst_one {n m} (s:env n m) (b:one_body n) : one_body m := subst_comp (weaken_env s) b.
Definition subst_two {n m} (s:env n m) (b:two_body n) : two_body m := subst_comp (weaken_env (weaken_env s)) b.
Scheme valI := Induction for R.value Sort Prop with cmpI := Induction for R.comp Sort Prop.
Combined Scheme bothI from valI,cmpI.
Lemma lifted_ident : forall n (s:env n n), (forall x,s x=var_value x) -> forall i, weaken_env s i=var_value i.
Proof. intros n s H [x|]; cbn; [unfold funcomp; rewrite H|]; reflexivity. Qed.
Lemma ident_pair : forall n,
 (forall (v:value n) (s:env n n), (forall x,s x=var_value x) -> subst_value s v=v) /\
 (forall (c:comp n) (s:env n n), (forall x,s x=var_value x) -> subst_comp s c=c).
Proof. apply (bothI
 (fun n v=>forall s:env n n,(forall x,s x=var_value x)->subst_value s v=v)
 (fun n c=>forall s:env n n,(forall x,s x=var_value x)->subst_comp s c=c));
 intros; cbn; try reflexivity; try solve [auto]; f_equal; match goal with I:forall s, _ -> _ = ?e |- _ = ?e => apply I end;
 repeat apply lifted_ident; assumption. Qed.
Lemma generic1 : forall n (b:one_body n), fresh1 b=b.
Proof. intros n b; apply (proj2 (ident_pair (S n))); intros [i|]; reflexivity. Qed.
Lemma generic2 : forall n (b:two_body n), fresh2 b=b.
Proof. intros n b; apply (proj2 (ident_pair (S(S n)))); intros [[i|]|]; reflexivity. Qed.
Lemma pack_value_view : forall n (e:value n),pack_value (view_value e)=e.
Proof. intros n e; destruct e; reflexivity. Qed.
Lemma view_var_value : forall n p0, view_value (@var_value n p0)=v_var_value p0.
Proof. reflexivity. Qed.
Lemma view_u : forall n , view_value (@u n )=v_u .
Proof. reflexivity. Qed.
Lemma view_pair : forall n p0 p1, view_value (@pair n p0 p1)=v_pair p0 p1.
Proof. reflexivity. Qed.
Lemma view_inj : forall n p0 p1, view_value (@inj n p0 p1)=v_inj p0 p1.
Proof. reflexivity. Qed.
Lemma view_thunk : forall n p0, view_value (@thunk n p0)=v_thunk p0.
Proof. reflexivity. Qed.
Lemma pack_comp_view : forall n (e:comp n),pack_comp (view_comp e)=e.
Proof. intros n e; destruct e; reflexivity. Qed.
Lemma view_cu : forall n , view_comp (@cu n )=v_cu .
Proof. reflexivity. Qed.
Lemma view_force : forall n p0, view_comp (@force n p0)=v_force p0.
Proof. reflexivity. Qed.
Lemma view_lambda : forall n p0, view_comp (@lambda n p0)=v_lambda p0.
Proof. reflexivity. Qed.
Lemma view_app : forall n p0 p1, view_comp (@app n p0 p1)=v_app p0 p1.
Proof. reflexivity. Qed.
Lemma view_tuple : forall n p0 p1, view_comp (@tuple n p0 p1)=v_tuple p0 p1.
Proof. reflexivity. Qed.
Lemma view_ret : forall n p0, view_comp (@ret n p0)=v_ret p0.
Proof. reflexivity. Qed.
Lemma view_letin : forall n p0 p1, view_comp (@letin n p0 p1)=v_letin p0 p1.
Proof. reflexivity. Qed.
Lemma view_proj : forall n p0 p1, view_comp (@proj n p0 p1)=v_proj p0 p1.
Proof. reflexivity. Qed.
Lemma view_caseZ : forall n p0, view_comp (@caseZ n p0)=v_caseZ p0.
Proof. reflexivity. Qed.
Lemma view_caseS : forall n p0 p1 p2, view_comp (@caseS n p0 p1 p2)=v_caseS p0 p1 p2.
Proof. reflexivity. Qed.
Lemma view_caseP : forall n p0 p1, view_comp (@caseP n p0 p1)=v_caseP p0 p1.
Proof. reflexivity. Qed.
Lemma bind_run1 : forall n (b:one_body n), bind1 (run1 b)=b.
Proof. apply generic1. Qed.
Lemma run_bind1 : forall n (f:fn1 n),Body1 f -> forall m s x,run1 (bind1 f) m s x=f m s x.
Proof. intros n f [b H] m s x; unfold bind1; rewrite (H (S n) (outer1 n) (first1 n)); change (run1 (fresh1 b) m s x=f m s x); rewrite generic1, H; reflexivity. Qed.
Lemma run1_from_fresh : forall n (b:one_body n) m s x,run1 b m s x=subst_comp (scons x s) (fresh1 b).
Proof. intros; rewrite generic1; reflexivity. Qed.
Lemma fresh1_bind : forall n (f:fn1 n),fresh1 (bind1 f)=f (S n) (outer1 n) (first1 n).
Proof. intros; rewrite generic1; reflexivity. Qed.
Lemma fresh1_subst : forall n m (s:env n m) (b:one_body n),fresh1 (subst_one s b)=subst_comp (weaken_env s) (fresh1 b).
Proof. intros; rewrite !generic1; reflexivity. Qed.
Lemma bind_run2 : forall n (b:two_body n), bind2 (run2 b)=b.
Proof. apply generic2. Qed.
Lemma run_bind2 : forall n (f:fn2 n),Body2 f -> forall m s x y,run2 (bind2 f) m s x y=f m s x y.
Proof. intros n f [b H] m s x y; unfold bind2; rewrite (H (S(S n)) (outer2 n) (first2 n) (second2 n)); change (run2 (fresh2 b) m s x y=f m s x y); rewrite generic2, H; reflexivity. Qed.
Lemma run2_from_fresh : forall n (b:two_body n) m s x y,run2 b m s x y=subst_comp (scons y (scons x s)) (fresh2 b).
Proof. intros; rewrite generic2; reflexivity. Qed.
Lemma fresh2_bind : forall n (f:fn2 n),fresh2 (bind2 f)=f (S(S n)) (outer2 n) (first2 n) (second2 n).
Proof. intros; rewrite generic2; reflexivity. Qed.
Lemma fresh2_subst : forall n m (s:env n m) (b:two_body n),fresh2 (subst_two s b)=subst_comp (weaken_env (weaken_env s)) (fresh2 b).
Proof. intros; rewrite !generic2; reflexivity. Qed.
Lemma subst_var_value : forall n m (env0:env n m) p0,subst_value env0 (@var_value n p0)=env0 p0.
Proof. reflexivity. Qed.
Lemma subst_u : forall n m (env0:env n m) ,subst_value env0 (@u n )=@u m .
Proof. reflexivity. Qed.
Lemma subst_pair : forall n m (env0:env n m) p0 p1,subst_value env0 (@pair n p0 p1)=@pair m (subst_value env0 p0) (subst_value env0 p1).
Proof. reflexivity. Qed.
Lemma subst_inj : forall n m (env0:env n m) p0 p1,subst_value env0 (@inj n p0 p1)=@inj m p0 (subst_value env0 p1).
Proof. reflexivity. Qed.
Lemma subst_thunk : forall n m (env0:env n m) p0,subst_value env0 (@thunk n p0)=@thunk m (subst_comp env0 p0).
Proof. reflexivity. Qed.
Lemma subst_cu : forall n m (env0:env n m) ,subst_comp env0 (@cu n )=@cu m .
Proof. reflexivity. Qed.
Lemma subst_force : forall n m (env0:env n m) p0,subst_comp env0 (@force n p0)=@force m (subst_value env0 p0).
Proof. reflexivity. Qed.
Lemma subst_lambda : forall n m (env0:env n m) p0,subst_comp env0 (@lambda n p0)=@lambda m (subst_one env0 p0).
Proof. reflexivity. Qed.
Lemma subst_app : forall n m (env0:env n m) p0 p1,subst_comp env0 (@app n p0 p1)=@app m (subst_comp env0 p0) (subst_value env0 p1).
Proof. reflexivity. Qed.
Lemma subst_tuple : forall n m (env0:env n m) p0 p1,subst_comp env0 (@tuple n p0 p1)=@tuple m (subst_comp env0 p0) (subst_comp env0 p1).
Proof. reflexivity. Qed.
Lemma subst_ret : forall n m (env0:env n m) p0,subst_comp env0 (@ret n p0)=@ret m (subst_value env0 p0).
Proof. reflexivity. Qed.
Lemma subst_letin : forall n m (env0:env n m) p0 p1,subst_comp env0 (@letin n p0 p1)=@letin m (subst_comp env0 p0) (subst_one env0 p1).
Proof. reflexivity. Qed.
Lemma subst_proj : forall n m (env0:env n m) p0 p1,subst_comp env0 (@proj n p0 p1)=@proj m p0 (subst_comp env0 p1).
Proof. reflexivity. Qed.
Lemma subst_caseZ : forall n m (env0:env n m) p0,subst_comp env0 (@caseZ n p0)=@caseZ m (subst_value env0 p0).
Proof. reflexivity. Qed.
Lemma subst_caseS : forall n m (env0:env n m) p0 p1 p2,subst_comp env0 (@caseS n p0 p1 p2)=@caseS m (subst_value env0 p0) (subst_one env0 p1) (subst_one env0 p2).
Proof. reflexivity. Qed.
Lemma subst_caseP : forall n m (env0:env n m) p0 p1,subst_comp env0 (@caseP n p0 p1)=@caseP m (subst_value env0 p0) (subst_two env0 p1).
Proof. reflexivity. Qed.
Lemma up_as_ren : forall a b (f:fin a->fin b) (env0:env a b), (forall i,env0 i=var_value (f i)) ->
 forall j,weaken_env env0 j=var_value (up_ren f j).
Proof. intros a b f env0 E [i|]; cbn; unfold funcomp; [rewrite E|]; reflexivity. Qed.
Lemma ren_pair : forall n,
 (forall (v:value n) m (f:fin n->fin m) (s:env n m), (forall i,s i=var_value (f i)) -> subst_value s v=R.ren_value f v) /\
 (forall (c:comp n) m (f:fin n->fin m) (s:env n m), (forall i,s i=var_value (f i)) -> subst_comp s c=R.ren_comp f c).
Proof. apply (bothI
 (fun n v=>forall m (f:fin n->fin m) (s:env n m), (forall i,s i=var_value (f i)) -> subst_value s v=R.ren_value f v)
 (fun n c=>forall m (f:fin n->fin m) (s:env n m), (forall i,s i=var_value (f i)) -> subst_comp s c=R.ren_comp f c));
 intros; cbn; try reflexivity; try solve [auto]; f_equal;
 match goal with I:forall m f s, _ -> _ = _ |- _ => apply I end;
 repeat apply up_as_ren; assumption. Qed.
Lemma weaken_outer : forall n m (s:env n m) (i:fin n),weaken_env s (Some i) = subst_value (outer1 m) (s i).
Proof. intros; symmetry; apply (proj1 (ren_pair m) (s i) (S m) shift); reflexivity. Qed.
Lemma weaken_bound : forall n m (s:env n m),weaken_env s None=first1 m.
Proof. reflexivity. Qed.
Lemma syntax_ind : forall (Pvalue:forall n,value n->Prop) (Pcomp:forall n,comp n->Prop),
 (forall n (p0:fin n), Pvalue n (@var_value n p0)) ->
 (forall n , Pvalue n (@u n )) ->
 (forall n (p0:value n) (p1:value n), Pvalue n p0 -> Pvalue n p1 -> Pvalue n (@pair n p0 p1)) ->
 (forall n (p0:bool) (p1:value n), Pvalue n p1 -> Pvalue n (@inj n p0 p1)) ->
 (forall n (p0:comp n), Pcomp n p0 -> Pvalue n (@thunk n p0)) ->
 (forall n , Pcomp n (@cu n )) ->
 (forall n (p0:value n), Pvalue n p0 -> Pcomp n (@force n p0)) ->
 (forall n (p0:one_body n), Pcomp (S n) (fresh1 p0) -> Pcomp n (@lambda n p0)) ->
 (forall n (p0:comp n) (p1:value n), Pcomp n p0 -> Pvalue n p1 -> Pcomp n (@app n p0 p1)) ->
 (forall n (p0:comp n) (p1:comp n), Pcomp n p0 -> Pcomp n p1 -> Pcomp n (@tuple n p0 p1)) ->
 (forall n (p0:value n), Pvalue n p0 -> Pcomp n (@ret n p0)) ->
 (forall n (p0:comp n) (p1:one_body n), Pcomp n p0 -> Pcomp (S n) (fresh1 p1) -> Pcomp n (@letin n p0 p1)) ->
 (forall n (p0:bool) (p1:comp n), Pcomp n p1 -> Pcomp n (@proj n p0 p1)) ->
 (forall n (p0:value n), Pvalue n p0 -> Pcomp n (@caseZ n p0)) ->
 (forall n (p0:value n) (p1:one_body n) (p2:one_body n), Pvalue n p0 -> Pcomp (S n) (fresh1 p1) -> Pcomp (S n) (fresh1 p2) -> Pcomp n (@caseS n p0 p1 p2)) ->
 (forall n (p0:value n) (p1:two_body n), Pvalue n p0 -> Pcomp (S(S n)) (fresh2 p1) -> Pcomp n (@caseP n p0 p1)) ->
 forall n,(forall v,Pvalue n v) /\ (forall c,Pcomp n c).
Proof. intros Pvalue Pcomp; intros. apply (bothI Pvalue Pcomp); intros;
 match goal with H:forall n, _ |- _ => eapply H; repeat rewrite ?generic1,?generic2; assumption end. Qed.
End Syntax.

(* Expose a binder at fresh variables for typing or reduction beneath it;
   real arguments may be any values in any target context. *)
Lemma generic_body1 {n} (f:fn1 n) : Body1 f <-> forall m s x,
  f m s x = subst_comp (scons x s) (f (S n) (outer1 n) (first1 n)).
Proof. split.
 - intros [b H] m s x; rewrite !H; apply run1_from_fresh.
 - intros H; exists (bind1 f); intros; rewrite run1_from_fresh,fresh1_bind; apply H.
Qed.
Lemma generic_body2 {n} (f:fn2 n) : Body2 f <-> forall m s x y,
  f m s x y = subst_comp (scons y (scons x s)) (f (S(S n)) (outer2 n) (first2 n) (second2 n)).
Proof. split.
 - intros [b H] m s x y; rewrite !H; apply run2_from_fresh.
 - intros H; exists (bind2 f); intros; rewrite run2_from_fresh,fresh2_bind; apply H.
Qed.

#[global] Instance VarInstance_value : Var value := @var_value.
#[global] Instance Subst_comp : Subst1 value comp := @subst_comp.
