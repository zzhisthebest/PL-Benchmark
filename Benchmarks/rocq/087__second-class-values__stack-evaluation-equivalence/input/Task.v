Require Export Arith.EqNat.

From Stdlib Require Export PeanoNat.

Require Export stlc1.

Require Export stlc2.

Inductive equiv_val : stack vl_stack -> vl -> vl_stack -> Prop :=
  | equiv_const : forall b st, equiv_val st (vbool b) (vbool_stack b)
  | equiv_abs : forall H1 H2 idx lS i t c1 c2 H fr,
                      get_stack_frame lS i = Some (fr, idx) ->
                      equiv_env lS (Def H1 H2 idx) (H, (fr, idx)) ->
                      equiv_val lS (vabs (Def H1 H2 idx) c1 t c2) (vabs_stack H i c1 t c2)
with equiv_env : stack vl_stack -> venv -> venv_stack -> Prop :=
  | eqv_forall : forall lS H1 H1s H2 H2s H20,
                      Forall2(fun v vs => equiv_val lS v vs) H1 H1s ->
                      Forall2(fun v vs => equiv_val lS v vs) H2 H2s ->
                      equiv_env lS (Def H1 (H2++H20) (length H20)) (H1s, (H2s, length H20))
.

Inductive equiv_opt: stack vl_stack -> option (vl) -> option (vl_stack) -> Prop :=
| e_stuck : forall lS, equiv_opt lS None None
| e_val : forall lS v v_stack, equiv_val lS v v_stack -> equiv_opt lS (Some v) ((Some v_stack)).

Inductive equiv_res: stack vl_stack -> option (option vl) -> option (option vl_stack) -> Prop :=
| e_time : forall lS, equiv_res lS None None
| e_res : forall lS v v_stack, equiv_opt lS v v_stack -> equiv_res lS ((Some v)) ((Some v_stack)).

Theorem teval_equiv : forall k n t env v lS lS' fr env_stack v_stack st,
     teval k env t n = v ->
     teval_stack k (length (fr::lS)) (lS' ++ fr::lS) env_stack t n = (v_stack, st) ->

     equiv_env (fr::lS) env (env_stack,fr) ->
     fc_env env_stack -> sc_env (lS' ++ fr::lS) ->
     equiv_res st v v_stack.
