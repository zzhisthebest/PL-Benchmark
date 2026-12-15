Require Export Metalib.Metatheory.

Require Export String.

Inductive typ : Set :=
  | typ_nat : typ
  | typ_top : typ
  | typ_var : nat -> typ
  | typ_arrow : typ -> typ -> typ
  | typ_all : typ -> typ -> typ
  | typ_mu : typ -> typ
  | typ_label : var -> typ -> typ
  | typ_rcd_nil : typ
  | typ_rcd_cons : var -> typ -> typ -> typ
.

Coercion typ_var : nat >-> typ.



Inductive exp : Set :=
  | exp_bvar : nat -> exp
  | exp_fvar : atom -> exp
  | exp_abs : typ -> exp -> exp
  | exp_app : exp -> exp -> exp
  | exp_tabs : typ -> exp -> exp
  | exp_tapp : exp -> typ -> exp
  | exp_nat : exp
  | exp_unfold : typ -> exp -> exp
  | exp_fold : typ -> exp -> exp
  | exp_rcd_nil : exp
  | exp_rcd_cons : var -> exp -> exp -> exp
  | exp_rcd_proj : exp -> var -> exp
.

Coercion exp_bvar : nat >-> exp.

Coercion exp_fvar : atom >-> exp.

Definition under_ren (f : nat -> nat) i :=
 match i with 0 => 0 | S j => S (f j) end.

Fixpoint renameT (f : nat -> nat) (T : typ) {struct T} : typ :=
  match T with
  | typ_nat         => typ_nat
  | typ_top         => typ_top
  | typ_var J      => typ_var (f J)
  | typ_arrow T1 T2 => typ_arrow (renameT f T1) (renameT f T2)
  | typ_all T1 T2 => typ_all (renameT f T1) (renameT (under_ren f) T2)
  | typ_mu T        => typ_mu (renameT (under_ren f) T)
  | typ_label l T        => typ_label l (renameT f T)
  | typ_rcd_nil     => typ_rcd_nil
  | typ_rcd_cons i T1 T2  => typ_rcd_cons i (renameT f T1) (renameT f T2)
  end.

Definition under_sub (f : nat -> typ) i :=
 match i with 0 => typ_var 0 | S j => renameT S (f j) end.

Fixpoint substT (f : nat -> typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_nat         => typ_nat
  | typ_top         => typ_top
  | typ_var J      => f J
  | typ_arrow T1 T2 => typ_arrow (substT f T1) (substT f T2)
  | typ_all T1 T2 => typ_all (substT f T1) (substT (under_sub f) T2)
  | typ_mu T        => typ_mu (substT (under_sub f) T)
  | typ_label l T        => typ_label l (substT f T)
  | typ_rcd_nil     => typ_rcd_nil
  | typ_rcd_cons i T1 T2  => typ_rcd_cons i (substT f T1) (substT f T2)
  end.

Definition plug U i := match i with 0 => U | S j => typ_var j end.
Definition open_tt T U := substT (plug U) T.
(* Recursive bounds are checked in the extended context, not the outer one. *)
Definition unfold_label T X := substT (fun i =>
 match i with 0 => typ_label X T | S j => typ_var (S j) end) T.

Inductive rt_type : typ -> Prop :=
  | rt_type_rcd_nil :
      rt_type typ_rcd_nil
  | rt_type_rcd_cons : forall i T1 T2,
      rt_type (typ_rcd_cons i T1 T2)
.

Inductive type : nat -> typ -> Prop :=
  | type_top : forall d,
      type d typ_top
  | type_nat : forall d,
      type d typ_nat
  | type_var : forall d X,
      X < d -> type d (typ_var X)
  | type_arrow : forall d T1 T2,
      type d T1 ->
      type d T2 ->
      type d (typ_arrow T1 T2)
  | type_mu : forall d T,
      type (S d) T ->
      type d (typ_mu T)
  | type_all : forall d T1 T2,
      type d T1 ->
      type (S d) T2 ->
      type d (typ_all T1 T2)
  | type_label: forall d l A,
      type d A ->
      type d (typ_label l A)
  | type_rcd_nil : forall d,
      type d typ_rcd_nil
  | type_rcd_cons : forall d i T1 T2,
      type d T1 ->
      type d T2 ->
      rt_type T2 ->
      type d (typ_rcd_cons i T1 T2).

Inductive binding : Set :=
| bind_sub : typ -> binding
| bind_typ : typ -> binding.

Definition env := list (atom * binding).

Notation empty := (@nil (atom * binding)).

Fixpoint Tlookup (i':var) (Tr:typ) : option typ :=
  match Tr with
  | (typ_rcd_cons i T1 T2) =>
      if i == i' then Some T1 else Tlookup i' T2
  | _ => None
  end.

Fixpoint collectLabel (T : typ) : atoms :=
  match T with
  | (typ_rcd_cons i T1 T2) => {{i}} \u collectLabel T2
  | _ => {}
  end.

Fixpoint collectLabele (e: exp) : atoms :=
  match e with
  | (exp_rcd_cons i e1 e2) => {{i}} \u collectLabele e2
  | _ => {}
  end.

Fixpoint bound_at (E : env) (n : nat) : option typ :=
 match E with
 | nil => None
 | (_, bind_typ _) :: rest => bound_at rest n
 | (_, bind_sub U) :: rest => option_map (renameT S)
      (match n with 0 => Some U | S i => bound_at rest i end)
 end.
Fixpoint annotation_at (E : env) (x : atom) : option typ :=
 match E with
 | nil => None
 | (_, bind_sub _) :: rest => option_map (renameT S) (annotation_at rest x)
 | (y, bind_typ U) :: rest => if x == y then Some U else annotation_at rest x
 end.

Inductive WF : env -> typ -> Prop :=
| WF_top : forall E, WF E typ_top
| WF_nat : forall E, WF E typ_nat
| WF_var: forall U E (X : nat),
      bound_at E X = Some U ->
      WF E (typ_var X)
| WF_arrow : forall E A B,
    WF E A ->
    WF E B ->
    WF E (typ_arrow A B)
| WF_all : forall L E T1 T2,
      WF E T1 ->
      (forall X : atom, X `notin` L ->
        WF (X ~ bind_sub T1 ++ E) T2) ->
      WF E (typ_all T1 T2)
| WF_rec : forall L E A,
      (forall X, X \notin L ->
                 WF (X ~ bind_sub typ_top ++ E) A) ->
      (forall X, X \notin L ->
                 WF (X ~ bind_sub typ_top ++ E) (unfold_label A X)) ->
      WF E (typ_mu A)
| WF_label: forall E A X,
    WF E A ->
    WF E (typ_label X A)
| WF_rcd_nil : forall E,
      WF E typ_rcd_nil
| WF_rcd_cons : forall E i T1 T2,
      WF E T1 ->
      WF E T2 ->
      rt_type T2 ->
      i \notin (collectLabel T2) ->
      WF E (typ_rcd_cons i T1 T2)
.

Inductive wf_env : env -> Prop :=
  | wf_env_empty :
      wf_env empty
  | wf_env_sub : forall (E : env) (X : atom) (T : typ),
      wf_env E ->
      WF E T ->
      X `notin` dom E ->
      wf_env (X ~ bind_sub T ++ E)
  | wf_env_typ : forall (E : env) (x : atom) (T : typ),
      wf_env E ->
      WF E T ->
      x `notin` dom E ->
      wf_env (x ~ bind_typ T ++ E).

Inductive sub : env -> typ -> typ -> Prop :=
| sa_nat: forall E,
    wf_env E ->
    sub E typ_nat typ_nat
| sa_fvar: forall E X,
    wf_env E ->
    WF E (typ_var X) ->
    sub E (typ_var X) (typ_var X)
| sa_top : forall E A,
    wf_env E ->
    WF E A ->
    sub E A typ_top
| sa_trans_tvar : forall U E T X,
      bound_at E X = Some U ->
      sub E U T ->
      sub E (typ_var X) T
| sa_arrow: forall E A1 A2 B1 B2,
    sub E B1 A1 ->
    sub E A2 B2 ->
    sub E (typ_arrow A1 A2) (typ_arrow B1 B2)
| sa_all : forall L E S1 S2 T1 T2,
    sub E S1 S2 ->
    sub E S2 S1 ->
      (forall X : atom, X `notin` L ->
          sub (X ~ bind_sub S2 ++ E) T1 T2) ->
      sub E (typ_all S1 T1) (typ_all S2 T2)
| sa_rec: forall L A1 A2 E,
    (forall X,
        X \notin L ->
        WF (X ~ bind_sub typ_top ++ E) A1) ->
    (forall X,
        X \notin L ->
        WF (X ~ bind_sub typ_top ++ E) A2) ->
    (forall X,
        X \notin L ->
        sub (X ~ bind_sub typ_top ++ E) (unfold_label A1 X) (unfold_label A2 X)) ->
    sub E (typ_mu A1) (typ_mu A2)
| sa_label: forall E X A B,
    sub E A B ->
    sub E (typ_label X A) (typ_label X B)
| sa_rcd: forall A1 A2 E,
    wf_env E ->
    rt_type A1 ->
    rt_type A2 ->
    collectLabel A2 [<=] collectLabel A1 ->
    WF E A1 -> WF E A2 ->
    (forall i t1 t2, Tlookup i A1 = Some t1 ->  Tlookup i A2 = Some t2 -> sub E t1 t2) ->
    sub E A1 A2
.

Fixpoint substE (f : nat -> typ) (e : exp) {struct e} : exp :=
  match e with
  | exp_nat => exp_nat
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs  (substT f V)  (substE f e1)
  | exp_app e1 e2 => exp_app  (substE f e1) (substE f e2)
  | exp_tabs V e1 => exp_tabs (substT f V)  (substE (under_sub f) e1)
  | exp_tapp e1 V => exp_tapp (substE f e1) (substT f V)
  | exp_unfold V e => exp_unfold (substT f V) (substE f e)
  | exp_fold V e => exp_fold (substT f V) (substE f e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (substE f e1) (substE f e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (substE f e1) i
  end.

Fixpoint open_ee_rec (k : nat) (f : exp) (e : exp)  {struct e} : exp :=
  match e with
  | exp_nat => exp_nat
  | exp_bvar i => if k == i then f else (exp_bvar i)
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs V (open_ee_rec (S k) f e1)
  | exp_app e1 e2 => exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_tabs V e1 => exp_tabs V (open_ee_rec k (substE (fun i => typ_var (S i)) f) e1)
  | exp_tapp e1 V => exp_tapp (open_ee_rec k f e1) V
  | exp_unfold V e => exp_unfold V (open_ee_rec k f e)
  | exp_fold V e => exp_fold V (open_ee_rec k f e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (open_ee_rec k f e1) i
  end.

Definition open_te e U := substE (plug U) e.

Definition open_ee e1 e2 := open_ee_rec 0 e2 e1.

Inductive rt_expr : exp -> Prop :=
  | rt_expr_rcd_nil :
      rt_expr exp_rcd_nil
  | rt_expr_rcd_cons : forall i e1 e2,
      rt_expr (exp_rcd_cons i e1 e2)
.

Inductive expr : nat -> exp -> Prop :=
  | expr_nat : forall d, expr d exp_nat
  | expr_var : forall d x,
      expr d (exp_fvar x)
  | expr_abs : forall d L T e1,
      type d T ->
      (forall x : atom, x `notin` L -> expr d (open_ee e1 x)) ->
      expr d (exp_abs T e1)
  | expr_app : forall d e1 e2,
      expr d e1 ->
      expr d e2 ->
      expr d (exp_app e1 e2)
  | expr_tabs : forall d T e1,
      type d T ->
      expr (S d) e1 ->
      expr d (exp_tabs T e1)
  | expr_tapp : forall d e1 V,
      expr d e1 ->
      type d V ->
      expr d (exp_tapp e1 V)
  | expr_unfold: forall d T e,
     type d T ->
     expr d e ->
     expr d (exp_unfold T e)
  | expr_fold: forall d T e,
     type d T ->
     expr d e ->
     expr d (exp_fold T e)
  | expr_rcd_nil : forall d,
     expr d exp_rcd_nil
  | expr_rcd_cons : forall d i e1 e2,
     expr d e1 ->
     expr d e2 ->
     rt_expr e2 ->
     expr d (exp_rcd_cons i e1 e2)
  | expr_rcd_proj : forall d i e,
     expr d e ->
     expr d (exp_rcd_proj e i)
.

Fixpoint tlookup (i':var) (Er:exp) : option exp :=
  match Er with
  | (exp_rcd_cons i e1 e2) =>
      if i == i' then Some e1 else tlookup i' e2
  | _ => None
  end.

Inductive typing : env -> exp -> typ -> Prop :=
  | typing_nat: forall G,
    wf_env G ->
    typing G (exp_nat) (typ_nat)
  | typing_var : forall E x T,
      wf_env E ->
      annotation_at E x = Some T ->
      typing E (exp_fvar x) T
  | typing_abs : forall L E V e1 T1,
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ V ++ E) (open_ee e1 x) T1) ->
      typing E (exp_abs V e1) (typ_arrow V T1)
  | typing_app : forall T1 E e1 e2 T2,
      typing E e1 (typ_arrow T1 T2) ->
      typing E e2 T1 ->
      typing E (exp_app e1 e2) T2
  | typing_tabs : forall L E V e1 T1,
      (forall X : atom, X `notin` L ->
        typing (X ~ bind_sub V ++ E) e1 T1) ->
      typing E (exp_tabs V e1) (typ_all V T1)
  | typing_tapp : forall T1 E e1 T T2,
      typing E e1 (typ_all T1 T2) ->
      sub E T T1 ->
      typing E (exp_tapp e1 T) (open_tt T2 T)
  | typing_fold : forall G A T e ,
      sub G (typ_mu A) T ->
      typing G e (open_tt A T)  ->
      typing G (exp_fold T e) T
  | typing_unfold : forall G A T e,
     typing G e A -> sub G A (typ_mu T) ->
     typing G (exp_unfold A e)  (open_tt T A)
  | typing_sub : forall S E e T,
      typing E e S ->
      sub E S T ->
      typing E e T
  | typing_proj : forall G e T i Ti,
      typing G e T ->
      Tlookup i T = Some Ti ->
      typing G (exp_rcd_proj e i) Ti
  | typing_rcd_nil : forall G,
      wf_env G ->
      typing G exp_rcd_nil typ_rcd_nil
  | typing_rcd_cons: forall G e1 e2 T1 T2 i,
      typing G e1 T1 ->
      typing G e2 T2 ->
      rt_type T2 ->
      rt_expr e2 ->
      i \notin (collectLabele e2) ->
      typing G (exp_rcd_cons i e1 e2) (typ_rcd_cons i T1 T2)
.

Section Dynamics.
Variable depth : nat.

Inductive value : exp -> Prop :=
  | value_abs : forall t1 T,
      expr depth (exp_abs T t1) ->
      value (exp_abs T t1)
  | value_tabs : forall t1 T,
      expr depth (exp_tabs T t1) ->
      value (exp_tabs T t1)
  | value_nat:
      value exp_nat
  | value_fold: forall T e,
      type depth T ->
      value e ->
      value (exp_fold T e)
  | value_rcd_nil:
      value exp_rcd_nil
 | value_rcd_cons : forall i e1 e2,
      value e1 ->
      value e2 ->
      rt_expr e2 ->
      value (exp_rcd_cons i e1 e2)
.

Inductive step : exp -> exp -> Prop :=
 | step_beta : forall (e1 e2:exp) T,
     expr depth (exp_abs T e1) ->
     value e2 ->
     step (exp_app  (exp_abs T e1) e2)  (open_ee e1 e2)
 | step_app1 : forall (e1 e2 e1':exp),
     expr depth e2 ->
     step e1 e1' ->
     step (exp_app e1 e2) (exp_app e1' e2)
 | step_app2 : forall v1 e2 e2',
     value v1 ->
     step e2 e2' ->
     step (exp_app v1 e2) (exp_app v1 e2')
 | step_tapp : forall e1 e1' V,
      type depth V ->
      step e1 e1' ->
      step (exp_tapp e1 V) (exp_tapp e1' V)
 | step_tabs : forall T1 e1 T2,
      expr depth (exp_tabs T1 e1) ->
      type depth T2 ->
      step (exp_tapp (exp_tabs T1 e1) T2) (open_te e1 T2)
 | step_fld: forall S T v,
     value v ->
     type depth T ->
     type depth S ->
     step (exp_unfold S (exp_fold T v)) v
 | step_fold: forall e e' T,
     step e e' ->
     type depth T ->
     step (exp_fold T e) (exp_fold T e')
 | step_unfold: forall e e' T,
     step e e' ->
     type depth T ->
     step (exp_unfold T e) (exp_unfold T e')
 | step_projrcd: forall e i vi ,
     value e ->
     tlookup i e = Some vi->
     step (exp_rcd_proj e i) vi
 | step_proj: forall e1 e2 i,
     step e1 e2 ->
     step (exp_rcd_proj e1 i) (exp_rcd_proj e2 i)
 | step_rcd_head: forall e1 e2 e i,
     step e1 e2 ->
     step (exp_rcd_cons i e1 e) (exp_rcd_cons i e2 e)
 | step_rcd_cons: forall v1 e1 e2 i,
     value v1 ->
     step e1 e2 ->
     step (exp_rcd_cons i v1 e1) (exp_rcd_cons i v1 e2)
.
End Dynamics.
