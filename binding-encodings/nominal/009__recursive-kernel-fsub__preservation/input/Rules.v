Require Export Metalib.Metatheory.

Require Export String.

Inductive typ : Set :=
  | typ_nat : typ
  | typ_top : typ
  | typ_loose : nat -> typ
  | typ_fvar : var -> typ
  | typ_arrow : typ -> typ -> typ
  | typ_all : atom -> typ -> typ -> typ
  | typ_mu : atom -> typ -> typ
  | typ_label : var -> typ -> typ
  | typ_rcd_nil : typ
  | typ_rcd_cons : var -> typ -> typ -> typ
.



Coercion typ_fvar : atom >-> typ.

Inductive exp : Set :=
  | exp_bvar : nat -> exp
  | exp_fvar : atom -> exp
  | exp_abs : typ -> exp -> exp
  | exp_app : exp -> exp -> exp
  | exp_tabs : atom -> typ -> exp -> exp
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

Definition swap_atom (x y z : atom) := if Atom.eq_dec z x then y else if Atom.eq_dec z y then x else z.

Fixpoint namesT (v : typ) : atoms := match v with
| typ_nat => {}
| typ_top => {}
| typ_loose i => {}
| typ_fvar x => (union {} (singleton x))
| typ_arrow v0 v1 => (union (union {} (namesT v0)) (namesT v1))
| typ_all b v1 v2 => (union (union (union {} (singleton b)) (namesT v1)) (namesT v2))
| typ_mu b v1 => (union (union {} (singleton b)) (namesT v1))
| typ_label l v1 => (union {} (namesT v1))
| typ_rcd_nil => {}
| typ_rcd_cons l v1 v2 => (union (union {} (namesT v1)) (namesT v2))
end.

Fixpoint walkT (avoid : atoms) (perm : atom -> atom) (f : atom -> typ) (v : typ)  := match v with
| typ_nat => typ_nat
| typ_top => typ_top
| typ_loose i => typ_loose i
| typ_fvar x => f (perm x)
| typ_arrow v0 v1 => typ_arrow (walkT avoid perm f v0) (walkT avoid perm f v1)
| typ_all b v1 v2 => let z := proj1_sig (atom_fresh avoid) in typ_all z (walkT avoid perm f v1) (walkT (add z avoid) (fun a => swap_atom (perm b) z (perm a)) (fun a => if Atom.eq_dec a z then typ_fvar z else f a) v2)
| typ_mu b v1 => let z := proj1_sig (atom_fresh avoid) in typ_mu z (walkT (add z avoid) (fun a => swap_atom (perm b) z (perm a)) (fun a => if Atom.eq_dec a z then typ_fvar z else f a) v1)
| typ_label l v1 => typ_label l (walkT avoid perm f v1)
| typ_rcd_nil => typ_rcd_nil
| typ_rcd_cons l v1 v2 => typ_rcd_cons l (walkT avoid perm f v1) (walkT avoid perm f v2)
end.

Fixpoint namesE (v : exp) : atoms := match v with
| exp_bvar i => {}
| exp_fvar a => {}
| exp_abs v0 v1 => (union (union {} (namesT v0)) (namesE v1))
| exp_app v0 v1 => (union (union {} (namesE v0)) (namesE v1))
| exp_tabs b v1 v2 => (union (union (union {} (singleton b)) (namesT v1)) (namesE v2))
| exp_tapp v0 v1 => (union (union {} (namesE v0)) (namesT v1))
| exp_nat => {}
| exp_unfold v0 v1 => (union (union {} (namesT v0)) (namesE v1))
| exp_fold v0 v1 => (union (union {} (namesT v0)) (namesE v1))
| exp_rcd_nil => {}
| exp_rcd_cons l v1 v2 => (union (union {} (namesE v1)) (namesE v2))
| exp_rcd_proj v0 l => (union {} (namesE v0))
end.

Fixpoint walkE (avoid : atoms) (perm : atom -> atom) (f : atom -> typ) (v : exp)  := match v with
| exp_bvar i => exp_bvar i
| exp_fvar a => exp_fvar a
| exp_abs v0 v1 => exp_abs (walkT avoid perm f v0) (walkE avoid perm f v1)
| exp_app v0 v1 => exp_app (walkE avoid perm f v0) (walkE avoid perm f v1)
| exp_tabs b v1 v2 => let z := proj1_sig (atom_fresh avoid) in exp_tabs z (walkT avoid perm f v1) (walkE (add z avoid) (fun a => swap_atom (perm b) z (perm a)) (fun a => if Atom.eq_dec a z then typ_fvar z else f a) v2)
| exp_tapp v0 v1 => exp_tapp (walkE avoid perm f v0) (walkT avoid perm f v1)
| exp_nat => exp_nat
| exp_unfold v0 v1 => exp_unfold (walkT avoid perm f v0) (walkE avoid perm f v1)
| exp_fold v0 v1 => exp_fold (walkT avoid perm f v0) (walkE avoid perm f v1)
| exp_rcd_nil => exp_rcd_nil
| exp_rcd_cons l v1 v2 => exp_rcd_cons l (walkE avoid perm f v1) (walkE avoid perm f v2)
| exp_rcd_proj v0 l => exp_rcd_proj (walkE avoid perm f v0) l
end.

Definition open_tt (x:atom) t (u:typ) := walkT (add x (union (namesT t) (namesT u))) (fun a => a) (fun y => if Atom.eq_dec y x then u else typ_fvar y) t.
Definition alphaT a b := let avoid := union (namesT a) (namesT b) in walkT avoid (fun a => a) typ_fvar a = walkT avoid (fun a => a) typ_fvar b.
Definition open_te (x:atom) e (u:typ) := walkE (add x (union (namesE e) (namesT u))) (fun a => a) (fun y => if Atom.eq_dec y x then u else typ_fvar y) e.
Definition alphaE a b := let avoid := union (namesE a) (namesE b) in walkE avoid (fun a => a) typ_fvar a = walkE avoid (fun a => a) typ_fvar b.

Inductive rt_type : typ -> Prop :=
  | rt_type_rcd_nil :
      rt_type typ_rcd_nil
  | rt_type_rcd_cons : forall i T1 T2,
      rt_type (typ_rcd_cons i T1 T2)
.

Inductive type : typ -> Prop :=
  | type_top :
      type typ_top
  | type_nat :
      type typ_nat
  | type_var : forall X,
      type (typ_fvar X)
  | type_arrow : forall T1 T2,
      type T1 ->
      type T2 ->
      type (typ_arrow T1 T2)
  | type_mu : forall b L T,
      (forall X, X \notin L -> type (open_tt b T (typ_fvar X))) ->
      type (typ_mu b T)
  | type_all : forall b L T1 T2,
      type T1 ->
      (forall X, X `notin` L -> type (open_tt b T2 (typ_fvar X))) ->
      type (typ_all b T1 T2)
  | type_label: forall l A,
      type A ->
      type (typ_label l A)
  | type_rcd_nil :
      type typ_rcd_nil
  | type_rcd_cons : forall i T1 T2,
      type T1 ->
      type T2 ->
      rt_type T2 ->
      type (typ_rcd_cons i T1 T2).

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

Inductive WF : env -> typ -> Prop :=
| WF_top : forall E, WF E typ_top
| WF_nat : forall E, WF E typ_nat
| WF_var: forall U E (X : atom),
      binds X (bind_sub U) E ->
      WF E (typ_fvar X)
| WF_arrow : forall E A B,
    WF E A ->
    WF E B ->
    WF E (typ_arrow A B)
| WF_all : forall b L E T1 T2,
      WF E T1 ->
      (forall X : atom, X `notin` L ->
        WF (X ~ bind_sub T1 ++ E) (open_tt b T2 X)) ->
      WF E (typ_all b T1 T2)
| WF_rec : forall b L E A,
      (forall X, X \notin L ->
                 WF (X ~ bind_sub typ_top ++ E) (open_tt b A X)) ->
      (forall X, X \notin L ->
                 WF (X ~ bind_sub typ_top ++ E) (open_tt b A (typ_label X (open_tt b A X)))) ->
      WF E (typ_mu b A)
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
    WF E (typ_fvar X) ->
    sub E (typ_fvar X) (typ_fvar X)
| sa_top : forall E A,
    wf_env E ->
    WF E A ->
    sub E A typ_top
| sa_trans_tvar : forall U E T X,
      binds X (bind_sub U) E ->
      sub E U T ->
      sub E (typ_fvar X) T
| sa_arrow: forall E A1 A2 B1 B2,
    sub E B1 A1 ->
    sub E A2 B2 ->
    sub E (typ_arrow A1 A2) (typ_arrow B1 B2)
| sa_all : forall b c L E S1 S2 T1 T2,
    sub E S1 S2 ->
    sub E S2 S1 ->
      (forall X : atom, X `notin` L ->
          sub (X ~ bind_sub S2 ++ E) (open_tt b T1 X) (open_tt c T2 X)) ->
      sub E (typ_all b S1 T1) (typ_all c S2 T2)
| sa_rec: forall b c L A1 A2 E,
    (forall X,
        X \notin L ->
        WF (X ~ bind_sub typ_top ++ E) (open_tt b A1 X)) ->
    (forall X,
        X \notin L ->
        WF (X ~ bind_sub typ_top ++ E) (open_tt c A2 X)) ->
    (forall X,
        X \notin L ->
        sub (X ~ bind_sub typ_top ++ E) (open_tt b A1 (typ_label X (open_tt b A1 X))) (open_tt c A2 (typ_label X (open_tt c A2 X)))) ->
    sub E (typ_mu b A1) (typ_mu c A2)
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

Fixpoint open_ee_rec (k : nat) (f : exp) (e : exp)  {struct e} : exp :=
  match e with
  | exp_nat => exp_nat
  | exp_bvar i => if k == i then f else (exp_bvar i)
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs V (open_ee_rec (S k) f e1)
  | exp_app e1 e2 => exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_tabs b V e1 => exp_tabs b V (open_ee_rec k f e1)
  | exp_tapp e1 V => exp_tapp (open_ee_rec k f e1) V
  | exp_unfold V e => exp_unfold V (open_ee_rec k f e)
  | exp_fold V e => exp_fold V (open_ee_rec k f e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (open_ee_rec k f e1) i
  end.


Definition open_ee e1 e2 := open_ee_rec 0 e2 (walkE (union (namesE e1) (namesE e2)) (fun a => a) typ_fvar e1).

Inductive rt_expr : exp -> Prop :=
  | rt_expr_rcd_nil :
      rt_expr exp_rcd_nil
  | rt_expr_rcd_cons : forall i e1 e2,
      rt_expr (exp_rcd_cons i e1 e2)
.

Inductive expr : exp -> Prop :=
  | expr_nat : expr exp_nat
  | expr_var : forall x,
      expr (exp_fvar x)
  | expr_abs : forall L T e1,
      type T ->
      (forall x : atom, x `notin` L -> expr (open_ee e1 x)) ->
      expr (exp_abs T e1)
  | expr_app : forall e1 e2,
      expr e1 ->
      expr e2 ->
      expr (exp_app e1 e2)
  | expr_tabs : forall b L T e1,
      type T ->
      (forall X : atom, X `notin` L -> expr (open_te b e1 X)) ->
      expr (exp_tabs b T e1)
  | expr_tapp : forall e1 V,
      expr e1 ->
      type V ->
      expr (exp_tapp e1 V)
  | expr_unfold: forall T e,
     type T ->
     expr e ->
     expr (exp_unfold T e)
  | expr_fold: forall T e,
     type T ->
     expr e ->
     expr (exp_fold T e)
  | expr_rcd_nil :
     expr exp_rcd_nil
  | expr_rcd_cons : forall i e1 e2,
     expr e1 ->
     expr e2 ->
     rt_expr e2 ->
     expr (exp_rcd_cons i e1 e2)
  | expr_rcd_proj : forall i e,
     expr e ->
     expr (exp_rcd_proj e i)
.

Fixpoint tlookup (i':var) (Er:exp) : option exp :=
  match Er with
  | (exp_rcd_cons i e1 e2) =>
      if i == i' then Some e1 else tlookup i' e2
  | _ => None
  end.

Inductive typing : env -> exp -> typ -> Prop :=
  | typing_alpha : forall E e e' T T',
      typing E e T -> alphaE e e' -> alphaT T T' -> typing E e' T'
  | typing_nat: forall G,
    wf_env G ->
    typing G (exp_nat) (typ_nat)
  | typing_var : forall E x T,
      wf_env E ->
      binds x (bind_typ T) E ->
      typing E (exp_fvar x) T
  | typing_abs : forall L E V e1 T1,
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ V ++ E) (open_ee e1 x) T1) ->
      typing E (exp_abs V e1) (typ_arrow V T1)
  | typing_app : forall T1 E e1 e2 T2,
      typing E e1 (typ_arrow T1 T2) ->
      typing E e2 T1 ->
      typing E (exp_app e1 e2) T2
  | typing_tabs : forall b c L E V e1 T1,
      (forall X : atom, X `notin` L ->
        typing (X ~ bind_sub V ++ E) (open_te b e1 X) (open_tt c T1 X)) ->
      typing E (exp_tabs b V e1) (typ_all c V T1)
  | typing_tapp : forall b T1 E e1 T T2,
      typing E e1 (typ_all b T1 T2) ->
      sub E T T1 ->
      typing E (exp_tapp e1 T) (open_tt b T2 T)
  | typing_fold : forall b G A T e ,
      sub G (typ_mu b A) T ->
      typing G e (open_tt b A T)  ->
      typing G (exp_fold T e) T
  | typing_unfold : forall b G A T e,
     typing G e A -> sub G A (typ_mu b T) ->
     typing G (exp_unfold A e)  (open_tt b T A)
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

Inductive value : exp -> Prop :=
  | value_abs : forall t1 T,
      expr (exp_abs T t1) ->
      value (exp_abs T t1)
  | value_tabs : forall b t1 T,
      expr (exp_tabs b T t1) ->
      value (exp_tabs b T t1)
  | value_nat:
      value exp_nat
  | value_fold: forall T e,
      type T ->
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
     expr (exp_abs T e1) ->
     value e2 ->
     step (exp_app  (exp_abs T e1) e2)  (open_ee e1 e2)
 | step_app1 : forall (e1 e2 e1':exp),
     expr e2 ->
     step e1 e1' ->
     step (exp_app e1 e2) (exp_app e1' e2)
 | step_app2 : forall v1 e2 e2',
     value v1 ->
     step e2 e2' ->
     step (exp_app v1 e2) (exp_app v1 e2')
 | step_tapp : forall e1 e1' V,
      type V ->
      step e1 e1' ->
      step (exp_tapp e1 V) (exp_tapp e1' V)
 | step_tabs : forall b T1 e1 T2,
      expr (exp_tabs b T1 e1) ->
      type T2 ->
      step (exp_tapp (exp_tabs b T1 e1) T2) (open_te b e1 T2)
 | step_fld: forall S T v,
     value v ->
     type T ->
     type S ->
     step (exp_unfold S (exp_fold T v)) v
 | step_fold: forall e e' T,
     step e e' ->
     type T ->
     step (exp_fold T e) (exp_fold T e')
 | step_unfold: forall e e' T,
     step e e' ->
     type T ->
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
