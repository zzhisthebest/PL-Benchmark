theory Kernel_Dynamics
  imports Kernel_Fsub
begin

datatype obj_exp = exp_bvar nat | exp_fvar nat | exp_abs obj_ty obj_exp | exp_app obj_exp obj_exp | exp_tabs obj_ty obj_exp | exp_tapp obj_exp obj_ty | ENat | exp_unfold obj_ty obj_exp | exp_fold obj_ty obj_exp | exp_rcd_nil | exp_rcd_cons nat obj_exp obj_exp | exp_rcd_proj obj_exp nat

inductive lc_ty :: "obj_ty \<Rightarrow> bool" where
  type_top: "lc_ty TTop"
| type_nat: "lc_ty TNat"
| type_var: "lc_ty (FVar X)"
| type_arrow: "lc_ty T1 \<Longrightarrow> lc_ty T2 \<Longrightarrow> lc_ty (Arr T1 T2)"
| type_mu: "finite L \<Longrightarrow> (\<And>X. X \<notin> L \<Longrightarrow> lc_ty (opn T (FVar X))) \<Longrightarrow> lc_ty (Mu T)"
| type_all: "finite L \<Longrightarrow> lc_ty T1 \<Longrightarrow> (\<And>X. X \<notin> L \<Longrightarrow> lc_ty (opn T2 (FVar X))) \<Longrightarrow> lc_ty (AllT T1 T2)"
| type_label: "lc_ty A \<Longrightarrow> lc_ty (Label l A)"
| type_rcd_nil: "lc_ty RNil"
| type_rcd_cons: "lc_ty T1 \<Longrightarrow> lc_ty T2 \<Longrightarrow> rt_type T2 \<Longrightarrow> lc_ty (RCons i T1 T2)"

fun open_te_rec :: "nat \<Rightarrow> obj_ty \<Rightarrow> obj_exp \<Rightarrow> obj_exp" where
  "open_te_rec K U (ENat) = (ENat)"
| "open_te_rec K U (exp_bvar i) = (exp_bvar i)"
| "open_te_rec K U (exp_fvar x) = (exp_fvar x)"
| "open_te_rec K U (exp_abs V e1) = (exp_abs (open_rec K U V) (open_te_rec K U e1))"
| "open_te_rec K U (exp_app e1 e2) = (exp_app (open_te_rec K U e1) (open_te_rec K U e2))"
| "open_te_rec K U (exp_tabs V e1) = (exp_tabs (open_rec K U V) (open_te_rec (Suc K) U e1))"
| "open_te_rec K U (exp_tapp e1 V) = (exp_tapp (open_te_rec K U e1) (open_rec K U V))"
| "open_te_rec K U (exp_unfold V e) = (exp_unfold (open_rec K U V) (open_te_rec K U e))"
| "open_te_rec K U (exp_fold V e) = (exp_fold (open_rec K U V) (open_te_rec K U e))"
| "open_te_rec K U (exp_rcd_nil) = (exp_rcd_nil)"
| "open_te_rec K U (exp_rcd_cons i e1 e2) = (exp_rcd_cons i (open_te_rec K U e1) (open_te_rec K U e2))"
| "open_te_rec K U (exp_rcd_proj e1 i) = (exp_rcd_proj (open_te_rec K U e1) i)"

fun open_ee_rec :: "nat \<Rightarrow> obj_exp \<Rightarrow> obj_exp \<Rightarrow> obj_exp" where
  "open_ee_rec k f (ENat) = (ENat)"
| "open_ee_rec k f (exp_bvar i) = (if k = i then f else (exp_bvar i))"
| "open_ee_rec k f (exp_fvar x) = (exp_fvar x)"
| "open_ee_rec k f (exp_abs V e1) = (exp_abs V (open_ee_rec (Suc k) f e1))"
| "open_ee_rec k f (exp_app e1 e2) = (exp_app (open_ee_rec k f e1) (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_tabs V e1) = (exp_tabs V (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_tapp e1 V) = (exp_tapp (open_ee_rec k f e1) V)"
| "open_ee_rec k f (exp_unfold V e) = (exp_unfold V (open_ee_rec k f e))"
| "open_ee_rec k f (exp_fold V e) = (exp_fold V (open_ee_rec k f e))"
| "open_ee_rec k f (exp_rcd_nil) = (exp_rcd_nil)"
| "open_ee_rec k f (exp_rcd_cons i e1 e2) = (exp_rcd_cons i (open_ee_rec k f e1) (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_rcd_proj e1 i) = (exp_rcd_proj (open_ee_rec k f e1) i)"

abbreviation open_te where "open_te e t \<equiv> open_te_rec 0 t e"
abbreviation open_ee where "open_ee e v \<equiv> open_ee_rec 0 v e"

inductive rt_expr :: "obj_exp \<Rightarrow> bool" where
  rt_expr_rcd_nil: "rt_expr exp_rcd_nil"
| rt_expr_rcd_cons: "rt_expr (exp_rcd_cons i e1 e2)"

inductive expr :: "obj_exp \<Rightarrow> bool" where
  expr_nat: "expr ENat"
| expr_var: "expr (exp_fvar x)"
| expr_abs: "finite L \<Longrightarrow> lc_ty T \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> expr (open_ee e1 (exp_fvar x))) \<Longrightarrow> expr (exp_abs T e1)"
| expr_app: "expr e1 \<Longrightarrow> expr e2 \<Longrightarrow> expr (exp_app e1 e2)"
| expr_tabs: "finite L \<Longrightarrow> lc_ty T \<Longrightarrow> (\<And>X. X \<notin> L \<Longrightarrow> expr (open_te e1 (FVar X))) \<Longrightarrow> expr (exp_tabs T e1)"
| expr_tapp: "expr e1 \<Longrightarrow> lc_ty V \<Longrightarrow> expr (exp_tapp e1 V)"
| expr_unfold: "lc_ty T \<Longrightarrow> expr e \<Longrightarrow> expr (exp_unfold T e)"
| expr_fold: "lc_ty T \<Longrightarrow> expr e \<Longrightarrow> expr (exp_fold T e)"
| expr_rcd_nil: "expr exp_rcd_nil"
| expr_rcd_cons: "expr e1 \<Longrightarrow> expr e2 \<Longrightarrow> rt_expr e2 \<Longrightarrow> expr (exp_rcd_cons i e1 e2)"
| expr_rcd_proj: "expr e \<Longrightarrow> expr (exp_rcd_proj e i)"

fun elookup where "elookup j (exp_rcd_cons i a b) = (if i=j then Some a else elookup j b)" | "elookup j _ = None"
fun elabels where "elabels (exp_rcd_cons i a b) = insert i (elabels b)" | "elabels _ = {}"

inductive typing :: "env \<Rightarrow> obj_exp \<Rightarrow> obj_ty \<Rightarrow> bool" where
  typing_nat: "wf_env G \<Longrightarrow> typing G (ENat) (TNat)"
| typing_var: "wf_env E \<Longrightarrow> (x,BindTyp T) \<in> set E \<Longrightarrow> typing E (exp_fvar x) T"
| typing_abs: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> typing ((x,BindTyp V) # E) (open_ee e1 (exp_fvar x)) T1) \<Longrightarrow> typing E (exp_abs V e1) (Arr V T1)"
| typing_app: "typing E e1 (Arr T1 T2) \<Longrightarrow> typing E e2 T1 \<Longrightarrow> typing E (exp_app e1 e2) T2"
| typing_tabs: "finite L \<Longrightarrow> (\<And>X. X \<notin> L \<Longrightarrow> typing ((X,BindSub V) # E) (open_te e1 (FVar X)) (opn T1 (FVar X))) \<Longrightarrow> typing E (exp_tabs V e1) (AllT V T1)"
| typing_tapp: "typing E e1 (AllT T1 T2) \<Longrightarrow> sub E T T1 \<Longrightarrow> typing E (exp_tapp e1 T) (opn T2 T)"
| typing_fold: "sub G (Mu A) T \<Longrightarrow> typing G e (opn A T) \<Longrightarrow> typing G (exp_fold T e) T"
| typing_unfold: "typing G e A \<Longrightarrow> sub G A (Mu T) \<Longrightarrow> typing G (exp_unfold A e) (opn T A)"
| typing_sub: "typing E e S \<Longrightarrow> sub E S T \<Longrightarrow> typing E e T"
| typing_proj: "typing G e T \<Longrightarrow> tlookup i T = Some Ti \<Longrightarrow> typing G (exp_rcd_proj e i) Ti"
| typing_rcd_nil: "wf_env G \<Longrightarrow> typing G exp_rcd_nil RNil"
| typing_rcd_cons: "typing G e1 T1 \<Longrightarrow> typing G e2 T2 \<Longrightarrow> rt_type T2 \<Longrightarrow> rt_expr e2 \<Longrightarrow> i \<notin> (elabels e2) \<Longrightarrow> typing G (exp_rcd_cons i e1 e2) (RCons i T1 T2)"

inductive is_val :: "obj_exp \<Rightarrow> bool" where
  value_abs: "expr (exp_abs T t1) \<Longrightarrow> is_val (exp_abs T t1)"
| value_tabs: "expr (exp_tabs T t1) \<Longrightarrow> is_val (exp_tabs T t1)"
| value_nat: "is_val ENat"
| value_fold: "lc_ty T \<Longrightarrow> is_val e \<Longrightarrow> is_val (exp_fold T e)"
| value_rcd_nil: "is_val exp_rcd_nil"
| value_rcd_cons: "is_val e1 \<Longrightarrow> is_val e2 \<Longrightarrow> rt_expr e2 \<Longrightarrow> is_val (exp_rcd_cons i e1 e2)"

inductive step :: "obj_exp \<Rightarrow> obj_exp \<Rightarrow> bool" where
  step_beta: "expr (exp_abs T e1) \<Longrightarrow> is_val e2 \<Longrightarrow> step (exp_app (exp_abs T e1) e2) (open_ee e1 e2)"
| step_app1: "expr e2 \<Longrightarrow> step e1 e1' \<Longrightarrow> step (exp_app e1 e2) (exp_app e1' e2)"
| step_app2: "is_val v1 \<Longrightarrow> step e2 e2' \<Longrightarrow> step (exp_app v1 e2) (exp_app v1 e2')"
| step_tapp: "lc_ty V \<Longrightarrow> step e1 e1' \<Longrightarrow> step (exp_tapp e1 V) (exp_tapp e1' V)"
| step_tabs: "expr (exp_tabs T1 e1) \<Longrightarrow> lc_ty T2 \<Longrightarrow> step (exp_tapp (exp_tabs T1 e1) T2) (open_te e1 T2)"
| step_fld: "is_val v \<Longrightarrow> lc_ty T \<Longrightarrow> lc_ty S \<Longrightarrow> step (exp_unfold S (exp_fold T v)) v"
| step_fold: "step e e' \<Longrightarrow> lc_ty T \<Longrightarrow> step (exp_fold T e) (exp_fold T e')"
| step_unfold: "step e e' \<Longrightarrow> lc_ty T \<Longrightarrow> step (exp_unfold T e) (exp_unfold T e')"
| step_projrcd: "is_val e \<Longrightarrow> elookup i e = Some vi\<Longrightarrow> step (exp_rcd_proj e i) vi"
| step_proj: "step e1 e2 \<Longrightarrow> step (exp_rcd_proj e1 i) (exp_rcd_proj e2 i)"
| step_rcd_head: "step e1 e2 \<Longrightarrow> step (exp_rcd_cons i e1 e) (exp_rcd_cons i e2 e)"
| step_rcd_cons: "is_val v1 \<Longrightarrow> step e1 e2 \<Longrightarrow> step (exp_rcd_cons i v1 e1) (exp_rcd_cons i v1 e2)"

end
