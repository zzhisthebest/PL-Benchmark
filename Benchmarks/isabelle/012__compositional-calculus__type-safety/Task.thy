theory Task
  imports Main
begin

datatype cty = t_tvar_b nat | t_tvar_f nat | t_int | t_top | t_bot | t_forall cty cty | t_arrow cty cty | t_and cty cty | t_rcd nat cty
datatype exp = e_var_b nat | e_var_f nat | e_top | e_lit nat | e_abs cty exp | e_fixpoint cty exp | e_app exp exp | e_merge exp exp | e_anno exp cty | e_rcd nat exp | e_proj exp nat | e_tabs exp | e_tapp exp cty
datatype dirflag = Infer | Chk
datatype arg = arg_exp exp | arg_la nat | arg_typ cty

type_synonym typing_ctx = "(nat \<times> cty) list"
abbreviation uniq where "uniq g \<equiv> distinct (map fst g)"
abbreviation binds where "binds x a g \<equiv> (x,a) \<in> set g"

fun open_typ_wrt_typ_rec :: "nat \<Rightarrow> cty \<Rightarrow> cty \<Rightarrow> cty" where
  "open_typ_wrt_typ_rec k A5 (t_tvar_b i) = (if i < k then t_tvar_b i else if i = k then A5 else t_tvar_b (i-1))"
| "open_typ_wrt_typ_rec k A5 (t_tvar_f X) = t_tvar_f X"
| "open_typ_wrt_typ_rec k A5 t_int = t_int"
| "open_typ_wrt_typ_rec k A5 t_top = t_top"
| "open_typ_wrt_typ_rec k A5 t_bot = t_bot"
| "open_typ_wrt_typ_rec k A5 (t_forall A B) = t_forall (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec (Suc k) A5 B)"
| "open_typ_wrt_typ_rec k A5 (t_arrow A B) = t_arrow (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)"
| "open_typ_wrt_typ_rec k A5 (t_and A B) = t_and (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)"
| "open_typ_wrt_typ_rec k A5 (t_rcd l A) = t_rcd l (open_typ_wrt_typ_rec k A5 A)"
abbreviation open_typ_wrt_typ where "open_typ_wrt_typ a b \<equiv> open_typ_wrt_typ_rec 0 b a"

fun open_exp_wrt_typ_rec :: "nat \<Rightarrow> cty \<Rightarrow> exp \<Rightarrow> exp" where
  "open_exp_wrt_typ_rec k A5 (e_var_b i) = e_var_b i"
| "open_exp_wrt_typ_rec k A5 (e_var_f x) = e_var_f x"
| "open_exp_wrt_typ_rec k A5 e_top = e_top"
| "open_exp_wrt_typ_rec k A5 (e_lit i) = e_lit i"
| "open_exp_wrt_typ_rec k A5 (e_abs A e) = e_abs (open_typ_wrt_typ_rec k A5 A) (open_exp_wrt_typ_rec k A5 e)"
| "open_exp_wrt_typ_rec k A5 (e_fixpoint A e) = e_fixpoint (open_typ_wrt_typ_rec k A5 A) (open_exp_wrt_typ_rec k A5 e)"
| "open_exp_wrt_typ_rec k A5 (e_app e1 e2) = e_app (open_exp_wrt_typ_rec k A5 e1) (open_exp_wrt_typ_rec k A5 e2)"
| "open_exp_wrt_typ_rec k A5 (e_merge e1 e2) = e_merge (open_exp_wrt_typ_rec k A5 e1) (open_exp_wrt_typ_rec k A5 e2)"
| "open_exp_wrt_typ_rec k A5 (e_anno e A) = e_anno (open_exp_wrt_typ_rec k A5 e) (open_typ_wrt_typ_rec k A5 A)"
| "open_exp_wrt_typ_rec k A5 (e_rcd l e) = e_rcd l (open_exp_wrt_typ_rec k A5 e)"
| "open_exp_wrt_typ_rec k A5 (e_proj e l) = e_proj (open_exp_wrt_typ_rec k A5 e) l"
| "open_exp_wrt_typ_rec k A5 (e_tabs e) = e_tabs (open_exp_wrt_typ_rec (Suc k) A5 e)"
| "open_exp_wrt_typ_rec k A5 (e_tapp e A) = e_tapp (open_exp_wrt_typ_rec k A5 e) (open_typ_wrt_typ_rec k A5 A)"
abbreviation open_exp_wrt_typ where "open_exp_wrt_typ a b \<equiv> open_exp_wrt_typ_rec 0 b a"

fun open_exp_wrt_exp_rec :: "nat \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> exp" where
  "open_exp_wrt_exp_rec k e_5 (e_var_b i) = (if i < k then e_var_b i else if i = k then e_5 else e_var_b (i-1))"
| "open_exp_wrt_exp_rec k e_5 (e_var_f x) = e_var_f x"
| "open_exp_wrt_exp_rec k e_5 e_top = e_top"
| "open_exp_wrt_exp_rec k e_5 (e_lit i) = e_lit i"
| "open_exp_wrt_exp_rec k e_5 (e_abs A e) = e_abs A (open_exp_wrt_exp_rec (Suc k) e_5 e)"
| "open_exp_wrt_exp_rec k e_5 (e_fixpoint A e) = e_fixpoint A (open_exp_wrt_exp_rec (Suc k) e_5 e)"
| "open_exp_wrt_exp_rec k e_5 (e_app e1 e2) = e_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)"
| "open_exp_wrt_exp_rec k e_5 (e_merge e1 e2) = e_merge (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)"
| "open_exp_wrt_exp_rec k e_5 (e_anno e A) = e_anno (open_exp_wrt_exp_rec k e_5 e) A"
| "open_exp_wrt_exp_rec k e_5 (e_rcd l e) = e_rcd l (open_exp_wrt_exp_rec k e_5 e)"
| "open_exp_wrt_exp_rec k e_5 (e_proj e l) = e_proj (open_exp_wrt_exp_rec k e_5 e) l"
| "open_exp_wrt_exp_rec k e_5 (e_tabs e) = e_tabs (open_exp_wrt_exp_rec k e_5 e)"
| "open_exp_wrt_exp_rec k e_5 (e_tapp e A) = e_tapp (open_exp_wrt_exp_rec k e_5 e) A"
abbreviation open_exp_wrt_exp where "open_exp_wrt_exp a b \<equiv> open_exp_wrt_exp_rec 0 b a"

inductive lc_typ :: "cty \<Rightarrow> bool" where
  lc_t_tvar_f: "(lc_typ (t_tvar_f X))"
| lc_t_int: "(lc_typ t_int)"
| lc_t_top: "(lc_typ t_top)"
| lc_t_bot: "(lc_typ t_bot)"
| lc_t_forall: "(lc_typ A) \<Longrightarrow> (\<And>X. lc_typ (open_typ_wrt_typ B (t_tvar_f X))) \<Longrightarrow> (lc_typ (t_forall A B))"
| lc_t_arrow: "(lc_typ A) \<Longrightarrow> (lc_typ B) \<Longrightarrow> (lc_typ (t_arrow A B))"
| lc_t_and: "(lc_typ A) \<Longrightarrow> (lc_typ B) \<Longrightarrow> (lc_typ (t_and A B))"
| lc_t_rcd: "(lc_typ A) \<Longrightarrow> (lc_typ (t_rcd l A))"

inductive lc_exp :: "exp \<Rightarrow> bool" where
  lc_e_var_f: "(lc_exp (e_var_f x))"
| lc_e_top: "(lc_exp e_top)"
| lc_e_lit: "(lc_exp (e_lit i))"
| lc_e_abs: "(lc_typ A) \<Longrightarrow> (\<And>x. lc_exp (open_exp_wrt_exp e (e_var_f x))) \<Longrightarrow> (lc_exp (e_abs A e))"
| lc_e_fixpoint: "(lc_typ A) \<Longrightarrow> (\<And>x. lc_exp (open_exp_wrt_exp e (e_var_f x))) \<Longrightarrow> (lc_exp (e_fixpoint A e))"
| lc_e_app: "(lc_exp e1) \<Longrightarrow> (lc_exp e2) \<Longrightarrow> (lc_exp (e_app e1 e2))"
| lc_e_merge: "(lc_exp e1) \<Longrightarrow> (lc_exp e2) \<Longrightarrow> (lc_exp (e_merge e1 e2))"
| lc_e_anno: "(lc_exp e) \<Longrightarrow> (lc_typ A) \<Longrightarrow> (lc_exp (e_anno e A))"
| lc_e_rcd: "(lc_exp e) \<Longrightarrow> (lc_exp (e_rcd l e))"
| lc_e_proj: "(lc_exp e) \<Longrightarrow> (lc_exp (e_proj e l))"
| lc_e_tabs: "(\<And>X. lc_exp (open_exp_wrt_typ e (t_tvar_f X))) \<Longrightarrow> (lc_exp (e_tabs e))"
| lc_e_tapp: "(lc_exp e) \<Longrightarrow> (lc_typ A) \<Longrightarrow> (lc_exp (e_tapp e A))"

inductive TWell :: "typing_ctx \<Rightarrow> cty \<Rightarrow> bool" where
  TW_top: "TWell D t_top"
| TW_bot: "TWell D t_bot"
| TW_int: "TWell D t_int"
| TW_var: "binds X A D \<Longrightarrow> TWell D (t_tvar_f X)"
| TW_rcd: "TWell D A \<Longrightarrow> TWell D (t_rcd l A)"
| TW_arrow: "TWell D A \<Longrightarrow> TWell D B \<Longrightarrow> TWell D (t_arrow A B)"
| TW_and: "TWell D A \<Longrightarrow> TWell D B \<Longrightarrow> TWell D (t_and A B)"
| TW_all: "TWell D A \<Longrightarrow> (\<And>X. X \<notin> set L \<Longrightarrow> TWell (Cons (X , A) D) (open_typ_wrt_typ B (t_tvar_f X))) \<Longrightarrow> TWell D (t_forall A B)"

inductive CWell :: "typing_ctx \<Rightarrow> typing_ctx \<Rightarrow> bool" where
  CW_empty: "CWell D []"
| CW_cons: "CWell D G \<Longrightarrow> TWell D A \<Longrightarrow> CWell D (Cons (x , A) G)"

inductive TCWell :: "typing_ctx \<Rightarrow> bool" where
  TCW_empty: "TCWell []"
| TCW_cons: "TCWell D \<Longrightarrow> TWell D A \<Longrightarrow> uniq (Cons (X , A) D) \<Longrightarrow> TCWell (Cons (X , A) D)"

inductive botLike :: "cty \<Rightarrow> bool" where
  BL_bot: "botLike t_bot"
| BL_andl: "lc_typ B \<Longrightarrow> botLike A \<Longrightarrow> botLike (t_and A B)"
| BL_andr: "lc_typ A \<Longrightarrow> botLike B \<Longrightarrow> botLike (t_and A B)"

inductive topLike :: "typing_ctx \<Rightarrow> cty \<Rightarrow> bool" where
  TL_top: "TCWell D \<Longrightarrow> topLike D t_top"
| TL_and: "topLike D A \<Longrightarrow> topLike D B \<Longrightarrow> topLike D (t_and A B)"
| TL_arrow: "TWell D A \<Longrightarrow> topLike D B \<Longrightarrow> topLike D (t_arrow A B)"
| TL_rcd: "topLike D B \<Longrightarrow> topLike D (t_rcd l B)"
| TL_all: "(\<And>X. X \<notin> set L \<Longrightarrow> topLike (Cons (X , A) D) (open_typ_wrt_typ B (t_tvar_f X))) \<Longrightarrow> topLike D (t_forall A B)"
| TL_var: "TCWell D \<Longrightarrow> binds X A D \<Longrightarrow> botLike A \<Longrightarrow> topLike D (t_tvar_f X)"

inductive notTopLike :: "typing_ctx \<Rightarrow> cty \<Rightarrow> bool" where
  NTL: "TCWell D \<Longrightarrow> TWell D A \<Longrightarrow> \<not> (topLike D A) \<Longrightarrow> notTopLike D A"

inductive ord :: "cty \<Rightarrow> bool" where
  O_var: "ord (t_tvar_f X)"
| O_top: "ord t_top"
| O_bot: "ord t_bot"
| O_int: "ord t_int"
| O_arrow: "lc_typ A \<Longrightarrow> ord B \<Longrightarrow> ord (t_arrow A B)"
| O_all: "lc_typ A \<Longrightarrow> (\<And>X. X \<notin> set L \<Longrightarrow> ord (open_typ_wrt_typ B (t_tvar_f X))) \<Longrightarrow> ord (t_forall A B)"
| O_rcd: "ord B \<Longrightarrow> ord (t_rcd l B)"

inductive spl :: "cty \<Rightarrow> cty \<Rightarrow> cty \<Rightarrow> bool" where
  Sp_arrow: "lc_typ A \<Longrightarrow> spl B C1 C2 \<Longrightarrow> spl (t_arrow A B) (t_arrow A C1) (t_arrow A C2)"
| Sp_all: "lc_typ A \<Longrightarrow> (\<And>X. X \<notin> set L \<Longrightarrow> spl (open_typ_wrt_typ B (t_tvar_f X)) (open_typ_wrt_typ C1 (t_tvar_f X)) (open_typ_wrt_typ C2 (t_tvar_f X))) \<Longrightarrow> spl (t_forall A B) (t_forall A C1) (t_forall A C2)"
| Sp_rcd: "spl B C1 C2 \<Longrightarrow> spl (t_rcd l B) (t_rcd l C1) (t_rcd l C2)"
| Sp_and: "lc_typ A \<Longrightarrow> lc_typ B \<Longrightarrow> spl (t_and A B) A B"

inductive algo_sub :: "typing_ctx \<Rightarrow> cty \<Rightarrow> cty \<Rightarrow> bool" where
  S_var: "TCWell D \<Longrightarrow> TWell D (t_tvar_f X) \<Longrightarrow> algo_sub D (t_tvar_f X) (t_tvar_f X)"
| S_int: "TCWell D \<Longrightarrow> algo_sub D t_int t_int"
| S_top: "TWell D A \<Longrightarrow> ord B \<Longrightarrow> topLike D B \<Longrightarrow> algo_sub D A B"
| S_bot: "TCWell D \<Longrightarrow> TWell D A \<Longrightarrow> ord A \<Longrightarrow> algo_sub D t_bot A"
| S_andl: "TWell D B \<Longrightarrow> ord C \<Longrightarrow> algo_sub D A C \<Longrightarrow> algo_sub D (t_and A B) C"
| S_andr: "TWell D A \<Longrightarrow> ord C \<Longrightarrow> algo_sub D B C \<Longrightarrow> algo_sub D (t_and A B) C"
| S_arrow: "ord B2 \<Longrightarrow> algo_sub D A2 A1 \<Longrightarrow> algo_sub D B1 B2 \<Longrightarrow> algo_sub D (t_arrow A1 B1) (t_arrow A2 B2)"
| S_all: "(\<And>X. X \<notin> set L \<Longrightarrow> ord (open_typ_wrt_typ B2 (t_tvar_f X))) \<Longrightarrow> algo_sub D B1 A1 \<Longrightarrow> (\<And>X. X \<notin> set L \<Longrightarrow> algo_sub (Cons (X , B1) D) (open_typ_wrt_typ A2 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) \<Longrightarrow> algo_sub D (t_forall A1 A2) (t_forall B1 B2)"
| S_rcd: "ord B \<Longrightarrow> algo_sub D A B \<Longrightarrow> algo_sub D (t_rcd l A) (t_rcd l B)"
| S_and: "spl B B1 B2 \<Longrightarrow> algo_sub D A B1 \<Longrightarrow> algo_sub D A B2 \<Longrightarrow> algo_sub D A B"

inductive disjoint_axiom :: "cty \<Rightarrow> cty \<Rightarrow> bool" where
  Dax_intArrow: "lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> disjoint_axiom t_int (t_arrow A1 A2)"
| Dax_intRcd: "lc_typ A \<Longrightarrow> disjoint_axiom t_int (t_rcd l A)"
| Dax_intAll: "lc_typ A \<Longrightarrow> lc_typ (t_forall A B) \<Longrightarrow> disjoint_axiom t_int (t_forall A B)"
| Dax_arrowRcd: "lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> lc_typ A \<Longrightarrow> disjoint_axiom (t_arrow A1 A2) (t_rcd l A)"
| Dax_arrowAll: "lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> lc_typ A \<Longrightarrow> lc_typ (t_forall A B) \<Longrightarrow> disjoint_axiom (t_arrow A1 A2) (t_forall A B)"
| Dax_rcdAll: "lc_typ C \<Longrightarrow> lc_typ A \<Longrightarrow> lc_typ (t_forall A B) \<Longrightarrow> disjoint_axiom (t_rcd l C) (t_forall A B)"
| Dax_arrowInt: "lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> disjoint_axiom (t_arrow A1 A2) t_int"
| Dax_rcdInt: "lc_typ A \<Longrightarrow> disjoint_axiom (t_rcd l A) t_int"
| Dax_allInt: "lc_typ A \<Longrightarrow> lc_typ (t_forall A B) \<Longrightarrow> disjoint_axiom (t_forall A B) t_int"
| Dax_rcdArrow: "lc_typ A \<Longrightarrow> lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> disjoint_axiom (t_rcd l A) (t_arrow A1 A2)"
| Dax_allArrow: "lc_typ A \<Longrightarrow> lc_typ (t_forall A B) \<Longrightarrow> lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> disjoint_axiom (t_forall A B) (t_arrow A1 A2)"
| Dax_allRcd: "lc_typ A \<Longrightarrow> lc_typ (t_forall A B) \<Longrightarrow> lc_typ C \<Longrightarrow> disjoint_axiom (t_forall A B) (t_rcd l C)"
| Dax_rcdNeq: "lc_typ A \<Longrightarrow> lc_typ B \<Longrightarrow> l1 \<noteq> l2 \<Longrightarrow> disjoint_axiom (t_rcd l1 A) (t_rcd l2 B)"

inductive disjoint :: "typing_ctx \<Rightarrow> cty \<Rightarrow> cty \<Rightarrow> bool" where
  D_ax: "TCWell D \<Longrightarrow> TWell D A \<Longrightarrow> TWell D B \<Longrightarrow> disjoint_axiom A B \<Longrightarrow> disjoint D A B"
| D_topl: "TWell D B \<Longrightarrow> topLike D A \<Longrightarrow> disjoint D A B"
| D_topr: "TWell D A \<Longrightarrow> topLike D B \<Longrightarrow> disjoint D A B"
| D_arrow: "TWell D (t_arrow A1 A2) \<Longrightarrow> TWell D (t_arrow B1 B2) \<Longrightarrow> disjoint D A2 B2 \<Longrightarrow> disjoint D (t_arrow A1 A2) (t_arrow B1 B2)"
| D_rcdEq: "disjoint D A B \<Longrightarrow> disjoint D (t_rcd l A) (t_rcd l B)"
| D_all: "TWell D A1 \<Longrightarrow> TWell D A2 \<Longrightarrow> (\<And>X. X \<notin> set L \<Longrightarrow> disjoint (Cons (X , (t_and A1 A2)) D) (open_typ_wrt_typ B1 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) \<Longrightarrow> disjoint D (t_forall A1 B1) (t_forall A2 B2)"
| D_varl: "binds X A D \<Longrightarrow> algo_sub D A B \<Longrightarrow> disjoint D (t_tvar_f X) B"
| D_varr: "binds X A D \<Longrightarrow> algo_sub D A B \<Longrightarrow> disjoint D B (t_tvar_f X)"
| D_andl: "spl A A1 A2 \<Longrightarrow> disjoint D A1 B \<Longrightarrow> disjoint D A2 B \<Longrightarrow> disjoint D A B"
| D_andr: "spl B B1 B2 \<Longrightarrow> disjoint D A B1 \<Longrightarrow> disjoint D A B2 \<Longrightarrow> disjoint D A B"

inductive appDist :: "cty \<Rightarrow> cty \<Rightarrow> bool" where
  AD_andArrow: "appDist A1 (t_arrow B1 C1) \<Longrightarrow> appDist A2 (t_arrow B2 C2) \<Longrightarrow> appDist (t_and A1 A2) (t_arrow (t_and B1 B2) (t_and C1 C2))"
| AD_andRcd: "appDist A1 (t_rcd l B1) \<Longrightarrow> appDist A2 (t_rcd l B2) \<Longrightarrow> appDist (t_and A1 A2) (t_rcd l (t_and B1 B2))"
| AD_andAll: "appDist A1 (t_forall B1 C1) \<Longrightarrow> appDist A2 (t_forall B2 C2) \<Longrightarrow> appDist (t_and A1 A2) (t_forall (t_and B1 B2) (t_and C1 C2))"
| AD_refl: "lc_typ A \<Longrightarrow> appDist A A"

inductive is_value :: "exp \<Rightarrow> bool" where
  V_unit: "is_value e_top"
| V_lit: "is_value (e_lit i)"
| V_abs: "lc_typ A \<Longrightarrow> lc_exp (e_abs A e) \<Longrightarrow> lc_typ B \<Longrightarrow> is_value (e_anno ((e_abs A e)) B)"
| V_bareAbs: "lc_typ A \<Longrightarrow> lc_exp (e_abs A e) \<Longrightarrow> is_value ((e_abs A e))"
| V_tabs: "lc_exp (e_tabs e) \<Longrightarrow> lc_typ B \<Longrightarrow> is_value (e_anno ((e_tabs e)) B)"
| V_bareTabs: "lc_exp (e_tabs e) \<Longrightarrow> is_value ((e_tabs e))"
| V_rcd: "lc_exp e \<Longrightarrow> lc_typ B \<Longrightarrow> is_value (e_anno (e_rcd l e) B)"
| V_bareRcd: "lc_exp e \<Longrightarrow> is_value (e_rcd l e)"
| V_merge: "is_value v1 \<Longrightarrow> is_value v2 \<Longrightarrow> is_value (e_merge v1 v2)"

inductive casting :: "exp \<Rightarrow> cty \<Rightarrow> exp \<Rightarrow> bool" where
  Cast_int: "casting (e_lit i) t_int (e_lit i)"
| Cast_top: "lc_exp v \<Longrightarrow> casting v t_top e_top"
| Cast_topArrow: "lc_exp v \<Longrightarrow> ord (t_arrow A1 A2) \<Longrightarrow> topLike [] (t_arrow A1 A2) \<Longrightarrow> casting v (t_arrow A1 A2) (e_anno ((e_abs t_top e_top)) (t_arrow A1 A2))"
| Cast_topAll: "lc_exp v \<Longrightarrow> ord (t_forall A1 A2) \<Longrightarrow> topLike [] (t_forall A1 A2) \<Longrightarrow> casting v (t_forall A1 A2) (e_anno ((e_tabs e_top)) (t_forall A1 A2))"
| Cast_topRcd: "lc_exp v \<Longrightarrow> ord (t_rcd l A) \<Longrightarrow> topLike [] (t_rcd l A) \<Longrightarrow> casting v (t_rcd l A) (e_anno (e_rcd l e_top) (t_rcd l A))"
| Cast_anno: "lc_exp e \<Longrightarrow> ord B \<Longrightarrow> notTopLike [] B \<Longrightarrow> algo_sub [] A B \<Longrightarrow> casting (e_anno e A) B (e_anno e B)"
| Cast_mergel: "lc_exp v2 \<Longrightarrow> ord A \<Longrightarrow> casting v1 A v1' \<Longrightarrow> casting (e_merge v1 v2) A v1'"
| Cast_merger: "lc_exp v1 \<Longrightarrow> ord A \<Longrightarrow> casting v2 A v2' \<Longrightarrow> casting (e_merge v1 v2) A v2'"
| Cast_and: "spl A B C \<Longrightarrow> casting v B v1 \<Longrightarrow> casting v C v2 \<Longrightarrow> casting v A (e_merge v1 v2)"

inductive wrapping :: "exp \<Rightarrow> cty \<Rightarrow> exp \<Rightarrow> bool" where
  EW_top: "lc_exp e \<Longrightarrow> wrapping e t_top e_top"
| EW_topArrow: "lc_exp e \<Longrightarrow> ord (t_arrow A1 A2) \<Longrightarrow> topLike [] (t_arrow A1 A2) \<Longrightarrow> wrapping e (t_arrow A1 A2) (e_anno ((e_abs t_top e_top)) (t_arrow A1 A2))"
| EW_topAll: "lc_exp e \<Longrightarrow> ord (t_forall A1 A2) \<Longrightarrow> topLike [] (t_forall A1 A2) \<Longrightarrow> wrapping e (t_forall A1 A2) (e_anno ((e_tabs e_top)) (t_forall A1 A2))"
| EW_topRcd: "lc_exp e \<Longrightarrow> ord (t_rcd l A) \<Longrightarrow> topLike [] (t_rcd l A) \<Longrightarrow> wrapping e (t_rcd l A) (e_anno (e_rcd l e_top) (t_rcd l A))"
| EW_anno: "lc_exp e \<Longrightarrow> ord A \<Longrightarrow> notTopLike [] A \<Longrightarrow> wrapping e A (e_anno e A)"
| EW_and: "spl A B C \<Longrightarrow> wrapping e B e1 \<Longrightarrow> wrapping e C e2 \<Longrightarrow> wrapping e A (e_merge e1 e2)"

inductive papp :: "exp \<Rightarrow> arg \<Rightarrow> exp \<Rightarrow> bool" where
  PApp_abs: "lc_exp (e_abs A e1) \<Longrightarrow> appDist B (t_arrow C1 C2) \<Longrightarrow> wrapping e2 A e2' \<Longrightarrow> papp (e_anno ((e_abs A e1)) B) (arg_exp e2) (e_anno ((open_exp_wrt_exp e1 e2')) C2)"
| PApp_tabs: "lc_exp (e_tabs e) \<Longrightarrow> lc_typ C \<Longrightarrow> appDist A (t_forall B1 B2) \<Longrightarrow> papp (e_anno ((e_tabs e)) A) (arg_typ C) (e_anno ((open_exp_wrt_typ e C)) (open_typ_wrt_typ B2 C))"
| PApp_proj: "lc_exp e \<Longrightarrow> appDist A (t_rcd l B) \<Longrightarrow> papp (e_anno (e_rcd l e) A) (arg_la l) (e_anno e B)"
| PApp_merge: "papp v1 arg5 e1 \<Longrightarrow> papp v2 arg5 e2 \<Longrightarrow> papp (e_merge v1 v2) arg5 (e_merge e1 e2)"

inductive prevalue :: "exp \<Rightarrow> bool" where
  PV_int: "prevalue (e_lit i)"
| PV_top: "prevalue e_top"
| PV_anno: "lc_exp e \<Longrightarrow> lc_typ A \<Longrightarrow> prevalue (e_anno e A)"
| PV_merge: "prevalue u1 \<Longrightarrow> prevalue u2 \<Longrightarrow> prevalue (e_merge u1 u2)"

inductive pType :: "exp \<Rightarrow> cty \<Rightarrow> bool" where
  PT_top: "pType e_top t_top"
| PT_int: "pType (e_lit i) t_int"
| PT_anno: "lc_exp e \<Longrightarrow> lc_typ A \<Longrightarrow> pType ((e_anno e A)) A"
| PT_merge: "pType u1 A \<Longrightarrow> pType u2 B \<Longrightarrow> pType ((e_merge u1 u2)) (t_and A B)"

inductive consistent :: "exp \<Rightarrow> exp \<Rightarrow> bool" where
  C_lit: "consistent (e_lit i) (e_lit i)"
| C_anno: "lc_typ A \<Longrightarrow> lc_exp e \<Longrightarrow> lc_typ B \<Longrightarrow> consistent (e_anno e A) (e_anno e B)"
| C_disjoint: "pType u1 A \<Longrightarrow> pType u2 B \<Longrightarrow> disjoint [] A B \<Longrightarrow> prevalue u1 \<Longrightarrow> prevalue u2 \<Longrightarrow> consistent u1 u2"
| C_mergel: "consistent u1 u \<Longrightarrow> consistent u2 u \<Longrightarrow> consistent (e_merge u1 u2) u"
| C_merger: "consistent u u1 \<Longrightarrow> consistent u u2 \<Longrightarrow> consistent u (e_merge u1 u2)"

inductive Typing :: "typing_ctx \<Rightarrow> typing_ctx \<Rightarrow> exp \<Rightarrow> dirflag \<Rightarrow> cty \<Rightarrow> bool" where
  Typ_top: "TCWell D \<Longrightarrow> CWell D G \<Longrightarrow> uniq G \<Longrightarrow> Typing D G e_top Infer t_top"
| Typ_lit: "TCWell D \<Longrightarrow> CWell D G \<Longrightarrow> uniq G \<Longrightarrow> Typing D G (e_lit i) Infer t_int"
| Typ_var: "TCWell D \<Longrightarrow> CWell D G \<Longrightarrow> binds x A G \<Longrightarrow> uniq G \<Longrightarrow> Typing D G (e_var_f x) Infer A"
| Typ_abs: "algo_sub D B1 A \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Typing D (Cons (x , A) G) (open_exp_wrt_exp e (e_var_f x)) Chk B2) \<Longrightarrow> Typing D G (e_abs A e) Chk (t_arrow B1 B2)"
| Typ_app: "Typing D G e1 Infer A \<Longrightarrow> appDist A (t_arrow B C) \<Longrightarrow> Typing D G e2 Chk B \<Longrightarrow> Typing D G (e_app e1 e2) Infer C"
| Typ_tabs: "CWell D G \<Longrightarrow> (\<And>X. X \<notin> set L \<Longrightarrow> Typing (Cons (X , A) D) G (open_exp_wrt_typ e (t_tvar_f X)) Chk (open_typ_wrt_typ B (t_tvar_f X))) \<Longrightarrow> Typing D G (e_tabs e) Chk (t_forall A B)"
| Typ_tapp: "Typing D G e Infer B \<Longrightarrow> appDist B (t_forall C1 C2) \<Longrightarrow> disjoint D A C1 \<Longrightarrow> Typing D G (e_tapp e A) Infer (open_typ_wrt_typ C2 A)"
| Typ_proj: "Typing D G e Infer A \<Longrightarrow> appDist A (t_rcd l C) \<Longrightarrow> Typing D G (e_proj e l) Infer C"
| Typ_rcd: "Typing D G e Chk A \<Longrightarrow> Typing D G (e_rcd l e) Chk (t_rcd l A)"
| Typ_merge: "Typing D G e1 Infer A \<Longrightarrow> Typing D G e2 Infer B \<Longrightarrow> disjoint D A B \<Longrightarrow> Typing D G (e_merge e1 e2) Infer (t_and A B)"
| Typ_inter: "Typing D G e Chk A \<Longrightarrow> Typing D G e Chk B \<Longrightarrow> Typing D G e Chk (t_and A B)"
| Typ_anno: "Typing D G e Chk A \<Longrightarrow> Typing D G ((e_anno e A)) Infer A"
| Typ_fix: "(\<And>x. x \<notin> set L \<Longrightarrow> Typing D (Cons (x , A) G) (open_exp_wrt_exp e (e_var_f x)) Chk A) \<Longrightarrow> Typing D G (e_fixpoint A e) Infer A"
| Typ_mergev: "TCWell D \<Longrightarrow> CWell D G \<Longrightarrow> uniq G \<Longrightarrow> Typing [] [] u1 Infer A \<Longrightarrow> Typing [] [] u2 Infer B \<Longrightarrow> consistent u1 u2 \<Longrightarrow> Typing D G (e_merge u1 u2) Infer (t_and A B)"
| Typ_sub: "Typing D G e Infer A \<Longrightarrow> algo_sub D A B \<Longrightarrow> Typing D G e Chk B"

inductive step :: "exp \<Rightarrow> exp \<Rightarrow> bool" where
  Step_papp: "is_value v \<Longrightarrow> papp v (arg_exp e) e' \<Longrightarrow> step (e_app v e) e'"
| Step_pproj: "is_value v \<Longrightarrow> papp v (arg_la l) e \<Longrightarrow> step (e_proj v l) e"
| Step_ptapp: "is_value v \<Longrightarrow> papp v (arg_typ A) e \<Longrightarrow> step (e_tapp v A) e"
| Step_annov: "is_value v \<Longrightarrow> prevalue v \<Longrightarrow> casting v A v' \<Longrightarrow> step (e_anno v A) v'"
| Step_appl: "lc_exp e2 \<Longrightarrow> step e1 e1' \<Longrightarrow> step (e_app e1 e2) (e_app e1' e2)"
| Step_merge: "step e1 e1' \<Longrightarrow> step e2 e2' \<Longrightarrow> step (e_merge e1 e2) (e_merge e1' e2')"
| Step_mergel: "is_value v2 \<Longrightarrow> step e1 e1' \<Longrightarrow> step (e_merge e1 v2) (e_merge e1' v2)"
| Step_merger: "is_value v1 \<Longrightarrow> step e2 e2' \<Longrightarrow> step (e_merge v1 e2) (e_merge v1 e2')"
| Step_anno: "lc_typ A \<Longrightarrow> step e e' \<Longrightarrow> step (e_anno e A) (e_anno e' A)"
| Step_fix: "lc_exp (e_fixpoint A e) \<Longrightarrow> lc_typ A \<Longrightarrow> step (e_fixpoint A e) (e_anno (open_exp_wrt_exp e (e_fixpoint A e)) A)"
| Step_proj: "step e e' \<Longrightarrow> step (e_proj e l) (e_proj e' l)"
| Step_tapp: "lc_typ A \<Longrightarrow> step e e' \<Longrightarrow> step (e_tapp e A) (e_tapp e' A)"

theorem type_safety: "Typing [] [] e Infer A \<Longrightarrow> rtranclp step e e' \<Longrightarrow> is_value e' \<or> (\<exists>e''. step e' e'')"
  sorry

end
