theory Task
  imports Main
begin

abbreviation binds where "binds x v g \<equiv> (x,v) \<in> set g"
abbreviation env_dom where "env_dom g \<equiv> fst ` set g"

datatype utype =
  typ_unit
| typ_top
| typ_bot
| typ_var_b nat
| typ_var_f nat
| typ_arrow utype utype
| typ_all utype
| typ_union utype utype
| typ_intersection utype utype

datatype uexp =
  exp_unit
| exp_var_b nat
| exp_var_f nat
| exp_abs uexp
| exp_app uexp uexp
| exp_tabs uexp
| exp_tapp uexp utype
| exp_anno uexp utype

datatype conts =
  conts_infabs contd
| conts_inftapp utype conts
| conts_inftappunion utype utype conts
| conts_unioninftapp utype conts
| conts_sub utype
and contd =
  contd_infabsunion utype contd
| contd_infapp uexp conts
| contd_unioninfabs utype utype contd

datatype dbind =
  dbind_tvar_empty
| dbind_stvar_empty
| dbind_typ utype

datatype abind =
  abind_tvar_empty
| abind_stvar_empty
| abind_etvar_empty
| abind_var_typ utype

datatype work =
  work_infer uexp conts
| work_check uexp utype
| work_infabs utype contd
| work_infabsunion utype utype utype contd
| work_infapp utype utype uexp conts
| work_inftapp utype utype conts
| work_sub utype utype
| work_inftappunion utype utype utype conts
| work_unioninftapp utype utype conts
| work_unioninfabs utype utype utype utype contd
| work_applys conts utype
| work_applyd contd utype utype
type_synonym denv = "(nat \<times> dbind) list"
type_synonym aenv = "(nat \<times> abind) list"

datatype aworklist =
  aworklist_empty
| aworklist_cons_var aworklist nat abind
| aworklist_cons_work aworklist work

fun open_typ_wrt_typ_rec :: "nat \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> utype" where
  "open_typ_wrt_typ_rec k A_5 (typ_unit) = (typ_unit)"
| "open_typ_wrt_typ_rec k A_5 (typ_top) = (typ_top)"
| "open_typ_wrt_typ_rec k A_5 (typ_bot) = (typ_bot)"
| "open_typ_wrt_typ_rec k A_5 ((typ_var_b i)) = (if i < k then typ_var_b i else if i = k then A_5 else typ_var_b (i - 1))"
| "open_typ_wrt_typ_rec k A_5 ((typ_var_f X)) = (typ_var_f X)"
| "open_typ_wrt_typ_rec k A_5 ((typ_arrow A1 A2)) = (typ_arrow (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2))"
| "open_typ_wrt_typ_rec k A_5 ((typ_all A)) = (typ_all (open_typ_wrt_typ_rec (Suc k) A_5 A))"
| "open_typ_wrt_typ_rec k A_5 ((typ_union A1 A2)) = (typ_union (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2))"
| "open_typ_wrt_typ_rec k A_5 ((typ_intersection A1 A2)) = (typ_intersection (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2))"

fun open_exp_wrt_exp_rec :: "nat \<Rightarrow> uexp \<Rightarrow> uexp \<Rightarrow> uexp" where
  "open_exp_wrt_exp_rec k e_5 (exp_unit) = (exp_unit)"
| "open_exp_wrt_exp_rec k e_5 ((exp_var_b i)) = (if i < k then exp_var_b i else if i = k then e_5 else exp_var_b (i - 1))"
| "open_exp_wrt_exp_rec k e_5 ((exp_var_f x)) = (exp_var_f x)"
| "open_exp_wrt_exp_rec k e_5 ((exp_abs e)) = (exp_abs (open_exp_wrt_exp_rec (Suc k) e_5 e))"
| "open_exp_wrt_exp_rec k e_5 ((exp_app e1 e2)) = (exp_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2))"
| "open_exp_wrt_exp_rec k e_5 ((exp_tabs e)) = (exp_tabs (open_exp_wrt_exp_rec k e_5 e))"
| "open_exp_wrt_exp_rec k e_5 ((exp_tapp e A)) = (exp_tapp (open_exp_wrt_exp_rec k e_5 e) A)"
| "open_exp_wrt_exp_rec k e_5 ((exp_anno e A)) = (exp_anno (open_exp_wrt_exp_rec k e_5 e) A)"

fun open_exp_wrt_typ_rec :: "nat \<Rightarrow> utype \<Rightarrow> uexp \<Rightarrow> uexp" where
  "open_exp_wrt_typ_rec k A_5 (exp_unit) = (exp_unit)"
| "open_exp_wrt_typ_rec k A_5 ((exp_var_b i)) = (exp_var_b i)"
| "open_exp_wrt_typ_rec k A_5 ((exp_var_f x)) = (exp_var_f x)"
| "open_exp_wrt_typ_rec k A_5 ((exp_abs e)) = (exp_abs (open_exp_wrt_typ_rec k A_5 e))"
| "open_exp_wrt_typ_rec k A_5 ((exp_app e1 e2)) = (exp_app (open_exp_wrt_typ_rec k A_5 e1) (open_exp_wrt_typ_rec k A_5 e2))"
| "open_exp_wrt_typ_rec k A_5 ((exp_tabs e)) = (exp_tabs (open_exp_wrt_typ_rec (Suc k) A_5 e))"
| "open_exp_wrt_typ_rec k A_5 ((exp_tapp e A)) = (exp_tapp (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A))"
| "open_exp_wrt_typ_rec k A_5 ((exp_anno e A)) = (exp_anno (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A))"
abbreviation open_typ_wrt_typ where "open_typ_wrt_typ A_5 A__6 \<equiv> open_typ_wrt_typ_rec 0 A__6 A_5"
abbreviation open_exp_wrt_exp where "open_exp_wrt_exp e_5 e__6 \<equiv> open_exp_wrt_exp_rec 0 e__6 e_5"
abbreviation open_exp_wrt_typ where "open_exp_wrt_typ A_5 e_5 \<equiv> open_exp_wrt_typ_rec 0 e_5 A_5"

inductive lc_typ :: "utype \<Rightarrow> bool" where
  lc_typ_unit: "(lc_typ typ_unit)"
| lc_typ_top: "(lc_typ typ_top)"
| lc_typ_bot: "(lc_typ typ_bot)"
| lc_typ_var_f: "(lc_typ (typ_var_f X))"
| lc_typ_arrow: "(lc_typ A1) \<Longrightarrow> (lc_typ A2) \<Longrightarrow> (lc_typ (typ_arrow A1 A2))"
| lc_typ_all: "( \<forall>X . lc_typ ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> (lc_typ (typ_all A))"
| lc_typ_union: "(lc_typ A1) \<Longrightarrow> (lc_typ A2) \<Longrightarrow> (lc_typ (typ_union A1 A2))"
| lc_typ_intersection: "(lc_typ A1) \<Longrightarrow> (lc_typ A2) \<Longrightarrow> (lc_typ (typ_intersection A1 A2))"

fun ftvar_in_typ :: "utype \<Rightarrow> nat set" where
  "ftvar_in_typ (typ_unit) = ({})"
| "ftvar_in_typ (typ_top) = ({})"
| "ftvar_in_typ (typ_bot) = ({})"
| "ftvar_in_typ ((typ_var_b i)) = ({})"
| "ftvar_in_typ ((typ_var_f X)) = ({X})"
| "ftvar_in_typ ((typ_arrow A1 A2)) = ((ftvar_in_typ A1) \<union> (ftvar_in_typ A2))"
| "ftvar_in_typ ((typ_all A)) = ((ftvar_in_typ A))"
| "ftvar_in_typ ((typ_union A1 A2)) = ((ftvar_in_typ A1) \<union> (ftvar_in_typ A2))"
| "ftvar_in_typ ((typ_intersection A1 A2)) = ((ftvar_in_typ A1) \<union> (ftvar_in_typ A2))"

fun subst_typ_in_typ :: "utype \<Rightarrow> nat \<Rightarrow> utype \<Rightarrow> utype" where
  "subst_typ_in_typ A_5 X5 (typ_unit) = (typ_unit)"
| "subst_typ_in_typ A_5 X5 (typ_top) = (typ_top)"
| "subst_typ_in_typ A_5 X5 (typ_bot) = (typ_bot)"
| "subst_typ_in_typ A_5 X5 ((typ_var_b i)) = (typ_var_b i)"
| "subst_typ_in_typ A_5 X5 ((typ_var_f X)) = ((if X = X5 then A_5 else (typ_var_f X)))"
| "subst_typ_in_typ A_5 X5 ((typ_arrow A1 A2)) = (typ_arrow (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2))"
| "subst_typ_in_typ A_5 X5 ((typ_all A)) = (typ_all (subst_typ_in_typ A_5 X5 A))"
| "subst_typ_in_typ A_5 X5 ((typ_union A1 A2)) = (typ_union (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2))"
| "subst_typ_in_typ A_5 X5 ((typ_intersection A1 A2)) = (typ_intersection (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2))"

fun subst_typ_in_exp :: "utype \<Rightarrow> nat \<Rightarrow> uexp \<Rightarrow> uexp" where
  "subst_typ_in_exp A_5 X5 (exp_unit) = (exp_unit)"
| "subst_typ_in_exp A_5 X5 ((exp_var_b i)) = (exp_var_b i)"
| "subst_typ_in_exp A_5 X5 ((exp_var_f x)) = (exp_var_f x)"
| "subst_typ_in_exp A_5 X5 ((exp_abs e)) = (exp_abs (subst_typ_in_exp A_5 X5 e))"
| "subst_typ_in_exp A_5 X5 ((exp_app e1 e2)) = (exp_app (subst_typ_in_exp A_5 X5 e1) (subst_typ_in_exp A_5 X5 e2))"
| "subst_typ_in_exp A_5 X5 ((exp_tabs e)) = (exp_tabs (subst_typ_in_exp A_5 X5 e))"
| "subst_typ_in_exp A_5 X5 ((exp_tapp e A)) = (exp_tapp (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A))"
| "subst_typ_in_exp A_5 X5 ((exp_anno e A)) = (exp_anno (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A))"

fun subst_typ_in_contd :: "utype \<Rightarrow> nat \<Rightarrow> contd \<Rightarrow> contd" and subst_typ_in_conts :: "utype \<Rightarrow> nat \<Rightarrow> conts \<Rightarrow> conts" where
  "subst_typ_in_contd A5 X5 ((contd_infabsunion A cd)) = (contd_infabsunion (subst_typ_in_typ A5 X5 A) (subst_typ_in_contd A5 X5 cd))"
| "subst_typ_in_contd A5 X5 ((contd_infapp e cs)) = (contd_infapp (subst_typ_in_exp A5 X5 e) (subst_typ_in_conts A5 X5 cs))"
| "subst_typ_in_contd A5 X5 ((contd_unioninfabs A B cd)) = (contd_unioninfabs (subst_typ_in_typ A5 X5 A) (subst_typ_in_typ A5 X5 B) (subst_typ_in_contd A5 X5 cd))"
| "subst_typ_in_conts A_5 X5 ((conts_infabs cd)) = (conts_infabs (subst_typ_in_contd A_5 X5 cd))"
| "subst_typ_in_conts A_5 X5 ((conts_inftapp A cs)) = (conts_inftapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_conts A_5 X5 ((conts_inftappunion A1 A2 cs)) = (conts_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_conts A_5 X5 ((conts_unioninftapp A2 cs)) = (conts_unioninftapp (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_conts A_5 X5 ((conts_sub A)) = (conts_sub (subst_typ_in_typ A_5 X5 A))"

fun subst_typ_in_work :: "utype \<Rightarrow> nat \<Rightarrow> work \<Rightarrow> work" where
  "subst_typ_in_work A_5 X5 ((work_infer e cs)) = (work_infer (subst_typ_in_exp A_5 X5 e) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_work A_5 X5 ((work_check e A)) = (work_check (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A))"
| "subst_typ_in_work A_5 X5 ((work_infabs A cd)) = (work_infabs (subst_typ_in_typ A_5 X5 A) (subst_typ_in_contd A_5 X5 cd))"
| "subst_typ_in_work A_5 X5 ((work_infabsunion A1 B1 A2 cd)) = (work_infabsunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 B1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_contd A_5 X5 cd))"
| "subst_typ_in_work A_5 X5 ((work_infapp A B e cs)) = (work_infapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_typ A_5 X5 B) (subst_typ_in_exp A_5 X5 e) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_work A_5 X5 ((work_inftapp A1 A2 cs)) = (work_inftapp (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_work A_5 X5 ((work_sub A1 A2)) = (work_sub (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2))"
| "subst_typ_in_work A_5 X5 ((work_inftappunion A1 A2 B cs)) = (work_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_typ A_5 X5 B) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_work A_5 X5 ((work_unioninftapp A1 A2 cs)) = (work_unioninftapp (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs))"
| "subst_typ_in_work A_5 X5 ((work_unioninfabs A1 B1 A2 B2 cd)) = (work_unioninfabs (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 B1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_typ A_5 X5 B2) (subst_typ_in_contd A_5 X5 cd))"
| "subst_typ_in_work A_5 X5 ((work_applys cs A)) = (work_applys (subst_typ_in_conts A_5 X5 cs) (subst_typ_in_typ A_5 X5 A))"
| "subst_typ_in_work A_5 X5 ((work_applyd cd A B)) = (work_applyd (subst_typ_in_contd A_5 X5 cd) (subst_typ_in_typ A_5 X5 A) (subst_typ_in_typ A_5 X5 B))"

fun subst_typ_in_abind :: "utype \<Rightarrow> nat \<Rightarrow> abind \<Rightarrow> abind" where
  "subst_typ_in_abind A5 X5 (abind_tvar_empty) = (abind_tvar_empty)"
| "subst_typ_in_abind A5 X5 (abind_stvar_empty) = (abind_stvar_empty)"
| "subst_typ_in_abind A5 X5 (abind_etvar_empty) = (abind_etvar_empty)"
| "subst_typ_in_abind A5 X5 ((abind_var_typ A)) = (abind_var_typ (subst_typ_in_typ A5 X5 A))"

fun subst_typ_in_aworklist :: "utype \<Rightarrow> nat \<Rightarrow> aworklist \<Rightarrow> aworklist" where
  "subst_typ_in_aworklist A5 X5 (aworklist_empty) = (aworklist_empty)"
| "subst_typ_in_aworklist A5 X5 ((aworklist_cons_var G X ab)) = (aworklist_cons_var (subst_typ_in_aworklist A5 X5 G) X (subst_typ_in_abind A5 X5 ab))"
| "subst_typ_in_aworklist A5 X5 ((aworklist_cons_work G w)) = (aworklist_cons_work (subst_typ_in_aworklist A5 X5 G) (subst_typ_in_work A5 X5 w))"

fun awl_to_aenv :: "aworklist \<Rightarrow> aenv" where
  "awl_to_aenv (aworklist_empty) = ([])"
| "awl_to_aenv (aworklist_cons_work G' _) = (awl_to_aenv G')"
| "awl_to_aenv (aworklist_cons_var G' x b) = ((x,b) # (awl_to_aenv G'))"

inductive s_in :: "nat \<Rightarrow> utype \<Rightarrow> bool" where
  s_in__var: "s_in X (typ_var_f X)"
| s_in__arrow1: "lc_typ A2 \<Longrightarrow> s_in X A1 \<Longrightarrow> s_in X (typ_arrow A1 A2)"
| s_in__arrow2: "lc_typ A1 \<Longrightarrow> s_in X A2 \<Longrightarrow> s_in X (typ_arrow A1 A2)"
| s_in__all: "( \<forall>Y . Y \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f Y) ) ) \<Longrightarrow> s_in X (typ_all A)"
| s_in__union: "s_in X A1 \<Longrightarrow> s_in X A2 \<Longrightarrow> s_in X (typ_union A1 A2)"
| s_in__intersection: "s_in X A1 \<Longrightarrow> s_in X A2 \<Longrightarrow> s_in X (typ_intersection A1 A2)"

inductive d_wneq_all :: "denv \<Rightarrow> utype \<Rightarrow> bool" where
  d_wneq_all__unit: "d_wneq_all P typ_unit"
| d_wneq_all__top: "d_wneq_all P typ_top"
| d_wneq_all__tvar: "binds ( X ) ( dbind_tvar_empty ) ( P ) \<Longrightarrow> d_wneq_all P (typ_var_f X)"
| d_wneq_all__arrow: "lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> d_wneq_all P (typ_arrow A1 A2)"
| d_wneq_all__union1: "lc_typ A2 \<Longrightarrow> d_wneq_all P A1 \<Longrightarrow> d_wneq_all P (typ_union A1 A2)"
| d_wneq_all__union2: "lc_typ A1 \<Longrightarrow> d_wneq_all P A2 \<Longrightarrow> d_wneq_all P (typ_union A1 A2)"
| d_wneq_all__intersection2: "d_wneq_all P A1 \<Longrightarrow> d_wneq_all P A2 \<Longrightarrow> d_wneq_all P (typ_intersection A1 A2)"

inductive d_wf_typ :: "denv \<Rightarrow> utype \<Rightarrow> bool" where
  d_wf_typ__unit: "d_wf_typ P typ_unit"
| d_wf_typ__bot: "d_wf_typ P typ_bot"
| d_wf_typ__top: "d_wf_typ P typ_top"
| d_wf_typ__tvar: "binds ( X ) ( dbind_tvar_empty ) ( P ) \<Longrightarrow> d_wf_typ P (typ_var_f X)"
| d_wf_typ__stvar: "binds ( X ) ( dbind_stvar_empty ) ( P ) \<Longrightarrow> d_wf_typ P (typ_var_f X)"
| d_wf_typ__arrow: "d_wf_typ P A1 \<Longrightarrow> d_wf_typ P A2 \<Longrightarrow> d_wf_typ P (typ_arrow A1 A2)"
| d_wf_typ__all: "( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> d_wf_typ ( (X, dbind_tvar_empty) # P ) ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> d_wf_typ P (typ_all A)"
| d_wf_typ__union: "d_wf_typ P A1 \<Longrightarrow> d_wf_typ P A2 \<Longrightarrow> d_wf_typ P (typ_union A1 A2)"
| d_wf_typ__intersection: "d_wf_typ P A1 \<Longrightarrow> d_wf_typ P A2 \<Longrightarrow> d_wf_typ P (typ_intersection A1 A2)"

inductive d_wf_exp :: "denv \<Rightarrow> uexp \<Rightarrow> bool" where
  d_wf_exp__unit: "d_wf_exp P exp_unit"
| d_wf_exp__var: "binds ( x ) ( (dbind_typ A) ) ( P ) \<Longrightarrow> d_wf_exp P (exp_var_f x)"
| d_wf_exp__abs: "d_wf_typ P T \<Longrightarrow> ( \<forall>x . x \<notin> set L \<longrightarrow> d_wf_exp ( (x, (dbind_typ T)) # P ) ( open_exp_wrt_exp e (exp_var_f x) ) ) \<Longrightarrow> d_wf_exp P (exp_abs e)"
| d_wf_exp__app: "d_wf_exp P e1 \<Longrightarrow> d_wf_exp P e2 \<Longrightarrow> d_wf_exp P (exp_app e1 e2)"
| d_wf_exp__tabs: "( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> d_wf_exp ( (X, dbind_tvar_empty) # P ) (exp_anno ( open_exp_wrt_typ e (typ_var_f X) ) ( open_typ_wrt_typ A (typ_var_f X) ) ) ) \<Longrightarrow> d_wf_exp P (exp_tabs ( (exp_anno e A) ) )"
| d_wf_exp__tapp: "d_wf_typ P A \<Longrightarrow> d_wf_exp P e \<Longrightarrow> d_wf_exp P (exp_tapp e A)"
| d_wf_exp__anno: "d_wf_typ P A \<Longrightarrow> d_wf_exp P e \<Longrightarrow> d_wf_exp P (exp_anno e A)"

inductive d_wf_tenv :: "denv \<Rightarrow> bool" where
  d_wf_tenv__empty: "d_wf_tenv []"
| d_wf_tenv__tvar: "d_wf_tenv P \<Longrightarrow> ( X \<notin> env_dom ( P )) \<Longrightarrow> d_wf_tenv ( (X, dbind_tvar_empty) # P )"
| d_wf_tenv__typ: "d_wf_tenv P \<Longrightarrow> d_wf_typ P A \<Longrightarrow> ( x \<notin> env_dom ( P )) \<Longrightarrow> d_wf_tenv ( (x, (dbind_typ A)) # P )"

inductive d_wf_env :: "denv \<Rightarrow> bool" where
  d_wf_env__empty: "d_wf_tenv P \<Longrightarrow> d_wf_env P"
| d_wf_env__stvar: "d_wf_env P \<Longrightarrow> ( X \<notin> env_dom ( P )) \<Longrightarrow> d_wf_env ( (X, dbind_stvar_empty) # P )"

inductive d_mono_typ :: "denv \<Rightarrow> utype \<Rightarrow> bool" where
  d_mono_typ__unit: "d_mono_typ P typ_unit"
| d_mono_typ__tvar: "binds ( X ) ( dbind_tvar_empty ) ( P ) \<Longrightarrow> d_mono_typ P (typ_var_f X)"
| d_mono_typ__arrow: "d_mono_typ P A1 \<Longrightarrow> d_mono_typ P A2 \<Longrightarrow> d_mono_typ P (typ_arrow A1 A2)"

inductive a_wneq_all :: "aenv \<Rightarrow> utype \<Rightarrow> bool" where
  a_wneq_all__unit: "a_wneq_all D typ_unit"
| a_wneq_all__top: "a_wneq_all D typ_top"
| a_wneq_all__tvar: "binds ( X ) ( abind_tvar_empty ) ( D ) \<Longrightarrow> a_wneq_all D (typ_var_f X)"
| a_wneq_all__etvar: "binds ( X ) ( abind_etvar_empty ) ( D ) \<Longrightarrow> a_wneq_all D (typ_var_f X)"
| a_wneq_all__arrow: "lc_typ A1 \<Longrightarrow> lc_typ A2 \<Longrightarrow> a_wneq_all D (typ_arrow A1 A2)"
| a_wneq_all__union1: "lc_typ A2 \<Longrightarrow> a_wneq_all D A1 \<Longrightarrow> a_wneq_all D (typ_union A1 A2)"
| a_wneq_all__union2: "lc_typ A1 \<Longrightarrow> a_wneq_all D A2 \<Longrightarrow> a_wneq_all D (typ_union A1 A2)"
| a_wneq_all__intersection2: "a_wneq_all D A1 \<Longrightarrow> a_wneq_all D A2 \<Longrightarrow> a_wneq_all D (typ_intersection A1 A2)"

inductive a_wf_typ :: "aenv \<Rightarrow> utype \<Rightarrow> bool" where
  a_wf_typ__unit: "a_wf_typ D typ_unit"
| a_wf_typ__bot: "a_wf_typ D typ_bot"
| a_wf_typ__top: "a_wf_typ D typ_top"
| a_wf_typ__tvar: "binds ( X ) ( abind_tvar_empty ) ( D ) \<Longrightarrow> a_wf_typ D (typ_var_f X)"
| a_wf_typ__stvar: "binds ( X ) ( abind_stvar_empty ) ( D ) \<Longrightarrow> a_wf_typ D (typ_var_f X)"
| a_wf_typ__etvar: "binds ( X ) ( abind_etvar_empty ) ( D ) \<Longrightarrow> a_wf_typ D (typ_var_f X)"
| a_wf_typ__arrow: "a_wf_typ D A1 \<Longrightarrow> a_wf_typ D A2 \<Longrightarrow> a_wf_typ D (typ_arrow A1 A2)"
| a_wf_typ__all: "( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> a_wf_typ ( (X, abind_tvar_empty) # D ) ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> a_wf_typ D (typ_all A)"
| a_wf_typ__union: "a_wf_typ D A1 \<Longrightarrow> a_wf_typ D A2 \<Longrightarrow> a_wf_typ D (typ_union A1 A2)"
| a_wf_typ__intersection: "a_wf_typ D A1 \<Longrightarrow> a_wf_typ D A2 \<Longrightarrow> a_wf_typ D (typ_intersection A1 A2)"

inductive a_mono_typ :: "aenv \<Rightarrow> utype \<Rightarrow> bool" where
  a_mono_typ__unit: "a_mono_typ D typ_unit"
| a_mono_typ__tvar: "binds ( X ) ( abind_tvar_empty ) ( D ) \<Longrightarrow> a_mono_typ D (typ_var_f X)"
| a_mono_typ__etvar: "binds ( X ) ( abind_etvar_empty ) ( D ) \<Longrightarrow> a_mono_typ D (typ_var_f X)"
| a_mono_typ__arrow: "a_mono_typ D A1 \<Longrightarrow> a_mono_typ D A2 \<Longrightarrow> a_mono_typ D (typ_arrow A1 A2)"

inductive a_wf_exp :: "aenv \<Rightarrow> uexp \<Rightarrow> bool" where
  a_wf_exp__unit: "a_wf_exp D exp_unit"
| a_wf_exp__var: "binds ( x ) ( (abind_var_typ A) ) ( D ) \<Longrightarrow> a_wf_exp D (exp_var_f x)"
| a_wf_exp__abs: "a_wf_typ D T \<Longrightarrow> ( \<forall>x . x \<notin> set L \<longrightarrow> a_wf_exp ( (x, (abind_var_typ T)) # D ) ( open_exp_wrt_exp e (exp_var_f x) ) ) \<Longrightarrow> a_wf_exp D (exp_abs e)"
| a_wf_exp__app: "a_wf_exp D e1 \<Longrightarrow> a_wf_exp D e2 \<Longrightarrow> a_wf_exp D (exp_app e1 e2)"
| a_wf_exp__tabs: "( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> a_wf_exp ( (X, abind_tvar_empty) # D ) (exp_anno ( open_exp_wrt_typ e (typ_var_f X) ) ( open_typ_wrt_typ A (typ_var_f X) ) ) ) \<Longrightarrow> a_wf_exp D (exp_tabs ( (exp_anno e A) ) )"
| a_wf_exp__tapp: "a_wf_typ D A \<Longrightarrow> a_wf_exp D e \<Longrightarrow> a_wf_exp D (exp_tapp e A)"
| a_wf_exp__anno: "a_wf_typ D A \<Longrightarrow> a_wf_exp D e \<Longrightarrow> a_wf_exp D (exp_anno e A)"

inductive apply_conts :: "conts \<Rightarrow> utype \<Rightarrow> work \<Rightarrow> bool" where
  apply_conts__infabs: "apply_conts (conts_infabs cs) A (work_infabs A cs)"
| apply_conts__inftapp: "apply_conts (conts_inftapp B cs) A (work_inftapp A B cs)"
| apply_conts__inftappunion: "apply_conts (conts_inftappunion A2 B cs) C1 (work_inftappunion C1 A2 B cs)"
| apply_conts__unioninftapp: "apply_conts (conts_unioninftapp A1 cs) A2 (work_unioninftapp A1 A2 cs)"
| apply_conts__sub: "apply_conts (conts_sub B) A (work_sub A B)"

inductive apply_contd :: "contd \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> work \<Rightarrow> bool" where
  apply_contd__infapp: "apply_contd (contd_infapp e c) A B (work_infapp A B e c)"
| apply_contd__infabsunion: "apply_contd (contd_infabsunion A2 c) B1 C1 (work_infabsunion B1 C1 A2 c)"
| apply_contd__unioninfabs: "apply_contd (contd_unioninfabs B1 C1 c) B2 C2 (work_unioninfabs B1 C1 B2 C2 c)"

inductive d_sub :: "denv \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> bool" where
  d_sub__top: "d_wf_env P \<Longrightarrow> d_wf_typ P A \<Longrightarrow> d_sub P A typ_top"
| d_sub__bot: "d_wf_env P \<Longrightarrow> d_wf_typ P B \<Longrightarrow> d_sub P typ_bot B"
| d_sub__unit: "d_wf_env P \<Longrightarrow> d_sub P typ_unit typ_unit"
| d_sub__tvar: "d_wf_env P \<Longrightarrow> d_wf_typ P (typ_var_f X) \<Longrightarrow> d_sub P (typ_var_f X) (typ_var_f X)"
| d_sub__arrow: "d_sub P B1 A1 \<Longrightarrow> d_sub P A2 B2 \<Longrightarrow> d_sub P (typ_arrow A1 A2) (typ_arrow B1 B2)"
| d_sub__all: "( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ B (typ_var_f X) ) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> d_sub ( (X, dbind_stvar_empty) # P ) ( open_typ_wrt_typ A (typ_var_f X) ) ( open_typ_wrt_typ B (typ_var_f X) ) ) \<Longrightarrow> d_sub P (typ_all A) (typ_all B)"
| d_sub__alll: "d_wneq_all P B \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> d_mono_typ P T \<Longrightarrow> d_sub P (open_typ_wrt_typ A T ) B \<Longrightarrow> d_sub P (typ_all A) B"
| d_sub__intersection1: "d_sub P A B1 \<Longrightarrow> d_sub P A B2 \<Longrightarrow> d_sub P A (typ_intersection B1 B2)"
| d_sub__intersection2: "d_sub P A1 B \<Longrightarrow> d_wf_typ P A2 \<Longrightarrow> d_sub P (typ_intersection A1 A2) B"
| d_sub__intersection3: "d_sub P A2 B \<Longrightarrow> d_wf_typ P A1 \<Longrightarrow> d_sub P (typ_intersection A1 A2) B"
| d_sub__union1: "d_sub P A B1 \<Longrightarrow> d_wf_typ P B2 \<Longrightarrow> d_sub P A (typ_union B1 B2)"
| d_sub__union2: "d_sub P A B2 \<Longrightarrow> d_wf_typ P B1 \<Longrightarrow> d_sub P A (typ_union B1 B2)"
| d_sub__union3: "d_sub P A1 B \<Longrightarrow> d_sub P A2 B \<Longrightarrow> d_sub P (typ_union A1 A2) B"

inductive d_inftapp :: "denv \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> bool" where
  d_inftapp__bot: "d_wf_tenv P \<Longrightarrow> d_wf_typ P B \<Longrightarrow> d_inftapp P typ_bot B typ_bot"
| d_inftapp__all: "d_wf_tenv P \<Longrightarrow> d_wf_typ P (typ_all A) \<Longrightarrow> d_wf_typ P B \<Longrightarrow> d_inftapp P (typ_all A) B (open_typ_wrt_typ A B )"
| d_inftapp__intersection1: "d_wf_typ P A2 \<Longrightarrow> d_inftapp P A1 B C \<Longrightarrow> d_inftapp P (typ_intersection A1 A2) B C"
| d_inftapp__intersection2: "d_wf_typ P A1 \<Longrightarrow> d_inftapp P A2 B C \<Longrightarrow> d_inftapp P (typ_intersection A1 A2) B C"
| d_inftapp__union: "d_inftapp P A1 B C1 \<Longrightarrow> d_inftapp P A2 B C2 \<Longrightarrow> d_inftapp P (typ_union A1 A2) B (typ_union C1 C2)"

inductive d_infabs :: "denv \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> bool" where
  d_infabs__bot: "d_wf_tenv P \<Longrightarrow> d_infabs P typ_bot typ_top typ_bot"
| d_infabs__arr: "d_wf_tenv P \<Longrightarrow> d_wf_typ P A \<Longrightarrow> d_wf_typ P B \<Longrightarrow> d_infabs P (typ_arrow A B) A B"
| d_infabs__all: "d_mono_typ P T \<Longrightarrow> d_wf_typ P (typ_all A) \<Longrightarrow> d_infabs P (open_typ_wrt_typ A T ) B C \<Longrightarrow> d_infabs P (typ_all A) B C"
| d_infabs__intersection1: "d_wf_typ P A2 \<Longrightarrow> d_infabs P A1 B C \<Longrightarrow> d_infabs P (typ_intersection A1 A2) B C"
| d_infabs__intersection2: "d_wf_typ P A1 \<Longrightarrow> d_infabs P A2 B C \<Longrightarrow> d_infabs P (typ_intersection A1 A2) B C"
| d_infabs__union: "d_infabs P A1 B1 C1 \<Longrightarrow> d_infabs P A2 B2 C2 \<Longrightarrow> d_infabs P (typ_union A1 A2) (typ_intersection B1 B2) (typ_union C1 C2)"

datatype typing_mode =
  typingmode__inf
| typingmode__chk

inductive d_chk_inf :: "denv \<Rightarrow> uexp \<Rightarrow> typing_mode \<Rightarrow> utype \<Rightarrow> bool" where
  d_chk_inf__inf_var: "d_wf_tenv P \<Longrightarrow> binds ( x ) ( (dbind_typ A) ) ( P ) \<Longrightarrow> d_chk_inf P (exp_var_f x) typingmode__inf A"
| d_chk_inf__inf_anno: "d_wf_typ P A \<Longrightarrow> d_chk_inf P e typingmode__chk A \<Longrightarrow> d_chk_inf P ( (exp_anno e A) ) typingmode__inf A"
| d_chk_inf__inf_unit: "d_wf_tenv P \<Longrightarrow> d_chk_inf P exp_unit typingmode__inf typ_unit"
| d_chk_inf__inf_app: "d_chk_inf P e1 typingmode__inf A \<Longrightarrow> d_infabs P A B C \<Longrightarrow> d_chk_inf P e2 typingmode__chk B \<Longrightarrow> d_chk_inf P ( (exp_app e1 e2) ) typingmode__inf C"
| d_chk_inf__inf_abs_mono: "d_mono_typ P (typ_arrow A B) \<Longrightarrow> ( \<forall>x . x \<notin> set L \<longrightarrow> d_chk_inf ( (x, (dbind_typ A)) # P ) ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk B ) \<Longrightarrow> d_chk_inf P (exp_abs e) typingmode__inf (typ_arrow A B)"
| d_chk_inf__inf_tabs: "( \<forall>X. X \<notin> set L \<longrightarrow> s_in X (open_typ_wrt_typ A (typ_var_f X)) ) \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> d_chk_inf ( (X, dbind_tvar_empty) # P ) ( open_exp_wrt_typ e (typ_var_f X) ) typingmode__chk ( open_typ_wrt_typ A (typ_var_f X) ) ) \<Longrightarrow> d_chk_inf P (exp_tabs (exp_anno e A)) typingmode__inf (typ_all A)"
| d_chk_inf__inf_tapp: "d_wf_typ P B \<Longrightarrow> d_chk_inf P e1 typingmode__inf A \<Longrightarrow> d_inftapp P A B C \<Longrightarrow> d_chk_inf P (exp_tapp e1 B) typingmode__inf C"
| d_chk_inf__chk_abstop: "( \<forall>x . x \<notin> set L \<longrightarrow> d_chk_inf ( (x, (dbind_typ typ_bot)) # P ) ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk typ_top ) \<Longrightarrow> d_chk_inf P (exp_abs e) typingmode__chk typ_top"
| d_chk_inf__chk_abs: "d_wf_typ P A1 \<Longrightarrow> ( \<forall>x . x \<notin> set L \<longrightarrow> d_chk_inf ( (x, (dbind_typ A1)) # P ) ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk A2 ) \<Longrightarrow> d_chk_inf P (exp_abs e) typingmode__chk (typ_arrow A1 A2)"
| d_chk_inf__chk_sub: "d_chk_inf P e typingmode__inf B \<Longrightarrow> d_sub P B A \<Longrightarrow> d_chk_inf P e typingmode__chk A"
| d_chk_inf__chk_inter: "d_chk_inf P e typingmode__chk A1 \<Longrightarrow> d_chk_inf P e typingmode__chk A2 \<Longrightarrow> d_chk_inf P e typingmode__chk (typ_intersection A1 A2)"
| d_chk_inf__chk_union1: "d_chk_inf P e typingmode__chk A1 \<Longrightarrow> d_wf_typ P A2 \<Longrightarrow> d_chk_inf P e typingmode__chk (typ_union A1 A2)"
| d_chk_inf__chk_union2: "d_chk_inf P e typingmode__chk A2 \<Longrightarrow> d_wf_typ P A1 \<Longrightarrow> d_chk_inf P e typingmode__chk (typ_union A1 A2)"

fun awl_app :: "aworklist \<Rightarrow> aworklist \<Rightarrow> aworklist" where
  "awl_app (aworklist_empty) G2 = (G2)"
| "awl_app (aworklist_cons_var G1' X b) G2 = (aworklist_cons_var (awl_app G1' G2) X b)"
| "awl_app (aworklist_cons_work G1' w) G2 = (aworklist_cons_work (awl_app G1' G2) w)"

inductive aworklist_subst :: "aworklist \<Rightarrow> nat \<Rightarrow> utype \<Rightarrow> aworklist \<Rightarrow> aworklist \<Rightarrow> bool" where
  a_ws__stop: "aworklist_subst (aworklist_cons_var G X (abind_etvar_empty)) X A G aworklist_empty"
| a_ws__var_stay: "aworklist_subst G X A G1 G2 \<Longrightarrow> aworklist_subst (aworklist_cons_var G Y (abind_var_typ B)) X A G1 (aworklist_cons_var G2 Y (abind_var_typ B))"
| a_ws__tvar_stay: "aworklist_subst G X A G1 G2 \<Longrightarrow> Y \<noteq> X \<Longrightarrow> Y \<notin> ftvar_in_typ A \<Longrightarrow> aworklist_subst (aworklist_cons_var G Y (abind_tvar_empty)) X A G1 (aworklist_cons_var G2 Y (abind_tvar_empty))"
| a_ws__stvar_stay: "aworklist_subst G X A G1 G2 \<Longrightarrow> Y \<noteq> X \<Longrightarrow> Y \<notin> ftvar_in_typ A \<Longrightarrow> aworklist_subst (aworklist_cons_var G Y (abind_stvar_empty)) X A G1 (aworklist_cons_var G2 Y (abind_stvar_empty))"
| a_ws__work_stay: "aworklist_subst G X A G1 G2 \<Longrightarrow> aworklist_subst (aworklist_cons_work G w) X A G1 (aworklist_cons_work G2 w)"
| a_ws__etvar_stay: "aworklist_subst G X A G1 G2 \<Longrightarrow> Y \<noteq> X \<Longrightarrow> Y \<notin> ftvar_in_typ A \<Longrightarrow> aworklist_subst (aworklist_cons_var G Y (abind_etvar_empty)) X A G1 (aworklist_cons_var G2 Y (abind_etvar_empty))"
| a_ws__etvar_move: "aworklist_subst (awl_app G2 (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty)) X A G1' G2' \<Longrightarrow> Y \<noteq> X \<Longrightarrow> Y \<in> ftvar_in_typ A \<Longrightarrow> aworklist_subst (aworklist_cons_var (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty)) Y (abind_etvar_empty)) X A G1' G2'"

inductive a_wl_red :: "aworklist \<Rightarrow> bool" where
  a_wl_red__empty: "a_wl_red aworklist_empty"
| a_wl_red__gc_var: "a_wl_red G \<Longrightarrow> a_wl_red (aworklist_cons_var G X b)"
| a_wl_red__sub_top: "a_wl_red G \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub B1 typ_top))"
| a_wl_red__sub_bot: "a_wl_red G \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub typ_bot A))"
| a_wl_red__sub_unit: "a_wl_red G \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub typ_unit typ_unit))"
| a_wl_red__sub_tvar: "a_wl_red G \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_var_f X) (typ_var_f X)))"
| a_wl_red__subarrow: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub B2 A2)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2)))"
| a_wl_red__sub_alll: "a_wneq_all (awl_to_aenv G) A1 \<Longrightarrow> ( \<forall>X . X \<notin> set L \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var G X abind_etvar_empty) (work_sub ( open_typ_wrt_typ B1 (typ_var_f X) ) A1)) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_all B1) A1))"
| a_wl_red__sub_all: "( \<forall>X . X \<notin> set L \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var G X abind_stvar_empty) (work_sub ( open_typ_wrt_typ B1 (typ_var_f X) ) ( open_typ_wrt_typ A1 (typ_var_f X) ) )) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_all B1) (typ_all A1)))"
| a_wl_red__sub_arrow1: "binds ( X ) ( abind_etvar_empty ) ( ( awl_to_aenv G ) ) \<Longrightarrow> ( a_mono_typ ( awl_to_aenv G ) ( (typ_arrow A1 A2) ) \<longrightarrow> False ) \<Longrightarrow> (\<forall>X1 X2 G1 G2. X1 \<notin> set L \<longrightarrow>  X2 \<notin> (set L \<union> {X1}) \<longrightarrow>  (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_var_f X) (typ_arrow A1 A2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2) \<longrightarrow> (a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1 ) ) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_var_f X) (typ_arrow A1 A2)))"
| a_wl_red__sub_arrow2: "binds ( X ) ( abind_etvar_empty ) ( ( awl_to_aenv G ) ) \<Longrightarrow> ( a_mono_typ ( awl_to_aenv G ) ( (typ_arrow A1 A2) ) \<longrightarrow> False ) \<Longrightarrow> (\<forall>X1 X2 G1 G2. X1 \<notin> set L \<longrightarrow>  X2 \<notin> (set L \<union> {X1}) \<longrightarrow>  (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_arrow A1 A2) (typ_var_f X))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2) \<longrightarrow> (a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1 ) ) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_arrow A1 A2) (typ_var_f X)))"
| a_wl_red__sub_etvarmono1: "binds ( X ) abind_etvar_empty ( ( awl_to_aenv G ) ) \<Longrightarrow> a_mono_typ ( awl_to_aenv G ) A \<Longrightarrow> X \<notin> ftvar_in_typ A \<Longrightarrow> (aworklist_subst G X A G1 G2) \<Longrightarrow> a_wl_red (awl_app (subst_typ_in_aworklist A X G2) G1 ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub A (typ_var_f X)))"
| a_wl_red__sub_etvarmono2: "binds ( X ) abind_etvar_empty ( ( awl_to_aenv G ) ) \<Longrightarrow> a_mono_typ ( awl_to_aenv G ) B \<Longrightarrow> X \<notin> ftvar_in_typ B \<Longrightarrow> (aworklist_subst G X B G1 G2) \<Longrightarrow> a_wl_red (awl_app (subst_typ_in_aworklist B X G2) G1 ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_var_f X) B))"
| a_wl_red__sub_intersection1: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub A1 B2)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub A1 (typ_intersection B1 B2)))"
| a_wl_red__sub_intersection2: "a_wl_red (aworklist_cons_work G (work_sub B1 A1)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_intersection B1 B2) A1))"
| a_wl_red__sub_intersection3: "a_wl_red (aworklist_cons_work G (work_sub B2 A1)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_intersection B1 B2) A1))"
| a_wl_red__sub_union1: "a_wl_red (aworklist_cons_work G (work_sub B1 A1)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub B1 (typ_union A1 A2)))"
| a_wl_red__sub_union2: "a_wl_red (aworklist_cons_work G (work_sub B1 A2)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub B1 (typ_union A1 A2)))"
| a_wl_red__sub_union3: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_sub B1 A1)) (work_sub B2 A1)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_sub (typ_union B1 B2) A1))"
| a_wl_red__chk_sub: "a_wl_red (aworklist_cons_work G (work_infer e (conts_sub A1))) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check e A1))"
| a_wl_red__chk_absarrow: "( \<forall>x . x \<notin> set L \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A1)) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) A2)) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check (exp_abs e) (typ_arrow A1 A2)))"
| a_wl_red__chk_absetvar: "binds ( X ) abind_etvar_empty ( ( awl_to_aenv G ) ) \<Longrightarrow> ( \<forall>x X1 X2 G1 G2. x \<notin> set L \<longrightarrow>  X1 \<notin> (set L \<union> ({x})) \<longrightarrow>  X2 \<notin> (set L \<union> {x} \<union> {X1}) \<longrightarrow>  (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) (typ_var_f X2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2) \<longrightarrow> a_wl_red ( (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1 ) ) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check (exp_abs e) (typ_var_f X)))"
| a_wl_red__chk_abstop: "( \<forall>x . x \<notin> set L \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ typ_bot)) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) typ_top)) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check (exp_abs e) typ_top))"
| a_wl_red__chk_inter: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_check e A1)) (work_check e A2)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check e (typ_intersection A1 A2)))"
| a_wl_red__chk_union1: "a_wl_red (aworklist_cons_work G (work_check e A1)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check e (typ_union A1 A2)))"
| a_wl_red__chk_union2: "a_wl_red (aworklist_cons_work G (work_check e A2)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_check e (typ_union A1 A2)))"
| a_wl_red__inf_var: "binds ( x ) ( (abind_var_typ A) ) ( ( awl_to_aenv G ) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_applys cs A)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer (exp_var_f x) cs))"
| a_wl_red__inf_anno: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_applys cs A)) (work_check e A)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer ( (exp_anno e A) ) cs))"
| a_wl_red__inf_tabs: "( \<forall>X . X \<notin> set L \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work G (work_applys cs ( (typ_all A) ) )) X abind_tvar_empty) (work_check ( open_exp_wrt_typ e (typ_var_f X) ) ( open_typ_wrt_typ A (typ_var_f X) ) )) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer (exp_tabs (exp_anno e A)) cs))"
| a_wl_red__inf_abs_mono: "(\<forall>x X1 X2. x \<notin> set L \<longrightarrow>  X1 \<notin> (set L \<union> {x}) \<longrightarrow>  X2 \<notin> (set L \<union> {x} \<union> {X1}) \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)) ) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) (typ_var_f X2))) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer (exp_abs e) cs))"
| a_wl_red__inf_unit: "a_wl_red (aworklist_cons_work G (work_applys cs typ_unit)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer exp_unit cs))"
| a_wl_red__inf_app: "a_wl_red (aworklist_cons_work G (work_infer e1 ( (conts_infabs ( (contd_infapp e2 cs) ) ) ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer ( (exp_app e1 e2) ) cs))"
| a_wl_red__infapp: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_applys cs B) ) (work_check e A)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infapp A B e cs))"
| a_wl_red__infabs_arr: "a_wl_red (aworklist_cons_work G (work_applyd cd A B)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs (typ_arrow A B) cd))"
| a_wl_red__infabs_bot: "a_wl_red (aworklist_cons_work G (work_infabs (typ_arrow typ_top typ_bot) cd)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs typ_bot cd))"
| a_wl_red__infabs_all: "(\<forall>X. X \<notin> set L \<longrightarrow> a_wl_red (aworklist_cons_work (aworklist_cons_var G X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs (typ_all A) cd))"
| a_wl_red__infabs_inter1: "a_wl_red (aworklist_cons_work G (work_infabs A1 cd)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs (typ_intersection A1 A2) cd))"
| a_wl_red__infabs_inter2: "a_wl_red (aworklist_cons_work G (work_infabs A2 cd)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs (typ_intersection A1 A2) cd))"
| a_wl_red__infabs_union: "a_wl_red (aworklist_cons_work G (work_infabs A1 ( (contd_infabsunion A2 cd) ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs (typ_union A1 A2) cd))"
| a_wl_red__infabsunion: "a_wl_red (aworklist_cons_work G (work_infabs A2 ( (contd_unioninfabs B1 C1 cd) ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabsunion B1 C1 A2 cd))"
| a_wl_red__unioninfabs: "a_wl_red (aworklist_cons_work G (work_applyd cd (typ_intersection B1 B2) ( (typ_union C1 C2) ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_unioninfabs B1 C1 B2 C2 cd))"
| a_wl_red__infabs_etvar: "binds ( X ) abind_etvar_empty ( ( awl_to_aenv G ) ) \<Longrightarrow> (\<forall>X1 X2 G1 G2. X1 \<notin> set L \<longrightarrow>  X2 \<notin> (set L \<union> {X1}) \<longrightarrow>  (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2) \<longrightarrow> a_wl_red ( (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1 ) ) ) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infabs (typ_var_f X) cd))"
| a_wl_red__inf_tapp: "a_wl_red (aworklist_cons_work G (work_infer e (conts_inftapp B cs))) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_infer (exp_tapp e B) cs))"
| a_wl_red__inftapp_all: "a_wl_red (aworklist_cons_work G (work_applys cs (open_typ_wrt_typ A B ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_inftapp (typ_all A) B cs))"
| a_wl_red__inftapp_bot: "a_wl_red (aworklist_cons_work G (work_applys cs typ_bot)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_inftapp typ_bot B cs))"
| a_wl_red__inftapp_inter1: "a_wl_red (aworklist_cons_work G (work_inftapp A1 B cs)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_inftapp (typ_intersection A1 A2) B cs))"
| a_wl_red__inftapp_inter2: "a_wl_red (aworklist_cons_work G (work_inftapp A2 B cs)) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_inftapp (typ_intersection A1 A2) B cs))"
| a_wl_red__inftapp_union: "a_wl_red (aworklist_cons_work G (work_inftapp A1 B ( (conts_inftappunion A2 B cs) ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_inftapp (typ_union A1 A2) B cs))"
| a_wl_red__inftappunion: "a_wl_red (aworklist_cons_work G (work_inftapp A2 B ( (conts_unioninftapp C1 cs) ) )) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_inftappunion C1 A2 B cs))"
| a_wl_red__unioninftapp: "a_wl_red (aworklist_cons_work G (work_applys cs (typ_union C1 C2))) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_unioninftapp C1 C2 cs))"
| a_wl_red__applys: "apply_conts cs A w \<Longrightarrow> a_wl_red (aworklist_cons_work G w) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_applys cs A))"
| a_wl_red__applyd: "apply_contd cd A B w \<Longrightarrow> a_wl_red (aworklist_cons_work G w) \<Longrightarrow> a_wl_red (aworklist_cons_work G (work_applyd cd A B))"

theorem a_wl_red_chk_soundness:
  "a_wf_exp [] e \<Longrightarrow> a_wf_typ [] A \<Longrightarrow>
   a_wl_red (aworklist_cons_work aworklist_empty (work_check e A)) \<Longrightarrow> d_chk_inf [] e typingmode__chk A"
  sorry
theorem a_wl_red_inf_soundness:
  "a_wf_exp [] e \<Longrightarrow> a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))) \<Longrightarrow>
   \<exists>A. d_chk_inf [] e typingmode__inf A"
  sorry
theorem a_wl_red_chk_completeness:
  "d_wf_exp [] e \<Longrightarrow> d_wf_typ [] A \<Longrightarrow> d_chk_inf [] e typingmode__chk A \<Longrightarrow>
   a_wl_red (aworklist_cons_work aworklist_empty (work_check e A))"
  sorry
theorem a_wl_red_inf_completeness:
  "d_wf_exp [] e \<Longrightarrow> d_chk_inf [] e typingmode__inf A \<Longrightarrow>
   a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top)))"
  sorry
end
