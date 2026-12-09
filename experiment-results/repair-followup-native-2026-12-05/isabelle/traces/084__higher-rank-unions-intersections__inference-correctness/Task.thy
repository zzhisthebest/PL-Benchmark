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

section \<open>Scopes and substitution\<close>

fun closed_type_at :: "nat \<Rightarrow> utype \<Rightarrow> bool" where
  "closed_type_at n (typ_var_b i) = (i < n)"
| "closed_type_at n (typ_arrow A B) = (closed_type_at n A \<and> closed_type_at n B)"
| "closed_type_at n (typ_all A) = closed_type_at (Suc n) A"
| "closed_type_at n (typ_union A B) = (closed_type_at n A \<and> closed_type_at n B)"
| "closed_type_at n (typ_intersection A B) = (closed_type_at n A \<and> closed_type_at n B)"
| "closed_type_at n _ = True"

fun strong_free :: "nat \<Rightarrow> utype \<Rightarrow> bool" where
  "strong_free X (typ_var_f i) = (X = i)"
| "strong_free X (typ_arrow A B) = (strong_free X A \<or> strong_free X B)"
| "strong_free X (typ_all A) = strong_free X A"
| "strong_free X (typ_union A B) = (strong_free X A \<and> strong_free X B)"
| "strong_free X (typ_intersection A B) = (strong_free X A \<and> strong_free X B)"
| "strong_free X _ = False"

fun strong_bound :: "nat \<Rightarrow> utype \<Rightarrow> bool" where
  "strong_bound k (typ_var_b i) = (k = i)"
| "strong_bound k (typ_arrow A B) = (strong_bound k A \<or> strong_bound k B)"
| "strong_bound k (typ_all A) = strong_bound (Suc k) A"
| "strong_bound k (typ_union A B) = (strong_bound k A \<and> strong_bound k B)"
| "strong_bound k (typ_intersection A B) = (strong_bound k A \<and> strong_bound k B)"
| "strong_bound k _ = False"

lemma open_var_size [simp]:
  "size (open_typ_wrt_typ_rec k (typ_var_f X) A) = size A"
  by (induction A arbitrary: k) auto

lemma ftvar_finite [simp]: "finite (ftvar_in_typ A)"
  by (induction A) simp_all

lemma finite_avoid:
  assumes "finite S"
  shows "\<exists>x::nat. x \<notin> S"
proof (rule ccontr)
  assume "\<not> (\<exists>x::nat. x \<notin> S)"
  then have "S = UNIV" by auto
  with assms show False by simp
qed

lemma finite_list_avoid:
  "finite S \<Longrightarrow> \<exists>x::nat. x \<notin> S \<and> x \<notin> set L"
  using finite_avoid[of "S \<union> set L"] by auto

lemma closed_type_at_mono:
  "closed_type_at n A \<Longrightarrow> n \<le> m \<Longrightarrow> closed_type_at m A"
  by (induction A arbitrary: n m) auto

lemma closed_type_at_open:
  "closed_type_at k B \<Longrightarrow>
   closed_type_at k (open_typ_wrt_typ_rec k B A) = closed_type_at (Suc k) A"
  by (induction A arbitrary: k) (auto dest: closed_type_at_mono[OF _ le_SucI[OF le_refl]])
  
lemma lc_typ_closed_type_at [simp]: "lc_typ A = closed_type_at 0 A"
proof (induction A rule: measure_induct_rule[of size])
  case (less A)
  then show ?case
    by (cases A) (auto simp: closed_type_at_open elim: lc_typ.cases intro: lc_typ.intros)
qed

lemma strong_free_open_other:
  "Y \<noteq> X \<Longrightarrow> strong_free X (open_typ_wrt_typ_rec k (typ_var_f Y) A) = strong_free X A"
  by (induction A arbitrary: k) auto

lemma strong_free_open_self:
  "X \<notin> ftvar_in_typ A \<Longrightarrow>
   strong_free X (open_typ_wrt_typ_rec k (typ_var_f X) A) = strong_bound k A"
  by (induction A arbitrary: k) auto

lemma s_in_characterization:
  "s_in X A = (closed_type_at 0 A \<and> strong_free X A)"
proof (induction A rule: measure_induct_rule[of size])
  case (less A)
  show ?case
  proof (cases A)
    case (typ_all B)
    show ?thesis
    proof
      assume "s_in X A"
      then obtain L where H: "\<forall>Y. Y \<notin> set L \<longrightarrow> s_in X (open_typ_wrt_typ B (typ_var_f Y))"
        unfolding typ_all by (cases rule: s_in.cases) auto
      obtain Y where "Y \<noteq> X" "Y \<notin> set L"
        using finite_list_avoid[of "{X}" L] by auto
      with H less[of "open_typ_wrt_typ B (typ_var_f Y)"] show "closed_type_at 0 A \<and> strong_free X A"
        by (simp add: typ_all closed_type_at_open strong_free_open_other)
    next
      assume "closed_type_at 0 A \<and> strong_free X A"
      then have "\<forall>Y. Y \<notin> set [X] \<longrightarrow> s_in X (open_typ_wrt_typ B (typ_var_f Y))"
        using less[of "open_typ_wrt_typ B (typ_var_f _)"]
        by (simp add: typ_all closed_type_at_open strong_free_open_other)
      then show "s_in X A" unfolding typ_all by (rule s_in__all)
    qed
  qed (use less in \<open>auto elim: s_in.cases intro: s_in.intros\<close>)
qed

fun scoped_type_at :: "nat \<Rightarrow> nat set \<Rightarrow> utype \<Rightarrow> bool" where
  "scoped_type_at n S (typ_var_b i) = (i < n)"
| "scoped_type_at n S (typ_var_f i) = (i \<in> S)"
| "scoped_type_at n S (typ_arrow A B) = (scoped_type_at n S A \<and> scoped_type_at n S B)"
| "scoped_type_at n S (typ_all A) = (strong_bound 0 A \<and> scoped_type_at (Suc n) S A)"
| "scoped_type_at n S (typ_union A B) = (scoped_type_at n S A \<and> scoped_type_at n S B)"
| "scoped_type_at n S (typ_intersection A B) = (scoped_type_at n S A \<and> scoped_type_at n S B)"
| "scoped_type_at n S _ = True"

lemma scoped_type_at_mono:
  "scoped_type_at n S A \<Longrightarrow> n \<le> m \<Longrightarrow> S \<subseteq> T \<Longrightarrow> scoped_type_at m T A"
  by (induction A arbitrary: n m) auto

lemma scoped_type_at_parts:
  "scoped_type_at n S A \<Longrightarrow> closed_type_at n A \<and> ftvar_in_typ A \<subseteq> S"
  by (induction A arbitrary: n) auto

lemma closed_type_above_bound:
  "closed_type_at n A \<Longrightarrow> n \<le> j \<Longrightarrow> \<not> strong_bound j A"
  by (induction A arbitrary: n j) auto

lemma strong_bound_open:
  "j < k \<Longrightarrow> closed_type_at j B \<Longrightarrow>
   strong_bound j (open_typ_wrt_typ_rec k B A) = strong_bound j A"
  by (induction A arbitrary: j k) (auto dest: closed_type_above_bound closed_type_at_mono[OF _ le_SucI[OF le_refl]])

lemma scoped_type_at_open:
  "scoped_type_at (Suc k) S A \<Longrightarrow> scoped_type_at 0 S B \<Longrightarrow>
   scoped_type_at k S (open_typ_wrt_typ_rec k B A)"
  by (induction A arbitrary: k) (auto simp: strong_bound_open dest: scoped_type_at_parts intro: scoped_type_at_mono)

lemma scoped_type_at_unopen:
  "scoped_type_at k (insert X S) (open_typ_wrt_typ_rec k (typ_var_f X) A) \<Longrightarrow>
   X \<notin> ftvar_in_typ A \<Longrightarrow> scoped_type_at (Suc k) S A"
  by (induction A arbitrary: k) (auto simp: strong_bound_open split: if_splits)

definition d_type_names :: "denv \<Rightarrow> nat set" where
  "d_type_names P = {X. (X, dbind_tvar_empty) \<in> set P \<or> (X, dbind_stvar_empty) \<in> set P}"

definition a_type_names :: "aenv \<Rightarrow> nat set" where
  "a_type_names D = {X. (X, abind_tvar_empty) \<in> set D \<or> (X, abind_stvar_empty) \<in> set D \<or> (X, abind_etvar_empty) \<in> set D}"

lemma d_type_names_simps [simp]:
  "d_type_names [] = {}"
  "d_type_names ((X,dbind_tvar_empty)#P) = insert X (d_type_names P)"
  "d_type_names ((X,dbind_stvar_empty)#P) = insert X (d_type_names P)"
  "d_type_names ((X,dbind_typ A)#P) = d_type_names P"
  by (auto simp: d_type_names_def)

lemma a_type_names_simps [simp]:
  "a_type_names [] = {}"
  "a_type_names ((X,abind_tvar_empty)#D) = insert X (a_type_names D)"
  "a_type_names ((X,abind_stvar_empty)#D) = insert X (a_type_names D)"
  "a_type_names ((X,abind_etvar_empty)#D) = insert X (a_type_names D)"
  "a_type_names ((X,abind_var_typ A)#D) = a_type_names D"
  by (auto simp: a_type_names_def)

lemma scoped_type_at_all:
  assumes "\<forall>X. X \<notin> set L \<longrightarrow> s_in X (open_typ_wrt_typ A (typ_var_f X))"
  assumes "\<forall>X. X \<notin> set L \<longrightarrow> scoped_type_at 0 (insert X S) (open_typ_wrt_typ A (typ_var_f X))"
  shows "scoped_type_at 0 S (typ_all A)"
proof -
  obtain X where "X \<notin> ftvar_in_typ A" "X \<notin> set L"
    using finite_list_avoid[of "ftvar_in_typ A" L] by auto
  with assms show ?thesis
    by (auto simp: s_in_characterization strong_free_open_self intro: scoped_type_at_unopen)
qed

lemma scoped_type_at_all_body:
  "scoped_type_at 0 S (typ_all A) \<Longrightarrow>
   scoped_type_at 0 (insert X S) (open_typ_wrt_typ A (typ_var_f X))"
  by (auto intro: scoped_type_at_open scoped_type_at_mono)

lemma scoped_type_at_all_strong:
  "scoped_type_at 0 S (typ_all A) \<Longrightarrow> X \<notin> ftvar_in_typ A \<Longrightarrow>
   s_in X (open_typ_wrt_typ A (typ_var_f X))"
  by (auto simp: s_in_characterization strong_free_open_self closed_type_at_open dest: scoped_type_at_parts)

lemma d_wf_typ_scoped:
  "d_wf_typ P A = scoped_type_at 0 (d_type_names P) A"
proof
  show "d_wf_typ P A \<Longrightarrow> scoped_type_at 0 (d_type_names P) A"
  proof (induction rule: d_wf_typ.induct)
    case (d_wf_typ__all L A P)
    show ?case
      apply (rule scoped_type_at_all[where L=L])
      using d_wf_typ__all by auto
  qed (auto simp: d_type_names_def)
  show "scoped_type_at 0 (d_type_names P) A \<Longrightarrow> d_wf_typ P A"
  proof (induction A arbitrary: P rule: measure_induct_rule[of size])
    case (less A)
    show ?case
    proof (cases A)
      case (typ_all B)
      obtain L where L: "set L = ftvar_in_typ B"
        using finite_list[OF ftvar_finite] by blast
      show ?thesis unfolding typ_all
      proof (rule d_wf_typ__all[where L=L])
        show "\<forall>X. X \<notin> set L \<longrightarrow> s_in X (open_typ_wrt_typ B (typ_var_f X))"
          using scoped_type_at_all_strong[OF less.prems[unfolded typ_all]] by (simp add: L)
        show "\<forall>X. X \<notin> set L \<longrightarrow>
          d_wf_typ ((X,dbind_tvar_empty)#P) (open_typ_wrt_typ B (typ_var_f X))"
        proof (intro allI impI)
          fix X assume "X \<notin> set L"
          show "d_wf_typ ((X,dbind_tvar_empty)#P) (open_typ_wrt_typ B (typ_var_f X))"
            by (rule less.IH) (simp_all add: typ_all scoped_type_at_all_body[OF less.prems[unfolded typ_all]])
        qed
      qed
    qed (use less in \<open>auto simp: d_type_names_def intro: d_wf_typ.intros\<close>)
  qed
qed

lemma a_wf_typ_scoped:
  "a_wf_typ D A = scoped_type_at 0 (a_type_names D) A"
proof
  show "a_wf_typ D A \<Longrightarrow> scoped_type_at 0 (a_type_names D) A"
  proof (induction rule: a_wf_typ.induct)
    case (a_wf_typ__all L A D)
    show ?case
      apply (rule scoped_type_at_all[where L=L])
      using a_wf_typ__all by auto
  qed (auto simp: a_type_names_def)
  show "scoped_type_at 0 (a_type_names D) A \<Longrightarrow> a_wf_typ D A"
  proof (induction A arbitrary: D rule: measure_induct_rule[of size])
    case (less A)
    show ?case
    proof (cases A)
      case (typ_all B)
      obtain L where L: "set L = ftvar_in_typ B"
        using finite_list[OF ftvar_finite] by blast
      show ?thesis unfolding typ_all
      proof (rule a_wf_typ__all[where L=L])
        show "\<forall>X. X \<notin> set L \<longrightarrow> s_in X (open_typ_wrt_typ B (typ_var_f X))"
          using scoped_type_at_all_strong[OF less.prems[unfolded typ_all]] by (simp add: L)
        show "\<forall>X. X \<notin> set L \<longrightarrow>
          a_wf_typ ((X,abind_tvar_empty)#D) (open_typ_wrt_typ B (typ_var_f X))"
        proof (intro allI impI)
          fix X assume "X \<notin> set L"
          show "a_wf_typ ((X,abind_tvar_empty)#D) (open_typ_wrt_typ B (typ_var_f X))"
            by (rule less.IH) (simp_all add: typ_all scoped_type_at_all_body[OF less.prems[unfolded typ_all]])
        qed
      qed
    qed (use less in \<open>auto simp: a_type_names_def intro: a_wf_typ.intros\<close>)
  qed
qed

fun free_term_names :: "uexp \<Rightarrow> nat set" where
  "free_term_names (exp_var_f x) = {x}"
| "free_term_names (exp_abs e) = free_term_names e"
| "free_term_names (exp_app e f) = free_term_names e \<union> free_term_names f"
| "free_term_names (exp_tabs e) = free_term_names e"
| "free_term_names (exp_tapp e A) = free_term_names e"
| "free_term_names (exp_anno e A) = free_term_names e"
| "free_term_names _ = {}"

fun free_type_names :: "uexp \<Rightarrow> nat set" where
  "free_type_names (exp_abs e) = free_type_names e"
| "free_type_names (exp_app e f) = free_type_names e \<union> free_type_names f"
| "free_type_names (exp_tabs e) = free_type_names e"
| "free_type_names (exp_tapp e A) = free_type_names e \<union> ftvar_in_typ A"
| "free_type_names (exp_anno e A) = free_type_names e \<union> ftvar_in_typ A"
| "free_type_names _ = {}"

lemma finite_exp_names [simp]: "finite (free_term_names e)" "finite (free_type_names e)"
  by (induction e) simp_all+

fun scoped_exp_at :: "nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> uexp \<Rightarrow> bool" where
  "scoped_exp_at m n S T (exp_unit) = True"
| "scoped_exp_at m n S T (exp_var_b i) = (i < n)"
| "scoped_exp_at m n S T (exp_var_f x) = (x \<in> T)"
| "scoped_exp_at m n S T (exp_abs e) = scoped_exp_at m (Suc n) S T e"
| "scoped_exp_at m n S T (exp_app e f) = (scoped_exp_at m n S T e \<and> scoped_exp_at m n S T f)"
| "scoped_exp_at m n S T (exp_tabs (exp_anno e A)) =
    (strong_bound 0 A \<and> scoped_type_at (Suc m) S A \<and> scoped_exp_at (Suc m) n S T e)"
| "scoped_exp_at m n S T (exp_tabs _) = False"
| "scoped_exp_at m n S T (exp_tapp e A) = (scoped_exp_at m n S T e \<and> scoped_type_at m S A)"
| "scoped_exp_at m n S T (exp_anno e A) = (scoped_exp_at m n S T e \<and> scoped_type_at m S A)"

lemma scoped_exp_at_mono:
  "scoped_exp_at m n S T e \<Longrightarrow> S \<subseteq> S' \<Longrightarrow> T \<subseteq> T' \<Longrightarrow> scoped_exp_at m n S' T' e"
  by (induction m n S T e rule: scoped_exp_at.induct) (auto intro: scoped_type_at_mono)

lemma scoped_type_at_support [simp]:
  "scoped_type_at n S A \<Longrightarrow> ftvar_in_typ A \<subseteq> S"
  by (rule scoped_type_at_parts[THEN conjunct2])

lemma scoped_exp_at_support:
  "scoped_exp_at m n S T e \<Longrightarrow> free_type_names e \<subseteq> S \<and> free_term_names e \<subseteq> T"
  by (induction m n S T e rule: scoped_exp_at.induct) (auto dest: scoped_type_at_support)

lemma scoped_exp_drop_term:
  "x \<notin> free_term_names e \<Longrightarrow>
   scoped_exp_at m n S (insert x T) e = scoped_exp_at m n S T e"
  by (induction m n S T e rule: scoped_exp_at.induct) auto

lemma scoped_exp_open_exp:
  "scoped_exp_at m n S (insert x T) (open_exp_wrt_exp_rec n (exp_var_f x) e) =
   scoped_exp_at m (Suc n) S (insert x T) e"
  by (induction m "Suc n" S T e arbitrary: n rule: scoped_exp_at.induct) auto

lemma scoped_exp_open_typ:
  "scoped_exp_at (Suc m) n S T e \<Longrightarrow> scoped_type_at 0 S B \<Longrightarrow>
   scoped_exp_at m n S T (open_exp_wrt_typ_rec m B e)"
  by (induction "Suc m" n S T e arbitrary: m rule: scoped_exp_at.induct)
     (auto simp: strong_bound_open intro: scoped_type_at_open dest: scoped_type_at_parts)

lemma scoped_exp_unopen_typ:
  "scoped_exp_at m n (insert X S) T (open_exp_wrt_typ_rec m (typ_var_f X) e) \<Longrightarrow>
   X \<notin> free_type_names e \<Longrightarrow> scoped_exp_at (Suc m) n S T e"
  by (induction "Suc m" n S T e arbitrary: m rule: scoped_exp_at.induct)
     (auto simp: strong_bound_open intro: scoped_type_at_unopen)

definition d_term_names :: "denv \<Rightarrow> nat set" where
  "d_term_names P = {x. \<exists>A. (x, dbind_typ A) \<in> set P}"

definition a_term_names :: "aenv \<Rightarrow> nat set" where
  "a_term_names D = {x. \<exists>A. (x, abind_var_typ A) \<in> set D}"

lemma d_term_names_simps [simp]:
  "d_term_names [] = {}"
  "d_term_names ((X,dbind_tvar_empty)#P) = d_term_names P"
  "d_term_names ((X,dbind_stvar_empty)#P) = d_term_names P"
  "d_term_names ((X,dbind_typ A)#P) = insert X (d_term_names P)"
  by (auto simp: d_term_names_def)

lemma a_term_names_simps [simp]:
  "a_term_names [] = {}"
  "a_term_names ((X,abind_tvar_empty)#D) = a_term_names D"
  "a_term_names ((X,abind_stvar_empty)#D) = a_term_names D"
  "a_term_names ((X,abind_etvar_empty)#D) = a_term_names D"
  "a_term_names ((X,abind_var_typ A)#D) = insert X (a_term_names D)"
  by (auto simp: a_term_names_def)

lemma exp_scope_abs:
  assumes H: "\<And>x. x \<notin> set L \<Longrightarrow> scoped_exp_at 0 0 S (insert x T) (open_exp_wrt_exp e (exp_var_f x))"
  shows "scoped_exp_at 0 0 S T (exp_abs e)"
proof -
  obtain x where "x \<notin> free_term_names e" "x \<notin> set L"
    using finite_list_avoid[of "free_term_names e" L] by auto
  with H[of x] show ?thesis by (simp add: scoped_exp_open_exp scoped_exp_drop_term)
qed

lemma exp_scope_tabs:
  assumes H: "\<And>X. X \<notin> set L \<Longrightarrow> s_in X (open_typ_wrt_typ A (typ_var_f X))"
  assumes E: "\<And>X. X \<notin> set L \<Longrightarrow> scoped_exp_at 0 0 (insert X S) T
                 (exp_anno (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))"
  shows "scoped_exp_at 0 0 S T (exp_tabs (exp_anno e A))"
proof -
  obtain X where "X \<notin> free_type_names e \<union> ftvar_in_typ A" "X \<notin> set L"
    using finite_list_avoid[of "free_type_names e \<union> ftvar_in_typ A" L] by auto
  with H[of X] E[of X] show ?thesis
    by (auto simp: s_in_characterization strong_free_open_self intro: scoped_exp_unopen_typ scoped_type_at_unopen)
qed

lemma d_wf_exp_scoped:
  "d_wf_exp P e \<Longrightarrow> scoped_exp_at 0 0 (d_type_names P) (d_term_names P) e"
proof (induction rule: d_wf_exp.induct)
  case (d_wf_exp__abs P T L e)
  then show ?case by (intro exp_scope_abs[where L=L]) auto
next
  case (d_wf_exp__tabs L A P e)
  show ?case
    apply (rule exp_scope_tabs[where L=L])
    using d_wf_exp__tabs by auto
qed (auto simp: d_wf_typ_scoped d_term_names_def)

lemma a_wf_exp_scoped:
  "a_wf_exp D e \<Longrightarrow> scoped_exp_at 0 0 (a_type_names D) (a_term_names D) e"
proof (induction rule: a_wf_exp.induct)
  case (a_wf_exp__abs D T L e)
  then show ?case by (intro exp_scope_abs[where L=L]) auto
next
  case (a_wf_exp__tabs L A D e)
  show ?case
    apply (rule exp_scope_tabs[where L=L])
    using a_wf_exp__tabs by auto
qed (auto simp: a_wf_typ_scoped a_term_names_def)

fun inst_type :: "(nat \<Rightarrow> utype) \<Rightarrow> utype \<Rightarrow> utype" where
  "inst_type f typ_unit = typ_unit"
| "inst_type f typ_top = typ_top"
| "inst_type f typ_bot = typ_bot"
| "inst_type f (typ_var_b a) = typ_var_b a"
| "inst_type f (typ_var_f a) = f a"
| "inst_type f (typ_arrow a b) = typ_arrow (inst_type f a) (inst_type f b)"
| "inst_type f (typ_all a) = typ_all (inst_type f a)"
| "inst_type f (typ_union a b) = typ_union (inst_type f a) (inst_type f b)"
| "inst_type f (typ_intersection a b) = typ_intersection (inst_type f a) (inst_type f b)"

fun inst_exp :: "(nat \<Rightarrow> utype) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> uexp \<Rightarrow> uexp" where
  "inst_exp f g exp_unit = exp_unit"
| "inst_exp f g (exp_var_b a) = exp_var_b a"
| "inst_exp f g (exp_var_f a) = exp_var_f (g a)"
| "inst_exp f g (exp_abs a) = exp_abs (inst_exp f g a)"
| "inst_exp f g (exp_app a b) = exp_app (inst_exp f g a) (inst_exp f g b)"
| "inst_exp f g (exp_tabs a) = exp_tabs (inst_exp f g a)"
| "inst_exp f g (exp_tapp a b) = exp_tapp (inst_exp f g a) (inst_type f b)"
| "inst_exp f g (exp_anno a b) = exp_anno (inst_exp f g a) (inst_type f b)"

fun inst_conts :: "(nat \<Rightarrow> utype) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> conts \<Rightarrow> conts" and inst_contd :: "(nat \<Rightarrow> utype) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> contd \<Rightarrow> contd" where
  "inst_conts f g (conts_infabs a) = conts_infabs (inst_contd f g a)"
| "inst_conts f g (conts_inftapp a b) = conts_inftapp (inst_type f a) (inst_conts f g b)"
| "inst_conts f g (conts_inftappunion a b c) = conts_inftappunion (inst_type f a) (inst_type f b) (inst_conts f g c)"
| "inst_conts f g (conts_unioninftapp a b) = conts_unioninftapp (inst_type f a) (inst_conts f g b)"
| "inst_conts f g (conts_sub a) = conts_sub (inst_type f a)"
| "inst_contd f g (contd_infabsunion a b) = contd_infabsunion (inst_type f a) (inst_contd f g b)"
| "inst_contd f g (contd_infapp a b) = contd_infapp (inst_exp f g a) (inst_conts f g b)"
| "inst_contd f g (contd_unioninfabs a b c) = contd_unioninfabs (inst_type f a) (inst_type f b) (inst_contd f g c)"

fun inst_work :: "(nat \<Rightarrow> utype) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> work \<Rightarrow> work" where
  "inst_work f g (work_infer a b) = work_infer (inst_exp f g a) (inst_conts f g b)"
| "inst_work f g (work_check a b) = work_check (inst_exp f g a) (inst_type f b)"
| "inst_work f g (work_infabs a b) = work_infabs (inst_type f a) (inst_contd f g b)"
| "inst_work f g (work_infabsunion a b c d) = work_infabsunion (inst_type f a) (inst_type f b) (inst_type f c) (inst_contd f g d)"
| "inst_work f g (work_infapp a b c d) = work_infapp (inst_type f a) (inst_type f b) (inst_exp f g c) (inst_conts f g d)"
| "inst_work f g (work_inftapp a b c) = work_inftapp (inst_type f a) (inst_type f b) (inst_conts f g c)"
| "inst_work f g (work_sub a b) = work_sub (inst_type f a) (inst_type f b)"
| "inst_work f g (work_inftappunion a b c d) = work_inftappunion (inst_type f a) (inst_type f b) (inst_type f c) (inst_conts f g d)"
| "inst_work f g (work_unioninftapp a b c) = work_unioninftapp (inst_type f a) (inst_type f b) (inst_conts f g c)"
| "inst_work f g (work_unioninfabs a b c d e) = work_unioninfabs (inst_type f a) (inst_type f b) (inst_type f c) (inst_type f d) (inst_contd f g e)"
| "inst_work f g (work_applys a b) = work_applys (inst_conts f g a) (inst_type f b)"
| "inst_work f g (work_applyd a b c) = work_applyd (inst_contd f g a) (inst_type f b) (inst_type f c)"

fun scoped_conts :: "nat set \<Rightarrow> nat set \<Rightarrow> conts \<Rightarrow> bool" and scoped_contd :: "nat set \<Rightarrow> nat set \<Rightarrow> contd \<Rightarrow> bool" where
  "scoped_conts S T (conts_infabs a) = (scoped_contd S T a)"
| "scoped_conts S T (conts_inftapp a b) = (scoped_type_at 0 S a \<and> scoped_conts S T b)"
| "scoped_conts S T (conts_inftappunion a b c) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_conts S T c)"
| "scoped_conts S T (conts_unioninftapp a b) = (scoped_type_at 0 S a \<and> scoped_conts S T b)"
| "scoped_conts S T (conts_sub a) = (scoped_type_at 0 S a)"
| "scoped_contd S T (contd_infabsunion a b) = (scoped_type_at 0 S a \<and> scoped_contd S T b)"
| "scoped_contd S T (contd_infapp a b) = (scoped_exp_at 0 0 S T a \<and> scoped_conts S T b)"
| "scoped_contd S T (contd_unioninfabs a b c) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_contd S T c)"

fun scoped_work :: "nat set \<Rightarrow> nat set \<Rightarrow> work \<Rightarrow> bool" where
  "scoped_work S T (work_infer a b) = (scoped_exp_at 0 0 S T a \<and> scoped_conts S T b)"
| "scoped_work S T (work_check a b) = (scoped_exp_at 0 0 S T a \<and> scoped_type_at 0 S b)"
| "scoped_work S T (work_infabs a b) = (scoped_type_at 0 S a \<and> scoped_contd S T b)"
| "scoped_work S T (work_infabsunion a b c d) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_type_at 0 S c \<and> scoped_contd S T d)"
| "scoped_work S T (work_infapp a b c d) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_exp_at 0 0 S T c \<and> scoped_conts S T d)"
| "scoped_work S T (work_inftapp a b c) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_conts S T c)"
| "scoped_work S T (work_sub a b) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b)"
| "scoped_work S T (work_inftappunion a b c d) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_type_at 0 S c \<and> scoped_conts S T d)"
| "scoped_work S T (work_unioninftapp a b c) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_conts S T c)"
| "scoped_work S T (work_unioninfabs a b c d e) = (scoped_type_at 0 S a \<and> scoped_type_at 0 S b \<and> scoped_type_at 0 S c \<and> scoped_type_at 0 S d \<and> scoped_contd S T e)"
| "scoped_work S T (work_applys a b) = (scoped_conts S T a \<and> scoped_type_at 0 S b)"
| "scoped_work S T (work_applyd a b c) = (scoped_contd S T a \<and> scoped_type_at 0 S b \<and> scoped_type_at 0 S c)"

lemma inst_type_cong:
  "(\<And>X. X \<in> ftvar_in_typ A \<Longrightarrow> f X = h X) \<Longrightarrow> inst_type f A = inst_type h A"
  by (induction A) auto

lemma inst_exp_cong:
  "(\<And>X. X \<in> free_type_names e \<Longrightarrow> f X = h X) \<Longrightarrow>
   (\<And>x. x \<in> free_term_names e \<Longrightarrow> g x = j x) \<Longrightarrow> inst_exp f g e = inst_exp h j e"
  by (induction e) (auto intro: inst_type_cong)

lemma inst_type_id [simp]: "inst_type typ_var_f A = A"
  by (induction A) simp_all

lemma inst_exp_id [simp]: "inst_exp typ_var_f id e = e"
  by (induction e) simp_all

lemma inst_type_scoped_cong:
  "scoped_type_at n S A \<Longrightarrow> (\<And>X. X \<in> S \<Longrightarrow> f X = h X) \<Longrightarrow>
   inst_type f A = inst_type h A"
  using scoped_type_at_parts inst_type_cong by blast

lemma inst_exp_scoped_cong:
  "scoped_exp_at m n S T e \<Longrightarrow> (\<And>X. X \<in> S \<Longrightarrow> f X = h X) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x = j x) \<Longrightarrow> inst_exp f g e = inst_exp h j e"
  by (rule inst_exp_cong) (metis scoped_exp_at_support subsetD)+

lemma inst_cont_scoped_cong:
  "scoped_conts S T c \<Longrightarrow> (\<And>X. X \<in> S \<Longrightarrow> f X = h X) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x = j x) \<Longrightarrow> inst_conts f g c = inst_conts h j c"
  "scoped_contd S T d \<Longrightarrow> (\<And>X. X \<in> S \<Longrightarrow> f X = h X) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x = j x) \<Longrightarrow> inst_contd f g d = inst_contd h j d"
  by (induction c and d rule: conts.induct contd.induct)
     (auto intro: inst_type_scoped_cong inst_exp_scoped_cong)

lemma inst_work_scoped_cong:
  "scoped_work S T w \<Longrightarrow> (\<And>X. X \<in> S \<Longrightarrow> f X = h X) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x = j x) \<Longrightarrow> inst_work f g w = inst_work h j w"
  by (cases w) (auto intro: inst_type_scoped_cong inst_exp_scoped_cong inst_cont_scoped_cong)

lemma inst_type_open_stable:
  "closed_type_at k A \<Longrightarrow> open_typ_wrt_typ_rec k B A = A"
  by (induction A arbitrary: k) auto

lemma inst_type_open:
  "(\<And>X. closed_type_at 0 (f X)) \<Longrightarrow>
   inst_type f (open_typ_wrt_typ_rec k B A) = open_typ_wrt_typ_rec k (inst_type f B) (inst_type f A)"
  by (induction A arbitrary: k) (auto simp: inst_type_open_stable closed_type_at_mono[of 0, simplified])

lemma inst_exp_open_exp:
  "inst_exp f g (open_exp_wrt_exp_rec k e a) = open_exp_wrt_exp_rec k (inst_exp f g e) (inst_exp f g a)"
  by (induction a arbitrary: k) auto

lemma inst_exp_open_typ:
  "(\<And>X. closed_type_at 0 (f X)) \<Longrightarrow>
   inst_exp f g (open_exp_wrt_typ_rec k B e) = open_exp_wrt_typ_rec k (inst_type f B) (inst_exp f g e)"
  by (induction e arbitrary: k) (auto simp: inst_type_open)

lemma inst_type_subst [simp]:
  "inst_type f (subst_typ_in_typ A X B) = inst_type (f(X := inst_type f A)) B"
  by (induction B) auto

lemma inst_exp_subst [simp]:
  "inst_exp f g (subst_typ_in_exp A X e) = inst_exp (f(X := inst_type f A)) g e"
  by (induction e) (simp_all add: fun_upd_def)

lemma inst_cont_subst [simp]:
  "inst_conts f g (subst_typ_in_conts A X c) = inst_conts (f(X := inst_type f A)) g c"
  "inst_contd f g (subst_typ_in_contd A X d) = inst_contd (f(X := inst_type f A)) g d"
  by (induction c and d rule: conts.induct contd.induct) (simp_all add: fun_upd_def)

lemma inst_work_subst [simp]:
  "inst_work f g (subst_typ_in_work A X w) = inst_work (f(X := inst_type f A)) g w"
  by (cases w) simp_all

lemma closed_type_inst:
  "(\<And>X. closed_type_at 0 (f X)) \<Longrightarrow> closed_type_at k (inst_type f A) = closed_type_at k A"
  by (induction A arbitrary: k) (auto intro: closed_type_at_mono)

lemma strong_bound_inst:
  "(\<And>X. closed_type_at 0 (f X)) \<Longrightarrow> strong_bound j (inst_type f A) = strong_bound j A"
  by (induction A arbitrary: j) (auto dest: closed_type_above_bound)

lemma scoped_type_inst:
  "scoped_type_at n S A \<Longrightarrow>
   (\<And>X. X \<in> S \<Longrightarrow> scoped_type_at 0 S' (f X)) \<Longrightarrow>
   (\<And>X. closed_type_at 0 (f X)) \<Longrightarrow> scoped_type_at n S' (inst_type f A)"
  by (induction A arbitrary: n) (auto simp: strong_bound_inst intro: scoped_type_at_mono)

lemma scoped_exp_inst:
  "scoped_exp_at m n S T e \<Longrightarrow>
   (\<And>X. X \<in> S \<Longrightarrow> scoped_type_at 0 S' (f X)) \<Longrightarrow>
   (\<And>X. closed_type_at 0 (f X)) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x \<in> T') \<Longrightarrow> scoped_exp_at m n S' T' (inst_exp f g e)"
  by (induction m n S T e rule: scoped_exp_at.induct)
     (auto simp: strong_bound_inst intro: scoped_type_inst)

lemma scoped_cont_inst:
  "scoped_conts S T c \<Longrightarrow>
   (\<And>X. X \<in> S \<Longrightarrow> scoped_type_at 0 S' (f X)) \<Longrightarrow>
   (\<And>X. closed_type_at 0 (f X)) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x \<in> T') \<Longrightarrow> scoped_conts S' T' (inst_conts f g c)"
  "scoped_contd S T d \<Longrightarrow>
   (\<And>X. X \<in> S \<Longrightarrow> scoped_type_at 0 S' (f X)) \<Longrightarrow>
   (\<And>X. closed_type_at 0 (f X)) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x \<in> T') \<Longrightarrow> scoped_contd S' T' (inst_contd f g d)"
  by (induction c and d rule: conts.induct contd.induct)
     (auto intro: scoped_exp_inst scoped_type_inst)

lemma scoped_work_inst:
  "scoped_work S T w \<Longrightarrow>
   (\<And>X. X \<in> S \<Longrightarrow> scoped_type_at 0 S' (f X)) \<Longrightarrow>
   (\<And>X. closed_type_at 0 (f X)) \<Longrightarrow>
   (\<And>x. x \<in> T \<Longrightarrow> g x \<in> T') \<Longrightarrow> scoped_work S' T' (inst_work f g w)"
  by (cases w) (auto intro: scoped_cont_inst scoped_type_inst scoped_exp_inst)

lemma inst_type_single:
  "inst_type (typ_var_f(X := A)) B = subst_typ_in_typ A X B"
  by (induction B) simp_all

lemma inst_exp_single:
  "inst_exp (typ_var_f(X := A)) id e = subst_typ_in_exp A X e"
  by (induction e) (simp_all add: inst_type_single[unfolded fun_upd_def])

lemma inst_cont_single:
  "inst_conts (typ_var_f(X := A)) id c = subst_typ_in_conts A X c"
  "inst_contd (typ_var_f(X := A)) id d = subst_typ_in_contd A X d"
  by (induction c and d rule: conts.induct contd.induct) (simp_all add: fun_upd_def inst_type_single[unfolded fun_upd_def] inst_exp_single[unfolded fun_upd_def, unfolded id_def])

lemma inst_work_single:
  "inst_work (typ_var_f(X := A)) id w = subst_typ_in_work A X w"
  by (cases w) (simp_all add: fun_upd_def inst_type_single[unfolded fun_upd_def] inst_exp_single[unfolded fun_upd_def] inst_cont_single[unfolded fun_upd_def])

lemma scoped_type_rename:
  "scoped_type_at n S A \<Longrightarrow> scoped_type_at n (p ` S) (inst_type (typ_var_f \<circ> p) A)"
  by (rule scoped_type_inst) auto

lemma scoped_exp_rename:
  "scoped_exp_at m n S T e \<Longrightarrow> scoped_exp_at m n (p ` S) (p ` T) (inst_exp (typ_var_f \<circ> p) p e)"
  by (rule scoped_exp_inst) auto

lemma strong_free_rename:
  "inj p \<Longrightarrow> strong_free (p X) (inst_type (typ_var_f \<circ> p) A) = strong_free X A"
  by (induction A) (simp_all add: inj_eq)

lemma s_in_rename:
  "inj p \<Longrightarrow> s_in X A \<Longrightarrow> s_in (p X) (inst_type (typ_var_f \<circ> p) A)"
  by (simp add: s_in_characterization strong_free_rename closed_type_inst)

fun rename_dbind :: "(nat \<Rightarrow> nat) \<Rightarrow> dbind \<Rightarrow> dbind" where
  "rename_dbind p dbind_tvar_empty = dbind_tvar_empty"
| "rename_dbind p dbind_stvar_empty = dbind_stvar_empty"
| "rename_dbind p (dbind_typ A) = dbind_typ (inst_type (typ_var_f \<circ> p) A)"

abbreviation rename_denv where
  "rename_denv p P \<equiv> map (\<lambda>(x,b). (p x, rename_dbind p b)) P"

lemma rename_denv_names:
  "d_type_names (rename_denv p P) = p ` d_type_names P"
  "d_term_names (rename_denv p P) = p ` d_term_names P"
  "env_dom (rename_denv p P) = p ` env_dom P"
proof -
  have H: "d_type_names (rename_denv p P) = p ` d_type_names P \<and>
        d_term_names (rename_denv p P) = p ` d_term_names P \<and>
        env_dom (rename_denv p P) = p ` env_dom P"
  proof (induction P)
    case Nil
    show ?case by simp
  next
    case (Cons z P)
    obtain x b where z: "z = (x,b)" by (cases z)
    show ?case unfolding z
      using Cons.IH by (cases b) simp_all
  qed
  show "d_type_names (rename_denv p P) = p ` d_type_names P" by (rule H[THEN conjunct1])
  show "d_term_names (rename_denv p P) = p ` d_term_names P" by (rule H[THEN conjunct2, THEN conjunct1])
  show "env_dom (rename_denv p P) = p ` env_dom P" by (rule H[THEN conjunct2, THEN conjunct2])
qed

lemma rename_denv_fresh:
  assumes "inj p" "x \<notin> env_dom P"
  shows "p x \<notin> env_dom (rename_denv p P)"
  unfolding rename_denv_names using assms by (metis image_iff injD)

lemma rename_denv_binds:
  "(x,b) \<in> set P \<Longrightarrow> (p x, rename_dbind p b) \<in> set (rename_denv p P)"
  by (drule imageI[where f="\<lambda>(x,b). (p x, rename_dbind p b)"]) simp

lemma rename_denv_type_bind:
  "binds X dbind_tvar_empty P \<Longrightarrow> binds (p X) dbind_tvar_empty (rename_denv p P)"
  using rename_denv_binds[where b=dbind_tvar_empty] by fastforce

lemma d_wf_typ_rename:
  "d_wf_typ P A \<Longrightarrow> d_wf_typ (rename_denv p P) (inst_type (typ_var_f \<circ> p) A)"
  unfolding d_wf_typ_scoped rename_denv_names by (rule scoped_type_rename)

lemma d_wf_tenv_rename:
  "d_wf_tenv P \<Longrightarrow> inj p \<Longrightarrow> d_wf_tenv (rename_denv p P)"
proof (induction rule: d_wf_tenv.induct)
  case d_wf_tenv__empty
  show ?case by (simp add: d_wf_tenv.d_wf_tenv__empty)
next
  case (d_wf_tenv__tvar P X)
  have F: "p X \<notin> env_dom (rename_denv p P)"
    using d_wf_tenv__tvar.prems d_wf_tenv__tvar.hyps(2) by (rule rename_denv_fresh)
  have W: "d_wf_tenv (rename_denv p P)"
    using d_wf_tenv__tvar.IH d_wf_tenv__tvar.prems by blast
  show ?case using d_wf_tenv.d_wf_tenv__tvar[OF W F] by simp
next
  case (d_wf_tenv__typ P A x)
  have F: "p x \<notin> env_dom (rename_denv p P)"
    using d_wf_tenv__typ.prems d_wf_tenv__typ.hyps(3) by (rule rename_denv_fresh)
  have W: "d_wf_tenv (rename_denv p P)"
    using d_wf_tenv__typ.IH d_wf_tenv__typ.prems by blast
  show ?case using d_wf_tenv.d_wf_tenv__typ[OF W d_wf_typ_rename[OF d_wf_tenv__typ.hyps(2), of p] F] by simp
qed

lemma d_wf_env_rename:
  "d_wf_env P \<Longrightarrow> inj p \<Longrightarrow> d_wf_env (rename_denv p P)"
proof (induction rule: d_wf_env.induct)
  case d_wf_env__empty
  then show ?case by (blast intro: d_wf_env.d_wf_env__empty d_wf_tenv_rename)
next
  case (d_wf_env__stvar P X)
  have F: "p X \<notin> env_dom (rename_denv p P)"
    using d_wf_env__stvar.prems d_wf_env__stvar.hyps(2) by (rule rename_denv_fresh)
  have W: "d_wf_env (rename_denv p P)"
    using d_wf_env__stvar.IH d_wf_env__stvar.prems by blast
  show ?case using d_wf_env.d_wf_env__stvar[OF W F] by simp
qed

lemma d_wneq_all_rename:
  "d_wneq_all P A \<Longrightarrow> d_wneq_all (rename_denv p P) (inst_type (typ_var_f \<circ> p) A)"
  by (induction rule: d_wneq_all.induct)
     (auto intro: d_wneq_all.intros simp: closed_type_inst dest: rename_denv_type_bind)

lemma d_mono_typ_rename:
  "d_mono_typ P A \<Longrightarrow> d_mono_typ (rename_denv p P) (inst_type (typ_var_f \<circ> p) A)"
  by (induction rule: d_mono_typ.induct) (auto intro: d_mono_typ.intros dest: rename_denv_type_bind)

lemma rename_all_fresh:
  assumes "bij p" and "\<And>x. x \<notin> set L \<Longrightarrow> H (p x)"
  shows "\<forall>y. y \<notin> set (map p L) \<longrightarrow> H y"
  using assms by (metis bij_is_surj rev_image_eqI set_map surjD)

lemma inst_rename_open:
  "inst_type (typ_var_f \<circ> p) (open_typ_wrt_typ_rec k B A) =
   open_typ_wrt_typ_rec k (inst_type (typ_var_f \<circ> p) B) (inst_type (typ_var_f \<circ> p) A)"
  "inst_exp (typ_var_f \<circ> p) p (open_exp_wrt_typ_rec k B e) =
   open_exp_wrt_typ_rec k (inst_type (typ_var_f \<circ> p) B) (inst_exp (typ_var_f \<circ> p) p e)"
  "inst_exp (typ_var_f \<circ> p) p (open_exp_wrt_exp_rec k a e) =
   open_exp_wrt_exp_rec k (inst_exp (typ_var_f \<circ> p) p a) (inst_exp (typ_var_f \<circ> p) p e)"
  by (simp_all add: inst_type_open inst_exp_open_typ inst_exp_open_exp)

lemma s_in_open_rename:
  assumes P: "inj p" and S: "s_in x (open_typ_wrt_typ A (typ_var_f x))"
  shows "s_in (p x) (open_typ_wrt_typ (inst_type (typ_var_f \<circ> p) A) (typ_var_f (p x)))"
  using s_in_rename[OF P S] by (simp add: inst_rename_open)

lemma d_sub_rename:
  "d_sub P A B \<Longrightarrow> bij p \<Longrightarrow>
   d_sub (rename_denv p P) (inst_type (typ_var_f \<circ> p) A) (inst_type (typ_var_f \<circ> p) B)"
proof (induction rule: d_sub.induct)
  case (d_sub__all L A B P)
  let ?r = "typ_var_f \<circ> p"
  have SA: "\<forall>y. y \<notin> set (map p L) \<longrightarrow> s_in y (open_typ_wrt_typ (inst_type ?r A) (typ_var_f y))"
    apply (rule rename_all_fresh[OF d_sub__all.prems])
    using d_sub__all.hyps(1) d_sub__all.prems
    by (meson s_in_open_rename bij_is_inj)
  have SB: "\<forall>y. y \<notin> set (map p L) \<longrightarrow> s_in y (open_typ_wrt_typ (inst_type ?r B) (typ_var_f y))"
    apply (rule rename_all_fresh[OF d_sub__all.prems])
    using d_sub__all.hyps(2) d_sub__all.prems
    by (meson s_in_open_rename bij_is_inj)
  have SD: "\<forall>y. y \<notin> set (map p L) \<longrightarrow>
    d_sub ((y,dbind_stvar_empty)#rename_denv p P)
      (open_typ_wrt_typ (inst_type ?r A) (typ_var_f y)) (open_typ_wrt_typ (inst_type ?r B) (typ_var_f y))"
    apply (rule rename_all_fresh[OF d_sub__all.prems])
    using d_sub__all.IH d_sub__all.prems
    by (auto simp: inst_rename_open[unfolded comp_def] comp_def)
  show ?case using d_sub.d_sub__all[OF SA SB SD] by (simp add: comp_def)
next
  case (d_sub__alll P B L A T)
  let ?r = "typ_var_f \<circ> p"
  have S: "\<forall>y. y \<notin> set (map p L) \<longrightarrow> s_in y (open_typ_wrt_typ (inst_type ?r A) (typ_var_f y))"
    apply (rule rename_all_fresh[OF d_sub__alll.prems])
    using d_sub__alll.hyps(2) d_sub__alll.prems
    by (meson s_in_open_rename bij_is_inj)
  have D: "d_sub (rename_denv p P) (open_typ_wrt_typ (inst_type ?r A) (inst_type ?r T)) (inst_type ?r B)"
    using d_sub__alll.IH d_sub__alll.prems by (simp add: inst_rename_open[unfolded comp_def] comp_def)
  show ?case using d_sub.d_sub__alll[OF d_wneq_all_rename[OF d_sub__alll.hyps(1)] S
     d_mono_typ_rename[OF d_sub__alll.hyps(3)] D] by (simp add: comp_def)
next
  case (d_sub__tvar P X)
  have T: "d_wf_typ (rename_denv p P) (typ_var_f (p X))"
    using d_wf_typ_rename[OF d_sub__tvar.hyps(2), of p] by simp
  have "d_wf_env (rename_denv p P)"
    using d_sub__tvar by (auto intro: d_wf_env_rename dest: bij_is_inj)
  then show ?case using d_sub.d_sub__tvar[OF _ T] by simp
qed (auto intro: d_sub.d_sub__top d_sub.d_sub__bot d_sub.d_sub__unit d_sub.d_sub__tvar d_sub.d_sub__arrow
         d_sub.d_sub__intersection1 d_sub.d_sub__intersection2 d_sub.d_sub__intersection3
         d_sub.d_sub__union1 d_sub.d_sub__union2 d_sub.d_sub__union3
         d_wf_typ_rename d_wf_env_rename dest: bij_is_inj)

lemma d_wf_type_all_rename:
  "d_wf_typ P (typ_all A) \<Longrightarrow>
    d_wf_typ (rename_denv p P) (typ_all (inst_type (typ_var_f \<circ> p) A))"
  using d_wf_typ_rename[of P "typ_all A" p] by simp

lemma d_mono_arrow_rename:
  "d_mono_typ P (typ_arrow A B) \<Longrightarrow>
    d_mono_typ (rename_denv p P) (typ_arrow (inst_type (typ_var_f \<circ> p) A) (inst_type (typ_var_f \<circ> p) B))"
  using d_mono_typ_rename[of P "typ_arrow A B" p] by simp

lemma d_infabs_rename:
  "d_infabs P A B C \<Longrightarrow> bij p \<Longrightarrow>
   d_infabs (rename_denv p P) (inst_type (typ_var_f \<circ> p) A)
    (inst_type (typ_var_f \<circ> p) B) (inst_type (typ_var_f \<circ> p) C)"
  by (induction rule: d_infabs.induct)
     (auto intro: d_infabs.intros d_mono_typ_rename d_wf_typ_rename d_wf_tenv_rename d_wf_type_all_rename
           simp: inst_rename_open dest: bij_is_inj)

lemma d_inftapp_rename:
  "d_inftapp P A B C \<Longrightarrow> bij p \<Longrightarrow>
   d_inftapp (rename_denv p P) (inst_type (typ_var_f \<circ> p) A)
    (inst_type (typ_var_f \<circ> p) B) (inst_type (typ_var_f \<circ> p) C)"
  by (induction rule: d_inftapp.induct)
     (auto intro: d_inftapp.intros d_wf_typ_rename d_wf_tenv_rename d_wf_type_all_rename
           simp: inst_rename_open dest: bij_is_inj)

lemma d_chk_inf_rename:
  "d_chk_inf P e m A \<Longrightarrow> bij p \<Longrightarrow>
   d_chk_inf (rename_denv p P) (inst_exp (typ_var_f \<circ> p) p e) m (inst_type (typ_var_f \<circ> p) A)"
proof (induction rule: d_chk_inf.induct)
  case (d_chk_inf__inf_abs_mono P A B L e)
  let ?r = "typ_var_f \<circ> p"
  have M: "d_mono_typ (rename_denv p P) (typ_arrow (inst_type ?r A) (inst_type ?r B))"
    using d_chk_inf__inf_abs_mono.hyps(1) by (rule d_mono_arrow_rename)
  have H: "\<forall>y. y \<notin> set (map p L) \<longrightarrow>
   d_chk_inf ((y,dbind_typ (inst_type ?r A))#rename_denv p P)
     (open_exp_wrt_exp (inst_exp ?r p e) (exp_var_f y)) typingmode__chk (inst_type ?r B)"
  proof (rule rename_all_fresh[OF d_chk_inf__inf_abs_mono.prems])
    fix x assume "x \<notin> set L"
    with d_chk_inf__inf_abs_mono show
      "d_chk_inf ((p x,dbind_typ (inst_type ?r A))#rename_denv p P)
        (open_exp_wrt_exp (inst_exp ?r p e) (exp_var_f (p x))) typingmode__chk (inst_type ?r B)"
      by (auto simp: inst_exp_open_exp comp_def)
  qed
  show ?case using d_chk_inf.d_chk_inf__inf_abs_mono[OF M H] by (simp add: comp_def)
next
  case (d_chk_inf__inf_tabs L A P e)
  let ?r = "typ_var_f \<circ> p"
  have SA: "\<forall>y. y \<notin> set (map p L) \<longrightarrow>
      s_in y (open_typ_wrt_typ (inst_type ?r A) (typ_var_f y))"
    apply (rule rename_all_fresh[OF d_chk_inf__inf_tabs.prems])
    using d_chk_inf__inf_tabs.hyps(1) d_chk_inf__inf_tabs.prems
    by (meson s_in_open_rename bij_is_inj)
  have D: "\<forall>y. y \<notin> set (map p L) \<longrightarrow>
    d_chk_inf ((y,dbind_tvar_empty)#rename_denv p P)
     (open_exp_wrt_typ (inst_exp ?r p e) (typ_var_f y)) typingmode__chk
     (open_typ_wrt_typ (inst_type ?r A) (typ_var_f y))"
    apply (rule rename_all_fresh[OF d_chk_inf__inf_tabs.prems])
    using d_chk_inf__inf_tabs.IH d_chk_inf__inf_tabs.prems
    by (auto simp: inst_rename_open[unfolded comp_def] comp_def)
  show ?case using d_chk_inf.d_chk_inf__inf_tabs[OF SA D] by (simp add: comp_def)
next
  case (d_chk_inf__chk_abstop L P e)
  show ?case
    apply (simp, rule d_chk_inf.d_chk_inf__chk_abstop[where L="map p L"])
    using d_chk_inf__chk_abstop
    by (intro rename_all_fresh[OF d_chk_inf__chk_abstop.prems]) (auto simp: inst_rename_open[unfolded comp_def] comp_def)
next
  case (d_chk_inf__chk_abs P A1 L e A2)
  let ?r = "typ_var_f \<circ> p"
  have A: "d_wf_typ (rename_denv p P) (inst_type ?r A1)"
    using d_chk_inf__chk_abs.hyps(1) by (rule d_wf_typ_rename)
  have H: "\<forall>y. y \<notin> set (map p L) \<longrightarrow>
    d_chk_inf ((y,dbind_typ (inst_type ?r A1))#rename_denv p P)
     (open_exp_wrt_exp (inst_exp ?r p e) (exp_var_f y)) typingmode__chk (inst_type ?r A2)"
    apply (rule rename_all_fresh[OF d_chk_inf__chk_abs.prems])
    using d_chk_inf__chk_abs.IH d_chk_inf__chk_abs.prems
    by (auto simp: inst_rename_open[unfolded comp_def] comp_def)
  show ?case using d_chk_inf.d_chk_inf__chk_abs[OF A H] by (simp add: comp_def)
next
  case (d_chk_inf__inf_var P x A)
  have P: "d_wf_tenv (rename_denv p P)"
    using d_chk_inf__inf_var by (auto intro: d_wf_tenv_rename dest: bij_is_inj)
  have B: "binds (p x) (dbind_typ (inst_type (typ_var_f \<circ> p) A)) (rename_denv p P)"
    using rename_denv_binds[OF d_chk_inf__inf_var.hyps(2), of p] by simp
  show ?case using d_chk_inf.d_chk_inf__inf_var[OF P B] by (simp add: comp_def)
qed (auto intro: d_chk_inf.intros d_wf_typ_rename d_wf_tenv_rename d_sub_rename d_infabs_rename d_inftapp_rename
          dest: rename_denv_binds bij_is_inj)

fun mono_shape :: "utype \<Rightarrow> bool" where
  "mono_shape typ_unit = True"
| "mono_shape (typ_var_f X) = True"
| "mono_shape (typ_arrow A B) = (mono_shape A \<and> mono_shape B)"
| "mono_shape _ = False"

definition ordinary_names :: "aenv \<Rightarrow> nat set" where
  "ordinary_names D = {X. (X, abind_tvar_empty) \<in> set D}"

definition existential_names :: "aenv \<Rightarrow> nat set" where
  "existential_names D = {X. (X, abind_etvar_empty) \<in> set D}"

definition rigid_names :: "aenv \<Rightarrow> nat set" where
  "rigid_names D = {X. (X, abind_stvar_empty) \<in> set D}"

definition d_ordinary_names :: "denv \<Rightarrow> nat set" where
  "d_ordinary_names P = {X. (X, dbind_tvar_empty) \<in> set P}"

lemma d_mono_characterization:
  "d_mono_typ P A = (mono_shape A \<and> ftvar_in_typ A \<subseteq> d_ordinary_names P)"
  by (induction A) (auto intro: d_mono_typ.intros elim: d_mono_typ.cases simp: d_ordinary_names_def)

lemma a_mono_characterization:
  "a_mono_typ D A = (mono_shape A \<and> ftvar_in_typ A \<subseteq> ordinary_names D \<union> existential_names D)"
  by (induction A) (auto intro: a_mono_typ.intros elim: a_mono_typ.cases simp: ordinary_names_def existential_names_def)

lemma mono_scoped:
  "mono_shape A \<Longrightarrow> ftvar_in_typ A \<subseteq> S \<Longrightarrow> scoped_type_at 0 S A"
  by (induction A) auto

lemma mono_closed [simp]:
  "mono_shape A \<Longrightarrow> closed_type_at 0 A"
  by (induction A) auto

lemma mono_d_wf:
  "d_mono_typ P A \<Longrightarrow> d_wf_typ P A"
  by (induction rule: d_mono_typ.induct) (auto intro: d_wf_typ.intros)

lemma mono_inst:
  "mono_shape A \<Longrightarrow> (\<And>X. X \<in> ftvar_in_typ A \<Longrightarrow> mono_shape (f X)) \<Longrightarrow>
   mono_shape (inst_type f A)"
  by (induction A) auto

lemma inst_type_support:
  "ftvar_in_typ (inst_type f A) = (\<Union>X\<in>ftvar_in_typ A. ftvar_in_typ (f X))"
  by (induction A) auto

lemma mono_sub_reflect:
  assumes "d_sub P A B" "mono_shape A" "mono_shape B"
  shows "A = B"
  using assms by (induction rule: d_sub.induct) auto

lemma mono_sub_refl:
  "d_mono_typ P A \<Longrightarrow> d_wf_env P \<Longrightarrow> d_sub P A A"
  by (induction rule: d_mono_typ.induct) (auto intro: d_sub.intros d_wf_typ.intros)

section \<open>Declarative interpretation of worklists\<close>

text \<open>A valuation assigns each existential a monotype whose ordinary type
variables are available at its binding. Erasure applies the valuation and
removes existential bindings while preserving the order of pending work.\<close>

datatype decl_entry = decl_bind nat dbind | decl_work work

fun erase_worklist :: "(nat \<Rightarrow> utype) \<Rightarrow> aworklist \<Rightarrow> decl_entry list" where
  "erase_worklist f aworklist_empty = []"
| "erase_worklist f (aworklist_cons_var G X abind_tvar_empty) = decl_bind X dbind_tvar_empty # erase_worklist f G"
| "erase_worklist f (aworklist_cons_var G X abind_stvar_empty) = decl_bind X dbind_stvar_empty # erase_worklist f G"
| "erase_worklist f (aworklist_cons_var G X abind_etvar_empty) = erase_worklist f G"
| "erase_worklist f (aworklist_cons_var G x (abind_var_typ A)) =
    decl_bind x (dbind_typ (inst_type f A)) # erase_worklist f G"
| "erase_worklist f (aworklist_cons_work G w) = decl_work (inst_work f id w) # erase_worklist f G"

fun trace_env :: "decl_entry list \<Rightarrow> denv" where
  "trace_env [] = []"
| "trace_env (decl_bind x b # T) = (x,b) # trace_env T"
| "trace_env (decl_work w # T) = trace_env T"

abbreviation inst_env where "inst_env f G \<equiv> trace_env (erase_worklist f G)"
abbreviation tys where "tys G \<equiv> a_type_names (awl_to_aenv G)"
abbreviation tms where "tms G \<equiv> a_term_names (awl_to_aenv G)"
abbreviation wrigids where "wrigids G \<equiv> rigid_names (awl_to_aenv G)"
abbreviation wordinary where "wordinary G \<equiv> ordinary_names (awl_to_aenv G)"
abbreviation wexistentials where "wexistentials G \<equiv> existential_names (awl_to_aenv G)"
abbreviation wdom where "wdom G \<equiv> env_dom (awl_to_aenv G)"

lemma ordinary_names_simps [simp]:
  "ordinary_names [] = {}"
  "ordinary_names ((X,abind_tvar_empty)#D) = insert X (ordinary_names D)"
  "b \<noteq> abind_tvar_empty \<Longrightarrow> ordinary_names ((X,b)#D) = ordinary_names D"
  by (auto simp: ordinary_names_def)

lemma rigid_names_simps [simp]:
  "rigid_names [] = {}"
  "rigid_names ((X,abind_stvar_empty)#D) = insert X (rigid_names D)"
  "b \<noteq> abind_stvar_empty \<Longrightarrow> rigid_names ((X,b)#D) = rigid_names D"
  by (auto simp: rigid_names_def)

lemma existential_names_simps [simp]:
  "existential_names [] = {}"
  "existential_names ((X,abind_etvar_empty)#D) = insert X (existential_names D)"
  "b \<noteq> abind_etvar_empty \<Longrightarrow> existential_names ((X,b)#D) = existential_names D"
  by (auto simp: existential_names_def)

lemma d_ordinary_names_simps [simp]:
  "d_ordinary_names [] = {}"
  "d_ordinary_names ((X,dbind_tvar_empty)#D) = insert X (d_ordinary_names D)"
  "b \<noteq> dbind_tvar_empty \<Longrightarrow> d_ordinary_names ((X,b)#D) = d_ordinary_names D"
  by (auto simp: d_ordinary_names_def)

lemma inst_env_names [simp]:
  "d_ordinary_names (inst_env f G) = wordinary G"
  "d_type_names (inst_env f G) = wordinary G \<union> wrigids G"
  "d_term_names (inst_env f G) = tms G"
proof -
  have H: "d_ordinary_names (inst_env f G) = wordinary G \<and>
      d_type_names (inst_env f G) = wordinary G \<union> wrigids G \<and>
      d_term_names (inst_env f G) = tms G"
  proof (induction G)
    case (aworklist_cons_var G x b)
    then show ?case by (cases b) auto
  qed simp_all
  show "d_ordinary_names (inst_env f G) = wordinary G" by (rule H[THEN conjunct1])
  show "d_type_names (inst_env f G) = wordinary G \<union> wrigids G" by (rule H[THEN conjunct2, THEN conjunct1])
  show "d_term_names (inst_env f G) = tms G" by (rule H[THEN conjunct2, THEN conjunct2])
qed

lemma a_type_names_decomp: "tys G = wordinary G \<union> wrigids G \<union> wexistentials G"
  by (auto simp: a_type_names_def ordinary_names_def rigid_names_def existential_names_def)

lemma bound_name_in_dom:
  "(x,b) \<in> set D \<Longrightarrow> x \<in> env_dom D"
  by (drule imageI[where f=fst]) simp

lemma erase_var_cases:
  "erase_worklist f (aworklist_cons_var G x b) =
    (case b of abind_etvar_empty \<Rightarrow> erase_worklist f G
     | abind_tvar_empty \<Rightarrow> decl_bind x dbind_tvar_empty # erase_worklist f G
     | abind_stvar_empty \<Rightarrow> decl_bind x dbind_stvar_empty # erase_worklist f G
     | abind_var_typ A \<Rightarrow> decl_bind x (dbind_typ (inst_type f A)) # erase_worklist f G)"
  by (cases b) simp_all

lemma inst_env_var_cases [simp]:
  "inst_env f (aworklist_cons_var G x b) =
    (case b of abind_etvar_empty \<Rightarrow> inst_env f G
     | abind_tvar_empty \<Rightarrow> (x,dbind_tvar_empty) # inst_env f G
     | abind_stvar_empty \<Rightarrow> (x,dbind_stvar_empty) # inst_env f G
     | abind_var_typ A \<Rightarrow> (x,dbind_typ (inst_type f A)) # inst_env f G)"
  by (cases b) simp_all

lemma names_dom:
  "tys G \<subseteq> wdom G"
  "tms G \<subseteq> wdom G"
  by (auto simp: a_type_names_def a_term_names_def intro: bound_name_in_dom)

lemma inst_env_dom: "env_dom (inst_env f G) \<subseteq> wdom G"
  by (induction G) (auto simp: image_iff split: abind.splits)

lemma inst_env_bind:
  "(x, abind_var_typ A) \<in> set (awl_to_aenv G) \<Longrightarrow> (x, dbind_typ (inst_type f A)) \<in> set (inst_env f G)"
  by (induction G) (auto simp: image_iff split: abind.splits)

fun work_kind_ok :: "work \<Rightarrow> bool" where
  "work_kind_ok (work_sub A B) = True"
| "work_kind_ok _ = False"

fun wf_worklist :: "aworklist \<Rightarrow> bool" where
  "wf_worklist aworklist_empty = True"
| "wf_worklist (aworklist_cons_var G X b) =
    (wf_worklist G \<and> X \<notin> wdom G \<and>
       (case b of abind_var_typ A \<Rightarrow> wrigids G = {} \<and> scoped_type_at 0 (tys G) A
        | abind_tvar_empty \<Rightarrow> wrigids G = {}
        | _ \<Rightarrow> True))"
| "wf_worklist (aworklist_cons_work G w) =
    (wf_worklist G \<and> scoped_work (tys G) (tms G) w \<and> (wrigids G = {} \<or> work_kind_ok w))"

fun valuation_at :: "(nat \<Rightarrow> utype) \<Rightarrow> aworklist \<Rightarrow> bool" where
  "valuation_at f aworklist_empty = True"
| "valuation_at f (aworklist_cons_work G w) = valuation_at f G"
| "valuation_at f (aworklist_cons_var G X b) =
    (valuation_at f G \<and> (if b = abind_etvar_empty
        then mono_shape (f X) \<and> ftvar_in_typ (f X) \<subseteq> wordinary G else f X = typ_var_f X))"

abbreviation admissible where
  "admissible f G \<equiv> (wf_worklist G \<and> valuation_at f G \<and> (\<forall>x. closed_type_at 0 (f x)))"

lemma valuation_right:
  "valuation_at f G \<Longrightarrow>
   X \<in> wordinary G \<union> wrigids G \<union> tms G \<Longrightarrow> f X = typ_var_f X"
  by (induction G) (auto simp: ordinary_names_def rigid_names_def a_term_names_def split: abind.splits)

lemma valuation_mono:
  "valuation_at f G \<Longrightarrow> X \<in> wexistentials G \<Longrightarrow> d_mono_typ (inst_env f G) (f X)"
  by (induction G) (auto simp: d_mono_characterization existential_names_def ordinary_names_def split: abind.splits)

lemma valuation_scope:
  assumes "valuation_at f G" "X \<in> tys G"
  shows "scoped_type_at 0 (d_type_names (inst_env f G)) (f X)"
proof (cases "X \<in> wexistentials G")
  case True
  then show ?thesis using valuation_mono[OF assms(1), THEN mono_d_wf] by (simp add: d_wf_typ_scoped)
next
  case False
  then have "X \<in> wordinary G \<union> wrigids G"
    using assms(2) a_type_names_decomp by blast
  then show ?thesis using valuation_right[OF assms(1), of X] by auto
qed

lemma inst_type_wf:
  "admissible f G \<Longrightarrow> scoped_type_at 0 (tys G) A \<Longrightarrow> d_wf_typ (inst_env f G) (inst_type f A)"
  unfolding d_wf_typ_scoped using valuation_scope by (intro scoped_type_inst) auto

lemma inst_all_wf:
  "admissible f G \<Longrightarrow> scoped_type_at 0 (tys G) (typ_all A) \<Longrightarrow>
   d_wf_typ (inst_env f G) (typ_all (inst_type f A))"
  using inst_type_wf[where f=f and G=G and A="typ_all A"] by simp

lemma inst_env_fresh:
  "x \<notin> wdom G \<Longrightarrow> x \<notin> env_dom (inst_env f G)"
  using inst_env_dom by blast

lemma inst_env_wf:
  assumes "admissible f G"
  shows "d_wf_env (inst_env f G) \<and> (wrigids G = {} \<longrightarrow> d_wf_tenv (inst_env f G))"
  using assms
proof (induction G)
  case (aworklist_cons_var G x b)
  then have V: "admissible f G" and F: "x \<notin> env_dom (inst_env f G)" using inst_env_fresh by auto
  show ?case
  proof (cases b)
    case abind_tvar_empty
    then show ?thesis using F V aworklist_cons_var
      by (auto intro!: d_wf_env.intros d_wf_tenv.intros)
  next
    case abind_stvar_empty
    moreover have "wrigids (aworklist_cons_var G x abind_stvar_empty) = insert x (wrigids G)"
      by simp
    ultimately show ?thesis using F V aworklist_cons_var
      by (simp add: d_wf_env.d_wf_env__stvar)
  next
    case abind_etvar_empty
    then show ?thesis using V aworklist_cons_var by auto
  next
    case (abind_var_typ A)
    then have "d_wf_typ (inst_env f G) (inst_type f A)" using V aworklist_cons_var.prems
      by (auto intro: inst_type_wf)
    with F V aworklist_cons_var abind_var_typ show ?thesis
      by (auto intro!: d_wf_env.intros d_wf_tenv.intros)
  qed
qed (auto intro: d_wf_env.d_wf_env__empty d_wf_tenv.d_wf_tenv__empty)

lemma wf_binding_type:
  "wf_worklist G \<Longrightarrow> (x,abind_var_typ A) \<in> set (awl_to_aenv G) \<Longrightarrow>
   scoped_type_at 0 (tys G) A"
proof (induction G)
  case (aworklist_cons_var G y b)
  then show ?case
    by (cases b) (auto intro: scoped_type_at_mono[where n=0 and m=0] simp: a_type_names_def)
qed auto

lemma inst_mono:
  assumes "valuation_at f G" "a_mono_typ (awl_to_aenv G) A"
  shows "d_mono_typ (inst_env f G) (inst_type f A)"
proof -
  have "mono_shape A" "ftvar_in_typ A \<subseteq> wordinary G \<union> wexistentials G"
    using assms(2) by (simp_all add: a_mono_characterization)
  moreover have "d_mono_typ (inst_env f G) (f X)" if "X \<in> wordinary G \<union> wexistentials G" for X
    using that valuation_mono[OF assms(1), of X] valuation_right[OF assms(1), of X]
    by (auto simp: d_mono_characterization)
  ultimately show ?thesis
    by (auto simp: d_mono_characterization inst_type_support intro!: mono_inst)
qed

lemma mono_lc: "d_mono_typ P A \<Longrightarrow> lc_typ A"
  by (auto simp: d_mono_characterization)

lemma mono_wneq:
  "d_mono_typ P A \<Longrightarrow> d_wneq_all P A"
  by (induction rule: d_mono_typ.induct) (auto intro: d_wneq_all.intros mono_lc simp del: lc_typ_closed_type_at)

lemma inst_wneq:
  "a_wneq_all D A \<Longrightarrow> D = awl_to_aenv G \<Longrightarrow> valuation_at f G \<Longrightarrow>
   (\<forall>x. closed_type_at 0 (f x)) \<Longrightarrow> d_wneq_all (inst_env f G) (inst_type f A)"
  by (induction rule: a_wneq_all.induct)
     (auto simp: closed_type_inst intro: d_wneq_all.intros mono_wneq inst_mono
           a_mono_typ.a_mono_typ__tvar a_mono_typ.a_mono_typ__etvar
           mono_wneq[OF inst_mono[OF _ a_mono_typ.a_mono_typ__tvar, simplified]]
           mono_wneq[OF inst_mono[OF _ a_mono_typ.a_mono_typ__etvar, simplified]])

lemma valuation_update:
  "valuation_at f G \<Longrightarrow> X \<notin> wdom G \<Longrightarrow> valuation_at (f(X := A)) G"
  by (induction G) auto

lemma erase_update:
  "wf_worklist G \<Longrightarrow> X \<notin> wdom G \<Longrightarrow> erase_worklist (f(X := A)) G = erase_worklist f G"
  by (induction G) (auto simp: erase_var_cases split: abind.splits intro!: inst_work_scoped_cong inst_type_scoped_cong
                        dest: subsetD[OF names_dom(1)])

lemma inst_subst_valuation:
  "X \<notin> ftvar_in_typ A \<Longrightarrow> inst_type (f(X := B)) A = inst_type f A"
  by (rule inst_type_cong) auto

lemma scoped_cont_mono:
  "scoped_conts S T c \<Longrightarrow> S \<subseteq> S' \<Longrightarrow> T \<subseteq> T' \<Longrightarrow> scoped_conts S' T' c"
  "scoped_contd S T d \<Longrightarrow> S \<subseteq> S' \<Longrightarrow> T \<subseteq> T' \<Longrightarrow> scoped_contd S' T' d"
  by (induction c and d rule: conts.induct contd.induct) (auto intro: scoped_type_at_mono scoped_exp_at_mono)

lemma scoped_work_mono:
  "scoped_work S T w \<Longrightarrow> S \<subseteq> S' \<Longrightarrow> T \<subseteq> T' \<Longrightarrow> scoped_work S' T' w"
  by (cases w) (auto intro: scoped_cont_mono scoped_type_at_mono scoped_exp_at_mono)

lemma scoped_exp_open_typ_fresh:
  "scoped_exp_at 1 0 S T e \<Longrightarrow>
   scoped_exp_at 0 0 (insert X S) T (open_exp_wrt_typ e (typ_var_f X))"
  by (auto intro: scoped_exp_open_typ scoped_exp_at_mono)

lemma scoped_exp_open_exp_fresh:
  "scoped_exp_at m 1 S T e \<Longrightarrow>
   scoped_exp_at m 0 S (insert x T) (open_exp_wrt_exp e (exp_var_f x))"
  by (simp add: scoped_exp_open_exp) (auto intro: scoped_exp_at_mono)

lemma awl_app_properties [simp]:
  "awl_app G aworklist_empty = G"
  "awl_app (awl_app G H) I = awl_app G (awl_app H I)"
  "awl_to_aenv (awl_app G H) = awl_to_aenv G @ awl_to_aenv H"
  "erase_worklist f (awl_app G H) = erase_worklist f G @ erase_worklist f H"
  by (induction G; auto simp: erase_var_cases split: abind.splits)+

lemma names_append [simp]:
  "tys (awl_app G H) = tys G \<union> tys H"
  "tms (awl_app G H) = tms G \<union> tms H"
  "wordinary (awl_app G H) = wordinary G \<union> wordinary H"
  "wrigids (awl_app G H) = wrigids G \<union> wrigids H"
  "wexistentials (awl_app G H) = wexistentials G \<union> wexistentials H"
  "wdom (awl_app G H) = wdom G \<union> wdom H"
  by (auto simp: a_type_names_def a_term_names_def ordinary_names_def rigid_names_def existential_names_def)

declare awl_app_properties(3) [simp del]

lemma subst_bind_scope:
  "a_type_names ((x,subst_typ_in_abind A X b)#D) = a_type_names ((x,b)#D)"
  "a_term_names ((x,subst_typ_in_abind A X b)#D) = a_term_names ((x,b)#D)"
  "ordinary_names ((x,subst_typ_in_abind A X b)#D) = ordinary_names ((x,b)#D)"
  "rigid_names ((x,subst_typ_in_abind A X b)#D) = rigid_names ((x,b)#D)"
  "existential_names ((x,subst_typ_in_abind A X b)#D) = existential_names ((x,b)#D)"
  by (cases b; simp)+

lemmas a_names_definitions = a_type_names_def a_term_names_def ordinary_names_def rigid_names_def existential_names_def

lemma a_names_cons_cong:
  "a_type_names D = a_type_names E \<Longrightarrow> a_type_names ((x,b)#D) = a_type_names ((x,b)#E)"
  "a_term_names D = a_term_names E \<Longrightarrow> a_term_names ((x,b)#D) = a_term_names ((x,b)#E)"
  "ordinary_names D = ordinary_names E \<Longrightarrow> ordinary_names ((x,b)#D) = ordinary_names ((x,b)#E)"
  "rigid_names D = rigid_names E \<Longrightarrow> rigid_names ((x,b)#D) = rigid_names ((x,b)#E)"
  "existential_names D = existential_names E \<Longrightarrow> existential_names ((x,b)#D) = existential_names ((x,b)#E)"
  by (cases b; simp)+

lemma subst_scope_names [simp]:
  "tys (subst_typ_in_aworklist A X G) = tys G"
  "tms (subst_typ_in_aworklist A X G) = tms G"
  "wordinary (subst_typ_in_aworklist A X G) = wordinary G"
  "wrigids (subst_typ_in_aworklist A X G) = wrigids G"
  "wexistentials (subst_typ_in_aworklist A X G) = wexistentials G"
  "wdom (subst_typ_in_aworklist A X G) = wdom G"
proof -
  have "tys (subst_typ_in_aworklist A X G) = tys G \<and>
        tms (subst_typ_in_aworklist A X G) = tms G \<and>
        wordinary (subst_typ_in_aworklist A X G) = wordinary G \<and>
        wrigids (subst_typ_in_aworklist A X G) = wrigids G \<and>
        wexistentials (subst_typ_in_aworklist A X G) = wexistentials G \<and>
        wdom (subst_typ_in_aworklist A X G) = wdom G"
  proof (induction G)
    case (aworklist_cons_var G x b)
    then show ?case by (cases b) simp_all
  qed simp_all
  then show "tys (subst_typ_in_aworklist A X G) = tys G"
    "tms (subst_typ_in_aworklist A X G) = tms G"
    "wordinary (subst_typ_in_aworklist A X G) = wordinary G"
    "wrigids (subst_typ_in_aworklist A X G) = wrigids G"
    "wexistentials (subst_typ_in_aworklist A X G) = wexistentials G"
    "wdom (subst_typ_in_aworklist A X G) = wdom G" by blast+
qed

lemma subst_binder_etvar [simp]:
  "(subst_typ_in_abind A X b = abind_etvar_empty) = (b = abind_etvar_empty)"
  by (cases b) simp_all

lemma erase_subst [simp]:
  "erase_worklist f (subst_typ_in_aworklist A X G) = erase_worklist (f(X := inst_type f A)) G"
  by (induction G) (auto simp: erase_var_cases fun_upd_def split: abind.splits)

lemma wf_append_base:
  "wf_worklist (awl_app G H) \<Longrightarrow> wf_worklist H"
  by (induction G) auto

lemma valuation_append_base:
  "valuation_at f (awl_app G H) \<Longrightarrow> valuation_at f H"
  by (induction G) auto

lemma wf_replace_base:
  assumes "wf_worklist (awl_app G H)" "wf_worklist I"
    "tys H \<subseteq> tys I" "tms H \<subseteq> tms I" "wrigids H = wrigids I"
    "(wdom I - wdom H) \<inter> wdom G = {}"
  shows "wf_worklist (awl_app G I)"
  using assms by (induction G) (auto split: abind.splits intro: scoped_work_mono scoped_type_at_mono)

lemma valuation_replace_base:
  "valuation_at f (awl_app G H) \<Longrightarrow> valuation_at g I \<Longrightarrow>
   wordinary H = wordinary I \<Longrightarrow> (\<And>X. X \<in> wdom G \<Longrightarrow> f X = g X) \<Longrightarrow>
   valuation_at g (awl_app G I)"
  by (induction G) auto

lemma valuation_subst_replace:
  "valuation_at f (awl_app G H) \<Longrightarrow> valuation_at g I \<Longrightarrow>
   wordinary H = wordinary I \<Longrightarrow> (\<And>X. X \<in> wdom G \<Longrightarrow> f X = g X) \<Longrightarrow>
   valuation_at g (awl_app (subst_typ_in_aworklist A X G) I)"
  by (induction G) (auto split: abind.splits)

lemma valuation_unsubst_replace:
  "valuation_at f (awl_app (subst_typ_in_aworklist A X G) H) \<Longrightarrow> valuation_at g I \<Longrightarrow>
   wordinary H = wordinary I \<Longrightarrow> (\<And>X. X \<in> wdom G \<Longrightarrow> f X = g X) \<Longrightarrow>
   valuation_at g (awl_app G I)"
  by (induction G) (auto split: abind.splits)

lemma wf_move_existential:
  assumes "wf_worklist (aworklist_cons_var (awl_app S (aworklist_cons_var G X abind_etvar_empty)) Y abind_etvar_empty)"
  shows "wf_worklist (awl_app S (aworklist_cons_var (aworklist_cons_var G Y abind_etvar_empty) X abind_etvar_empty))"
proof -
  have W: "wf_worklist (awl_app S (aworklist_cons_var G X abind_etvar_empty))" using assms by simp
  have B: "wf_worklist (aworklist_cons_var G X abind_etvar_empty)" using W by (rule wf_append_base)
  show ?thesis
    apply (rule wf_replace_base[OF W])
    using assms B by simp_all (auto dest: bound_name_in_dom)
qed

lemma valuation_move_existential:
  assumes V: "valuation_at f (aworklist_cons_var (awl_app S (aworklist_cons_var G X abind_etvar_empty)) Y abind_etvar_empty)"
    and Y: "ftvar_in_typ (f Y) \<subseteq> wordinary G"
  shows "valuation_at f (awl_app S (aworklist_cons_var (aworklist_cons_var G Y abind_etvar_empty) X abind_etvar_empty))"
proof -
  let ?B = "aworklist_cons_var G X abind_etvar_empty"
  let ?C = "aworklist_cons_var (aworklist_cons_var G Y abind_etvar_empty) X abind_etvar_empty"
  have V0: "valuation_at f (awl_app S ?B)" using V by simp
  have B: "valuation_at f ?B" using V0 by (rule valuation_append_base)
  have C: "valuation_at f ?C" using B V Y by simp
  show ?thesis by (rule valuation_replace_base[OF V0 C]) simp_all
qed

lemma valuation_unmove_existential:
  assumes V: "valuation_at f (awl_app S (aworklist_cons_var (aworklist_cons_var G Y abind_etvar_empty) X abind_etvar_empty))"
  shows "valuation_at f (aworklist_cons_var (awl_app S (aworklist_cons_var G X abind_etvar_empty)) Y abind_etvar_empty)"
proof -
  let ?B = "aworklist_cons_var G X abind_etvar_empty"
  let ?C = "aworklist_cons_var (aworklist_cons_var G Y abind_etvar_empty) X abind_etvar_empty"
  have C: "valuation_at f ?C" using V by (rule valuation_append_base)
  have B: "valuation_at f ?B" using C by simp
  have "valuation_at f (awl_app S ?B)" by (rule valuation_replace_base[OF V B]) simp_all
  then show ?thesis using C by (auto intro: subset_trans)
qed

lemma aworklist_subst_trace:
  "aworklist_subst G X A H S \<Longrightarrow>
   erase_worklist f G = erase_worklist f S @ erase_worklist f H"
  by (induction rule: aworklist_subst.induct) auto

lemma aworklist_subst_dom:
  "aworklist_subst G X A H S \<Longrightarrow> wdom G = insert X (wdom S \<union> wdom H)"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_tys:
  "aworklist_subst G X A H S \<Longrightarrow> tys G = insert X (tys S \<union> tys H)"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_tms:
  "aworklist_subst G X A H S \<Longrightarrow> tms G = tms S \<union> tms H"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_ord:
  "aworklist_subst G X A H S \<Longrightarrow> wordinary G = wordinary S \<union> wordinary H"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_rigid:
  "aworklist_subst G X A H S \<Longrightarrow> wrigids G = wrigids S \<union> wrigids H"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_exist:
  "aworklist_subst G X A H S \<Longrightarrow> wexistentials G = insert X (wexistentials S \<union> wexistentials H)"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_deps:
  "aworklist_subst G X A H S \<Longrightarrow> ftvar_in_typ A \<inter> tys G \<subseteq> insert X (tys H)"
  by (induction rule: aworklist_subst.induct) (auto simp: Un_assoc Un_commute Un_left_commute insert_commute)

lemma aworklist_subst_names:
  assumes R: "aworklist_subst G X A H S"
  shows "
   wdom G = insert X (wdom S \<union> wdom H) \<and>
   tys G = insert X (tys S \<union> tys H) \<and>
   tms G = tms S \<union> tms H \<and>
   wordinary G = wordinary S \<union> wordinary H \<and>
   wrigids G = wrigids S \<union> wrigids H \<and>
   wexistentials G = insert X (wexistentials S \<union> wexistentials H) \<and>
   ftvar_in_typ A \<inter> tys G \<subseteq> insert X (tys H)"
  using aworklist_subst_dom[OF R] aworklist_subst_tys[OF R] aworklist_subst_tms[OF R] aworklist_subst_ord[OF R] aworklist_subst_rigid[OF R] aworklist_subst_exist[OF R] aworklist_subst_deps[OF R] by simp

lemma aworklist_subst_wf_arranged:
  "aworklist_subst G X A H S \<Longrightarrow> wf_worklist G \<Longrightarrow>
   wf_worklist (awl_app S (aworklist_cons_var H X abind_etvar_empty))"
proof (induction rule: aworklist_subst.induct)
  case a_ws__stop
  then show ?case by simp
next
  case a_ws__var_stay
  then show ?case using aworklist_subst_names[OF a_ws__var_stay.hyps(1)]
    by (simp add: insert_commute)
next
  case a_ws__tvar_stay
  then show ?case using aworklist_subst_names[OF a_ws__tvar_stay.hyps(1)]
    by (simp add: insert_commute)
next
  case a_ws__stvar_stay
  then show ?case using aworklist_subst_names[OF a_ws__stvar_stay.hyps(1)]
    by (simp add: insert_commute)
next
  case a_ws__work_stay
  then show ?case using aworklist_subst_names[OF a_ws__work_stay.hyps(1)]
    by (simp add: insert_commute)
next
  case a_ws__etvar_stay
  then show ?case using aworklist_subst_names[OF a_ws__etvar_stay.hyps(1)]
    by (simp add: insert_commute)
next
  case a_ws__etvar_move
  show ?case by (rule a_ws__etvar_move.IH, rule wf_move_existential[OF a_ws__etvar_move.prems])
qed

lemma aworklist_absence:
  "wf_worklist (awl_app G H) \<Longrightarrow> wdom G \<inter> wdom H = {}"
  by (induction G) auto

lemma aworklist_subst_fresh:
  assumes "aworklist_subst G X A H S" "wf_worklist G"
  shows "X \<notin> wdom H \<and> X \<notin> wdom S"
proof -
  have W: "wf_worklist (awl_app S (aworklist_cons_var H X abind_etvar_empty))"
    using assms by (rule aworklist_subst_wf_arranged)
  have "wf_worklist (aworklist_cons_var H X abind_etvar_empty)" using W by (rule wf_append_base)
  moreover have "wdom S \<inter> wdom (aworklist_cons_var H X abind_etvar_empty) = {}"
    using W by (rule aworklist_absence)
  ultimately show ?thesis by auto
qed

lemma wf_subst_replace:
  assumes "wf_worklist (awl_app S (aworklist_cons_var H X abind_etvar_empty))"
    "scoped_type_at 0 (tys H) A"
  shows "wf_worklist (awl_app (subst_typ_in_aworklist A X S) H)"
  using assms
proof (induction S)
  case (aworklist_cons_var S y b)
  have "scoped_type_at 0 (tys (awl_app (subst_typ_in_aworklist A X S) H)) A"
    using aworklist_cons_var.prems by (auto intro: scoped_type_at_mono)
  with aworklist_cons_var show ?case
    by (cases b) (auto simp: inst_type_single[symmetric] intro!: scoped_type_inst
         intro: scoped_type_at_parts[THEN conjunct1] split: if_splits)
next
  case (aworklist_cons_work S w)
  have "scoped_type_at 0 (tys (awl_app (subst_typ_in_aworklist A X S) H)) A"
    using aworklist_cons_work.prems by (auto intro: scoped_type_at_mono)
  moreover have "work_kind_ok (subst_typ_in_work A X w) = work_kind_ok w"
    by (cases w) simp_all
  ultimately show ?case using aworklist_cons_work
    by (auto simp: inst_work_single[symmetric] intro!: scoped_work_inst
         intro: scoped_type_at_parts[THEN conjunct1] split: if_splits)
qed (auto simp: wf_append_base)

lemma aworklist_subst_wf:
  assumes R: "aworklist_subst G X A H S" and W: "wf_worklist G"
    and M: "a_mono_typ (awl_to_aenv G) A" and N: "X \<notin> ftvar_in_typ A"
  shows "wf_worklist (awl_app (subst_typ_in_aworklist A X S) H)"
proof -
  have "ftvar_in_typ A \<inter> tys G \<subseteq> insert X (tys H)"
    using aworklist_subst_names[OF R] by blast
  moreover have "mono_shape A" "ftvar_in_typ A \<subseteq> tys G"
    using M a_type_names_decomp[of G] by (auto simp: a_mono_characterization)
  ultimately have "scoped_type_at 0 (tys H) A" using N by (auto intro: mono_scoped)
  then show ?thesis by (rule wf_subst_replace[OF aworklist_subst_wf_arranged[OF R W]])
qed

lemma aworklist_subst_prefix_mono:
  "aworklist_subst G X A H S \<Longrightarrow> a_mono_typ (awl_to_aenv G) A \<Longrightarrow> X \<notin> ftvar_in_typ A \<Longrightarrow>
   a_mono_typ (awl_to_aenv H) A"
proof (induction rule: aworklist_subst.induct)
  case (a_ws__etvar_move G2 G1 Y X A H S)
  then show ?case by (auto simp: a_mono_characterization)
qed (auto simp: a_mono_characterization)

lemma aworklist_subst_ord_set:
  "aworklist_subst G X A H S \<Longrightarrow> wordinary G = wordinary S \<union> wordinary H"
  using aworklist_subst_names by blast

lemma aworklist_subst_valuation_backward:
  "aworklist_subst G X A H S \<Longrightarrow> valuation_at f (awl_app S (aworklist_cons_var H X abind_etvar_empty)) \<Longrightarrow>
   valuation_at f G"
proof (induction rule: aworklist_subst.induct)
  case a_ws__etvar_move
  then show ?case
    by (metis valuation_unmove_existential)
qed (auto dest: aworklist_subst_ord_set)

lemma aworklist_subst_valuation_forward:
  assumes "aworklist_subst G X A H S" "valuation_at f G" "f X = inst_type f A"
  shows "valuation_at f (awl_app S (aworklist_cons_var H X abind_etvar_empty))"
  using assms
proof (induction rule: aworklist_subst.induct)
  case (a_ws__etvar_move S G Y X A H S')
  let ?B = "aworklist_cons_var G X abind_etvar_empty"
  have XO: "ftvar_in_typ (f X) \<subseteq> wordinary G"
    using a_ws__etvar_move.prems(1) valuation_append_base[of f S ?B] by simp
  have "ftvar_in_typ (f Y) \<subseteq> ftvar_in_typ (f X)"
    using a_ws__etvar_move.hyps(3) a_ws__etvar_move.prems(2) by (auto simp: inst_type_support)
  with XO have "valuation_at f (awl_app S (aworklist_cons_var (aworklist_cons_var G Y abind_etvar_empty) X abind_etvar_empty))"
    using valuation_move_existential[OF a_ws__etvar_move.prems(1)] by blast
  then show ?case using a_ws__etvar_move.IH a_ws__etvar_move.prems(2) by blast
qed (auto dest: aworklist_subst_ord_set)

lemma aworklist_subst_back:
  assumes R: "aworklist_subst G X A H S" and W: "wf_worklist G"
  assumes M: "a_mono_typ (awl_to_aenv G) A" and O: "X \<notin> ftvar_in_typ A"
  assumes V: "admissible f (awl_app (subst_typ_in_aworklist A X S) H)"
  defines "g \<equiv> f(X := inst_type f A)"
  shows "admissible g G \<and> erase_worklist g G = erase_worklist f (awl_app (subst_typ_in_aworklist A X S) H)
         \<and> g X = inst_type g A"
proof -
  let ?J = "aworklist_cons_var H X abind_etvar_empty"
  have FR: "X \<notin> wdom H" "X \<notin> wdom S" using aworklist_subst_fresh[OF R W] by auto
  have WF: "wf_worklist H" using V by (auto intro: wf_append_base)
  have VH: "valuation_at f H" using V by (auto intro: valuation_append_base)
  have "d_mono_typ (inst_env f H) (inst_type f A)"
    using inst_mono[OF VH aworklist_subst_prefix_mono[OF R M O]] .
  then have "valuation_at g ?J" using valuation_update[OF VH FR(1)] by (auto simp: g_def d_mono_characterization)
  then have J0: "valuation_at g ?J" .
  have V0: "valuation_at f (awl_app (subst_typ_in_aworklist A X S) H)" using V by simp
  have "valuation_at g (awl_app S ?J)"
    by (rule valuation_unsubst_replace[OF V0 J0]) (use FR in \<open>auto simp: g_def\<close>)
  then have G: "valuation_at g G" by (rule aworklist_subst_valuation_backward[OF R])
  have "erase_worklist g H = erase_worklist f H"
    using erase_update[OF WF FR(1)] by (simp add: g_def)
  moreover have CA: "closed_type_at 0 A" using M by (simp add: a_mono_characterization)
  ultimately show ?thesis using W G V O
    by (simp add: g_def aworklist_subst_trace[OF R] inst_subst_valuation closed_type_inst)
qed

lemma aworklist_subst_forward:
  assumes R: "aworklist_subst G X A H S" and V: "admissible f G"
  assumes M: "a_mono_typ (awl_to_aenv G) A" and O: "X \<notin> ftvar_in_typ A"
  assumes E: "f X = inst_type f A"
  shows "admissible f (awl_app (subst_typ_in_aworklist A X S) H) \<and>
   erase_worklist f G = erase_worklist f (awl_app (subst_typ_in_aworklist A X S) H)"
proof -
  have VT: "valuation_at f (awl_app S (aworklist_cons_var H X abind_etvar_empty))"
    using V aworklist_subst_valuation_forward[OF R _ E] by auto
  then have "valuation_at f H"
    using valuation_append_base[OF VT] by simp
  then have "valuation_at f (awl_app (subst_typ_in_aworklist A X S) H)"
    using VT by (intro valuation_subst_replace[where H="aworklist_cons_var H X abind_etvar_empty"]) auto
  moreover have "f(X := inst_type f A) = f" by (simp add: E[symmetric])
  ultimately show ?thesis
    using V aworklist_subst_wf[OF R _ M O] aworklist_subst_trace[OF R, of f] by simp
qed

fun distance_to_existential :: "nat \<Rightarrow> aworklist \<Rightarrow> nat" where
  "distance_to_existential X aworklist_empty = 0"
| "distance_to_existential X (aworklist_cons_var G Y b) =
    (if X = Y \<and> b = abind_etvar_empty then 0 else Suc (distance_to_existential X G))"
| "distance_to_existential X (aworklist_cons_work G w) = Suc (distance_to_existential X G)"

lemma split_existential:
  assumes "X \<in> wexistentials G"
  shows "\<exists>S H. G = awl_app S (aworklist_cons_var H X abind_etvar_empty)"
  using assms
proof (induction G)
  case (aworklist_cons_var G y b)
  show ?case
  proof (cases "y = X \<and> b = abind_etvar_empty")
    case True
    then show ?thesis by (intro exI[of _ aworklist_empty] exI[of _ G]) simp
  next
    case False
    then obtain S H where G: "G = awl_app S (aworklist_cons_var H X abind_etvar_empty)"
      using aworklist_cons_var by (cases b) auto
    show ?thesis
      by (intro exI[of _ "aworklist_cons_var S y b"] exI[of _ H], simp only: awl_app.simps G[symmetric])
  qed
next
  case (aworklist_cons_work G w)
  then obtain S H where G: "G = awl_app S (aworklist_cons_var H X abind_etvar_empty)" by auto
  show ?case
    by (intro exI[of _ "aworklist_cons_work S w"] exI[of _ H], simp only: awl_app.simps G[symmetric])
qed simp

lemma distance_to_existential_move [simp]:
  "distance_to_existential X (awl_app S (aworklist_cons_var (aworklist_cons_var H Y abind_etvar_empty) X abind_etvar_empty)) =
    distance_to_existential X (awl_app S (aworklist_cons_var H X abind_etvar_empty))"
  by (induction S) auto

fun fixed_after :: "nat \<Rightarrow> aworklist \<Rightarrow> nat set" where
  "fixed_after X aworklist_empty = {}"
| "fixed_after X (aworklist_cons_work G w) = fixed_after X G"
| "fixed_after X (aworklist_cons_var G Y b) =
    (if X = Y \<and> b = abind_etvar_empty then {}
     else if b = abind_tvar_empty \<or> b = abind_stvar_empty then insert Y (fixed_after X G)
     else fixed_after X G)"

lemma fixed_after_append:
  "X \<notin> wdom S \<Longrightarrow>
   fixed_after X (awl_app S (aworklist_cons_var H X abind_etvar_empty)) = wordinary S \<union> wrigids S"
  by (induction S) (auto simp: ordinary_names_def rigid_names_def split: if_splits)

lemma wf_names_disjoint:
  "wf_worklist G \<Longrightarrow> wexistentials G \<inter> (wordinary G \<union> wrigids G) = {}"
  by (induction G) (auto simp: a_names_definitions dest: bound_name_in_dom split: abind.splits)

lemma fixed_after_subset:
  "fixed_after X G \<subseteq> wordinary G \<union> wrigids G"
  by (induction G) (auto simp: ordinary_names_def rigid_names_def split: if_splits)

lemma fixed_after_existential:
  "wf_worklist G \<Longrightarrow> ftvar_in_typ A \<subseteq> wexistentials G \<Longrightarrow>
   fixed_after X G \<inter> ftvar_in_typ A = {}"
  using wf_names_disjoint fixed_after_subset by blast

lemma fixed_after_valuation:
  assumes W: "wf_worklist G" and V: "valuation_at f G"
    and X: "X \<in> wexistentials G" and E: "f X = inst_type f A"
  shows "fixed_after X G \<inter> ftvar_in_typ A = {}"
proof -
  obtain S H where G: "G = awl_app S (aworklist_cons_var H X abind_etvar_empty)"
    using split_existential[OF X] by blast
  have DISJ: "wdom S \<inter> wdom (aworklist_cons_var H X abind_etvar_empty) = {}"
    using W unfolding G by (rule aworklist_absence)
  then have NS: "X \<notin> wdom S" by auto
  have SUB: "ftvar_in_typ (f X) \<subseteq> wordinary H"
    using valuation_append_base[of f S "aworklist_cons_var H X abind_etvar_empty"] V unfolding G by simp
  have M: "fixed_after X G = wordinary S \<union> wrigids S" unfolding G by (rule fixed_after_append[OF NS])
  have RV: "f Y = typ_var_f Y" if "Y \<in> wordinary S \<union> wrigids S" for Y
    using that V unfolding G by (intro valuation_right[OF V[unfolded G]]) auto
  show ?thesis
  proof (rule equals0I)
    fix y assume Y: "y \<in> fixed_after X G \<inter> ftvar_in_typ A"
    have YS: "y \<in> wordinary S \<union> wrigids S" using Y M by auto
    have "y \<in> ftvar_in_typ (f y)" using RV[OF YS] by simp
    then have "y \<in> ftvar_in_typ (inst_type f A)" using Y by (auto simp: inst_type_support)
    then have "y \<in> ftvar_in_typ (f X)" unfolding E .
    then have YH: "y \<in> wordinary H" by (rule subsetD[OF SUB])
    have "y \<in> wdom S" "y \<in> wdom H"
      using YS YH by (auto simp: ordinary_names_def rigid_names_def intro: bound_name_in_dom)
    then show False using DISJ by auto
  qed
qed

lemma aworklist_subst_exists:
  assumes "wf_worklist G" "X \<in> wexistentials G" "a_mono_typ (awl_to_aenv G) A" "X \<notin> ftvar_in_typ A"
    "fixed_after X G \<inter> ftvar_in_typ A = {}"
  shows "\<exists>H S. aworklist_subst G X A H S"
  using assms
proof (induction G rule: measure_induct_rule[of "distance_to_existential X"])
  case (less G)
  show ?case
  proof (cases G)
    case (aworklist_cons_var P Y b)
    then show ?thesis
    proof (cases b)
      case abind_etvar_empty
      show ?thesis
      proof (cases "Y = X")
        case True
        then show ?thesis unfolding aworklist_cons_var abind_etvar_empty by (auto intro: aworklist_subst.a_ws__stop)
      next
        case False
        with less.prems have XP: "X \<in> wexistentials P" and W: "wf_worklist P"
          by (auto simp: aworklist_cons_var abind_etvar_empty)
        note YX = False
        show ?thesis
        proof (cases "Y \<in> ftvar_in_typ A")
          case True
          obtain S H where P: "P = awl_app S (aworklist_cons_var H X abind_etvar_empty)"
            using split_existential[OF XP] by blast
          let ?Q = "awl_app S (aworklist_cons_var (aworklist_cons_var H Y abind_etvar_empty) X abind_etvar_empty)"
          have "wf_worklist ?Q" using less.prems(1)
            unfolding aworklist_cons_var abind_etvar_empty P by (rule wf_move_existential)
          moreover have "a_mono_typ (awl_to_aenv ?Q) A" "X \<in> wexistentials ?Q"
            using less.prems unfolding aworklist_cons_var abind_etvar_empty P
            by (auto simp: a_mono_characterization)
          moreover have "distance_to_existential X ?Q < distance_to_existential X G"
            using False by (simp add: P[symmetric] aworklist_cons_var abind_etvar_empty)
          moreover have "fixed_after X ?Q \<inter> ftvar_in_typ A = {}"
          proof -
            have DS: "X \<notin> wdom S"
              using W[unfolded P] aworklist_absence[of S "aworklist_cons_var H X abind_etvar_empty"] by auto
            show ?thesis using less.prems(5) False fixed_after_append[OF DS, of H] fixed_after_append[OF DS, of "aworklist_cons_var H Y abind_etvar_empty"]
              unfolding aworklist_cons_var abind_etvar_empty P by simp
          qed
          ultimately show ?thesis
            using less.IH[of ?Q] less.prems(4) False True
            unfolding aworklist_cons_var abind_etvar_empty P by (blast intro: aworklist_subst.a_ws__etvar_move)
        next
          case False
          have C: "a_mono_typ (awl_to_aenv P) A"
            using less.prems False unfolding aworklist_cons_var abind_etvar_empty
            by (auto simp: a_mono_characterization)
          have DIST: "distance_to_existential X P < distance_to_existential X G"
            using YX unfolding aworklist_cons_var abind_etvar_empty by simp
          have DF: "fixed_after X P \<inter> ftvar_in_typ A = {}"
            using less.prems(5) YX unfolding aworklist_cons_var abind_etvar_empty by simp
          obtain H S where "aworklist_subst P X A H S"
            using less.IH[OF DIST W XP C less.prems(4) DF] by blast
          then show ?thesis using False YX unfolding aworklist_cons_var abind_etvar_empty
            by (auto intro: aworklist_subst.a_ws__etvar_stay)
        qed
      qed
    next
      case abind_tvar_empty
      have P0: "wf_worklist P" "X \<in> wexistentials P" "Y \<notin> wdom P"
        using less.prems unfolding aworklist_cons_var abind_tvar_empty by simp_all
      have N: "Y \<noteq> X" using P0 by (auto simp: existential_names_def dest: bound_name_in_dom)
      have Y: "Y \<notin> ftvar_in_typ A"
      using less.prems(5) unfolding aworklist_cons_var abind_tvar_empty by simp
      have A0: "a_mono_typ (awl_to_aenv P) A"
        using less.prems(3) Y unfolding aworklist_cons_var abind_tvar_empty
        by (auto simp: a_mono_characterization)
      have D0: "fixed_after X P \<inter> ftvar_in_typ A = {}"
        using less.prems(5) unfolding aworklist_cons_var abind_tvar_empty by auto
      have R0: "distance_to_existential X P < distance_to_existential X G"
        unfolding aworklist_cons_var abind_tvar_empty by simp
      obtain H S where R: "aworklist_subst P X A H S"
        using less.IH[OF R0 P0(1,2) A0 less.prems(4) D0] by blast
      show ?thesis unfolding aworklist_cons_var abind_tvar_empty
        using R N Y by (auto intro: aworklist_subst.a_ws__tvar_stay)
    next
      case abind_stvar_empty
      have P0: "wf_worklist P" "X \<in> wexistentials P" "Y \<notin> wdom P"
        using less.prems unfolding aworklist_cons_var abind_stvar_empty by simp_all
      have N: "Y \<noteq> X" using P0 by (auto simp: existential_names_def dest: bound_name_in_dom)
      have Y: "Y \<notin> ftvar_in_typ A"
      using less.prems(5) unfolding aworklist_cons_var abind_stvar_empty by simp
      have A0: "a_mono_typ (awl_to_aenv P) A"
        using less.prems(3) Y unfolding aworklist_cons_var abind_stvar_empty
        by (auto simp: a_mono_characterization)
      have D0: "fixed_after X P \<inter> ftvar_in_typ A = {}"
        using less.prems(5) unfolding aworklist_cons_var abind_stvar_empty by auto
      have R0: "distance_to_existential X P < distance_to_existential X G"
        unfolding aworklist_cons_var abind_stvar_empty by simp
      obtain H S where R: "aworklist_subst P X A H S"
        using less.IH[OF R0 P0(1,2) A0 less.prems(4) D0] by blast
      show ?thesis unfolding aworklist_cons_var abind_stvar_empty
        using R N Y by (auto intro: aworklist_subst.a_ws__stvar_stay)
    next
      case (abind_var_typ B)
      have P0: "wf_worklist P" "X \<in> wexistentials P" "Y \<notin> wdom P"
        using less.prems unfolding aworklist_cons_var abind_var_typ by simp_all
      have N: "Y \<noteq> X" using P0 by (auto simp: existential_names_def dest: bound_name_in_dom)
      have A0: "a_mono_typ (awl_to_aenv P) A"
        using less.prems(3) unfolding aworklist_cons_var abind_var_typ
        by (auto simp: a_mono_characterization)
      have D0: "fixed_after X P \<inter> ftvar_in_typ A = {}"
        using less.prems(5) unfolding aworklist_cons_var abind_var_typ by auto
      have R0: "distance_to_existential X P < distance_to_existential X G"
        unfolding aworklist_cons_var abind_var_typ by simp
      obtain H S where R: "aworklist_subst P X A H S"
        using less.IH[OF R0 P0(1,2) A0 less.prems(4) D0] by blast
      show ?thesis unfolding aworklist_cons_var abind_var_typ
        using R N by (auto intro: aworklist_subst.a_ws__var_stay)
    qed
  next
    case (aworklist_cons_work P w)
    have R0: "distance_to_existential X P < distance_to_existential X G"
      unfolding aworklist_cons_work by simp
    obtain H S where "aworklist_subst P X A H S"
      using less.IH[OF R0] less.prems unfolding aworklist_cons_work by auto
    then show ?thesis unfolding aworklist_cons_work by (auto intro: aworklist_subst.a_ws__work_stay)
  qed (use less.prems in simp)
qed

section \<open>Soundness\<close>

fun unary_valid :: "denv \<Rightarrow> conts \<Rightarrow> utype \<Rightarrow> bool"
and binary_valid :: "denv \<Rightarrow> contd \<Rightarrow> utype \<Rightarrow> utype \<Rightarrow> bool" where
  "unary_valid P (conts_infabs k) A = (\<exists>B C. d_infabs P A B C \<and> binary_valid P k B C)"
| "unary_valid P (conts_inftapp B k) A = (\<exists>C. d_inftapp P A B C \<and> unary_valid P k C)"
| "unary_valid P (conts_inftappunion B T k) A = (\<exists>C. d_inftapp P B T C \<and> unary_valid P k (typ_union A C))"
| "unary_valid P (conts_unioninftapp A k) B = unary_valid P k (typ_union A B)"
| "unary_valid P (conts_sub B) A = d_sub P A B"
| "binary_valid P (contd_infabsunion T k) A B = (\<exists>C D. d_infabs P T C D \<and> binary_valid P k (typ_intersection A C) (typ_union B D))"
| "binary_valid P (contd_infapp e k) A B = (d_chk_inf P e typingmode__chk A \<and> unary_valid P k B)"
| "binary_valid P (contd_unioninfabs A B k) C D = binary_valid P k (typ_intersection A C) (typ_union B D)"

fun work_valid :: "denv \<Rightarrow> work \<Rightarrow> bool" where
  "work_valid P (work_check e A) = d_chk_inf P e typingmode__chk A"
| "work_valid P (work_infer e k) = (\<exists>A. d_chk_inf P e typingmode__inf A \<and> unary_valid P k A)"
| "work_valid P (work_sub A B) = d_sub P A B"
| "work_valid P (work_infabs A k) = unary_valid P (conts_infabs k) A"
| "work_valid P (work_infabsunion A B C k) = binary_valid P (contd_infabsunion C k) A B"
| "work_valid P (work_unioninfabs A B C D k) = binary_valid P (contd_unioninfabs A B k) C D"
| "work_valid P (work_infapp A B e k) = binary_valid P (contd_infapp e k) A B"
| "work_valid P (work_inftapp A B k) = unary_valid P (conts_inftapp B k) A"
| "work_valid P (work_inftappunion A B C k) = unary_valid P (conts_inftappunion B C k) A"
| "work_valid P (work_unioninftapp A B k) = unary_valid P (conts_unioninftapp A k) B"
| "work_valid P (work_applys k A) = unary_valid P k A"
| "work_valid P (work_applyd k A B) = binary_valid P k A B"

fun trace_valid :: "decl_entry list \<Rightarrow> bool" where
  "trace_valid [] = True"
| "trace_valid (decl_bind x b # T) = trace_valid T"
| "trace_valid (decl_work w # T) = (trace_valid T \<and> work_valid (trace_env T) w)"

abbreviation sound_wl where
  "sound_wl G \<equiv> (\<exists>f. admissible f G \<and> trace_valid (erase_worklist f G))"

lemma applys_properties:
  assumes "apply_conts k A w"
  shows "work_valid P (inst_work f id w) = unary_valid P (inst_conts f id k) (inst_type f A)"
    and "scoped_conts S T k \<Longrightarrow> scoped_type_at 0 S A \<Longrightarrow> scoped_work S T w"
  using assms by (cases rule: apply_conts.cases; simp)+

lemma applyd_properties:
  assumes "apply_contd k A B w"
  shows "work_valid P (inst_work f id w) = binary_valid P (inst_contd f id k) (inst_type f A) (inst_type f B)"
    and "scoped_contd S T k \<Longrightarrow> scoped_type_at 0 S A \<Longrightarrow> scoped_type_at 0 S B \<Longrightarrow> scoped_work S T w"
  using assms by (cases rule: apply_contd.cases; simp)+

lemma fresh_for_two:
  assumes "finite (A :: nat set)"
  obtains x y where "x \<notin> A" "y \<notin> insert x A"
proof -
  obtain x where X: "x \<notin> A" using finite_avoid[OF assms] by blast
  have "finite (insert x A)" using assms by simp
  then obtain y where "y \<notin> insert x A" using finite_avoid[of "insert x A"] by blast
  from X this show thesis by (rule that)
qed

lemma fresh_for_three:
  assumes "finite (A :: nat set)"
  obtains x y z where "x \<notin> A" "y \<notin> insert x A" "z \<notin> insert y (insert x A)"
proof -
  obtain x y where X: "x \<notin> A" "y \<notin> insert x A" by (rule fresh_for_two[OF assms])
  have "finite (insert y (insert x A))" using assms by simp
  then obtain z where "z \<notin> insert y (insert x A)" using finite_avoid[of "insert y (insert x A)"] by blast
  from X this show thesis by (rule that)
qed

lemma ground_insert:
  assumes F: "admissible f G" and W: "wf_worklist (aworklist_cons_var G x b)"
    and A: "b = abind_etvar_empty \<Longrightarrow> d_mono_typ (inst_env f G) T"
  defines "g \<equiv> f(x := if b = abind_etvar_empty then T else typ_var_f x)"
  shows "admissible g (aworklist_cons_var G x b)" "erase_worklist g G = erase_worklist f G"
proof -
  have N: "x \<notin> wdom G" using W by simp
  have V: "valuation_at g G" using F valuation_update[of f G x] N unfolding g_def by blast
  show "admissible g (aworklist_cons_var G x b)"
    using F W V A unfolding g_def by (auto simp: d_mono_characterization)
  show "erase_worklist g G = erase_worklist f G" using F N unfolding g_def by (auto intro: erase_update)
qed

lemma sound_gc:
  assumes "sound_wl G" "wf_worklist (aworklist_cons_var G x b)"
  shows "sound_wl (aworklist_cons_var G x b)"
proof -
  obtain f where F: "admissible f G" "trace_valid (erase_worklist f G)" using assms(1) by blast
  let ?g = "f(x := if b = abind_etvar_empty then typ_unit else typ_var_f x)"
  have V: "admissible ?g (aworklist_cons_var G x b)" "erase_worklist ?g G = erase_worklist f G"
    using ground_insert[OF F(1) assms(2), where T=typ_unit] by (simp_all add: d_mono_typ.d_mono_typ__unit)
  show ?thesis by (intro exI[where x="?g"]) (use V F in \<open>cases b; simp\<close>)
qed

lemma inst_type_dom:
  assumes F: "admissible f G" and S: "scoped_type_at i (tys G) A"
  shows "ftvar_in_typ (inst_type f A) \<subseteq> wdom G"
proof -
  have P: "scoped_type_at i (d_type_names (inst_env f G)) (inst_type f A)"
    by (rule scoped_type_inst[OF S]) (use F in \<open>auto intro: valuation_scope[simplified, where f=f and G=G]\<close>)
  have "d_type_names (inst_env f G) \<subseteq> env_dom (inst_env f G)"
    unfolding d_type_names_def by (auto intro: bound_name_in_dom)
  then show ?thesis using scoped_type_at_support[OF P] inst_env_dom[of f G] by blast
qed

lemma inst_exp_dom:
  assumes F: "admissible f G" and S: "scoped_exp_at i j (tys G) (tms G) e"
  shows "free_type_names (inst_exp f id e) \<union> free_term_names (inst_exp f id e) \<subseteq> wdom G"
proof -
  have P: "scoped_exp_at i j (d_type_names (inst_env f G)) (tms G) (inst_exp f id e)"
    by (rule scoped_exp_inst[OF S]) (use F in \<open>auto intro: valuation_scope[simplified, where f=f and G=G]\<close>)
  have "d_type_names (inst_env f G) \<subseteq> env_dom (inst_env f G)"
    unfolding d_type_names_def by (auto intro: bound_name_in_dom)
  then show ?thesis using scoped_exp_at_support[OF P] names_dom(2)[of G] inst_env_dom[of f G] by blast
qed

fun denv_support :: "denv \<Rightarrow> nat set" where
  "denv_support [] = {}"
| "denv_support ((x,b)#P) =
     insert x ((case b of dbind_typ A \<Rightarrow> ftvar_in_typ A | _ \<Rightarrow> {}) \<union> denv_support P)"

lemma denv_support_finite [simp]: "finite (denv_support P)"
  by (induction P) (auto split: prod.split dbind.split)

lemma inst_env_support:
  "admissible f G \<Longrightarrow> denv_support (inst_env f G) \<subseteq> wdom G"
proof (induction G)
  case (aworklist_cons_var G x b)
  then have V: "admissible f G" by simp
  show ?case
  proof (cases b)
    case (abind_var_typ A)
    with aworklist_cons_var have "scoped_type_at 0 (tys G) A" by simp
    with inst_type_dom[OF V this] aworklist_cons_var.IH[OF V] abind_var_typ show ?thesis by auto
  qed (use V aworklist_cons_var in auto)
qed auto

definition exchange where
  "exchange x y z = (if z=x then y else if z=y then x else z)"

lemma exchange_self [simp]: "exchange x y x = y" "exchange x y y = x"
  by (auto simp: exchange_def)
lemma exchange_bij: "bij (exchange x y)"
  by (rule involuntory_imp_bij) (auto simp: exchange_def)
lemma exchange_type:
  "x \<notin> ftvar_in_typ A \<Longrightarrow> y \<notin> ftvar_in_typ A \<Longrightarrow>
   inst_type (typ_var_f \<circ> exchange x y) A = A"
  by (rule inst_type_cong[of A _ typ_var_f, simplified]) (auto simp: exchange_def)
lemma exchange_exp:
  "x \<notin> free_type_names e \<union> free_term_names e \<Longrightarrow> y \<notin> free_type_names e \<union> free_term_names e \<Longrightarrow>
   inst_exp (typ_var_f \<circ> exchange x y) (exchange x y) e = e"
  by (rule inst_exp_cong[of e _ typ_var_f _ id, simplified]) (auto simp: exchange_def)
lemma exchange_outside: "z \<noteq> x \<Longrightarrow> z \<noteq> y \<Longrightarrow> exchange x y z = z"
  by (simp add: exchange_def)
lemma exchange_env:
  "x \<notin> denv_support P \<Longrightarrow> y \<notin> denv_support P \<Longrightarrow>
   rename_denv (exchange x y) P = P"
proof (induction P)
  case (Cons z P)
  obtain a b where Z: "z = (a,b)" by (cases z)
  show ?case using Cons unfolding Z by (cases b) (auto simp: exchange_outside exchange_type)
qed simp

lemma open_chk_abs:
  assumes S: "x \<notin> denv_support P \<union> free_type_names e \<union> free_term_names e \<union> ftvar_in_typ A \<union> ftvar_in_typ B"
  assumes D: "d_chk_inf ((x,dbind_typ A)#P) (open_exp_wrt_exp e (exp_var_f x)) typingmode__chk B"
  obtains L where "\<forall>y. y \<notin> set L \<longrightarrow> d_chk_inf ((y,dbind_typ A)#P) (open_exp_wrt_exp e (exp_var_f y)) typingmode__chk B"
proof -
  have Fin: "finite (denv_support P \<union> free_type_names e \<union> free_term_names e \<union> ftvar_in_typ A \<union> ftvar_in_typ B)" by simp
  obtain L where L: "set L = denv_support P \<union> free_type_names e \<union> free_term_names e \<union> ftvar_in_typ A \<union> ftvar_in_typ B"
    using finite_list[OF Fin] by blast
  show thesis
  proof (rule that, intro allI impI)
    fix y assume "y \<notin> set L"
    with L S d_chk_inf_rename[OF D exchange_bij[of x y]]
    show "d_chk_inf ((y,dbind_typ A)#P) (open_exp_wrt_exp e (exp_var_f y)) typingmode__chk B"
      by (simp add: inst_rename_open exchange_type exchange_exp exchange_env)
  qed
qed

lemma open_chk_tabs:
  assumes S: "x \<notin> denv_support P \<union> free_type_names e \<union> free_term_names e \<union> ftvar_in_typ A"
  assumes D: "d_chk_inf ((x,dbind_tvar_empty)#P) (open_exp_wrt_typ e (typ_var_f x)) typingmode__chk (open_typ_wrt_typ A (typ_var_f x))"
  assumes W: "d_wf_typ P (typ_all A)"
  shows "d_chk_inf P (exp_tabs (exp_anno e A)) typingmode__inf (typ_all A)"
proof -
  have Fin: "finite (denv_support P \<union> free_type_names e \<union> free_term_names e \<union> ftvar_in_typ A)" by simp
  obtain L where L: "set L = denv_support P \<union> free_type_names e \<union> free_term_names e \<union> ftvar_in_typ A"
    using finite_list[OF Fin] by blast
  show ?thesis
  proof (rule d_chk_inf.d_chk_inf__inf_tabs[where L=L], intro allI impI)
    fix y assume "y \<notin> set L"
    then show "s_in y (open_typ_wrt_typ A (typ_var_f y))" using L W
      by (auto intro: scoped_type_at_all_strong simp: d_wf_typ_scoped)
  next
    show "\<forall>y. y \<notin> set L \<longrightarrow> d_chk_inf ((y,dbind_tvar_empty)#P) (open_exp_wrt_typ e (typ_var_f y))
         typingmode__chk (open_typ_wrt_typ A (typ_var_f y))"
    proof (intro allI impI)
      fix y assume "y \<notin> set L"
      with L S d_chk_inf_rename[OF D exchange_bij[of x y]]
      show "d_chk_inf ((y,dbind_tvar_empty)#P) (open_exp_wrt_typ e (typ_var_f y))
         typingmode__chk (open_typ_wrt_typ A (typ_var_f y))"
        by (simp add: inst_rename_open exchange_type exchange_exp exchange_env)
    qed
  qed
qed

lemma open_sub_all:
  assumes S: "x \<notin> denv_support P \<union> ftvar_in_typ A \<union> ftvar_in_typ B"
  assumes D: "d_sub ((x,dbind_stvar_empty)#P) (open_typ_wrt_typ A (typ_var_f x)) (open_typ_wrt_typ B (typ_var_f x))"
  assumes W: "d_wf_typ P (typ_all A)" "d_wf_typ P (typ_all B)"
  shows "d_sub P (typ_all A) (typ_all B)"
proof -
  have Fin: "finite (denv_support P \<union> ftvar_in_typ A \<union> ftvar_in_typ B)" by simp
  obtain L where L: "set L = denv_support P \<union> ftvar_in_typ A \<union> ftvar_in_typ B"
    using finite_list[OF Fin] by blast
  have A: "\<forall>y. y \<notin> set L \<longrightarrow> s_in y (open_typ_wrt_typ A (typ_var_f y))"
    and B: "\<forall>y. y \<notin> set L \<longrightarrow> s_in y (open_typ_wrt_typ B (typ_var_f y))"
    using W L by (auto intro: scoped_type_at_all_strong simp: d_wf_typ_scoped)
  show ?thesis
  proof (rule d_sub.d_sub__all[OF A B], intro allI impI)
    fix y assume "y \<notin> set L"
    with L S d_sub_rename[OF D exchange_bij[of x y]]
    show "d_sub ((y,dbind_stvar_empty)#P) (open_typ_wrt_typ A (typ_var_f y)) (open_typ_wrt_typ B (typ_var_f y))"
      by (simp add: inst_rename_open exchange_type exchange_env)
  qed
qed

lemma open_sub_left:
  assumes "d_wf_typ P (typ_all A)" "d_wneq_all P B" "d_mono_typ P T" "d_sub P (open_typ_wrt_typ A T) B"
  shows "d_sub P (typ_all A) B"
  using assms by (auto elim!: d_wf_typ.cases intro: d_sub.d_sub__alll)

lemma sound_substitution:
  assumes W: "wf_worklist G" and X: "X \<in> wexistentials G"
  assumes M: "a_mono_typ (awl_to_aenv G) A" and O: "X \<notin> ftvar_in_typ A"
  assumes E: "ftvar_in_typ A \<subseteq> wexistentials G"
  assumes IH: "\<And>H S. aworklist_subst G X A H S \<Longrightarrow> wf_worklist (awl_app (subst_typ_in_aworklist A X S) H) \<Longrightarrow>
    sound_wl (awl_app (subst_typ_in_aworklist A X S) H)"
  obtains f where "admissible f G" "trace_valid (erase_worklist f G)" "f X = inst_type f A"
proof -
  obtain H S where R: "aworklist_subst G X A H S"
    using aworklist_subst_exists[OF W X M O fixed_after_existential[OF W E]] by blast
  obtain f where V: "admissible f (awl_app (subst_typ_in_aworklist A X S) H)"
    "trace_valid (erase_worklist f (awl_app (subst_typ_in_aworklist A X S) H))"
    using IH[OF R aworklist_subst_wf[OF R W M O]] by blast
  show thesis
    apply (rule that[of "f(X := inst_type f A)"])
    using aworklist_subst_back[OF R W M O V(1)] V(2) by auto
qed

lemma inst_reflexive_var:
  assumes F: "admissible f G" and X: "X \<in> tys G"
  shows "d_sub (inst_env f G) (f X) (f X)"
proof -
  have V: "valuation_at f G" and W: "d_wf_env (inst_env f G)" using F inst_env_wf[OF F] by auto
  show ?thesis
  proof (cases "X \<in> wexistentials G")
    case True
    show ?thesis using valuation_mono[OF V True] W by (rule mono_sub_refl)
  next
    case False
    have E: "f X = typ_var_f X"
      using X False a_type_names_decomp[of G] by (intro valuation_right[OF V]) blast
    have "d_wf_typ (inst_env f G) (f X)" using valuation_scope[OF V X] by (simp add: d_wf_typ_scoped)
    with W E show ?thesis by (auto intro: d_sub.d_sub__tvar)
  qed
qed

lemma sound_open_body:
  assumes S: "scoped_exp_at 0 1 (tys G) (tms G) e"
  assumes F: "admissible f (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A))
                                   (work_check (open_exp_wrt_exp e (exp_var_f x)) B))"
  assumes T: "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A))
                                   (work_check (open_exp_wrt_exp e (exp_var_f x)) B)))"
  assumes B: "scoped_type_at 0 (tys G) B"
  obtains L where "\<forall>y. y \<notin> set L \<longrightarrow>
    d_chk_inf ((y,dbind_typ (inst_type f A))#inst_env f G) (open_exp_wrt_exp (inst_exp f id e) (exp_var_f y)) typingmode__chk (inst_type f B)"
proof -
  have V: "admissible f G" and A: "scoped_type_at 0 (tys G) A" and X: "x \<notin> wdom G" using F by simp_all
  have Fresh: "x \<notin> denv_support (inst_env f G) \<union> free_type_names (inst_exp f id e) \<union>
    free_term_names (inst_exp f id e) \<union> ftvar_in_typ (inst_type f A) \<union> ftvar_in_typ (inst_type f B)"
    using X inst_env_support[OF V] inst_exp_dom[OF V S] inst_type_dom[OF V A] inst_type_dom[OF V B] by blast
  have P: "d_chk_inf ((x,dbind_typ (inst_type f A))#inst_env f G)
    (open_exp_wrt_exp (inst_exp f id e) (exp_var_f x)) typingmode__chk (inst_type f B)"
    using T by (simp add: inst_exp_open_exp)
  show thesis by (rule open_chk_abs[OF Fresh P that])
qed

lemma sound_check_abs:
  assumes W: "wf_worklist (aworklist_cons_work G (work_check (exp_abs e) C))"
  assumes Shape: "C = typ_arrow A B \<or> (C = typ_top \<and> A = typ_bot \<and> B = typ_top)"
  assumes IH: "\<And>x. x \<notin> set L \<Longrightarrow>
    wf_worklist (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A))
                (work_check (open_exp_wrt_exp e (exp_var_f x)) B))
    \<Longrightarrow> sound_wl (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A))
                (work_check (open_exp_wrt_exp e (exp_var_f x)) B))"
  shows "sound_wl (aworklist_cons_work G (work_check (exp_abs e) C))"
proof -
  obtain x where X: "x \<notin> wdom G" "x \<notin> set L"
    using finite_list_avoid[of "wdom G" L] by auto
  let ?J = "aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A))
                (work_check (open_exp_wrt_exp e (exp_var_f x)) B)"
  have WJ: "wf_worklist ?J" using X W Shape by (auto intro: scoped_exp_open_exp_fresh)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using IH[OF X(2) WJ] by blast
  have V: "admissible f G" using F by simp
  have S: "scoped_exp_at 0 1 (tys G) (tms G) e" "scoped_type_at 0 (tys G) B" "scoped_type_at 0 (tys G) A"
    using W Shape by auto
  obtain N where H: "\<forall>y. y \<notin> set N \<longrightarrow> d_chk_inf
    ((y,dbind_typ (inst_type f A))#inst_env f G) (open_exp_wrt_exp (inst_exp f id e) (exp_var_f y)) typingmode__chk (inst_type f B)"
    by (rule sound_open_body[OF S(1) F S(2)])
  have "d_chk_inf (inst_env f G) (exp_abs (inst_exp f id e)) typingmode__chk (inst_type f C)"
    using Shape d_chk_inf.d_chk_inf__chk_abs[OF inst_type_wf[OF V S(3)] H] H
    by (auto intro: d_chk_inf.d_chk_inf__chk_abstop[where L=N])
  then show ?thesis using V F W by (intro exI[where x=f]) simp
qed

lemma arrow_infabsE:
  "d_infabs P (typ_arrow A B) C D \<Longrightarrow> (C = A \<Longrightarrow> D = B \<Longrightarrow> Q) \<Longrightarrow> Q"
  by (cases rule: d_infabs.cases) auto

lemma a_wl_red_sound:
  "a_wl_red G \<Longrightarrow> wf_worklist G \<Longrightarrow> sound_wl G"
proof (induction rule: a_wl_red.induct)
  case a_wl_red__empty
  then show ?case by (intro exI[where x=typ_var_f]) simp
next
  case a_wl_red__gc_var
  then show ?case by (metis sound_gc wf_worklist.simps(2))

next
  case (a_wl_red__sub_top G B1)
  have W: "wf_worklist G" using a_wl_red__sub_top.prems a_wl_red__sub_top.hyps by (auto )
  obtain f where D: "admissible f G" "trace_valid (erase_worklist f G)"
    using a_wl_red__sub_top.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_top.prems a_wl_red__sub_top.hyps
    by (auto intro: TW d_sub.d_sub__top)

next
  case (a_wl_red__sub_bot G A)
  have W: "wf_worklist G" using a_wl_red__sub_bot.prems a_wl_red__sub_bot.hyps by (auto )
  obtain f where D: "admissible f G" "trace_valid (erase_worklist f G)"
    using a_wl_red__sub_bot.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_bot.prems a_wl_red__sub_bot.hyps
    by (auto intro: TW d_sub.d_sub__bot)

next
  case (a_wl_red__sub_unit G)
  have W: "wf_worklist G" using a_wl_red__sub_unit.prems a_wl_red__sub_unit.hyps by (auto )
  obtain f where D: "admissible f G" "trace_valid (erase_worklist f G)"
    using a_wl_red__sub_unit.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_unit.prems a_wl_red__sub_unit.hyps
    by (auto intro: TW d_sub.d_sub__unit)

next
  case (a_wl_red__sub_tvar G X)
  have W: "wf_worklist G" using a_wl_red__sub_tvar.prems a_wl_red__sub_tvar.hyps by (auto )
  obtain f where D: "admissible f G" "trace_valid (erase_worklist f G)"
    using a_wl_red__sub_tvar.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_tvar.prems a_wl_red__sub_tvar.hyps
    by (auto intro: TW inst_reflexive_var[OF V])

next
  case (a_wl_red__subarrow G A1 B1 B2 A2)
  have W: "wf_worklist (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub B2 A2))" using a_wl_red__subarrow.prems a_wl_red__subarrow.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub B2 A2))" "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub B2 A2)))"
    using a_wl_red__subarrow.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__subarrow.prems a_wl_red__subarrow.hyps
    by (auto intro: TW d_sub.d_sub__arrow)

next
  case (a_wl_red__sub_alll G B L A)
  obtain x where X: "x \<notin> wdom G" "x \<notin> set L"
    using finite_list_avoid[of "wdom G" L] by auto
  let ?H = "aworklist_cons_var G x abind_etvar_empty"
  let ?J = "aworklist_cons_work ?H (work_sub (open_typ_wrt_typ A (typ_var_f x)) B)"
  have W: "wf_worklist ?J" using a_wl_red__sub_alll.prems X
    by (auto intro: scoped_type_at_open scoped_type_at_mono)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using X(2) a_wl_red__sub_alll.IH W by blast
  have V: "admissible f G" using F by simp
  have A: "d_wf_typ (inst_env f G) (typ_all (inst_type f A))"
    using a_wl_red__sub_alll.prems by (auto intro: inst_all_wf[OF V, simplified])
  have B: "d_wneq_all (inst_env f G) (inst_type f B)"
    using F a_wl_red__sub_alll.hyps by (auto intro: inst_wneq)
  have M: "d_mono_typ (inst_env f G) (f x)" using F by (simp add: d_mono_characterization)
  have P: "d_sub (inst_env f G) (open_typ_wrt_typ (inst_type f A) (f x)) (inst_type f B)"
    using F by (simp add: inst_type_open)
  show ?case using V F a_wl_red__sub_alll.prems open_sub_left[OF A B M P]
    by (intro exI[where x=f]) simp

next
  case (a_wl_red__sub_all L G A B)
  obtain x where X: "x \<notin> wdom G" "x \<notin> set L"
    using finite_list_avoid[of "wdom G" L] by auto
  let ?H = "aworklist_cons_var G x abind_stvar_empty"
  let ?J = "aworklist_cons_work ?H (work_sub (open_typ_wrt_typ A (typ_var_f x)) (open_typ_wrt_typ B (typ_var_f x)))"
  have W: "wf_worklist ?J" using X a_wl_red__sub_all.prems
    by (auto intro: scoped_type_at_open scoped_type_at_mono)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using X(2) a_wl_red__sub_all.IH W by blast
  have V: "admissible f G" using F by simp
  have A: "scoped_type_at 1 (tys G) A" "scoped_type_at 1 (tys G) B" "strong_bound 0 A" "strong_bound 0 B"
    using a_wl_red__sub_all.prems by auto
  have S: "x \<notin> denv_support (inst_env f G) \<union> ftvar_in_typ (inst_type f A) \<union> ftvar_in_typ (inst_type f B)"
    using X(1) inst_env_support[OF V] inst_type_dom[OF V A(1)] inst_type_dom[OF V A(2)] by blast
  have D: "d_sub ((x,dbind_stvar_empty)#inst_env f G)
       (open_typ_wrt_typ (inst_type f A) (typ_var_f x)) (open_typ_wrt_typ (inst_type f B) (typ_var_f x))"
    using F by (simp add: inst_type_open)
  have "d_sub (inst_env f G) (typ_all (inst_type f A)) (typ_all (inst_type f B))"
    by (rule open_sub_all[OF S D]) (use A in \<open>auto intro: inst_all_wf[OF V, simplified]\<close>)
  then show ?case using V F a_wl_red__sub_all.prems
    by (intro exI[where x=f]) simp

next
  case (a_wl_red__sub_arrow1 X G A B L)
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain u v where N: "u \<notin> wdom G \<union> set L" "v \<notin> insert u (wdom G \<union> set L)"
    by (rule fresh_for_two[OF Fin])
  let ?I = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
  let ?C = "typ_arrow (typ_var_f u) (typ_var_f v)"
  let ?J = "aworklist_cons_work ?I (work_sub (typ_var_f X) (typ_arrow A B))"
  have W: "wf_worklist ?J" using N a_wl_red__sub_arrow1.prems
    by (auto intro: scoped_type_at_mono scoped_cont_mono scoped_exp_open_exp_fresh scoped_exp_at_mono scoped_exp_open_exp_fresh[THEN scoped_exp_at_mono])
  have X: "X \<in> wexistentials G" "X \<notin> ftvar_in_typ ?C"
    using N a_wl_red__sub_arrow1.hyps by (auto simp: existential_names_def dest: bound_name_in_dom)
  have M: "a_mono_typ (awl_to_aenv ?J) ?C" by (simp add: a_mono_characterization)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)" "f X = inst_type f ?C"
    apply (rule sound_substitution[OF W _ M X(2)])
    using X N a_wl_red__sub_arrow1.IH by auto
  show ?case using F a_wl_red__sub_arrow1.prems by (intro exI[where x=f]) simp

next
  case (a_wl_red__sub_arrow2 X G A B L)
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain u v where N: "u \<notin> wdom G \<union> set L" "v \<notin> insert u (wdom G \<union> set L)"
    by (rule fresh_for_two[OF Fin])
  let ?I = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
  let ?C = "typ_arrow (typ_var_f u) (typ_var_f v)"
  let ?J = "aworklist_cons_work ?I (work_sub (typ_arrow A B) (typ_var_f X))"
  have W: "wf_worklist ?J" using N a_wl_red__sub_arrow2.prems
    by (auto intro: scoped_type_at_mono scoped_cont_mono scoped_exp_open_exp_fresh scoped_exp_at_mono scoped_exp_open_exp_fresh[THEN scoped_exp_at_mono])
  have X: "X \<in> wexistentials G" "X \<notin> ftvar_in_typ ?C"
    using N a_wl_red__sub_arrow2.hyps by (auto simp: existential_names_def dest: bound_name_in_dom)
  have M: "a_mono_typ (awl_to_aenv ?J) ?C" by (simp add: a_mono_characterization)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)" "f X = inst_type f ?C"
    apply (rule sound_substitution[OF W _ M X(2)])
    using X N a_wl_red__sub_arrow2.IH by auto
  show ?case using F a_wl_red__sub_arrow2.prems by (intro exI[where x=f]) simp

next
  case (a_wl_red__sub_etvarmono1 X G A H S)
  let ?J = "awl_app (subst_typ_in_aworklist A X S) H"
  have W: "wf_worklist G" using a_wl_red__sub_etvarmono1.prems by simp
  have R: "aworklist_subst G X A H S" and M: "a_mono_typ (awl_to_aenv G) A" and O: "X \<notin> ftvar_in_typ A"
    using a_wl_red__sub_etvarmono1.hyps by auto
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using a_wl_red__sub_etvarmono1.IH[OF aworklist_subst_wf[OF R W M O]] by blast
  let ?g = "f(X := inst_type f A)"
  have B: "admissible ?g G" "trace_valid (erase_worklist ?g G)" "?g X = inst_type ?g A"
    using F aworklist_subst_back[OF R W M O F(1)] by simp_all
  have V: "valuation_at ?g G" and E: "d_wf_env (inst_env ?g G)"
    using B(1) inst_env_wf[OF B(1)] by auto
  show ?case
    using B a_wl_red__sub_etvarmono1.prems mono_sub_refl[OF inst_mono[OF V M] E]
    by (intro exI[where x="?g"]) (simp add: fun_upd_def)

next
  case (a_wl_red__sub_etvarmono2 X G A H S)
  let ?J = "awl_app (subst_typ_in_aworklist A X S) H"
  have W: "wf_worklist G" using a_wl_red__sub_etvarmono2.prems by simp
  have R: "aworklist_subst G X A H S" and M: "a_mono_typ (awl_to_aenv G) A" and O: "X \<notin> ftvar_in_typ A"
    using a_wl_red__sub_etvarmono2.hyps by auto
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using a_wl_red__sub_etvarmono2.IH[OF aworklist_subst_wf[OF R W M O]] by blast
  let ?g = "f(X := inst_type f A)"
  have B: "admissible ?g G" "trace_valid (erase_worklist ?g G)" "?g X = inst_type ?g A"
    using F aworklist_subst_back[OF R W M O F(1)] by simp_all
  have V: "valuation_at ?g G" and E: "d_wf_env (inst_env ?g G)"
    using B(1) inst_env_wf[OF B(1)] by auto
  show ?case
    using B a_wl_red__sub_etvarmono2.prems mono_sub_refl[OF inst_mono[OF V M] E]
    by (intro exI[where x="?g"]) (simp add: fun_upd_def)

next
  case (a_wl_red__sub_intersection1 G A1 B1 B2)
  have W: "wf_worklist (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub A1 B2))" using a_wl_red__sub_intersection1.prems a_wl_red__sub_intersection1.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub A1 B2))" "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_work G (work_sub A1 B1)) (work_sub A1 B2)))"
    using a_wl_red__sub_intersection1.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_intersection1.prems a_wl_red__sub_intersection1.hyps
    by (auto intro: TW d_sub.d_sub__intersection1)

next
  case (a_wl_red__sub_intersection2 G B1 A1 B2)
  have W: "wf_worklist (aworklist_cons_work G (work_sub B1 A1))" using a_wl_red__sub_intersection2.prems a_wl_red__sub_intersection2.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_sub B1 A1))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_sub B1 A1)))"
    using a_wl_red__sub_intersection2.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_intersection2.prems a_wl_red__sub_intersection2.hyps
    by (auto intro: TW d_sub.d_sub__intersection2)

next
  case (a_wl_red__sub_intersection3 G B2 A1 B1)
  have W: "wf_worklist (aworklist_cons_work G (work_sub B2 A1))" using a_wl_red__sub_intersection3.prems a_wl_red__sub_intersection3.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_sub B2 A1))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_sub B2 A1)))"
    using a_wl_red__sub_intersection3.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_intersection3.prems a_wl_red__sub_intersection3.hyps
    by (auto intro: TW d_sub.d_sub__intersection3)

next
  case (a_wl_red__sub_union1 G B1 A1 A2)
  have W: "wf_worklist (aworklist_cons_work G (work_sub B1 A1))" using a_wl_red__sub_union1.prems a_wl_red__sub_union1.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_sub B1 A1))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_sub B1 A1)))"
    using a_wl_red__sub_union1.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_union1.prems a_wl_red__sub_union1.hyps
    by (auto intro: TW d_sub.d_sub__union1)

next
  case (a_wl_red__sub_union2 G B1 A2 A1)
  have W: "wf_worklist (aworklist_cons_work G (work_sub B1 A2))" using a_wl_red__sub_union2.prems a_wl_red__sub_union2.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_sub B1 A2))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_sub B1 A2)))"
    using a_wl_red__sub_union2.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_union2.prems a_wl_red__sub_union2.hyps
    by (auto intro: TW d_sub.d_sub__union2)

next
  case (a_wl_red__sub_union3 G B1 A1 B2)
  have W: "wf_worklist (aworklist_cons_work (aworklist_cons_work G (work_sub B1 A1)) (work_sub B2 A1))" using a_wl_red__sub_union3.prems a_wl_red__sub_union3.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work (aworklist_cons_work G (work_sub B1 A1)) (work_sub B2 A1))" "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_work G (work_sub B1 A1)) (work_sub B2 A1)))"
    using a_wl_red__sub_union3.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__sub_union3.prems a_wl_red__sub_union3.hyps
    by (auto intro: TW d_sub.d_sub__union3)

next
  case (a_wl_red__chk_sub G e A1)
  have W: "wf_worklist (aworklist_cons_work G (work_infer e (conts_sub A1)))" using a_wl_red__chk_sub.prems a_wl_red__chk_sub.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infer e (conts_sub A1)))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infer e (conts_sub A1))))"
    using a_wl_red__chk_sub.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__chk_sub.prems a_wl_red__chk_sub.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__chk_sub)

next
  case (a_wl_red__chk_absarrow L G A e B)
  show ?case
    apply (rule sound_check_abs[OF a_wl_red__chk_absarrow.prems, where L=L])
    using a_wl_red__chk_absarrow.IH by auto

next
  case (a_wl_red__chk_absetvar X G L e)
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain x u v where N: "x \<notin> wdom G \<union> set L" "u \<notin> insert x (wdom G \<union> set L)"
    "v \<notin> insert u (insert x (wdom G \<union> set L))"
    by (rule fresh_for_three[OF Fin])
  let ?I = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
  let ?C = "typ_arrow (typ_var_f u) (typ_var_f v)"
  let ?J = "aworklist_cons_work (aworklist_cons_var ?I x (abind_var_typ (typ_var_f u))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f v))"
  have W: "wf_worklist ?J" using N a_wl_red__chk_absetvar.prems
    by (auto intro: scoped_type_at_mono scoped_cont_mono scoped_exp_open_exp_fresh scoped_exp_at_mono scoped_exp_open_exp_fresh[THEN scoped_exp_at_mono])
  have X: "X \<in> wexistentials G" "X \<notin> ftvar_in_typ ?C"
    using N a_wl_red__chk_absetvar.hyps by (auto simp: existential_names_def dest: bound_name_in_dom)
  have M: "a_mono_typ (awl_to_aenv ?J) ?C" by (simp add: a_mono_characterization)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)" "f X = inst_type f ?C"
    apply (rule sound_substitution[OF W _ M X(2)])
    using X N a_wl_red__chk_absetvar.IH by auto
  have S: "scoped_exp_at 0 1 (tys ?I) (tms ?I) e"
    using a_wl_red__chk_absetvar.prems by (auto intro: scoped_exp_at_mono)
  obtain L0 where H: "\<forall>y. y \<notin> set L0 \<longrightarrow> d_chk_inf ((y,dbind_typ (f u))#inst_env f G)
       (open_exp_wrt_exp (inst_exp f id e) (exp_var_f y)) typingmode__chk (f v)"
    using sound_open_body[OF S F(1,2), simplified] by blast
  have A: "d_wf_typ (inst_env f G) (f u)"
    using F by (auto intro: mono_d_wf simp: d_mono_characterization d_wf_typ_scoped intro!: mono_scoped)
  show ?case using F a_wl_red__chk_absetvar.prems d_chk_inf.d_chk_inf__chk_abs[OF A H]
    by (intro exI[where x=f]) simp

next
  case (a_wl_red__chk_abstop L G e)
  show ?case
    apply (rule sound_check_abs[OF a_wl_red__chk_abstop.prems, where L=L and A=typ_bot and B=typ_top])
    using a_wl_red__chk_abstop.IH by auto

next
  case (a_wl_red__chk_inter G e A1 A2)
  have W: "wf_worklist (aworklist_cons_work (aworklist_cons_work G (work_check e A1)) (work_check e A2))" using a_wl_red__chk_inter.prems a_wl_red__chk_inter.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work (aworklist_cons_work G (work_check e A1)) (work_check e A2))" "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_work G (work_check e A1)) (work_check e A2)))"
    using a_wl_red__chk_inter.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__chk_inter.prems a_wl_red__chk_inter.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__chk_inter)

next
  case (a_wl_red__chk_union1 G e A1 A2)
  have W: "wf_worklist (aworklist_cons_work G (work_check e A1))" using a_wl_red__chk_union1.prems a_wl_red__chk_union1.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_check e A1))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_check e A1)))"
    using a_wl_red__chk_union1.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__chk_union1.prems a_wl_red__chk_union1.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__chk_union1)

next
  case (a_wl_red__chk_union2 G e A2 A1)
  have W: "wf_worklist (aworklist_cons_work G (work_check e A2))" using a_wl_red__chk_union2.prems a_wl_red__chk_union2.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_check e A2))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_check e A2)))"
    using a_wl_red__chk_union2.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__chk_union2.prems a_wl_red__chk_union2.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__chk_union2)

next
  case (a_wl_red__inf_var x A G cs)
  have W: "wf_worklist (aworklist_cons_work G (work_applys cs A))" using a_wl_red__inf_var.prems a_wl_red__inf_var.hyps by (auto intro: wf_binding_type)
  obtain f where D: "admissible f (aworklist_cons_work G (work_applys cs A))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applys cs A)))"
    using a_wl_red__inf_var.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inf_var.prems a_wl_red__inf_var.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__inf_var inst_env_bind)

next
  case (a_wl_red__inf_anno G cs A e)
  have W: "wf_worklist (aworklist_cons_work (aworklist_cons_work G (work_applys cs A)) (work_check e A))" using a_wl_red__inf_anno.prems a_wl_red__inf_anno.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work (aworklist_cons_work G (work_applys cs A)) (work_check e A))" "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_work G (work_applys cs A)) (work_check e A)))"
    using a_wl_red__inf_anno.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inf_anno.prems a_wl_red__inf_anno.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__inf_anno)

next
  case (a_wl_red__inf_tabs L G k A e)
  obtain x where X: "x \<notin> wdom G" "x \<notin> set L"
    using finite_list_avoid[of "wdom G" L] by auto
  let ?H = "aworklist_cons_work G (work_applys k (typ_all A))"
  let ?J = "aworklist_cons_work (aworklist_cons_var ?H x abind_tvar_empty)
    (work_check (open_exp_wrt_typ e (typ_var_f x)) (open_typ_wrt_typ A (typ_var_f x)))"
  have W: "wf_worklist ?J" using X a_wl_red__inf_tabs.prems
    by (auto intro: scoped_exp_open_typ_fresh scoped_type_at_open scoped_type_at_mono)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using X(2) a_wl_red__inf_tabs.IH W by blast
  have V: "admissible f G" using F by simp
  have A: "scoped_type_at 1 (tys G) A" "strong_bound 0 A" "scoped_exp_at 1 0 (tys G) (tms G) e"
    using a_wl_red__inf_tabs.prems by auto
  have S: "x \<notin> denv_support (inst_env f G) \<union> free_type_names (inst_exp f id e) \<union> free_term_names (inst_exp f id e) \<union> ftvar_in_typ (inst_type f A)"
    using X(1) inst_env_support[OF V] inst_type_dom[OF V A(1)] inst_exp_dom[OF V A(3)] by blast
  have D: "d_chk_inf ((x,dbind_tvar_empty)#inst_env f G)
     (open_exp_wrt_typ (inst_exp f id e) (typ_var_f x)) typingmode__chk
     (open_typ_wrt_typ (inst_type f A) (typ_var_f x))"
    using F by (simp add: inst_type_open inst_exp_open_typ)
  have "d_chk_inf (inst_env f G) (exp_tabs (exp_anno (inst_exp f id e) (inst_type f A))) typingmode__inf (typ_all (inst_type f A))"
    by (rule open_chk_tabs[OF S D]) (use A in \<open>auto intro: inst_all_wf[OF V, simplified]\<close>)
  then show ?case using V F a_wl_red__inf_tabs.prems
    by (intro exI[where x=f]) auto

next
  case (a_wl_red__inf_abs_mono L G k e)
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain x u v where N: "x \<notin> wdom G \<union> set L" "u \<notin> insert x (wdom G \<union> set L)"
    "v \<notin> insert u (insert x (wdom G \<union> set L))"
    by (rule fresh_for_three[OF Fin])
  let ?I = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
  let ?H = "aworklist_cons_work ?I (work_applys k (typ_arrow (typ_var_f u) (typ_var_f v)))"
  let ?J = "aworklist_cons_work (aworklist_cons_var ?H x (abind_var_typ (typ_var_f u)))
              (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f v))"
  have W: "wf_worklist ?J" using N a_wl_red__inf_abs_mono.prems
    by (auto intro: scoped_type_at_mono scoped_cont_mono scoped_exp_open_exp_fresh scoped_exp_at_mono scoped_exp_open_exp_fresh[THEN scoped_exp_at_mono])
  have R0: "sound_wl ?J" using a_wl_red__inf_abs_mono.IH[rule_format, of x u v] N W by blast
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using R0 by blast
  have S: "scoped_exp_at 0 1 (tys ?H) (tms ?H) e" "scoped_type_at 0 (tys ?H) (typ_var_f v)"
    using a_wl_red__inf_abs_mono.prems by (auto intro: scoped_exp_at_mono)
  obtain L0 where H: "\<forall>y. y \<notin> set L0 \<longrightarrow> d_chk_inf ((y,dbind_typ (f u))#inst_env f G)
       (open_exp_wrt_exp (inst_exp f id e) (exp_var_f y)) typingmode__chk (f v)"
    using sound_open_body[OF S(1) F S(2), simplified] by blast
  have V: "valuation_at f ?I" using F by simp
  have M: "d_mono_typ (inst_env f G) (typ_arrow (f u) (f v))"
    using valuation_mono[OF V, of u] valuation_mono[OF V, of v]
    by (auto intro: d_mono_typ.d_mono_typ__arrow)
  have "d_chk_inf (inst_env f G) (exp_abs (inst_exp f id e)) typingmode__inf (typ_arrow (f u) (f v))"
    by (rule d_chk_inf.d_chk_inf__inf_abs_mono[OF M H])
  then show ?case using F a_wl_red__inf_abs_mono.prems
    by (intro exI[where x=f]) auto

next
  case (a_wl_red__inf_unit G cs)
  have W: "wf_worklist (aworklist_cons_work G (work_applys cs typ_unit))" using a_wl_red__inf_unit.prems a_wl_red__inf_unit.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_applys cs typ_unit))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applys cs typ_unit)))"
    using a_wl_red__inf_unit.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inf_unit.prems a_wl_red__inf_unit.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__inf_unit)

next
  case (a_wl_red__inf_app G e1 e2 cs)
  have W: "wf_worklist (aworklist_cons_work G (work_infer e1 ( (conts_infabs ( (contd_infapp e2 cs) ) ) ) ))" using a_wl_red__inf_app.prems a_wl_red__inf_app.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infer e1 ( (conts_infabs ( (contd_infapp e2 cs) ) ) ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infer e1 ( (conts_infabs ( (contd_infapp e2 cs) ) ) ) )))"
    using a_wl_red__inf_app.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inf_app.prems a_wl_red__inf_app.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__inf_app)

next
  case (a_wl_red__infapp G cs B e A)
  have W: "wf_worklist (aworklist_cons_work (aworklist_cons_work G (work_applys cs B) ) (work_check e A))" using a_wl_red__infapp.prems a_wl_red__infapp.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work (aworklist_cons_work G (work_applys cs B) ) (work_check e A))" "trace_valid (erase_worklist f (aworklist_cons_work (aworklist_cons_work G (work_applys cs B) ) (work_check e A)))"
    using a_wl_red__infapp.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infapp.prems a_wl_red__infapp.hyps
    by (auto intro: TW )

next
  case (a_wl_red__infabs_arr G cd A B)
  have W: "wf_worklist (aworklist_cons_work G (work_applyd cd A B))" using a_wl_red__infabs_arr.prems a_wl_red__infabs_arr.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_applyd cd A B))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applyd cd A B)))"
    using a_wl_red__infabs_arr.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infabs_arr.prems a_wl_red__infabs_arr.hyps
    by (auto intro: TW d_infabs.d_infabs__arr)

next
  case (a_wl_red__infabs_bot G cd)
  have W: "wf_worklist (aworklist_cons_work G (work_infabs (typ_arrow typ_top typ_bot) cd))" using a_wl_red__infabs_bot.prems a_wl_red__infabs_bot.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infabs (typ_arrow typ_top typ_bot) cd))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infabs (typ_arrow typ_top typ_bot) cd)))"
    using a_wl_red__infabs_bot.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infabs_bot.prems a_wl_red__infabs_bot.hyps
    by (auto intro: TW d_infabs.d_infabs__bot elim!: arrow_infabsE)

next
  case (a_wl_red__infabs_all L G A k)
  obtain x where X: "x \<notin> wdom G" "x \<notin> set L"
    using finite_list_avoid[of "wdom G" L] by auto
  let ?H = "aworklist_cons_var G x abind_etvar_empty"
  let ?J = "aworklist_cons_work ?H (work_infabs (open_typ_wrt_typ A (typ_var_f x)) k)"
  have W: "wf_worklist ?J" using X a_wl_red__infabs_all.prems
    by (auto intro: scoped_type_at_open scoped_type_at_mono scoped_cont_mono)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)"
    using X(2) a_wl_red__infabs_all.IH W by blast
  have V: "admissible f G" using F by simp
  have M: "d_mono_typ (inst_env f G) (f x)" using F by (simp add: d_mono_characterization)
  show ?case
    apply (intro exI[where x=f])
    using V F M a_wl_red__infabs_all.prems
    by (auto simp: inst_type_open intro: d_infabs.d_infabs__all inst_all_wf[OF V, simplified])

next
  case (a_wl_red__infabs_inter1 G A1 cd A2)
  have W: "wf_worklist (aworklist_cons_work G (work_infabs A1 cd))" using a_wl_red__infabs_inter1.prems a_wl_red__infabs_inter1.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infabs A1 cd))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infabs A1 cd)))"
    using a_wl_red__infabs_inter1.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infabs_inter1.prems a_wl_red__infabs_inter1.hyps
    by (auto intro: TW d_infabs.d_infabs__intersection1)

next
  case (a_wl_red__infabs_inter2 G A2 cd A1)
  have W: "wf_worklist (aworklist_cons_work G (work_infabs A2 cd))" using a_wl_red__infabs_inter2.prems a_wl_red__infabs_inter2.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infabs A2 cd))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infabs A2 cd)))"
    using a_wl_red__infabs_inter2.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infabs_inter2.prems a_wl_red__infabs_inter2.hyps
    by (auto intro: TW d_infabs.d_infabs__intersection2)

next
  case (a_wl_red__infabs_union G A1 A2 cd)
  have W: "wf_worklist (aworklist_cons_work G (work_infabs A1 ( (contd_infabsunion A2 cd) ) ))" using a_wl_red__infabs_union.prems a_wl_red__infabs_union.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infabs A1 ( (contd_infabsunion A2 cd) ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infabs A1 ( (contd_infabsunion A2 cd) ) )))"
    using a_wl_red__infabs_union.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infabs_union.prems a_wl_red__infabs_union.hyps
    by (auto intro: TW d_infabs.d_infabs__union)

next
  case (a_wl_red__infabsunion G A2 B1 C1 cd)
  have W: "wf_worklist (aworklist_cons_work G (work_infabs A2 ( (contd_unioninfabs B1 C1 cd) ) ))" using a_wl_red__infabsunion.prems a_wl_red__infabsunion.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infabs A2 ( (contd_unioninfabs B1 C1 cd) ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infabs A2 ( (contd_unioninfabs B1 C1 cd) ) )))"
    using a_wl_red__infabsunion.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__infabsunion.prems a_wl_red__infabsunion.hyps
    by (auto intro: TW )

next
  case (a_wl_red__unioninfabs G cd B1 B2 C1 C2)
  have W: "wf_worklist (aworklist_cons_work G (work_applyd cd (typ_intersection B1 B2) ( (typ_union C1 C2) ) ))" using a_wl_red__unioninfabs.prems a_wl_red__unioninfabs.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_applyd cd (typ_intersection B1 B2) ( (typ_union C1 C2) ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applyd cd (typ_intersection B1 B2) ( (typ_union C1 C2) ) )))"
    using a_wl_red__unioninfabs.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__unioninfabs.prems a_wl_red__unioninfabs.hyps
    by (auto intro: TW )

next
  case (a_wl_red__infabs_etvar X G L k)
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain u v where N: "u \<notin> wdom G \<union> set L" "v \<notin> insert u (wdom G \<union> set L)"
    by (rule fresh_for_two[OF Fin])
  let ?I = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
  let ?C = "typ_arrow (typ_var_f u) (typ_var_f v)"
  let ?J = "aworklist_cons_work ?I (work_infabs ?C k)"
  have W: "wf_worklist ?J" using N a_wl_red__infabs_etvar.prems
    by (auto intro: scoped_type_at_mono scoped_cont_mono scoped_exp_open_exp_fresh scoped_exp_at_mono scoped_exp_open_exp_fresh[THEN scoped_exp_at_mono])
  have X: "X \<in> wexistentials G" "X \<notin> ftvar_in_typ ?C"
    using N a_wl_red__infabs_etvar.hyps by (auto simp: existential_names_def dest: bound_name_in_dom)
  have M: "a_mono_typ (awl_to_aenv ?J) ?C" by (simp add: a_mono_characterization)
  obtain f where F: "admissible f ?J" "trace_valid (erase_worklist f ?J)" "f X = inst_type f ?C"
    apply (rule sound_substitution[OF W _ M X(2)])
    using X N a_wl_red__infabs_etvar.IH by auto
  show ?case using F a_wl_red__infabs_etvar.prems by (intro exI[where x=f]) simp

next
  case (a_wl_red__inf_tapp G e B cs)
  have W: "wf_worklist (aworklist_cons_work G (work_infer e (conts_inftapp B cs)))" using a_wl_red__inf_tapp.prems a_wl_red__inf_tapp.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_infer e (conts_inftapp B cs)))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_infer e (conts_inftapp B cs))))"
    using a_wl_red__inf_tapp.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inf_tapp.prems a_wl_red__inf_tapp.hyps
    by (auto intro: TW d_chk_inf.d_chk_inf__inf_tapp)

next
  case (a_wl_red__inftapp_all G cs A B)
  have W: "wf_worklist (aworklist_cons_work G (work_applys cs (open_typ_wrt_typ A B ) ))" using a_wl_red__inftapp_all.prems a_wl_red__inftapp_all.hyps by (auto intro: scoped_type_at_open)
  obtain f where D: "admissible f (aworklist_cons_work G (work_applys cs (open_typ_wrt_typ A B ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applys cs (open_typ_wrt_typ A B ) )))"
    using a_wl_red__inftapp_all.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inftapp_all.prems a_wl_red__inftapp_all.hyps
    by (auto intro: TW d_inftapp.d_inftapp__all inst_all_wf[OF V, simplified] simp: inst_type_open)

next
  case (a_wl_red__inftapp_bot G cs B)
  have W: "wf_worklist (aworklist_cons_work G (work_applys cs typ_bot))" using a_wl_red__inftapp_bot.prems a_wl_red__inftapp_bot.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_applys cs typ_bot))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applys cs typ_bot)))"
    using a_wl_red__inftapp_bot.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inftapp_bot.prems a_wl_red__inftapp_bot.hyps
    by (auto intro: TW d_inftapp.d_inftapp__bot)

next
  case (a_wl_red__inftapp_inter1 G A1 B cs A2)
  have W: "wf_worklist (aworklist_cons_work G (work_inftapp A1 B cs))" using a_wl_red__inftapp_inter1.prems a_wl_red__inftapp_inter1.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_inftapp A1 B cs))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_inftapp A1 B cs)))"
    using a_wl_red__inftapp_inter1.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inftapp_inter1.prems a_wl_red__inftapp_inter1.hyps
    by (auto intro: TW d_inftapp.d_inftapp__intersection1)

next
  case (a_wl_red__inftapp_inter2 G A2 B cs A1)
  have W: "wf_worklist (aworklist_cons_work G (work_inftapp A2 B cs))" using a_wl_red__inftapp_inter2.prems a_wl_red__inftapp_inter2.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_inftapp A2 B cs))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_inftapp A2 B cs)))"
    using a_wl_red__inftapp_inter2.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inftapp_inter2.prems a_wl_red__inftapp_inter2.hyps
    by (auto intro: TW d_inftapp.d_inftapp__intersection2)

next
  case (a_wl_red__inftapp_union G A1 B A2 cs)
  have W: "wf_worklist (aworklist_cons_work G (work_inftapp A1 B ( (conts_inftappunion A2 B cs) ) ))" using a_wl_red__inftapp_union.prems a_wl_red__inftapp_union.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_inftapp A1 B ( (conts_inftappunion A2 B cs) ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_inftapp A1 B ( (conts_inftappunion A2 B cs) ) )))"
    using a_wl_red__inftapp_union.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inftapp_union.prems a_wl_red__inftapp_union.hyps
    by (auto intro: TW d_inftapp.d_inftapp__union)

next
  case (a_wl_red__inftappunion G A2 B C1 cs)
  have W: "wf_worklist (aworklist_cons_work G (work_inftapp A2 B ( (conts_unioninftapp C1 cs) ) ))" using a_wl_red__inftappunion.prems a_wl_red__inftappunion.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_inftapp A2 B ( (conts_unioninftapp C1 cs) ) ))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_inftapp A2 B ( (conts_unioninftapp C1 cs) ) )))"
    using a_wl_red__inftappunion.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__inftappunion.prems a_wl_red__inftappunion.hyps
    by (auto intro: TW )

next
  case (a_wl_red__unioninftapp G cs C1 C2)
  have W: "wf_worklist (aworklist_cons_work G (work_applys cs (typ_union C1 C2)))" using a_wl_red__unioninftapp.prems a_wl_red__unioninftapp.hyps by (auto )
  obtain f where D: "admissible f (aworklist_cons_work G (work_applys cs (typ_union C1 C2)))" "trace_valid (erase_worklist f (aworklist_cons_work G (work_applys cs (typ_union C1 C2))))"
    using a_wl_red__unioninftapp.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__unioninftapp.prems a_wl_red__unioninftapp.hyps
    by (auto intro: TW )

next
  case (a_wl_red__applys cs A w G)
  have W: "wf_worklist (aworklist_cons_work G w)" using a_wl_red__applys.prems a_wl_red__applys.hyps by (auto intro: applys_properties(2)[OF a_wl_red__applys.hyps(1)])
  obtain f where D: "admissible f (aworklist_cons_work G w)" "trace_valid (erase_worklist f (aworklist_cons_work G w))"
    using a_wl_red__applys.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__applys.prems a_wl_red__applys.hyps
    by (auto simp: applys_properties(1)[OF a_wl_red__applys.hyps(1)])

next
  case (a_wl_red__applyd cd A B w G)
  have W: "wf_worklist (aworklist_cons_work G w)" using a_wl_red__applyd.prems a_wl_red__applyd.hyps by (auto intro: applyd_properties(2)[OF a_wl_red__applyd.hyps(1)])
  obtain f where D: "admissible f (aworklist_cons_work G w)" "trace_valid (erase_worklist f (aworklist_cons_work G w))"
    using a_wl_red__applyd.IH[OF W] by blast
  have V: "admissible f G" using D by simp
  have E: "d_wf_env (inst_env f G)" "wrigids G = {} \<Longrightarrow> d_wf_tenv (inst_env f G)"
    using inst_env_wf[OF V] by auto
  note TW = inst_type_wf[OF V]
  show ?case
    apply (intro exI[where x=f])
    using D E a_wl_red__applyd.prems a_wl_red__applyd.hyps
    by (auto simp: applyd_properties(1)[OF a_wl_red__applyd.hyps(1)])

qed


lemma inst_closed_type:
  assumes "scoped_type_at n {} A"
  shows "inst_type f A = A"
proof -
  have "inst_type f A = inst_type typ_var_f A"
    by (rule inst_type_scoped_cong[OF assms]) simp
  then show ?thesis by simp
qed
lemma inst_closed_exp:
  assumes "scoped_exp_at n m {} {} e"
  shows "inst_exp f id e = e"
proof -
  have "inst_exp f id e = inst_exp typ_var_f id e"
    by (rule inst_exp_scoped_cong[OF assms]) simp_all
  then show ?thesis by simp
qed
theorem a_wl_red_chk_soundness:
  "a_wf_exp [] e \<Longrightarrow> a_wf_typ [] A \<Longrightarrow>
   a_wl_red (aworklist_cons_work aworklist_empty (work_check e A)) \<Longrightarrow> d_chk_inf [] e typingmode__chk A"
proof -
  let ?G = "aworklist_cons_work aworklist_empty (work_check e A)"
  assume "a_wf_exp [] e" "a_wf_typ [] A" and R: "a_wl_red ?G"
  then have S: "scoped_exp_at 0 0 {} {} e" "scoped_type_at 0 {} A"
    using a_wf_exp_scoped[where D="[]" and e=e] by (auto simp: a_wf_typ_scoped)
  have W: "wf_worklist ?G" using S by simp
  obtain f where "trace_valid (erase_worklist f ?G)" using a_wl_red_sound[OF R W] by blast
  then show "d_chk_inf [] e typingmode__chk A" by (simp add: inst_closed_type[OF S(2)] inst_closed_exp[OF S(1)])
qed

theorem a_wl_red_inf_soundness:
  "a_wf_exp [] e \<Longrightarrow> a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))) \<Longrightarrow>
   \<exists>A. d_chk_inf [] e typingmode__inf A"
proof -
  let ?G = "aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))"
  assume E: "a_wf_exp [] e" and R: "a_wl_red ?G"
  have S: "scoped_exp_at 0 0 {} {} e" using a_wf_exp_scoped[OF E] by simp
  have W: "wf_worklist ?G" using S by simp
  obtain f where "trace_valid (erase_worklist f ?G)" using a_wl_red_sound[OF R W] by blast
  then show "\<exists>A. d_chk_inf [] e typingmode__inf A" by (auto simp: inst_closed_exp[OF S])
qed

section \<open>Completeness\<close>

text \<open>Solvability depends on the declarative interpretation of the pending
work. This lets the declarative derivation supply the induction hypotheses
even when reduction changes the algorithmic worklist by substitution.\<close>

definition trace_solvable :: "decl_entry list \<Rightarrow> bool" where
  "trace_solvable T \<longleftrightarrow> (\<forall>f G. admissible f G \<longrightarrow> erase_worklist f G = T \<longrightarrow> a_wl_red G)"

lemma solve_trace:
  "trace_solvable T \<Longrightarrow> admissible f G \<Longrightarrow> erase_worklist f G = T \<Longrightarrow> a_wl_red G"
  unfolding trace_solvable_def by blast

lemma solve_empty: "trace_solvable []"
  unfolding trace_solvable_def
proof (intro allI impI)
  fix f G
  assume "admissible f G" "erase_worklist f G = []"
  then show "a_wl_red G"
    by (induction G) (auto simp: erase_var_cases split: abind.split_asm intro: a_wl_red.a_wl_red__gc_var a_wl_red.a_wl_red__empty)
qed

lemma solve_bind:
  assumes H: "trace_solvable T"
  shows "trace_solvable (decl_bind x b # T)"
  unfolding trace_solvable_def
proof (intro allI impI)
  fix f G
  assume "admissible f G" "erase_worklist f G = decl_bind x b # T"
  then show "a_wl_red G"
    by (induction G) (auto simp: erase_var_cases split: abind.split_asm intro: a_wl_red.a_wl_red__gc_var solve_trace[OF H])
qed

lemma solve_work:
  assumes H: "\<And>f G w. admissible f (aworklist_cons_work G w) \<Longrightarrow> erase_worklist f G = T \<Longrightarrow>
      inst_work f id w = u \<Longrightarrow> a_wl_red (aworklist_cons_work G w)"
  shows "trace_solvable (decl_work u # T)"
  unfolding trace_solvable_def
proof (intro allI impI)
  fix f G
  assume "admissible f G" "erase_worklist f G = decl_work u # T"
  then show "a_wl_red G"
  proof (induction G)
    case (aworklist_cons_var G x b)
    then show ?case by (cases b) (auto intro: a_wl_red.a_wl_red__gc_var)
  next
    case (aworklist_cons_work G w)
    then show ?case using H[where f=f and G=G and w=w] by simp
  qed simp
qed

lemma mono_valuation:
  assumes V: "valuation_at f G" and X: "X \<in> tys G"
  shows "mono_shape (f X)"
proof (cases "X \<in> wexistentials G")
  case True
  then show ?thesis using valuation_mono[OF V True] by (simp add: d_mono_characterization)
next
  case False
  then have "f X = typ_var_f X" using X a_type_names_decomp[of G] by (intro valuation_right[OF V]) blast
  then show ?thesis by simp
qed

lemma mono_arrow_instance:
  assumes F: "admissible f G" and S: "X \<in> tys G" and E: "f X = typ_arrow A B"
  shows "X \<in> wexistentials G" "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
proof -
  have V: "valuation_at f G" using F by simp
  show X: "X \<in> wexistentials G"
  proof (rule ccontr)
    assume "X \<notin> wexistentials G"
    then have "f X = typ_var_f X"
      using S a_type_names_decomp[of G] by (intro valuation_right[OF V]) blast
    with E show False by simp
  qed
  show "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
    using valuation_mono[OF V X] E by (auto simp: d_mono_characterization)
qed

lemma inst_mono_reflect:
  assumes V: "admissible f G" and S: "scoped_type_at 0 (tys G) A"
    and M: "d_mono_typ (inst_env f G) (inst_type f A)"
  shows "a_mono_typ (awl_to_aenv G) A"
  using S M
proof (induction A)
  case (typ_var_f X)
  have F: "valuation_at f G" using V by simp
  have T: "X \<in> tys G" using typ_var_f.prems by simp
  show ?case
  proof (cases "X \<in> wexistentials G")
    case True
    then show ?thesis by (simp add: a_mono_characterization)
  next
    case False
    have "f X = typ_var_f X" using a_type_names_decomp[of G] T False
      by (intro valuation_right[OF F]) blast
    with typ_var_f.prems show ?thesis
      by (auto simp: d_mono_characterization a_mono_characterization)
  qed
qed (auto simp: d_mono_characterization a_mono_characterization)

lemma inst_size_member:
  "X \<in> ftvar_in_typ A \<Longrightarrow> size (f X) \<le> size (inst_type f A)"
  by (induction A) auto

lemma inst_size_occurs:
  "X \<in> ftvar_in_typ A \<Longrightarrow> A \<noteq> typ_var_f X \<Longrightarrow> size (f X) < size (inst_type f A)"
proof -
  have left: "size (f X) < Suc (size (inst_type f B) + n)" if "X \<in> ftvar_in_typ B" for B n
    using inst_size_member[OF that, of f] by linarith
  have right: "size (f X) < Suc (n + size (inst_type f B))" if "X \<in> ftvar_in_typ B" for B n
    using inst_size_member[OF that, of f] by linarith
  assume "X \<in> ftvar_in_typ A" "A \<noteq> typ_var_f X"
  then show ?thesis by (cases A) (auto intro: left right dest: inst_size_member[where f=f])
qed

lemma inst_var_nonsolving:
  "valuation_at f G \<Longrightarrow> X \<in> tys G \<Longrightarrow> X \<notin> wexistentials G \<Longrightarrow> f X = typ_var_f X"
  by (intro valuation_right) (auto simp: a_type_names_decomp)

lemma solve_subst_instance:
  assumes V: "admissible f G" and X: "X \<in> wexistentials G" and A: "a_mono_typ (awl_to_aenv G) A"
  assumes O: "X \<notin> ftvar_in_typ A" and E: "f X = inst_type f A"
  assumes T: "trace_solvable (erase_worklist f G)"
  obtains H S where "aworklist_subst G X A H S" "a_wl_red (awl_app (subst_typ_in_aworklist A X S) H)"
proof -
  have W: "wf_worklist G" and F: "valuation_at f G" using V by auto
  obtain H S where R: "aworklist_subst G X A H S"
    using aworklist_subst_exists[OF W X A O fixed_after_valuation[OF W F X E]] by blast
  have "a_wl_red (awl_app (subst_typ_in_aworklist A X S) H)"
    apply (rule solve_trace[OF T, where f=f])
    using aworklist_subst_forward[OF R V A O E] by simp_all
  from R this show thesis by (rule that)
qed

lemma solve_equal_exist1:
  assumes V: "admissible f G" and X: "X \<in> wexistentials G"
    and A: "scoped_type_at 0 (tys G) A" and E: "f X = inst_type f A"
    and T: "trace_solvable (erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_sub A (typ_var_f X)))"
proof (cases "A = typ_var_f X")
  case True
  have "a_wl_red G" by (rule solve_trace[OF T V refl])
  then show ?thesis using True by (simp add: a_wl_red.a_wl_red__sub_tvar)
next
  case False
  have O: "X \<notin> ftvar_in_typ A" using False E inst_size_occurs[where X=X and A=A and f=f] by auto
  have M: "d_mono_typ (inst_env f G) (inst_type f A)" using V X E valuation_mono[of f G X] by auto
  have AM: "a_mono_typ (awl_to_aenv G) A" by (rule inst_mono_reflect[OF V A M])
  obtain H S where R: "aworklist_subst G X A H S" and Red: "a_wl_red (awl_app (subst_typ_in_aworklist A X S) H)"
    by (rule solve_subst_instance[OF V X AM O E T])
  show ?thesis
    by (rule a_wl_red.a_wl_red__sub_etvarmono1[OF _ AM O R Red]) (use X in \<open>simp add: existential_names_def\<close>)
qed

lemma solve_equal_exist2:
  assumes V: "admissible f G" and X: "X \<in> wexistentials G"
    and A: "scoped_type_at 0 (tys G) A" and E: "f X = inst_type f A"
    and T: "trace_solvable (erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_sub (typ_var_f X) A))"
proof (cases "A = typ_var_f X")
  case True
  have "a_wl_red G" by (rule solve_trace[OF T V refl])
  then show ?thesis using True by (simp add: a_wl_red.a_wl_red__sub_tvar)
next
  case False
  have O: "X \<notin> ftvar_in_typ A" using False E inst_size_occurs[where X=X and A=A and f=f] by auto
  have M: "d_mono_typ (inst_env f G) (inst_type f A)" using V X E valuation_mono[of f G X] by auto
  have AM: "a_mono_typ (awl_to_aenv G) A" by (rule inst_mono_reflect[OF V A M])
  obtain H S where R: "aworklist_subst G X A H S" and Red: "a_wl_red (awl_app (subst_typ_in_aworklist A X S) H)"
    by (rule solve_subst_instance[OF V X AM O E T])
  show ?thesis
    by (rule a_wl_red.a_wl_red__sub_etvarmono2[OF _ AM O R Red]) (use X in \<open>simp add: existential_names_def\<close>)
qed

lemma inst_typ_bot:
  assumes F: "valuation_at f G" and S: "scoped_type_at 0 (tys G) T" and I: "inst_type f T = typ_bot"
  shows "T = typ_bot"
  using S I by (cases T) (auto dest: mono_valuation[OF F])

lemma inst_typ_top:
  assumes F: "valuation_at f G" and S: "scoped_type_at 0 (tys G) T" and I: "inst_type f T = typ_top"
  shows "T = typ_top"
  using S I by (cases T) (auto dest: mono_valuation[OF F])

lemma inst_typ_union:
  assumes F: "valuation_at f G" and S: "scoped_type_at 0 (tys G) T" and I: "inst_type f T = (typ_union A B)"
  obtains A0 B0 where "T = (typ_union A0 B0)" "inst_type f A0 = A" "inst_type f B0 = B"
  using S I by (cases T) (auto dest: mono_valuation[OF F] intro: that)

lemma inst_typ_intersection:
  assumes F: "valuation_at f G" and S: "scoped_type_at 0 (tys G) T" and I: "inst_type f T = (typ_intersection A B)"
  obtains A0 B0 where "T = (typ_intersection A0 B0)" "inst_type f A0 = A" "inst_type f B0 = B"
  using S I by (cases T) (auto dest: mono_valuation[OF F] intro: that)

lemma inst_typ_all:
  assumes F: "valuation_at f G" and S: "scoped_type_at 0 (tys G) T" and I: "inst_type f T = (typ_all A)"
  obtains A0 where "T = (typ_all A0)" "inst_type f A0 = A"
  using S I by (cases T) (auto dest: mono_valuation[OF F] intro: that)

lemma solve_sub_top:
  assumes H: "trace_solvable (T)"
  shows "trace_solvable (decl_work (work_sub A typ_top) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub A typ_top)"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = A" "inst_type f q1 = typ_top"
    using I by (cases w) auto
  have P2: "q1 = typ_top" using F W R(2) by (auto intro: inst_typ_top)
  have D: "a_wl_red G"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2)
       (rule a_wl_red.a_wl_red__sub_top)
qed

lemma solve_sub_bot:
  assumes H: "trace_solvable (T)"
  shows "trace_solvable (decl_work (work_sub typ_bot B) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub typ_bot B)"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = typ_bot" "inst_type f q1 = B"
    using I by (cases w) auto
  have P1: "q0 = typ_bot" using F W R(1) by (auto intro: inst_typ_bot)
  have D: "a_wl_red G"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1)
       (rule a_wl_red.a_wl_red__sub_bot)
qed

lemma solve_sub_intersection1:
  assumes H: "trace_solvable (decl_work (work_sub A C) # decl_work (work_sub A B) # T)"
  shows "trace_solvable (decl_work (work_sub A (typ_intersection B C)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub A (typ_intersection B C))"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = A" "inst_type f q1 = (typ_intersection B C)"
    using I by (cases w) auto
  obtain B0 C0 where P2: "q1 = (typ_intersection B0 C0)"
    "inst_type f B0 = B" "inst_type f C0 = C"
    apply (rule inst_typ_intersection[where T=q1 and f=f and G=G, OF _ _ R(2)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_sub q0 B0)) (work_sub q0 C0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2(1))
       (rule a_wl_red.a_wl_red__sub_intersection1)
qed

lemma solve_sub_intersection2:
  assumes H: "trace_solvable (decl_work (work_sub A C) # T)"
  shows "trace_solvable (decl_work (work_sub (typ_intersection A B) C) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub (typ_intersection A B) C)"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = (typ_intersection A B)" "inst_type f q1 = C"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_sub A0 q1))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__sub_intersection2)
qed

lemma solve_sub_intersection3:
  assumes H: "trace_solvable (decl_work (work_sub B C) # T)"
  shows "trace_solvable (decl_work (work_sub (typ_intersection A B) C) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub (typ_intersection A B) C)"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = (typ_intersection A B)" "inst_type f q1 = C"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_sub B0 q1))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__sub_intersection3)
qed

lemma solve_sub_union1:
  assumes H: "trace_solvable (decl_work (work_sub A B) # T)"
  shows "trace_solvable (decl_work (work_sub A (typ_union B C)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub A (typ_union B C))"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = A" "inst_type f q1 = (typ_union B C)"
    using I by (cases w) auto
  obtain B0 C0 where P2: "q1 = (typ_union B0 C0)"
    "inst_type f B0 = B" "inst_type f C0 = C"
    apply (rule inst_typ_union[where T=q1 and f=f and G=G, OF _ _ R(2)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_sub q0 B0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2(1))
       (rule a_wl_red.a_wl_red__sub_union1)
qed

lemma solve_sub_union2:
  assumes H: "trace_solvable (decl_work (work_sub A C) # T)"
  shows "trace_solvable (decl_work (work_sub A (typ_union B C)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub A (typ_union B C))"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = A" "inst_type f q1 = (typ_union B C)"
    using I by (cases w) auto
  obtain B0 C0 where P2: "q1 = (typ_union B0 C0)"
    "inst_type f B0 = B" "inst_type f C0 = C"
    apply (rule inst_typ_union[where T=q1 and f=f and G=G, OF _ _ R(2)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_sub q0 C0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2(1))
       (rule a_wl_red.a_wl_red__sub_union2)
qed

lemma solve_sub_union3:
  assumes H: "trace_solvable (decl_work (work_sub B C) # decl_work (work_sub A C) # T)"
  shows "trace_solvable (decl_work (work_sub (typ_union A B) C) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_sub (typ_union A B) C)"
  obtain q0 q1 where W: "w = (work_sub q0 q1)"
    and R: "inst_type f q0 = (typ_union A B)" "inst_type f q1 = C"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_union A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_union[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_sub A0 q1)) (work_sub B0 q1))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__sub_union3)
qed

lemma solve_chk_sub:
  assumes H: "trace_solvable (decl_work (work_infer e (conts_sub A)) # T)"
  shows "trace_solvable (decl_work (work_check e A) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_check e A)"
  obtain q0 q1 where W: "w = (work_check q0 q1)"
    and R: "inst_exp f id q0 = e" "inst_type f q1 = A"
    using I by (cases w) auto
  have D: "a_wl_red (aworklist_cons_work G (work_infer q0 (conts_sub q1)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W  R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W )
       (rule a_wl_red.a_wl_red__chk_sub)
qed

lemma solve_chk_inter:
  assumes H: "trace_solvable (decl_work (work_check e B) # decl_work (work_check e A) # T)"
  shows "trace_solvable (decl_work (work_check e (typ_intersection A B)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_check e (typ_intersection A B))"
  obtain q0 q1 where W: "w = (work_check q0 q1)"
    and R: "inst_exp f id q0 = e" "inst_type f q1 = (typ_intersection A B)"
    using I by (cases w) auto
  obtain A0 B0 where P2: "q1 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q1 and f=f and G=G, OF _ _ R(2)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_check q0 A0)) (work_check q0 B0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2(1))
       (rule a_wl_red.a_wl_red__chk_inter)
qed

lemma solve_chk_union1:
  assumes H: "trace_solvable (decl_work (work_check e A) # T)"
  shows "trace_solvable (decl_work (work_check e (typ_union A B)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_check e (typ_union A B))"
  obtain q0 q1 where W: "w = (work_check q0 q1)"
    and R: "inst_exp f id q0 = e" "inst_type f q1 = (typ_union A B)"
    using I by (cases w) auto
  obtain A0 B0 where P2: "q1 = (typ_union A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_union[where T=q1 and f=f and G=G, OF _ _ R(2)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_check q0 A0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2(1))
       (rule a_wl_red.a_wl_red__chk_union1)
qed

lemma solve_chk_union2:
  assumes H: "trace_solvable (decl_work (work_check e B) # T)"
  shows "trace_solvable (decl_work (work_check e (typ_union A B)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_check e (typ_union A B))"
  obtain q0 q1 where W: "w = (work_check q0 q1)"
    and R: "inst_exp f id q0 = e" "inst_type f q1 = (typ_union A B)"
    using I by (cases w) auto
  obtain A0 B0 where P2: "q1 = (typ_union A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_union[where T=q1 and f=f and G=G, OF _ _ R(2)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_check q0 B0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P2 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P2(1))
       (rule a_wl_red.a_wl_red__chk_union2)
qed

lemma solve_inf_anno:
  assumes H: "trace_solvable (decl_work (work_check e A) # decl_work (work_applys k A) # T)"
  shows "trace_solvable (decl_work (work_infer (exp_anno e A) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infer (exp_anno e A) k)"
  obtain q0 q1 where W: "w = (work_infer q0 q1)"
    and R: "inst_exp f id q0 = (exp_anno e A)" "inst_conts f id q1 = k"
    using I by (cases w) auto
  obtain e0 A0 where P1: "q0 = (exp_anno e0 A0)"
    "inst_exp f id e0 = e" "inst_type f A0 = A" using R(1) by (cases q0) auto
  have D: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_applys q1 A0)) (work_check e0 A0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__inf_anno)
qed

lemma solve_inf_unit:
  assumes H: "trace_solvable (decl_work (work_applys k typ_unit) # T)"
  shows "trace_solvable (decl_work (work_infer exp_unit k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infer exp_unit k)"
  obtain q0 q1 where W: "w = (work_infer q0 q1)"
    and R: "inst_exp f id q0 = exp_unit" "inst_conts f id q1 = k"
    using I by (cases w) auto
  have P1: "q0 = exp_unit" using R(1) by (cases q0) auto
  have D: "a_wl_red (aworklist_cons_work G (work_applys q1 typ_unit))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1)
       (rule a_wl_red.a_wl_red__inf_unit)
qed

lemma solve_inf_app:
  assumes H: "trace_solvable (decl_work (work_infer e (conts_infabs (contd_infapp e2 k))) # T)"
  shows "trace_solvable (decl_work (work_infer (exp_app e e2) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infer (exp_app e e2) k)"
  obtain q0 q1 where W: "w = (work_infer q0 q1)"
    and R: "inst_exp f id q0 = (exp_app e e2)" "inst_conts f id q1 = k"
    using I by (cases w) auto
  obtain e0 e20 where P1: "q0 = (exp_app e0 e20)"
    "inst_exp f id e0 = e" "inst_exp f id e20 = e2" using R(1) by (cases q0) auto
  have D: "a_wl_red (aworklist_cons_work G (work_infer e0 (conts_infabs (contd_infapp e20 q1))))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__inf_app)
qed

lemma solve_infapp:
  assumes H: "trace_solvable (decl_work (work_check e A) # decl_work (work_applys k B) # T)"
  shows "trace_solvable (decl_work (work_infapp A B e k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infapp A B e k)"
  obtain q0 q1 q2 q3 where W: "w = (work_infapp q0 q1 q2 q3)"
    and R: "inst_type f q0 = A" "inst_type f q1 = B" "inst_exp f id q2 = e" "inst_conts f id q3 = k"
    using I by (cases w) auto
  have D: "a_wl_red (aworklist_cons_work (aworklist_cons_work G (work_applys q3 q1)) (work_check q2 q0))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W  R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W )
       (rule a_wl_red.a_wl_red__infapp)
qed

lemma solve_infabs_bot:
  assumes H: "trace_solvable (decl_work (work_infabs (typ_arrow typ_top typ_bot) k) # T)"
  shows "trace_solvable (decl_work (work_infabs typ_bot k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infabs typ_bot k)"
  obtain q0 q1 where W: "w = (work_infabs q0 q1)"
    and R: "inst_type f q0 = typ_bot" "inst_contd f id q1 = k"
    using I by (cases w) auto
  have P1: "q0 = typ_bot" using F W R(1) by (auto intro: inst_typ_bot)
  have D: "a_wl_red (aworklist_cons_work G (work_infabs (typ_arrow typ_top typ_bot) q1))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1)
       (rule a_wl_red.a_wl_red__infabs_bot)
qed

lemma solve_infabs_inter1:
  assumes H: "trace_solvable (decl_work (work_infabs A k) # T)"
  shows "trace_solvable (decl_work (work_infabs (typ_intersection A B) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infabs (typ_intersection A B) k)"
  obtain q0 q1 where W: "w = (work_infabs q0 q1)"
    and R: "inst_type f q0 = (typ_intersection A B)" "inst_contd f id q1 = k"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_infabs A0 q1))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__infabs_inter1)
qed

lemma solve_infabs_inter2:
  assumes H: "trace_solvable (decl_work (work_infabs B k) # T)"
  shows "trace_solvable (decl_work (work_infabs (typ_intersection A B) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infabs (typ_intersection A B) k)"
  obtain q0 q1 where W: "w = (work_infabs q0 q1)"
    and R: "inst_type f q0 = (typ_intersection A B)" "inst_contd f id q1 = k"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_infabs B0 q1))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__infabs_inter2)
qed

lemma solve_infabs_union:
  assumes H: "trace_solvable (decl_work (work_infabs A (contd_infabsunion B k)) # T)"
  shows "trace_solvable (decl_work (work_infabs (typ_union A B) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infabs (typ_union A B) k)"
  obtain q0 q1 where W: "w = (work_infabs q0 q1)"
    and R: "inst_type f q0 = (typ_union A B)" "inst_contd f id q1 = k"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_union A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_union[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_infabs A0 (contd_infabsunion B0 q1)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__infabs_union)
qed

lemma solve_infabsunion:
  assumes H: "trace_solvable (decl_work (work_infabs C (contd_unioninfabs A B k)) # T)"
  shows "trace_solvable (decl_work (work_infabsunion A B C k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infabsunion A B C k)"
  obtain q0 q1 q2 q3 where W: "w = (work_infabsunion q0 q1 q2 q3)"
    and R: "inst_type f q0 = A" "inst_type f q1 = B" "inst_type f q2 = C" "inst_contd f id q3 = k"
    using I by (cases w) auto
  have D: "a_wl_red (aworklist_cons_work G (work_infabs q2 (contd_unioninfabs q0 q1 q3)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W  R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W )
       (rule a_wl_red.a_wl_red__infabsunion)
qed

lemma solve_unioninfabs:
  assumes H: "trace_solvable (decl_work (work_applyd k (typ_intersection A C) (typ_union B D)) # T)"
  shows "trace_solvable (decl_work (work_unioninfabs A B C D k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_unioninfabs A B C D k)"
  obtain q0 q1 q2 q3 q4 where W: "w = (work_unioninfabs q0 q1 q2 q3 q4)"
    and R: "inst_type f q0 = A" "inst_type f q1 = B" "inst_type f q2 = C" "inst_type f q3 = D" "inst_contd f id q4 = k"
    using I by (cases w) auto
  have D: "a_wl_red (aworklist_cons_work G (work_applyd q4 (typ_intersection q0 q2) (typ_union q1 q3)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W  R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W )
       (rule a_wl_red.a_wl_red__unioninfabs)
qed

lemma solve_inf_tapp:
  assumes H: "trace_solvable (decl_work (work_infer e (conts_inftapp A k)) # T)"
  shows "trace_solvable (decl_work (work_infer (exp_tapp e A) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_infer (exp_tapp e A) k)"
  obtain q0 q1 where W: "w = (work_infer q0 q1)"
    and R: "inst_exp f id q0 = (exp_tapp e A)" "inst_conts f id q1 = k"
    using I by (cases w) auto
  obtain e0 A0 where P1: "q0 = (exp_tapp e0 A0)"
    "inst_exp f id e0 = e" "inst_type f A0 = A" using R(1) by (cases q0) auto
  have D: "a_wl_red (aworklist_cons_work G (work_infer e0 (conts_inftapp A0 q1)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__inf_tapp)
qed

lemma solve_inftapp_bot:
  assumes H: "trace_solvable (decl_work (work_applys k typ_bot) # T)"
  shows "trace_solvable (decl_work (work_inftapp typ_bot A k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_inftapp typ_bot A k)"
  obtain q0 q1 q2 where W: "w = (work_inftapp q0 q1 q2)"
    and R: "inst_type f q0 = typ_bot" "inst_type f q1 = A" "inst_conts f id q2 = k"
    using I by (cases w) auto
  have P1: "q0 = typ_bot" using F W R(1) by (auto intro: inst_typ_bot)
  have D: "a_wl_red (aworklist_cons_work G (work_applys q2 typ_bot))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1)
       (rule a_wl_red.a_wl_red__inftapp_bot)
qed

lemma solve_inftapp_inter1:
  assumes H: "trace_solvable (decl_work (work_inftapp A C k) # T)"
  shows "trace_solvable (decl_work (work_inftapp (typ_intersection A B) C k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_inftapp (typ_intersection A B) C k)"
  obtain q0 q1 q2 where W: "w = (work_inftapp q0 q1 q2)"
    and R: "inst_type f q0 = (typ_intersection A B)" "inst_type f q1 = C" "inst_conts f id q2 = k"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_inftapp A0 q1 q2))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__inftapp_inter1)
qed

lemma solve_inftapp_inter2:
  assumes H: "trace_solvable (decl_work (work_inftapp B C k) # T)"
  shows "trace_solvable (decl_work (work_inftapp (typ_intersection A B) C k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_inftapp (typ_intersection A B) C k)"
  obtain q0 q1 q2 where W: "w = (work_inftapp q0 q1 q2)"
    and R: "inst_type f q0 = (typ_intersection A B)" "inst_type f q1 = C" "inst_conts f id q2 = k"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_intersection A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_intersection[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_inftapp B0 q1 q2))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__inftapp_inter2)
qed

lemma solve_inftapp_union:
  assumes H: "trace_solvable (decl_work (work_inftapp A C (conts_inftappunion B C k)) # T)"
  shows "trace_solvable (decl_work (work_inftapp (typ_union A B) C k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_inftapp (typ_union A B) C k)"
  obtain q0 q1 q2 where W: "w = (work_inftapp q0 q1 q2)"
    and R: "inst_type f q0 = (typ_union A B)" "inst_type f q1 = C" "inst_conts f id q2 = k"
    using I by (cases w) auto
  obtain A0 B0 where P1: "q0 = (typ_union A0 B0)"
    "inst_type f A0 = A" "inst_type f B0 = B"
    apply (rule inst_typ_union[where T=q0 and f=f and G=G, OF _ _ R(1)]) using F W by auto
  have D: "a_wl_red (aworklist_cons_work G (work_inftapp A0 q1 (conts_inftappunion B0 q1 q2)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W P1 R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W P1(1))
       (rule a_wl_red.a_wl_red__inftapp_union)
qed

lemma solve_inftappunion:
  assumes H: "trace_solvable (decl_work (work_inftapp B C (conts_unioninftapp A k)) # T)"
  shows "trace_solvable (decl_work (work_inftappunion A B C k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_inftappunion A B C k)"
  obtain q0 q1 q2 q3 where W: "w = (work_inftappunion q0 q1 q2 q3)"
    and R: "inst_type f q0 = A" "inst_type f q1 = B" "inst_type f q2 = C" "inst_conts f id q3 = k"
    using I by (cases w) auto
  have D: "a_wl_red (aworklist_cons_work G (work_inftapp q1 q2 (conts_unioninftapp q0 q3)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W  R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W )
       (rule a_wl_red.a_wl_red__inftappunion)
qed

lemma solve_unioninftapp:
  assumes H: "trace_solvable (decl_work (work_applys k (typ_union A B)) # T)"
  shows "trace_solvable (decl_work (work_unioninftapp A B k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = (work_unioninftapp A B k)"
  obtain q0 q1 q2 where W: "w = (work_unioninftapp q0 q1 q2)"
    and R: "inst_type f q0 = A" "inst_type f q1 = B" "inst_conts f id q2 = k"
    using I by (cases w) auto
  have D: "a_wl_red (aworklist_cons_work G (work_applys q2 (typ_union q0 q1)))"
    apply (rule solve_trace[OF H, where f=f])
    using F E W  R by (auto simp: inst_type_open intro: scoped_type_at_open)
  show "a_wl_red (aworklist_cons_work G w)"
    using D by (simp only: W )
       (rule a_wl_red.a_wl_red__unioninftapp)
qed


lemma inst_fresh_type:
  "scoped_type_at n (tys G) A \<Longrightarrow> x \<notin> wdom G \<Longrightarrow>
   inst_type (f(x:=B)) A = inst_type f A"
  by (rule inst_type_scoped_cong) (use names_dom(1)[of G] in auto)
lemma inst_fresh_exp:
  "scoped_exp_at n m (tys G) (tms G) e \<Longrightarrow> x \<notin> wdom G \<Longrightarrow>
   inst_exp (f(x:=B)) id e = inst_exp f id e"
  by (rule inst_exp_scoped_cong) (use names_dom(1)[of G] in auto)
lemma inst_fresh_cont:
  "scoped_conts (tys G) (tms G) k \<Longrightarrow> x \<notin> wdom G \<Longrightarrow>
     inst_conts (f(x:=B)) id k = inst_conts f id k"
  "scoped_contd (tys G) (tms G) l \<Longrightarrow> x \<notin> wdom G \<Longrightarrow>
     inst_contd (f(x:=B)) id l = inst_contd f id l"
proof -
  assume S: "scoped_conts (tys G) (tms G) k" and X: "x \<notin> wdom G"
  show "inst_conts (f(x:=B)) id k = inst_conts f id k"
    by (rule inst_cont_scoped_cong(1)[OF S]) (use X names_dom(1)[of G] in auto)
next
  assume S: "scoped_contd (tys G) (tms G) l" and X: "x \<notin> wdom G"
  show "inst_contd (f(x:=B)) id l = inst_contd f id l"
    by (rule inst_cont_scoped_cong(2)[OF S]) (use X names_dom(1)[of G] in auto)
qed

lemma extend_arrow_valuation:
  assumes F: "admissible f G" "u \<notin> wdom G" "v \<notin> insert u (wdom G)"
    and M: "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
  defines "I \<equiv> aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
  defines "g \<equiv> f(u:=A,v:=B)"
  shows "admissible g I" "erase_worklist g I = erase_worklist f G"
proof -
  let ?J = "aworklist_cons_var G u abind_etvar_empty"
  have W: "wf_worklist ?J" "wf_worklist I" using F by (simp_all add: I_def)
  have P: "admissible (f(u:=A)) ?J" "erase_worklist (f(u:=A)) ?J = erase_worklist f G"
    using ground_insert[OF F(1) W(1), where T=A] M by simp_all
  have D: "d_mono_typ (inst_env (f(u:=A)) ?J) B" using P(2) M by simp
  have N: "u \<noteq> v" using F(3) by auto
  show "admissible g I" "erase_worklist g I = erase_worklist f G"
    using ground_insert[OF P(1) W(2)[unfolded I_def], where T=B] D P(2) N
    by (simp_all add: I_def g_def)
qed

lemma inst_arrow_inv:
  "inst_type f W = typ_arrow A B \<Longrightarrow>
   (\<exists>x. W = typ_var_f x \<and> f x = typ_arrow A B) \<or>
   (\<exists>C D. W = typ_arrow C D \<and> inst_type f C = A \<and> inst_type f D = B)"
  by (cases W) auto

lemma solve_raw_arrow:
  assumes F: "admissible f (aworklist_cons_work G (work_sub (typ_arrow A B) (typ_arrow C D)))"
  assumes S: "trace_solvable
     (decl_work (work_sub (inst_type f B) (inst_type f D)) #
      decl_work (work_sub (inst_type f C) (inst_type f A)) # erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_sub (typ_arrow A B) (typ_arrow C D)))"
  apply (rule a_wl_red.a_wl_red__subarrow, rule solve_trace[OF S, where f=f])
  using F by simp_all

lemma solve_ordinary_reflexive:
  assumes M: "mono_shape A" and T: "trace_solvable T"
  shows "trace_solvable (decl_work (work_sub A A) # T)"
  using M T
proof (induction A arbitrary: T)
  case (typ_arrow A B)
  have S: "trace_solvable (decl_work (work_sub B B) # decl_work (work_sub A A) # T)"
    using typ_arrow.prems by (intro typ_arrow.IH) auto
  show ?case
  proof (rule solve_work)
    fix f G w
    assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
      and I: "inst_work f id w = work_sub (typ_arrow A B) (typ_arrow A B)"
    obtain C D where W: "w = work_sub C D" and H: "inst_type f C = typ_arrow A B" "inst_type f D = typ_arrow A B"
      using I by (cases w) auto
    have FC: "admissible f G" "scoped_type_at 0 (tys G) C" "scoped_type_at 0 (tys G) D"
      using F W by simp_all
    have L: "a_wl_red (aworklist_cons_work G w)" if C: "C = typ_var_f x" for x
    proof -
      have X: "x \<in> tys G" "f x = typ_arrow A B" using FC(2) H(1) C by simp_all
      have E0: "f x = inst_type f D" using X H by simp
      have M: "x \<in> wexistentials G" by (rule mono_arrow_instance(1)[OF FC(1) X])
      show ?thesis unfolding W C
        by (rule solve_equal_exist2[OF FC(1) M FC(3) E0]) (use E typ_arrow.prems in simp)
    qed
    have R: "a_wl_red (aworklist_cons_work G w)" if D: "D = typ_var_f x" for x
    proof -
      have X: "x \<in> tys G" "f x = typ_arrow A B" using FC(3) H(2) D by simp_all
      have E0: "f x = inst_type f C" using X H by simp
      have M: "x \<in> wexistentials G" by (rule mono_arrow_instance(1)[OF FC(1) X])
      show ?thesis unfolding W D
        by (rule solve_equal_exist1[OF FC(1) M FC(2) E0]) (use E typ_arrow.prems in simp)
    qed
    show "a_wl_red (aworklist_cons_work G w)"
      using inst_arrow_inv[OF H(1)] inst_arrow_inv[OF H(2)] L R W E F S
      by (auto intro: solve_raw_arrow[where f=f])
  qed
next
  case typ_unit
  show ?case
  proof (rule solve_work)
    fix f G w
    assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
      and I: "inst_work f id w = work_sub typ_unit typ_unit"
    obtain C D where W: "w = work_sub C D" and H: "inst_type f C = typ_unit" "inst_type f D = typ_unit"
      using I by (cases w) auto
    have FC: "admissible f G" "scoped_type_at 0 (tys G) C" "scoped_type_at 0 (tys G) D"
      using F W by simp_all
    have N: "c \<in> wexistentials G" if "c \<in> tys G" "f c = typ_unit" for c
      using FC inst_var_nonsolving[of f G c] that by auto
    have Z: "a_wl_red G" using FC(1) E typ_unit.prems(2) by (rule solve_trace[rotated])
    show "a_wl_red (aworklist_cons_work G w)" using W H E FC Z typ_unit.prems(2)
      by (cases C; cases D; auto intro: N solve_equal_exist1[OF FC(1)] solve_equal_exist2[OF FC(1)]
                                     a_wl_red.a_wl_red__sub_unit)
  qed
next
  case (typ_var_f X)
  show ?case
  proof (rule solve_work)
    fix f G w
    assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
      and I: "inst_work f id w = work_sub (typ_var_f X) (typ_var_f X)"
    obtain C D where W: "w = work_sub C D" and H: "inst_type f C = typ_var_f X" "inst_type f D = typ_var_f X"
      using I by (cases w) auto
    obtain u v where UV: "C = typ_var_f u" "D = typ_var_f v" "f u = typ_var_f X" "f v = typ_var_f X"
      using H by (cases C; cases D; auto)
    have FC: "admissible f G" "scoped_type_at 0 (tys G) C" "scoped_type_at 0 (tys G) D"
      using F W by simp_all
    have R: "a_wl_red G" using FC(1) E typ_var_f.prems(2) by (rule solve_trace[rotated])
    show "a_wl_red (aworklist_cons_work G w)"
    proof (cases "u \<in> wexistentials G \<or> v \<in> wexistentials G")
      case True
      then show ?thesis using W UV FC E typ_var_f.prems(2)
        by (auto intro: solve_equal_exist2[OF FC(1)] solve_equal_exist1[OF FC(1)])
    next
      case False
      then have "u = X" "v = X" using FC UV inst_var_nonsolving[of f G u] inst_var_nonsolving[of f G v] by auto
      then show ?thesis using W UV R by (simp add: a_wl_red.a_wl_red__sub_tvar)
    qed
  qed
qed simp_all

lemma solve_subst_trace:
  assumes R: "aworklist_subst G X A H S" and F: "admissible f G" and M: "a_mono_typ (awl_to_aenv G) A"
  assumes N: "X \<notin> ftvar_in_typ A" and E: "f X = inst_type f A"
  assumes T: "trace_solvable (erase_worklist f G)"
  shows "a_wl_red (awl_app (subst_typ_in_aworklist A X S) H)"
  by (rule solve_trace[OF T, where f=f]) (use aworklist_subst_forward[OF R F M N E] in auto)

lemma split_top_work:
  "aworklist_subst (aworklist_cons_work G w) X A H S \<Longrightarrow> \<exists>S0. S = aworklist_cons_work S0 w"
  by (cases rule: aworklist_subst.cases) auto

lemma solve_raw_infabs:
  assumes F: "admissible f (aworklist_cons_work G (work_infabs (typ_arrow A B) k))"
  assumes S: "trace_solvable (decl_work (work_applyd (inst_contd f id k) (inst_type f A) (inst_type f B)) # erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_infabs (typ_arrow A B) k))"
  apply (rule a_wl_red.a_wl_red__infabs_arr, rule solve_trace[OF S, where f=f])
  using F by simp_all

lemma solve_sub_all:
  assumes H: "\<And>x. x \<notin> set L \<Longrightarrow> trace_solvable
    (decl_work (work_sub (open_typ_wrt_typ A (typ_var_f x)) (open_typ_wrt_typ B (typ_var_f x))) #
     decl_bind x dbind_stvar_empty # T)"
  shows "trace_solvable (decl_work (work_sub (typ_all A) (typ_all B)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_sub (typ_all A) (typ_all B)"
  obtain X Y where W: "w = work_sub X Y" and AA: "inst_type f X = typ_all A" "inst_type f Y = typ_all B"
    using I by (cases w) auto
  have V: "admissible f G" and S: "scoped_type_at 0 (tys G) X" "scoped_type_at 0 (tys G) Y" using F W by simp_all
  have VA: "valuation_at f G" using V by simp
  obtain C where C: "X = typ_all C" "inst_type f C = A" by (rule inst_typ_all[OF VA S(1) AA(1)])
  obtain D where D: "Y = typ_all D" "inst_type f D = B" by (rule inst_typ_all[OF VA S(2) AA(2)])
  note R = C D
  have Scoped: "scoped_type_at 1 (tys G) C" "scoped_type_at 1 (tys G) D" using S R by simp_all
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain L0 where N: "set L0 = wdom G \<union> set L" using finite_list[OF Fin] by blast
  show "a_wl_red (aworklist_cons_work G w)" unfolding W R(1,3)
  proof (rule a_wl_red.a_wl_red__sub_all[where L=L0], intro allI impI)
    fix x assume X: "x \<notin> set L0"
    let ?U = "aworklist_cons_var G x abind_stvar_empty"
    let ?g = "f(x:=typ_var_f x)"
    let ?w = "work_sub (open_typ_wrt_typ C (typ_var_f x)) (open_typ_wrt_typ D (typ_var_f x))"
    have WF: "wf_worklist ?U" using X N V by simp
    have D: "admissible ?g ?U" "erase_worklist ?g G = T"
      using ground_insert[OF V WF] E by simp_all
    have XG: "x \<notin> wdom G" and HX: "x \<notin> set L" using X N by simp_all
    have A: "inst_type ?g C = A" "inst_type ?g D = B"
      using inst_fresh_type[OF Scoped(1) XG, of f "typ_var_f x"]
            inst_fresh_type[OF Scoped(2) XG, of f "typ_var_f x"] R by simp_all
    show "a_wl_red (aworklist_cons_work ?U ?w)"
      apply (rule solve_trace[OF H[OF HX], where f="?g"])
      using D A S R by (auto simp: inst_type_open intro: scoped_type_at_open scoped_type_at_mono)
  qed
qed

inductive_cases d_wneq_varE: "d_wneq_all P (typ_var_f X)"
inductive_cases d_wneq_unionE: "d_wneq_all P (typ_union A B)"
inductive_cases d_wneq_interE: "d_wneq_all P (typ_intersection A B)"

lemma scoped_type_lc:
  "scoped_type_at 0 S A \<Longrightarrow> lc_typ A"
  using scoped_type_at_parts by auto

lemma inst_wneq_reflect:
  assumes V: "admissible f G" and S: "scoped_type_at 0 (tys G) A"
    and D: "d_wneq_all (inst_env f G) (inst_type f A)"
  shows "a_wneq_all (awl_to_aenv G) A"
  using S D
proof (induction A)
  case (typ_var_f X)
  have VA: "valuation_at f G" using V by simp
  have X: "X \<in> tys G" using typ_var_f.prems by simp
  show ?case
  proof (cases "X \<in> wexistentials G")
    case True
    then show ?thesis by (simp add: existential_names_def a_wneq_all.a_wneq_all__etvar)
  next
    case False
    have F: "f X = typ_var_f X" by (rule inst_var_nonsolving[OF VA X False])
    have D0: "d_wneq_all (inst_env f G) (typ_var_f X)" using typ_var_f.prems(2) F by simp
    have "X \<in> d_ordinary_names (inst_env f G)" using D0 by (auto elim: d_wneq_varE simp: d_ordinary_names_def)
    then show ?thesis by (simp add: ordinary_names_def a_wneq_all.a_wneq_all__tvar)
  qed
next
  case (typ_union A B)
  have WF: "scoped_type_at 0 (tys G) A" "scoped_type_at 0 (tys G) B" using typ_union.prems by simp_all
  have C1: "lc_typ A" by (rule scoped_type_lc[OF WF(1)])
  have C2: "lc_typ B" by (rule scoped_type_lc[OF WF(2)])
  note C = C1 C2
  have "d_wneq_all (inst_env f G) (typ_union (inst_type f A) (inst_type f B))" using typ_union.prems by simp
  then show ?case
    using typ_union.IH(1)[OF WF(1)] typ_union.IH(2)[OF WF(2)] C
    by (auto elim: d_wneq_unionE simp del: lc_typ_closed_type_at intro: a_wneq_all.a_wneq_all__union1 a_wneq_all.a_wneq_all__union2)
next
  case (typ_intersection A B)
  have "d_wneq_all (inst_env f G) (typ_intersection (inst_type f A) (inst_type f B))"
    using typ_intersection.prems by simp
  then show ?case using typ_intersection by (auto elim: d_wneq_interE intro: a_wneq_all.a_wneq_all__intersection2)
next
  case (typ_arrow A B)
  then show ?case by (auto intro: a_wneq_all.a_wneq_all__arrow scoped_type_lc simp del: lc_typ_closed_type_at)
next
  case typ_bot
  then show ?case by (auto elim: d_wneq_all.cases)
next
  case (typ_all A)
  then show ?case by (auto elim: d_wneq_all.cases)
qed (auto intro: a_wneq_all.a_wneq_all__unit a_wneq_all.a_wneq_all__top)

lemma solve_sub_alll:
  assumes M: "d_mono_typ (trace_env T) U" and N: "d_wneq_all (trace_env T) B"
  assumes H: "trace_solvable (decl_work (work_sub (open_typ_wrt_typ A U) B) # T)"
  shows "trace_solvable (decl_work (work_sub (typ_all A) B) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_sub (typ_all A) B"
  obtain X Y where W: "w = work_sub X Y" and AA: "inst_type f X = typ_all A" "inst_type f Y = B"
    using I by (cases w) auto
  have V: "admissible f G" and S: "scoped_type_at 0 (tys G) X" "scoped_type_at 0 (tys G) Y" using F W by simp_all
  have VA: "valuation_at f G" using V by simp
  obtain C where R: "X = typ_all C" "inst_type f C = A" by (rule inst_typ_all[OF VA S(1) AA(1)])
  have WE: "a_wneq_all (awl_to_aenv G) Y"
    using N E AA(2) inst_wneq_reflect[OF V S(2)] by metis
  obtain L0 where N0: "set L0 = wdom G" using finite_list[of "wdom G"] by auto
  show "a_wl_red (aworklist_cons_work G w)" unfolding W R(1)
  proof (rule a_wl_red.a_wl_red__sub_alll[OF WE, where L=L0], intro allI impI)
    fix x assume X: "x \<notin> set L0"
    let ?U = "aworklist_cons_var G x abind_etvar_empty"
    let ?g = "f(x:=U)"
    let ?w = "work_sub (open_typ_wrt_typ C (typ_var_f x)) Y"
    have WF: "wf_worklist ?U" using X N0 V by simp
    have M0: "d_mono_typ (inst_env f G) U" using M E by simp
    have D: "admissible ?g ?U" "erase_worklist ?g G = T"
      using ground_insert[OF V WF, where T=U] M0 E by simp_all
    have XG: "x \<notin> wdom G" and C: "scoped_type_at 1 (tys G) C" using X N0 S R by simp_all
    have A: "inst_type ?g C = A" "inst_type ?g Y = B"
      using inst_fresh_type[OF C XG, of f U] inst_fresh_type[OF S(2) XG, of f U] R AA by simp_all
    show "a_wl_red (aworklist_cons_work ?U ?w)"
      apply (rule solve_trace[OF H, where f="?g"])
      using D A S R by (auto simp: inst_type_open intro: scoped_type_at_open scoped_type_at_mono)
  qed
qed

lemma solve_infabs_all:
  assumes M: "d_mono_typ (trace_env T) U"
  assumes H: "trace_solvable (decl_work (work_infabs (open_typ_wrt_typ A U) k) # T)"
  shows "trace_solvable (decl_work (work_infabs (typ_all A) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_infabs (typ_all A) k"
  obtain X l where W: "w = work_infabs X l" and AA: "inst_type f X = typ_all A" "inst_contd f id l = k"
    using I by (cases w) auto
  have V: "admissible f G" and S: "scoped_type_at 0 (tys G) X" "scoped_contd (tys G) (tms G) l" "wrigids G = {}"
    using F W by simp_all
  have VA: "valuation_at f G" using V by simp
  obtain C where R: "X = typ_all C" "inst_type f C = A" by (rule inst_typ_all[OF VA S(1) AA(1)])
  obtain L0 where N: "set L0 = wdom G" using finite_list[of "wdom G"] by auto
  show "a_wl_red (aworklist_cons_work G w)" unfolding W R(1)
  proof (rule a_wl_red.a_wl_red__infabs_all[where L=L0], intro allI impI)
    fix x assume X: "x \<notin> set L0"
    let ?U = "aworklist_cons_var G x abind_etvar_empty"
    let ?g = "f(x:=U)"
    let ?w = "work_infabs (open_typ_wrt_typ C (typ_var_f x)) l"
    have WF: "wf_worklist ?U" using X N V by simp
    have M0: "d_mono_typ (inst_env f G) U" using M E by simp
    have D: "admissible ?g ?U" "erase_worklist ?g G = T"
      using ground_insert[OF V WF, where T=U] M0 E by simp_all
    have XG: "x \<notin> wdom G" and C: "scoped_type_at 1 (tys G) C" using X N S R by simp_all
    have A: "inst_type ?g C = A" "inst_contd ?g id l = k"
      using inst_fresh_type[OF C XG, of f U] inst_fresh_cont(2)[OF S(2) XG, of f U] R AA by simp_all
    show "a_wl_red (aworklist_cons_work ?U ?w)"
      apply (rule solve_trace[OF H, where f="?g"])
      using D A S R by (auto simp: inst_type_open intro: scoped_type_at_open scoped_type_at_mono scoped_cont_mono)
  qed
qed

lemma solve_inftapp_all:
  "trace_solvable (decl_work (work_applys k (open_typ_wrt_typ A B)) # T) \<Longrightarrow>
   trace_solvable (decl_work (work_inftapp (typ_all A) B k) # T)"
proof (rule solve_work)
  fix f G w
  assume H: "trace_solvable (decl_work (work_applys k (open_typ_wrt_typ A B)) # T)"
    and F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_inftapp (typ_all A) B k"
  obtain X Y l where W: "w = work_inftapp X Y l" and AA: "inst_type f X = typ_all A" "inst_type f Y = B" "inst_conts f id l = k"
    using I by (cases w) auto
  have V: "valuation_at f G" "scoped_type_at 0 (tys G) X" using F W by simp_all
  obtain C where R: "X = typ_all C" "inst_type f C = A" by (rule inst_typ_all[OF V AA(1)])
  show "a_wl_red (aworklist_cons_work G w)" unfolding W R(1)
    apply (rule a_wl_red.a_wl_red__inftapp_all, rule solve_trace[OF H, where f=f])
    using F E W R AA by (auto simp: inst_type_open intro: scoped_type_at_open)
qed

lemma applys_map:
  "apply_conts k A w \<Longrightarrow> apply_conts (inst_conts f id k) (inst_type f A) (inst_work f id w)"
  by (cases rule: apply_conts.cases) (auto intro: apply_conts.intros)

lemma applyd_map:
  "apply_contd k A B w \<Longrightarrow>
   apply_contd (inst_contd f id k) (inst_type f A) (inst_type f B) (inst_work f id w)"
  by (cases rule: apply_contd.cases) (auto intro: apply_contd.intros)

lemma applys_total: "\<exists>w. apply_conts k A w"
  by (cases k) (auto intro: apply_conts.intros)

lemma applyd_total: "\<exists>w. apply_contd k A B w"
  by (cases k) (auto intro: apply_contd.intros)

lemma applys_unique:
  "apply_conts k A u \<Longrightarrow> apply_conts k A v \<Longrightarrow> u = v"
  by (cases rule: apply_conts.cases) (auto elim!: apply_conts.cases)

lemma applyd_unique:
  "apply_contd k A B u \<Longrightarrow> apply_contd k A B v \<Longrightarrow> u = v"
  by (cases rule: apply_contd.cases) (auto elim!: apply_contd.cases)

lemma solve_applys:
  assumes P: "apply_conts k A w" and S: "trace_solvable (decl_work w # T)"
  shows "trace_solvable (decl_work (work_applys k A) # T)"
proof (rule solve_work)
  fix f G u
  assume F: "admissible f (aworklist_cons_work G u)" and E: "erase_worklist f G = T"
    and I: "inst_work f id u = work_applys k A"
  obtain l B where W: "u = work_applys l B" "inst_conts f id l = k" "inst_type f B = A"
    using I by (cases u) auto
  obtain v where Q: "apply_conts l B v" using applys_total by blast
  have "apply_conts k A (inst_work f id v)" using applys_map[OF Q, of f] W by simp
  hence E0: "inst_work f id v = w" using P applys_unique by blast
  show "a_wl_red (aworklist_cons_work G u)" unfolding W(1)
    apply (rule a_wl_red.a_wl_red__applys[OF Q], rule solve_trace[OF S, where f=f])
    using F E W E0 by (auto intro: applys_properties(2)[OF Q])
qed

lemma solve_applyd:
  assumes P: "apply_contd k A B w" and S: "trace_solvable (decl_work w # T)"
  shows "trace_solvable (decl_work (work_applyd k A B) # T)"
proof (rule solve_work)
  fix f G u
  assume F: "admissible f (aworklist_cons_work G u)" and E: "erase_worklist f G = T"
    and I: "inst_work f id u = work_applyd k A B"
  obtain l C D where W: "u = work_applyd l C D" "inst_contd f id l = k" "inst_type f C = A" "inst_type f D = B"
    using I by (cases u) auto
  obtain v where Q: "apply_contd l C D v" using applyd_total by blast
  have "apply_contd k A B (inst_work f id v)" using applyd_map[OF Q, of f] W by simp
  hence E0: "inst_work f id v = w" using P applyd_unique by blast
  show "a_wl_red (aworklist_cons_work G u)" unfolding W(1)
    apply (rule a_wl_red.a_wl_red__applyd[OF Q], rule solve_trace[OF S, where f=f])
    using F E W E0 by (auto intro: applyd_properties(2)[OF Q])
qed

lemma inst_env_bind_inv:
  "(x,dbind_typ A) \<in> set (inst_env f G) \<Longrightarrow>
   \<exists>B. (x,abind_var_typ B) \<in> set (awl_to_aenv G) \<and> inst_type f B = A"
  by (induction G) (auto split: abind.split_asm)

lemma solve_inf_var:
  assumes P: "(x,dbind_typ A) \<in> set (trace_env T)"
    and S: "trace_solvable (decl_work (work_applys k A) # T)"
  shows "trace_solvable (decl_work (work_infer (exp_var_f x) k) # T)"
proof (rule solve_work)
  fix f G u
  assume F: "admissible f (aworklist_cons_work G u)" and E: "erase_worklist f G = T"
    and I: "inst_work f id u = work_infer (exp_var_f x) k"
  obtain e l where W: "u = work_infer e l" "inst_exp f id e = exp_var_f x" "inst_conts f id l = k"
    using I by (cases u) auto
  have e: "e = exp_var_f x" using W(2) by (cases e) auto
  have "(x,dbind_typ A) \<in> set (inst_env f G)" using E P by simp
  then obtain B where B: "(x,abind_var_typ B) \<in> set (awl_to_aenv G)" "inst_type f B = A"
    using inst_env_bind_inv by blast
  show "a_wl_red (aworklist_cons_work G u)" unfolding W(1) e
    apply (rule a_wl_red.a_wl_red__inf_var[OF B(1)], rule solve_trace[OF S, where f=f])
    using F E W B by (auto intro: wf_binding_type)
qed

lemma body_ground:
  assumes F: "admissible f G" and X: "x \<notin> wdom G" and R: "wrigids G = {}"
  assumes S: "scoped_exp_at 0 1 (tys G) (tms G) e" "scoped_type_at 0 (tys G) A" "scoped_type_at 0 (tys G) B"
  defines "J \<equiv> aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A))
             (work_check (open_exp_wrt_exp e (exp_var_f x)) B)"
  defines "g \<equiv> f(x:=typ_var_f x)"
  shows "admissible g J"
    and "erase_worklist g J = decl_work (work_check (open_exp_wrt_exp (inst_exp f id e) (exp_var_f x)) (inst_type f B)) #
        decl_bind x (dbind_typ (inst_type f A)) # erase_worklist f G"
proof -
  let ?U = "aworklist_cons_var G x (abind_var_typ A)"
  have W: "wf_worklist ?U" using F X R S by simp
  have V: "admissible g ?U" "erase_worklist g G = erase_worklist f G"
    using ground_insert[OF F W] unfolding g_def by simp_all
  show "admissible g J"
    using V R S unfolding J_def by (auto intro: scoped_exp_open_exp_fresh)
  show "erase_worklist g J = decl_work (work_check (open_exp_wrt_exp (inst_exp f id e) (exp_var_f x)) (inst_type f B)) #
        decl_bind x (dbind_typ (inst_type f A)) # erase_worklist f G"
    using V inst_fresh_type[OF S(2) X, of f "typ_var_f x"] inst_fresh_type[OF S(3) X, of f "typ_var_f x"]
      inst_fresh_exp[OF S(1) X, of f "typ_var_f x"]
    unfolding J_def g_def by (simp add: fun_upd_def inst_exp_open_exp)
qed

lemma solve_check_abs_raw:
  assumes F: "admissible f G" "wrigids G = {}"
  assumes S: "scoped_exp_at 0 1 (tys G) (tms G) e" "scoped_type_at 0 (tys G) A" "scoped_type_at 0 (tys G) B"
  assumes Shape: "C = typ_arrow A B \<or> (C = typ_top \<and> A = typ_bot \<and> B = typ_top)"
  assumes H: "\<And>x. x \<notin> set L \<Longrightarrow> trace_solvable
     (decl_work (work_check (open_exp_wrt_exp (inst_exp f id e) (exp_var_f x)) (inst_type f B)) #
        decl_bind x (dbind_typ (inst_type f A)) # erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_check (exp_abs e) C))"
proof -
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain L0 where N: "set L0 = wdom G \<union> set L" using finite_list[OF Fin] by blast
  have K: "\<forall>x. x \<notin> set L0 \<longrightarrow> a_wl_red
    (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A)) (work_check (open_exp_wrt_exp e (exp_var_f x)) B))"
  proof (intro allI impI)
    fix x assume X: "x \<notin> set L0"
    have XL: "x \<notin> set L" and XG: "x \<notin> wdom G" using X N by simp_all
    show "a_wl_red (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ A)) (work_check (open_exp_wrt_exp e (exp_var_f x)) B))"
      by (rule solve_trace[OF H[OF XL] body_ground[OF F(1) XG F(2) S]])
  qed
  show ?thesis using Shape K by (auto intro: a_wl_red.a_wl_red__chk_absarrow[where L=L0] a_wl_red.a_wl_red__chk_abstop[where L=L0])
qed

lemma solve_chk_abstop:
  assumes H: "\<And>x. x \<notin> set L \<Longrightarrow> trace_solvable
    (decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top) # decl_bind x (dbind_typ typ_bot) # T)"
  shows "trace_solvable (decl_work (work_check (exp_abs e) typ_top) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_check (exp_abs e) typ_top"
  obtain a B where W: "w = work_check a B" "inst_exp f id a = exp_abs e" "inst_type f B = typ_top" using I by (cases w) auto
  obtain d where D: "a = exp_abs d" "inst_exp f id d = e" using W(2) by (cases a) auto
  have V: "admissible f G" "scoped_type_at 0 (tys G) B" "valuation_at f G" using W F by simp_all
  have B: "B = typ_top" by (rule inst_typ_top[OF V(3,2) W(3)])
  show "a_wl_red (aworklist_cons_work G w)" unfolding W(1) D(1) B
    apply (rule solve_check_abs_raw[where f=f and A=typ_bot and B=typ_top and L=L])
    using F W D E H by auto
qed

lemma solve_chk_absarrow:
  assumes H: "\<And>x. x \<notin> set L \<Longrightarrow> trace_solvable
    (decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) B) # decl_bind x (dbind_typ A) # T)"
  shows "trace_solvable (decl_work (work_check (exp_abs e) (typ_arrow A B)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_check (exp_abs e) (typ_arrow A B)"
  obtain a C where W: "w = work_check a C" "inst_exp f id a = exp_abs e" "inst_type f C = typ_arrow A B" using I by (cases w) auto
  obtain d where D: "a = exp_abs d" "inst_exp f id d = e" using W(2) by (cases a) auto
  have V: "admissible f G" "scoped_type_at 0 (tys G) C" "wrigids G = {}" "scoped_exp_at 0 1 (tys G) (tms G) d"
    using W D F by simp_all
  show "a_wl_red (aworklist_cons_work G w)"
  proof (cases C)
    case (typ_arrow U V0)
    show ?thesis unfolding W(1) D(1) typ_arrow
      apply (rule solve_check_abs_raw[where f=f and A=U and B=V0 and L=L])
      using F W D E H typ_arrow by auto
  next
    case (typ_var_f X)
    have SX: "X \<in> tys G" and FX: "f X = typ_arrow A B" using V W typ_var_f by simp_all
    have M: "X \<in> wexistentials G" "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
      by (rule mono_arrow_instance[OF V(1) SX FX])+
    have Bound: "(X,abind_etvar_empty) \<in> set (awl_to_aenv G)" using M(1) by (simp add: existential_names_def)
    have Fin: "finite (wdom G \<union> set L)" by simp
    obtain L0 where N: "set L0 = wdom G \<union> set L" using finite_list[OF Fin] by blast
    show ?thesis unfolding W(1) D(1) typ_var_f
    proof (rule a_wl_red.a_wl_red__chk_absetvar[OF Bound, where L=L0], intro allI impI)
      fix x u v H0 S0
      assume N0: "x \<notin> set L0" "u \<notin> set L0 \<union> {x}" "v \<notin> set L0 \<union> {x} \<union> {u}"
      let ?G0 = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
      let ?J = "aworklist_cons_work (aworklist_cons_var ?G0 x (abind_var_typ (typ_var_f u)))
                   (work_check (open_exp_wrt_exp d (exp_var_f x)) (typ_var_f v))"
      let ?U = "typ_arrow (typ_var_f u) (typ_var_f v)"
      let ?f = "f(u:=A,v:=B)"
      let ?g = "?f(x:=typ_var_f x)"
      assume R: "aworklist_subst ?J X ?U H0 S0"
      have NU: "u \<notin> wdom G" "v \<notin> insert u (wdom G)" "x \<notin> wdom ?G0" "x \<notin> set L"
        using N N0 by auto
      have F0a: "admissible ?f ?G0"
        by (rule extend_arrow_valuation(1)[OF V(1) NU(1,2) M(2,3)])
      have F0b: "erase_worklist ?f ?G0 = T"
        using extend_arrow_valuation(2)[OF V(1) NU(1,2) M(2,3)] E by simp
      note F0 = F0a F0b
      have DV: "scoped_exp_at 0 1 (tys ?G0) (tms ?G0) d"
        using V(4) by (auto intro: scoped_exp_at_mono)
      have S: "scoped_type_at 0 (tys ?G0) (typ_var_f u)" "scoped_type_at 0 (tys ?G0) (typ_var_f v)" by simp_all
      have DE: "inst_exp ?f id d = e" using NU D(2)
        by (simp add: inst_fresh_exp[OF V(4)])
      have R0: "wrigids ?G0 = {}" using V(3) by simp
      have B0: "admissible ?g ?J"
        and E0: "erase_worklist ?g ?J =
          decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) B) # decl_bind x (dbind_typ A) # T"
        using body_ground[OF F0(1) NU(3) R0 DV S] F0(2) DE NU by auto
      have Mono: "a_mono_typ (awl_to_aenv ?J) ?U" by (simp add: a_mono_characterization)
      have Fresh: "X \<notin> ftvar_in_typ ?U" "?g X = inst_type ?g ?U"
        using NU N N0 FX Bound by (auto dest: bound_name_in_dom)
      show "a_wl_red (awl_app (subst_typ_in_aworklist ?U X S0) H0)"
        by (rule solve_subst_trace[OF R B0 Mono Fresh]) (unfold E0, rule H[OF NU(4)])
    qed
  qed (use W in auto)
qed

lemma solve_inf_tabs:
  assumes S: "\<And>x. x \<notin> set L \<Longrightarrow> trace_solvable
    (decl_work (work_check (open_exp_wrt_typ e (typ_var_f x)) (open_typ_wrt_typ A (typ_var_f x))) #
       decl_bind x dbind_tvar_empty # decl_work (work_applys k (typ_all A)) # T)"
  shows "trace_solvable (decl_work (work_infer (exp_tabs (exp_anno e A)) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_infer (exp_tabs (exp_anno e A)) k"
  obtain a l where W: "w = work_infer a l" "inst_exp f id a = exp_tabs (exp_anno e A)" "inst_conts f id l = k"
    using I by (cases w) auto
  obtain t where A: "a = exp_tabs t" "inst_exp f id t = exp_anno e A" using W(2) by (cases a) auto
  obtain e0 A0 where D: "t = exp_anno e0 A0" "inst_exp f id e0 = e" "inst_type f A0 = A"
    using A(2) by (cases t) auto
  have V: "admissible f G" and P: "wrigids G = {}" "scoped_exp_at 1 0 (tys G) (tms G) e0"
    "scoped_type_at 0 (tys G) (typ_all A0)" "scoped_conts (tys G) (tms G) l"
    using F W A D by auto
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain L0 where L0: "set L0 = wdom G \<union> set L" using finite_list[OF Fin] by blast
  show "a_wl_red (aworklist_cons_work G w)" unfolding W(1) A(1) D(1)
  proof (rule a_wl_red.a_wl_red__inf_tabs[where L=L0], intro allI impI)
    fix x assume X: "x \<notin> set L0"
    let ?I = "aworklist_cons_work G (work_applys l (typ_all A0))"
    let ?J = "aworklist_cons_var ?I x abind_tvar_empty"
    let ?g = "f(x:=typ_var_f x)"
    let ?w = "work_check (open_exp_wrt_typ e0 (typ_var_f x)) (open_typ_wrt_typ A0 (typ_var_f x))"
    have XG: "x \<notin> wdom G" and XL: "x \<notin> set L" using X L0 by simp_all
    have WJ: "admissible f ?I" "wf_worklist ?J" using V P XG by simp_all
    have Q: "admissible ?g ?J" "erase_worklist ?g ?I = erase_worklist f ?I"
      using ground_insert[OF WJ] by simp_all
    have D1: "inst_exp ?g id e0 = e" "inst_type ?g A0 = A"
      using D P XG by (auto simp: inst_fresh_exp inst_fresh_type)
    show "a_wl_red (aworklist_cons_work ?J ?w)"
      apply (rule solve_trace[OF S[OF XL], where f="?g"])
      using Q P D D1 W E by (auto simp: inst_type_open inst_exp_open_typ
        intro: scoped_type_at_open scoped_type_at_mono scoped_exp_open_typ_fresh)
  qed
qed

lemma solve_inf_abs_mono:
  assumes M: "d_mono_typ (trace_env T) A" "d_mono_typ (trace_env T) B"
    and S: "\<And>x. x \<notin> set L \<Longrightarrow> trace_solvable
       (decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) B) #
        decl_bind x (dbind_typ A) # decl_work (work_applys k (typ_arrow A B)) # T)"
  shows "trace_solvable (decl_work (work_infer (exp_abs e) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_infer (exp_abs e) k"
  obtain a l where W: "w = work_infer a l" "inst_exp f id a = exp_abs e" "inst_conts f id l = k"
    using I by (cases w) auto
  obtain e0 where D: "a = exp_abs e0" "inst_exp f id e0 = e" using W(2) by (cases a) auto
  have V: "admissible f G" "wrigids G = {}" "scoped_exp_at 0 1 (tys G) (tms G) e0" "scoped_conts (tys G) (tms G) l"
    using F W D by auto
  have M0: "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B" using M E by simp_all
  have Fin: "finite (wdom G \<union> set L)" by simp
  obtain L0 where L0: "set L0 = wdom G \<union> set L" using finite_list[OF Fin] by blast
  show "a_wl_red (aworklist_cons_work G w)" unfolding W(1) D(1)
  proof (rule a_wl_red.a_wl_red__inf_abs_mono[where L=L0], intro allI impI)
    fix x u v assume X: "x \<notin> set L0" "u \<notin> set L0 \<union> {x}" "v \<notin> set L0 \<union> {x} \<union> {u}"
    let ?G0 = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
    let ?I = "aworklist_cons_work ?G0 (work_applys l (typ_arrow (typ_var_f u) (typ_var_f v)))"
    let ?J = "aworklist_cons_work (aworklist_cons_var ?I x (abind_var_typ (typ_var_f u)))
                   (work_check (open_exp_wrt_exp e0 (exp_var_f x)) (typ_var_f v))"
    let ?f = "f(u:=A,v:=B)"
    let ?g = "?f(x:=typ_var_f x)"
    have U: "u \<notin> wdom G" "v \<notin> insert u (wdom G)" "x \<notin> wdom ?I" "x \<notin> set L" using X L0 by auto
    have F0a: "admissible ?f ?G0"
      by (rule extend_arrow_valuation(1)[OF V(1) U(1,2) M0])
    have F0b: "erase_worklist ?f ?G0 = T"
      using extend_arrow_valuation(2)[OF V(1) U(1,2) M0] E by simp
    note F0 = F0a F0b
    have V0: "admissible ?f ?I" "wrigids ?I = {}" "scoped_exp_at 0 1 (tys ?I) (tms ?I) e0"
      using V F0 by (auto intro: scoped_cont_mono scoped_exp_at_mono)
    have R0: "inst_exp ?f id e0 = e" "inst_conts ?f id l = k"
      using U D W by (simp_all add: inst_fresh_exp[OF V(3)] inst_fresh_cont(1)[OF V(4)])
    have Edge: "admissible ?g ?J"
       "erase_worklist ?g ?J = decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) B) #
        decl_bind x (dbind_typ A) # decl_work (work_applys k (typ_arrow A B)) # T"
      using body_ground[OF V0(1) U(3) V0(2,3), where A="typ_var_f u" and B="typ_var_f v"] R0 F0 U by auto
    show "a_wl_red ?J" by (rule solve_trace[OF S[OF U(4)] Edge])
  qed
qed

lemma erase_work_eq:
  assumes E: "erase_worklist f (aworklist_cons_work G w) = erase_worklist f (aworklist_cons_work H u)"
  shows "erase_worklist f G = erase_worklist f H" "inst_work f id w = inst_work f id u"
  using E by (simp_all only: erase_worklist.simps list.inject decl_entry.inject)

lemma solve_infabs_arr:
  assumes S: "trace_solvable (decl_work (work_applyd k A B) # T)"
  shows "trace_solvable (decl_work (work_infabs (typ_arrow A B) k) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_infabs (typ_arrow A B) k"
  obtain C l where W: "w = work_infabs C l" "inst_type f C = typ_arrow A B" "inst_contd f id l = k"
    using I by (cases w) auto
  have V: "admissible f G" "scoped_type_at 0 (tys G) C" "wrigids G = {}" "scoped_contd (tys G) (tms G) l"
    using F W by simp_all
  show "a_wl_red (aworklist_cons_work G w)"
  proof (cases C)
    case (typ_arrow U V0)
    show ?thesis unfolding W(1) typ_arrow
      apply (rule solve_raw_infabs[where f=f])
      using F W E S typ_arrow by auto
  next
    case (typ_var_f X)
    have SX: "X \<in> tys G" and FX: "f X = typ_arrow A B" using V W typ_var_f by simp_all
    have M: "X \<in> wexistentials G" "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
      by (rule mono_arrow_instance[OF V(1) SX FX])+
    have Bound: "(X,abind_etvar_empty) \<in> set (awl_to_aenv G)" using M(1) by (simp add: existential_names_def)
    obtain L0 where N: "set L0 = wdom G" using finite_list[of "wdom G"] by auto
    show ?thesis unfolding W(1) typ_var_f
    proof (rule a_wl_red.a_wl_red__infabs_etvar[OF Bound, where L=L0], intro allI impI)
      fix u v H S0
      assume NU0: "u \<notin> set L0" "v \<notin> set L0 \<union> {u}"
      let ?G0 = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
      let ?U = "typ_arrow (typ_var_f u) (typ_var_f v)"
      let ?w = "work_infabs ?U l"
      let ?J = "aworklist_cons_work ?G0 ?w"
      let ?g = "f(u:=A,v:=B)"
      assume R: "aworklist_subst ?J X ?U H S0"
      have NU: "u \<notin> wdom G" "v \<notin> insert u (wdom G)" using N NU0 by simp_all
      have F0a: "admissible ?g ?G0"
        by (rule extend_arrow_valuation(1)[OF V(1) NU M(2,3)])
      have F0b: "erase_worklist ?g ?G0 = T"
        using extend_arrow_valuation(2)[OF V(1) NU M(2,3)] E by simp
      note F0 = F0a F0b
      obtain S' where SS: "S0 = aworklist_cons_work S' ?w" using split_top_work[OF R] by blast
      let ?J' = "awl_app (subst_typ_in_aworklist ?U X S0) H"
      have FJ: "admissible ?g ?J" using F0 V by (auto intro: scoped_cont_mono)
      have Mono: "a_mono_typ (awl_to_aenv ?J) ?U" by (simp add: a_mono_characterization)
      have Fresh: "X \<notin> ftvar_in_typ ?U" "?g X = inst_type ?g ?U"
        using NU FX Bound by (auto dest: bound_name_in_dom)
      note FR0 = aworklist_subst_forward[OF R FJ Mono Fresh]
      have FR1: "admissible ?g ?J'" by (rule FR0[THEN conjunct1])
      have FR2: "erase_worklist ?g ?J' = erase_worklist ?g ?J"
        by (rule FR0[THEN conjunct2, THEN sym])
      note FR = FR1 FR2
      have Inst: "inst_contd ?g id l = k" using NU W(3) by (simp add: inst_fresh_cont(2)[OF V(4)])
      let ?K = "awl_app (subst_typ_in_aworklist ?U X S') H"
      let ?l = "subst_typ_in_contd ?U X l"
      have J0: "?J' = aworklist_cons_work ?K (work_infabs ?U ?l)" using SS Fresh by auto
      note Inner = erase_work_eq[OF FR(2)[unfolded J0]]
      have E0: "inst_contd ?g id ?l = k" using Inner(2) Inst by simp
      have Tail: "erase_worklist ?g ?K = T" using Inner(1) F0(2) by simp
      have UV: "u \<noteq> v" using NU by auto
      show "a_wl_red ?J'" unfolding J0
        apply (rule solve_raw_infabs[OF FR(1)[unfolded J0]])
        using S E0 Tail UV by simp
    qed
  qed (use W in auto)
qed

lemma solve_mono_sub:
  assumes M: "d_mono_typ (trace_env T) A" "d_mono_typ (trace_env T) B"
    and D: "d_sub (trace_env T) A B" and S: "trace_solvable T"
  shows "trace_solvable (decl_work (work_sub A B) # T)"
proof -
  have SH: "mono_shape A" "mono_shape B" using M by (simp_all add: d_mono_characterization)
  have "A=B" by (rule mono_sub_reflect[OF D SH])
  then show ?thesis using solve_ordinary_reflexive[OF SH(2) S] by simp
qed

lemma solve_split_left:
  assumes F: "admissible f G" and P: "scoped_type_at 0 (tys G) P" "scoped_type_at 0 (tys G) Q"
    and Bound: "(X,abind_etvar_empty) \<in> set (awl_to_aenv G)"
    and Mono: "\<not> a_mono_typ (awl_to_aenv G) (typ_arrow P Q)"
    and M: "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
    and E: "f X = typ_arrow A B"
    and S: "trace_solvable (decl_work (work_sub B (inst_type f Q)) # decl_work (work_sub (inst_type f P) A) # erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_sub (typ_var_f X) (typ_arrow P Q)))"
proof -
  obtain L where N: "set L = wdom G" using finite_list[of "wdom G"] by auto
  show ?thesis
  proof (rule a_wl_red.a_wl_red__sub_arrow1[OF Bound Mono[unfolded not_def], where L=L], intro allI impI)
    fix u v H S0 assume NU0: "u \<notin> set L" "v \<notin> set L \<union> {u}"
    let ?G0 = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
    let ?U = "typ_arrow (typ_var_f u) (typ_var_f v)"
    let ?w = "work_sub (typ_var_f X) (typ_arrow P Q)"
    let ?J = "aworklist_cons_work ?G0 ?w"
    let ?g = "f(u:=A,v:=B)"
    assume R: "aworklist_subst ?J X ?U H S0"
    have NU: "u \<notin> wdom G" "v \<notin> insert u (wdom G)" using N NU0 by simp_all
    have F0a: "admissible ?g ?G0"
      by (rule extend_arrow_valuation(1)[OF F NU M])
    have F0b: "erase_worklist ?g ?G0 = erase_worklist f G"
      using extend_arrow_valuation(2)[OF F NU M] by simp
    note F0 = F0a F0b
    obtain S' where SS: "S0 = aworklist_cons_work S' ?w" using split_top_work[OF R] by blast
    let ?J' = "awl_app (subst_typ_in_aworklist ?U X S0) H"
    have SX: "X \<in> tys G" using Bound by (simp add: a_type_names_def)
    have FJ: "admissible ?g ?J" using F0 P SX by (auto intro: scoped_type_at_mono)
    have Mono0: "a_mono_typ (awl_to_aenv ?J) ?U" by (simp add: a_mono_characterization)
    have Fresh: "X \<notin> ftvar_in_typ ?U" "?g X = inst_type ?g ?U"
      using NU E Bound by (auto dest: bound_name_in_dom)
    note FR0 = aworklist_subst_forward[OF R FJ Mono0 Fresh]
    have FR1: "admissible ?g ?J'" by (rule FR0[THEN conjunct1])
    have FR2: "erase_worklist ?g ?J' = erase_worklist ?g ?J"
      by (rule FR0[THEN conjunct2, THEN sym])
    note FR = FR1 FR2
    have Inst: "inst_type ?g P = inst_type f P" "inst_type ?g Q = inst_type f Q"
      using NU by (simp_all add: inst_fresh_type[OF P(1)] inst_fresh_type[OF P(2)])
    let ?K = "awl_app (subst_typ_in_aworklist ?U X S') H"
    let ?P = "subst_typ_in_typ ?U X P"
    let ?Q = "subst_typ_in_typ ?U X Q"
    have J0: "?J' = aworklist_cons_work ?K (work_sub ?U (typ_arrow ?P ?Q))" using SS Fresh by auto
    note Inner = erase_work_eq[OF FR(2)[unfolded J0]]
    have E0: "inst_type ?g ?P = inst_type f P" "inst_type ?g ?Q = inst_type f Q"
      using Inner(2) Inst by (simp_all only: inst_work.simps inst_type.simps(6) work.inject utype.inject)
    have Tail: "erase_worklist ?g ?K = erase_worklist f G" using Inner(1) F0(2) by simp
    have UV: "u \<noteq> v" using NU by auto
    show "a_wl_red ?J'" unfolding J0
      apply (rule solve_raw_arrow[OF FR(1)[unfolded J0]])
      using S E0 Tail UV by simp
  qed
qed

lemma solve_split_right:
  assumes F: "admissible f G" and P: "scoped_type_at 0 (tys G) P" "scoped_type_at 0 (tys G) Q"
    and Bound: "(X,abind_etvar_empty) \<in> set (awl_to_aenv G)"
    and Mono: "\<not> a_mono_typ (awl_to_aenv G) (typ_arrow P Q)"
    and M: "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
    and E: "f X = typ_arrow A B"
    and S: "trace_solvable (decl_work (work_sub (inst_type f Q) B) # decl_work (work_sub A (inst_type f P)) # erase_worklist f G)"
  shows "a_wl_red (aworklist_cons_work G (work_sub (typ_arrow P Q) (typ_var_f X)))"
proof -
  obtain L where N: "set L = wdom G" using finite_list[of "wdom G"] by auto
  show ?thesis
  proof (rule a_wl_red.a_wl_red__sub_arrow2[OF Bound Mono[unfolded not_def], where L=L], intro allI impI)
    fix u v H S0 assume NU0: "u \<notin> set L" "v \<notin> set L \<union> {u}"
    let ?G0 = "aworklist_cons_var (aworklist_cons_var G u abind_etvar_empty) v abind_etvar_empty"
    let ?U = "typ_arrow (typ_var_f u) (typ_var_f v)"
    let ?w = "work_sub (typ_arrow P Q) (typ_var_f X)"
    let ?J = "aworklist_cons_work ?G0 ?w"
    let ?g = "f(u:=A,v:=B)"
    assume R: "aworklist_subst ?J X ?U H S0"
    have NU: "u \<notin> wdom G" "v \<notin> insert u (wdom G)" using N NU0 by simp_all
    have F0a: "admissible ?g ?G0"
      by (rule extend_arrow_valuation(1)[OF F NU M])
    have F0b: "erase_worklist ?g ?G0 = erase_worklist f G"
      using extend_arrow_valuation(2)[OF F NU M] by simp
    note F0 = F0a F0b
    obtain S' where SS: "S0 = aworklist_cons_work S' ?w" using split_top_work[OF R] by blast
    let ?J' = "awl_app (subst_typ_in_aworklist ?U X S0) H"
    have SX: "X \<in> tys G" using Bound by (simp add: a_type_names_def)
    have FJ: "admissible ?g ?J" using F0 P SX by (auto intro: scoped_type_at_mono)
    have Mono0: "a_mono_typ (awl_to_aenv ?J) ?U" by (simp add: a_mono_characterization)
    have Fresh: "X \<notin> ftvar_in_typ ?U" "?g X = inst_type ?g ?U"
      using NU E Bound by (auto dest: bound_name_in_dom)
    note FR0 = aworklist_subst_forward[OF R FJ Mono0 Fresh]
    have FR1: "admissible ?g ?J'" by (rule FR0[THEN conjunct1])
    have FR2: "erase_worklist ?g ?J' = erase_worklist ?g ?J"
      by (rule FR0[THEN conjunct2, THEN sym])
    note FR = FR1 FR2
    have Inst: "inst_type ?g P = inst_type f P" "inst_type ?g Q = inst_type f Q"
      using NU by (simp_all add: inst_fresh_type[OF P(1)] inst_fresh_type[OF P(2)])
    let ?K = "awl_app (subst_typ_in_aworklist ?U X S') H"
    let ?P = "subst_typ_in_typ ?U X P"
    let ?Q = "subst_typ_in_typ ?U X Q"
    have J0: "?J' = aworklist_cons_work ?K (work_sub (typ_arrow ?P ?Q) ?U)" using SS Fresh by auto
    note Inner = erase_work_eq[OF FR(2)[unfolded J0]]
    have E0: "inst_type ?g ?P = inst_type f P" "inst_type ?g ?Q = inst_type f Q"
      using Inner(2) Inst by (simp_all only: inst_work.simps inst_type.simps(6) work.inject utype.inject)
    have Tail: "erase_worklist ?g ?K = erase_worklist f G" using Inner(1) F0(2) by simp
    have UV: "u \<noteq> v" using NU by auto
    show "a_wl_red ?J'" unfolding J0
      apply (rule solve_raw_arrow[OF FR(1)[unfolded J0]])
      using S E0 Tail UV by simp
  qed
qed

lemma solve_sub_arrow:
  assumes D: "d_sub (trace_env T) (typ_arrow A B) (typ_arrow C D0)" and T: "trace_solvable T"
    and H: "trace_solvable (decl_work (work_sub B D0) # decl_work (work_sub C A) # T)"
  shows "trace_solvable (decl_work (work_sub (typ_arrow A B) (typ_arrow C D0)) # T)"
proof (rule solve_work)
  fix f G w
  assume F: "admissible f (aworklist_cons_work G w)" and E: "erase_worklist f G = T"
    and I: "inst_work f id w = work_sub (typ_arrow A B) (typ_arrow C D0)"
  obtain P Q where W: "w = work_sub P Q" "inst_type f P = typ_arrow A B" "inst_type f Q = typ_arrow C D0"
    using I by (cases w) auto
  have V: "admissible f G" "scoped_type_at 0 (tys G) P" "scoped_type_at 0 (tys G) Q" "valuation_at f G"
    using F W by simp_all
  have BothMono: "a_wl_red (aworklist_cons_work G w)"
    if "a_mono_typ (awl_to_aenv G) P" "a_mono_typ (awl_to_aenv G) Q"
  proof -
    have M: "d_mono_typ (trace_env T) (typ_arrow A B)" "d_mono_typ (trace_env T) (typ_arrow C D0)"
      using inst_mono[OF V(4) that(1)] inst_mono[OF V(4) that(2)] E W by simp_all
    show ?thesis using F E I by (auto intro: solve_trace[OF solve_mono_sub[OF M D T]])
  qed
  show "a_wl_red (aworklist_cons_work G w)"
  proof (cases P)
    case (typ_arrow P1 P2)
    show ?thesis
    proof (cases Q)
      case (typ_arrow Q1 Q2)
      show ?thesis unfolding W(1) \<open>P = typ_arrow P1 P2\<close> typ_arrow
        apply (rule solve_raw_arrow[where f=f])
        using F W E H typ_arrow \<open>P = typ_arrow P1 P2\<close> by simp_all
    next
      case (typ_var_f X)
      have SX: "X \<in> tys G" and FX: "f X = typ_arrow C D0" using V W typ_var_f by simp_all
      have M: "X \<in> wexistentials G" "d_mono_typ (inst_env f G) C" "d_mono_typ (inst_env f G) D0"
        by (rule mono_arrow_instance[OF V(1) SX FX])+
      show ?thesis
      proof (cases "a_mono_typ (awl_to_aenv G) P")
        case True
        then show ?thesis using M(1) typ_var_f by (auto simp: a_mono_characterization intro: BothMono)
      next
        case False
        show ?thesis unfolding W(1) \<open>P = typ_arrow P1 P2\<close> typ_var_f
          apply (rule solve_split_right[OF V(1), where A=C and B=D0])
          using V M FX E W H False typ_var_f \<open>P = typ_arrow P1 P2\<close> by (simp_all add: existential_names_def)
      qed
    qed (use W in auto)
  next
    case (typ_var_f X)
    have SX: "X \<in> tys G" and FX: "f X = typ_arrow A B" using V W typ_var_f by simp_all
    have M: "X \<in> wexistentials G" "d_mono_typ (inst_env f G) A" "d_mono_typ (inst_env f G) B"
      by (rule mono_arrow_instance[OF V(1) SX FX])+
    have MP: "a_mono_typ (awl_to_aenv G) P" using M(1) typ_var_f by (simp add: a_mono_characterization)
    show ?thesis
    proof (cases "a_mono_typ (awl_to_aenv G) Q")
      case True
      show ?thesis by (rule BothMono[OF MP True])
    next
      case False
      obtain C' D' where AQ: "Q = typ_arrow C' D'"
        using inst_arrow_inv[OF W(3)] V False
        by (auto dest: mono_arrow_instance(1)[OF V(1)] simp: a_mono_characterization)
      show ?thesis unfolding W(1) typ_var_f AQ
        apply (rule solve_split_left[OF V(1), where A=A and B=B])
        using V M FX E W H False AQ by (simp_all add: existential_names_def)
    qed
  qed (use W in auto)
qed

lemma solve_d_sub:
  "d_sub P A B \<Longrightarrow> trace_env T = P \<Longrightarrow> trace_solvable T \<Longrightarrow>
   trace_solvable (decl_work (work_sub A B) # T)"
proof (induction arbitrary: T rule: d_sub.induct)
  case d_sub__unit
  then show ?case by (simp add: solve_ordinary_reflexive)
next
  case d_sub__tvar
  then show ?case by (simp add: solve_ordinary_reflexive)
next
  case (d_sub__arrow P B1 A1 A2 B2)
  have S1: "trace_solvable (decl_work (work_sub B1 A1) # T)"
    using d_sub__arrow.IH(1) d_sub__arrow.prems by simp
  have S2: "trace_solvable (decl_work (work_sub A2 B2) # decl_work (work_sub B1 A1) # T)"
    using d_sub__arrow.IH(2) d_sub__arrow.prems S1 by simp
  show ?case
    by (rule solve_sub_arrow[OF _ d_sub__arrow.prems(2) S2])
       (use d_sub__arrow.hyps d_sub__arrow.prems in \<open>auto intro: d_sub.d_sub__arrow\<close>)
next
  case (d_sub__all L A B P)
  show ?case
  proof (rule solve_sub_all[where L=L])
    fix x assume X: "x \<notin> set L"
    let ?U = "decl_bind x dbind_stvar_empty # T"
    have V: "trace_env ?U = (x,dbind_stvar_empty) # P" using d_sub__all.prems by simp
    have S: "trace_solvable ?U" by (rule solve_bind[OF d_sub__all.prems(2)])
    show "trace_solvable (decl_work (work_sub (open_typ_wrt_typ A (typ_var_f x)) (open_typ_wrt_typ B (typ_var_f x))) # ?U)"
      using d_sub__all.IH X V S by blast
  qed
next
  case d_sub__alll
  then show ?case by (auto intro: solve_sub_alll)
qed (auto intro: solve_sub_top solve_sub_bot solve_sub_intersection1 solve_sub_intersection2 solve_sub_intersection3
                 solve_sub_union1 solve_sub_union2 solve_sub_union3)

lemma solve_d_infabs:
  "d_infabs P A B C \<Longrightarrow> trace_env T = P \<Longrightarrow>
   trace_solvable (decl_work (work_applyd k B C) # T) \<Longrightarrow> trace_solvable (decl_work (work_infabs A k) # T)"
proof (induction arbitrary: T k rule: d_infabs.induct)
  case d_infabs__bot
  then show ?case by (auto intro: solve_infabs_bot solve_infabs_arr)
next
  case (d_infabs__union P A1 B1 C1 A2 B2 C2)
  have S0: "trace_solvable (decl_work (work_unioninfabs B1 C1 B2 C2 k) # T)"
    by (rule solve_unioninfabs[OF d_infabs__union.prems(2)])
  have S1: "trace_solvable (decl_work (work_applyd (contd_unioninfabs B1 C1 k) B2 C2) # T)"
    by (rule solve_applyd[OF apply_contd.apply_contd__unioninfabs S0])
  have S2: "trace_solvable (decl_work (work_infabs A2 (contd_unioninfabs B1 C1 k)) # T)"
    by (rule d_infabs__union.IH(2)[OF d_infabs__union.prems(1) S1])
  have S3: "trace_solvable (decl_work (work_infabsunion B1 C1 A2 k) # T)"
    by (rule solve_infabsunion[OF S2])
  have S4: "trace_solvable (decl_work (work_applyd (contd_infabsunion A2 k) B1 C1) # T)"
    by (rule solve_applyd[OF apply_contd.apply_contd__infabsunion S3])
  show ?case by (rule solve_infabs_union[OF d_infabs__union.IH(1)[OF d_infabs__union.prems(1) S4]])
qed (auto intro: solve_infabs_arr solve_infabs_all solve_infabs_inter1 solve_infabs_inter2)

lemma solve_d_inftapp:
  "d_inftapp P A B C \<Longrightarrow> trace_env T = P \<Longrightarrow>
   trace_solvable (decl_work (work_applys k C) # T) \<Longrightarrow> trace_solvable (decl_work (work_inftapp A B k) # T)"
proof (induction arbitrary: T k rule: d_inftapp.induct)
  case (d_inftapp__union P A1 B C1 A2 C2)
  have S0: "trace_solvable (decl_work (work_unioninftapp C1 C2 k) # T)"
    by (rule solve_unioninftapp[OF d_inftapp__union.prems(2)])
  have S1: "trace_solvable (decl_work (work_applys (conts_unioninftapp C1 k) C2) # T)"
    by (rule solve_applys[OF apply_conts.apply_conts__unioninftapp S0])
  have S2: "trace_solvable (decl_work (work_inftapp A2 B (conts_unioninftapp C1 k)) # T)"
    by (rule d_inftapp__union.IH(2)[OF d_inftapp__union.prems(1) S1])
  have S3: "trace_solvable (decl_work (work_inftappunion C1 A2 B k) # T)"
    by (rule solve_inftappunion[OF S2])
  have S4: "trace_solvable (decl_work (work_applys (conts_inftappunion A2 B k) C1) # T)"
    by (rule solve_applys[OF apply_conts.apply_conts__inftappunion S3])
  show ?case by (rule solve_inftapp_union[OF d_inftapp__union.IH(1)[OF d_inftapp__union.prems(1) S4]])
qed (auto intro: solve_inftapp_bot solve_inftapp_all solve_inftapp_inter1 solve_inftapp_inter2)

fun compile_typing where
  "compile_typing P e typingmode__chk A = (\<forall>T. trace_env T = P \<longrightarrow> trace_solvable T \<longrightarrow>
      trace_solvable (decl_work (work_check e A) # T))"
| "compile_typing P e typingmode__inf A =
     (\<forall>T k. trace_env T = P \<longrightarrow> trace_solvable (decl_work (work_applys k A) # T) \<longrightarrow>
      trace_solvable (decl_work (work_infer e k) # T))"

lemma solve_d_chk_inf:
  "d_chk_inf P e m A \<Longrightarrow> compile_typing P e m A"
proof (induction rule: d_chk_inf.induct)
  case (d_chk_inf__inf_abs_mono P A B L e)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T k assume E: "trace_env T = P" and T: "trace_solvable (decl_work (work_applys k (typ_arrow A B)) # T)"
    have M: "d_mono_typ (trace_env T) A" "d_mono_typ (trace_env T) B"
      using E d_chk_inf__inf_abs_mono.hyps(1) by (simp_all add: d_mono_characterization)
    show "trace_solvable (decl_work (work_infer (exp_abs e) k) # T)"
    proof (rule solve_inf_abs_mono[OF M, where L=L])
      fix x assume X: "x \<notin> set L"
      let ?U = "decl_bind x (dbind_typ A) # decl_work (work_applys k (typ_arrow A B)) # T"
      have V: "trace_env ?U = (x,dbind_typ A)#P" using E by simp
      have U: "trace_solvable ?U" by (rule solve_bind[OF T])
      show "trace_solvable (decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) B) # ?U)"
        using d_chk_inf__inf_abs_mono.IH X V U by (simp; blast)
    qed
  qed
next
  case (d_chk_inf__inf_tabs L A P e)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T k assume E: "trace_env T = P" and T: "trace_solvable (decl_work (work_applys k (typ_all A)) # T)"
    show "trace_solvable (decl_work (work_infer (exp_tabs (exp_anno e A)) k) # T)"
    proof (rule solve_inf_tabs[where L=L])
      fix x assume X: "x \<notin> set L"
      let ?U = "decl_bind x dbind_tvar_empty # decl_work (work_applys k (typ_all A)) # T"
      have V: "trace_env ?U = (x,dbind_tvar_empty)#P" using E by simp
      have U: "trace_solvable ?U" by (rule solve_bind[OF T])
      show "trace_solvable
        (decl_work (work_check (open_exp_wrt_typ e (typ_var_f x)) (open_typ_wrt_typ A (typ_var_f x))) # ?U)"
        using d_chk_inf__inf_tabs.IH X V U by (simp; blast)
    qed
  qed
next
  case (d_chk_inf__inf_app P e1 A B C e2)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T k assume E: "trace_env T = P" and T: "trace_solvable (decl_work (work_applys k C) # T)"
    have S0: "trace_solvable (decl_work (work_check e2 B) # decl_work (work_applys k C) # T)"
      using d_chk_inf__inf_app.IH(2) E T by simp
    have S1: "trace_solvable (decl_work (work_infapp B C e2 k) # T)" by (rule solve_infapp[OF S0])
    have S2: "trace_solvable (decl_work (work_applyd (contd_infapp e2 k) B C) # T)"
      by (rule solve_applyd[OF apply_contd.apply_contd__infapp S1])
    have S3: "trace_solvable (decl_work (work_infabs A (contd_infapp e2 k)) # T)"
      by (rule solve_d_infabs[OF d_chk_inf__inf_app.hyps(2) E S2])
    have S4: "trace_solvable (decl_work (work_applys (conts_infabs (contd_infapp e2 k)) A) # T)"
      by (rule solve_applys[OF apply_conts.apply_conts__infabs S3])
    have S5: "trace_solvable (decl_work (work_infer e1 (conts_infabs (contd_infapp e2 k))) # T)"
      using d_chk_inf__inf_app.IH(1) E S4 by simp
    show "trace_solvable (decl_work (work_infer (exp_app e1 e2) k) # T)" by (rule solve_inf_app[OF S5])
  qed
next
  case (d_chk_inf__inf_tapp P B e A C)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T k assume E: "trace_env T = P" and T: "trace_solvable (decl_work (work_applys k C) # T)"
    have S0: "trace_solvable (decl_work (work_inftapp A B k) # T)"
      by (rule solve_d_inftapp[OF d_chk_inf__inf_tapp.hyps(3) E T])
    have S1: "trace_solvable (decl_work (work_applys (conts_inftapp B k) A) # T)"
      by (rule solve_applys[OF apply_conts.apply_conts__inftapp S0])
    have S2: "trace_solvable (decl_work (work_infer e (conts_inftapp B k)) # T)"
      using d_chk_inf__inf_tapp.IH E S1 by simp
    show "trace_solvable (decl_work (work_infer (exp_tapp e B) k) # T)" by (rule solve_inf_tapp[OF S2])
  qed
next
  case (d_chk_inf__chk_sub P e B A)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T assume E: "trace_env T = P" and T: "trace_solvable T"
    have S0: "trace_solvable (decl_work (work_sub B A) # T)"
      by (rule solve_d_sub[OF d_chk_inf__chk_sub.hyps(2) E T])
    have S1: "trace_solvable (decl_work (work_applys (conts_sub A) B) # T)"
      by (rule solve_applys[OF apply_conts.apply_conts__sub S0])
    have S2: "trace_solvable (decl_work (work_infer e (conts_sub A)) # T)"
      using d_chk_inf__chk_sub.IH E S1 by simp
    show "trace_solvable (decl_work (work_check e A) # T)" by (rule solve_chk_sub[OF S2])
  qed
next
  case (d_chk_inf__chk_abstop L P e)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T assume E: "trace_env T = P" and T: "trace_solvable T"
    show "trace_solvable (decl_work (work_check (exp_abs e) typ_top) # T)"
    proof (rule solve_chk_abstop[where L=L])
      fix x assume X: "x \<notin> set L"
      let ?U = "decl_bind x (dbind_typ typ_bot) # T"
      have V: "trace_env ?U = (x,dbind_typ typ_bot)#P" using E by simp
      have S: "trace_solvable ?U" by (rule solve_bind[OF T])
      show "trace_solvable (decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top) # ?U)"
        using d_chk_inf__chk_abstop.IH X V S by (simp; blast)
    qed
  qed
next
  case (d_chk_inf__chk_abs P A L e B)
  show ?case
  proof (simp only: compile_typing.simps, intro allI impI)
    fix T assume E: "trace_env T = P" and T: "trace_solvable T"
    show "trace_solvable (decl_work (work_check (exp_abs e) (typ_arrow A B)) # T)"
    proof (rule solve_chk_absarrow[where L=L])
      fix x assume X: "x \<notin> set L"
      let ?U = "decl_bind x (dbind_typ A) # T"
      have V: "trace_env ?U = (x,dbind_typ A)#P" using E by simp
      have S: "trace_solvable ?U" by (rule solve_bind[OF T])
      show "trace_solvable (decl_work (work_check (open_exp_wrt_exp e (exp_var_f x)) B) # ?U)"
        using d_chk_inf__chk_abs.IH X V S by (simp; blast)
    qed
  qed
qed (auto intro: solve_inf_var solve_inf_unit solve_inf_anno solve_chk_inter solve_chk_union1 solve_chk_union2)

theorem a_wl_red_chk_completeness:
  "d_wf_exp [] e \<Longrightarrow> d_wf_typ [] A \<Longrightarrow> d_chk_inf [] e typingmode__chk A \<Longrightarrow>
   a_wl_red (aworklist_cons_work aworklist_empty (work_check e A))"
proof -
  let ?G = "aworklist_cons_work aworklist_empty (work_check e A)"
  assume E: "d_wf_exp [] e" and T: "d_wf_typ [] A" and C: "d_chk_inf [] e typingmode__chk A"
  have S: "scoped_exp_at 0 0 {} {} e" "scoped_type_at 0 {} A"
    using d_wf_exp_scoped[OF E] T by (simp_all add: d_wf_typ_scoped)
  have R: "trace_solvable [decl_work (work_check e A)]" using solve_d_chk_inf[OF C] solve_empty by simp
  show "a_wl_red ?G"
    by (rule solve_trace[OF R, where f=typ_var_f]) (use S in simp_all)
qed

theorem a_wl_red_inf_completeness:
  "d_wf_exp [] e \<Longrightarrow> d_chk_inf [] e typingmode__inf A \<Longrightarrow>
   a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top)))"
proof -
  let ?k = "conts_sub typ_top"
  let ?G = "aworklist_cons_work aworklist_empty (work_infer e ?k)"
  assume E: "d_wf_exp [] e" and C: "d_chk_inf [] e typingmode__inf A"
  have W: "scoped_exp_at 0 0 {} {} e" using d_wf_exp_scoped[OF E] by simp
  have S: "trace_solvable [decl_work (work_sub A typ_top)]" by (rule solve_sub_top[OF solve_empty])
  have K: "trace_solvable [decl_work (work_applys ?k A)]"
    by (rule solve_applys[OF apply_conts.apply_conts__sub S])
  have R: "trace_solvable [decl_work (work_infer e ?k)]" using solve_d_chk_inf[OF C] K by simp
  show "a_wl_red ?G"
    by (rule solve_trace[OF R, where f=typ_var_f]) (use W in simp_all)
qed

end
