theory Task
  imports IDot_Syntax
begin

type_synonym effect = "nat \<times> trm_label"
type_synonym effects = "effect list"
type_synonym eff_ctx = "effects env"

definition singles where "singles xs vs = rev (zip xs vs)"
definition open_rec_list where "open_rec_list opn k x xs = map (opn k x) xs"
definition fv_list where "fv_list fv xs = foldr (\<lambda>x acc. fv x |\<union>| acc) xs {||}"

fun fresh where
  "fresh l 0 [] = True"
| "fresh l 0 (x # xs) = False"
| "fresh l (Suc n) [] = False"
| "fresh l (Suc n) (x # xs) = (x |\<notin>| l \<and> fresh (l |\<union>| {|x|}) n xs)"

inductive ty_defs :: "('a \<Rightarrow> label) \<Rightarrow> (ctx \<Rightarrow> 'a \<Rightarrow> dec \<Rightarrow> bool) \<Rightarrow> ctx \<Rightarrow> 'a list \<Rightarrow> itype \<Rightarrow> bool"
  for lab dtype where
  ty_defs_one: "dtype g d D \<Longrightarrow> ty_defs lab dtype g [d] (typ_rcd D)"
| ty_defs_cons: "ty_defs lab dtype g ds T \<Longrightarrow> dtype g d D \<Longrightarrow> labels_hasnt lab ds (lab d) \<Longrightarrow>
    ty_defs lab dtype g (d # ds) (typ_and T (typ_rcd D))"

inductive ty_def :: "ctx \<Rightarrow> idef \<Rightarrow> dec \<Rightarrow> bool" where
  ty_def_typ: "ty_def G (def_typ A T) (dec_typ A T T)"
| ty_def_trm: "ty_def G (def_trm a) (dec_trm a T T)"


inductive ty_trm :: "ctx \<Rightarrow> trm \<Rightarrow> itype \<Rightarrow> bool" and ty_lit :: "ctx \<Rightarrow> lit \<Rightarrow> itype \<Rightarrow> bool" and subtyp :: "ctx \<Rightarrow> itype \<Rightarrow> itype \<Rightarrow> bool" and ty_avars :: "ctx \<Rightarrow> avar list \<Rightarrow> typs \<Rightarrow> bool" where
  ty_var: "(binds x T G) \<Longrightarrow> ty_trm G (trm_var (avar_f x)) T"
| ty_all_elim: "(ty_trm G (trm_var (avar_f x)) (typ_all S T)) \<Longrightarrow> (ty_trm G (trm_var (avar_f z)) S) \<Longrightarrow> ty_trm G (trm_app (avar_f x) (avar_f z)) (open_rec_typ 0 z T)"
| ty_new: "(ty_trm G (trm_var (avar_f x)) (typ_con Ts is' T)) \<Longrightarrow> (ty_avars G avs Ts) \<Longrightarrow> (vars_of_avars xs avs) \<Longrightarrow> ty_trm G (trm_new (avar_f x) avs) (typ_bnd (open_rec_vars open_rec_typ 1 xs T))"
| ty_rcd_elim: "(ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))) \<Longrightarrow> ty_trm G (trm_sel (avar_f x) a) T"
| ty_fld_asn: "(ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))) \<Longrightarrow> (ty_trm G (trm_var (avar_f y)) S) \<Longrightarrow> ty_trm G (trm_asn (avar_f x) a (avar_f y)) T"
| ty_let: "(ty_trm G t T) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (ty_trm ([(x, T)] @ G) (open_rec_trm 0 x u) U)) \<Longrightarrow> ty_trm G (trm_let T t u) U"
| ty_llit: "(ty_lit G l T) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (ty_trm ([(x, T)] @ G) (open_rec_trm 0 x u) U)) \<Longrightarrow> ty_trm G (trm_lit T l u) U"
| ty_rec_intro: "(ty_trm G (trm_var (avar_f x)) (open_rec_typ 0 x T)) \<Longrightarrow> ty_trm G (trm_var (avar_f x)) (typ_bnd T)"
| ty_rec_elim: "(ty_trm G (trm_var (avar_f x)) (typ_bnd T)) \<Longrightarrow> ty_trm G (trm_var (avar_f x)) (open_rec_typ 0 x T)"
| ty_and_intro: "(ty_trm G (trm_var (avar_f x)) T) \<Longrightarrow> (ty_trm G (trm_var (avar_f x)) U) \<Longrightarrow> ty_trm G (trm_var (avar_f x)) (typ_and T U)"
| ty_sub: "(ty_trm G t T) \<Longrightarrow> (subtyp G T U) \<Longrightarrow> ty_trm G t U"
| ty_all_intro: "(\<forall>x. (x |\<notin>| L) \<longrightarrow> (ty_trm ([(x, T)] @ G) (open_rec_trm 0 x t) (open_rec_typ 0 x U))) \<Longrightarrow> ty_lit G (lit_fun T t) (typ_all T U)"
| ty_con_intro: "(\<forall>x ys. ((length ys) = (length (typs_to_list Ts))) \<longrightarrow> (fresh L (Suc (length ys)) (x # ys)) \<longrightarrow> (ty_defs def_label ty_def ([(x, (open_rec_vars open_rec_typ 0 (x # ys) T))] @ ((singles (rev ys) (rev (typs_to_list Ts))) @ G)) (open_rec_vars (open_rec_list open_rec_def) 0 (x # ys) ds) (open_rec_vars open_rec_typ 0 (x # ys) T))) \<Longrightarrow> (\<forall>x ys. ((length ys) = (length (typs_to_list Ts))) \<longrightarrow> (fresh L (Suc (length ys)) (x # ys)) \<longrightarrow> (ty_trm ([(x, (open_rec_vars open_rec_typ 0 (x # ys) T))] @ ((singles (rev ys) (rev (typs_to_list Ts))) @ G)) (open_rec_vars open_rec_trm 0 (x # ys) t) (open_rec_vars open_rec_typ 0 (x # ys) T'))) \<Longrightarrow> ty_lit G (lit_con Ts is' T ds t) (typ_con Ts is' T)"
| subtyp_top: "subtyp G T typ_top"
| subtyp_bot: "subtyp G typ_bot T"
| subtyp_refl: "subtyp G T T"
| subtyp_trans: "(subtyp G S T) \<Longrightarrow> (subtyp G T U) \<Longrightarrow> subtyp G S U"
| subtyp_and11: "subtyp G (typ_and T U) T"
| subtyp_and12: "subtyp G (typ_and T U) U"
| subtyp_and2: "(subtyp G S T) \<Longrightarrow> (subtyp G S U) \<Longrightarrow> subtyp G S (typ_and T U)"
| subtyp_fld: "(subtyp G T1 T2) \<Longrightarrow> (subtyp G U1 U2) \<Longrightarrow> subtyp G (typ_rcd (dec_trm a T2 U1)) (typ_rcd (dec_trm a T1 U2))"
| subtyp_typ: "(subtyp G S2 S1) \<Longrightarrow> (subtyp G T1 T2) \<Longrightarrow> subtyp G (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))"
| subtyp_sel2: "(ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_typ A S T))) \<Longrightarrow> subtyp G S (typ_sel (avar_f x) A)"
| subtyp_sel1: "(ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_typ A S T))) \<Longrightarrow> subtyp G (typ_sel (avar_f x) A) T"
| subtyp_all: "(subtyp G S2 S1) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (subtyp ([(x, S2)] @ G) (open_rec_typ 0 x T1) (open_rec_typ 0 x T2))) \<Longrightarrow> subtyp G (typ_all S1 T1) (typ_all S2 T2)"
| typ_avars_nil: "ty_avars G [] typs_nil"
| typ_avars_cons: "(ty_trm G (trm_var (avar_f x)) T) \<Longrightarrow> (ty_avars G avs Ts) \<Longrightarrow> ty_avars G ((avar_f x) # avs) (typs_cons T Ts)"


inductive record_dec :: "dec \<Rightarrow> bool" where
  rd_typ: "record_dec (dec_typ A T T)"
| rd_trm: "record_dec (dec_trm a T T)"


inductive record_typ :: "itype \<Rightarrow> label fset \<Rightarrow> bool" where
  rt_one: "(record_dec D) \<Longrightarrow> (l = (dec_label D)) \<Longrightarrow> record_typ (typ_rcd D) {|l|}"
| rt_cons: "(record_typ T ls) \<Longrightarrow> (record_dec D) \<Longrightarrow> (l = (dec_label D)) \<Longrightarrow> (l |\<notin>| ls) \<Longrightarrow> record_typ (typ_and T (typ_rcd D)) (ls |\<union>| {|l|})"


definition record_type where "record_type t \<longleftrightarrow> (\<exists>ls. record_typ t ls)"

inductive inert_typ :: "itype \<Rightarrow> bool" where
  inert_typ_all: "inert_typ (typ_all S T)"
| inert_typ_con: "(record_type T) \<Longrightarrow> inert_typ (typ_con Ts is' T)"
| inert_typ_bnd: "(record_type T) \<Longrightarrow> inert_typ (typ_bnd T)"


inductive inert :: "ctx \<Rightarrow> bool" where
  inert_empty: "inert []"
| inert_all: "(inert G) \<Longrightarrow> (inert_typ T) \<Longrightarrow> (x |\<notin>| (env_dom G)) \<Longrightarrow> inert ([(x, T)] @ G)"


inductive ty_heap_def :: "ctx \<Rightarrow> heap_def \<Rightarrow> dec \<Rightarrow> bool" where
  ty_heap_def_typ: "ty_heap_def Gamma (heap_def_typ A T) (dec_typ A T T)"
| ty_heap_def_trm_none: "ty_heap_def Gamma (heap_def_trm a None) (dec_trm a T T)"
| ty_heap_def_trm_some: "(ty_trm Gamma (trm_var (avar_f x)) T) \<Longrightarrow> ty_heap_def Gamma (heap_def_trm a (Some x)) (dec_trm a T T)"


inductive ty_item_s :: "ctx \<Rightarrow> heap \<Rightarrow> nat \<Rightarrow> bool" where
  ty_item_lit_s: "(binds x T Gamma) \<Longrightarrow> (binds x (item_lit l) hp) \<Longrightarrow> (ty_lit Gamma l T) \<Longrightarrow> ty_item_s Gamma hp x"
| ty_item_obj_s: "(binds x (typ_bnd U) Gamma) \<Longrightarrow> (binds x (item_obj U hds) hp) \<Longrightarrow> (ty_defs heap_def_label ty_heap_def Gamma hds (open_rec_typ 0 x U)) \<Longrightarrow> ty_item_s Gamma hp x"


definition heap_correspond where
 "heap_correspond g s \<longleftrightarrow> env_dom g = env_dom s \<and> (\<forall>x. x |\<in>| env_dom g \<longrightarrow> ty_item_s g s x)"

inductive defs_update :: "heap_defs \<Rightarrow> trm_label \<Rightarrow> nat \<Rightarrow> heap_defs \<Rightarrow> bool" where
  defs_update_var: "defs_update ((heap_def_trm a old) # hds) a x ((heap_def_trm a (Some x)) # hds)"
| defs_update_push: "(defs_update hds a x hds') \<Longrightarrow> defs_update (d # hds) a x (d # hds')"


definition heap_update where
 "heap_update s x a y s' \<longleftrightarrow>
   (\<exists>T hds hds' s1 s2. s = s2 @ [(x,item_obj T hds)] @ s1 \<and>
    x |\<notin>| env_dom s2 \<and> defs_update hds a y hds' \<and> s' = s2 @ [(x,item_obj T hds')] @ s1)"

inductive red :: "config \<Rightarrow> config \<Rightarrow> bool" where
  red_sel: "(binds x (item_obj T hds) hp) \<Longrightarrow> (labels_has heap_def_label hds (heap_def_trm a (Some y))) \<Longrightarrow> red (((trm_sel (avar_f x) a), fs), hp) (((trm_var (avar_f y)), fs), hp)"
| red_asn: "(heap_update hp x a y hp') \<Longrightarrow> red (((trm_asn (avar_f x) a (avar_f y)), fs), hp) (((trm_var (avar_f y)), fs), hp')"
| red_app: "(binds f (item_lit (lit_fun T t)) hp) \<Longrightarrow> red (((trm_app (avar_f f) (avar_f a)), fs), hp) (((open_rec_trm 0 a t), fs), hp)"
| red_let_lit: "(x |\<notin>| (env_dom hp)) \<Longrightarrow> red (((trm_lit T l t), fs), hp) (((open_rec_trm 0 x t), fs), ([(x, (item_lit l))] @ hp))"
| red_new: "(x |\<notin>| (env_dom hp)) \<Longrightarrow> (x |\<notin>| (fv_list fv_def (open_rec_vars (open_rec_list open_rec_def) 1 ys ds))) \<Longrightarrow> (binds c (item_lit (lit_con Ts is' T ds t)) hp) \<Longrightarrow> ((length ys) = (length (typs_to_list Ts))) \<Longrightarrow> (vars_of_avars ys avs) \<Longrightarrow> red (((trm_new (avar_f c) avs), fs), hp) (((open_rec_vars open_rec_trm 0 (x # ys) t), ((frame_ret x) # fs)), ([(x, (item_obj (open_rec_vars open_rec_typ 1 ys T) (open_rec_vars (open_rec_list open_rec_heap_def) 0 (x # ys) (heap_defs_of_defs ds))))] @ hp))"
| red_return: "red (((trm_var (avar_f y)), ((frame_ret x) # fs)), hp) (((trm_var (avar_f x)), fs), hp)"
| red_let_var: "red (((trm_var (avar_f x)), ((frame_let t) # fs)), hp) (((open_rec_trm 0 x t), fs), hp)"
| red_let_sta: "red (((trm_let T s t), fs), hp) ((s, ((frame_let t) # fs)), hp)"


inductive answer :: "config \<Rightarrow> bool" where
  nf_loc: "answer (((trm_var (avar_f x)), []), hp)"


fun def_eff where
  "def_eff x [] = []"
| "def_eff x (def_typ l t # ds) = def_eff x ds"
| "def_eff x (def_trm l # ds) = (x,l) # def_eff x ds"

inductive eff_trm :: "trm \<Rightarrow> effects \<Rightarrow> bool" where
  eff_ignore: "eff_trm t []"
| eff_fld_asn: "eff_trm (trm_asn (avar_f x) a (avar_f y)) ((x, a) # [])"
| eff_let: "(eff_trm t eff1) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (eff_trm (open_rec_trm 0 x u) eff2)) \<Longrightarrow> eff_trm (trm_let T t u) (eff1 @ eff2)"
| eff_llit: "(\<forall>x. (x |\<notin>| L) \<longrightarrow> (eff_trm (open_rec_trm 0 x u) eff)) \<Longrightarrow> eff_trm (trm_lit T l u) eff"


definition has_effs where
 "has_effs t effs \<longleftrightarrow> (\<exists>es. eff_trm t es \<and> fset_of_list effs = fset_of_list es)"

inductive init_sub :: "init_typ \<Rightarrow> init_typ \<Rightarrow> bool" where
  init_sub_refl: "init_sub i i"
| init_sub_comm_unspec: "init_sub committed unspecified"
| init_sub_free_unspec: "init_sub free unspecified"


inductive init_var :: "init_ctx \<Rightarrow> nat fset \<Rightarrow> nat \<Rightarrow> init_typ \<Rightarrow> bool" where
  init_var_commit: "(binds x committed init_env) \<Longrightarrow> init_var init_env vs x committed"
| init_var_free: "(x |\<in>| vs) \<Longrightarrow> (binds x free init_env) \<Longrightarrow> init_var init_env vs x free"
| init_var_unspec: "(x |\<in>| vs) \<Longrightarrow> (binds x unspecified init_env) \<Longrightarrow> init_var init_env vs x unspecified"
| init_var_sub: "(init_var init_env vs x i') \<Longrightarrow> (init_sub i' i) \<Longrightarrow> init_var init_env vs x i"


inductive all_comm_unspec :: "inits \<Rightarrow> bool" where
  all_comm_unspec_nil: "all_comm_unspec []"
| all_comm_unspec_cons: "(i = committed \<or> i = unspecified) \<Longrightarrow> all_comm_unspec is' \<Longrightarrow> all_comm_unspec (i # is')"


inductive well_committed :: "ctx \<Rightarrow> init_ctx \<Rightarrow> trm \<Rightarrow> bool" and well_committed_avars :: "ctx \<Rightarrow> init_ctx \<Rightarrow> avar list \<Rightarrow> bool" and well_committed_lit :: "ctx \<Rightarrow> init_ctx \<Rightarrow> lit \<Rightarrow> bool" and well_init :: "ctx \<Rightarrow> init_ctx \<Rightarrow> nat fset \<Rightarrow> trm \<Rightarrow> init_typ \<Rightarrow> bool" and well_inits :: "ctx \<Rightarrow> init_ctx \<Rightarrow> nat fset \<Rightarrow> avar list \<Rightarrow> inits \<Rightarrow> bool" where
  commit_var: "(binds x committed init_env) \<Longrightarrow> well_committed Gamma init_env (trm_var (avar_f x))"
| commit_all_elim: "(well_committed Gamma init_env (trm_var (avar_f x))) \<Longrightarrow> (well_committed Gamma init_env (trm_var (avar_f z))) \<Longrightarrow> well_committed Gamma init_env (trm_app (avar_f x) (avar_f z))"
| commit_new: "(well_committed Gamma init_env (trm_var (avar_f x))) \<Longrightarrow> (ty_trm Gamma (trm_var (avar_f x)) (typ_con Ts is' T)) \<Longrightarrow> (all_comm_unspec is') \<Longrightarrow> (well_committed_avars Gamma init_env avs) \<Longrightarrow> well_committed Gamma init_env (trm_new (avar_f x) avs)"
| commit_rcd_elim: "(well_committed Gamma init_env (trm_var (avar_f x))) \<Longrightarrow> well_committed Gamma init_env (trm_sel (avar_f x) a)"
| commit_fld_asn: "(well_committed Gamma init_env (trm_var (avar_f x))) \<Longrightarrow> (well_committed Gamma init_env (trm_var (avar_f y))) \<Longrightarrow> well_committed Gamma init_env (trm_asn (avar_f x) a (avar_f y))"
| commit_let: "(well_committed Gamma init_env t) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (well_committed ([(x, T)] @ Gamma) ([(x, committed)] @ init_env) (open_rec_trm 0 x u))) \<Longrightarrow> well_committed Gamma init_env (trm_let T t u)"
| commit_llit: "(well_committed_lit Gamma init_env l) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (well_committed ([(x, T)] @ Gamma) ([(x, committed)] @ init_env) (open_rec_trm 0 x u))) \<Longrightarrow> well_committed Gamma init_env (trm_lit T l u)"
| committed_nil: "well_committed_avars Gamma init_env []"
| committed_cons: "(well_committed Gamma init_env (trm_var (avar_f x))) \<Longrightarrow> (well_committed_avars Gamma init_env avs) \<Longrightarrow> well_committed_avars Gamma init_env ((avar_f x) # avs)"
| commit_all_intro: "(\<forall>x. (x |\<notin>| L) \<longrightarrow> (well_committed ([(x, T)] @ Gamma) ([(x, committed)] @ init_env) (open_rec_trm 0 x t))) \<Longrightarrow> well_committed_lit Gamma init_env (lit_fun T t)"
| commit_con_intro: "((length is') = (length (typs_to_list Ts))) \<Longrightarrow> (\<forall>x ys. ((length ys) = (length (typs_to_list Ts))) \<longrightarrow> (fresh L (Suc (length ys)) (x # ys)) \<longrightarrow> (has_effs (open_rec_vars open_rec_trm 0 (x # ys) t) (def_eff x ds))) \<Longrightarrow> (\<forall>x ys. ((length ys) = (length (typs_to_list Ts))) \<longrightarrow> (fresh L (Suc (length ys)) (x # ys)) \<longrightarrow> (well_init ([(x, (open_rec_vars open_rec_typ 0 (x # ys) T))] @ ((singles (rev ys) (rev (typs_to_list Ts))) @ Gamma)) ([(x, free)] @ ((singles (rev ys) (rev is')) @ init_env)) ((fset_of_list ys) |\<union>| {|x|}) (open_rec_vars open_rec_trm 0 (x # ys) t) i)) \<Longrightarrow> well_committed_lit Gamma init_env (lit_con Ts is' T ds t)"
| init_var_binds: "(init_var init_env vs x i) \<Longrightarrow> well_init Gamma init_env vs (trm_var (avar_f x)) i"
| init_commit: "(well_committed Gamma init_env t) \<Longrightarrow> well_init Gamma init_env vs t committed"
| init_new_free: "(well_committed Gamma init_env (trm_var (avar_f x))) \<Longrightarrow> (ty_trm Gamma (trm_var (avar_f x)) (typ_con Ts is' T)) \<Longrightarrow> (well_inits Gamma init_env vs avs is') \<Longrightarrow> well_init Gamma init_env vs (trm_new (avar_f x) avs) free"
| init_fld_asn_ac: "(well_init Gamma init_env vs (trm_var (avar_f x)) i) \<Longrightarrow> (well_init Gamma init_env vs (trm_var (avar_f y)) committed) \<Longrightarrow> well_init Gamma init_env vs (trm_asn (avar_f x) a (avar_f y)) committed"
| init_fld_asn_ff: "(well_init Gamma init_env vs (trm_var (avar_f x)) free) \<Longrightarrow> (well_init Gamma init_env vs (trm_var (avar_f y)) free) \<Longrightarrow> well_init Gamma init_env vs (trm_asn (avar_f x) a (avar_f y)) free"
| init_let: "(well_init Gamma init_env vs t i) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (well_init ([(x, T)] @ Gamma) ([(x, i)] @ init_env) (vs |\<union>| {|x|}) (open_rec_trm 0 x u) i')) \<Longrightarrow> well_init Gamma init_env vs (trm_let T t u) i'"
| init_llit: "(well_committed_lit Gamma init_env l) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (well_init ([(x, T)] @ Gamma) ([(x, committed)] @ init_env) vs (open_rec_trm 0 x u) i)) \<Longrightarrow> well_init Gamma init_env vs (trm_lit T l u) i"
| well_inits_nil: "well_inits Gamma init_env vs [] []"
| well_inits_cons: "(well_init Gamma init_env vs (trm_var (avar_f x)) i) \<Longrightarrow> (well_inits Gamma init_env vs avs is') \<Longrightarrow> well_inits Gamma init_env vs ((avar_f x) # avs) (i # is')"


inductive committed_heap_def :: "init_ctx \<Rightarrow> heap_def \<Rightarrow> bool" where
  committed_heap_def_typ: "committed_heap_def init_env (heap_def_typ A T)"
| committed_heap_def_trm: "(binds x committed init_env) \<Longrightarrow> committed_heap_def init_env (heap_def_trm a (Some x))"


inductive committed_heap_defs :: "init_ctx \<Rightarrow> heap_defs \<Rightarrow> bool" where
  committed_heap_defs_nil: "committed_heap_defs init_env []"
| committed_heap_defs_cons: "(committed_heap_defs init_env hds) \<Longrightarrow> (committed_heap_def init_env hdef) \<Longrightarrow> committed_heap_defs init_env (hdef # hds)"


inductive committed_heap_item :: "ctx \<Rightarrow> init_ctx \<Rightarrow> item \<Rightarrow> bool" where
  committed_heap_lit: "(well_committed_lit Gamma init_env l) \<Longrightarrow> committed_heap_item Gamma init_env (item_lit l)"
| committed_heap_obj: "(committed_heap_defs init_env hds) \<Longrightarrow> committed_heap_item Gamma init_env (item_obj T hds)"


definition inert_inits :: "init_ctx \<Rightarrow> bool" where
 "inert_inits d \<longleftrightarrow> (\<forall>x i. binds x i d \<longrightarrow> i = free \<or> i = committed)"

definition well_committed_heap where
 "well_committed_heap g d s \<longleftrightarrow>
   env_dom g = env_dom d \<and> env_dom d = env_dom s \<and>
   (\<forall>x itm. binds x committed d \<longrightarrow> binds x itm s \<longrightarrow> committed_heap_item g d itm)"

fun heap_defs_points_to where
  "heap_defs_points_to [] = {||}"
| "heap_defs_points_to (heap_def_typ l t # ds) = heap_defs_points_to ds"
| "heap_defs_points_to (heap_def_trm l None # ds) = heap_defs_points_to ds"
| "heap_defs_points_to (heap_def_trm l (Some x) # ds) = {|x|} |\<union>| heap_defs_points_to ds"

fun heap_defs_effs where
  "heap_defs_effs x [] = []"
| "heap_defs_effs x (heap_def_typ l t # ds) = heap_defs_effs x ds"
| "heap_defs_effs x (heap_def_trm l (Some y) # ds) = heap_defs_effs x ds"
| "heap_defs_effs x (heap_def_trm l None # ds) = (x,l) # heap_defs_effs x ds"

definition free_heap_defs where
 "free_heap_defs d ee y hds \<longleftrightarrow>
   binds y free d \<and> binds y (heap_defs_effs y hds) ee \<and>
   (\<forall>x. x |\<in>| heap_defs_points_to hds \<longrightarrow> binds x committed d \<or> (x |\<in>| env_dom ee \<and> binds x free d))"

inductive free_heap_item :: "init_ctx \<Rightarrow> eff_ctx \<Rightarrow> nat \<Rightarrow> item \<Rightarrow> bool" where
  free_heap_obj: "(free_heap_defs init_env ee y hds) \<Longrightarrow> free_heap_item init_env ee y (item_obj T hds)"


definition free_sub_heap where
 "free_sub_heap ee s d \<longleftrightarrow>
   (\<forall>x effs. binds x effs ee \<longrightarrow> (\<forall>y a. (y,a) |\<in>| fset_of_list effs \<longrightarrow> y=x) \<and>
     (\<exists>itm. binds x itm s \<and> free_heap_item d ee x itm))"

definition all_notin where "all_notin xs ys \<longleftrightarrow> (\<forall>x. x |\<in>| xs \<longrightarrow> x |\<notin>| ys)"

fun list_dom_union where "list_dom_union [] = {||}" | "list_dom_union (e # es) = env_dom e |\<union>| list_dom_union es"

inductive free_sub_heaps :: "ctx \<Rightarrow> init_ctx \<Rightarrow> heap \<Rightarrow> eff_ctx list \<Rightarrow> bool" where
  free_sub_heaps_nil: "(well_committed_heap Gamma init_env hp) \<Longrightarrow> free_sub_heaps Gamma init_env hp []"
| free_sub_heaps_cons: "(all_notin (env_dom ee) (list_dom_union ees)) \<Longrightarrow> (free_sub_heap ee hp init_env) \<Longrightarrow> (free_sub_heaps Gamma init_env hp ees) \<Longrightarrow> free_sub_heaps Gamma init_env hp (ee # ees)"


definition eff_ctx_corr_one where
 "eff_ctx_corr_one ee effs \<longleftrightarrow>
   (\<forall>x effs' eff. binds x effs' ee \<longrightarrow> eff |\<in>| fset_of_list effs' \<longrightarrow> eff |\<in>| fset_of_list effs)"

inductive eff_ctx_corr :: "eff_ctx list \<Rightarrow> effects list \<Rightarrow> bool" where
  eff_ctx_corr_nil: "eff_ctx_corr [] []"
| eff_ctx_corr_cons: "(eff_ctx_corr ees effss) \<Longrightarrow> (eff_ctx_corr_one ee effs) \<Longrightarrow> eff_ctx_corr (ee # ees) (effs # effss)"


inductive ty_stack :: "ctx \<Rightarrow> init_ctx \<Rightarrow> eff_ctx list \<Rightarrow> stack \<Rightarrow> itype \<Rightarrow> init_typ \<Rightarrow> effects list \<Rightarrow> itype \<Rightarrow> bool" where
  ty_stack_nil: "(subtyp Gamma T U) \<Longrightarrow> ty_stack Gamma init_env (ee # []) [] T i ([] # []) U"
| ty_stack_let: "(ty_stack Gamma init_env (ee # ees) Fs T i' (effs # effss) U) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (ty_trm ([(x, S)] @ Gamma) (open_rec_trm 0 x t) T)) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (well_init ([(x, S)] @ Gamma) ([(x, i)] @ init_env) ((env_dom ee) |\<union>| {|x|}) (open_rec_trm 0 x t) i')) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (eff_trm (open_rec_trm 0 x t) effs')) \<Longrightarrow> ty_stack Gamma init_env (ee # ees) ((frame_let t) # Fs) S i ((effs' @ effs) # effss) U"
| ty_stack_ret_free: "(ty_stack Gamma init_env (ee # ees) Fs T free (effs # effss) U) \<Longrightarrow> (ty_trm Gamma (trm_var (avar_f x)) T) \<Longrightarrow> (well_init Gamma init_env (env_dom ee) (trm_var (avar_f x)) free) \<Longrightarrow> ty_stack Gamma init_env (ee # ees) ((frame_ret x) # Fs) S i (effs # effss) U"
| ty_stack_ret_committed: "(ty_stack Gamma init_env ees Fs T committed effss U) \<Longrightarrow> (ty_trm Gamma (trm_var (avar_f x)) T) \<Longrightarrow> (well_init Gamma init_env (env_dom ee) (trm_var (avar_f x)) free) \<Longrightarrow> ty_stack Gamma init_env (ee # ees) ((frame_ret x) # Fs) S i ([] # effss) U"


inductive ty_config :: "ctx \<Rightarrow> init_ctx \<Rightarrow> eff_ctx list \<Rightarrow> effects list \<Rightarrow> config \<Rightarrow> itype \<Rightarrow> bool" where
  ty_config_c: "(inert Gamma) \<Longrightarrow> (inert_inits init_env) \<Longrightarrow> (heap_correspond Gamma hp) \<Longrightarrow> (free_sub_heaps Gamma init_env hp (ee # ees)) \<Longrightarrow> (ty_stack Gamma init_env (ee # ees) Fs T i (effs # effss) U) \<Longrightarrow> (ty_trm Gamma t T) \<Longrightarrow> (eff_trm t effs') \<Longrightarrow> (well_init Gamma init_env (env_dom ee) t i) \<Longrightarrow> (eff_ctx_corr (ee # ees) ((effs' @ effs) # effss)) \<Longrightarrow> ty_config Gamma init_env (ee # ees) ((effs' @ effs) # effss) ((t, Fs), hp) U"


theorem preservation:
 "ty_config g d ees es c u \<Longrightarrow> red c c' \<Longrightarrow>
  (\<exists>g' d' ees' es'. ty_config (g' @ g) d' ees' es' c' u)"
 sorry

theorem progress:
 "ty_config g d ees es (cfg t s h) T \<Longrightarrow>
  answer (cfg t s h) \<or> (\<exists>s' h' t'. red (cfg t s h) (cfg t' s' h'))"
 sorry
end
