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


lemma env_dom_iff:
  "x |\<in>| env_dom G \<longleftrightarrow> map_of G x \<noteq> None"
  by (induction G) (auto split: prod.splits)

lemma fresh_nat:
  "\<exists>x::nat. x |\<notin>| L"
  proof (rule ccontr)
  assume "\<not> (\<exists>x::nat. x |\<notin>| L)"
  then have "fset L = UNIV" by auto
  then show False using finite_fset[of L] by simp
qed

lemma inert_lookup:
  "inert G \<Longrightarrow> binds x T G \<Longrightarrow> inert_typ T"
  by (induction rule: inert.induct) (auto split: if_splits)

section \<open>Canonical forms in inert contexts\<close>

fun record_lookup :: "itype \<Rightarrow> label \<Rightarrow> dec option" where
  "record_lookup (typ_rcd D) l = (if dec_label D = l then Some D else None)"
| "record_lookup (typ_and T (typ_rcd D)) l =
     (if dec_label D = l then Some D else record_lookup T l)"
| "record_lookup _ _ = None"

definition member_type :: "ctx \<Rightarrow> avar \<Rightarrow> typ_label \<Rightarrow> itype option" where
  "member_type G v A =
    (case v of avar_b n \<Rightarrow> None | avar_f x \<Rightarrow>
      (case map_of G x of Some (typ_bnd T) \<Rightarrow>
        (case record_lookup (open_rec_typ 0 x T) (label_typ A) of
          Some (dec_typ B S U) \<Rightarrow> Some S
        | _ \<Rightarrow> None)
      | _ \<Rightarrow> None))"

inductive type_leaf :: "ctx \<Rightarrow> itype \<Rightarrow> itype \<Rightarrow> bool" for G where
  leaf_here: "T \<noteq> typ_top \<Longrightarrow> (\<And>S U. T \<noteq> typ_and S U) \<Longrightarrow>
     (\<And>v A U. T = typ_sel v A \<Longrightarrow> member_type G v A = Some U \<Longrightarrow> False)
     \<Longrightarrow> type_leaf G T T"
| leaf_left: "type_leaf G S A \<Longrightarrow> type_leaf G (typ_and S T) A"
| leaf_right: "type_leaf G T A \<Longrightarrow> type_leaf G (typ_and S T) A"
| leaf_sel: "member_type G v A = Some T \<Longrightarrow> type_leaf G T B
     \<Longrightarrow> type_leaf G (typ_sel v A) B"

inductive_cases leaf_top [elim!]: "type_leaf G typ_top A"
inductive_cases leaf_bot [elim!]: "type_leaf G typ_bot A"
inductive_cases leaf_rcd [elim!]: "type_leaf G (typ_rcd D) A"
inductive_cases leaf_bnd [elim!]: "type_leaf G (typ_bnd T) A"
inductive_cases leaf_all [elim!]: "type_leaf G (typ_all S T) A"
inductive_cases leaf_con [elim!]: "type_leaf G (typ_con Ts is T) A"
inductive_cases leaf_and [elim!]: "type_leaf G (typ_and S T) A"
inductive_cases leaf_select: "type_leaf G (typ_sel v A) B"

lemma leaves_shapes [simp]:
  "type_leaf G typ_bot A \<longleftrightarrow> A = typ_bot"
  "type_leaf G (typ_rcd D) A \<longleftrightarrow> A = typ_rcd D"
  "type_leaf G (typ_bnd T) A \<longleftrightarrow> A = typ_bnd T"
  "type_leaf G (typ_all S T) A \<longleftrightarrow> A = typ_all S T"
  "type_leaf G (typ_con Ts is T) A \<longleftrightarrow> A = typ_con Ts is T"
  by (auto intro: type_leaf.leaf_here)

lemma leaf_select_eq:
  "member_type G v A = Some T \<Longrightarrow>
    type_leaf G (typ_sel v A) B \<longleftrightarrow> type_leaf G T B"
  by (auto elim: leaf_select intro: type_leaf.leaf_sel)

inductive arrow_edge :: "ctx \<Rightarrow> itype \<Rightarrow> itype \<Rightarrow> bool" for G where
  edge_all: "subtyp G S2 S1 \<Longrightarrow>
     (\<forall>x. x |\<notin>| L \<longrightarrow> subtyp ((x,S2)#G) (open_rec_typ 0 x T1) (open_rec_typ 0 x T2))
     \<Longrightarrow> arrow_edge G (typ_all S1 T1) (typ_all S2 T2)"

inductive leaf_sub :: "ctx \<Rightarrow> itype \<Rightarrow> itype \<Rightarrow> bool"
  and viewed_sub :: "ctx \<Rightarrow> itype \<Rightarrow> itype \<Rightarrow> bool"
  for G where
  ls_refl: "leaf_sub G A A"
| ls_bot: "leaf_sub G typ_bot A"
| ls_fld: "subtyp G S2 S1 \<Longrightarrow> subtyp G T1 T2 \<Longrightarrow>
      viewed_sub G S2 S1 \<Longrightarrow> viewed_sub G T1 T2 \<Longrightarrow>
      leaf_sub G (typ_rcd (dec_trm a S1 T1)) (typ_rcd (dec_trm a S2 T2))"
| ls_typ: "subtyp G S2 S1 \<Longrightarrow> subtyp G T1 T2 \<Longrightarrow>
      viewed_sub G S2 S1 \<Longrightarrow> viewed_sub G T1 T2 \<Longrightarrow>
      leaf_sub G (typ_rcd (dec_typ a S1 T1)) (typ_rcd (dec_typ a S2 T2))"
| ls_all: "(arrow_edge G)\<^sup>*\<^sup>* (typ_all S1 T1) (typ_all S2 T2) \<Longrightarrow>
      leaf_sub G (typ_all S1 T1) (typ_all S2 T2)"
| vs_intro: "(\<forall>B. type_leaf G T B \<longrightarrow>
     (\<exists>A. type_leaf G S A \<and> leaf_sub G A B)) \<Longrightarrow> viewed_sub G S T"

inductive_cases vs_elim: "viewed_sub G S T"

lemma vs_iff:
  "viewed_sub G S T \<longleftrightarrow> (\<forall>B. type_leaf G T B \<longrightarrow>
      (\<exists>A. type_leaf G S A \<and> leaf_sub G A B))"
  by (blast elim: vs_elim intro: leaf_sub_viewed_sub.vs_intro)

lemma ls_to_bot [elim!]: "leaf_sub G A typ_bot \<Longrightarrow> A = typ_bot"
  by (erule leaf_sub.cases) auto

lemma ls_to_bnd [elim!]:
  "leaf_sub G A (typ_bnd T) \<Longrightarrow> A = typ_bot \<or> A = typ_bnd T"
  by (erule leaf_sub.cases) auto

lemma ls_to_con:
  "leaf_sub G A (typ_con Ts is T) \<Longrightarrow> A = typ_bot \<or> A = typ_con Ts is T"
  by (erule leaf_sub.cases) auto

lemma ls_to_all:
  "leaf_sub G A (typ_all S T) \<Longrightarrow> A = typ_bot \<or>
     (\<exists>S0 T0. A = typ_all S0 T0 \<and> (arrow_edge G)\<^sup>*\<^sup>* A (typ_all S T))"
  by (erule leaf_sub.cases) auto

lemma ls_to_typ:
  "leaf_sub G A (typ_rcd (dec_typ a S T)) \<Longrightarrow> A = typ_bot \<or>
     (\<exists>S0 T0. A = typ_rcd (dec_typ a S0 T0) \<and> viewed_sub G S S0 \<and>
        viewed_sub G T0 T \<and> subtyp G S S0 \<and> subtyp G T0 T)"
  by (erule leaf_sub.cases) (auto intro: leaf_sub_viewed_sub.intros ty_trm_ty_lit_subtyp_ty_avars.subtyp_refl simp: vs_iff)

lemma ls_to_fld:
  "leaf_sub G A (typ_rcd (dec_trm a S T)) \<Longrightarrow> A = typ_bot \<or>
     (\<exists>S0 T0. A = typ_rcd (dec_trm a S0 T0) \<and> viewed_sub G S S0 \<and>
        viewed_sub G T0 T \<and> subtyp G S S0 \<and> subtyp G T0 T)"
  by (erule leaf_sub.cases) (auto intro: leaf_sub_viewed_sub.intros ty_trm_ty_lit_subtyp_ty_avars.subtyp_refl simp: vs_iff)

lemma ls_from_fld:
  "leaf_sub G (typ_rcd (dec_trm a S T)) B \<Longrightarrow>
     \<exists>S0 T0. B = typ_rcd (dec_trm a S0 T0) \<and> viewed_sub G S0 S \<and>
        viewed_sub G T T0 \<and> subtyp G S0 S \<and> subtyp G T T0"
  by (erule leaf_sub.cases)
    (auto intro: leaf_sub_viewed_sub.intros ty_trm_ty_lit_subtyp_ty_avars.subtyp_refl simp: vs_iff)

lemma ls_from_typ:
  "leaf_sub G (typ_rcd (dec_typ a S T)) B \<Longrightarrow>
     \<exists>S0 T0. B = typ_rcd (dec_typ a S0 T0) \<and> viewed_sub G S0 S \<and>
        viewed_sub G T T0 \<and> subtyp G S0 S \<and> subtyp G T T0"
  by (erule leaf_sub.cases)
    (auto intro: leaf_sub_viewed_sub.intros ty_trm_ty_lit_subtyp_ty_avars.subtyp_refl simp: vs_iff)

lemma ls_from_all:
  "leaf_sub G (typ_all S T) B \<Longrightarrow>
     \<exists>S0 T0. B = typ_all S0 T0 \<and> (arrow_edge G)\<^sup>*\<^sup>* (typ_all S T) B"
  by (erule leaf_sub.cases) auto

lemma viewed_trans_aux:
  "(leaf_sub G A B \<longrightarrow>
     (\<forall>C. leaf_sub G B C \<longrightarrow> leaf_sub G A C) \<and>
     (\<forall>C. leaf_sub G C A \<longrightarrow> leaf_sub G C B)) \<and>
   (viewed_sub G S T \<longrightarrow>
     (\<forall>U. viewed_sub G T U \<longrightarrow> viewed_sub G S U) \<and>
     (\<forall>U. viewed_sub G U S \<longrightarrow> viewed_sub G U T))"
proof (induct rule: leaf_sub_viewed_sub.induct)
  case (ls_refl A)
  then show ?case by simp
next
  case (ls_bot A)
  then show ?case by (auto dest: ls_to_bot intro: leaf_sub_viewed_sub.ls_bot)
next
  case (ls_fld S2 S1 T1 T2 a)
  then show ?case
    by (auto dest!: ls_from_fld ls_to_fld intro: leaf_sub_viewed_sub.ls_fld
        leaf_sub_viewed_sub.ls_bot ty_trm_ty_lit_subtyp_ty_avars.subtyp_trans)
next
  case (ls_typ S2 S1 T1 T2 a)
  then show ?case
    by (auto dest!: ls_from_typ ls_to_typ intro: leaf_sub_viewed_sub.ls_typ
        leaf_sub_viewed_sub.ls_bot ty_trm_ty_lit_subtyp_ty_avars.subtyp_trans)
next
  case (ls_all S1 T1 S2 T2)
  then show ?case
    by (auto dest!: ls_from_all ls_to_all intro: leaf_sub_viewed_sub.ls_all
        leaf_sub_viewed_sub.ls_bot rtranclp_trans)
next
  case (vs_intro T S)
  then show ?case unfolding vs_iff by meson
qed

lemmas viewed_trans_both = viewed_trans_aux[THEN conjunct1, THEN mp] viewed_trans_aux[THEN conjunct2, THEN mp]

lemma viewed_basic:
  "viewed_sub G T typ_top"
  "viewed_sub G typ_bot T"
  "viewed_sub G T T"
  "viewed_sub G (typ_and S T) S"
  "viewed_sub G (typ_and S T) T"
  "viewed_sub G S T \<Longrightarrow> viewed_sub G S U \<Longrightarrow> viewed_sub G S (typ_and T U)"
  by (auto simp: vs_iff intro: type_leaf.intros leaf_sub_viewed_sub.intros)

lemma viewed_select:
  "member_type G v A = Some T \<Longrightarrow> viewed_sub G U T \<Longrightarrow> viewed_sub G U (typ_sel v A)"
  "member_type G v A = Some T \<Longrightarrow> viewed_sub G T U \<Longrightarrow> viewed_sub G (typ_sel v A) U"
  by (simp_all add: vs_iff leaf_select_eq)

lemma record_dec_open:
  "record_dec D \<Longrightarrow> record_dec (open_rec_dec k x D) \<and> dec_label (open_rec_dec k x D) = dec_label D"
  by (erule record_dec.cases) (simp_all add: record_dec.intros)

lemma record_open:
  "record_typ T ls \<Longrightarrow> record_typ (open_rec_typ k x T) ls"
proof (induction rule: record_typ.induct)
  case (rt_one D l)
  then show ?case using record_dec_open[of D k x] record_typ.rt_one[of "open_rec_dec k x D" l]
    by simp
next
  case (rt_cons T ls D l)
  then show ?case using record_dec_open[of D k x]
    record_typ.rt_cons[of "open_rec_typ k x T" ls "open_rec_dec k x D" l]
    by simp
qed

lemma record_leaf_full:
  "record_typ T ls \<Longrightarrow> type_leaf G T A \<Longrightarrow>
    \<exists>D. A = typ_rcd D \<and> record_dec D \<and> dec_label D |\<in>| ls \<and>
       record_lookup T (dec_label D) = Some D"
  by (induction rule: record_typ.induct) fastforce+

lemma record_leaf:
  "record_typ T ls \<Longrightarrow> type_leaf G T A \<Longrightarrow>
    \<exists>D. A = typ_rcd D \<and> record_dec D \<and> record_lookup T (dec_label D) = Some D"
  using record_leaf_full by blast


definition variable_basis where
  "variable_basis G x A \<longleftrightarrow>
     (\<exists>S T. binds x (typ_all S T) G \<and> A = typ_all S T) \<or>
     (\<exists>Ts is T. binds x (typ_con Ts is T) G \<and> A = typ_con Ts is T) \<or>
     (\<exists>T D. binds x (typ_bnd T) G \<and> A = typ_rcd D \<and> record_dec D \<and>
         record_lookup (open_rec_typ 0 x T) (dec_label D) = Some D)"

inductive variable_view :: "ctx \<Rightarrow> nat \<Rightarrow> itype \<Rightarrow> itype \<Rightarrow> bool" for G x where
  vv_leaf: "type_leaf G T A \<Longrightarrow> variable_view G x T A"
| vv_open: "type_leaf G T (typ_bnd U) \<Longrightarrow> variable_view G x (open_rec_typ 0 x U) A
    \<Longrightarrow> variable_view G x T A"

definition variable_good where
  "variable_good G x T \<longleftrightarrow>
     (\<forall>A. variable_view G x T A \<longrightarrow> (\<forall>U. A \<noteq> typ_bnd U) \<longrightarrow>
        (\<exists>B. variable_basis G x B \<and> leaf_sub G B A))"

lemma basis_not_bot [simp]: "\<not> variable_basis G x typ_bot"
  by (simp add: variable_basis_def)

lemma vv_nonrecursive:
  "variable_view G x T A \<Longrightarrow> (\<And>U. \<not> type_leaf G T (typ_bnd U)) \<Longrightarrow> type_leaf G T A"
  by (erule variable_view.cases) auto

lemma vg_binds:
  "inert G \<Longrightarrow> binds x T G \<Longrightarrow> variable_good G x T"
proof -
  assume I: "inert G" and B: "binds x T G"
  from inert_lookup[OF I B] show ?thesis
  proof (cases)
    case inert_typ_all
    with B show ?thesis
      by (auto simp: variable_good_def variable_basis_def
         dest: vv_nonrecursive intro: leaf_sub_viewed_sub.ls_refl)
  next
    case inert_typ_con
    with B show ?thesis
      by (auto simp: variable_good_def variable_basis_def
         dest: vv_nonrecursive intro: leaf_sub_viewed_sub.ls_refl)
  next
    case (inert_typ_bnd U)
    then obtain ls where R: "record_typ (open_rec_typ 0 x U) ls"
      unfolding record_type_def by (blast intro: record_open)
    have N: "\<And>V. \<not> type_leaf G (open_rec_typ 0 x U) (typ_bnd V)"
      using record_leaf[OF R] by fastforce
    have F: "\<And>A. variable_view G x (open_rec_typ 0 x U) A \<Longrightarrow>
       \<exists>D. A = typ_rcd D \<and> record_dec D \<and> record_lookup (open_rec_typ 0 x U) (dec_label D) = Some D"
      by (meson record_leaf[OF R] vv_nonrecursive N)
    show ?thesis
    proof (unfold variable_good_def, intro allI impI)
      fix A assume A: "variable_view G x T A" "\<forall>V. A \<noteq> typ_bnd V"
      from A(1) have W: "variable_view G x (typ_bnd U) A"
        using inert_typ_bnd by simp
      from W show "\<exists>K. variable_basis G x K \<and> leaf_sub G K A"
      proof (cases)
        case vv_leaf
        then show ?thesis using A(2) by blast
      next
        case (vv_open V)
        then have "variable_view G x (open_rec_typ 0 x U) A" by blast
        from F[OF this] B inert_typ_bnd show ?thesis
          by (auto simp: variable_basis_def intro: leaf_sub_viewed_sub.ls_refl)
      qed
    qed
  qed
qed

lemma vv_and_inv:
  "variable_view G x (typ_and S T) A \<Longrightarrow>
    variable_view G x S A \<or> variable_view G x T A"
  by (erule variable_view.cases) (auto intro: variable_view.intros)

lemma vg_and:
  "variable_good G x S \<Longrightarrow> variable_good G x T \<Longrightarrow> variable_good G x (typ_and S T)"
  unfolding variable_good_def by (meson vv_and_inv)

lemma vv_bnd_inv:
  "variable_view G x (typ_bnd U) A \<Longrightarrow>
   A = typ_bnd U \<or> variable_view G x (open_rec_typ 0 x U) A"
  by (erule variable_view.cases) auto

lemma vg_rec:
  "variable_good G x (open_rec_typ 0 x U) \<Longrightarrow> variable_good G x (typ_bnd U)"
  "variable_good G x (typ_bnd U) \<Longrightarrow> variable_good G x (open_rec_typ 0 x U)"
proof -
  assume "variable_good G x (open_rec_typ 0 x U)"
  then show "variable_good G x (typ_bnd U)"
    unfolding variable_good_def by (meson vv_bnd_inv)
next
  assume V: "variable_good G x (typ_bnd U)"
  have "type_leaf G (typ_bnd U) (typ_bnd U)" by (intro type_leaf.leaf_here) auto
  with V show "variable_good G x (open_rec_typ 0 x U)"
    unfolding variable_good_def by (meson variable_view.vv_open)
qed

lemma vg_leaf_not_bot:
  assumes V: "variable_good G x T"
  shows "\<not> type_leaf G T typ_bot"
proof
  assume L: "type_leaf G T typ_bot"
  have "variable_view G x T typ_bot" by (rule variable_view.vv_leaf[OF L])
  with V obtain B where "variable_basis G x B" "leaf_sub G B typ_bot"
    unfolding variable_good_def by fastforce
  then show False using ls_to_bot by fastforce
qed
lemma vg_sub:
  assumes V: "variable_good G x S" and H: "viewed_sub G S T"
  shows "variable_good G x T"
proof (unfold variable_good_def, intro allI impI)
  fix A
  assume O: "variable_view G x T A" and N: "\<forall>U. A \<noteq> typ_bnd U"
  from O show "\<exists>B. variable_basis G x B \<and> leaf_sub G B A"
  proof (cases)
    case vv_leaf
    with H obtain B where B: "type_leaf G S B" "leaf_sub G B A" unfolding vs_iff by blast
    have "\<forall>U. B \<noteq> typ_bnd U"
      using B(2) N by (auto elim: leaf_sub.cases)
    with V B show ?thesis
      unfolding variable_good_def by (meson variable_view.vv_leaf viewed_trans_both(1))
  next
    case (vv_open U)
    with H obtain B where B: "type_leaf G S B" "leaf_sub G B (typ_bnd U)" unfolding vs_iff by blast
    hence "B = typ_bnd U" using vg_leaf_not_bot[OF V] ls_to_bnd by blast
    with B V vv_open N show ?thesis
      unfolding variable_good_def by (meson variable_view.vv_open)
  qed
qed

lemma vg_member:
  assumes V: "variable_good G x (typ_rcd (dec_typ a S T))"
  shows "\<exists>U. member_type G (avar_f x) a = Some U \<and>
       viewed_sub G S U \<and> viewed_sub G U T"
proof -
  have V0: "variable_view G x (typ_rcd (dec_typ a S T)) (typ_rcd (dec_typ a S T))"
    by (intro variable_view.vv_leaf type_leaf.leaf_here) auto
  from V V0 obtain B where B: "variable_basis G x B" "leaf_sub G B (typ_rcd (dec_typ a S T))"
    unfolding variable_good_def by fastforce
  from ls_to_typ[OF B(2)] B(1) obtain S0 T0 where
    F: "B = typ_rcd (dec_typ a S0 T0)" "viewed_sub G S S0" "viewed_sub G T0 T" by auto
  with B(1) have "S0 = T0 \<and> member_type G (avar_f x) a = Some S0"
    unfolding variable_basis_def member_type_def by (auto elim: record_dec.cases)
  with F show ?thesis by blast
qed

lemma canonical_view_aux:
  "(ty_trm G t T \<longrightarrow> inert G \<longrightarrow>
       (\<forall>x. t = trm_var (avar_f x) \<longrightarrow> variable_good G x T)) \<and>
   (ty_lit H l R \<longrightarrow> True) \<and>
   (subtyp J S V \<longrightarrow> inert J \<longrightarrow> viewed_sub J S V) \<and>
   (ty_avars K avs Ts \<longrightarrow> True)"
proof (induct rule: ty_trm_ty_lit_subtyp_ty_avars.induct)
  case ty_var
  then show ?case by (auto intro: vg_binds)
next
  case ty_rec_intro
  then show ?case by (simp add: vg_rec(1))
next
  case ty_rec_elim
  then show ?case by (simp add: vg_rec(2))
next
  case ty_and_intro
  then show ?case by (simp add: vg_and)
next
  case ty_sub
  then show ?case by (blast intro: vg_sub)
next
  case (subtyp_sel2 G x A S T)
  show ?case
  proof
    assume "inert G"
    with subtyp_sel2 have "variable_good G x (typ_rcd (dec_typ A S T))" by simp
    from vg_member[OF this] show "viewed_sub G S (typ_sel (avar_f x) A)"
      by (blast intro: viewed_select(1))
  qed
next
  case (subtyp_sel1 G x A S T)
  show ?case
  proof
    assume "inert G"
    with subtyp_sel1 have "variable_good G x (typ_rcd (dec_typ A S T))" by simp
    from vg_member[OF this] show "viewed_sub G (typ_sel (avar_f x) A) T"
      by (blast intro: viewed_select(2))
  qed
next
  case (subtyp_trans G S T U)
  show ?case
  proof
    assume "inert G"
    with subtyp_trans have ST: "viewed_sub G S T" and TU: "viewed_sub G T U" by auto
    from viewed_trans_both(2)[OF ST] TU show "viewed_sub G S U" by blast
  qed
next
  case (subtyp_all G S2 S1 L T1 T2)
  have A: "arrow_edge G (typ_all S1 T1) (typ_all S2 T2)"
    using subtyp_all by (intro arrow_edge.edge_all[where L=L]) auto
  have "leaf_sub G (typ_all S1 T1) (typ_all S2 T2)"
    by (rule leaf_sub_viewed_sub.ls_all[OF r_into_rtranclp[of "arrow_edge G" "typ_all S1 T1" "typ_all S2 T2", OF A]])
  moreover have "type_leaf G (typ_all S1 T1) (typ_all S1 T1)"
    by (intro type_leaf.leaf_here) auto
  ultimately show ?case unfolding vs_iff by auto
next
  case subtyp_fld
  then show ?case by (intro impI leaf_sub_viewed_sub.vs_intro)
    (auto intro: type_leaf.leaf_here leaf_sub_viewed_sub.ls_fld)
next
  case subtyp_typ
  then show ?case by (intro impI leaf_sub_viewed_sub.vs_intro)
    (auto intro: type_leaf.leaf_here leaf_sub_viewed_sub.ls_typ)
qed (auto intro: viewed_basic)

lemma canonical_view:
  "ty_trm G t T \<Longrightarrow> inert G \<Longrightarrow> t = trm_var (avar_f x) \<Longrightarrow> variable_good G x T"
  "subtyp G S T \<Longrightarrow> inert G \<Longrightarrow> viewed_sub G S T"
  using canonical_view_aux by blast+

section \<open>Heap lookup and reduction\<close>

lemma variable_good_leaf:
  "variable_good G x T \<Longrightarrow> type_leaf G T A \<Longrightarrow>
    (\<And>U. A \<noteq> typ_bnd U) \<Longrightarrow>
    \<exists>B. variable_basis G x B \<and> leaf_sub G B A"
  unfolding variable_good_def by (blast intro: variable_view.vv_leaf)

lemma variable_fun:
  assumes "inert G" "ty_trm G (trm_var (avar_f x)) (typ_all S T)"
  shows "\<exists>S0 T0. binds x (typ_all S0 T0) G \<and>
     (arrow_edge G)\<^sup>*\<^sup>* (typ_all S0 T0) (typ_all S T)"
  using variable_good_leaf[OF canonical_view(1)[OF assms(2,1) refl],
      of "typ_all S T"]
  by (auto intro: type_leaf.leaf_here dest!: ls_to_all simp: variable_basis_def)

lemma variable_con:
  assumes "inert G" "ty_trm G (trm_var (avar_f x)) (typ_con Ts is T)"
  shows "binds x (typ_con Ts is T) G"
  using variable_good_leaf[OF canonical_view(1)[OF assms(2,1) refl],
      of "typ_con Ts is T"]
  by (auto intro: type_leaf.leaf_here dest!: ls_to_con simp: variable_basis_def)

lemma variable_field:
  assumes "inert G" "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))"
  shows "\<exists>U F. binds x (typ_bnd U) G \<and>
     record_lookup (open_rec_typ 0 x U) (label_trm a) = Some (dec_trm a F F) \<and>
     subtyp G S F \<and> subtyp G F T"
proof -
  have L: "type_leaf G (typ_rcd (dec_trm a S T)) (typ_rcd (dec_trm a S T))"
    by (intro type_leaf.leaf_here) auto
  from variable_good_leaf[OF canonical_view(1)[OF assms(2,1) refl] L]
  obtain B where B: "variable_basis G x B" "leaf_sub G B (typ_rcd (dec_trm a S T))" by (simp; blast)
  from ls_to_fld[OF B(2)] B(1) obtain S0 T0 where
    F: "B = typ_rcd (dec_trm a S0 T0)" "subtyp G S S0" "subtyp G T0 T" by auto
  with B(1) show ?thesis by (auto simp: variable_basis_def elim: record_dec.cases)
qed

inductive_cases lit_all_inv: "ty_lit G l (typ_all S T)"
inductive_cases lit_con_inv: "ty_lit G l (typ_con Ts is T)"
inductive_cases item_ty_inv: "ty_item_s G h x"
inductive_cases init_sel_inv: "well_init G d V (trm_sel v a) i"
inductive_cases commit_sel_inv: "well_committed G d (trm_sel v a)"
inductive_cases commit_var_inv: "well_committed G d (trm_var v)"
inductive_cases committed_obj_inv: "committed_heap_item G d (item_obj U ds)"
inductive_cases heap_field_inv: "ty_heap_def G hd0 (dec_trm a S T)"

lemma heap_def_label_matches:
  "ty_heap_def G hd0 D \<Longrightarrow> heap_def_label hd0 = dec_label D"
  by (erule ty_heap_def.cases) auto

lemma heap_defs_lookup:
  "ty_defs heap_def_label ty_heap_def G ds T \<Longrightarrow>
    record_lookup T l = Some D \<Longrightarrow>
    \<exists>hd0. get_labeld_list heap_def_label l ds = Some hd0 \<and> ty_heap_def G hd0 D"
  by (induction rule: ty_defs.induct)
     (auto dest: heap_def_label_matches split: if_splits)

lemma committed_defs_lookup:
  "committed_heap_defs d ds \<Longrightarrow> get_labeld_list heap_def_label l ds = Some hd0
   \<Longrightarrow> committed_heap_def d hd0"
  by (induction rule: committed_heap_defs.induct) (auto split: if_splits)

lemma map_of_decomp:
  "binds x v h \<Longrightarrow> \<exists>h1 h2. h = h1 @ [(x,v)] @ h2 \<and> x |\<notin>| env_dom h1"
proof (induction h)
  case Nil
  then show ?case by simp
next
  case (Cons p h)
  obtain y w where P: "p = (y,w)" by (cases p) auto
  show ?case
  proof (cases "x = y")
    case True
    with Cons.prems P show ?thesis by (intro exI[of _ "[]"] exI[of _ h]) auto
  next
    case False
    with Cons P obtain h1 h2 where "h = h1 @ [(x,v)] @ h2" "x |\<notin>| env_dom h1" by auto
    with P False show ?thesis by (intro exI[of _ "p # h1"] exI[of _ h2]) simp
  qed
qed

lemma defs_update_exists:
  "get_labeld_list heap_def_label (label_trm a) hds = Some (heap_def_trm a old)
   \<Longrightarrow> \<exists>hds'. defs_update hds a y hds'"
  by (induction hds) (auto intro: defs_update.intros split: if_splits)

lemma ty_avars_length:
  assumes "ty_avars G avs Ts"
  shows "length avs = length (typs_to_list Ts)"
  using assms by (induction avs arbitrary: Ts) (auto elim: ty_avars.cases)

lemma vars_of_avars_length:
  "vars_of_avars xs avs \<Longrightarrow> length xs = length avs"
  by (induction rule: vars_of_avars.induct) auto

lemma heap_correspond_item:
  "heap_correspond G h \<Longrightarrow> binds x T G \<Longrightarrow> ty_item_s G h x"
  unfolding heap_correspond_def env_dom_iff by auto

lemma free_sub_heaps_committed:
  "free_sub_heaps G d h ees \<Longrightarrow> well_committed_heap G d h"
  by (induction rule: free_sub_heaps.induct) auto

definition term_shapes where
  "term_shapes G t \<longleftrightarrow>
   (\<exists>x. t = trm_var (avar_f x)) \<or>
   (\<exists>x z S U. t = trm_app (avar_f x) (avar_f z) \<and>
      ty_trm G (trm_var (avar_f x)) (typ_all S U)) \<or>
   (\<exists>x avs Ts is U xs. t = trm_new (avar_f x) avs \<and>
      ty_trm G (trm_var (avar_f x)) (typ_con Ts is U) \<and> ty_avars G avs Ts \<and> vars_of_avars xs avs) \<or>
   (\<exists>x a S U. t = trm_sel (avar_f x) a \<and>
      ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S U))) \<or>
   (\<exists>x a y S U. t = trm_asn (avar_f x) a (avar_f y) \<and>
      ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S U))) \<or>
   (\<exists>S t0 u. t = trm_let S t0 u) \<or>
   (\<exists>S l u. t = trm_lit S l u)"

lemma top_term_shapes_aux:
  "(ty_trm G t T \<longrightarrow> term_shapes G t) \<and>
    (ty_lit H l U \<longrightarrow> True) \<and> (subtyp J S V \<longrightarrow> True) \<and>
    (ty_avars K avs Ts \<longrightarrow> True)"
  by (rule ty_trm_ty_lit_subtyp_ty_avars.induct) (auto simp: term_shapes_def)

lemma top_term_shapes:
  assumes D: "ty_trm G t T"
  shows "
   (\<exists>x. t = trm_var (avar_f x)) \<or>
   (\<exists>x z S U. t = trm_app (avar_f x) (avar_f z) \<and>
      ty_trm G (trm_var (avar_f x)) (typ_all S U)) \<or>
   (\<exists>x avs Ts is U xs. t = trm_new (avar_f x) avs \<and>
      ty_trm G (trm_var (avar_f x)) (typ_con Ts is U) \<and> ty_avars G avs Ts \<and> vars_of_avars xs avs) \<or>
   (\<exists>x a S U. t = trm_sel (avar_f x) a \<and>
      ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S U))) \<or>
   (\<exists>x a y S U. t = trm_asn (avar_f x) a (avar_f y) \<and>
      ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S U))) \<or>
   (\<exists>S t0 u. t = trm_let S t0 u) \<or>
   (\<exists>S l u. t = trm_lit S l u)"
  using top_term_shapes_aux[THEN conjunct1, THEN mp, OF D] unfolding term_shapes_def .

lemma progress_var:
  "answer (cfg (trm_var (avar_f x)) s h) \<or>
    (\<exists>s' h' t'. red (cfg (trm_var (avar_f x)) s h) (cfg t' s' h'))"
  proof (cases s)
  case Nil
  then show ?thesis by (blast intro: answer.intros)
next
  case (Cons f fs)
  then show ?thesis by (cases f) (auto intro: red.intros)
qed

lemma heap_fun_exists:
  assumes "inert G" "heap_correspond G h"
    "ty_trm G (trm_var (avar_f x)) (typ_all S T)"
  shows "\<exists>U t. binds x (item_lit (lit_fun U t)) h"
proof -
  obtain S0 T0 where B: "binds x (typ_all S0 T0) G"
    using variable_fun[OF assms(1,3)] by blast
  from heap_correspond_item[OF assms(2) B] B show ?thesis
    by (cases rule: item_ty_inv) (auto elim!: lit_all_inv)
qed

lemma heap_con_exists:
  assumes "inert G" "heap_correspond G h"
    "ty_trm G (trm_var (avar_f x)) (typ_con Ts is T)"
  shows "\<exists>ds t. binds x (item_lit (lit_con Ts is T ds t)) h"
  using heap_correspond_item[OF assms(2) variable_con[OF assms(1,3)]]
    variable_con[OF assms(1,3)]
  by (cases rule: item_ty_inv) (auto elim!: lit_con_inv)

lemma heap_field_exists:
  assumes "inert G" "heap_correspond G h"
    "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))"
  shows "\<exists>U ds old. binds x (item_obj U ds) h \<and>
    get_labeld_list heap_def_label (label_trm a) ds = Some (heap_def_trm a old)"
proof -
  from variable_field[OF assms(1,3)] obtain U F where
    U: "binds x (typ_bnd U) G" "record_lookup (open_rec_typ 0 x U) (label_trm a) = Some (dec_trm a F F)"
    by blast
  from heap_correspond_item[OF assms(2) U(1)] U(1) obtain ds where
    H: "binds x (item_obj U ds) h" "ty_defs heap_def_label ty_heap_def G ds (open_rec_typ 0 x U)"
    by (cases rule: item_ty_inv) (auto elim: ty_lit.cases)
  from H(1) heap_defs_lookup[OF H(2) U(2)] show ?thesis
    by (auto elim!: heap_field_inv)
qed

lemma progress_sel:
  assumes "inert G" "heap_correspond G h" "well_committed_heap G d h"
    "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))"
    "well_init G d V (trm_sel (avar_f x) a) i"
  shows "\<exists>s' h' t'. red (cfg (trm_sel (avar_f x) a) s h) (cfg t' s' h')"
proof -
  from assms(5) have C: "binds x committed d"
    by (auto elim!: init_sel_inv commit_sel_inv commit_var_inv)
  obtain U ds old where H: "binds x (item_obj U ds) h"
    "get_labeld_list heap_def_label (label_trm a) ds = Some (heap_def_trm a old)"
    using heap_field_exists[OF assms(1,2,4)] by blast
  from assms(3) C H(1) have "committed_heap_defs d ds"
    unfolding well_committed_heap_def by (blast elim: committed_obj_inv)
  from committed_defs_lookup[OF this H(2)] obtain y where Y: "old = Some y"
    by (cases rule: committed_heap_def.cases) auto
  have "red (cfg (trm_sel (avar_f x) a) s h) (cfg (trm_var (avar_f y)) s h)"
    using H Y by (intro red.red_sel[where T=U and hds=ds]) simp_all
  then show ?thesis by blast
qed

lemma progress_asn:
  assumes "inert G" "heap_correspond G h"
    "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))"
  shows "\<exists>s' h' t'. red (cfg (trm_asn (avar_f x) a (avar_f y)) s h) (cfg t' s' h')"
proof -
  obtain U ds old where H: "binds x (item_obj U ds) h"
    "get_labeld_list heap_def_label (label_trm a) ds = Some (heap_def_trm a old)"
    using heap_field_exists[OF assms] by blast
  obtain p q where P: "h = p @ [(x,item_obj U ds)] @ q" "x |\<notin>| env_dom p"
    using map_of_decomp[OF H(1)] by blast
  obtain ds' where D: "defs_update ds a y ds'" using defs_update_exists[OF H(2)] by blast
  have "heap_update h x a y (p @ [(x,item_obj U ds')] @ q)"
    unfolding heap_update_def using P D by blast
  from red.red_asn[OF this] show ?thesis by blast
qed

lemma progress_new:
  assumes "inert G" "heap_correspond G h"
    "ty_trm G (trm_var (avar_f x)) (typ_con Ts is T)" "ty_avars G avs Ts" "vars_of_avars ys avs"
  shows "\<exists>s' h' t'. red (cfg (trm_new (avar_f x) avs) s h) (cfg t' s' h')"
proof -
  obtain ds t where H: "binds x (item_lit (lit_con Ts is T ds t)) h"
    using heap_con_exists[OF assms(1,2,3)] by blast
  obtain y where "y |\<notin>| env_dom h"
    "y |\<notin>| fv_list fv_def (open_rec_vars (open_rec_list open_rec_def) 1 ys ds)"
    using fresh_nat[of "env_dom h |\<union>| fv_list fv_def (open_rec_vars (open_rec_list open_rec_def) 1 ys ds)"]
    by auto
  moreover have "length ys = length (typs_to_list Ts)"
    using ty_avars_length[OF assms(4)] vars_of_avars_length[OF assms(5)] by simp
  ultimately show ?thesis using H assms(5) by (blast intro: red.red_new)
qed

section \<open>Context extensions and substitution\<close>

declare fset_of_list_elem[simp] fset_of_list_map[simp del]

lemma fset_inter_empty_iff:
  "A |\<inter>| B = {||} \<longleftrightarrow> (\<forall>x. x |\<in>| A \<longrightarrow> x |\<notin>| B)"
  by transfer auto

lemma fresh_exists:
  fixes L :: "nat fset"
  shows "\<exists>xs. length xs = n \<and> fresh L n xs"
proof (induction n arbitrary: L)
  case 0
  show ?case by (intro exI[of _ "[]"]) simp
next
  case (Suc n)
  obtain x where X: "x |\<notin>| L" using fresh_nat[of L] by blast
  obtain xs where "length xs = n" "fresh (L |\<union>| {|x|}) n xs"
    using Suc.IH[of "L |\<union>| {|x|}"] by blast
  with X show ?case by (intro exI[of _ "x # xs"]) simp
qed

lemma fresh_iff:
  "fresh L n xs \<longleftrightarrow> length xs = n \<and> distinct xs \<and> (\<forall>x\<in>set xs. x |\<notin>| L)"
  by (induction L n xs rule: fresh.induct) auto

definition env_le where
  "env_le E F \<longleftrightarrow> (\<forall>x v. binds x v E \<longrightarrow> binds x v F)"

lemma env_le_refl [simp]: "env_le E E"
  by (simp add: env_le_def)

lemma env_le_prefix:
  "env_le E F \<Longrightarrow> env_le (P @ E) (P @ F)"
  by (auto simp: env_le_def map_add_def split: option.splits)

lemma env_le_cons:
  "env_le E F \<Longrightarrow> env_le ((x,T)#E) ((x,T)#F)"
  using env_le_prefix[of E F "[(x,T)]"] by simp

lemma env_le_append:
  "env_dom P |\<inter>| env_dom F = {||} \<Longrightarrow> env_le F (P @ F)"
  unfolding env_le_def fset_inter_empty_iff env_dom_iff
  by (auto simp: map_add_def split: option.splits)

lemma env_le_fresh:
  "x |\<notin>| env_dom E \<Longrightarrow> env_le E ((x,v)#E)"
  using env_dom_iff[of x E] by (auto simp: env_le_def)

lemma ty_def_context:
  "ty_def G d0 D \<Longrightarrow> ty_def H d0 D"
  by (erule ty_def.cases) (auto intro: ty_def.intros)

lemma ty_defs_context:
  "ty_defs def_label ty_def G ds T \<Longrightarrow> ty_defs def_label ty_def H ds T"
  by (induction rule: ty_defs.induct) (auto intro: ty_defs.intros ty_def_context)

lemmas ty_intros = ty_trm_ty_lit_subtyp_ty_avars.intros[simplified append.simps]

lemma ty_weak_aux:
  "(ty_trm G t T \<longrightarrow> (\<forall>H. env_le G H \<longrightarrow> ty_trm H t T)) \<and>
   (ty_lit G0 l T0 \<longrightarrow> (\<forall>H. env_le G0 H \<longrightarrow> ty_lit H l T0)) \<and>
   (subtyp G1 S U \<longrightarrow> (\<forall>H. env_le G1 H \<longrightarrow> subtyp H S U)) \<and>
   (ty_avars G2 vs Ts \<longrightarrow> (\<forall>H. env_le G2 H \<longrightarrow> ty_avars H vs Ts))"
proof (induct rule: ty_trm_ty_lit_subtyp_ty_avars.induct)
  case ty_var
  then show ?case by (auto simp: env_le_def intro: ty_intros(1))
next
  case (ty_let G t T L u U)
  then show ?case by (intro allI impI ty_intros(6)[where L=L])
     (auto dest: env_le_cons)
next
  case (ty_llit G l T L u U)
  then show ?case by (intro allI impI ty_intros(7)[where L=L])
     (auto dest: env_le_cons)
next
  case (ty_all_intro L T G t U)
  then show ?case by (intro allI impI ty_intros(12)[where L=L])
     (auto dest: env_le_cons)
next
  case (ty_con_intro Ts L T G ds t T' is0)
  show ?case
  proof (intro allI impI)
    fix H assume E: "env_le G H"
    show "ty_lit H (lit_con Ts is0 T ds t) (typ_con Ts is0 T)"
    proof (rule ty_trm_ty_lit_subtyp_ty_avars.ty_con_intro[where L=L and T'=T'])
      show "\<forall>x ys. length ys = length (typs_to_list Ts) \<longrightarrow>
        fresh L (Suc (length ys)) (x#ys) \<longrightarrow>
        ty_defs def_label ty_def ([(x,open_rec_vars open_rec_typ 0 (x#ys) T)] @
          (singles (rev ys) (rev (typs_to_list Ts)) @ H))
         (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) ds) (open_rec_vars open_rec_typ 0 (x#ys) T)"
        using ty_con_intro.hyps(1) by (blast intro: ty_defs_context)
      show "\<forall>x ys. length ys = length (typs_to_list Ts) \<longrightarrow>
        fresh L (Suc (length ys)) (x#ys) \<longrightarrow>
        ty_trm ([(x,open_rec_vars open_rec_typ 0 (x#ys) T)] @
          (singles (rev ys) (rev (typs_to_list Ts)) @ H))
         (open_rec_vars open_rec_trm 0 (x#ys) t) (open_rec_vars open_rec_typ 0 (x#ys) T')"
        using ty_con_intro.hyps(2) E
        by (metis env_le_prefix)
    qed
  qed
next
  case (subtyp_all G S2 S1 L T1 T2)
  then show ?case by (intro allI impI ty_intros(25)[where L=L])
     (auto dest: env_le_cons)
next
  case ty_new
  then show ?case by (blast intro: ty_intros(3))
qed (auto intro: ty_intros)

lemma ty_weak:
  "ty_trm G t T \<Longrightarrow> env_le G H \<Longrightarrow> ty_trm H t T"
  "ty_lit G l T \<Longrightarrow> env_le G H \<Longrightarrow> ty_lit H l T"
  "subtyp G S T \<Longrightarrow> env_le G H \<Longrightarrow> subtyp H S T"
  "ty_avars G avs Ts \<Longrightarrow> env_le G H \<Longrightarrow> ty_avars H avs Ts"
  using ty_weak_aux by blast+

fun ren_avar where
  "ren_avar r (avar_b i) = avar_b i"
| "ren_avar r (avar_f x) = avar_f (r x)"

fun ren_typ and ren_typs and ren_dec where
  "ren_typ r typ_top = typ_top"
| "ren_typ r typ_bot = typ_bot"
| "ren_typ r (typ_rcd D) = typ_rcd (ren_dec r D)"
| "ren_typ r (typ_and S T) = typ_and (ren_typ r S) (ren_typ r T)"
| "ren_typ r (typ_sel v A) = typ_sel (ren_avar r v) A"
| "ren_typ r (typ_bnd T) = typ_bnd (ren_typ r T)"
| "ren_typ r (typ_all S T) = typ_all (ren_typ r S) (ren_typ r T)"
| "ren_typ r (typ_con Ts is0 T) = typ_con (ren_typs r Ts) is0 (ren_typ r T)"
| "ren_typs r typs_nil = typs_nil"
| "ren_typs r (typs_cons T Ts) = typs_cons (ren_typ r T) (ren_typs r Ts)"
| "ren_dec r (dec_typ A S T) = dec_typ A (ren_typ r S) (ren_typ r T)"
| "ren_dec r (dec_trm a S T) = dec_trm a (ren_typ r S) (ren_typ r T)"

fun ren_def where
  "ren_def r (def_typ A T) = def_typ A (ren_typ r T)"
| "ren_def r (def_trm a) = def_trm a"

fun ren_trm and ren_lit where
  "ren_trm r (trm_var v) = trm_var (ren_avar r v)"
| "ren_trm r (trm_sel v a) = trm_sel (ren_avar r v) a"
| "ren_trm r (trm_app v w) = trm_app (ren_avar r v) (ren_avar r w)"
| "ren_trm r (trm_let T t u) = trm_let (ren_typ r T) (ren_trm r t) (ren_trm r u)"
| "ren_trm r (trm_lit T l t) = trm_lit (ren_typ r T) (ren_lit r l) (ren_trm r t)"
| "ren_trm r (trm_asn v a w) = trm_asn (ren_avar r v) a (ren_avar r w)"
| "ren_trm r (trm_new v vs) = trm_new (ren_avar r v) (map (ren_avar r) vs)"
| "ren_lit r (lit_fun T t) = lit_fun (ren_typ r T) (ren_trm r t)"
| "ren_lit r (lit_con Ts is0 T ds t) =
    lit_con (ren_typs r Ts) is0 (ren_typ r T) (map (ren_def r) ds) (ren_trm r t)"

lemma ren_list [simp]:
  "typs_to_list (ren_typs r Ts) = map (ren_typ r) (typs_to_list Ts)"
  by (induction Ts) auto

lemma ren_open_avar [simp]:
  "ren_avar r (open_avar k x v) = open_avar k (r x) (ren_avar r v)"
  by (cases v) auto

lemma ren_open_typ_aux:
  "(\<forall>k x. ren_typ r (open_rec_typ k x T) = open_rec_typ k (r x) (ren_typ r T)) \<and>
   (\<forall>k x. ren_typs r (open_rec_typs k x Ts) = open_rec_typs k (r x) (ren_typs r Ts)) \<and>
   (\<forall>k x. ren_dec r (open_rec_dec k x D) = open_rec_dec k (r x) (ren_dec r D))"
  by (rule itype_typs_dec.induct) auto

lemma ren_open_typ [simp]:
  "ren_typ r (open_rec_typ k x T) = open_rec_typ k (r x) (ren_typ r T)"
  "ren_typs r (open_rec_typs k x Ts) = open_rec_typs k (r x) (ren_typs r Ts)"
  "ren_dec r (open_rec_dec k x D) = open_rec_dec k (r x) (ren_dec r D)"
  using ren_open_typ_aux by blast+

lemma ren_open_def [simp]:
  "ren_def r (open_rec_def k x D) = open_rec_def k (r x) (ren_def r D)"
  by (cases D) auto

lemma ren_open_def_list [simp]:
  "map (ren_def r) (open_rec_list open_rec_def k x ds) =
    open_rec_list open_rec_def k (r x) (map (ren_def r) ds)"
  by (simp add: open_rec_list_def comp_def)

lemma ren_open_trm_aux:
  "(\<forall>k x. ren_trm r (open_rec_trm k x t) = open_rec_trm k (r x) (ren_trm r t)) \<and>
   (\<forall>k x. ren_lit r (open_rec_lit k x l) = open_rec_lit k (r x) (ren_lit r l))"
  by (rule trm_lit.induct) (auto simp: Let_def comp_def)

lemma ren_open_trm [simp]:
  "ren_trm r (open_rec_trm k x t) = open_rec_trm k (r x) (ren_trm r t)"
  "ren_lit r (open_rec_lit k x l) = open_rec_lit k (r x) (ren_lit r l)"
  using ren_open_trm_aux by blast+

lemma ren_open_vars:
  "(\<And>k x t. f (opn k x t) = opn' k (r x) (f t)) \<Longrightarrow>
   f (open_rec_vars opn k xs t) = open_rec_vars opn' k (map r xs) (f t)"
  by (induction xs arbitrary: k t) auto

lemma ren_opens [simp]:
  "ren_typ r (open_rec_vars open_rec_typ k xs T) = open_rec_vars open_rec_typ k (map r xs) (ren_typ r T)"
  "ren_trm r (open_rec_vars open_rec_trm k xs t) = open_rec_vars open_rec_trm k (map r xs) (ren_trm r t)"
  "map (ren_def r) (open_rec_vars (open_rec_list open_rec_def) k xs ds) =
    open_rec_vars (open_rec_list open_rec_def) k (map r xs) (map (ren_def r) ds)"
  by (rule ren_open_vars; simp)+

lemma ren_vars_of_avars:
  "vars_of_avars xs vs \<Longrightarrow> vars_of_avars (map r xs) (map (ren_avar r) vs)"
  by (induction rule: vars_of_avars.induct) (auto intro: vars_of_avars.intros)

lemma ren_ty_def:
  "ty_def G d0 D \<Longrightarrow> ty_def H (ren_def r d0) (ren_dec r D)"
  by (erule ty_def.cases) (simp_all add: ty_def.intros)

lemma ren_ty_defs:
  "ty_defs def_label ty_def G ds T \<Longrightarrow>
    ty_defs def_label ty_def H (map (ren_def r) ds) (ren_typ r T)"
proof (induction rule: ty_defs.induct)
  case ty_defs_one
  then show ?case by (simp add: ty_defs.ty_defs_one ren_ty_def)
next
  case (ty_defs_cons G ds T d0 D)
  have L: "def_label (ren_def r e) = def_label e" for e by (cases e) auto
  have A: "get_labeld_list def_label a (map (ren_def r) es) =
        map_option (ren_def r) (get_labeld_list def_label a es)" for a es
    by (induction es) (simp_all add: L)
  show ?case using ty_defs_cons by (simp add: ty_defs.ty_defs_cons ren_ty_def L A)
qed

definition ty_map where
  "ty_map r G H \<longleftrightarrow>
     (\<forall>x T. binds x T G \<longrightarrow> ty_trm H (trm_var (avar_f (r x))) (ren_typ r T))"

definition ren_ctx where
  "ren_ctx r = map (\<lambda>(x,T). (r x, ren_typ r T))"

lemma ren_ctx_simps [simp]:
  "ren_ctx r [] = []"
  "ren_ctx r ((x,T)#P) = (r x,ren_typ r T) # ren_ctx r P"
  "ren_ctx r (P@Q) = ren_ctx r P @ ren_ctx r Q"
  by (simp_all add: ren_ctx_def)

lemma ty_map_prefix:
  assumes M: "ty_map r G H"
    and R: "\<forall>z. z |\<in>| env_dom P \<longrightarrow> r z = z"
    and E: "env_dom P |\<inter>| env_dom H = {||}"
  shows "ty_map r (P @ G) (ren_ctx r P @ H)"
proof -
  have P: "ren_ctx r P = map (\<lambda>(x,T). (x,ren_typ r T)) P"
    unfolding ren_ctx_def using R by (intro map_cong) (auto simp: image_iff split: prod.splits)
  have D: "env_dom (ren_ctx r P) = env_dom P"
    unfolding P by (induction P) (auto split: prod.splits)
  have EH: "env_le H (ren_ctx r P @ H)"
    by (rule env_le_append) (simp add: D E)
  have F: "map_of (ren_ctx r P) z = map_option (ren_typ r) (map_of P z)" for z
    by (simp add: P map_of_map)
  show ?thesis
  proof (unfold ty_map_def, intro allI impI)
    fix z T assume A: "binds z T (P@G)"
    show "ty_trm (ren_ctx r P@H) (trm_var (avar_f (r z))) (ren_typ r T)"
    proof (cases "map_of P z")
      case None
      with A M have "ty_trm H (trm_var (avar_f (r z))) (ren_typ r T)"
        by (auto simp: map_add_def ty_map_def)
      from ty_weak(1)[OF this EH] show ?thesis .
    next
      case (Some U)
      with A R env_dom_iff[of z P] have "r z = z" "T = U" by (auto simp: map_add_def)
      with F Some show ?thesis by (auto simp: map_add_def intro: ty_intros(1))
    qed
  qed
qed

lemma ty_map_cons:
  "ty_map r G H \<Longrightarrow> r x = x \<Longrightarrow> x |\<notin>| env_dom H
   \<Longrightarrow> ty_map r ((x,T)#G) ((x,ren_typ r T)#H)"
  using ty_map_prefix[of r G H "[(x,T)]"] by (auto simp: fset_inter_empty_iff)

lemma ren_singles:
  "ren_ctx r (singles xs ts) = singles (map r xs) (map (ren_typ r) ts)"
  by (induction xs ts rule: list_induct2') (auto simp: singles_def)

lemma singles_dom:
  "length xs = length ts \<Longrightarrow> env_dom (singles xs ts) = fset_of_list xs"
  by (simp add: singles_def rev_map[symmetric])

definition ctor_ctx where
  "ctor_ctx x ys T Ts = (x,open_rec_vars open_rec_typ 0 (x#ys) T) # singles (rev ys) (rev (typs_to_list Ts))"

lemma ctor_ctx_dom:
  "length ys = length (typs_to_list Ts) \<Longrightarrow> env_dom (ctor_ctx x ys T Ts) = fset_of_list (x#ys)"
  by (simp add: ctor_ctx_def singles_dom)

lemma ren_ctor_ctx:
  "r x = x \<Longrightarrow> map r ys = ys \<Longrightarrow>
    ren_ctx r (ctor_ctx x ys T Ts) = ctor_ctx x ys (ren_typ r T) (ren_typs r Ts)"
  by (simp add: ctor_ctx_def ren_singles rev_map[symmetric])

definition fixes_outside where
  "fixes_outside r K \<longleftrightarrow> (\<forall>x. x |\<notin>| K \<longrightarrow> r x = x)"

lemma ty_map_binder:
  assumes M: "ty_map r G H" and R: "fixes_outside r K"
    and B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H'. ty_map r ((x,T)#G) H' \<longrightarrow> P (r x) H')"
  shows "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H \<longrightarrow> P x ((x,ren_typ r T)#H)"
proof (intro allI impI)
  fix x assume X: "x |\<notin>| L |\<union>| K |\<union>| env_dom H"
  then have "r x = x" using R by (simp add: fixes_outside_def)
  moreover have "ty_map r ((x,T)#G) ((x,ren_typ r T)#H)"
    using M X calculation by (simp add: ty_map_cons)
  ultimately show "P x ((x,ren_typ r T)#H)" using B X by fastforce
qed

lemma ty_map_aux:
  assumes R: "fixes_outside r K"
  shows
  "(ty_trm G t T \<longrightarrow> (\<forall>H. ty_map r G H \<longrightarrow> ty_trm H (ren_trm r t) (ren_typ r T))) \<and>
   (ty_lit G0 l T0 \<longrightarrow> (\<forall>H. ty_map r G0 H \<longrightarrow> ty_lit H (ren_lit r l) (ren_typ r T0))) \<and>
   (subtyp G1 S U \<longrightarrow> (\<forall>H. ty_map r G1 H \<longrightarrow> subtyp H (ren_typ r S) (ren_typ r U))) \<and>
   (ty_avars G2 vs Ts \<longrightarrow> (\<forall>H. ty_map r G2 H \<longrightarrow> ty_avars H (map (ren_avar r) vs) (ren_typs r Ts)))"
proof (induct rule: ty_trm_ty_lit_subtyp_ty_avars.induct)
  case ty_var
  then show ?case by (simp add: ty_map_def)
next
  case (ty_let G t T L u U)
  show ?case
  proof (intro allI impI)
    fix H assume M: "ty_map r G H"
    have A: "ty_trm H (ren_trm r t) (ren_typ r T)" using ty_let M by blast
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H'. ty_map r ((x,T)#G) H' \<longrightarrow>
      ty_trm H' (open_rec_trm 0 (r x) (ren_trm r u)) (ren_typ r U))"
      using ty_let by simp
    from ty_intros(6)[OF A ty_map_binder[where P="\<lambda>x H'. ty_trm H' (open_rec_trm 0 x (ren_trm r u)) (ren_typ r U)", OF M R B]]
    show "ty_trm H (ren_trm r (trm_let T t u)) (ren_typ r U)" by simp
  qed
next
  case (ty_llit G l T L u U)
  show ?case
  proof (intro allI impI)
    fix H assume M: "ty_map r G H"
    have A: "ty_lit H (ren_lit r l) (ren_typ r T)" using ty_llit M by blast
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H'. ty_map r ((x,T)#G) H' \<longrightarrow>
      ty_trm H' (open_rec_trm 0 (r x) (ren_trm r u)) (ren_typ r U))"
      using ty_llit by simp
    from ty_intros(7)[OF A ty_map_binder[where P="\<lambda>x H'. ty_trm H' (open_rec_trm 0 x (ren_trm r u)) (ren_typ r U)", OF M R B]]
    show "ty_trm H (ren_trm r (trm_lit T l u)) (ren_typ r U)" by simp
  qed
next
  case (ty_all_intro L T G t U)
  show ?case
  proof (intro allI impI)
    fix H assume M: "ty_map r G H"
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H'. ty_map r ((x,T)#G) H' \<longrightarrow>
      ty_trm H' (open_rec_trm 0 (r x) (ren_trm r t)) (open_rec_typ 0 (r x) (ren_typ r U)))"
      using ty_all_intro by simp
    from ty_intros(12)[OF ty_map_binder[where P="\<lambda>x H'. ty_trm H' (open_rec_trm 0 x (ren_trm r t)) (open_rec_typ 0 x (ren_typ r U))", OF M R B]]
    show "ty_lit H (ren_lit r (lit_fun T t)) (ren_typ r (typ_all T U))" by simp
  qed
next
  case (subtyp_all G S2 S1 L T1 T2)
  show ?case
  proof (intro allI impI)
    fix H assume M: "ty_map r G H"
    have A: "subtyp H (ren_typ r S2) (ren_typ r S1)" using subtyp_all M by blast
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H'. ty_map r ((x,S2)#G) H' \<longrightarrow>
      subtyp H' (open_rec_typ 0 (r x) (ren_typ r T1)) (open_rec_typ 0 (r x) (ren_typ r T2)))"
      using subtyp_all by simp
    from ty_intros(25)[OF A ty_map_binder[where P="\<lambda>x H'. subtyp H' (open_rec_typ 0 x (ren_typ r T1)) (open_rec_typ 0 x (ren_typ r T2))", OF M R B]]
    show "subtyp H (ren_typ r (typ_all S1 T1)) (ren_typ r (typ_all S2 T2))" by simp
  qed
next
  case (ty_con_intro Ts L T G ds t T' is0)
  show ?case
  proof (intro allI impI)
    fix H assume M: "ty_map r G H"
    let ?L = "L |\<union>| K |\<union>| env_dom H"
    have K:
      "ty_defs def_label ty_def (ctor_ctx x ys (ren_typ r T) (ren_typs r Ts)@H)
         (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) (map (ren_def r) ds))
         (open_rec_vars open_rec_typ 0 (x#ys) (ren_typ r T)) \<and>
       ty_trm (ctor_ctx x ys (ren_typ r T) (ren_typs r Ts)@H)
         (open_rec_vars open_rec_trm 0 (x#ys) (ren_trm r t))
         (open_rec_vars open_rec_typ 0 (x#ys) (ren_typ r T'))"
      if N: "length ys = length (typs_to_list Ts)"
        and F: "fresh ?L (Suc (length ys)) (x#ys)" for x ys
    proof -
      let ?P = "ctor_ctx x ys T Ts"
      have A: "r x = x" "map r ys = ys" "fresh L (Suc (length ys)) (x#ys)"
        using F R by (auto simp: fresh_iff fixes_outside_def intro!: map_idI)
      have E: "env_dom ?P |\<inter>| env_dom H = {||}"
        using F N by (simp add: ctor_ctx_dom fresh_iff fset_inter_empty_iff)
      have J: "\<forall>z. z |\<in>| env_dom ?P \<longrightarrow> r z = z"
        using F N R by (auto simp: ctor_ctx_dom fresh_iff fixes_outside_def)
      have M': "ty_map r (?P@G) (ren_ctx r ?P@H)"
        by (rule ty_map_prefix[OF M J E])
      from ty_con_intro N A(3) have D:
        "ty_defs def_label ty_def (?P@G) (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) ds)
          (open_rec_vars open_rec_typ 0 (x#ys) T)"
        by (fastforce simp: ctor_ctx_def)
      have TT: "ty_trm (ren_ctx r ?P@H) (ren_trm r (open_rec_vars open_rec_trm 0 (x#ys) t))
        (ren_typ r (open_rec_vars open_rec_typ 0 (x#ys) T'))"
        using ty_con_intro N A(3) M' by (fastforce simp: ctor_ctx_def)
      from ren_ty_defs[OF D, of "ren_ctx r ?P@H" r] TT show ?thesis
        by (simp add: A(1,2) ren_ctor_ctx)
    qed
    show "ty_lit H (ren_lit r (lit_con Ts is0 T ds t)) (ren_typ r (typ_con Ts is0 T))"
      unfolding ren_lit.simps ren_typ.simps
      by (rule ty_intros(13)[where L="?L" and T'="ren_typ r T'"])
         (use K in \<open>simp_all add: ctor_ctx_def\<close>)
  qed
next
  case (ty_new G x Ts is0 T avs xs)
  show ?case
  proof (intro allI impI)
    fix H assume M: "ty_map r G H"
    have A: "ty_trm H (trm_var (avar_f (r x))) (typ_con (ren_typs r Ts) is0 (ren_typ r T))"
      using ty_new M by simp
    have B: "ty_avars H (map (ren_avar r) avs) (ren_typs r Ts)" using ty_new M by blast
    from ty_intros(3)[OF A B ren_vars_of_avars[OF ty_new.hyps(5)]]
    show "ty_trm H (ren_trm r (trm_new (avar_f x) avs)) (ren_typ r (typ_bnd (open_rec_vars open_rec_typ 1 xs T)))"
      by simp
  qed
qed (auto intro: ty_intros ren_vars_of_avars)

lemma ty_rename:
  "fixes_outside r K \<Longrightarrow> ty_map r G H \<Longrightarrow>
   ty_trm G t T \<Longrightarrow> ty_trm H (ren_trm r t) (ren_typ r T)"
  "fixes_outside r K \<Longrightarrow> ty_map r G H \<Longrightarrow>
   ty_lit G l T \<Longrightarrow> ty_lit H (ren_lit r l) (ren_typ r T)"
  "fixes_outside r K \<Longrightarrow> ty_map r G H \<Longrightarrow>
   subtyp G S U \<Longrightarrow> subtyp H (ren_typ r S) (ren_typ r U)"
  using ty_map_aux by blast+

lemmas init_intros = well_committed_well_committed_avars_well_committed_lit_well_init_well_inits.intros[simplified append.simps]

lemma init_var_intro:
  "binds x i d \<Longrightarrow> (i = committed \<or> x |\<in>| V) \<Longrightarrow> init_var d V x i"
  by (cases i) (auto intro: init_var.intros)

lemma init_var_commit_inv:
  "init_var d V x committed \<Longrightarrow> binds x committed d"
  by (induction "committed" rule: init_var.induct) (auto elim: init_sub.cases)

lemma init_var_free_inv:
  "init_var d V x free \<Longrightarrow> binds x free d \<and> x |\<in>| V"
  by (induction "free" rule: init_var.induct) (auto elim: init_sub.cases)

inductive_cases well_init_var_inv: "well_init G d V (trm_var (avar_f x)) i"

lemma well_init_var_iff:
  "well_init G d V (trm_var (avar_f x)) i \<longleftrightarrow> init_var d V x i"
  by (auto elim!: well_init_var_inv commit_var_inv intro: init_intros(12) init_var.init_var_commit)

lemma init_var_le:
  "init_var d V x i \<Longrightarrow> env_le d D \<Longrightarrow> V |\<subseteq>| W \<Longrightarrow> init_var D W x i"
  by (induction rule: init_var.induct) (auto simp: env_le_def fsubset_iff intro: init_var.intros)

definition init_map where
  "init_map r d V D W \<longleftrightarrow>
    (\<forall>x i. binds x i d \<longrightarrow> (i = committed \<or> x |\<in>| V) \<longrightarrow> init_var D W (r x) i)"

lemma init_map_var:
  "init_var d V x i \<Longrightarrow> init_map r d V D W \<Longrightarrow> init_var D W (r x) i"
  by (induction rule: init_var.induct) (auto simp: init_map_def intro: init_var.init_var_sub)

lemma init_map_commit:
  "init_map r d V D W \<Longrightarrow> binds x committed d \<Longrightarrow> binds (r x) committed D"
  by (auto simp: init_map_def dest: init_var_commit_inv)

lemma init_map_empty:
  "init_map r d V D W \<Longrightarrow> init_map r d {||} D {||}"
  by (auto simp: init_map_def intro: init_var.init_var_commit dest: init_var_commit_inv)

lemma init_map_cons:
  assumes M: "init_map r d V D W" and X: "r x = x" "x |\<notin>| env_dom D"
    and Z: "V' = V |\<union>| {|x|} \<and> W' = W |\<union>| {|x|} \<or> i = committed \<and> V'=V \<and> W'=W"
  shows "init_map r ((x,i)#d) V' ((x,i)#D) W'"
proof (unfold init_map_def, intro allI impI)
  fix y j assume B: "binds y j ((x,i)#d)" and V: "j = committed \<or> y |\<in>| V'"
  show "init_var ((x,i)#D) W' (r y) j"
  proof (cases "y=x")
    case True
    with X B Z show ?thesis by (auto intro: init_var_intro)
  next
    case False
    have I: "init_var D W (r y) j" using False M B V Z
      by (auto simp: init_map_def)
    have "W |\<subseteq>| W'" using Z by (auto simp: fsubset_iff)
    from init_var_le[OF I env_le_fresh[OF X(2)] this] show ?thesis .
  qed
qed

lemma init_map_prefix:
  assumes M: "init_map r d V D W" and R: "\<forall>x. x |\<in>| env_dom Q \<longrightarrow> r x = x"
    and F: "env_dom Q |\<inter>| env_dom D = {||}"
  shows "init_map r (Q@d) (env_dom Q) (Q@D) (env_dom Q)"
proof (unfold init_map_def, intro allI impI)
  fix x i assume B: "binds x i (Q@d)" and X: "i = committed \<or> x |\<in>| env_dom Q"
  show "init_var (Q@D) (env_dom Q) (r x) i"
  proof (cases "map_of Q x")
    case None
    with B X have A: "binds x committed d" "i = committed" using env_dom_iff[of x Q] by (auto simp: map_add_def)
    from init_map_commit[OF M A(1)] env_le_append[OF F] A(2) show ?thesis
      by (auto simp: env_le_def intro: init_var.init_var_commit)
  next
    case (Some j)
    with B R have "r x = x" "i = j" using env_dom_iff[of x Q] by (auto simp: map_add_def)
    with Some env_dom_iff[of x Q] show ?thesis
      by (intro init_var_intro) (auto simp: map_add_def)
  qed
qed

definition ren_eff where
  "ren_eff r e = map (\<lambda>(x,a). (r x,a)) e"

lemma ren_eff_simps [simp]:
  "ren_eff r [] = []"
  "ren_eff r ((x,a)#xs) = (r x,a)#ren_eff r xs"
  "ren_eff r (es @ fs) = ren_eff r es @ ren_eff r fs"
  by (simp_all add: ren_eff_def)

lemma eff_rename:
  assumes "eff_trm t e" and R: "fixes_outside r K"
  shows "eff_trm (ren_trm r t) (ren_eff r e)"
  using assms(1)
proof (induction rule: eff_trm.induct)
  case (eff_let t eff1 L u eff2 T)
  have B: "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
    eff_trm (open_rec_trm 0 x (ren_trm r u)) (ren_eff r eff2)"
    using eff_let R by (auto simp: fixes_outside_def)
  show ?case using eff_trm.eff_let[OF eff_let.IH(1) B] by simp
next
  case (eff_llit L u eff T l)
  have B: "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
    eff_trm (open_rec_trm 0 x (ren_trm r u)) (ren_eff r eff)"
    using eff_llit R by (auto simp: fixes_outside_def)
  show ?case using eff_trm.eff_llit[OF B, of "ren_typ r T" "ren_lit r l"] by simp
qed (auto intro: eff_trm.intros)

lemma ren_def_eff [simp]:
  "ren_eff r (def_eff x ds) = def_eff (r x) (map (ren_def r) ds)"
  by (induction x ds rule: def_eff.induct) auto

lemma has_effs_rename:
  assumes "has_effs t e" and R: "fixes_outside r K"
  shows "has_effs (ren_trm r t) (ren_eff r e)"
proof -
  obtain e0 where "eff_trm t e0" and E: "fset_of_list e = fset_of_list e0"
    using assms(1) unfolding has_effs_def by blast
  from eff_rename[OF this(1) R] E show ?thesis unfolding has_effs_def
    by (intro exI[of _ "ren_eff r e0"]) (auto simp: ren_eff_def fset_of_list_map)
qed

lemma init_map_binder:
  assumes M: "ty_map r G H" "init_map r d V D W" and R: "fixes_outside r K"
    and Z: "\<And>x. V' x = V |\<union>| {|x|} \<and> W' x = W |\<union>| {|x|} \<or> i = committed \<and> V' x = V \<and> W' x = W"
    and B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H' D' W''. ty_map r ((x,T)#G) H' \<longrightarrow> init_map r ((x,i)#d) (V' x) D' W''
           \<longrightarrow> P (r x) H' D' W'')"
  shows "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D \<longrightarrow>
    P x ((x,ren_typ r T)#H) ((x,i)#D) (W' x)"
proof (intro allI impI)
  fix x assume X: "x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D"
  have A: "r x = x" "x |\<notin>| env_dom H" "x |\<notin>| env_dom D" using X R
    by (simp_all add: fixes_outside_def)
  from ty_map_cons[OF M(1) A(1,2)] init_map_cons[OF M(2) A(1,3) Z[of x]] X B A(1)
  show "P x ((x,ren_typ r T)#H) ((x,i)#D) (W' x)" by fastforce
qed

lemma init_rename_aux:
  assumes R: "fixes_outside r K"
  shows
  "(well_committed G d t \<longrightarrow> (\<forall>H D. ty_map r G H \<longrightarrow>
       init_map r d {||} D {||} \<longrightarrow> well_committed H D (ren_trm r t))) \<and>
   (well_committed_avars G0 d0 vs \<longrightarrow> (\<forall>H D. ty_map r G0 H \<longrightarrow>
       init_map r d0 {||} D {||} \<longrightarrow> well_committed_avars H D (map (ren_avar r) vs))) \<and>
   (well_committed_lit G1 d1 l \<longrightarrow> (\<forall>H D. ty_map r G1 H \<longrightarrow>
       init_map r d1 {||} D {||} \<longrightarrow> well_committed_lit H D (ren_lit r l))) \<and>
   (well_init G2 d2 V u i \<longrightarrow> (\<forall>H D W. ty_map r G2 H \<longrightarrow>
       init_map r d2 V D W \<longrightarrow> well_init H D W (ren_trm r u) i)) \<and>
   (well_inits G3 d3 V0 vs0 is0 \<longrightarrow> (\<forall>H D W. ty_map r G3 H \<longrightarrow>
       init_map r d3 V0 D W \<longrightarrow> well_inits H D W (map (ren_avar r) vs0) is0))"
proof (induct rule: well_committed_well_committed_avars_well_committed_lit_well_init_well_inits.induct)
  case (commit_let G d t L T u)
  show ?case
  proof (intro allI impI)
    fix H D assume M: "ty_map r G H" "init_map r d {||} D {||}"
    have A: "well_committed H D (ren_trm r t)" using commit_let M by blast
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H' D' W. ty_map r ((x,T)#G) H' \<longrightarrow> init_map r ((x,committed)#d) {||} D' W \<longrightarrow>
        well_committed H' D' (open_rec_trm 0 (r x) (ren_trm r u)))"
      using commit_let by (auto dest: init_map_empty)
    from init_map_binder[OF M R, where P="\<lambda>x H' D' W'. well_committed H' D' (open_rec_trm 0 x (ren_trm r u))" and V'="\<lambda>_. {||}" and W'="\<lambda>_. {||}", OF _ B]
    have C: "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D \<longrightarrow>
       well_committed ((x,ren_typ r T)#H) ((x,committed)#D) (open_rec_trm 0 x (ren_trm r u))" by simp
    from init_intros(6)[OF A C] show "well_committed H D (ren_trm r (trm_let T t u))" by simp
  qed
next
  case (commit_llit G d l L T u)
  show ?case
  proof (intro allI impI)
    fix H D assume M: "ty_map r G H" "init_map r d {||} D {||}"
    have A: "well_committed_lit H D (ren_lit r l)" using commit_llit M by blast
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H' D' W. ty_map r ((x,T)#G) H' \<longrightarrow> init_map r ((x,committed)#d) {||} D' W \<longrightarrow>
        well_committed H' D' (open_rec_trm 0 (r x) (ren_trm r u)))"
      using commit_llit by (auto dest: init_map_empty)
    from init_map_binder[OF M R, where P="\<lambda>x H' D' W'. well_committed H' D' (open_rec_trm 0 x (ren_trm r u))" and V'="\<lambda>_. {||}" and W'="\<lambda>_. {||}", OF _ B]
    have C: "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D \<longrightarrow>
       well_committed ((x,ren_typ r T)#H) ((x,committed)#D) (open_rec_trm 0 x (ren_trm r u))" by simp
    from init_intros(7)[OF A C] show "well_committed H D (ren_trm r (trm_lit T l u))" by simp
  qed
next
  case (commit_all_intro L T G d t)
  show ?case
  proof (intro allI impI)
    fix H D assume M: "ty_map r G H" "init_map r d {||} D {||}"
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H' D' W. ty_map r ((x,T)#G) H' \<longrightarrow> init_map r ((x,committed)#d) {||} D' W \<longrightarrow>
        well_committed H' D' (open_rec_trm 0 (r x) (ren_trm r t)))"
      using commit_all_intro by (auto dest: init_map_empty)
    from init_map_binder[OF M R, where P="\<lambda>x H' D' W'. well_committed H' D' (open_rec_trm 0 x (ren_trm r t))" and V'="\<lambda>_. {||}" and W'="\<lambda>_. {||}", OF _ B]
    have C: "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D \<longrightarrow>
       well_committed ((x,ren_typ r T)#H) ((x,committed)#D) (open_rec_trm 0 x (ren_trm r t))" by simp
    from init_intros(10)[OF C] show "well_committed_lit H D (ren_lit r (lit_fun T t))" by simp
  qed
next
  case (init_let G d V t i L T u i')
  show ?case
  proof (intro allI impI)
    fix H D W assume M: "ty_map r G H" "init_map r d V D W"
    have A: "well_init H D W (ren_trm r t) i" using init_let M by blast
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H' D' W'. ty_map r ((x,T)#G) H' \<longrightarrow>
        init_map r ((x,i)#d) (V |\<union>| {|x|}) D' W' \<longrightarrow>
        well_init H' D' W' (open_rec_trm 0 (r x) (ren_trm r u)) i')"
      using init_let by simp
    from init_map_binder[OF M R, where P="\<lambda>x H' D' W'. well_init H' D' W' (open_rec_trm 0 x (ren_trm r u)) i'" and V'="\<lambda>x. V |\<union>| {|x|}" and W'="\<lambda>x. W |\<union>| {|x|}", OF _ B]
    have C: "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D \<longrightarrow>
       well_init ((x,ren_typ r T)#H) ((x,i)#D) (W |\<union>| {|x|}) (open_rec_trm 0 x (ren_trm r u)) i'" by simp
    from init_intros(17)[OF A C] show "well_init H D W (ren_trm r (trm_let T t u)) i'" by simp
  qed
next
  case (init_llit G d l L T V u i)
  show ?case
  proof (intro allI impI)
    fix H D W assume M: "ty_map r G H" "init_map r d V D W"
    have A: "well_committed_lit H D (ren_lit r l)" using init_llit M by (blast dest: init_map_empty)
    have B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>H' D' W'. ty_map r ((x,T)#G) H' \<longrightarrow> init_map r ((x,committed)#d) V D' W' \<longrightarrow>
        well_init H' D' W' (open_rec_trm 0 (r x) (ren_trm r u)) i)"
      using init_llit by simp
    from init_map_binder[OF M R, where P="\<lambda>x H' D' W'. well_init H' D' W' (open_rec_trm 0 x (ren_trm r u)) i" and V'="\<lambda>_. V" and W'="\<lambda>_. W", OF _ B]
    have C: "\<forall>x. x |\<notin>| L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D \<longrightarrow>
       well_init ((x,ren_typ r T)#H) ((x,committed)#D) W (open_rec_trm 0 x (ren_trm r u)) i" by simp
    from init_intros(18)[OF A C] show "well_init H D W (ren_trm r (trm_lit T l u)) i" by simp
  qed
next
  case (commit_con_intro is0 Ts L t ds T G d i)
  show ?case
  proof (intro allI impI)
    fix H D assume M: "ty_map r G H" "init_map r d {||} D {||}"
    let ?L = "L |\<union>| K |\<union>| env_dom H |\<union>| env_dom D"
    have N0: "length is0 = length (typs_to_list Ts)" using commit_con_intro by blast
    have B: "has_effs (open_rec_vars open_rec_trm 0 (x#ys) (ren_trm r t)) (def_eff x (map (ren_def r) ds)) \<and>
       well_init (ctor_ctx x ys (ren_typ r T) (ren_typs r Ts) @ H)
          ((x,free) # singles (rev ys) (rev is0) @ D) (fset_of_list ys |\<union>| {|x|})
          (open_rec_vars open_rec_trm 0 (x#ys) (ren_trm r t)) i"
      if N: "length ys = length (typs_to_list Ts)" and F: "fresh ?L (Suc (length ys)) (x#ys)" for x ys
    proof -
      let ?P = "ctor_ctx x ys T Ts"
      let ?Q = "(x,free) # singles (rev ys) (rev is0)"
      have A: "r x = x" "map r ys = ys" "fresh L (Suc (length ys)) (x#ys)"
        using F R by (auto simp: fresh_iff fixes_outside_def intro!: map_idI)
      have Q: "env_dom ?Q = fset_of_list ys |\<union>| {|x|}"
        using N N0 by (simp add: singles_dom funion_commute)
      have JQ: "\<forall>z. z |\<in>| env_dom ?Q \<longrightarrow> r z = z"
        using F R unfolding Q by (auto simp: fresh_iff fixes_outside_def)
      have FQ: "env_dom ?Q |\<inter>| env_dom D = {||}"
        using F unfolding Q by (auto simp: fresh_iff fset_inter_empty_iff)
      have JP: "\<forall>z. z |\<in>| env_dom ?P \<longrightarrow> r z = z"
        using F R N by (auto simp: ctor_ctx_dom fresh_iff fixes_outside_def)
      have FP: "env_dom ?P |\<inter>| env_dom H = {||}"
        using F N by (auto simp: ctor_ctx_dom fresh_iff fset_inter_empty_iff)
      note MM = ty_map_prefix[OF M(1) JP FP] init_map_prefix[OF M(2) JQ FQ]
      have C: "has_effs (open_rec_vars open_rec_trm 0 (x#ys) t) (def_eff x ds)"
        using commit_con_intro N A(3) by blast
      have IH:
        "\<forall>H' D' W'. ty_map r (?P@G) H' \<longrightarrow>
           init_map r (?Q@d) (fset_of_list ys |\<union>| {|x|}) D' W' \<longrightarrow>
           well_init H' D' W' (ren_trm r (open_rec_vars open_rec_trm 0 (x#ys) t)) i"
        using commit_con_intro.hyps(3)[rule_format, OF N A(3)]
        by (simp only: ctor_ctx_def append.simps) blast
      have W: "well_init (ren_ctx r ?P @ H) (?Q @ D) (env_dom ?Q)
          (ren_trm r (open_rec_vars open_rec_trm 0 (x # ys) t)) i"
        using IH[rule_format, OF MM(1) MM(2)[unfolded Q]] unfolding Q .
      show ?thesis using has_effs_rename[OF C R] W A(1,2) Q by (simp add: ren_ctor_ctx)
    qed
    show "well_committed_lit H D (ren_lit r (lit_con Ts is0 T ds t))"
      unfolding ren_lit.simps
      by (rule init_intros(11)[where L="?L" and i=i])
         (use B N0 in \<open>simp_all add: ctor_ctx_def\<close>)
  qed
next
  case (commit_new G d x Ts is0 T avs)
  show ?case
  proof (intro allI impI)
    fix H D assume M: "ty_map r G H" "init_map r d {||} D {||}"
    have A: "well_committed H D (trm_var (avar_f (r x)))"
      using commit_new M by simp
    have B: "ty_trm H (trm_var (avar_f (r x))) (typ_con (ren_typs r Ts) is0 (ren_typ r T))"
      using ty_rename(1)[OF R M(1) commit_new.hyps(3)] by simp
    have C: "well_committed_avars H D (map (ren_avar r) avs)"
      using commit_new M by blast
    from init_intros(3)[OF A B commit_new.hyps(4) C]
    show "well_committed H D (ren_trm r (trm_new (avar_f x) avs))" by simp
  qed
next
  case (init_new_free G d x Ts is0 T V avs)
  show ?case
  proof (intro allI impI)
    fix H D W assume M: "ty_map r G H" "init_map r d V D W"
    have A: "well_committed H D (trm_var (avar_f (r x)))"
      using init_new_free M(1) init_map_empty[OF M(2)] by simp
    have B: "ty_trm H (trm_var (avar_f (r x))) (typ_con (ren_typs r Ts) is0 (ren_typ r T))"
      using ty_rename(1)[OF R M(1) init_new_free.hyps(3)] by simp
    have C: "well_inits H D W (map (ren_avar r) avs) is0"
      using init_new_free M by blast
    from init_intros(14)[OF A B C]
    show "well_init H D W (ren_trm r (trm_new (avar_f x) avs)) free" by simp
  qed
next
  case init_commit
  then show ?case by (blast intro: init_intros(13) init_map_empty)
next
  case (init_fld_asn_ac G d V x i y a)
  then show ?case by (auto intro!: init_intros(15)[where i=i])
qed (auto intro: init_intros init_map_var init_map_commit)

lemma init_rename_commit:
  assumes R: "fixes_outside r K" and M: "ty_map r G H"
    "init_map r d {||} D {||}" "well_committed G d t"
  shows "well_committed H D (ren_trm r t)"
  using init_rename_aux[OF R, THEN conjunct1] M by blast

lemma init_rename_lit:
  assumes R: "fixes_outside r K" and M: "ty_map r G H"
    "init_map r d {||} D {||}" "well_committed_lit G d l"
  shows "well_committed_lit H D (ren_lit r l)"
  using init_rename_aux[OF R, THEN conjunct2, THEN conjunct2, THEN conjunct1] M by blast

lemma init_rename_term:
  assumes R: "fixes_outside r K" and M: "ty_map r G H"
    "init_map r d V D W" "well_init G d V t i"
  shows "well_init H D W (ren_trm r t) i"
  using init_rename_aux[OF R, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] M by blast

lemmas init_rename = init_rename_commit init_rename_lit init_rename_term

fun fv_trm and fv_lit where
  "fv_trm (trm_var v) = fv_avar v"
| "fv_trm (trm_sel v a) = fv_avar v"
| "fv_trm (trm_app v w) = fv_avar v |\<union>| fv_avar w"
| "fv_trm (trm_let T t u) = fv_typ T |\<union>| fv_trm t |\<union>| fv_trm u"
| "fv_trm (trm_lit T l t) = fv_typ T |\<union>| fv_lit l |\<union>| fv_trm t"
| "fv_trm (trm_asn v a w) = fv_avar v |\<union>| fv_avar w"
| "fv_trm (trm_new v vs) = fv_avar v |\<union>| fv_list fv_avar vs"
| "fv_lit (lit_fun T t) = fv_typ T |\<union>| fv_trm t"
| "fv_lit (lit_con Ts is0 T ds t) =
    fv_typs Ts |\<union>| fv_typ T |\<union>| fv_list fv_def ds |\<union>| fv_trm t"

lemma fv_list_iff [simp]:
  "x |\<in>| fv_list f xs \<longleftrightarrow> (\<exists>y\<in>set xs. x |\<in>| f y)"
  by (induction xs) (auto simp: fv_list_def)

definition fixes_on where
  "fixes_on r V \<longleftrightarrow> (\<forall>x. x |\<in>| V \<longrightarrow> r x = x)"

lemma fixes_on_simps [simp]:
  "fixes_on r (A |\<union>| B) = (fixes_on r A \<and> fixes_on r B)"
  "fixes_on r {||}"
  "fixes_on r (fv_list f xs) = (\<forall>y\<in>set xs. fixes_on r (f y))"
  "fixes_on id A"
  unfolding fixes_on_def by auto

lemma ren_same_avar:
  "fixes_on r (fv_avar v) \<Longrightarrow> ren_avar r v = v"
  by (cases v) (auto simp: fixes_on_def)

lemma ren_same_typ_aux:
  "(fixes_on r (fv_typ T) \<longrightarrow> ren_typ r T = T) \<and>
    (fixes_on r (fv_typs Ts) \<longrightarrow> ren_typs r Ts = Ts) \<and>
    (fixes_on r (fv_dec D) \<longrightarrow> ren_dec r D = D)"
  by (rule itype_typs_dec.induct) (auto intro: ren_same_avar)

lemma ren_same_typ:
  "fixes_on r (fv_typ T) \<Longrightarrow> ren_typ r T = T"
  "fixes_on r (fv_typs Ts) \<Longrightarrow> ren_typs r Ts = Ts"
  "fixes_on r (fv_dec D) \<Longrightarrow> ren_dec r D = D"
  using ren_same_typ_aux by blast+

lemma ren_same_def:
  "fixes_on r (fv_def d0) \<Longrightarrow> ren_def r d0 = d0"
  by (cases d0) (auto intro: ren_same_typ)

lemma ren_same_trm_aux:
  "(fixes_on r (fv_trm t) \<longrightarrow> ren_trm r t = t) \<and>
    (fixes_on r (fv_lit l) \<longrightarrow> ren_lit r l = l)"
  by (rule trm_lit.induct) (auto intro: ren_same_typ ren_same_def ren_same_avar map_idI)

lemma ren_same_trm:
  "fixes_on r (fv_trm t) \<Longrightarrow> ren_trm r t = t"
  "fixes_on r (fv_lit l) \<Longrightarrow> ren_lit r l = l"
  using ren_same_trm_aux by blast+

lemma ren_id [simp]:
  "ren_typ id T = T" "ren_typs id Ts = Ts" "ren_trm id t = t" "ren_lit id l = l"
  by (simp_all add: ren_same_typ ren_same_trm)

lemma fixes_outside_id [simp]: "fixes_outside id K"
  by (simp add: fixes_outside_def)

lemma ty_map_id:
  "env_le G H \<Longrightarrow> ty_map id G H"
  by (auto simp: env_le_def ty_map_def intro: ty_intros(1))

lemma init_map_id:
  "env_le d D \<Longrightarrow> V |\<subseteq>| W \<Longrightarrow> init_map id d V D W"
  by (auto simp: env_le_def init_map_def fsubset_iff intro: init_var_intro)

lemma init_weak:
  "env_le G H \<Longrightarrow> init_map id d V D W \<Longrightarrow> well_init G d V t i \<Longrightarrow> well_init H D W t i"
  "env_le G H \<Longrightarrow> init_map id d {||} D {||} \<Longrightarrow> well_committed_lit G d l \<Longrightarrow> well_committed_lit H D l"
  using init_rename(3,2)[OF fixes_outside_id ty_map_id] by auto

definition ctxt_fv where
  "ctxt_fv G = fv_list fv_typ (map snd G)"

lemma ctxt_fv_lookup:
  "fixes_on r (ctxt_fv G) \<Longrightarrow> binds x T G \<Longrightarrow> fixes_on r (fv_typ T)"
  by (fastforce simp: ctxt_fv_def dest: map_of_SomeD)

definition names_subst where
  "names_subst xs ys x = (case map_of (zip xs ys) x of None \<Rightarrow> x | Some y \<Rightarrow> y)"

lemma names_subst_fixes:
  "x \<notin> set xs \<Longrightarrow> names_subst xs ys x = x"
  unfolding names_subst_def by (induction xs ys rule: list_induct2') auto

lemma names_subst_outside:
  "fixes_outside (names_subst xs ys) (fset_of_list xs)"
  unfolding fixes_outside_def by (simp add: names_subst_fixes)

lemma names_subst_on:
  "fset_of_list xs |\<inter>| V = {||} \<Longrightarrow> fixes_on (names_subst xs ys) V"
  unfolding fset_inter_empty_iff fixes_on_def by (auto intro: names_subst_fixes)

lemma names_subst_single [simp]:
  "names_subst [z] [a] x = (if x=z then a else x)"
  by (simp add: names_subst_def)

lemma single_fixes:
  "z |\<notin>| V \<Longrightarrow> fixes_on (names_subst [z] [a]) V"
  by (auto simp: fixes_on_def)

lemma ty_single_mapping:
  assumes E: "env_le G H" and V: "ty_trm H (trm_var (avar_f a)) S"
    and Z: "z |\<notin>| ctxt_fv G |\<union>| fv_typ S"
  shows "ty_map (names_subst [z] [a]) ((z,S)#G) H"
proof -
  have C: "ren_typ (names_subst [z] [a]) S = S"
    using Z by (intro ren_same_typ single_fixes) simp
  have D: "ren_typ (names_subst [z] [a]) T = T" if "binds x T G" for x T
    using Z that by (intro ren_same_typ ctxt_fv_lookup single_fixes) auto
  show ?thesis using E V C D
    by (auto simp: ty_map_def env_le_def split: if_splits intro: ty_intros(1))
qed

lemma ty_open_fixed:
  assumes B: "\<forall>z. z |\<notin>| L \<longrightarrow> ty_trm ((z,S)#G) (open_rec_trm 0 z t) T"
    and E: "env_le G H" and V: "ty_trm H (trm_var (avar_f a)) S"
  shows "ty_trm H (open_rec_trm 0 a t) T"
proof -
  obtain z where Z: "z |\<notin>| L |\<union>| ctxt_fv G |\<union>| fv_typ S |\<union>| fv_trm t |\<union>| fv_typ T"
    using fresh_nat by blast
  let ?r = "names_subst [z] [a]"
  have M: "ty_map ?r ((z,S)#G) H" using Z by (intro ty_single_mapping[OF E V]) simp
  have "ty_trm ((z,S)#G) (open_rec_trm 0 z t) T" using B Z by simp
  from ty_rename(1)[OF names_subst_outside M this] Z show ?thesis
    by (simp add: ren_same_trm ren_same_typ single_fixes)
qed

lemma ty_open_dependent:
  assumes B: "\<forall>z. z |\<notin>| L \<longrightarrow> ty_trm ((z,S)#G) (open_rec_trm 0 z t) (open_rec_typ 0 z T)"
    and V: "ty_trm G (trm_var (avar_f a)) S"
  shows "ty_trm G (open_rec_trm 0 a t) (open_rec_typ 0 a T)"
proof -
  obtain z where Z: "z |\<notin>| L |\<union>| ctxt_fv G |\<union>| fv_typ S |\<union>| fv_trm t |\<union>| fv_typ T"
    using fresh_nat by blast
  let ?r = "names_subst [z] [a]"
  have M: "ty_map ?r ((z,S)#G) G" using Z by (intro ty_single_mapping[OF env_le_refl V]) simp
  have "ty_trm ((z,S)#G) (open_rec_trm 0 z t) (open_rec_typ 0 z T)" using B Z by simp
  from ty_rename(1)[OF names_subst_outside M this] Z show ?thesis
    by (simp add: ren_same_trm ren_same_typ single_fixes)
qed

lemma sub_open_dependent:
  assumes B: "\<forall>z. z |\<notin>| L \<longrightarrow> subtyp ((z,S)#G) (open_rec_typ 0 z T) (open_rec_typ 0 z U)"
    and V: "ty_trm G (trm_var (avar_f a)) S"
  shows "subtyp G (open_rec_typ 0 a T) (open_rec_typ 0 a U)"
proof -
  obtain z where Z: "z |\<notin>| L |\<union>| ctxt_fv G |\<union>| fv_typ S |\<union>| fv_typ T |\<union>| fv_typ U"
    using fresh_nat by blast
  let ?r = "names_subst [z] [a]"
  have M: "ty_map ?r ((z,S)#G) G" using Z by (intro ty_single_mapping[OF env_le_refl V]) simp
  have "subtyp ((z,S)#G) (open_rec_typ 0 z T) (open_rec_typ 0 z U)" using B Z by simp
  from ty_rename(3)[OF names_subst_outside M this] Z show ?thesis
    by (simp add: ren_same_typ single_fixes)
qed

lemma init_open_fixed:
  assumes B: "\<forall>z. z |\<notin>| L \<longrightarrow> well_init ((z,S)#G) ((z,i)#d) (V' z) (open_rec_trm 0 z t) j"
    and E: "env_le G H" and T: "ty_trm H (trm_var (avar_f a)) S"
    and D: "init_map id d V D W" and J: "init_var D W a i"
    and Z: "\<And>z. V' z = V \<or> V' z = V |\<union>| {|z|}"
  shows "well_init H D W (open_rec_trm 0 a t) j"
proof -
  obtain z where F: "z |\<notin>| L |\<union>| ctxt_fv G |\<union>| fv_typ S |\<union>| fv_trm t"
    using fresh_nat by blast
  let ?r = "names_subst [z] [a]"
  have M: "ty_map ?r ((z,S)#G) H" using F E T by (intro ty_single_mapping) simp_all
  have I: "init_map ?r ((z,i)#d) (V' z) D W" using D J Z[of z]
    by (auto simp: init_map_def split: if_splits)
  have "well_init ((z,S)#G) ((z,i)#d) (V' z) (open_rec_trm 0 z t) j" using B F by simp
  from init_rename(3)[OF names_subst_outside M I this] F show ?thesis
    by (simp add: ren_same_trm single_fixes)
qed

lemma eff_open_fixed:
  assumes B: "\<forall>z. z |\<notin>| L \<longrightarrow> eff_trm (open_rec_trm 0 z t) e"
  shows "eff_trm (open_rec_trm 0 a t) e"
proof -
  obtain z where Z: "z |\<notin>| L |\<union>| fv_trm t |\<union>| fset_of_list (map fst e)"
    using fresh_nat by blast
  let ?r = "names_subst [z] [a]"
  have P: "eff_trm (open_rec_trm 0 z t) e" using B Z by simp
  have E: "ren_eff ?r e = e"
    unfolding ren_eff_def
  proof (rule map_idI)
    fix p assume "p \<in> set e"
    with Z have "fst p \<noteq> z" by (auto simp: image_iff)
    then show "(case p of (x,a) \<Rightarrow> (?r x,a)) = p" by (cases p) auto
  qed
  from eff_rename[OF P names_subst_outside[of "[z]" "[a]"]] Z show ?thesis
    by (simp add: E ren_same_trm single_fixes)
qed

section \<open>Reduction and configuration invariants\<close>

inductive direct_type :: "ctx \<Rightarrow> trm \<Rightarrow> itype \<Rightarrow> bool" for G where
  dt_app: "ty_trm G (trm_var (avar_f f)) (typ_all S T) \<Longrightarrow>
    ty_trm G (trm_var (avar_f a)) S \<Longrightarrow> direct_type G (trm_app (avar_f f) (avar_f a)) (open_rec_typ 0 a T)"
| dt_new: "ty_trm G (trm_var (avar_f x)) (typ_con Ts is0 T) \<Longrightarrow>
    ty_avars G avs Ts \<Longrightarrow> vars_of_avars ys avs \<Longrightarrow>
    direct_type G (trm_new (avar_f x) avs) (typ_bnd (open_rec_vars open_rec_typ 1 ys T))"
| dt_sel: "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T)) \<Longrightarrow>
    direct_type G (trm_sel (avar_f x) a) T"
| dt_asn: "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T)) \<Longrightarrow>
    ty_trm G (trm_var (avar_f y)) S \<Longrightarrow>
    direct_type G (trm_asn (avar_f x) a (avar_f y)) T"
| dt_let: "ty_trm G t S \<Longrightarrow> (\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x u) T)
    \<Longrightarrow> direct_type G (trm_let S t u) T"
| dt_lit: "ty_lit G l S \<Longrightarrow> (\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x t) T)
    \<Longrightarrow> direct_type G (trm_lit S l t) T"

lemma direct_type_aux:
  "(ty_trm G t T \<longrightarrow> ((\<exists>x. t = trm_var (avar_f x)) \<or> (\<exists>S. direct_type G t S \<and> subtyp G S T))) \<and>
   (ty_lit H l U \<longrightarrow> True) \<and> (subtyp I S V \<longrightarrow> True) \<and> (ty_avars J vs Ts \<longrightarrow> True)"
proof (induct rule: ty_trm_ty_lit_subtyp_ty_avars.induct)
  case ty_sub
  then show ?case by (blast intro: ty_intros(17))
next
  case ty_new
  then show ?case by (blast intro: direct_type.dt_new ty_intros(16))
next
  case (ty_let G t T L u U)
  have "direct_type G (trm_let T t u) U"
    using ty_let by (intro direct_type.dt_let[where L=L]) auto
  then show ?case by (blast intro: ty_intros(16))
next
  case (ty_llit G l T L u U)
  have "direct_type G (trm_lit T l u) U"
    using ty_llit by (intro direct_type.dt_lit[where L=L]) auto
  then show ?case by (blast intro: ty_intros(16))
qed (blast intro: direct_type.intros ty_intros(16))+

lemma direct_type_exists:
  "ty_trm G t T \<Longrightarrow> (\<And>x. t \<noteq> trm_var (avar_f x)) \<Longrightarrow>
    \<exists>S. direct_type G t S \<and> subtyp G S T"
  using direct_type_aux[THEN conjunct1] by blast

inductive_cases direct_sel: "direct_type G (trm_sel v a) T"
inductive_cases direct_asn: "direct_type G (trm_asn v a w) T"
inductive_cases direct_app: "direct_type G (trm_app v w) T"
inductive_cases direct_new: "direct_type G (trm_new v vs) T"
inductive_cases direct_let: "direct_type G (trm_let S t u) T"
inductive_cases direct_lit: "direct_type G (trm_lit S l t) T"

lemma subtyp_cofinite_weak:
  "subtyp G S T \<Longrightarrow> \<forall>x. x |\<notin>| env_dom G \<longrightarrow> subtyp ((x,U)#G) S T"
  by (intro allI impI, rule ty_weak(3), assumption, rule env_le_fresh, assumption)

lemma ty_let_decomp:
  assumes "ty_trm G (trm_let S t u) T"
  shows "ty_trm G t S \<and> (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x u) T)"
proof -
  from direct_type_exists[OF assms] obtain T0 where D: "direct_type G (trm_let S t u) T0" "subtyp G T0 T"
    by (auto elim: exE)
  from D(1) obtain L where A: "ty_trm G t S"
    "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x u) T0" by (cases rule: direct_let) auto
  show ?thesis using A subtyp_cofinite_weak[OF D(2), of S]
    by (intro conjI exI[of _ "L |\<union>| env_dom G"])
       (auto intro: ty_intros(11))
qed

lemma ty_lit_decomp:
  assumes "ty_trm G (trm_lit S l t) T"
  shows "ty_lit G l S \<and> (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x t) T)"
proof -
  from direct_type_exists[OF assms] obtain T0 where D: "direct_type G (trm_lit S l t) T0" "subtyp G T0 T"
    by (auto elim: exE)
  from D(1) obtain L where A: "ty_lit G l S"
    "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x t) T0" by (cases rule: direct_lit) auto
  show ?thesis using A subtyp_cofinite_weak[OF D(2), of S]
    by (intro conjI exI[of _ "L |\<union>| env_dom G"])
       (auto intro: ty_intros(11))
qed

lemma heap_field_typed:
  assumes "inert G" "heap_correspond G h"
    "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))"
  shows "\<exists>U ds F hd0. binds x (item_obj U ds) h \<and> binds x (typ_bnd U) G \<and>
    ty_defs heap_def_label ty_heap_def G ds (open_rec_typ 0 x U) \<and>
    record_lookup (open_rec_typ 0 x U) (label_trm a) = Some (dec_trm a F F) \<and>
    get_labeld_list heap_def_label (label_trm a) ds = Some hd0 \<and>
    ty_heap_def G hd0 (dec_trm a F F) \<and> subtyp G S F \<and> subtyp G F T"
proof -
  from variable_field[OF assms(1,3)] obtain U F where
    U: "binds x (typ_bnd U) G" "record_lookup (open_rec_typ 0 x U) (label_trm a) = Some (dec_trm a F F)"
    "subtyp G S F" "subtyp G F T" by blast
  from heap_correspond_item[OF assms(2) U(1)] U(1) obtain ds where
    H: "binds x (item_obj U ds) h" "ty_defs heap_def_label ty_heap_def G ds (open_rec_typ 0 x U)"
    by (cases rule: item_ty_inv) (auto elim: ty_lit.cases)
  from H U heap_defs_lookup[OF H(2) U(2)] show ?thesis by blast
qed

inductive_cases eff_sel_inv: "eff_trm (trm_sel v a) es"
inductive_cases eff_app_inv: "eff_trm (trm_app v w) es"
inductive_cases eff_var_inv: "eff_trm (trm_var v) es"
inductive_cases eff_new_inv: "eff_trm (trm_new v vs) es"
inductive_cases eff_asn_inv: "eff_trm (trm_asn v a w) es"
inductive_cases eff_let_inv: "eff_trm (trm_let S t u) es"
inductive_cases eff_lit_inv: "eff_trm (trm_lit S l u) es"
inductive_cases init_let_inv: "well_init G d V (trm_let S t u) i"
inductive_cases commit_let_inv: "well_committed G d (trm_let S t u)"
inductive_cases init_lit_inv: "well_init G d V (trm_lit S l u) i"
inductive_cases commit_lit_inv: "well_committed G d (trm_lit S l u)"
inductive_cases init_app_inv: "well_init G d V (trm_app v w) i"
inductive_cases commit_app_inv: "well_committed G d (trm_app v w)"
inductive_cases init_asn_inv: "well_init G d V (trm_asn v a w) i"
inductive_cases commit_asn_inv: "well_committed G d (trm_asn v a w)"
inductive_cases init_new_inv: "well_init G d V (trm_new v vs) i"
inductive_cases commit_new_inv: "well_committed G d (trm_new v vs)"
inductive_cases stack_let_inv: "ty_stack G d ees (frame_let t # fs) T i es U"
inductive_cases stack_ret_inv: "ty_stack G d ees (frame_ret x # fs) T i es U"
inductive_cases config_inv: "ty_config G d ees es (cfg t fs h) U"
inductive_cases free_heaps_cons_inv: "free_sub_heaps G d h (ee#ees)"
inductive_cases eff_corr_cons_inv: "eff_ctx_corr (ee#ees) (e#es)"
inductive_cases committed_lit_inv: "committed_heap_item G d (item_lit l)"
inductive_cases committed_defs_cons_inv: "committed_heap_defs d (D # ds)"

lemmas init_rules = well_committed_well_committed_avars_well_committed_lit_well_init_well_inits.intros[simplified append.simps]

lemma preserve_sel:
  assumes C: "ty_config G d ees es (cfg (trm_sel (avar_f x) a) fs h) U"
    and H: "binds x (item_obj R ds) h" "labels_has heap_def_label ds (heap_def_trm a (Some y))"
  shows "ty_config G d ees es (cfg (trm_var (avar_f y)) fs h) U"
proof -
  from C obtain ee ee0 e e0 es0 T i where
    S: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) fs T i (e # es0) U"
       "ty_trm G (trm_sel (avar_f x) a) T" "eff_trm (trm_sel (avar_f x) a) e0"
       "well_init G d (env_dom ee) (trm_sel (avar_f x) a) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" "ees = ee # ee0" "es = (e0 @ e) # es0"
    by (cases rule: config_inv) blast
  from S(7) have E: "e0 = []" by (cases rule: eff_sel_inv) simp
  from S(8) have I: "i = committed" "binds x committed d"
    by (auto elim!: init_sel_inv commit_sel_inv commit_var_inv)
  from direct_type_exists[OF S(6)] obtain W where D:
    "direct_type G (trm_sel (avar_f x) a) W" "subtyp G W T" by auto
  from D(1) obtain V where B: "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a V W))"
    by (cases rule: direct_sel) auto
  obtain F where F: "ty_heap_def G (heap_def_trm a (Some y)) (dec_trm a F F)" "subtyp G F W"
    using heap_field_typed[OF S(1,3) B] H by auto
  from F D(2) have Y: "ty_trm G (trm_var (avar_f y)) T"
    by (auto elim!: ty_heap_def.cases intro: ty_intros(11))
  have "committed_heap_defs d ds"
    using free_sub_heaps_committed[OF S(4)] H I unfolding well_committed_heap_def
    by (blast elim: committed_obj_inv)
  from committed_defs_lookup[OF this] H(2) have "binds y committed d"
    by (auto elim!: committed_heap_def.cases)
  then have J: "well_init G d (env_dom ee) (trm_var (avar_f y)) i"
    using I(1) by (auto intro: init_rules)
  have "ty_config G (d) (ee#ee0) (([]@e)#es0) (cfg (trm_var (avar_f y)) fs h) U"
    by (rule ty_config.ty_config_c[OF S(1-5) Y eff_trm.eff_ignore J])
       (use E S(9) in simp)
  with E S(10,11) show ?thesis by simp
qed

lemma init_let_decomp:
  "well_init G d V (trm_let S t u) j \<Longrightarrow>
   \<exists>i L. well_init G d V t i \<and> (\<forall>x. x |\<notin>| L \<longrightarrow>
     well_init ((x,S)#G) ((x,i)#d) (V |\<union>| {|x|}) (open_rec_trm 0 x u) j)"
  by (auto elim!: init_let_inv commit_let_inv intro: init_rules(13))

lemma eff_let_decomp:
  "eff_trm (trm_let S t u) es \<Longrightarrow>
   \<exists>es1 es2 L. es = es1 @ es2 \<and> eff_trm t es1 \<and>
      (\<forall>x. x |\<notin>| L \<longrightarrow> eff_trm (open_rec_trm 0 x u) es2)"
  by (cases rule: eff_let_inv) (auto intro: eff_trm.eff_ignore exI[of _ "[]"])

lemma preserve_let_sta:
  assumes "ty_config G d ees es (cfg (trm_let S t u) fs h) U"
  shows "ty_config G d ees es (cfg t (frame_let u # fs) h) U"
proof -
  from assms obtain ee ee0 i e es0 T e0 where
    A: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
    "ty_stack G d (ee # ee0) fs T i (e # es0) U"
    "ty_trm G (trm_let S t u) T" "eff_trm (trm_let S t u) e0"
    "well_init G d (env_dom ee) (trm_let S t u) i" "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)"
    "ees = ee # ee0" "es = (e0 @ e) # es0" by (cases rule: config_inv) blast
  from ty_let_decomp[OF A(6)] obtain L0 where T:
    "ty_trm G t S" "\<forall>x. x |\<notin>| L0 \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x u) T" by blast
  from init_let_decomp[OF A(8)] obtain j L1 where J:
    "well_init G d (env_dom ee) t j" "\<forall>x. x |\<notin>| L1 \<longrightarrow>
      well_init ((x,S)#G) ((x,j)#d) (env_dom ee |\<union>| {|x|}) (open_rec_trm 0 x u) i" by blast
  from eff_let_decomp[OF A(7)] obtain e1 e2 L2 where E:
    "e0 = e1 @ e2" "eff_trm t e1" "\<forall>x. x |\<notin>| L2 \<longrightarrow> eff_trm (open_rec_trm 0 x u) e2" by blast
  have K: "ty_stack G d (ee # ee0) (frame_let u # fs) S j ((e2 @ e) # es0) U"
    using A(5) T(2) J(2) E(3)
    by (intro ty_stack.ty_stack_let[where L="L0 |\<union>| L1 |\<union>| L2"]) auto
  from ty_config.ty_config_c[OF A(1-4) K T(1) E(2) J(1)] A(9-11) E(1)
  show ?thesis by simp
qed

lemma list_all2_cons_exists:
  "list_all2 P (x#xs) ys \<Longrightarrow> \<exists>y ys0. ys = y#ys0 \<and> P x y \<and> list_all2 P xs ys0"
  by (cases ys) auto

lemma stack_map:
  assumes A: "ty_stack G d ees fs S i es U"
    and B: "list_all2 (\<lambda>ee EE. init_map id d (env_dom ee) D (env_dom EE)) ees EES"
    and E: "env_le G H"
  shows "ty_stack H D EES fs S i es U"
  using A B E
proof (induction arbitrary: EES rule: ty_stack.induct)
  case (ty_stack_nil G T U d ee i)
  then obtain EE where "EES = [EE]" by (cases EES) auto
  with ty_weak(3)[OF ty_stack_nil.hyps ty_stack_nil.prems(2)] show ?case
    by (simp add: ty_stack.ty_stack_nil)
next
  case (ty_stack_let G d ee ees fs T i' e es U L S t i e')
  obtain EE EES' where F: "EES = EE # EES'" "init_map id d (env_dom ee) D (env_dom EE)"
    using list_all2_cons_exists[OF ty_stack_let.prems(1)] by blast
  have K: "ty_stack H D (EE # EES') fs T i' (e # es) U"
    using ty_stack_let.IH ty_stack_let.prems F(1) by blast
  let ?L = "L |\<union>| env_dom D"
  have T: "\<forall>x. x |\<notin>| ?L \<longrightarrow> ty_trm ((x,S)#H) (open_rec_trm 0 x t) T"
    using ty_stack_let.hyps(2) by (auto intro: ty_weak(1)[OF _ env_le_cons[OF ty_stack_let.prems(2)]])
  have IZ: "well_init ((x,S)#H) ((x,i)#D) (env_dom EE |\<union>| {|x|}) (open_rec_trm 0 x t) i'"
    if X: "x |\<notin>| ?L" for x
  proof -
    have M: "init_map id ((x,i)#d) (env_dom ee |\<union>| {|x|}) ((x,i)#D) (env_dom EE |\<union>| {|x|})"
      using X by (intro init_map_cons[OF F(2)]) auto
    have "well_init ((x,S)#G) ((x,i)#d) (env_dom ee |\<union>| {|x|}) (open_rec_trm 0 x t) i'"
      using ty_stack_let.hyps(3) X by simp
    from init_weak(1)[OF env_le_cons[OF ty_stack_let.prems(2)] M this] show ?thesis .
  qed
  have I: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
    well_init ((x,S)#H) ((x,i)#D) (env_dom EE |\<union>| {|x|}) (open_rec_trm 0 x t) i'" using IZ by blast
  have B: "\<forall>x. x |\<notin>| ?L \<longrightarrow> eff_trm (open_rec_trm 0 x t) e'"
    using ty_stack_let.hyps(4) by simp
  from ty_stack.ty_stack_let[OF K, where L="?L" and S=S and i=i and t=t] T I B F(1)
  show ?case by simp
next
  case (ty_stack_ret_free G d ee ees fs T effs effss U x S i)
  obtain EE EE' where F: "EES = EE # EE'" "init_map id d (env_dom ee) D (env_dom EE)"
    using list_all2_cons_exists[OF ty_stack_ret_free.prems(1)] by blast
  have K: "ty_stack H D (EE # EE') fs T free (effs # effss) U"
    using ty_stack_ret_free.IH ty_stack_ret_free.prems F(1) by blast
  from ty_stack.ty_stack_ret_free[OF K ty_weak(1)[OF ty_stack_ret_free.hyps(2) ty_stack_ret_free.prems(2)]
      init_weak(1)[OF ty_stack_ret_free.prems(2) F(2) ty_stack_ret_free.hyps(3)]] F(1)
  show ?case by simp
next
  case (ty_stack_ret_committed G d ees fs T effss U x ee S i)
  obtain EE EE' where F: "EES = EE # EE'" "init_map id d (env_dom ee) D (env_dom EE)"
    "list_all2 (\<lambda>ee EE. init_map id d (env_dom ee) D (env_dom EE)) ees EE'"
    using list_all2_cons_exists[OF ty_stack_ret_committed.prems(1)] by blast
  from ty_stack.ty_stack_ret_committed[OF ty_stack_ret_committed.IH[OF F(3) ty_stack_ret_committed.prems(2)] ty_weak(1)[OF ty_stack_ret_committed.hyps(2) ty_stack_ret_committed.prems(2)]
      init_weak(1)[OF ty_stack_ret_committed.prems(2) F(2) ty_stack_ret_committed.hyps(3)]] F(1)
  show ?case by simp
qed

lemma list_all2_same:
  "(\<And>x. x \<in> set xs \<Longrightarrow> P x x) \<Longrightarrow> list_all2 P xs xs"
  by (induction xs) auto

lemma stack_weak:
  assumes "ty_stack G d ees fs S i es U" "env_le G H" "env_le d D"
  shows "ty_stack H D ees fs S i es U"
  by (intro stack_map[OF assms(1) _ assms(2)] list_all2_same init_map_id[OF assms(3)]) simp

lemma stack_scope:
  assumes K: "ty_stack G d (ee#ees) fs S i es U" and M: "env_dom ee |\<subseteq>| env_dom EE"
  shows "ty_stack G d (EE#ees) fs S i es U"
proof -
  have H: "list_all2 (\<lambda>ee EE. init_map id d (env_dom ee) d (env_dom EE)) ees ees"
    by (intro list_all2_same init_map_id) simp_all
  have "list_all2 (\<lambda>ee EE. init_map id d (env_dom ee) d (env_dom EE)) (ee#ees) (EE#ees)"
    using H init_map_id[OF env_le_refl M] by simp
  from stack_map[OF K this env_le_refl] show ?thesis .
qed

lemma heap_ty_defs_weak:
  "ty_defs heap_def_label ty_heap_def G ds T \<Longrightarrow> env_le G H \<Longrightarrow>
    ty_defs heap_def_label ty_heap_def H ds T"
  by (induction rule: ty_defs.induct)
    (auto intro: ty_defs.intros ty_heap_def.intros ty_weak(1) elim!: ty_heap_def.cases)

lemma heap_correspond_extend:
  assumes C: "heap_correspond G h" and X: "x |\<notin>| env_dom h"
    and Y: "ty_item_s ((x,T)#G) ((x,it)#h) x"
  shows "heap_correspond ((x,T)#G) ((x,it)#h)"
proof -
  have D: "env_dom G = env_dom h" using C by (simp add: heap_correspond_def)
  have E: "env_le G ((x,T)#G)" using X D by (simp add: env_le_fresh)
  have "ty_item_s ((x,T)#G) ((x,it)#h) y" if A: "y |\<in>| env_dom G" "y \<noteq> x" for y
  proof -
    have "ty_item_s G h y" using C A(1) unfolding heap_correspond_def by blast
    with A(2) E show ?thesis by (cases rule: item_ty_inv)
      (auto intro: ty_item_s.intros ty_weak(2) heap_ty_defs_weak)
  qed
  with D Y show ?thesis unfolding heap_correspond_def by (fastforce simp: fset_eq_iff)
qed

lemma committed_defs_map:
  "committed_heap_defs d ds \<Longrightarrow> init_map id d {||} D {||} \<Longrightarrow> committed_heap_defs D ds"
  by (induction rule: committed_heap_defs.induct)
     (auto intro: committed_heap_defs.intros committed_heap_def.intros init_map_commit[where r=id, simplified]
       elim!: committed_heap_def.cases)

lemma committed_item_map:
  "committed_heap_item G d it \<Longrightarrow> env_le G H \<Longrightarrow>
    init_map id d {||} D {||} \<Longrightarrow> committed_heap_item H D it"
  by (erule committed_heap_item.cases)
     (auto intro: committed_heap_item.intros init_weak(2) committed_defs_map)

lemma committed_heap_extend:
  assumes C: "well_committed_heap G d h" and X: "x |\<notin>| env_dom h"
    and V: "i = committed \<Longrightarrow> committed_heap_item ((x,S)#G) ((x,i)#d) it"
  shows "well_committed_heap ((x,S)#G) ((x,i)#d) ((x,it)#h)"
proof -
  have D: "env_dom G = env_dom h" "env_dom d = env_dom h" using C by (simp_all add: well_committed_heap_def)
  from X D have E: "env_le G ((x,S)#G)" "env_le d ((x,i)#d)"
    by (simp_all add: env_le_fresh)
  have I: "init_map id d {||} ((x,i)#d) {||}" by (intro init_map_id[OF E(2)]) simp
  have "committed_heap_item ((x,S)#G) ((x,i)#d) it'"
    if A: "binds z committed ((x,i)#d)" "binds z it' ((x,it)#h)" for z it'
  proof (cases "z=x")
    case True
    with A V show ?thesis by simp
  next
    case False
    with A C have "committed_heap_item G d it'" by (simp add: well_committed_heap_def)
    from committed_item_map[OF this E(1) I] show ?thesis .
  qed
  with D show ?thesis by (auto simp: well_committed_heap_def)
qed

lemma effect_dom_heap:
  "free_sub_heap ee h d \<Longrightarrow> env_dom ee |\<subseteq>| env_dom h"
  unfolding free_sub_heap_def fsubset_iff env_dom_iff by blast

lemma effect_doms_heap:
  "free_sub_heaps G d h ees \<Longrightarrow> list_dom_union ees |\<subseteq>| env_dom h"
proof (induction rule: free_sub_heaps.induct)
  case free_sub_heaps_nil
  then show ?case by simp
next
  case (free_sub_heaps_cons ee ees h d G)
  from effect_dom_heap[OF free_sub_heaps_cons.hyps(2)] free_sub_heaps_cons.IH
  show ?case by (auto simp: fsubset_iff)
qed

lemma free_sub_heap_extend:
  assumes F: "free_sub_heap ee h d" and E: "env_le h h'" "env_le d d'"
  shows "free_sub_heap ee h' d'"
proof (unfold free_sub_heap_def, intro allI impI)
  fix x e assume B: "binds x e ee"
  from F B obtain it where A: "\<forall>y a. (y,a) |\<in>| fset_of_list e \<longrightarrow> y=x"
    "binds x it h" "free_heap_item d ee x it" unfolding free_sub_heap_def by blast
  from A(3) obtain ds T where W: "it = item_obj T ds" "free_heap_defs d ee x ds"
    by (cases rule: free_heap_item.cases) auto
  have "free_heap_defs d' ee x ds" using W(2) E(2)
    unfolding free_heap_defs_def env_le_def by blast
  then have "free_heap_item d' ee x it" unfolding W(1) by (rule free_heap_item.free_heap_obj)
  with A E(1) show "(\<forall>y a. (y,a) |\<in>| fset_of_list e \<longrightarrow> y=x) \<and>
     (\<exists>it. binds x it h' \<and> free_heap_item d' ee x it)" by (auto simp: env_le_def)
qed

lemma free_sub_heaps_extend:
  "free_sub_heaps G d h ees \<Longrightarrow> env_le h h' \<Longrightarrow> env_le d d' \<Longrightarrow>
   well_committed_heap H d' h' \<Longrightarrow> free_sub_heaps H d' h' ees"
  by (induction rule: free_sub_heaps.induct) (auto intro: free_sub_heaps.intros free_sub_heap_extend)

lemma arrow_chain:
  assumes A: "(arrow_edge G)\<^sup>*\<^sup>* X Y"
  shows "\<forall>S T. Y = typ_all S T \<longrightarrow> ty_trm G (trm_var (avar_f a)) S \<longrightarrow>
    (\<exists>S0 T0. X = typ_all S0 T0 \<and> ty_trm G (trm_var (avar_f a)) S0 \<and>
      subtyp G (open_rec_typ 0 a T0) (open_rec_typ 0 a T))"
  using A
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (auto intro: ty_intros(16))
next
  case (step Y Z)
  from step.hyps(2) obtain S1 T1 S2 T2 L where F:
    "Y = typ_all S1 T1" "Z = typ_all S2 T2" "subtyp G S2 S1"
    "\<forall>x. x |\<notin>| L \<longrightarrow> subtyp ((x,S2)#G) (open_rec_typ 0 x T1) (open_rec_typ 0 x T2)"
    by (cases rule: arrow_edge.cases) simp
  show ?case
  proof (intro allI impI)
    fix S T assume B: "Z = typ_all S T" "ty_trm G (trm_var (avar_f a)) S"
    with F(2) have B': "ty_trm G (trm_var (avar_f a)) S2" "T=T2" by auto
    have V: "ty_trm G (trm_var (avar_f a)) S1" by (rule ty_intros(11)[OF B'(1) F(3)])
    obtain S0 T0 where E:
      "X = typ_all S0 T0" "ty_trm G (trm_var (avar_f a)) S0"
      "subtyp G (open_rec_typ 0 a T0) (open_rec_typ 0 a T1)"
      using step.IH F(1) V by blast
    from E sub_open_dependent[OF F(4) B'(1)] B'(2)
    show "\<exists>S0 T0. X = typ_all S0 T0 \<and> ty_trm G (trm_var (avar_f a)) S0 \<and>
      subtyp G (open_rec_typ 0 a T0) (open_rec_typ 0 a T)"
      by (blast intro: ty_intros(17))
  qed
qed

inductive_cases commit_fun_inv: "well_committed_lit G d (lit_fun S t)"

lemma literal_body_commit:
  assumes "well_committed_lit G d (lit_fun S t)" "binds a committed d" "ty_trm G (trm_var (avar_f a)) S"
  shows "well_init G d V (open_rec_trm 0 a t) committed"
proof -
  from assms(1) obtain L where "\<forall>z. z |\<notin>| L \<longrightarrow>
     well_committed ((z,S)#G) ((z,committed)#d) (open_rec_trm 0 z t)"
    by (cases rule: commit_fun_inv) simp
  then have B: "\<forall>z. z |\<notin>| L \<longrightarrow>
     well_init ((z,S)#G) ((z,committed)#d) V (open_rec_trm 0 z t) committed"
    by (auto intro: init_intros(13))
  have M: "init_map id d V d V" by (intro init_map_id) auto
  show ?thesis by (rule init_open_fixed[where V'="\<lambda>_. V", OF B env_le_refl assms(3) M
    init_var.init_var_commit[OF assms(2)]]) simp
qed

lemma preserve_app:
  assumes C: "ty_config G d ees es (cfg (trm_app (avar_f f) (avar_f a)) fs h) U"
    and H: "binds f (item_lit (lit_fun R t)) h"
  shows "ty_config G d ees es (cfg (open_rec_trm 0 a t) fs h) U"
proof -
  from C obtain ee ee0 e e0 es0 T i where
    S: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) fs T i (e # es0) U"
       "ty_trm G (trm_app (avar_f f) (avar_f a)) T" "eff_trm (trm_app (avar_f f) (avar_f a)) e0"
       "well_init G d (env_dom ee) (trm_app (avar_f f) (avar_f a)) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" "ees = ee # ee0" "es = (e0 @ e) # es0"
    by (cases rule: config_inv) blast
  from S(7) have E: "e0 = []" by (cases rule: eff_app_inv) simp
  from S(8) have I: "i = committed" "binds f committed d" "binds a committed d"
    by (auto elim!: init_app_inv commit_app_inv commit_var_inv)
  from direct_type_exists[OF S(6)] obtain T0 where DD:
    "direct_type G (trm_app (avar_f f) (avar_f a)) T0" "subtyp G T0 T" by auto
  from DD(1) obtain S0 W where B:
    "ty_trm G (trm_var (avar_f f)) (typ_all S0 W)" "ty_trm G (trm_var (avar_f a)) S0"
    "T0 = open_rec_typ 0 a W" by (cases rule: direct_app) auto
  obtain S1 T1 where N: "binds f (typ_all S1 T1) G"
    "(arrow_edge G)\<^sup>*\<^sup>* (typ_all S1 T1) (typ_all S0 W)"
    using variable_fun[OF S(1) B(1)] by blast
  from heap_correspond_item[OF S(3) N(1)] H N(1) obtain L where
    A: "R = S1" "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,R)#G) (open_rec_trm 0 x t) (open_rec_typ 0 x T1)"
    by (cases rule: item_ty_inv) (auto elim!: lit_all_inv)
  from arrow_chain[OF N(2)] B(2) A(1) have K: "ty_trm G (trm_var (avar_f a)) R"
    "subtyp G (open_rec_typ 0 a T1) (open_rec_typ 0 a W)" by auto
  have T: "ty_trm G (open_rec_trm 0 a t) T"
    using ty_open_dependent[OF A(2) K(1)] K(2) B(3) DD(2)
    by (meson ty_intros(11))
  have L: "well_committed_lit G d (lit_fun R t)"
    using free_sub_heaps_committed[OF S(4)] I(2) H unfolding well_committed_heap_def
    by (blast elim: committed_lit_inv)
  have IZ: "well_init G d (env_dom ee) (open_rec_trm 0 a t) i"
    using literal_body_commit[OF L I(3) K(1)] I(1) by simp
  from ty_config.ty_config_c[OF S(1-5) T eff_trm.eff_ignore IZ] S(9-11) E show ?thesis by simp
qed

lemma preserve_let_var:
  assumes C: "ty_config G d ees es (cfg (trm_var (avar_f a)) (frame_let t # fs) h) U"
  shows "ty_config G d ees es (cfg (open_rec_trm 0 a t) fs h) U"
proof -
  from C obtain ee ee0 e e0 es0 S i where
    A: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) (frame_let t # fs) S i (e # es0) U"
       "ty_trm G (trm_var (avar_f a)) S" "eff_trm (trm_var (avar_f a)) e0"
       "well_init G d (env_dom ee) (trm_var (avar_f a)) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" "ees = ee # ee0" "es = (e0 @ e) # es0"
    by (cases rule: config_inv) blast
  from A(7) have E: "e0 = []" by (cases rule: eff_var_inv) simp
  from A(5) obtain T j b b0 L where K:
    "ty_stack G d (ee # ee0) fs T j (b # es0) U" "e = b0 @ b"
    "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm ((x,S)#G) (open_rec_trm 0 x t) T"
    "\<forall>x. x |\<notin>| L \<longrightarrow> well_init ((x,S)#G) ((x,i)#d) (env_dom ee |\<union>| {|x|}) (open_rec_trm 0 x t) j"
    "\<forall>x. x |\<notin>| L \<longrightarrow> eff_trm (open_rec_trm 0 x t) b0"
    by (cases rule: stack_let_inv) auto
  have M: "init_map id d (env_dom ee) d (env_dom ee)" by (intro init_map_id) auto
  have I: "well_init G d (env_dom ee) (open_rec_trm 0 a t) j"
    by (rule init_open_fixed[where V'="\<lambda>x. env_dom ee |\<union>| {|x|}",
      OF K(4) env_le_refl A(6) M well_init_var_iff[THEN iffD1, OF A(8)]]) simp
  from ty_config.ty_config_c[OF A(1-4) K(1) ty_open_fixed[OF K(3) env_le_refl A(6)] eff_open_fixed[OF K(5)] I]
    A(9-11) E K(2) show ?thesis by simp
qed

section \<open>Heap updates and constructor returns\<close>

lemma labels_hasnt_iff:
  "get_labeld_list lab l ds = None \<longleftrightarrow> l \<notin> set (map lab ds)"
  by (induction ds) auto

lemma update_labels:
  "defs_update ds a y ds' \<Longrightarrow> map heap_def_label ds' = map heap_def_label ds"
  by (induction rule: defs_update.induct) auto

lemma update_label_exists:
  "defs_update ds a y ds' \<Longrightarrow> label_trm a \<in> set (map heap_def_label ds)"
  by (induction rule: defs_update.induct) auto

lemma update_defs_type:
  "defs_update ds a y ds' \<Longrightarrow>
    ty_defs heap_def_label ty_heap_def G ds T \<Longrightarrow>
    record_lookup T (label_trm a) = Some (dec_trm a F F) \<Longrightarrow>
    ty_trm G (trm_var (avar_f y)) F \<Longrightarrow>
    ty_defs heap_def_label ty_heap_def G ds' T"
proof (induction arbitrary: T rule: defs_update.induct)
  case (defs_update_var a old ds y)
  from defs_update_var.prems(1) show ?case
  proof (cases)
    case (ty_defs_one D)
    with defs_update_var.prems show ?thesis
      by (auto elim!: ty_heap_def.cases intro!: ty_defs.ty_defs_one ty_heap_def.ty_heap_def_trm_some)
  next
    case (ty_defs_cons U D)
    with defs_update_var.prems show ?thesis
      by (auto elim!: ty_heap_def.cases intro!: ty_defs.ty_defs_cons ty_heap_def.ty_heap_def_trm_some)
  qed
next
  case (defs_update_push ds a y ds' d0)
  from defs_update_push.prems(1) show ?case
  proof (cases)
    case ty_defs_one
    with defs_update_push.hyps show ?thesis by (auto elim: defs_update.cases)
  next
    case (ty_defs_cons U D)
    then have X: "dec_label D \<noteq> label_trm a"
      using update_label_exists[OF defs_update_push.hyps]
      by (auto simp: labels_hasnt_iff dest: heap_def_label_matches)
    from ty_defs_cons defs_update_push.prems(2) X have E:
      "record_lookup U (label_trm a) = Some (dec_trm a F F)" by simp
    have "ty_defs heap_def_label ty_heap_def G ds' U"
      using defs_update_push.IH[OF _ E defs_update_push.prems(3)] ty_defs_cons by blast
    moreover have "labels_hasnt heap_def_label ds' (heap_def_label d0)"
      using ty_defs_cons update_labels[OF defs_update_push.hyps] by (simp add: labels_hasnt_iff)
    ultimately show ?thesis using ty_defs_cons by (auto intro: ty_defs.ty_defs_cons)
  qed
qed

lemma effect_requires_field:
  "(x,a) \<in> set (heap_defs_effs x ds) \<Longrightarrow> label_trm a \<in> set (map heap_def_label ds)"
  by (induction x ds rule: heap_defs_effs.induct) auto

lemma update_defs_effs:
  assumes "defs_update ds a y ds'" "ty_defs heap_def_label ty_heap_def G ds T"
  shows "set (heap_defs_effs x ds') \<subseteq> set (heap_defs_effs x ds) - {(x,a)}"
  using assms
proof (induction arbitrary: T rule: defs_update.induct)
  case (defs_update_var a old ds y)
  then have "label_trm a \<notin> set (map heap_def_label ds)"
    by (cases rule: ty_defs.cases) (auto simp: labels_hasnt_iff)
  then show ?case
    by (cases old) (auto dest: effect_requires_field)
next
  case (defs_update_push ds a y ds' d0)
  from defs_update_push.prems show ?case
  proof (cases)
    case ty_defs_one
    with defs_update_push.hyps show ?thesis by (auto elim: defs_update.cases)
  next
    case (ty_defs_cons U D)
    then have L: "heap_def_label d0 \<noteq> label_trm a" using update_label_exists[OF defs_update_push.hyps]
      by (auto simp: labels_hasnt_iff)
    from ty_defs_cons defs_update_push.IH have S:
      "set (heap_defs_effs x ds') \<subseteq> set (heap_defs_effs x ds) - {(x,a)}" by blast
    show ?thesis
    proof (cases d0)
      case heap_def_typ
      then show ?thesis using S by simp
    next
      case (heap_def_trm b z)
      with L S show ?thesis by (cases z) auto
    qed
  qed
qed

lemma update_defs_points:
  "defs_update ds a y ds' \<Longrightarrow>
    heap_defs_points_to ds' |\<subseteq>| finsert y (heap_defs_points_to ds)"
proof (induction rule: defs_update.induct)
  case (defs_update_var a old ds y)
  then show ?case by (cases old) (auto simp: fsubset_iff)
next
  case (defs_update_push ds a y ds' d0)
  then show ?case
  proof (cases d0)
    case heap_def_typ
    with defs_update_push show ?thesis by simp
  next
    case (heap_def_trm b z)
    with defs_update_push show ?thesis by (cases z) (auto simp: fsubset_iff)
  qed
qed

lemma update_defs_committed:
  "defs_update ds a y ds' \<Longrightarrow> committed_heap_defs d ds \<Longrightarrow> binds y committed d
   \<Longrightarrow> committed_heap_defs d ds'"
  by (induction rule: defs_update.induct)
     (auto elim!: committed_defs_cons_inv intro: committed_heap_defs.intros committed_heap_def.intros)

lemma heap_update_lookup:
  assumes "heap_update h x a y h'"
  shows "\<exists>T ds ds'. binds x (item_obj T ds) h \<and> binds x (item_obj T ds') h' \<and>
     defs_update ds a y ds' \<and> env_dom h = env_dom h' \<and>
     (\<forall>z. z \<noteq> x \<longrightarrow> map_of h z = map_of h' z)"
proof -
  obtain T ds ds' p q where R:
    "h = p @ [(x,item_obj T ds)] @ q" "h' = p @ [(x,item_obj T ds')] @ q"
    "x |\<notin>| env_dom p" "defs_update ds a y ds'"
    using assms unfolding heap_update_def by blast
  from R env_dom_iff[of x p] have "binds x (item_obj T ds) h" "binds x (item_obj T ds') h'"
    by (simp_all add: map_add_def)
  moreover have "env_dom h = env_dom h'" using R by simp
  moreover have "\<forall>z. z \<noteq> x \<longrightarrow> map_of h z = map_of h' z"
    using R by (auto simp: map_add_def split: option.splits)
  ultimately show ?thesis using R(4) by blast
qed

lemma heap_correspond_update:
  assumes C: "heap_correspond G h" and D: "env_dom h' = env_dom h"
    and X: "ty_item_s G h' x"
    and B: "\<And>z. z \<noteq> x \<Longrightarrow> map_of h z = map_of h' z"
  shows "heap_correspond G h'"
proof -
  have "ty_item_s G h' z" if "z |\<in>| env_dom G" for z
  proof (cases "z=x")
    case True
    with X show ?thesis by simp
  next
    case False
    from C that have "ty_item_s G h z" unfolding heap_correspond_def by blast
    then have "(\<exists>T l. binds z T G \<and> binds z (item_lit l) h \<and> ty_lit G l T) \<or>
      (\<exists>U ds. binds z (typ_bnd U) G \<and> binds z (item_obj U ds) h \<and>
        ty_defs heap_def_label ty_heap_def G ds (open_rec_typ 0 z U))"
      by (cases rule: item_ty_inv) blast+
    then show ?thesis
    proof (elim disjE exE conjE)
      fix T l assume A: "binds z T G" "binds z (item_lit l) h" "ty_lit G l T"
      have "binds z (item_lit l) h'" using A(2) B[OF False] by simp
      from ty_item_s.ty_item_lit_s[OF A(1) this A(3)] show ?thesis .
    next
      fix U ds assume A: "binds z (typ_bnd U) G" "binds z (item_obj U ds) h"
        "ty_defs heap_def_label ty_heap_def G ds (open_rec_typ 0 z U)"
      have "binds z (item_obj U ds) h'" using A(2) B[OF False] by simp
      from ty_item_s.ty_item_obj_s[OF A(1) this A(3)] show ?thesis .
    qed
  qed
  with C D show ?thesis unfolding heap_correspond_def by blast
qed

lemma committed_heap_update:
  assumes C: "well_committed_heap G d h" and D: "env_dom h' = env_dom h"
    and H: "binds x (item_obj U ds) h" "binds x (item_obj U ds') h'"
    and R: "defs_update ds a y ds'"
    and B: "\<And>z. z \<noteq> x \<Longrightarrow> map_of h z = map_of h' z"
    and Y: "binds x committed d \<Longrightarrow> binds y committed d"
  shows "well_committed_heap G d h'"
proof -
  have "committed_heap_item G d it" if A: "binds z committed d" "binds z it h'" for z it
  proof (cases "z = x")
    case True
    with C H(1) A(1) have "committed_heap_defs d ds"
      by (auto simp: well_committed_heap_def elim!: committed_obj_inv)
    from update_defs_committed[OF R this] Y A True H(2) show ?thesis
      by (auto intro: committed_heap_item.committed_heap_obj)
  next
    case False
    with B C A show ?thesis by (auto simp: well_committed_heap_def)
  qed
  with C D show ?thesis by (auto simp: well_committed_heap_def)
qed

lemma free_sub_heap_update_other:
  assumes F: "free_sub_heap ee h d" and X: "x |\<notin>| env_dom ee"
    and E: "\<And>z. z \<noteq> x \<Longrightarrow> map_of h z = map_of h' z"
  shows "free_sub_heap ee h' d"
proof (unfold free_sub_heap_def, intro allI impI)
  fix z e assume B: "binds z e ee"
  from X B env_dom_iff[of x ee] have "z \<noteq> x" by auto
  from F B obtain it where A: "\<forall>y a. (y,a) |\<in>| fset_of_list e \<longrightarrow> y=z"
    "binds z it h" "free_heap_item d ee z it" unfolding free_sub_heap_def by blast
  from A(2) E[OF \<open>z \<noteq> x\<close>] have "binds z it h'" by simp
  with A(1,3) show "(\<forall>y a. (y,a) |\<in>| fset_of_list e \<longrightarrow> y=z) \<and>
    (\<exists>it. binds z it h' \<and> free_heap_item d ee z it)"
    by (intro conjI exI[of _ it]) assumption+
qed

lemma free_sub_heaps_update_other:
  "free_sub_heaps G d h ees \<Longrightarrow> x |\<notin>| list_dom_union ees
    \<Longrightarrow> (\<And>z. z \<noteq> x \<Longrightarrow> map_of h z = map_of h' z)
    \<Longrightarrow> well_committed_heap G d h' \<Longrightarrow> free_sub_heaps G d h' ees"
proof (induction rule: free_sub_heaps.induct)
  case free_sub_heaps_nil
  then show ?case by (auto intro: free_sub_heaps.intros)
next
  case (free_sub_heaps_cons ee ees h d G)
  from free_sub_heaps_cons.prems(1) have N: "x |\<notin>| env_dom ee" "x |\<notin>| list_dom_union ees"
    by simp_all
  have H: "free_sub_heap ee h' d"
    by (rule free_sub_heap_update_other[OF free_sub_heaps_cons.hyps(2) N(1) free_sub_heaps_cons.prems(2)])
  have F: "free_sub_heaps G d h' ees"
    by (rule free_sub_heaps_cons.IH[OF N(2) free_sub_heaps_cons.prems(2,3)])
  show ?case by (rule free_sub_heaps.free_sub_heaps_cons[OF free_sub_heaps_cons.hyps(1) H F])
qed

definition update_ee where
  "update_ee ee x e = map (\<lambda>(z,es). (z,if z = x then e else es)) ee"

lemma update_ee_lookup [simp]:
  "map_of (update_ee ee x e) z = map_option (\<lambda>es. if z=x then e else es) (map_of ee z)"
  unfolding update_ee_def by (induction ee) (auto split: prod.splits)

lemma update_ee_dom [simp]:
  "env_dom (update_ee ee x e) = env_dom ee"
  unfolding update_ee_def by (induction ee) (auto split: prod.splits)

lemma free_sub_heap_entry:
  "free_sub_heap ee h d \<Longrightarrow> binds x e ee \<Longrightarrow> binds x (item_obj T ds) h \<Longrightarrow>
   free_heap_defs d ee x ds \<and> (\<forall>z a. (z,a) \<in> set e \<longrightarrow> z=x)"
  unfolding free_sub_heap_def by (fastforce elim!: free_heap_item.cases)

lemma free_sub_heap_free:
  assumes "free_sub_heap ee h d" "x |\<in>| env_dom ee"
  shows "binds x free d"
proof -
  from assms(2) env_dom_iff[of x ee] obtain e where "binds x e ee" by auto
  with assms(1) obtain it where "free_heap_item d ee x it"
    unfolding free_sub_heap_def by blast
  then show ?thesis by (cases rule: free_heap_item.cases) (simp add: free_heap_defs_def)
qed

lemma free_sub_heap_update_owner:
  assumes F: "free_sub_heap ee h d" and X: "x |\<in>| env_dom ee"
    and H: "binds x (item_obj T ds) h" "binds x (item_obj T ds') h'"
    and Y: "binds y committed d \<or> y |\<in>| env_dom ee \<and> binds y free d"
    and B: "\<And>z. z \<noteq> x \<Longrightarrow> map_of h z = map_of h' z"
    and D: "defs_update ds a y ds'"
    and A: "ty_defs heap_def_label ty_heap_def G ds U"
  shows "free_sub_heap (update_ee ee x (heap_defs_effs x ds')) h' d"
proof -
  let ?ee = "update_ee ee x (heap_defs_effs x ds')"
  obtain es where M: "binds x es ee" using X env_dom_iff[of x ee] by auto
  from free_sub_heap_entry[OF F M H(1)] have C:
    "free_heap_defs d ee x ds" "\<forall>z a. (z,a) \<in> set es \<longrightarrow> z=x" by auto
  have P: "binds z committed d \<or> z |\<in>| env_dom ?ee \<and> binds z free d"
    if Z: "z |\<in>| heap_defs_points_to ds'" for z
  proof -
    from update_defs_points[OF D, unfolded fsubset_iff, rule_format, OF Z] have "z=y \<or> z |\<in>| heap_defs_points_to ds" by simp
    with C(1) Y show ?thesis unfolding free_heap_defs_def by (simp; blast)
  qed
  have N: "free_heap_defs d ?ee x ds'"
    using C(1) M P unfolding free_heap_defs_def by simp
  have O: "z=x" if "(z,b) \<in> set (heap_defs_effs x ds')" for z b
  proof -
    from update_defs_effs[OF D A, of x] that have "(z,b) \<in> set (heap_defs_effs x ds)" by blast
    with C M show ?thesis by (auto simp: free_heap_defs_def)
  qed
  show ?thesis
  proof (unfold free_sub_heap_def, intro allI impI)
    fix z es0
    assume B0: "binds z es0 ?ee"
    show "(\<forall>y a. (y,a) |\<in>| fset_of_list es0 \<longrightarrow> y=z) \<and>
      (\<exists>it. binds z it h' \<and> free_heap_item d ?ee z it)"
    proof (cases "z=x")
      case True
      with N O H(2) B0 M show ?thesis by (auto intro: free_heap_item.free_heap_obj)
    next
      case False
      from B0 False have E0: "binds z es0 ee" by (auto split: option.splits)
      from F E0 obtain it where H0: 
        "\<forall>y a. (y,a) |\<in>| fset_of_list es0 \<longrightarrow> y=z"
        "binds z it h" "free_heap_item d ee z it" unfolding free_sub_heap_def by blast
      from H0(3) obtain U ds0 where I: "it = item_obj U ds0" "free_heap_defs d ee z ds0"
        by (cases rule: free_heap_item.cases) auto
      have "free_heap_defs d ?ee z ds0" using I(2) False by (simp add: free_heap_defs_def)
      then have F0: "free_heap_item d ?ee z it" unfolding I(1) by (rule free_heap_item.free_heap_obj)
      have B1: "binds z it h'" using H0(2) B[OF False] by simp
      show ?thesis using H0(1) F0 B1 by (intro conjI exI[of _ it]) assumption+
    qed
  qed
qed

lemma assignment_eff_corr:
  assumes C: "eff_ctx_corr_one ee (e0 @ e)"
    and I: "e0 = [] \<or> e0 = [(x,a)]"
    and F: "free_sub_heap ee h d"
    and E: "\<And>old. binds x old ee \<Longrightarrow> set new \<subseteq> set old - {(x,a)}"
  shows "eff_ctx_corr_one (update_ee ee x new) e"
  using assms unfolding eff_ctx_corr_one_def free_sub_heap_def
  by (fastforce split: if_splits option.splits)

lemma assignment_eff_corr_other:
  assumes C: "eff_ctx_corr_one ee (e0 @ e)" and I: "e0 = [] \<or> e0 = [(x,a)]"
    and F: "free_sub_heap ee h d" and X: "x |\<notin>| env_dom ee"
  shows "eff_ctx_corr_one ee e"
  using assms env_dom_iff[of x ee] unfolding eff_ctx_corr_one_def free_sub_heap_def
  by fastforce

lemma init_var_origin:
  "init_var d V x i \<Longrightarrow> inert_inits d \<Longrightarrow>
    binds x committed d \<or> (x |\<in>| V \<and> binds x free d)"
  by (induction rule: init_var.induct) (auto simp: inert_inits_def)

lemma assignment_init:
  assumes "well_init G d V (trm_asn (avar_f x) a (avar_f y)) i" "inert_inits d"
  shows "well_init G d V (trm_var (avar_f y)) i \<and>
    (binds x committed d \<and> binds y committed d \<or>
     x |\<in>| V \<and> binds x free d \<and>
       (binds y committed d \<or> y |\<in>| V \<and> binds y free d))"
  using assms
  by (auto elim!: init_asn_inv commit_asn_inv commit_var_inv
    dest: init_var_origin init_var_free_inv init_var_commit_inv
    simp: well_init_var_iff intro: init_var.init_var_commit)

lemma everywhere_free:
  "free_sub_heaps G d h ees \<Longrightarrow> x |\<in>| list_dom_union ees \<Longrightarrow> binds x free d"
proof (induction rule: free_sub_heaps.induct)
  case free_sub_heaps_nil
  then show ?case by simp
next
  case (free_sub_heaps_cons ee ees h d G)
  from free_sub_heaps_cons.prems have "x |\<in>| env_dom ee \<or> x |\<in>| list_dom_union ees" by simp
  then show ?case using free_sub_heaps_cons.IH free_sub_heap_free[OF free_sub_heaps_cons.hyps(2), of x] by blast
qed

lemma preserve_asn:
  assumes C: "ty_config G d ees es (cfg (trm_asn (avar_f x) a (avar_f y)) fs h) U"
    and R: "heap_update h x a y h'"
  shows "\<exists>ees' es'. ty_config G d ees' es' (cfg (trm_var (avar_f y)) fs h') U"
proof -
  from C obtain ee ee0 e e0 es0 T i where
    A: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) fs T i (e # es0) U"
       "ty_trm G (trm_asn (avar_f x) a (avar_f y)) T" "eff_trm (trm_asn (avar_f x) a (avar_f y)) e0"
       "well_init G d (env_dom ee) (trm_asn (avar_f x) a (avar_f y)) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" by (cases rule: config_inv) blast
  from direct_type_exists[OF A(6)] obtain T0 where DD:
    "direct_type G (trm_asn (avar_f x) a (avar_f y)) T0" "subtyp G T0 T" by auto
  from DD(1) obtain S where T: "ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T0))"
       "ty_trm G (trm_var (avar_f y)) S" by (cases rule: direct_asn) auto
  obtain V ds ds' where R0: "binds x (item_obj V ds) h" "binds x (item_obj V ds') h'"
    "defs_update ds a y ds'" "env_dom h' = env_dom h"
    "\<forall>z. z \<noteq> x \<longrightarrow> map_of h z = map_of h' z"
    using heap_update_lookup[OF R] by blast
  have R1: "\<And>z. z \<noteq> x \<Longrightarrow> map_of h z = map_of h' z" using R0(5) by blast
  from heap_field_typed[OF A(1,3) T(1)] R0(1) obtain F d0 where
    J: "binds x (typ_bnd V) G" "ty_defs heap_def_label ty_heap_def G ds (open_rec_typ 0 x V)"
       "record_lookup (open_rec_typ 0 x V) (label_trm a) = Some (dec_trm a F F)"
       "subtyp G S F" "subtyp G F T0" by auto
  have Y0: "ty_trm G (trm_var (avar_f y)) F" using T(2) J(4)
    by (rule ty_intros(11))
  have Y: "ty_trm G (trm_var (avar_f y)) T" using Y0 J(5) DD(2)
    by (meson ty_intros(11))
  have HT: "ty_defs heap_def_label ty_heap_def G ds' (open_rec_typ 0 x V)"
    by (rule update_defs_type[OF R0(3) J(2,3) Y0])
  have H: "heap_correspond G h'"
    by (rule heap_correspond_update[OF A(3) R0(4) ty_item_s.ty_item_obj_s[OF J(1) R0(2) HT] R1])
  from assignment_init[OF A(8,2)] have I: "well_init G d (env_dom ee) (trm_var (avar_f y)) i"
     and B: "binds x committed d \<and> binds y committed d \<or>
       x |\<in>| env_dom ee \<and> binds x free d \<and>
       (binds y committed d \<or> y |\<in>| env_dom ee \<and> binds y free d)" by auto
  have W: "well_committed_heap G d h'"
    using B by (intro committed_heap_update[OF free_sub_heaps_committed[OF A(4)] R0(4,1,2,3) R1]) auto
  from A(4) have FH: "all_notin (env_dom ee) (list_dom_union ee0)" "free_sub_heap ee h d"
    "free_sub_heaps G d h ee0" by (auto elim!: free_heaps_cons_inv)
  from A(9) have E: "eff_ctx_corr ee0 es0" "eff_ctx_corr_one ee (e0 @ e)"
    by (auto elim!: eff_corr_cons_inv)
  from A(7) have ES: "e0 = [] \<or> e0 = [(x,a)]" by (cases rule: eff_asn_inv) auto
  have finish: "\<exists>ees' es'. ty_config G d ees' es' (cfg (trm_var (avar_f y)) fs h') U"
    if P: "free_sub_heaps G d h' (EE # ee0)" "env_dom EE = env_dom ee" "eff_ctx_corr_one EE e"
    for EE
  proof -
    have K: "ty_stack G d (EE#ee0) fs T i (e#es0) U"
      by (rule stack_scope[OF A(5)]) (simp add: P(2))
    have I': "well_init G d (env_dom EE) (trm_var (avar_f y)) i" using I P(2) by simp
    have EC: "eff_ctx_corr (EE#ee0) (([]@e)#es0)" using E(1) P(3) by (simp add: eff_ctx_corr.eff_ctx_corr_cons)
    from ty_config.ty_config_c[OF A(1,2) H P(1) K Y eff_trm.eff_ignore I' EC] show ?thesis by blast
  qed
  from B show ?thesis
  proof (rule disjE)
    assume BB: "binds x committed d \<and> binds y committed d"
    then have X: "binds x committed d" by simp
    have N: "x |\<notin>| env_dom ee" using X free_sub_heap_free[OF FH(2)] by force
    have N': "x |\<notin>| list_dom_union (ee # ee0)" using X everywhere_free[OF A(4)] by force
    show ?thesis
      by (rule finish[OF free_sub_heaps_update_other[OF A(4) N' R1 W] refl
          assignment_eff_corr_other[OF E(2) ES FH(2) N]])
  next
    assume BB: "x |\<in>| env_dom ee \<and> binds x free d \<and>
      (binds y committed d \<or> y |\<in>| env_dom ee \<and> binds y free d)"
    then have X: "x |\<in>| env_dom ee" and Y1: "binds y committed d \<or> y |\<in>| env_dom ee \<and> binds y free d"
      by simp_all
    let ?b = "heap_defs_effs x ds'"
    let ?ee = "update_ee ee x ?b"
    have N: "x |\<notin>| list_dom_union ee0" using FH(1) X by (simp add: all_notin_def)
    have F: "free_sub_heap ?ee h' d"
      by (rule free_sub_heap_update_owner[OF FH(2) X R0(1,2) Y1 R1 R0(3) J(2)])
    have F': "free_sub_heaps G d h' (?ee # ee0)"
      using free_sub_heaps_update_other[OF FH(3) N R1 W] F FH(1)
      by (auto intro: free_sub_heaps.free_sub_heaps_cons)
    have EF: "set ?b \<subseteq> set old - {(x,a)}" if "binds x old ee" for old
    proof -
      have "old = heap_defs_effs x ds"
        using free_sub_heap_entry[OF FH(2) that R0(1)] that by (auto simp: free_heap_defs_def)
      then show ?thesis using update_defs_effs[OF R0(3) J(2), of x] by simp
    qed
    have D: "env_dom ?ee = env_dom ee" by (rule update_ee_dom)
    have C: "eff_ctx_corr_one ?ee e"
      by (rule assignment_eff_corr[where new="?b", OF E(2) ES FH(2) EF])
    from finish[OF F' D C] show ?thesis .
  qed
qed

definition commit_region where
  "commit_region X d = map (\<lambda>(x,i). (x, if x |\<in>| X then committed else i)) d"

lemma commit_region_lookup [simp]:
  "map_of (commit_region X d) x = map_option (\<lambda>i. if x |\<in>| X then committed else i) (map_of d x)"
  unfolding commit_region_def by (induction d) (auto split: prod.splits)

lemma commit_region_dom [simp]:
  "env_dom (commit_region X d) = env_dom d"
  unfolding commit_region_def by (induction d) (auto split: prod.splits)

lemma commit_region_map:
  "all_notin V X \<Longrightarrow> init_map id d V (commit_region X d) V"
  by (auto simp: all_notin_def init_map_def intro: init_var_intro)

lemma heap_defs_fully_initialized:
  "heap_defs_effs x ds = [] \<Longrightarrow>
    (\<And>y. y |\<in>| heap_defs_points_to ds \<Longrightarrow> binds y committed d)
    \<Longrightarrow> committed_heap_defs d ds"
proof (induction ds)
  case Nil
  show ?case by (rule committed_heap_defs.committed_heap_defs_nil)
next
  case (Cons h ds)
  show ?case
  proof (cases h)
    case heap_def_typ
    with Cons show ?thesis by (auto intro: committed_heap_defs.intros committed_heap_def.intros)
  next
    case (heap_def_trm a v)
    with Cons show ?thesis by (cases v) (auto intro: committed_heap_defs.intros committed_heap_def.intros)
  qed
qed

lemma committed_region_heap:
  assumes F: "free_sub_heap ee h d" and N: "eff_ctx_corr_one ee []"
    and W: "well_committed_heap G d h"
  shows "well_committed_heap G (commit_region (env_dom ee) d) h"
proof -
  let ?D = "commit_region (env_dom ee) d"
  have B: "init_map id d {||} ?D {||}" by (intro commit_region_map) (simp add: all_notin_def)
  have "committed_heap_item G ?D it" if A: "binds x committed ?D" "binds x it h" for x it
  proof (cases "x |\<in>| env_dom ee")
    case False
    hence "binds x committed d" using A by simp
    with W A(2) have "committed_heap_item G d it" by (simp add: well_committed_heap_def)
    from committed_item_map[OF this env_le_refl B] show ?thesis .
  next
    case True
    then obtain e where E: "binds x e ee" using env_dom_iff[of x ee] by auto
    from F E A(2) obtain T ds where
      C: "it = item_obj T ds" "free_heap_defs d ee x ds"
      unfolding free_sub_heap_def by (fastforce elim: free_heap_item.cases)
    from N E have "e = []" by (auto simp: eff_ctx_corr_one_def)
    with C E have Q: "heap_defs_effs x ds = []" and V:
      "\<And>y. y |\<in>| heap_defs_points_to ds \<Longrightarrow>
      binds y committed d \<or> (y |\<in>| env_dom ee \<and> binds y free d)"
      unfolding free_heap_defs_def by auto
    have "binds y committed ?D" if "y |\<in>| heap_defs_points_to ds" for y
      using V[OF that] by auto
    from heap_defs_fully_initialized[OF Q this] C show ?thesis
      by (auto intro: committed_heap_item.committed_heap_obj)
  qed
  with W show ?thesis unfolding well_committed_heap_def by simp
qed

lemma disjoint_list_dom:
  "all_notin X (list_dom_union ees) \<Longrightarrow> ee \<in> set ees \<Longrightarrow> all_notin (env_dom ee) X"
  unfolding all_notin_def by (induction ees) auto

lemma commit_region_free:
  assumes F: "free_sub_heap ee h d" and N: "all_notin (env_dom ee) X"
  shows "free_sub_heap ee h (commit_region X d)"
proof (unfold free_sub_heap_def, intro allI impI)
  fix x e assume B: "binds x e ee"
  from F B obtain it where H: "binds x it h" "free_heap_item d ee x it"
     "\<forall>y a. (y,a) |\<in>| fset_of_list e \<longrightarrow> y=x"
    unfolding free_sub_heap_def by blast
  from H(2) obtain ds T where D: "it = item_obj T ds" "free_heap_defs d ee x ds"
    by (cases rule: free_heap_item.cases) auto
  from N B env_dom_iff[of x ee] have NX: "x |\<notin>| X" unfolding all_notin_def by blast
  have P: "binds y committed (commit_region X d) \<or> (y |\<in>| env_dom ee \<and> binds y free (commit_region X d))"
    if Y: "y |\<in>| heap_defs_points_to ds" for y
  proof -
    from D(2) Y have "binds y committed d \<or> (y |\<in>| env_dom ee \<and> binds y free d)"
      unfolding free_heap_defs_def by blast
    then show ?thesis using N by (auto simp: all_notin_def)
  qed
  have "free_heap_defs (commit_region X d) ee x ds"
    using D(2) NX P unfolding free_heap_defs_def by simp
  then have Z: "free_heap_item (commit_region X d) ee x it"
    unfolding D(1) by (rule free_heap_item.free_heap_obj)
  show "(\<forall>y a. (y,a) |\<in>| fset_of_list e \<longrightarrow> y=x) \<and>
       (\<exists>it. binds x it h \<and> free_heap_item (commit_region X d) ee x it)"
    using H(1,3) Z by (intro conjI exI[of _ it]) assumption+
qed

lemma commit_region_rest:
  "free_sub_heaps G d h ees \<Longrightarrow> all_notin X (list_dom_union ees) \<Longrightarrow>
    well_committed_heap G (commit_region X d) h \<Longrightarrow>
    free_sub_heaps G (commit_region X d) h ees"
proof (induction rule: free_sub_heaps.induct)
  case free_sub_heaps_nil
  then show ?case by (auto intro: free_sub_heaps.intros)
next
  case (free_sub_heaps_cons ee ees h d G)
  have N: "all_notin (env_dom ee) X" "all_notin X (list_dom_union ees)"
    using free_sub_heaps_cons.prems(1) by (auto simp: all_notin_def)
  from free_sub_heaps_cons.hyps(1) commit_region_free[OF free_sub_heaps_cons.hyps(2) N(1)]
    free_sub_heaps_cons.IH[OF N(2) free_sub_heaps_cons.prems(2)]
  show ?case by (rule free_sub_heaps.free_sub_heaps_cons)
qed

lemma ty_stack_nonempty:
  "ty_stack G d ees fs T i es U \<Longrightarrow> \<exists>ee ee0 e es0. ees = ee # ee0 \<and> es = e # es0"
  by (cases rule: ty_stack.cases) auto

lemma preserve_return:
  assumes C: "ty_config G d ees es (cfg (trm_var (avar_f y)) (frame_ret x # fs) h) U"
  shows "\<exists>D ees' es'. ty_config G D ees' es' (cfg (trm_var (avar_f x)) fs h) U"
proof -
  from C obtain ee ee0 e e0 es0 T i where
    A: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) (frame_ret x # fs) T i (e # es0) U"
       "ty_trm G (trm_var (avar_f y)) T" "eff_trm (trm_var (avar_f y)) e0"
       "well_init G d (env_dom ee) (trm_var (avar_f y)) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" by (cases rule: config_inv) blast
  from A(7) have E: "e0 = []" by (cases rule: eff_var_inv) simp
  from A(5) obtain S where T: "ty_trm G (trm_var (avar_f x)) S"
    "well_init G d (env_dom ee) (trm_var (avar_f x)) free"
    "ty_stack G d (ee # ee0) fs S free (e # es0) U \<or> (e = [] \<and> ty_stack G d ee0 fs S committed es0 U)"
    by (cases rule: stack_ret_inv) auto
  from T(3) show ?thesis
  proof (elim disjE conjE)
    assume K: "ty_stack G d (ee # ee0) fs S free (e # es0) U"
    from ty_config.ty_config_c[OF A(1-4) K T(1) eff_trm.eff_ignore T(2)] A(9) E
    show ?thesis by blast
  next
    assume B: "e = []" "ty_stack G d ee0 fs S committed es0 U"
    let ?X = "env_dom ee"
    let ?D = "commit_region ?X d"
    from A(4) have F: "all_notin ?X (list_dom_union ee0)" "free_sub_heap ee h d" "free_sub_heaps G d h ee0"
      by (auto elim!: free_heaps_cons_inv)
    from A(9) E B(1) have EC: "eff_ctx_corr_one ee []" "eff_ctx_corr ee0 es0"
      by (auto elim!: eff_corr_cons_inv)
    have W: "well_committed_heap G ?D h"
      by (intro committed_region_heap[OF F(2) EC(1)] free_sub_heaps_committed[OF A(4)])
    have FH: "free_sub_heaps G ?D h ee0" by (rule commit_region_rest[OF F(3,1) W])
    have IN: "inert_inits ?D" using A(2) by (auto simp: inert_inits_def split: option.splits)
    have X: "binds x committed ?D" using init_var_free_inv[OF well_init_var_iff[THEN iffD1, OF T(2)]] by simp
    from ty_stack_nonempty[OF B(2)] obtain EE EES b bs where Z:
      "ee0 = EE # EES" "es0 = b # bs" by blast
    have IM: "list_all2 (\<lambda>ee EE. init_map id d (env_dom ee) ?D (env_dom EE)) ee0 ee0"
      by (intro list_all2_same commit_region_map disjoint_list_dom[OF F(1)]) assumption
    have K: "ty_stack G ?D (EE # EES) fs S committed (b#bs) U"
      using stack_map[OF B(2) IM env_le_refl] Z by simp
    have I: "well_init G ?D (env_dom EE) (trm_var (avar_f x)) committed"
      by (rule well_init_var_iff[THEN iffD2], rule init_var.init_var_commit[OF X])
    have C: "eff_ctx_corr (EE # EES) (([]@b)#bs)" using EC(2) Z by simp
    from ty_config.ty_config_c[OF A(1) IN A(3) _ K T(1) eff_trm.eff_ignore I C] FH Z
    show ?thesis by blast
  qed
qed

section \<open>Allocation\<close>

lemma ty_def_record:
  "ty_def G d0 D \<Longrightarrow> record_dec D \<and> def_label d0 = dec_label D"
  by (erule ty_def.cases) (auto intro: record_dec.intros)

lemma ty_defs_record:
  "ty_defs def_label ty_def G ds T \<Longrightarrow> record_typ T (fset_of_list (map def_label ds))"
proof (induction rule: ty_defs.induct)
  case (ty_defs_one G d0 D)
  from ty_def_record[OF ty_defs_one.hyps] show ?case
    by (simp add: record_typ.rt_one)
next
  case (ty_defs_cons G ds T d0 D)
  have L: "get_labeld_list lab l xs = None \<longleftrightarrow> l \<notin> set (map lab xs)" for lab l xs
    by (induction xs) auto
  from ty_def_record[OF ty_defs_cons.hyps(2)] ty_defs_cons.hyps(3) have X:
    "record_dec D" "def_label d0 = dec_label D" "def_label d0 |\<notin>| fset_of_list (map def_label ds)"
    by (simp_all add: L)
  from record_typ.rt_cons[OF ty_defs_cons.IH X] show ?case by (simp add: funion_commute)
qed

lemma open_avar_inj:
  "x |\<notin>| fv_avar v \<Longrightarrow> x |\<notin>| fv_avar w \<Longrightarrow>
    open_avar k x v = open_avar k x w \<Longrightarrow> v = w"
  by (cases v; cases w) (auto split: if_splits)

lemma open_typs_length [simp]:
  "length (typs_to_list (open_rec_typs k x Ts)) = length (typs_to_list Ts)"
  by (induction Ts) auto

lemma open_typ_inj_aux:
  "(\<forall>k x U. x |\<notin>| fv_typ T \<longrightarrow> x |\<notin>| fv_typ U \<longrightarrow>
     open_rec_typ k x T = open_rec_typ k x U \<longrightarrow> T = U) \<and>
   (\<forall>k x U. x |\<notin>| fv_typs Ts \<longrightarrow> x |\<notin>| fv_typs U \<longrightarrow>
     open_rec_typs k x Ts = open_rec_typs k x U \<longrightarrow> Ts = U) \<and>
   (\<forall>k x U. x |\<notin>| fv_dec D \<longrightarrow> x |\<notin>| fv_dec U \<longrightarrow>
     open_rec_dec k x D = open_rec_dec k x U \<longrightarrow> D = U)"
  apply (rule itype_typs_dec.induct)
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  subgoal
    apply (intro allI impI)
    subgoal for k x U
      by (cases U) (fastforce intro: open_avar_inj)+
    done
  done

lemma open_typ_inj:
  "x |\<notin>| fv_typ T \<Longrightarrow> x |\<notin>| fv_typ U \<Longrightarrow>
     open_rec_typ k x T = open_rec_typ k x U \<Longrightarrow> T = U"
  using open_typ_inj_aux[THEN conjunct1] by blast

lemma open_record_dec_inv:
  "record_dec (open_rec_dec k x D) \<Longrightarrow> x |\<notin>| fv_dec D
    \<Longrightarrow> record_dec D \<and> dec_label (open_rec_dec k x D) = dec_label D"
  by (cases D) (auto elim!: record_dec.cases intro: record_dec.intros dest: open_typ_inj)

lemma open_rcd_inv:
  "open_rec_typ k x T = typ_rcd E \<Longrightarrow> \<exists>D. T = typ_rcd D \<and> E = open_rec_dec k x D"
  by (cases T) auto

lemma record_unopen:
  assumes "record_typ Y ls" "Y = open_rec_typ k x T" "x |\<notin>| fv_typ T"
  shows "record_typ T ls"
  using assms
proof (induction arbitrary: T rule: record_typ.induct)
  case (rt_one D l)
  from open_rcd_inv[OF rt_one.prems(1)[symmetric]] obtain E where T: "T = typ_rcd E" "D = open_rec_dec k x E"
    by blast
  with rt_one.prems(2) rt_one.hyps(1) have "record_dec E" "dec_label E = l"
    using open_record_dec_inv rt_one.hyps(2) by auto
  then show ?case unfolding T(1) by (auto intro: record_typ.rt_one)
next
  case (rt_cons T0 ls D l)
  from rt_cons.prems(1) obtain T1 T2 where T: "T = typ_and T1 T2" "T0 = open_rec_typ k x T1"
    "typ_rcd D = open_rec_typ k x T2" by (cases T) auto
  then obtain E where E: "T2 = typ_rcd E" "D = open_rec_dec k x E" using open_rcd_inv by metis
  from E T rt_cons.prems(2) rt_cons.hyps(2,3) have D:
    "record_dec E" "l = dec_label E" using open_record_dec_inv by auto
  have U: "record_typ T1 ls" using rt_cons.prems(2) T
    by (intro rt_cons.IH[OF T(2)]) simp
  from record_typ.rt_cons[OF U D rt_cons.hyps(4)] T E show ?case by simp
qed

lemma fv_open_avar:
  "fv_avar (open_avar k x v) |\<subseteq>| finsert x (fv_avar v)"
  by (cases v) auto

lemma fv_open_typ_aux:
  "(\<forall>k x. fv_typ (open_rec_typ k x T) |\<subseteq>| finsert x (fv_typ T)) \<and>
   (\<forall>k x. fv_typs (open_rec_typs k x Ts) |\<subseteq>| finsert x (fv_typs Ts)) \<and>
   (\<forall>k x. fv_dec (open_rec_dec k x D) |\<subseteq>| finsert x (fv_dec D))"
  by (rule itype_typs_dec.induct; auto simp: fsubset_iff dest: fv_open_avar[unfolded fsubset_iff, rule_format]; blast)

lemma fv_open_typ:
  "fv_typ (open_rec_typ k x T) |\<subseteq>| finsert x (fv_typ T)"
  using fv_open_typ_aux[THEN conjunct1] by blast

lemma record_unopen_vars:
  "record_typ (open_rec_vars open_rec_typ k xs T) ls \<Longrightarrow> distinct xs \<Longrightarrow>
   (\<forall>x\<in>set xs. x |\<notin>| fv_typ T) \<Longrightarrow> record_typ T ls"
proof (induction xs arbitrary: k T)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "record_typ (open_rec_vars open_rec_typ (Suc k) xs (open_rec_typ k x T)) ls"
    using Cons.prems(1) by simp
  moreover have "distinct xs" and "\<forall>y\<in>set xs. y |\<notin>| fv_typ (open_rec_typ k x T)"
    using Cons.prems(2,3) fv_open_typ[of k x T] by (auto simp: fsubset_iff)
  ultimately have "record_typ (open_rec_typ k x T) ls" by (rule Cons.IH)
  from record_unopen[OF this refl] Cons.prems(3) show ?case by simp
qed

lemma literal_inert:
  assumes "ty_lit G l T"
  shows "inert_typ T"
  using assms
proof (cases)
  case ty_all_intro
  then show ?thesis by (auto intro: inert_typ.inert_typ_all)
next
  case (ty_con_intro Ts L T0 ds t T' is0)
  obtain x ys where Z: "length ys = length (typs_to_list Ts)"
    "fresh (L |\<union>| fv_typ T0) (Suc (length ys)) (x#ys)"
    using fresh_exists[of "Suc (length (typs_to_list Ts))" "L |\<union>| fv_typ T0"]
    by (auto simp: length_Suc_conv)
  have F: "fresh L (Suc (length ys)) (x#ys)" using Z by (simp add: fresh_iff)
  from ty_con_intro Z(1) F have D:
    "ty_defs def_label ty_def (ctor_ctx x ys T0 Ts @ G)
       (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) ds) (open_rec_vars open_rec_typ 0 (x#ys) T0)"
    by (fastforce simp: ctor_ctx_def)
  from record_unopen_vars[OF ty_defs_record[OF D]] Z(2) have "record_type T0"
    unfolding record_type_def by (auto simp: fresh_iff)
  with ty_con_intro show ?thesis by (auto intro: inert_typ.inert_typ_con)
qed

lemma open_avar_commute:
  "j \<noteq> k \<Longrightarrow> open_avar j a (open_avar k b v) = open_avar k b (open_avar j a v)"
  by (cases v) auto

lemma open_typ_commute_aux:
  "(\<forall>j k a b. j \<noteq> k \<longrightarrow>
     open_rec_typ j a (open_rec_typ k b T) = open_rec_typ k b (open_rec_typ j a T)) \<and>
   (\<forall>j k a b. j \<noteq> k \<longrightarrow>
     open_rec_typs j a (open_rec_typs k b Ts) = open_rec_typs k b (open_rec_typs j a Ts)) \<and>
   (\<forall>j k a b. j \<noteq> k \<longrightarrow>
     open_rec_dec j a (open_rec_dec k b D) = open_rec_dec k b (open_rec_dec j a D))"
  by (rule itype_typs_dec.induct) (auto intro: open_avar_commute)

lemma open_typ_commute:
  "j \<noteq> k \<Longrightarrow> open_rec_typ j a (open_rec_typ k b T) = open_rec_typ k b (open_rec_typ j a T)"
  using open_typ_commute_aux[THEN conjunct1] by blast

lemma open_typ_before_vars:
  "j < k \<Longrightarrow> open_rec_typ j a (open_rec_vars open_rec_typ k xs T) =
   open_rec_vars open_rec_typ k xs (open_rec_typ j a T)"
  by (induction xs arbitrary: k T) (auto simp: open_typ_commute)

lemma opened_ctor_self:
  "open_rec_typ 0 x (open_rec_vars open_rec_typ 1 ys T) = open_rec_vars open_rec_typ 0 (x#ys) T"
  by (simp add: open_typ_before_vars)

lemma heap_defs_conversion:
  "ty_defs def_label ty_def G ds T \<Longrightarrow>
    ty_defs heap_def_label ty_heap_def H (heap_defs_of_defs ds) T"
proof (induction rule: ty_defs.induct)
  case (ty_defs_one G d0 D)
  then have "ty_heap_def H (heap_def_of_def d0) D"
    by (cases rule: ty_def.cases) (auto intro: ty_heap_def.intros)
  then show ?case by (simp add: heap_defs_of_defs_def ty_defs.ty_defs_one)
next
  case (ty_defs_cons G ds T d0 D)
  have L: "heap_def_label (heap_def_of_def d0) = def_label d0" for d0 by (cases d0) auto
  have A: "get_labeld_list heap_def_label l (map heap_def_of_def es) =
    map_option heap_def_of_def (get_labeld_list def_label l es)" for l es by (induction es) (simp_all add: L)
  from ty_defs_cons.hyps(2) have T: "ty_heap_def H (heap_def_of_def d0) D"
    by (cases rule: ty_def.cases) (auto intro: ty_heap_def.intros)
  from ty_defs_cons T show ?case
    by (simp add: A L heap_defs_of_defs_def ty_defs.ty_defs_cons)
qed

lemma open_heap_def_eq:
  "heap_def_of_def (open_rec_def k x d0) = open_rec_heap_def k x (heap_def_of_def d0)"
  by (cases d0) auto

lemma open_heap_defs:
  "heap_defs_of_defs (open_rec_vars (open_rec_list open_rec_def) k xs ds) =
     open_rec_vars (open_rec_list open_rec_heap_def) k xs (heap_defs_of_defs ds)"
  by (rule ren_open_vars[where r=id, simplified])
     (simp add: heap_defs_of_defs_def open_rec_list_def comp_def open_heap_def_eq)

lemma opened_heap_defs_type:
  "ty_defs def_label ty_def G (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) ds)
      (open_rec_vars open_rec_typ 0 (x#ys) T)
   \<Longrightarrow> ty_defs heap_def_label ty_heap_def H
     (open_rec_vars (open_rec_list open_rec_heap_def) 0 (x#ys) (heap_defs_of_defs ds))
     (open_rec_typ 0 x (open_rec_vars open_rec_typ 1 ys T))"
  by (simp only: opened_ctor_self open_heap_defs[symmetric]) (rule heap_defs_conversion)

lemma heap_defs_created:
  "heap_defs_effs x (open_rec_vars (open_rec_list open_rec_heap_def) k ys (heap_defs_of_defs ds)) = def_eff x ds"
  "heap_defs_points_to (open_rec_vars (open_rec_list open_rec_heap_def) k ys (heap_defs_of_defs ds)) = {||}"
proof -
  have F1: "heap_defs_effs x (open_rec_list open_rec_heap_def k z hds) = heap_defs_effs x hds" for k z hds
  proof (induction hds)
    case Nil
    then show ?case by (simp add: open_rec_list_def)
  next
    case (Cons d0 hds)
    show ?case
    proof (cases d0)
      case heap_def_typ
      with Cons show ?thesis by (simp add: open_rec_list_def)
    next
      case (heap_def_trm a v)
      with Cons show ?thesis by (cases v) (simp_all add: open_rec_list_def)
    qed
  qed
  have F2: "heap_defs_points_to (open_rec_list open_rec_heap_def k z hds) = heap_defs_points_to hds" for k z hds
  proof (induction hds)
    case Nil
    then show ?case by (simp add: open_rec_list_def)
  next
    case (Cons d0 hds)
    show ?case
    proof (cases d0)
      case heap_def_typ
      with Cons show ?thesis by (simp add: open_rec_list_def)
    next
      case (heap_def_trm a v)
      with Cons show ?thesis by (cases v) (simp_all add: open_rec_list_def)
    qed
  qed
  have E: "heap_defs_effs x (heap_defs_of_defs ds) = def_eff x ds \<and>
    heap_defs_points_to (heap_defs_of_defs ds) = {||}"
    unfolding heap_defs_of_defs_def
  proof (induction ds)
    case Nil
    then show ?case by simp
  next
    case (Cons d0 ds)
    then show ?case by (cases d0) auto
  qed
  have R: "heap_defs_effs x (open_rec_vars (open_rec_list open_rec_heap_def) k ys hds) = heap_defs_effs x hds"
    "heap_defs_points_to (open_rec_vars (open_rec_list open_rec_heap_def) k ys hds) = heap_defs_points_to hds"
    for hds
    by (induction ys arbitrary: k hds) (simp_all add: F1 F2)
  show "heap_defs_effs x (open_rec_vars (open_rec_list open_rec_heap_def) k ys (heap_defs_of_defs ds)) = def_eff x ds"
    "heap_defs_points_to (open_rec_vars (open_rec_list open_rec_heap_def) k ys (heap_defs_of_defs ds)) = {||}"
    using E by (simp_all add: R)
qed

lemma vars_map:
  "vars_of_avars xs avs \<Longrightarrow> avs = map avar_f xs"
  by (induction rule: vars_of_avars.induct) auto

lemma ty_avars_pointwise:
  "ty_avars G (map avar_f xs) Ts \<Longrightarrow>
   list_all2 (\<lambda>x T. ty_trm G (trm_var (avar_f x)) T) xs (typs_to_list Ts)"
  by (induction xs arbitrary: Ts) (auto elim: ty_avars.cases)

lemma init_avars_pointwise:
  "well_inits G d V (map avar_f xs) is0 \<Longrightarrow>
   list_all2 (\<lambda>x i. init_var d V x i) xs is0"
  by (induction xs arbitrary: is0) (auto simp: well_init_var_iff elim: well_inits.cases)

lemma commit_avars_pointwise:
  "well_committed_avars G d (map avar_f xs) \<Longrightarrow> \<forall>x\<in>set xs. binds x committed d"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems have A: "well_committed_avars G d (avar_f x # map avar_f xs)" by simp
  from A have B:
    "well_committed G d (trm_var (avar_f x))" "well_committed_avars G d (map avar_f xs)"
    by (cases rule: well_committed_avars.cases, auto)+
  from B(1) have "binds x committed d" by (auto elim!: commit_var_inv)
  with Cons.IH[OF B(2)] show ?case by simp
qed

lemma commit_avars_to_init:
  assumes L: "length xs = length is0"
    and C: "all_comm_unspec is0" and B: "\<forall>x\<in>set xs. binds x committed d"
  shows "list_all2 (\<lambda>x i. init_var d V x i) xs is0"
  using L C B
proof (induction xs is0 rule: list_induct2)
  case Nil
  show ?case by simp
next
  case (Cons x xs i is0)
  from Cons.prems(1) have T: "i=committed \<or> i=unspecified" "all_comm_unspec is0"
    by (cases rule: all_comm_unspec.cases, auto)+
  from Cons.prems(2) have P: "binds x committed d" "\<forall>y\<in>set xs. binds y committed d" by simp_all
  from T(1) init_var.init_var_commit[OF P(1), of V]
  have "init_var d V x i" by (auto intro: init_var.init_var_sub init_sub.init_sub_comm_unspec)
  with Cons.IH[OF T(2) P(2)] show ?case by simp
qed

lemma singles_rev:
  "length xs = length ys \<Longrightarrow> singles (rev xs) (rev ys) = zip xs ys"
  by (simp add: singles_def zip_rev)

lemma names_subst_range:
  assumes N: "length xs = length ys" and D: "distinct xs"
  shows "map (names_subst xs ys) xs = ys"
proof (rule nth_equalityI)
  show "length (map (names_subst xs ys) xs) = length ys" using N by simp
  fix i assume I: "i < length (map (names_subst xs ys) xs)"
  with N have L: "i < length xs" "i < length ys" by simp_all
  from map_of_zip_nth[OF N D L(2)] L(1) show "map (names_subst xs ys) xs ! i = ys ! i"
    unfolding names_subst_def by simp
qed

lemma zip_pointwise:
  assumes B: "binds x b (zip xs bs)" and A: "list_all2 P (map r xs) (map f bs)"
  shows "P (r x) (f b)"
proof -
  from map_of_SomeD[OF B] obtain k where K:
    "k < length xs" "k < length bs" "x = xs ! k" "b = bs ! k" by (auto simp: in_set_zip)
  from A K show ?thesis by (auto simp: list_all2_conv_all_nth)
qed

lemma ty_map_zip:
  assumes "ty_map r G H"
    "list_all2 (\<lambda>x T. ty_trm H (trm_var (avar_f x)) T) (map r xs) (map (ren_typ r) ts)"
  shows "ty_map r (zip xs ts @ G) H"
  using assms unfolding ty_map_def
  by (auto simp: map_add_def split: option.splits dest: zip_pointwise)

lemma init_map_zip:
  assumes "init_map r d {||} D {||}" "length xs = length is0"
    "list_all2 (\<lambda>y i. init_var D V y i) (map r xs) is0"
  shows "init_map r (zip xs is0 @ d) (fset_of_list xs) D V"
proof (unfold init_map_def, intro allI impI)
  fix x i assume B: "binds x i (zip xs is0 @ d)" and V: "i=committed \<or> x |\<in>| fset_of_list xs"
  show "init_var D V (r x) i"
  proof (cases "map_of (zip xs is0) x")
    case None
    with V B assms(2) have "i=committed" "binds x committed d"
      by (auto simp: map_add_def)
    then show ?thesis using init_map_commit[OF assms(1)] by (auto intro: init_var.init_var_commit)
  next
    case (Some j)
    with B have "binds x i (zip xs is0)" by (simp add: map_add_def)
    from zip_pointwise[OF this, where f=id] assms(3) show ?thesis by simp
  qed
qed

lemma ctx_base_map:
  "env_le G H \<Longrightarrow> fixes_on r (env_dom G |\<union>| ctxt_fv G) \<Longrightarrow> ty_map r G H"
proof (unfold ty_map_def, intro allI impI)
  fix x T
  assume B: "binds x T G" and E: "env_le G H" and R: "fixes_on r (env_dom G |\<union>| ctxt_fv G)"
  have "x |\<in>| env_dom G" using B env_dom_iff[of x G] by simp
  with R have "r x = x" by (simp add: fixes_on_def)
  moreover have "ren_typ r T = T" using ren_same_typ(1)[OF ctxt_fv_lookup[OF _ B]] R by simp
  moreover have "binds x T H" using E B by (auto simp: env_le_def)
  ultimately show "ty_trm H (trm_var (avar_f (r x))) (ren_typ r T)" by (auto intro: ty_intros(1))
qed

lemma ctor_typ_map:
  assumes M: "ty_map r G H" and R: "map r (z#zs) = x#xs"
    and F: "fixes_on r (fv_typ T |\<union>| fv_typs Ts)"
    and L: "length zs = length (typs_to_list Ts)"
    and A: "list_all2 (\<lambda>y S. ty_trm H (trm_var (avar_f y)) S) xs (typs_to_list Ts)"
    and X: "ty_trm H (trm_var (avar_f x)) (open_rec_vars open_rec_typ 0 (x#xs) T)"
  shows "ty_map r (ctor_ctx z zs T Ts @ G) H"
proof -
  have E: "ctor_ctx z zs T Ts = zip (z#zs) (open_rec_vars open_rec_typ 0 (z#zs) T # typs_to_list Ts)"
    using L by (simp add: ctor_ctx_def singles_rev)
  have T: "map (ren_typ r) (typs_to_list Ts) = typs_to_list Ts"
    using ren_same_typ(2) F by (metis fixes_on_simps(1) ren_list)
  from R have R': "r z = x" "map r zs = xs" by simp_all
  have B: "list_all2 (\<lambda>y S. ty_trm H (trm_var (avar_f y)) S)
     (map r (z#zs)) (map (ren_typ r) (open_rec_vars open_rec_typ 0 (z#zs) T # typs_to_list Ts))"
    using A X by (simp add: R' T ren_same_typ(1)[OF F[unfolded fixes_on_simps(1), THEN conjunct1]])
  from ty_map_zip[OF M B] show ?thesis unfolding E .
qed

lemma ctor_type_inst:
  assumes LIT: "ty_lit G (lit_con Ts is0 T ds t) (typ_con Ts is0 T)"
    and E: "env_le G H"
    and A: "list_all2 (\<lambda>y S. ty_trm H (trm_var (avar_f y)) S) ys (typs_to_list Ts)"
    and X: "ty_trm H (trm_var (avar_f x)) (open_rec_vars open_rec_typ 0 (x#ys) T)"
  shows "(\<exists>S. ty_trm H (open_rec_vars open_rec_trm 0 (x#ys) t) S) \<and>
    ty_defs def_label ty_def H (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) ds)
      (open_rec_vars open_rec_typ 0 (x#ys) T)"
proof -
  from LIT obtain L T' where D0:
    "\<forall>z zs. length zs = length (typs_to_list Ts) \<longrightarrow> fresh L (Suc (length zs)) (z # zs) \<longrightarrow>
       ty_defs def_label ty_def (ctor_ctx z zs T Ts @ G)
         (open_rec_vars (open_rec_list open_rec_def) 0 (z#zs) ds) (open_rec_vars open_rec_typ 0 (z#zs) T)"
    "\<forall>z zs. length zs = length (typs_to_list Ts) \<longrightarrow> fresh L (Suc (length zs)) (z # zs) \<longrightarrow>
       ty_trm (ctor_ctx z zs T Ts @ G)
         (open_rec_vars open_rec_trm 0 (z#zs) t) (open_rec_vars open_rec_typ 0 (z#zs) T')"
    by (cases rule: lit_con_inv) (auto simp: ctor_ctx_def)
  let ?V = "env_dom G |\<union>| ctxt_fv G |\<union>| fv_typs Ts |\<union>| fv_typ T |\<union>| fv_trm t |\<union>| fv_list fv_def ds"
  obtain z zs where Z: "length zs = length ys" "fresh (L |\<union>| ?V) (Suc (length zs)) (z # zs)"
    using fresh_exists[of "Suc (length ys)" "L |\<union>| ?V"] by (auto simp: length_Suc_conv)
  let ?r = "names_subst (z#zs) (x#ys)"
  let ?P = "ctor_ctx z zs T Ts"
  have B: "length zs = length (typs_to_list Ts)" using A Z by (simp add: list_all2_lengthD)
  have R: "map ?r (z#zs) = x#ys" using Z by (intro names_subst_range) (auto simp: fresh_iff)
  have F: "fixes_on ?r ?V" using Z
    by (intro names_subst_on) (auto simp: fresh_iff fset_inter_empty_iff)
  have F': "fixes_on ?r (fv_typ T |\<union>| fv_typs Ts)" using F by simp
  have M0: "ty_map ?r G H" using F by (auto intro: ctx_base_map[OF E])
  have M: "ty_map ?r (?P @ G) H" by (rule ctor_typ_map[OF M0 R F' B A X])
  have LIC: "fresh L (Suc (length zs)) (z#zs)" using Z(2) by (simp add: fresh_iff)
  from D0 B LIC have P:
     "ty_defs def_label ty_def (?P @ G) (open_rec_vars (open_rec_list open_rec_def) 0 (z#zs) ds)
       (open_rec_vars open_rec_typ 0 (z#zs) T)"
     "ty_trm (?P @ G) (open_rec_vars open_rec_trm 0 (z#zs) t) (open_rec_vars open_rec_typ 0 (z#zs) T')"
    by blast+
  have J: "map (ren_def ?r) ds = ds" using F by (auto intro!: map_idI intro: ren_same_def)
  from ren_ty_defs[OF P(1), of H ?r] ty_rename(1)[OF names_subst_outside M P(2)] F R J show ?thesis
    by (auto simp: ren_same_typ ren_same_trm)
qed

inductive_cases ctor_init_inv: "well_committed_lit G d (lit_con Ts is0 T ds t)"

lemma ctor_init_inst:
  assumes LIT: "well_committed_lit G d (lit_con Ts is0 T ds t)"
    and E: "env_le G H" "init_map id d {||} D {||}"
    and A: "list_all2 (\<lambda>y S. ty_trm H (trm_var (avar_f y)) S) ys (typs_to_list Ts)"
    and I: "list_all2 (\<lambda>y i. init_var D V y i) ys is0"
    and X: "ty_trm H (trm_var (avar_f x)) (open_rec_vars open_rec_typ 0 (x#ys) T)" "init_var D V x free"
  shows "(\<exists>i. well_init H D V (open_rec_vars open_rec_trm 0 (x#ys) t) i) \<and>
    has_effs (open_rec_vars open_rec_trm 0 (x#ys) t) (def_eff x ds)"
proof -
  from LIT obtain L i where D0:
    "length is0 = length (typs_to_list Ts)"
    "\<forall>z zs. length zs = length (typs_to_list Ts) \<longrightarrow> fresh L (Suc (length zs)) (z # zs) \<longrightarrow>
       has_effs (open_rec_vars open_rec_trm 0 (z#zs) t) (def_eff z ds)"
    "\<forall>z zs. length zs = length (typs_to_list Ts) \<longrightarrow> fresh L (Suc (length zs)) (z # zs) \<longrightarrow>
       well_init (ctor_ctx z zs T Ts @ G)
         ((z,free) # singles (rev zs) (rev is0) @ d) (fset_of_list zs |\<union>| {|z|})
         (open_rec_vars open_rec_trm 0 (z#zs) t) i"
    by (cases rule: ctor_init_inv) (auto simp: ctor_ctx_def)
  let ?V = "env_dom G |\<union>| env_dom d |\<union>| ctxt_fv G |\<union>| fv_typs Ts |\<union>| fv_typ T |\<union>| fv_trm t |\<union>| fv_list fv_def ds"
  obtain z zs where Z: "length zs = length ys" "fresh (L |\<union>| ?V) (Suc (length zs)) (z # zs)"
    using fresh_exists[of "Suc (length ys)" "L |\<union>| ?V"] by (auto simp: length_Suc_conv)
  let ?r = "names_subst (z#zs) (x#ys)"
  let ?P = "ctor_ctx z zs T Ts"
  let ?Q = "(z,free) # singles (rev zs) (rev is0)"
  have B: "length zs = length (typs_to_list Ts)" "length zs = length is0" using A Z D0(1) by (simp_all add: list_all2_lengthD)
  have R: "map ?r (z#zs) = x#ys" using Z by (intro names_subst_range) (auto simp: fresh_iff)
  have F: "fixes_on ?r ?V" using Z by (intro names_subst_on) (auto simp: fresh_iff fset_inter_empty_iff)
  have F': "fixes_on ?r (fv_typ T |\<union>| fv_typs Ts)" using F by simp
  have M0: "ty_map ?r G H" using F by (auto intro: ctx_base_map[OF E(1)])
  have M: "ty_map ?r (?P @ G) H" by (rule ctor_typ_map[OF M0 R F' B(1) A X(1)])
  have M1: "init_map ?r d {||} D {||}"
    using E(2) F env_dom_iff[of _ d] unfolding init_map_def fixes_on_def
    by (fastforce elim: init_var.cases intro: init_var.init_var_commit dest: init_var_commit_inv)
  have Q: "?Q = zip (z#zs) (free#is0)" using B(2) by (simp add: singles_rev)
  from R have R': "?r z = x" "map ?r zs = ys" by simp_all
  have AI: "list_all2 (\<lambda>y i. init_var D V y i) (map ?r (z#zs)) (free#is0)"
    using I X(2) by (simp add: R')
  have M2: "init_map ?r (?Q @ d) (fset_of_list zs |\<union>| {|z|}) D V"
    using init_map_zip[OF M1 _ AI] B(2) by (simp add: Q funion_commute)
  have LIC: "fresh L (Suc (length zs)) (z#zs)" using Z(2) by (simp add: fresh_iff)
  have P:
     "has_effs (open_rec_vars open_rec_trm 0 (z#zs) t) (def_eff z ds)"
     "well_init (?P @ G) (?Q @ d) (fset_of_list zs |\<union>| {|z|}) (open_rec_vars open_rec_trm 0 (z#zs) t) i"
    using D0(2)[rule_format, OF B(1) LIC] D0(3)[rule_format, OF B(1) LIC]
    by simp_all
  have J: "map (ren_def ?r) ds = ds" using F by (auto intro!: map_idI intro: ren_same_def)
  from R have ZX: "?r z = x" by simp
  from has_effs_rename[OF P(1) names_subst_outside[of "z#zs" "x#ys"]] init_rename(3)[OF names_subst_outside M M2 P(2)] F R J ZX
  show ?thesis by (auto simp: ren_same_trm)
qed

lemma init_lit_decomp:
  "well_init G d V (trm_lit S l t) i \<Longrightarrow>
   well_committed_lit G d l \<and> (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow>
     well_init ((x,S)#G) ((x,committed)#d) V (open_rec_trm 0 x t) i)"
  by (auto elim!: init_lit_inv commit_lit_inv intro: init_intros(13))

lemma eff_lit_decomp:
  "eff_trm (trm_lit S l t) e \<Longrightarrow> \<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> eff_trm (open_rec_trm 0 x t) e"
  by (cases rule: eff_lit_inv) (auto intro: eff_trm.eff_ignore)

lemma inert_inits_cons:
  "inert_inits d \<Longrightarrow> i = free \<or> i = committed \<Longrightarrow> inert_inits ((x,i)#d)"
  by (auto simp: inert_inits_def split: if_splits)

lemma preserve_lit:
  assumes C: "ty_config G d ees es (cfg (trm_lit S l t) fs h) U"
    and X: "x |\<notin>| env_dom h"
  shows "ty_config ((x,S)#G) ((x,committed)#d) ees es (cfg (open_rec_trm 0 x t) fs ((x,item_lit l)#h)) U"
proof -
  let ?H = "(x,S)#G"
  let ?D = "(x,committed)#d"
  let ?h = "(x,item_lit l)#h"
  from C obtain ee ee0 e e0 es0 T i where
    A: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) fs T i (e # es0) U"
       "ty_trm G (trm_lit S l t) T" "eff_trm (trm_lit S l t) e0"
       "well_init G d (env_dom ee) (trm_lit S l t) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" "ees = ee # ee0" "es = (e0 @ e) # es0"
    by (cases rule: config_inv) blast
  note CH = free_sub_heaps_committed[OF A(4)]
  with X have F: "x |\<notin>| env_dom G" "x |\<notin>| env_dom d" by (auto simp: well_committed_heap_def)
  note E = env_le_fresh[OF F(1), of S] env_le_fresh[OF F(2), of committed]
  from ty_lit_decomp[OF A(6)] obtain L where T:
    "ty_lit G l S" "\<forall>z. z |\<notin>| L \<longrightarrow> ty_trm ((z,S)#G) (open_rec_trm 0 z t) T" by blast
  from init_lit_decomp[OF A(8)] obtain L' where I:
    "well_committed_lit G d l" "\<forall>z. z |\<notin>| L' \<longrightarrow>
      well_init ((z,S)#G) ((z,committed)#d) (env_dom ee) (open_rec_trm 0 z t) i" by blast
  have IN: "inert ?H" "inert_inits ?D"
    using inert.inert_all[OF A(1) literal_inert[OF T(1)] F(1)] inert_inits_cons[OF A(2), of committed x]
    by simp_all
  have V: "ty_trm ?H (trm_var (avar_f x)) S"
    by (auto intro: ty_intros(1))
  have H: "heap_correspond ?H ?h"
    by (intro heap_correspond_extend[OF A(3) X] ty_item_s.ty_item_lit_s) (auto intro: ty_weak(2)[OF T(1) E(1)])
  have "well_committed_lit ?H ?D l" by (intro init_weak(2)[OF E(1) _ I(1)] init_map_id[OF E(2)]) simp
  then have W: "well_committed_heap ?H ?D ?h"
    by (intro committed_heap_extend[OF CH X]) (auto intro: committed_heap_item.committed_heap_lit)
  have FS: "free_sub_heaps ?H ?D ?h (ee # ee0)"
    by (rule free_sub_heaps_extend[OF A(4) env_le_fresh[OF X] E(2) W])
  have K: "ty_stack ?H ?D (ee # ee0) fs T i (e # es0) U" by (rule stack_weak[OF A(5) E])
  from eff_lit_decomp[OF A(7)] obtain L'' where B:
    "\<forall>z. z |\<notin>| L'' \<longrightarrow> eff_trm (open_rec_trm 0 z t) e0" by blast
  have M: "init_map id d (env_dom ee) ?D (env_dom ee)" by (intro init_map_id[OF E(2)]) simp
  have X0: "init_var ?D (env_dom ee) x committed" by (auto intro: init_var.init_var_commit)
  have J: "well_init ?H ?D (env_dom ee) (open_rec_trm 0 x t) i"
    by (rule init_open_fixed[where V'="\<lambda>_. env_dom ee", OF I(2) E(1) V M X0]) simp
  from ty_config.ty_config_c[OF IN H FS K ty_open_fixed[OF T(2) E(1) V] eff_open_fixed[OF B] J A(9)]
    A(10,11) show ?thesis by simp
qed

lemma init_new_decomp:
  assumes W: "well_init G d V (trm_new (avar_f c) (map avar_f ys)) i"
    and IN: "inert G" and C: "binds c (typ_con Ts is0 U) G"
    and A: "length ys = length is0"
  shows "binds c committed d \<and>
    ((i = free \<and> list_all2 (\<lambda>y j. init_var d V y j) ys is0) \<or>
     (i = committed \<and> list_all2 (\<lambda>y j. init_var d W' y j) ys is0))"
proof -
  from W have ALT: "(i=committed \<and> well_committed G d (trm_new (avar_f c) (map avar_f ys))) \<or>
    (i=free \<and> (\<exists>Ts' is' T. well_committed G d (trm_var (avar_f c)) \<and>
      ty_trm G (trm_var (avar_f c)) (typ_con Ts' is' T) \<and> well_inits G d V (map avar_f ys) is'))"
    by (cases rule: init_new_inv) auto
  from ALT show ?thesis
  proof (elim disjE conjE exE)
    assume I: "i=committed" and W': "well_committed G d (trm_new (avar_f c) (map avar_f ys))"
    from W' obtain Ts' is' T where B:
      "well_committed G d (trm_var (avar_f c))"
      "ty_trm G (trm_var (avar_f c)) (typ_con Ts' is' T)" "all_comm_unspec is'"
      "well_committed_avars G d (map avar_f ys)" by (cases rule: commit_new_inv) auto
    from variable_con[OF IN B(2)] C have "is' = is0" by simp
    with B(3) have "all_comm_unspec is0" by simp
    from commit_avars_to_init[OF A this commit_avars_pointwise[OF B(4)], of W'] I B(1)
    show ?thesis by (auto elim!: commit_var_inv)
  next
    fix Ts' is' T
    assume I: "i=free" and B:
      "well_committed G d (trm_var (avar_f c))"
      "ty_trm G (trm_var (avar_f c)) (typ_con Ts' is' T)" "well_inits G d V (map avar_f ys) is'"
    from variable_con[OF IN B(2)] C have "is'=is0" by simp
    then show ?thesis using I B(1) init_avars_pointwise[OF B(3)] by (auto elim!: commit_var_inv)
  qed
qed

lemma init_args_extend:
  "list_all2 (\<lambda>y j. init_var d V y j) ys is0 \<Longrightarrow> env_le d D \<Longrightarrow> V |\<subseteq>| W
   \<Longrightarrow> list_all2 (\<lambda>y j. init_var D W y j) ys is0"
  by (induction rule: list_all2_induct) (auto intro: init_var_le)

lemma ty_args_extend:
  "list_all2 (\<lambda>y S. ty_trm G (trm_var (avar_f y)) S) ys ts \<Longrightarrow> env_le G H
   \<Longrightarrow> list_all2 (\<lambda>y S. ty_trm H (trm_var (avar_f y)) S) ys ts"
  by (induction rule: list_all2_induct) (auto intro: ty_weak(1))

lemma new_effs_owner:
  "(y,a) |\<in>| fset_of_list (heap_defs_effs x ds) \<Longrightarrow> y=x"
  by (induction x ds rule: heap_defs_effs.induct) auto

lemma extend_region:
  assumes F: "free_sub_heap ee h d" and X: "x |\<notin>| env_dom ee"
    and H: "binds x (item_obj T ds) h" "binds x free d" "heap_defs_points_to ds = {||}"
  shows "free_sub_heap ((x,heap_defs_effs x ds)#ee) h d"
proof (unfold free_sub_heap_def, intro allI impI)
  let ?ee = "(x,heap_defs_effs x ds)#ee"
  fix z es assume B: "binds z es ?ee"
  show "(\<forall>y a. (y,a) |\<in>| fset_of_list es \<longrightarrow> y=z) \<and>
      (\<exists>it. binds z it h \<and> free_heap_item d ?ee z it)"
  proof (cases "z=x")
    case True
    with B H have "free_heap_defs d ?ee z ds" "es = heap_defs_effs x ds"
      by (auto simp: free_heap_defs_def)
    with H(1) True show ?thesis by (auto intro: free_heap_item.free_heap_obj dest: new_effs_owner[simplified fset_of_list_elem])
  next
    case False
    from False B have "binds z es ee" by simp
    with F obtain it where H0: "binds z it h" "free_heap_item d ee z it"
      "\<forall>y a. (y,a) |\<in>| fset_of_list es \<longrightarrow> y=z"
      unfolding free_sub_heap_def by blast
    from H0(2) obtain U ds0 where I: "it = item_obj U ds0" "free_heap_defs d ee z ds0"
      by (cases rule: free_heap_item.cases) auto
    have "free_heap_defs d ?ee z ds0" using False I(2) by (auto simp: free_heap_defs_def)
    then have Z: "free_heap_item d ?ee z it" unfolding I(1) by (rule free_heap_item.free_heap_obj)
    show ?thesis using H0(1,3) Z by (intro conjI exI[of _ it]) assumption+
  qed
qed

lemma corr_add:
  assumes "eff_ctx_corr_one ee e" "fset_of_list b = fset_of_list b0"
  shows "eff_ctx_corr_one ((x,b)#ee) (b0 @ e)"
  using assms unfolding eff_ctx_corr_one_def by (auto split: if_splits)

lemma record_open_vars:
  "record_typ T ls \<Longrightarrow> record_typ (open_rec_vars open_rec_typ k xs T) ls"
  by (induction xs arbitrary: T k) (auto intro: record_open)

lemma preserve_new:
  assumes C: "ty_config G d ees es (cfg (trm_new (avar_f c) avs) fs h) U"
    and H: "x |\<notin>| env_dom h"
    and B: "binds c (item_lit (lit_con Ts is0 T ds t)) h"
    and N: "length ys = length (typs_to_list Ts)" "vars_of_avars ys avs"
  defines "V \<equiv> typ_bnd (open_rec_vars open_rec_typ 1 ys T)"
    and "ds' \<equiv> open_rec_vars (open_rec_list open_rec_heap_def) 0 (x#ys) (heap_defs_of_defs ds)"
    and "t' \<equiv> open_rec_vars open_rec_trm 0 (x#ys) t"
  shows "\<exists>D ees' es'. ty_config ((x,V)#G) D ees' es'
    (cfg t' (frame_ret x # fs) ((x,item_obj (open_rec_vars open_rec_typ 1 ys T) ds')#h)) U"
proof -
  let ?H = "(x,V)#G"
  let ?D = "(x,free)#d"
  let ?h = "(x,item_obj (open_rec_vars open_rec_typ 1 ys T) ds')#h"
  from C obtain ee ee0 e e0 es0 S i where
    A: "inert G" "inert_inits d" "heap_correspond G h" "free_sub_heaps G d h (ee # ee0)"
       "ty_stack G d (ee # ee0) fs S i (e # es0) U"
       "ty_trm G (trm_new (avar_f c) avs) S" "eff_trm (trm_new (avar_f c) avs) e0"
       "well_init G d (env_dom ee) (trm_new (avar_f c) avs) i"
       "eff_ctx_corr (ee # ee0) ((e0 @ e) # es0)" by (cases rule: config_inv) blast
  from direct_type_exists[OF A(6)] obtain S0 where D0: "direct_type G (trm_new (avar_f c) avs) S0" "subtyp G S0 S"
    by auto
  from D0(1) obtain Ts0 init0 T0 xs where T0:
    "ty_trm G (trm_var (avar_f c)) (typ_con Ts0 init0 T0)" "ty_avars G avs Ts0"
    "vars_of_avars xs avs" "S0 = typ_bnd (open_rec_vars open_rec_typ 1 xs T0)"
    by (cases rule: direct_new) auto
  note G0 = variable_con[OF A(1) T0(1)]
  from heap_correspond_item[OF A(3) G0] G0 B have L0:
    "ty_lit G (lit_con Ts is0 T ds t) (typ_con Ts0 init0 T0)"
    by (cases rule: item_ty_inv) auto
  have LS: "Ts0 = Ts \<and> init0 = is0 \<and> T0 = T"
    using L0 by (cases rule: lit_con_inv) auto
  have L: "ty_lit G (lit_con Ts is0 T ds t) (typ_con Ts is0 T)"
    "Ts0 = Ts" "init0 = is0" "T0 = T" using LS L0 by auto
  have CC: "binds c (typ_con Ts is0 T) G" using G0 L by simp
  have inj: "inj avar_f" by (intro injI) simp
  have XC: "xs = ys" using vars_map[OF T0(3)] vars_map[OF N(2)] inj by simp
  from A(8) have DC: "binds c committed d" by (auto elim!: init_new_inv commit_new_inv commit_var_inv)
  note CH = free_sub_heaps_committed[OF A(4)]
  from CH B DC have CL: "well_committed_lit G d (lit_con Ts is0 T ds t)"
    unfolding well_committed_heap_def by (blast elim: committed_lit_inv)
  from CL N have NL: "length ys = length is0" by (auto elim!: ctor_init_inv)
  from CH H have F: "x |\<notin>| env_dom G" "x |\<notin>| env_dom d" by (auto simp: well_committed_heap_def)
  note E = env_le_fresh[OF F(1), of V] env_le_fresh[OF F(2), of free]
  have T1: "ty_trm ?H (trm_var (avar_f x)) V" by (auto intro: ty_intros(1))
  have T2: "ty_trm ?H (trm_var (avar_f x)) (open_rec_vars open_rec_typ 0 (x#ys) T)"
    using ty_intros(9)[of ?H x "open_rec_vars open_rec_typ 1 ys T"] T1
    by (simp only: V_def opened_ctor_self)
  have SS: "subtyp G V S" using D0(2) T0(4) L XC by (simp add: V_def)
  have TX: "ty_trm ?H (trm_var (avar_f x)) S" by (rule ty_intros(11)[OF T1 ty_weak(3)[OF SS E(1)]])
  have AR0: "list_all2 (\<lambda>y S. ty_trm G (trm_var (avar_f y)) S) ys (typs_to_list Ts)"
    using T0(2) vars_map[OF N(2)] L(2) by (auto intro: ty_avars_pointwise)
  have AR: "list_all2 (\<lambda>y S. ty_trm ?H (trm_var (avar_f y)) S) ys (typs_to_list Ts)"
    by (rule ty_args_extend[OF AR0 E(1)])
  from ctor_type_inst[OF L(1) E(1) AR T2] obtain S' where HT0:
    "ty_trm ?H t' S'"
    "ty_defs def_label ty_def ?H (open_rec_vars (open_rec_list open_rec_def) 0 (x#ys) ds)
      (open_rec_vars open_rec_typ 0 (x#ys) T)"
    unfolding t'_def by blast
  have HT: "ty_defs heap_def_label ty_heap_def ?H ds' (open_rec_typ 0 x (open_rec_vars open_rec_typ 1 ys T))"
    unfolding ds'_def by (rule opened_heap_defs_type[OF HT0(2)])
  from literal_inert[OF L(1)] have "record_type T" by (cases rule: inert_typ.cases) auto
  then obtain ls where "record_typ T ls" unfolding record_type_def by blast
  from record_open_vars[OF this, of 1 ys] have "record_type (open_rec_vars open_rec_typ 1 ys T)"
    unfolding record_type_def by blast
  then have IV: "inert_typ V" unfolding V_def by (rule inert_typ.inert_typ_bnd)
  have IN: "inert ?H" "inert_inits ?D"
    using inert.inert_all[OF A(1) IV F(1)] inert_inits_cons[OF A(2), of free x] by simp_all
  have GX: "binds x (typ_bnd (open_rec_vars open_rec_typ 1 ys T)) ?H"
    by (simp add: V_def)
  have HX: "binds x (item_obj (open_rec_vars open_rec_typ 1 ys T) ds') ?h" by simp
  have HP: "heap_correspond ?H ?h"
    by (rule heap_correspond_extend[OF A(3) H ty_item_s.ty_item_obj_s[OF GX HX HT]])
  have WC: "well_committed_heap ?H ?D ?h" by (intro committed_heap_extend[OF CH H]) simp
  have FS: "free_sub_heaps ?H ?D ?h (ee # ee0)"
    by (rule free_sub_heaps_extend[OF A(4) env_le_fresh[OF H] E(2) WC])
  have K: "ty_stack ?H ?D (ee # ee0) fs S i (e # es0) U"
    by (rule stack_weak[OF A(5) E])
  have C0: "eff_ctx_corr (ee # ee0) (e # es0)" using A(7,9) by (auto elim!: eff_new_inv)
  have FF: "free_sub_heap ee ?h ?D" "free_sub_heaps ?H ?D ?h ee0"
    "all_notin (env_dom ee) (list_dom_union ee0)" using FS by (auto elim!: free_heaps_cons_inv)
  have FR: "x |\<notin>| env_dom ee" "x |\<notin>| list_dom_union ee0"
    using effect_doms_heap[OF A(4)] H by (auto simp: fsubset_iff)
  let ?b = "heap_defs_effs x ds'"
  have BE: "?b = def_eff x ds" "heap_defs_points_to ds' = {||}"
    unfolding ds'_def by (rule heap_defs_created)+
  have ID: "init_map id d {||} ?D {||}" by (intro init_map_id E(2)) simp
  have W: "well_init G d (env_dom ee) (trm_new (avar_f c) (map avar_f ys)) i"
    using A(8) vars_map[OF N(2)] by simp
  have J0: "(i=free \<and> list_all2 (\<lambda>y j. init_var d (env_dom ee) y j) ys is0) \<or>
    (i=committed \<and> list_all2 (\<lambda>y j. init_var d {||} y j) ys is0)"
    using init_new_decomp[OF W A(1) CC NL, of "{||}"] by blast
  from J0 show ?thesis
  proof (rule disjE)
    assume J: "i = free \<and> list_all2 (\<lambda>y j. init_var d (env_dom ee) y j) ys is0"
    let ?ee = "(x,?b)#ee"
    have IA: "list_all2 (\<lambda>y j. init_var ?D (env_dom ?ee) y j) ys is0"
      using J by (auto intro!: init_args_extend[OF _ E(2)] simp: fsubset_iff)
    have IX: "init_var ?D (env_dom ?ee) x free" by (auto intro: init_var.init_var_free)
    have CI: "(\<exists>j. well_init ?H ?D (env_dom ?ee) t' j) \<and> has_effs t' (def_eff x ds)"
      unfolding t'_def by (rule ctor_init_inst[OF CL E(1) ID AR IA T2 IX])
    from CI[THEN conjunct1] obtain j where IQ: "well_init ?H ?D (env_dom ?ee) t' j" by blast
    from CI[THEN conjunct2, unfolded has_effs_def] obtain b0 where EQ:
      "eff_trm t' b0" "fset_of_list (def_eff x ds) = fset_of_list b0" by blast
    have EQ': "fset_of_list ?b = fset_of_list b0" using EQ(2) by (simp only: BE(1))
    note Q = IQ EQ(1) EQ'
    have R0: "free_sub_heap ?ee ?h ?D"
      by (rule extend_region[OF FF(1) FR(1)]) (simp_all add: BE(2))
    have R1: "free_sub_heaps ?H ?D ?h (?ee # ee0)"
      using FF(2,3) FR(2) R0 by (auto simp: all_notin_def intro: free_sub_heaps.intros)
    have K': "ty_stack ?H ?D (EP # ee0) fs S free (e # es0) U" if "env_dom ee |\<subseteq>| env_dom EP" for EP
      using K J that by (auto intro: stack_scope)
    have KP: "ty_stack ?H ?D (?ee # ee0) (frame_ret x # fs) S' j (e # es0) U"
      by (intro ty_stack.ty_stack_ret_free[OF K' TX well_init_var_iff[THEN iffD2, OF IX]]) (auto simp: fsubset_iff)
    have CO: "eff_ctx_corr (?ee # ee0) ((b0 @ e) # es0)"
      using C0 Q(3) by (auto elim!: eff_corr_cons_inv intro: eff_ctx_corr.eff_ctx_corr_cons corr_add)
    from ty_config.ty_config_c[OF IN HP R1 KP HT0(1) Q(2,1) CO] show ?thesis by blast
  next
    assume J: "i = committed \<and> list_all2 (\<lambda>y j. init_var d {||} y j) ys is0"
    let ?ee = "[(x,?b)]"
    have IA: "list_all2 (\<lambda>y j. init_var ?D (env_dom ?ee) y j) ys is0"
      using J by (auto intro!: init_args_extend[OF _ E(2)] simp: fsubset_iff)
    have IX: "init_var ?D (env_dom ?ee) x free" by (auto intro: init_var.init_var_free)
    have CI: "(\<exists>j. well_init ?H ?D (env_dom ?ee) t' j) \<and> has_effs t' (def_eff x ds)"
      unfolding t'_def by (rule ctor_init_inst[OF CL E(1) ID AR IA T2 IX])
    from CI[THEN conjunct1] obtain j where IQ: "well_init ?H ?D (env_dom ?ee) t' j" by blast
    from CI[THEN conjunct2, unfolded has_effs_def] obtain b0 where EQ:
      "eff_trm t' b0" "fset_of_list (def_eff x ds) = fset_of_list b0" by blast
    have EQ': "fset_of_list ?b = fset_of_list b0" using EQ(2) by (simp only: BE(1))
    note Q = IQ EQ(1) EQ'
    have EMPTY: "free_sub_heap [] ?h ?D" by (simp add: free_sub_heap_def)
    have R0: "free_sub_heap ?ee ?h ?D"
      using extend_region[OF EMPTY, of x "open_rec_vars open_rec_typ 1 ys T" ds'] BE(2) by simp
    have R1: "free_sub_heaps ?H ?D ?h (?ee # ee # ee0)"
      using FS FR R0 by (auto simp: all_notin_def intro: free_sub_heaps.intros)
    have KC: "ty_stack ?H ?D (ee # ee0) fs S committed (e # es0) U" using K J by simp
    have KP: "ty_stack ?H ?D (?ee # ee # ee0) (frame_ret x # fs) S' j ([] # e # es0) U"
      by (rule ty_stack.ty_stack_ret_committed[OF KC TX well_init_var_iff[THEN iffD2, OF IX]])
    have EC0: "eff_ctx_corr_one [] []" by (simp add: eff_ctx_corr_one_def)
    have EC: "eff_ctx_corr_one ?ee (b0 @ [])" by (rule corr_add[OF EC0 Q(3)])
    from ty_config.ty_config_c[OF IN HP R1 KP HT0(1) Q(2,1) eff_ctx_corr.eff_ctx_corr_cons[OF C0 EC]]
    show ?thesis by blast
  qed
qed

section \<open>Preservation\<close>

theorem preservation:
 "ty_config g d ees es c u \<Longrightarrow> red c c' \<Longrightarrow>
  (\<exists>g' d' ees' es'. ty_config (g' @ g) d' ees' es' c' u)"
proof -
  assume H: "ty_config g d ees es c u" and R: "red c c'"
  from R H show "\<exists>g' d' ees' es'. ty_config (g' @ g) d' ees' es' c' u"
  proof (induction rule: red.induct)
    case red_sel
    then show ?case by (metis append_Nil preserve_sel)
  next
    case red_asn
    then show ?case by (metis append_Nil preserve_asn)
  next
    case red_app
    then show ?case by (metis append_Nil preserve_app)
  next
    case (red_let_lit x hp T l t fs)
    then have "ty_config ((x,T)#g) ((x,committed)#d) ees es
      (cfg (open_rec_trm 0 x t) fs ((x,item_lit l)#hp)) u"
      by (intro preserve_lit) auto
    then show ?case by (intro exI[of _ "[(x,T)]"]) auto
  next
    case (red_new x hp ys ds cid Ts is0 T t avs fs)
    then have "\<exists>D E ES. ty_config ((x,typ_bnd (open_rec_vars open_rec_typ 1 ys T))#g) D E ES
      (cfg (open_rec_vars open_rec_trm 0 (x#ys) t) (frame_ret x#fs)
        ((x,item_obj (open_rec_vars open_rec_typ 1 ys T)
           (open_rec_vars (open_rec_list open_rec_heap_def) 0 (x#ys) (heap_defs_of_defs ds)))#hp)) u"
      by (intro preserve_new) auto
    then show ?case by (intro exI[of _ "[(x,typ_bnd (open_rec_vars open_rec_typ 1 ys T))]"]) auto
  next
    case red_return
    then show ?case by (metis append_Nil preserve_return)
  next
    case red_let_var
    then show ?case by (metis append_Nil preserve_let_var)
  next
    case red_let_sta
    then show ?case by (metis append_Nil preserve_let_sta)
  qed
qed

declare fset_of_list_elem[simp del] fset_of_list_map[simp]

section \<open>Progress\<close>

theorem progress:
 "ty_config g d ees es (cfg t s h) T \<Longrightarrow>
  answer (cfg t s h) \<or> (\<exists>s' h' t'. red (cfg t s h) (cfg t' s' h'))"
proof -
  assume C: "ty_config g d ees es (cfg t s h) T"
  from C obtain ee ees0 i T0 where
    I: "inert g" and H: "heap_correspond g h"
    and F: "free_sub_heaps g d h (ee # ees0)"
    and K: "ty_trm g t T0" and W: "well_init g d (env_dom ee) t i"
    by (cases rule: ty_config.cases) blast
  from top_term_shapes[OF K] consider
      (var) x where "t = trm_var (avar_f x)"
    | (app) x z S U where "t = trm_app (avar_f x) (avar_f z)"
        "ty_trm g (trm_var (avar_f x)) (typ_all S U)"
    | (new) x avs Ts is0 U xs where "t = trm_new (avar_f x) avs"
        "ty_trm g (trm_var (avar_f x)) (typ_con Ts is0 U)" "ty_avars g avs Ts" "vars_of_avars xs avs"
    | (sel) x a S U where "t = trm_sel (avar_f x) a"
        "ty_trm g (trm_var (avar_f x)) (typ_rcd (dec_trm a S U))"
    | (asn) x a y S U where "t = trm_asn (avar_f x) a (avar_f y)"
        "ty_trm g (trm_var (avar_f x)) (typ_rcd (dec_trm a S U))"
    | (let_term) S t0 u where "t = trm_let S t0 u"
    | (lit_term) S l u where "t = trm_lit S l u"
    by (elim disjE exE conjE; metis)
  then show "answer (cfg t s h) \<or> (\<exists>s' h' t'. red (cfg t s h) (cfg t' s' h'))"
  proof cases
    case var
    then show ?thesis using progress_var by simp
  next
    case app
    from heap_fun_exists[OF I H app(2)] app(1) show ?thesis
      by (blast intro: red.red_app)
  next
    case new
    then show ?thesis using progress_new[OF I H new(2-4)] by simp
  next
    case (sel x a S U)
    with W have "well_init g d (env_dom ee) (trm_sel (avar_f x) a) i" by simp
    from progress_sel[OF I H free_sub_heaps_committed[OF F] sel(2) this] sel(1)
    show ?thesis by simp
  next
    case asn
    then show ?thesis using progress_asn[OF I H asn(2)] by simp
  next
    case let_term
    then show ?thesis by (blast intro: red.red_let_sta)
  next
    case lit_term
    obtain x where "x |\<notin>| env_dom h" using fresh_nat[of "env_dom h"] by blast
    with lit_term show ?thesis by (blast intro: red.red_let_lit)
  qed
qed
end
