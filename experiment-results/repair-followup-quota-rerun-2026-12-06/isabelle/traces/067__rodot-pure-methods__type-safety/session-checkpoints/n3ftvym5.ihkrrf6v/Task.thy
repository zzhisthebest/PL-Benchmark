theory Task
  imports Rodot_Typing
begin
inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"

section \<open>Auxiliary typing\<close>

text \<open>A world records the principal type assigned to each allocated heap location.
  Sets of typing facts allow a binder to be instantiated with a location already in use.\<close>

type_synonym world = "var \<Rightarrow> typ option"
type_synonym facts = "(var \<times> typ) set"

fun dec_label :: "dec \<Rightarrow> label" where
  "dec_label (dec_typ l S T) = label_typ l"
| "dec_label (dec_fld l S T) = label_fld l"
| "dec_label (dec_met l C A R) = label_met l"

fun member_sig :: "typ \<Rightarrow> label \<Rightarrow> dec option" where
  "member_sig (typ_rcd D) l = (if dec_label D = l then Some D else None)"
| "member_sig (typ_and S T) l = (case member_sig T l of None \<Rightarrow> member_sig S l | Some D \<Rightarrow> Some D)"
| "member_sig _ l = None"

definition signature :: "world \<Rightarrow> var \<Rightarrow> label \<Rightarrow> dec option" where
  "signature W x l = (case W x of None \<Rightarrow> None | Some T \<Rightarrow> member_sig T l)"

fun exact_member :: "world \<Rightarrow> var \<Rightarrow> typ_label \<Rightarrow> typ option" where
  "exact_member W x (typ_label_refcap c) = Some typ_bot"
| "exact_member W x (typ_label_normal l) =
     (case signature W x (label_typ (typ_label_normal l)) of Some (dec_typ k S T) \<Rightarrow> Some T | _ \<Rightarrow> None)"

definition world_ext where "world_ext W W' \<longleftrightarrow> (\<forall>x T. W x = Some T \<longrightarrow> W' x = Some T)"
definition heap_facts where "heap_facts W = {(x,T). W x = Some T}"

abbreviation cap where "cap S T \<equiv> typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S T)"
abbreviation open2T where "open2T a x T \<equiv> open_rec_typ 0 a (open_rec_typ 1 x T)"
abbreviation open2t where "open2t a x t \<equiv> open_rec_trm 0 a (open_rec_trm 1 x t)"

lemma signature_ext:
  "world_ext W W' \<Longrightarrow> signature W x l = Some D \<Longrightarrow> signature W' x l = Some D"
  by (auto simp: world_ext_def signature_def split: option.splits)

lemma exact_member_ext:
  "world_ext W W' \<Longrightarrow> exact_member W x l = Some T \<Longrightarrow> exact_member W' x l = Some T"
  by (cases l) (auto dest: signature_ext split: option.splits dec.splits)

inductive sv :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> var \<Rightarrow> typ \<Rightarrow> bool"
and sb :: "bool \<Rightarrow> bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool" where
  sv_fact: "(x,T) \<in> G \<Longrightarrow> sv B W G x T"
| sv_recI: "sv B W G x (open_rec_typ 0 x T) \<Longrightarrow> sv B W G x (typ_bnd T)"
| sv_recE: "sv B W G x (typ_bnd T) \<Longrightarrow> sv B W G x (open_rec_typ 0 x T)"
| sv_and: "sv B W G x S \<Longrightarrow> sv B W G x T \<Longrightarrow> sv B W G x (typ_and S T)"
| sv_sub: "sv B W G x S \<Longrightarrow> sb B False W G S T \<Longrightarrow> sv B W G x T"
| sb_top: "sb B q W G S typ_top"
| sb_bot: "sb B q W G typ_bot T"
| sb_refl: "sb B q W G T T"
| sb_trans: "sb B q W G S T \<Longrightarrow> sb B q W G T U \<Longrightarrow> sb B q W G S U"
| sb_andL: "sb B q W G (typ_and S T) S"
| sb_andR: "sb B q W G (typ_and S T) T"
| sb_andI: "sb B q W G U S \<Longrightarrow> sb B q W G U T \<Longrightarrow> sb B q W G U (typ_and S T)"
| sb_orL: "sb B q W G S (typ_or S T)"
| sb_orR: "sb B q W G T (typ_or S T)"
| sb_orE: "sb B q W G S U \<Longrightarrow> sb B q W G T U \<Longrightarrow> sb B q W G (typ_or S T) U"
| sb_fld: "sb B q W G S2 S1 \<Longrightarrow> sb B q W G T1 T2 \<Longrightarrow> sb B q W G (typ_rcd (dec_fld l S1 T1)) (typ_rcd (dec_fld l S2 T2))"
| sb_typ: "(\<forall>a. sb B q W G (open_rec_typ 0 a S2) (open_rec_typ 0 a S1)) \<Longrightarrow> (\<forall>a. sb B q W G (open_rec_typ 0 a T1) (open_rec_typ 0 a T2)) \<Longrightarrow> sb B q W G (typ_rcd (dec_typ l S1 T1)) (typ_rcd (dec_typ l S2 T2))"
| sb_selL: "sv B W G x (typ_rcd (dec_typ l S T)) \<Longrightarrow> sb B False W G (typ_sel (avar_f x) l (avar_f a)) (open_rec_typ 0 a T)"
| sb_selR: "sv B W G x (typ_rcd (dec_typ l S T)) \<Longrightarrow> sb B False W G (open_rec_typ 0 a S) (typ_sel (avar_f x) l (avar_f a))"
| sb_exactL: "exact_member W x l = Some T \<Longrightarrow> sb B q W G (typ_sel (avar_f x) l (avar_f a)) (open_rec_typ 0 a T)"
| sb_exactR: "exact_member W x l = Some T \<Longrightarrow> sb B q W G (open_rec_typ 0 a T) (typ_sel (avar_f x) l (avar_f a))"
| sb_fun: "sb B False W G S2 S1 \<Longrightarrow> (\<forall>a. sb B False W (insert (a,S2) G) (open_rec_typ 0 a T1) (open_rec_typ 0 a T2)) \<Longrightarrow> sb B q W G (typ_fun S1 T1) (typ_fun S2 T2)"
| sb_met: "sb B False W G A2 A1 \<Longrightarrow> (\<forall>a. sb B False W (insert (a,A2) G) (open_rec_typ 0 a C2) (open_rec_typ 0 a C1)) \<Longrightarrow> (\<forall>a x. sb B False W (insert (x,open_rec_typ 0 a C2) (insert (a,A2) G)) (open2T a x R1) (open2T a x R2)) \<Longrightarrow> sb B q W G (typ_rcd (dec_met l C1 A1 R1)) (typ_rcd (dec_met l C2 A2 R2))"
| sb_typ_and: "sb B q W G (typ_and (typ_rcd (dec_typ l S1 T1)) (typ_rcd (dec_typ l S2 T2))) (typ_rcd (dec_typ l (typ_or S1 S2) (typ_and T1 T2)))"
| sb_dist: "sb B q W G (typ_and S (typ_or T U)) (typ_or (typ_and S T) (typ_and S U))"
| sb_nc_bnd: "sb B q W G typ_nocap (typ_bnd T)"
| sb_nc_typ: "sb B q W G typ_nocap (typ_rcd (dec_typ (typ_label_normal l) S T))"
| sb_nc_fld: "sb B q W G typ_nocap (typ_rcd (dec_fld l S T))"
| sb_nc_met: "sb B q W G typ_nocap (typ_rcd (dec_met l C A R))"
| sb_nc_fun: "sb B q W G typ_nocap (typ_fun S T)"
| sb_split: "B \<Longrightarrow> sb B q W G typ_top (typ_or typ_nocap (cap S T))"
| sb_split0: "sb B q W G typ_top (typ_or typ_nocap (cap typ_bot typ_bot))"
| sb_nc_cap: "\<not> B \<Longrightarrow> sb B q W G (typ_and typ_nocap (cap typ_bot typ_bot)) typ_bot"
| sb_cap: "sb B q W G typ_top (cap typ_bot T)"

inductive st :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> trm \<Rightarrow> typ \<Rightarrow> bool"
and sl :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> lit \<Rightarrow> typ \<Rightarrow> bool"
and sd :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> var \<Rightarrow> decl \<Rightarrow> dec \<Rightarrow> bool"
and ss :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> var \<Rightarrow> defs \<Rightarrow> typ \<Rightarrow> bool" where
  st_var: "sv B W G x T \<Longrightarrow> st B W G (trm_var (avar_f x)) T"
| st_apply: "sv B W G x (typ_fun S T) \<Longrightarrow> sv B W G a S \<Longrightarrow> st B W G (trm_apply (avar_f x) (avar_f a)) (open_rec_typ 0 a T)"
| st_read: "sv B W G x (typ_rcd (dec_fld l S T)) \<Longrightarrow> st B W G (trm_read (avar_f x) l) T"
| st_write: "sv B W G x (typ_rcd (dec_fld l S T)) \<Longrightarrow> sv B W G a S \<Longrightarrow> st B W G (trm_write (avar_f x) l (avar_f a)) T"
| st_call: "sv B W G x (typ_rcd (dec_met l C A R)) \<Longrightarrow> sv B W G a A \<Longrightarrow> sv B W G x (open_rec_typ 0 a C) \<Longrightarrow> st B W G (trm_call (avar_f x) l (avar_f a)) (open2T a x R)"
| st_let: "st B W G t S \<Longrightarrow> (\<forall>x. st B W (insert (x,S) G) (open_rec_trm 0 x u) T) \<Longrightarrow> st B W G (trm_let t u) T"
| st_lit: "sl B W G l S \<Longrightarrow> (\<forall>x. st B W (insert (x,S) G) (open_rec_trm 0 x u) T) \<Longrightarrow> st B W G (trm_lit l u) T"
| st_sub: "st B W G t S \<Longrightarrow> sb B False W G S T \<Longrightarrow> st B W G t T"
| sl_fun: "(\<forall>x. st B W (insert (x,S) G) (open_rec_trm 0 x t) (open_rec_typ 0 x T)) \<Longrightarrow> sl B W G (lit_fun S t) (typ_fun S T)"
| sl_obj: "(\<forall>x. ss B W (insert (x,open_rec_typ 0 x T) G) x (open_rec_defs 0 x ds) (open_rec_typ 0 x T)) \<Longrightarrow> sl B W G (lit_obj T ds) (typ_and (typ_bnd T) (if m then cap typ_bot typ_bot else typ_top))"
| sd_typ: "sd B W G x (def_typ (typ_label_normal l) T) (dec_typ (typ_label_normal l) T T)"
| sd_fld: "sv B W G a T \<Longrightarrow> sd B W G x (def_fld l (avar_f a)) (dec_fld l T T)"
| sd_met: "(\<forall>a. st B W (insert (x,open_rec_typ 0 a C) (insert (a,A) G)) (open2t a x t) (open2T a x R)) \<Longrightarrow> sd B W G x (def_met l t) (dec_met l C A R)"
| ss_one: "sd B W G x d D \<Longrightarrow> ss B W G x (defs_cons defs_nil d) (typ_rcd D)"
| ss_cons: "ss B W G x ds S \<Longrightarrow> sd B W G x d D \<Longrightarrow> defs_hasnt ds (def_label d) \<Longrightarrow> ss B W G x (defs_cons ds d) (typ_and S (typ_rcd D))"


lemma world_ext_refl [simp]: "world_ext W W"
  by (simp add: world_ext_def)

lemma facts_insert_mono: "G \<subseteq> H \<Longrightarrow> insert a G \<subseteq> insert a H"
  by blast

lemma sv_sb_mono:
  "sv B W G x T \<Longrightarrow> world_ext W V \<Longrightarrow> G \<subseteq> H \<Longrightarrow> sv B V H x T"
  "sb B q W G S T \<Longrightarrow> world_ext W V \<Longrightarrow> G \<subseteq> H \<Longrightarrow> sb B q V H S T"
proof (induction arbitrary: V H and V H rule: sv_sb.inducts)
  case sv_fact
  then show ?case by (blast intro: sv_sb.sv_fact )
next
  case sv_recI
  then show ?case by (blast intro: sv_sb.sv_recI )
next
  case sv_recE
  then show ?case by (blast intro: sv_sb.sv_recE )
next
  case sv_and
  then show ?case by (blast intro: sv_sb.sv_and )
next
  case sv_sub
  then show ?case by (blast intro: sv_sb.sv_sub )
next
  case sb_top
  then show ?case by (blast intro: sv_sb.sb_top )
next
  case sb_bot
  then show ?case by (blast intro: sv_sb.sb_bot )
next
  case sb_refl
  then show ?case by (blast intro: sv_sb.sb_refl )
next
  case sb_trans
  then show ?case by (blast intro: sv_sb.sb_trans )
next
  case sb_andL
  then show ?case by (blast intro: sv_sb.sb_andL )
next
  case sb_andR
  then show ?case by (blast intro: sv_sb.sb_andR )
next
  case sb_andI
  then show ?case by (blast intro: sv_sb.sb_andI )
next
  case sb_orL
  then show ?case by (blast intro: sv_sb.sb_orL )
next
  case sb_orR
  then show ?case by (blast intro: sv_sb.sb_orR )
next
  case sb_orE
  then show ?case by (blast intro: sv_sb.sb_orE )
next
  case sb_fld
  then show ?case by (blast intro: sv_sb.sb_fld )
next
  case sb_typ
  then show ?case by (blast intro: sv_sb.sb_typ )
next
  case sb_selL
  then show ?case by (blast intro: sv_sb.sb_selL )
next
  case sb_selR
  then show ?case by (blast intro: sv_sb.sb_selR )
next
  case sb_exactL
  then show ?case by (blast intro: sv_sb.sb_exactL facts_insert_mono exact_member_ext)
next
  case sb_exactR
  then show ?case by (blast intro: sv_sb.sb_exactR facts_insert_mono exact_member_ext)
next
  case sb_fun
  then show ?case
    apply (intro sv_sb.sb_fun allI)
    by (metis facts_insert_mono exact_member_ext)+
next
  case sb_met
  then show ?case
    apply (intro sv_sb.sb_met allI)
    by (metis facts_insert_mono exact_member_ext)+
next
  case sb_typ_and
  then show ?case by (blast intro: sv_sb.sb_typ_and )
next
  case sb_dist
  then show ?case by (blast intro: sv_sb.sb_dist )
next
  case sb_nc_bnd
  then show ?case by (blast intro: sv_sb.sb_nc_bnd )
next
  case sb_nc_typ
  then show ?case by (blast intro: sv_sb.sb_nc_typ )
next
  case sb_nc_fld
  then show ?case by (blast intro: sv_sb.sb_nc_fld )
next
  case sb_nc_met
  then show ?case by (blast intro: sv_sb.sb_nc_met )
next
  case sb_nc_fun
  then show ?case by (blast intro: sv_sb.sb_nc_fun )
next
  case sb_split
  then show ?case by (blast intro: sv_sb.sb_split )
next
  case sb_split0
  then show ?case by (blast intro: sv_sb.sb_split0 )
next
  case sb_nc_cap
  then show ?case by (blast intro: sv_sb.sb_nc_cap )
next
  case sb_cap
  then show ?case by (blast intro: sv_sb.sb_cap )
qed


lemma facts_entail_insert:
  "(\<forall>x T. (x,T) \<in> G \<longrightarrow> sv B W H x T) \<Longrightarrow>
    \<forall>x T. (x,T) \<in> insert a G \<longrightarrow> sv B W (insert a H) x T"
  by (cases a) (auto intro: sv_sb.sv_fact sv_sb_mono(1)[OF _ world_ext_refl subset_insertI])

definition facts_entail where
  "facts_entail B W G H \<longleftrightarrow> (\<forall>x T. (x,T) \<in> G \<longrightarrow> sv B W H x T)"

lemma facts_entailD:
  "facts_entail B W G H \<Longrightarrow> (x,T) \<in> G \<Longrightarrow> sv B W H x T"
  by (auto simp: facts_entail_def)

lemma facts_entail_insert_core:
  "facts_entail B W G H \<Longrightarrow> facts_entail B W (insert a G) (insert a H)"
  by (simp add: facts_entail_def facts_entail_insert)

lemma sv_sb_entail_core:
  "sv B W G x T \<Longrightarrow> world_ext W V \<Longrightarrow> facts_entail B V G H \<Longrightarrow> sv B V H x T"
  "sb B q W G S T \<Longrightarrow> world_ext W V \<Longrightarrow> facts_entail B V G H \<Longrightarrow> sb B q V H S T"
proof (induction arbitrary: V H and V H rule: sv_sb.inducts)
  case sv_fact
  then show ?case by (blast intro: facts_entailD)
next
  case sv_recI
  then show ?case by (blast intro: sv_sb.sv_recI )
next
  case sv_recE
  then show ?case by (blast intro: sv_sb.sv_recE )
next
  case sv_and
  then show ?case by (blast intro: sv_sb.sv_and )
next
  case sv_sub
  then show ?case by (blast intro: sv_sb.sv_sub )
next
  case sb_top
  then show ?case by (blast intro: sv_sb.sb_top )
next
  case sb_bot
  then show ?case by (blast intro: sv_sb.sb_bot )
next
  case sb_refl
  then show ?case by (blast intro: sv_sb.sb_refl )
next
  case sb_trans
  then show ?case by (blast intro: sv_sb.sb_trans )
next
  case sb_andL
  then show ?case by (blast intro: sv_sb.sb_andL )
next
  case sb_andR
  then show ?case by (blast intro: sv_sb.sb_andR )
next
  case sb_andI
  then show ?case by (blast intro: sv_sb.sb_andI )
next
  case sb_orL
  then show ?case by (blast intro: sv_sb.sb_orL )
next
  case sb_orR
  then show ?case by (blast intro: sv_sb.sb_orR )
next
  case sb_orE
  then show ?case by (blast intro: sv_sb.sb_orE )
next
  case sb_fld
  then show ?case by (blast intro: sv_sb.sb_fld )
next
  case sb_typ
  then show ?case by (blast intro: sv_sb.sb_typ )
next
  case sb_selL
  then show ?case by (blast intro: sv_sb.sb_selL )
next
  case sb_selR
  then show ?case by (blast intro: sv_sb.sb_selR )
next
  case sb_exactL
  then show ?case by (blast intro: sv_sb.sb_exactL facts_entail_insert_core exact_member_ext)
next
  case sb_exactR
  then show ?case by (blast intro: sv_sb.sb_exactR facts_entail_insert_core exact_member_ext)
next
  case sb_fun
  then show ?case
    apply (intro sv_sb.sb_fun allI)
    by (metis facts_entail_insert_core exact_member_ext)+
next
  case sb_met
  then show ?case
    apply (intro sv_sb.sb_met allI)
    by (metis facts_entail_insert_core exact_member_ext)+
next
  case sb_typ_and
  then show ?case by (blast intro: sv_sb.sb_typ_and )
next
  case sb_dist
  then show ?case by (blast intro: sv_sb.sb_dist )
next
  case sb_nc_bnd
  then show ?case by (blast intro: sv_sb.sb_nc_bnd )
next
  case sb_nc_typ
  then show ?case by (blast intro: sv_sb.sb_nc_typ )
next
  case sb_nc_fld
  then show ?case by (blast intro: sv_sb.sb_nc_fld )
next
  case sb_nc_met
  then show ?case by (blast intro: sv_sb.sb_nc_met )
next
  case sb_nc_fun
  then show ?case by (blast intro: sv_sb.sb_nc_fun )
next
  case sb_split
  then show ?case by (blast intro: sv_sb.sb_split )
next
  case sb_split0
  then show ?case by (blast intro: sv_sb.sb_split0 )
next
  case sb_nc_cap
  then show ?case by (blast intro: sv_sb.sb_nc_cap )
next
  case sb_cap
  then show ?case by (blast intro: sv_sb.sb_cap )
qed


lemma st_entail_core:
  "st B W G t T \<Longrightarrow> world_ext W V \<Longrightarrow> facts_entail B V G H \<Longrightarrow> st B V H t T"
  "sl B W G l T \<Longrightarrow> world_ext W V \<Longrightarrow> facts_entail B V G H \<Longrightarrow> sl B V H l T"
  "sd B W G x d D \<Longrightarrow> world_ext W V \<Longrightarrow> facts_entail B V G H \<Longrightarrow> sd B V H x d D"
  "ss B W G x ds T \<Longrightarrow> world_ext W V \<Longrightarrow> facts_entail B V G H \<Longrightarrow> ss B V H x ds T"
proof (induction arbitrary: V H and V H and V H and V H rule: st_sl_sd_ss.inducts)
  case st_var
  then show ?case by (blast intro: st_sl_sd_ss.st_var facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case st_apply
  then show ?case by (blast intro: st_sl_sd_ss.st_apply facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case st_read
  then show ?case by (blast intro: st_sl_sd_ss.st_read facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case st_write
  then show ?case by (blast intro: st_sl_sd_ss.st_write facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case st_call
  then show ?case by (blast intro: st_sl_sd_ss.st_call facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case st_let
  then show ?case
    apply (intro st_sl_sd_ss.st_let allI)
    apply (blast 5)
    by (metis facts_entail_insert_core)+
next
  case st_lit
  then show ?case
    apply (intro st_sl_sd_ss.st_lit allI)
    apply (blast 5)
    by (metis facts_entail_insert_core)+
next
  case st_sub
  then show ?case by (blast intro: st_sl_sd_ss.st_sub facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case sl_fun
  then show ?case
    apply (intro st_sl_sd_ss.sl_fun allI)
    by (metis facts_entail_insert_core)+
next
  case sl_obj
  then show ?case
    apply (intro st_sl_sd_ss.sl_obj allI)
    by (metis facts_entail_insert_core)+
next
  case sd_typ
  then show ?case by (blast intro: st_sl_sd_ss.sd_typ facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case sd_fld
  then show ?case by (blast intro: st_sl_sd_ss.sd_fld facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case sd_met
  then show ?case
    apply (intro st_sl_sd_ss.sd_met allI)
    by (metis facts_entail_insert_core)+
next
  case ss_one
  then show ?case by (blast intro: st_sl_sd_ss.ss_one facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
next
  case ss_cons
  then show ?case by (blast intro: st_sl_sd_ss.ss_cons facts_entail_insert_core sv_sb_entail_core(1) sv_sb_entail_core(2))
qed


lemmas sv_sb_entail = sv_sb_entail_core[unfolded facts_entail_def]
lemmas st_entail = st_entail_core[unfolded facts_entail_def]

lemma st_mono:
  "st B W G t T \<Longrightarrow> world_ext W V \<Longrightarrow> G \<subseteq> H \<Longrightarrow> st B V H t T"
  by (blast intro: st_entail(1) sv_fact)

lemma facts_use:
  "sv B W G x S \<Longrightarrow> \<forall>y T. (y,T) \<in> insert (x,S) G \<longrightarrow> sv B W G y T"
  by (auto intro: sv_sb.sv_fact)

lemma sv_domain:
  "sv B W G x T \<Longrightarrow> \<exists>S. (x,S) \<in> G"
  by (induction rule: sv_sb.inducts(1)) auto

lemma tight_as_sub:
  "sv B W G x T \<Longrightarrow> True"
  "sb B q W G S T \<Longrightarrow> sb B False W G S T"
  by (induction rule: sv_sb.inducts) (auto intro: sv_sb.intros)


section \<open>Renaming free variables\<close>

fun rn_avar :: "(var \<Rightarrow> var) \<Rightarrow> avar \<Rightarrow> avar" where
  "rn_avar r (avar_b i) = avar_b i"
| "rn_avar r (avar_f x) = avar_f (r x)"

lemma rn_avar_open [simp]:
  "rn_avar r (open_rec_avar k x a) = open_rec_avar k (r x) (rn_avar r a)"
  by (cases a) auto

lemma rn_avar_cong:
  "(\<forall>x. x |\<in>| fv_avar a \<longrightarrow> r x = s x) \<Longrightarrow> rn_avar r a = rn_avar s a"
  by (cases a) auto
fun rn_typ :: "(var \<Rightarrow> var) \<Rightarrow> typ \<Rightarrow> typ"
and rn_dec :: "(var \<Rightarrow> var) \<Rightarrow> dec \<Rightarrow> dec" where
  "rn_typ r (typ_top) = typ_top"
| "rn_typ r (typ_bot) = typ_bot"
| "rn_typ r (typ_rcd a0) = typ_rcd (rn_dec r a0)"
| "rn_typ r (typ_and a0 a1) = typ_and (rn_typ r a0) (rn_typ r a1)"
| "rn_typ r (typ_or a0 a1) = typ_or (rn_typ r a0) (rn_typ r a1)"
| "rn_typ r (typ_sel a0 a1 a2) = typ_sel (rn_avar r a0) a1 (rn_avar r a2)"
| "rn_typ r (typ_bnd a0) = typ_bnd (rn_typ r a0)"
| "rn_typ r (typ_fun a0 a1) = typ_fun (rn_typ r a0) (rn_typ r a1)"
| "rn_typ r (typ_nocap) = typ_nocap"
| "rn_dec r (dec_typ a0 a1 a2) = dec_typ a0 (rn_typ r a1) (rn_typ r a2)"
| "rn_dec r (dec_fld a0 a1 a2) = dec_fld a0 (rn_typ r a1) (rn_typ r a2)"
| "rn_dec r (dec_met a0 a1 a2 a3) = dec_met a0 (rn_typ r a1) (rn_typ r a2) (rn_typ r a3)"

lemma rn_typ_open [simp]:
  "rn_typ r (open_rec_typ n0 x t0) = open_rec_typ n0 (r x) (rn_typ r t0)"
  "rn_dec r (open_rec_dec n1 x t1) = open_rec_dec n1 (r x) (rn_dec r t1)"
  by (induction r t0 and r t1 arbitrary: n0 and n1 rule: rn_typ_rn_dec.induct) auto

lemma rn_typ_cong:
  "(\<forall>x. x |\<in>| fv_typ t0 \<longrightarrow> r x = s x) \<Longrightarrow> rn_typ r t0 = rn_typ s t0"
  "(\<forall>x. x |\<in>| fv_dec t1 \<longrightarrow> r x = s x) \<Longrightarrow> rn_dec r t1 = rn_dec s t1"
  by (induction r t0 and r t1 rule: rn_typ_rn_dec.induct) (auto intro: rn_avar_cong)

fun rn_trm :: "(var \<Rightarrow> var) \<Rightarrow> trm \<Rightarrow> trm"
and rn_lit :: "(var \<Rightarrow> var) \<Rightarrow> lit \<Rightarrow> lit"
and rn_def :: "(var \<Rightarrow> var) \<Rightarrow> decl \<Rightarrow> decl"
and rn_defs :: "(var \<Rightarrow> var) \<Rightarrow> defs \<Rightarrow> defs" where
  "rn_trm r (trm_var a0) = trm_var (rn_avar r a0)"
| "rn_trm r (trm_read a0 a1) = trm_read (rn_avar r a0) a1"
| "rn_trm r (trm_apply a0 a1) = trm_apply (rn_avar r a0) (rn_avar r a1)"
| "rn_trm r (trm_let a0 a1) = trm_let (rn_trm r a0) (rn_trm r a1)"
| "rn_trm r (trm_lit a0 a1) = trm_lit (rn_lit r a0) (rn_trm r a1)"
| "rn_trm r (trm_write a0 a1 a2) = trm_write (rn_avar r a0) a1 (rn_avar r a2)"
| "rn_trm r (trm_call a0 a1 a2) = trm_call (rn_avar r a0) a1 (rn_avar r a2)"
| "rn_lit r (lit_fun a0 a1) = lit_fun (rn_typ r a0) (rn_trm r a1)"
| "rn_lit r (lit_obj a0 a1) = lit_obj (rn_typ r a0) (rn_defs r a1)"
| "rn_def r (def_typ a0 a1) = def_typ a0 (rn_typ r a1)"
| "rn_def r (def_fld a0 a1) = def_fld a0 (rn_avar r a1)"
| "rn_def r (def_met a0 a1) = def_met a0 (rn_trm r a1)"
| "rn_defs r (defs_nil) = defs_nil"
| "rn_defs r (defs_cons a0 a1) = defs_cons (rn_defs r a0) (rn_def r a1)"

lemma rn_trm_open [simp]:
  "rn_trm r (open_rec_trm n0 x t0) = open_rec_trm n0 (r x) (rn_trm r t0)"
  "rn_lit r (open_rec_lit n1 x t1) = open_rec_lit n1 (r x) (rn_lit r t1)"
  "rn_def r (open_rec_def n2 x t2) = open_rec_def n2 (r x) (rn_def r t2)"
  "rn_defs r (open_rec_defs n3 x t3) = open_rec_defs n3 (r x) (rn_defs r t3)"
  by (induction r t0 and r t1 and r t2 and r t3 arbitrary: n0 and n1 and n2 and n3 rule: rn_trm_rn_lit_rn_def_rn_defs.induct) auto

lemma rn_trm_cong:
  "(\<forall>x. x |\<in>| fv_trm t0 \<longrightarrow> r x = s x) \<Longrightarrow> rn_trm r t0 = rn_trm s t0"
  "(\<forall>x. x |\<in>| fv_lit t1 \<longrightarrow> r x = s x) \<Longrightarrow> rn_lit r t1 = rn_lit s t1"
  "(\<forall>x. x |\<in>| fv_def t2 \<longrightarrow> r x = s x) \<Longrightarrow> rn_def r t2 = rn_def s t2"
  "(\<forall>x. x |\<in>| fv_defs t3 \<longrightarrow> r x = s x) \<Longrightarrow> rn_defs r t3 = rn_defs s t3"
  by (induction r t0 and r t1 and r t2 and r t3 rule: rn_trm_rn_lit_rn_def_rn_defs.induct) (auto intro: rn_avar_cong rn_typ_cong)


section \<open>Exact member bounds\<close>

text \<open>A true second argument to subtyping uses exact member lookup.
  Translating to this form gives the declaration witnesses needed by the machine.\<close>

definition fun_step where
  "fun_step B W G X Y \<longleftrightarrow>
    (case X of (S1,T1) \<Rightarrow> case Y of (S2,T2) \<Rightarrow>
     sb B False W G S2 S1 \<and>
     (\<forall>a. sb B False W (insert (a,S2) G) (open_rec_typ 0 a T1) (open_rec_typ 0 a T2)))"

definition met_step where
  "met_step B W G X Y \<longleftrightarrow>
    (case X of (C1,A1,R1) \<Rightarrow> case Y of (C2,A2,R2) \<Rightarrow>
     sb B False W G A2 A1 \<and>
     (\<forall>a. sb B False W (insert (a,A2) G) (open_rec_typ 0 a C2) (open_rec_typ 0 a C1)) \<and>
     (\<forall>a x. sb B False W (insert (x,open_rec_typ 0 a C2) (insert (a,A2) G))
                    (open2T a x R1) (open2T a x R2)))"

lemma fun_step_extend:
  "rtranclp (fun_step B W G) X (S1,T1) \<Longrightarrow>
   sb B False W G S2 S1 \<Longrightarrow>
   (\<forall>a. sb B False W (insert (a,S2) G) (open_rec_typ 0 a T1) (open_rec_typ 0 a T2)) \<Longrightarrow>
   rtranclp (fun_step B W G) X (S2,T2)"
  by (erule rtranclp.rtrancl_into_rtrancl) (simp add: fun_step_def)

lemma met_step_extend:
  "rtranclp (met_step B W G) X (C1,A1,R1) \<Longrightarrow>
   sb B False W G A2 A1 \<Longrightarrow>
   (\<forall>a. sb B False W (insert (a,A2) G) (open_rec_typ 0 a C2) (open_rec_typ 0 a C1)) \<Longrightarrow>
   (\<forall>a x. sb B False W (insert (x,open_rec_typ 0 a C2) (insert (a,A2) G))
                   (open2T a x R1) (open2T a x R2)) \<Longrightarrow>
   rtranclp (met_step B W G) X (C2,A2,R2)"
  by (erule rtranclp.rtrancl_into_rtrancl) (simp add: met_step_def)

text \<open>The first interpretation checks ordinary members. The second checks capability
  bounds. Recursive types connect the two interpretations at the same location.\<close>

fun atom_ok :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool" where
  "atom_ok B W G x b (typ_rcd (dec_typ l S T)) =
    (if b = (case l of typ_label_normal _ \<Rightarrow> False | _ \<Rightarrow> True) then
      (\<exists>U. exact_member W x l = Some U \<and>
       (\<forall>a. sb B True W G (open_rec_typ 0 a S) (open_rec_typ 0 a U) \<and>
            sb B True W G (open_rec_typ 0 a U) (open_rec_typ 0 a T))) else True)"
| "atom_ok B W G x b (typ_rcd (dec_fld l S T)) =
    (b \<or> (\<exists>U. signature W x (label_fld l) = Some (dec_fld l U U) \<and>
           sb B True W G S U \<and> sb B True W G U T))"
| "atom_ok B W G x b (typ_rcd (dec_met l C A R)) =
    (b \<or> (\<exists>C' A' R'. signature W x (label_met l) = Some (dec_met l C' A' R') \<and>
      rtranclp (met_step B W G) (C',A',R') (C,A,R)))"
| "atom_ok B W G x b (typ_fun S T) =
    (b \<or> (\<exists>S' T'. W x = Some (typ_fun S' T') \<and> rtranclp (fun_step B W G) (S',T') (S,T)))"
| "atom_ok B W G x b _ = False"

inductive holds :: "bool \<Rightarrow> world \<Rightarrow> facts \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool" where
  hold_top: "holds B W G x b typ_top"
| hold_nc: "B \<Longrightarrow> holds B W G x True typ_nocap"
| hold_rcd: "atom_ok B W G x b (typ_rcd D) \<Longrightarrow> holds B W G x b (typ_rcd D)"
| hold_fun: "atom_ok B W G x b (typ_fun S T) \<Longrightarrow> holds B W G x b (typ_fun S T)"
| hold_and: "holds B W G x b S \<Longrightarrow> holds B W G x b T \<Longrightarrow> holds B W G x b (typ_and S T)"
| hold_orL: "holds B W G x b S \<Longrightarrow> holds B W G x b (typ_or S T)"
| hold_orR: "holds B W G x b T \<Longrightarrow> holds B W G x b (typ_or S T)"
| hold_bnd0: "holds B W G x False (open_rec_typ 0 x T) \<Longrightarrow> holds B W G x True (open_rec_typ 0 x T) \<Longrightarrow> holds B W G x False (typ_bnd T)"
| hold_bnd1: "holds B W G x True (typ_bnd T)"
| hold_sel: "exact_member W y l = Some T \<Longrightarrow> holds B W G x b (open_rec_typ 0 a T) \<Longrightarrow> holds B W G x b (typ_sel (avar_f y) l (avar_f a))"

inductive_simps
  hold_bot [simp]: "holds B W G x b typ_bot" and
  hold_nc_iff [simp]: "holds B W G x b typ_nocap" and
  hold_rcd_iff [simp]: "holds B W G x b (typ_rcd D)" and
  hold_fun_iff [simp]: "holds B W G x b (typ_fun S T)" and
  hold_and_iff [simp]: "holds B W G x b (typ_and S T)" and
  hold_or_iff [simp]: "holds B W G x b (typ_or S T)" and
  hold_bnd_iff [simp]: "holds B W G x b (typ_bnd T)" and
  hold_sel_iff [simp]: "holds B W G x b (typ_sel (avar_f y) l (avar_f a))"

lemma hold_inhabits_sub:
  "sv B W G xv Tv \<Longrightarrow> True"
  "sb B q W G S T \<Longrightarrow> q \<Longrightarrow> holds B W G x b S \<Longrightarrow> holds B W G x b T"
proof (induction rule: sv_sb.inducts)
  case sv_fact
  then show ?case by (auto intro: holds.intros)
next
  case sv_recI
  then show ?case by (auto intro: holds.intros)
next
  case sv_recE
  then show ?case by (auto intro: holds.intros)
next
  case sv_and
  then show ?case by (auto intro: holds.intros)
next
  case sv_sub
  then show ?case by (auto intro: holds.intros)
next
  case sb_top
  then show ?case by (auto intro: holds.intros)
next
  case sb_bot
  then show ?case by (auto intro: holds.intros)
next
  case sb_refl
  then show ?case by (auto intro: holds.intros)
next
  case sb_trans
  then show ?case by (auto intro: holds.intros)
next
  case sb_andL
  then show ?case by (auto intro: holds.intros)
next
  case sb_andR
  then show ?case by (auto intro: holds.intros)
next
  case sb_andI
  then show ?case by (auto intro: holds.intros)
next
  case sb_orL
  then show ?case by (auto intro: holds.intros)
next
  case sb_orR
  then show ?case by (auto intro: holds.intros)
next
  case sb_orE
  then show ?case by (auto intro: holds.intros)
next
  case sb_fld
  then show ?case by (auto intro: sv_sb.sb_trans)
next
  case sb_typ
  then show ?case by (auto split: typ_label.splits; blast intro: sv_sb.sb_trans)
next
  case sb_selL
  then show ?case by (auto intro: holds.intros)
next
  case sb_selR
  then show ?case by (auto intro: holds.intros)
next
  case sb_exactL
  then show ?case by (auto intro: holds.intros)
next
  case sb_exactR
  then show ?case by (auto intro: holds.intros)
next
  case sb_fun
  then show ?case by (auto; blast intro: fun_step_extend)
next
  case sb_met
  then show ?case by (auto; blast intro: met_step_extend)
next
  case sb_typ_and
  then show ?case by (auto split: typ_label.splits; blast intro: sv_sb.sb_orE sv_sb.sb_andI)
next
  case sb_dist
  then show ?case by (auto intro: holds.intros)
next
  case sb_nc_bnd
  then show ?case by (auto intro: holds.intros)
next
  case sb_nc_typ
  then show ?case by (auto intro: holds.intros)
next
  case sb_nc_fld
  then show ?case by (auto intro: holds.intros)
next
  case sb_nc_met
  then show ?case by (auto intro: holds.intros)
next
  case sb_nc_fun
  then show ?case by (auto intro: holds.intros)
next
  case sb_split
  then show ?case by (cases b; auto intro: holds.intros)
next
  case sb_split0
  then show ?case by (cases b; auto intro: holds.intros sb_refl)
next
  case sb_nc_cap
  then show ?case by (auto intro: holds.intros)
next
  case sb_cap
  then show ?case by (cases b; auto intro: sv_sb.sb_refl sb_bot)
qed


lemma exact_bound:
  assumes "\<forall>b. holds B W G x b (typ_rcd (dec_typ l S T))"
  shows "\<exists>U. exact_member W x l = Some U \<and>
     (\<forall>a. sb B True W G (open_rec_typ 0 a S) (open_rec_typ 0 a U) \<and>
          sb B True W G (open_rec_typ 0 a U) (open_rec_typ 0 a T))"
proof (cases l)
  case (typ_label_normal k)
  then show ?thesis using assms[rule_format, of False] by simp
next
  case (typ_label_refcap k)
  then show ?thesis using assms[rule_format, of True] by simp
qed

lemma tight_sel_left:
  "(\<And>b. holds B W G x b (typ_rcd (dec_typ l S T))) \<Longrightarrow>
    sb B True W G (typ_sel (avar_f x) l (avar_f a)) (open_rec_typ 0 a T)"
  using exact_bound by (metis sb_trans sb_exactL)

lemma tight_sel_right:
  "(\<And>b. holds B W G x b (typ_rcd (dec_typ l S T))) \<Longrightarrow>
    sb B True W G (open_rec_typ 0 a S) (typ_sel (avar_f x) l (avar_f a))"
  using exact_bound by (metis sb_trans sb_exactR)

definition facts_hold where
  "facts_hold B W G \<longleftrightarrow> (\<forall>x T b. (x,T) \<in> G \<longrightarrow> holds B W G x b T)"

lemma tight_sound:
  "sv B W G x T \<Longrightarrow> facts_hold B W G \<Longrightarrow> holds B W G x b T"
  "sb B q W G S T \<Longrightarrow> facts_hold B W G \<Longrightarrow> sb B True W G S T"
proof (induction arbitrary: b and rule: sv_sb.inducts)
  case sv_fact
  then show ?case by (auto simp: facts_hold_def)
next
  case sv_recI
  then show ?case by (cases b; auto)
next
  case sv_recE
  then show ?case by (metis hold_bnd_iff)
next
  case sv_and
  then show ?case by (auto)
next
  case sv_sub
  then show ?case by (blast intro: hold_inhabits_sub(2))
next
  case sb_top
  then show ?case by (blast intro: sv_sb.sb_top)
next
  case sb_bot
  then show ?case by (blast intro: sv_sb.sb_bot)
next
  case sb_refl
  then show ?case by (blast intro: sv_sb.sb_refl)
next
  case sb_trans
  then show ?case by (blast intro: sv_sb.sb_trans)
next
  case sb_andL
  then show ?case by (blast intro: sv_sb.sb_andL)
next
  case sb_andR
  then show ?case by (blast intro: sv_sb.sb_andR)
next
  case sb_andI
  then show ?case by (blast intro: sv_sb.sb_andI)
next
  case sb_orL
  then show ?case by (blast intro: sv_sb.sb_orL)
next
  case sb_orR
  then show ?case by (blast intro: sv_sb.sb_orR)
next
  case sb_orE
  then show ?case by (blast intro: sv_sb.sb_orE)
next
  case sb_fld
  then show ?case by (blast intro: sv_sb.sb_fld)
next
  case sb_typ
  then show ?case by (blast intro: sv_sb.sb_typ)
next
  case sb_selL
  then show ?case by (blast intro: tight_sel_left)
next
  case sb_selR
  then show ?case by (blast intro: tight_sel_right)
next
  case sb_exactL
  then show ?case by (blast intro: sv_sb.sb_exactL)
next
  case sb_exactR
  then show ?case by (blast intro: sv_sb.sb_exactR)
next
  case sb_fun
  then show ?case by (blast intro: sv_sb.sb_fun)
next
  case sb_met
  then show ?case by (blast intro: sv_sb.sb_met)
next
  case sb_typ_and
  then show ?case by (blast intro: sv_sb.sb_typ_and)
next
  case sb_dist
  then show ?case by (blast intro: sv_sb.sb_dist)
next
  case sb_nc_bnd
  then show ?case by (blast intro: sv_sb.sb_nc_bnd)
next
  case sb_nc_typ
  then show ?case by (blast intro: sv_sb.sb_nc_typ)
next
  case sb_nc_fld
  then show ?case by (blast intro: sv_sb.sb_nc_fld)
next
  case sb_nc_met
  then show ?case by (blast intro: sv_sb.sb_nc_met)
next
  case sb_nc_fun
  then show ?case by (blast intro: sv_sb.sb_nc_fun)
next
  case sb_split
  then show ?case by (blast intro: sv_sb.sb_split)
next
  case sb_split0
  then show ?case by (blast intro: sv_sb.sb_split0)
next
  case sb_nc_cap
  then show ?case by (blast intro: sv_sb.sb_nc_cap)
next
  case sb_cap
  then show ?case by (blast intro: sv_sb.sb_cap)
qed


lemma sb_discharge:
  "sb B q W (insert (a,A) G) S T \<Longrightarrow> sv B W G a A \<Longrightarrow> sb B q W G S T"
  by (rule sv_sb_entail(2)[OF _ world_ext_refl]) (assumption, rule facts_use)

lemma sb_discharge_two:
  "sb B q W (insert (x,C) (insert (a,A) G)) S T \<Longrightarrow>
   sv B W G a A \<Longrightarrow> sv B W G x C \<Longrightarrow> sb B q W G S T"
  by (rule sb_discharge[OF sb_discharge]) (assumption, erule sv_sb_mono(1)[OF _ world_ext_refl subset_insertI], assumption)

lemma st_discharge:
  "st B W (insert (a,A) G) t T \<Longrightarrow> sv B W G a A \<Longrightarrow> st B W G t T"
  by (rule st_entail(1)[OF _ world_ext_refl]) (assumption, rule facts_use)

lemma st_discharge_two:
  "st B W (insert (x,C) (insert (a,A) G)) t T \<Longrightarrow>
   sv B W G a A \<Longrightarrow> sv B W G x C \<Longrightarrow> st B W G t T"
  by (rule st_discharge[OF st_discharge]) (assumption, erule sv_sb_mono(1)[OF _ world_ext_refl subset_insertI], assumption)

lemma fun_chain_apply:
  assumes "rtranclp (fun_step B W G) X Y"
    "\<And>S T. X = (S,T) \<Longrightarrow> sv B W G a S \<Longrightarrow> st B W G t (open_rec_typ 0 a T)"
    "Y = (A,R)" "sv B W G a A"
  shows "st B W G t (open_rec_typ 0 a R)"
  using assms
proof (induction arbitrary: A R rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step Y Z)
  obtain S T where "Y = (S,T)" by (cases Y)
  with step have "sb B False W G A S"
    "sb B False W (insert (a,A) G) (open_rec_typ 0 a T) (open_rec_typ 0 a R)"
    by (auto simp: fun_step_def)
  with step \<open>Y = (S,T)\<close> show ?case
    by (blast intro: sv_sb.sv_sub sb_discharge st_sub)
qed

lemma met_chain_call:
  assumes "rtranclp (met_step B W G) X Y"
    "\<And>C A R. X = (C,A,R) \<Longrightarrow> sv B W G a A \<Longrightarrow> sv B W G x (open_rec_typ 0 a C) \<Longrightarrow>
      st B W G t (open2T a x R)"
    "Y = (C,A,R)" "sv B W G a A" "sv B W G x (open_rec_typ 0 a C)"
  shows "st B W G t (open2T a x R)"
  using assms
proof (induction arbitrary: C A R rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step Y Z)
  obtain C' A' R' where Y: "Y = (C',A',R')" by (cases Y) auto
  with step have A: "sb B False W G A A'"
    and C: "sb B False W (insert (a,A) G) (open_rec_typ 0 a C) (open_rec_typ 0 a C')"
    and R: "sb B False W (insert (x,open_rec_typ 0 a C) (insert (a,A) G))
           (open2T a x R') (open2T a x R)"
    by (auto simp: met_step_def)
  from step have "st B W G t (open2T a x R')"
    by (blast intro: sv_sb.sv_sub sb_discharge[OF C] A Y)
  with step R show ?case
    by (blast intro: st_sl_sd_ss.st_sub sb_discharge_two)
qed

section \<open>Translation of the supplied typing rules\<close>

fun cls_avar where
  "cls_avar k x (avar_b i) = avar_b i"
| "cls_avar k x (avar_f y) = (if y = x then avar_b k else avar_f y)"

lemma cls_avar_open [simp]:
  "x |\<notin>| fv_avar a \<Longrightarrow> cls_avar k x (open_rec_avar k x a) = a"
  by (cases a) auto
fun cls_typ :: "nat \<Rightarrow> var \<Rightarrow> typ \<Rightarrow> typ"
and cls_dec :: "nat \<Rightarrow> var \<Rightarrow> dec \<Rightarrow> dec" where
  "cls_typ k u (typ_top) = typ_top"
| "cls_typ k u (typ_bot) = typ_bot"
| "cls_typ k u (typ_rcd a0) = typ_rcd (cls_dec k u a0)"
| "cls_typ k u (typ_and a0 a1) = typ_and (cls_typ k u a0) (cls_typ k u a1)"
| "cls_typ k u (typ_or a0 a1) = typ_or (cls_typ k u a0) (cls_typ k u a1)"
| "cls_typ k u (typ_sel a0 a1 a2) = typ_sel (cls_avar k u a0) a1 (cls_avar k u a2)"
| "cls_typ k u (typ_bnd a0) = typ_bnd (cls_typ (Suc k) u a0)"
| "cls_typ k u (typ_fun a0 a1) = typ_fun (cls_typ k u a0) (cls_typ (Suc k) u a1)"
| "cls_typ k u (typ_nocap) = typ_nocap"
| "cls_dec k u (dec_typ a0 a1 a2) = dec_typ a0 (cls_typ (Suc k) u a1) (cls_typ (Suc k) u a2)"
| "cls_dec k u (dec_fld a0 a1 a2) = dec_fld a0 (cls_typ k u a1) (cls_typ k u a2)"
| "cls_dec k u (dec_met a0 a1 a2 a3) = dec_met a0 (cls_typ (Suc k) u a1) (cls_typ k u a2) (cls_typ (Suc (Suc k)) u a3)"

lemma cls_typ_open:
  "x |\<notin>| fv_typ T \<Longrightarrow> cls_typ k x (open_rec_typ k x T) = T"
  "y |\<notin>| fv_dec D \<Longrightarrow> cls_dec j y (open_rec_dec j y D) = D"
  by (induction k x T and j y D rule: open_rec_typ_open_rec_dec.induct) auto

lemma obtain_fresh:
  obtains x :: var where "x |\<notin>| L"
proof -
  have "finite (fset L)" by simp
  then have "\<exists>x :: var. x \<notin> fset L" by (metis finite_nat_set_iff_bounded less_irrefl)
  with that show thesis by blast
qed

lemma open_inj_cofinite:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> open_rec_typ k x T = open_rec_typ k x U"
  shows "T = U"
proof -
  obtain x where "x |\<notin>| L |\<union>| fv_typ T |\<union>| fv_typ U" by (rule obtain_fresh)
  with assms have "open_rec_typ k x T = open_rec_typ k x U"
    "x |\<notin>| fv_typ T" "x |\<notin>| fv_typ U" by auto
  then show ?thesis by (metis cls_typ_open(1))
qed

lemma open_inj_all:
  "(\<forall>x. open_rec_typ k x T = open_rec_typ k x U) \<Longrightarrow> T = U"
  by (blast intro: open_inj_cofinite)

lemma open2_inj_all:
  "(\<forall>x y. open2T x y T = open2T x y U) \<Longrightarrow> T = U"
  by (blast intro: open_inj_all)

lemma tyq_var_nil:
  "tyq_var e x y \<Longrightarrow> e = [] \<Longrightarrow> x = y"
  by (induction rule: tyq_var.induct) (auto simp: binds_def)

lemma tyq_typ_nil:
  "tyq_typ e S T \<Longrightarrow> e = [] \<Longrightarrow> S = T"
  by (induction rule: tyq_typ.induct)
    (blast intro: open_inj_all open2_inj_all dest: tyq_var_nil)+

fun fv_ctx where
  "fv_ctx ctx_empty = {||}"
| "fv_ctx (ctx_push g x k T) = {|x|} |\<union>| fv_typ T |\<union>| fv_ctx g"
| "fv_ctx (ctx_hide g) = fv_ctx g"
| "fv_ctx (ctx_stop g) = fv_ctx g"

lemma fv_ctx_binds:
  "ctx_binds x T g \<Longrightarrow> x |\<in>| fv_ctx g \<and> fv_typ T |\<subseteq>| fv_ctx g"
  by (induction rule: ctx_binds.induct) auto

definition ctx_models where
  "ctx_models B W G r g \<longleftrightarrow> (\<forall>x T. ctx_binds x T g \<longrightarrow> sv B W G (r x) (rn_typ r T))"

lemma ctx_models_empty [simp]: "ctx_models B W G r ctx_empty"
  by (auto simp: ctx_models_def elim: ctx_binds.cases)

lemma ctx_models_hide:
  "ctx_models B W G r g \<Longrightarrow> ctx_models B W G r (ctx_hide g)"
  by (auto simp: ctx_models_def elim: ctx_binds.cases)

lemma ctx_models_push:
  "ctx_models B W G r g \<Longrightarrow> sv B W G (r x) (rn_typ r T) \<Longrightarrow>
   ctx_models B W G r (ctx_push g x k T)"
  by (auto simp: ctx_models_def elim: ctx_binds.cases)

lemma ctx_models_mono:
  "ctx_models B W G r g \<Longrightarrow> G \<subseteq> H \<Longrightarrow> ctx_models B W H r g"
  by (auto simp: ctx_models_def; blast intro: sv_sb_mono(1) world_ext_refl)

lemma ctx_models_update:
  "ctx_models B W G r g \<Longrightarrow> x |\<notin>| fv_ctx g \<Longrightarrow> ctx_models B W G (r(x := a)) g"
  unfolding ctx_models_def
  by (metis fv_ctx_binds fun_upd_apply fsubsetD rn_typ_cong(1))

lemma rn_update_typ [simp]:
  "x |\<notin>| fv_typ T \<Longrightarrow> rn_typ (r(x := a)) T = rn_typ r T"
  by (auto intro: rn_typ_cong(1))

lemma rn_update_trm [simp]:
  "x |\<notin>| fv_trm t \<Longrightarrow> rn_trm (r(x := a)) t = rn_trm r t"
  by (auto intro: rn_trm_cong(1))

lemma rn_update_defs [simp]:
  "x |\<notin>| fv_defs ds \<Longrightarrow> rn_defs (r(x := a)) ds = rn_defs r ds"
  by (auto intro: rn_trm_cong(4))

lemma ctx_models_add:
  assumes M: "ctx_models B W G r g" and F: "x |\<notin>| fv_ctx g" "x |\<notin>| fv_typ S"
  shows "ctx_models B W (insert (a,rn_typ r S) G) (r(x := a)) (ctx_push g x k S)"
  by (rule ctx_models_push[OF ctx_models_mono[OF ctx_models_update[OF M F(1)] subset_insertI]])
     (simp add: F(2) sv_fact)

lemma rn_def_label [simp]: "def_label (rn_def r d) = def_label d"
  by (cases d) auto

lemma defs_induct_simple [case_names defs_nil defs_cons]:
  assumes base: "P defs_nil" and step: "\<And>ds d. P ds \<Longrightarrow> P (defs_cons ds d)"
  shows "P ds"
proof (induction ds rule: measure_induct_rule[where f=size])
  case (less ds)
  then show ?case by (cases ds) (auto intro: base step)
qed

lemma rn_get [simp]: "get_def l (rn_defs r ds) = map_option (rn_def r) (get_def l ds)"
  by (induction ds rule: defs_induct_simple) (simp_all split: if_splits)

abbreviation wide where "wide md \<equiv> (mode_top_nm' md = mode_top_nm_subtype)"

lemma source_open_type:
  assumes M: "ctx_models B W G r g"
    and H: "\<And>x s. ctx_models B W G s g \<Longrightarrow>
      sb B False W G (rn_typ s (open_rec_typ 0 x S)) (rn_typ s (open_rec_typ 0 x T))"
  shows "sb B False W G (open_rec_typ 0 a (rn_typ r S)) (open_rec_typ 0 a (rn_typ r T))"
proof -
  obtain x where x: "x |\<notin>| fv_ctx g" "x |\<notin>| fv_typ S" "x |\<notin>| fv_typ T"
    using obtain_fresh[of "fv_ctx g |\<union>| fv_typ S |\<union>| fv_typ T"] by auto
  have "sb B False W G (rn_typ (r(x:=a)) (open_rec_typ 0 x S)) (rn_typ (r(x:=a)) (open_rec_typ 0 x T))"
    by (rule H) (rule ctx_models_update[OF M x(1)])
  with x show ?thesis by simp
qed

lemma source_types:
  "ty_var md g go e x T \<Longrightarrow> e = [] \<Longrightarrow> ctx_models (wide md) W G r g \<Longrightarrow>
     sv (wide md) W G (r x) (rn_typ r T)"
  "subtyp md g go e S T \<Longrightarrow> e = [] \<Longrightarrow> ctx_models (wide md) W G r g \<Longrightarrow>
     sb (wide md) False W G (rn_typ r S) (rn_typ r T)"
  "ty_incap md g go e S T \<Longrightarrow> e = [] \<Longrightarrow> ctx_models (wide md) W G r g \<Longrightarrow>
     sb (wide md) False W G (rn_typ r S) (rn_typ r T)"
proof (induction arbitrary: G r and G r and G r rule: ty_var_subtyp_ty_incap.inducts)
  case ty_var_var
  then show ?case by (auto simp: ctx_models_def)
next
  case ty_rec_intro
  then show ?case by (auto intro: sv_sb.sv_recI)
next
  case ty_rec_elim
  then show ?case by (auto intro: sv_sb.sv_recE)
next
  case ty_var_and
  then show ?case by (auto intro: sv_sb.sv_and)
next
  case ty_var_sub
  then show ?case by (blast intro: sv_sb.sv_sub)
next
  case (ty_var_mut_top md g e x T)
  have P: "sv (wide md) W G (r x) (rn_typ r T)" using ty_var_mut_top by blast
  have "sv (wide md) W G (r x) (cap typ_bot typ_top)"
    by (rule sv_sub[OF P sb_trans[OF sb_top sb_cap]])
  then show ?case by simp
next
  case subtyp_top
  then show ?case by (auto intro: sv_sb.sb_top)
next
  case subtyp_bot
  then show ?case by (auto intro: sv_sb.sb_bot)
next
  case subtyp_refl
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case subtyp_trans
  from sb_trans[OF subtyp_trans.IH(1)[OF subtyp_trans.prems] subtyp_trans.IH(2)[OF subtyp_trans.prems]]
  show ?case .
next
  case subtyp_and11
  then show ?case by (auto intro: sv_sb.sb_andL)
next
  case subtyp_and12
  then show ?case by (auto intro: sv_sb.sb_andR)
next
  case subtyp_and2
  then show ?case by (auto intro: sv_sb.sb_andI)
next
  case subtyp_or11
  then show ?case by (auto intro: sv_sb.sb_orL)
next
  case subtyp_or12
  then show ?case by (auto intro: sv_sb.sb_orR)
next
  case subtyp_or2
  then show ?case by (auto intro: sv_sb.sb_orE)
next
  case subtyp_fld
  then show ?case by (auto intro: sv_sb.sb_fld)
next
  case (subtyp_typ md g e S2 S1 T1 T2 l)
  have low: "sb (wide md) False W G (open_rec_typ 0 a (rn_typ r S2)) (open_rec_typ 0 a (rn_typ r S1))" for a
    by (rule source_open_type) (use subtyp_typ in \<open>blast\<close>)+
  have up: "sb (wide md) False W G (open_rec_typ 0 a (rn_typ r T1)) (open_rec_typ 0 a (rn_typ r T2))" for a
    by (rule source_open_type) (use subtyp_typ in \<open>blast\<close>)+
  from low up show ?case by (simp add: sb_typ)
next
  case subtyp_sel2
  then show ?case by (auto intro: sv_sb.sb_selR)
next
  case subtyp_sel1
  then show ?case by (auto intro: sv_sb.sb_selL)
next

  case (subtyp_fun md g e S2 S1 L T1 T2)
  have dom: "sb (wide md) False W G (rn_typ r S2) (rn_typ r S1)"
    using subtyp_fun by blast
  moreover have "\<forall>a. sb (wide md) False W (insert (a,rn_typ r S2) G)
    (open_rec_typ 0 a (rn_typ r T1)) (open_rec_typ 0 a (rn_typ r T2))"
  proof
    fix a
    obtain z where z: "z |\<notin>| L" "z |\<notin>| fv_ctx g" "z |\<notin>| fv_typ S2"
      "z |\<notin>| fv_typ T1" "z |\<notin>| fv_typ T2"
      using obtain_fresh[of "L |\<union>| fv_ctx g |\<union>| fv_typ S2 |\<union>| fv_typ T1 |\<union>| fv_typ T2"] by auto
    have "ctx_models (wide md) W (insert (a,rn_typ r S2) G) (r(z:=a))
              (ctx_push g z v_par S2)"
      using subtyp_fun z by (blast intro: ctx_models_add)
    with subtyp_fun z have
      "sb (wide md) False W (insert (a,rn_typ r S2) G)
        (rn_typ (r(z:=a)) (open_rec_typ 0 z T1)) (rn_typ (r(z:=a)) (open_rec_typ 0 z T2))"
      by blast
    with z show "sb (wide md) False W (insert (a,rn_typ r S2) G)
      (open_rec_typ 0 a (rn_typ r T1)) (open_rec_typ 0 a (rn_typ r T2))" by simp
  qed
  ultimately show ?case by (simp add: sb_fun)
next
  case (subtyp_met md g e A2 A1 L C2 C1 R1 R2)
  let ?B = "wide md"
  have dom: "sb ?B False W G (rn_typ r A2) (rn_typ r A1)"
    using subtyp_met by blast
  have cod: "sb ?B False W (insert (a,rn_typ r A2) G)
      (open_rec_typ 0 a (rn_typ r C2)) (open_rec_typ 0 a (rn_typ r C1))" for a
  proof -
    obtain z where z: "z |\<notin>| L" "z |\<notin>| fv_ctx g" "z |\<notin>| fv_typ A2"
      "z |\<notin>| fv_typ C1" "z |\<notin>| fv_typ C2"
      using obtain_fresh[of "L |\<union>| fv_ctx g |\<union>| fv_typ A2 |\<union>| fv_typ C1 |\<union>| fv_typ C2"] by auto
    have "ctx_models ?B W (insert (a,rn_typ r A2) G) (r(z:=a)) (ctx_push g z v_par A2)"
      using subtyp_met z by (blast intro: ctx_models_add)
    with subtyp_met z have "sb ?B False W (insert (a,rn_typ r A2) G)
        (rn_typ (r(z:=a)) (open_rec_typ 0 z C2)) (rn_typ (r(z:=a)) (open_rec_typ 0 z C1))"
      by blast
    with z show ?thesis by simp
  qed
  have out: "sb ?B False W (insert (x,open_rec_typ 0 a (rn_typ r C2)) (insert (a,rn_typ r A2) G))
      (open2T a x (rn_typ r R1)) (open2T a x (rn_typ r R2))" for a x
  proof -
    obtain z where z: "z |\<notin>| L" "z |\<notin>| fv_ctx g" "z |\<notin>| fv_typ A2"
      "z |\<notin>| fv_typ C2" "z |\<notin>| fv_typ R1" "z |\<notin>| fv_typ R2"
      using obtain_fresh[of "L |\<union>| fv_ctx g |\<union>| fv_typ A2 |\<union>| fv_typ C2 |\<union>| fv_typ R1 |\<union>| fv_typ R2"] by auto
    let ?g = "ctx_push g z v_par A2"
    let ?G = "insert (a,rn_typ r A2) G"
    obtain y where y: "y |\<notin>| L" "y |\<notin>| fv_ctx ?g" "y |\<notin>| fv_typ (open_rec_typ 0 z C2)"
      "y |\<notin>| fv_typ R1" "y |\<notin>| fv_typ R2" "y \<noteq> z"
      using obtain_fresh[of "L |\<union>| fv_ctx ?g |\<union>| fv_typ (open_rec_typ 0 z C2) |\<union>| fv_typ R1 |\<union>| fv_typ R2 |\<union>| {|z|}"]
      by auto
    have M: "ctx_models ?B W ?G (r(z:=a)) ?g"
      using subtyp_met z by (blast intro: ctx_models_add)
    let ?s = "(r(z:=a))(y:=x)"
    let ?H = "insert (x,open_rec_typ 0 a (rn_typ r C2)) ?G"
    have "ctx_models ?B W ?H ?s (ctx_push ?g y v_recv (open_rec_typ 0 z C2))"
      using ctx_models_add[OF M y(2,3), of x] z by simp
    with subtyp_met z y have "sb ?B False W ?H
      (rn_typ ?s (open2T z y R1)) (rn_typ ?s (open2T z y R2))" by blast
    with z y show ?thesis by simp
  qed
  from dom cod out show ?case by (auto intro: sv_sb.sb_met)
next
  case subtyp_tyq
  then show ?case by (auto intro: sv_sb.sb_refl dest: tyq_typ_nil)
next
  case subtyp_typ_and
  then show ?case by (auto intro: sv_sb.sb_typ_and)
next
  case subtyp_dist
  then show ?case by (auto intro: sv_sb.sb_dist)
next
  case subtyp_nocap_bnd
  then show ?case by (auto intro: sv_sb.sb_nc_bnd)
next
  case subtyp_nocap_typ
  then show ?case by (auto intro: sv_sb.sb_nc_typ)
next
  case subtyp_nocap_fld
  then show ?case by (auto intro: sv_sb.sb_nc_fld)
next
  case subtyp_nocap_met
  then show ?case by (auto intro: sv_sb.sb_nc_met)
next
  case subtyp_nocap_fun
  then show ?case by (auto intro: sv_sb.sb_nc_fun)
next
  case subtyp_nocap_mut_top_boundless
  then show ?case by (auto intro: sv_sb.sb_split)
next
  case subtyp_nocap_mut_top_complement
  then show ?case by (auto intro: sv_sb.sb_split0)
next
  case subtyp_nocap_mut_bot
  then show ?case by (auto intro: sv_sb.sb_nc_cap)
next
  case subtyp_mut_top
  then show ?case by (auto intro: sv_sb.sb_cap)
next
  case ty_incap_top
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case ty_incap_bot
  then show ?case by (auto intro: sv_sb.sb_bot)
next
  case ty_incap_typ
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case ty_incap_cap
  then show ?case by (auto intro: sv_sb.sb_top)
next
  case ty_incap_met
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case ty_incap_fld
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case ty_incap_sel
  note V = ty_incap_sel.IH(1)[OF ty_incap_sel.prems, simplified]
  note U = ty_incap_sel.IH(2)[OF ty_incap_sel.prems, simplified]
  from sb_trans[OF sb_selL[OF V] U] show ?case by simp
next
  case ty_incap_rec
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case ty_incap_and
  note L = ty_incap_and.IH(1)[OF ty_incap_and.prems]
  note R = ty_incap_and.IH(2)[OF ty_incap_and.prems]
  from sb_andI[OF sb_trans[OF sb_andL L] sb_trans[OF sb_andR R]] show ?case by simp
next
  case ty_incap_or
  note L = ty_incap_or.IH(1)[OF ty_incap_or.prems]
  note R = ty_incap_or.IH(2)[OF ty_incap_or.prems]
  from sb_orE[OF sb_trans[OF L sb_orL] sb_trans[OF R sb_orR]] show ?case by simp
next
  case ty_incap_fun
  then show ?case by (auto intro: sv_sb.sb_refl)
next
  case ty_incap_nocap
  then show ?case by (auto intro: sv_sb.sb_refl)
qed


lemma sb_cap_any:
  "sb B q W G typ_top (typ_rcd (dec_typ (typ_label_refcap c) typ_bot T))"
  by (cases c) (simp add: sb_cap)

lemma source_adapt:
  "viewpoint_adapt md x g objctx_empty [] T U \<Longrightarrow> ctx_models (wide md) W G r g \<Longrightarrow>
   sb (wide md) False W G (rn_typ r T) (rn_typ r U)"
  unfolding viewpoint_adapt_def
  by (auto split: mode_viewpoint_adaptation.splits elim!: viewpoint_adapt_cap.cases
     intro: source_types(3) sb_refl sb_andI sb_trans[OF sb_top sb_cap_any]; blast intro: source_types(3) sb_andI sb_trans[OF sb_top sb_cap_any])

lemma source_open_term:
  assumes M: "ctx_models B W G r g"
    and H: "\<And>z H s. z |\<notin>| L \<Longrightarrow> ctx_models B W H s (ctx_push g z k A) \<Longrightarrow>
          st B W H (rn_trm s (open_rec_trm 0 z t)) (rn_typ s T)"
  shows "st B W (insert (a,rn_typ r A) G) (open_rec_trm 0 a (rn_trm r t)) (rn_typ r T)"
proof -
  obtain z where z: "z |\<notin>| L" "z |\<notin>| fv_ctx g" "z |\<notin>| fv_typ A"
    "z |\<notin>| fv_typ T" "z |\<notin>| fv_trm t"
    using obtain_fresh[of "L |\<union>| fv_ctx g |\<union>| fv_typ A |\<union>| fv_typ T |\<union>| fv_trm t"] by auto
  from H[OF z(1) ctx_models_add[OF M z(2,3), of a]] z show ?thesis by simp
qed

lemma source_open_fun:
  assumes M: "ctx_models B W G r g"
    and H: "\<And>z H s. z |\<notin>| L \<Longrightarrow> ctx_models B W H s (ctx_push g z v_par A) \<Longrightarrow>
          st B W H (rn_trm s (open_rec_trm 0 z t)) (rn_typ s (open_rec_typ 0 z T))"
  shows "st B W (insert (a,rn_typ r A) G) (open_rec_trm 0 a (rn_trm r t))
           (open_rec_typ 0 a (rn_typ r T))"
proof -
  obtain z where z: "z |\<notin>| L" "z |\<notin>| fv_ctx g" "z |\<notin>| fv_typ A"
    "z |\<notin>| fv_typ T" "z |\<notin>| fv_trm t"
    using obtain_fresh[of "L |\<union>| fv_ctx g |\<union>| fv_typ A |\<union>| fv_typ T |\<union>| fv_trm t"] by auto
  from H[OF z(1) ctx_models_add[OF M z(2,3), of a]] z show ?thesis by simp
qed

lemma ctx_models_met:
  assumes M: "ctx_models (wide md) W G r (ctx_obj g (objctx_lit z T))"
    and A: "sv (wide md) W G (r a) (rn_typ r A)"
    and C: "sv (wide md) W G (r x) (rn_typ r (open_rec_typ 0 a C))"
    and X: "r x = r z"
  shows "ctx_models (wide md) W G r (ctx_obj_met md g (objctx_lit z T) a A x C)"
proof -
  let ?g = "ctx_obj g (objctx_lit z T)"
  from M have Z: "sv (wide md) W G (r z) (rn_typ r (open_rec_typ 0 z T))"
    by (simp only: ctx_models_def ctx_obj.simps; blast intro: ctx_binds.intros)
  have M': "ctx_models (wide md) W G r
         (if mode_visibility' md = mode_visibility_hide_method then ctx_hide ?g else ?g)"
    using M ctx_models_hide by simp
  have "sv (wide md) W G (r x)
    (rn_typ r (typ_and (open_rec_typ 0 a C)
      (typ_and (open_rec_typ 0 z T) (open_rec_typ 0 x T))))"
    using C Z X by (simp add: sv_and)
  from ctx_models_push[OF ctx_models_push[OF M' A, where k=v_par] this, where k=v_recv] show ?thesis
    by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def Let_def)
qed

lemma source_terms:
  "ty_trm md g go e t T \<Longrightarrow> e = [] \<Longrightarrow> ctx_models (wide md) W G r g \<Longrightarrow>
    st (wide md) W G (rn_trm r t) (rn_typ r T)"
  "ty_lit md g go e l T \<Longrightarrow> e = [] \<Longrightarrow> ctx_models (wide md) W G r g \<Longrightarrow>
    sl (wide md) W G (rn_lit r l) (rn_typ r T)"
  "ty_def md g go e d D \<Longrightarrow> e = [] \<Longrightarrow> go = objctx_lit z A \<Longrightarrow>
    ctx_models (wide md) W G r (ctx_obj g go) \<Longrightarrow>
    sd (wide md) W G (r z) (rn_def r d) (rn_dec r D)"
  "ty_defs md g go e ds S \<Longrightarrow> e = [] \<Longrightarrow> go = objctx_lit z A \<Longrightarrow>
    ctx_models (wide md) W G r (ctx_obj g go) \<Longrightarrow>
    ss (wide md) W G (r z) (rn_defs r ds) (rn_typ r S)"
proof (induction arbitrary: G r and G r and G r z A and G r z A rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
  case ty_trm_var
  then show ?case by (auto intro: st_var source_types(1))
next
  case ty_trm_apply
  then show ?case by (auto intro: st_apply dest!: source_types(1)[OF _ refl])
next
  case ty_trm_read
  then show ?case by (auto intro: st_sub[OF st_read] source_adapt dest!: source_types(1)[OF _ refl])
next
  case ty_trm_write
  then show ?case by (auto intro: st_write dest!: source_types(1)[OF _ refl])
next
  case ty_trm_call
  then show ?case by (auto intro: st_call[unfolded One_nat_def] dest!: source_types(1)[OF _ refl])
next
  case (ty_trm_let md g e t A L u T)
  have P: "st (wide md) W G (rn_trm r t) (rn_typ r A)"
    using ty_trm_let by blast
  have Q: "st (wide md) W (insert (a,rn_typ r A) G) (open_rec_trm 0 a (rn_trm r u)) (rn_typ r T)" for a
    by (rule source_open_term[where L=L and k=v_let]) (use ty_trm_let in \<open>blast\<close>)+
  from P Q show ?case by (simp add: st_let)
next
  case (ty_trm_lit md g e l A L u T)
  have P: "sl (wide md) W G (rn_lit r l) (rn_typ r A)"
    using ty_trm_lit by blast
  have Q: "st (wide md) W (insert (a,rn_typ r A) G) (open_rec_trm 0 a (rn_trm r u)) (rn_typ r T)" for a
    by (rule source_open_term[where L=L and k=v_let]) (use ty_trm_lit in \<open>blast\<close>)+
  from P Q show ?case by (simp add: st_lit)
next
  case ty_trm_sub
  then show ?case by (blast intro: st_sub source_types(2))
next
  case (ty_lit_fun md L g A e t T)
  have P: "st (wide md) W (insert (a,rn_typ r A) G) (open_rec_trm 0 a (rn_trm r t))
            (open_rec_typ 0 a (rn_typ r T))" for a
    by (rule source_open_fun[where L=L]) (use ty_lit_fun in \<open>blast\<close>)+
  from P show ?case by (simp add: sl_fun)
next

  case (ty_lit_obj L md g T e ds)
  have "ss (wide md) W (insert (a,open_rec_typ 0 a (rn_typ r T)) G) a
           (open_rec_defs 0 a (rn_defs r ds)) (open_rec_typ 0 a (rn_typ r T))" for a
  proof -
    obtain x where x: "x |\<notin>| L" "x |\<notin>| fv_ctx g" "x |\<notin>| fv_typ T" "x |\<notin>| fv_defs ds"
      using obtain_fresh[of "L |\<union>| fv_ctx g |\<union>| fv_typ T |\<union>| fv_defs ds"] by auto
    let ?H = "insert (a,open_rec_typ 0 a (rn_typ r T)) G"
    have M: "ctx_models (wide md) W ?H (r(x:=a)) g"
      using ty_lit_obj x by (blast intro: ctx_models_update ctx_models_mono subset_insertI)
    have "ctx_models (wide md) W ?H (r(x:=a)) (ctx_obj g (objctx_lit x T))"
      using M x by (simp add: ctx_models_push sv_fact)
    with ty_lit_obj x have "ss (wide md) W ?H ((r(x:=a)) x)
        (rn_defs (r(x:=a)) (open_rec_defs 0 x ds)) (rn_typ (r(x:=a)) (open_rec_typ 0 x T))"
      by blast
    with x show ?thesis by simp
  qed
  then show ?case
    by (cases "mode_objlit_refcaps' md")
       (auto intro: sl_obj[where m=False, simplified] sl_obj[where m=True, simplified])
next
  case (ty_def_typ L e T U md g go l)
  have "\<forall>x. x |\<notin>| L \<longrightarrow> open_rec_typ 0 x T = open_rec_typ 0 x U"
    using ty_def_typ by (blast intro: tyq_typ_nil)
  from open_inj_cofinite[OF this] show ?case by (simp add: sd_typ)
next
  case ty_def_fld
  then show ?case by (auto intro: sd_fld source_types(1))
next
  case (ty_def_met L md g go A0 C e t R l)
  let ?B = "wide md"
  let ?y = "r z"
  have go: "go = objctx_lit z A" using ty_def_met by blast
  have body: "st ?B W (insert (?y,open_rec_typ 0 a (rn_typ r C)) (insert (a,rn_typ r A0) G))
    (open2t a ?y (rn_trm r t)) (open2T a ?y (rn_typ r R))" for a
  proof -
    let ?F = "L |\<union>| fv_ctx (ctx_obj g go) |\<union>| fv_typ A0 |\<union>| fv_typ C |\<union>| fv_trm t |\<union>| fv_typ R"
    obtain p where p: "p |\<notin>| ?F" by (rule obtain_fresh)
    obtain q where q: "q |\<notin>| ?F" "q \<noteq> p"
      using obtain_fresh[of "?F |\<union>| {|p|}"] by auto
    let ?s = "(r(p:=a))(q:=?y)"
    let ?G = "insert (?y,open_rec_typ 0 a (rn_typ r C)) (insert (a,rn_typ r A0) G)"
    have M0: "ctx_models ?B W G r (ctx_obj g go)" using ty_def_met by blast
    from p q have p0: "p |\<notin>| fv_ctx (ctx_obj g go)" and q0: "q |\<notin>| fv_ctx (ctx_obj g go)" by auto
    have M: "ctx_models ?B W ?G ?s (ctx_obj g go)"
      by (rule ctx_models_mono[OF ctx_models_update[OF ctx_models_update[OF M0 p0] q0]]) blast
    have X: "p \<noteq> z" "q \<noteq> z" using go p q by auto
    have "ctx_models ?B W ?G ?s (ctx_obj_met md g go p A0 q C)"
      using M go p q X by (auto intro!: ctx_models_met sv_fact)
    with ty_def_met p q have "st ?B W ?G (rn_trm ?s (open2t p q t)) (rn_typ ?s (open2T p q R))"
      by (simp only: funion_iff; blast)
    with p q show ?thesis by simp
  qed
  from body show ?case by (auto intro: sd_met)
next
  case ty_defs_one
  then show ?case by (auto intro: ss_one)
next
  case ty_defs_cons
  then show ?case by (auto intro: ss_cons simp: defs_hasnt_def)
qed

section \<open>Heap and stack invariants\<close>

inductive_cases sd_typE: "sd B W G x (def_typ l U) D"
  and sd_fldE: "sd B W G x (def_fld l a) D"
  and sd_metE: "sd B W G x (def_met l t) D"
  and sl_funE: "sl B W G (lit_fun S t) T"
  and sl_objE: "sl B W G (lit_obj A ds) T"

lemma sd_labels:
  "sd B W G x d D \<Longrightarrow> def_label d = dec_label D"
  by (cases rule: sd.cases) auto

inductive_cases ss_nilE: "ss B W G x defs_nil T"
  and ss_consE: "ss B W G x (defs_cons ds d) T"

lemma ss_sig_none:
  "ss B W G x ds T \<Longrightarrow> (member_sig T l = None) = (get_def l ds = None)"
  by (induction ds arbitrary: T rule: defs_induct_simple)
     (auto elim!: ss_nilE ss_consE dest: sd_labels split: if_splits option.splits)

lemma ss_sig_get:
  "ss B W G x ds T \<Longrightarrow> member_sig T l = Some D \<Longrightarrow>
   \<exists>d. get_def l ds = Some d \<and> sd B W G x d D"
proof (induction ds arbitrary: T rule: defs_induct_simple)
  case defs_nil
  then show ?case by (auto elim: ss_nilE)
next
  case (defs_cons ds d)
  from defs_cons.prems(1) consider (one) V where
      "ds = defs_nil" "T = typ_rcd V" "sd B W G x d V"
    | (more) S V where "T = typ_and S (typ_rcd V)" "ss B W G x ds S"
      "sd B W G x d V" "defs_hasnt ds (def_label d)"
    by (auto elim: ss_consE)
  then show ?case
  proof cases
    case (one V)
    from one defs_cons.prems(2) have "V = D" "dec_label V = l"
      by (auto split: if_splits)
    with one show ?thesis by (auto dest: sd_labels)
  next
    case (more S V)
    have E: "def_label d = dec_label V" by (rule sd_labels[OF more(3)])
    show ?thesis
    proof (cases "l = def_label d")
      case True
      with more E defs_cons.prems(2) show ?thesis by auto
    next
      case False
      with E more defs_cons.prems(2) have "member_sig S l = Some D" by simp
      from defs_cons.IH[OF more(2) this] False show ?thesis by simp
    qed
  qed
qed

lemma sd_hold:
  "sd B W G x d D \<Longrightarrow> signature W x (dec_label D) = Some D \<Longrightarrow>
   holds B W G x b (typ_rcd D)"
  by (cases rule: sd.cases) (auto simp: sb_refl)

lemma ss_hold:
  "ss B W G x ds T \<Longrightarrow>
   (\<forall>l D. member_sig T l = Some D \<longrightarrow> signature W x l = Some D) \<Longrightarrow>
   holds B W G x b T"
proof (induction ds arbitrary: T rule: defs_induct_simple)
  case defs_nil
  then show ?case by (auto elim: ss_nilE)
next
  case (defs_cons ds d)
  from defs_cons.prems(1) consider (one) D where
      "ds = defs_nil" "T = typ_rcd D" "sd B W G x d D"
    | (more) S D where "T = typ_and S (typ_rcd D)" "ss B W G x ds S"
      "sd B W G x d D" "defs_hasnt ds (def_label d)"
    by (auto elim: ss_consE)
  then show ?case
  proof cases
    case (one D)
    have "member_sig T (dec_label D) = Some D" using one by simp
    from sd_hold[OF one(3) defs_cons.prems(2)[rule_format, OF this]] one show ?thesis by simp
  next
    case (more S D)
    from more have E: "def_label d = dec_label D" by (blast dest: sd_labels)
    from more E have N: "member_sig S (dec_label D) = None"
      by (auto simp: defs_hasnt_def ss_sig_none)
    have S: "\<forall>l D'. member_sig S l = Some D' \<longrightarrow> signature W x l = Some D'"
    proof (intro allI impI)
      fix l D'
      assume P: "member_sig S l = Some D'"
      with N have "l \<noteq> dec_label D" by auto
      with P more have "member_sig T l = Some D'" by simp
      from defs_cons.prems(2)[rule_format, OF this] show "signature W x l = Some D'" .
    qed
    have "member_sig T (dec_label D) = Some D" using more by simp
    from sd_hold[OF more(3) defs_cons.prems(2)[rule_format, OF this]]
      defs_cons.IH[OF more(2) S] more show ?thesis by simp
  qed
qed

lemma sd_write:
  "sd B W G x d (dec_fld l U U) \<Longrightarrow> sv B W G a U \<Longrightarrow>
   (\<exists>v. d = def_fld l (avar_f v)) \<and> sd B W G x (def_fld l (avar_f a)) (dec_fld l U U)"
  by (cases rule: sd.cases) (auto intro: sd_fld)

lemma ss_field_update:
  assumes "ss B W G x ds T" "member_sig T (label_fld l) = Some (dec_fld l U U)"
    "sv B W G a U"
  shows "\<exists>ds'. defs_update ds l a ds' \<and> ss B W G x ds' T"
  using assms
proof (induction ds arbitrary: T rule: defs_induct_simple)
  case defs_nil
  then show ?case by (auto elim: ss_nilE)
next
  case (defs_cons ds d)
  from defs_cons.prems(1) consider (one) D where
      "ds = defs_nil" "T = typ_rcd D" "sd B W G x d D"
    | (more) S D where "T = typ_and S (typ_rcd D)" "ss B W G x ds S"
      "sd B W G x d D" "defs_hasnt ds (def_label d)"
    by (auto elim: ss_consE)
  then show ?case
  proof cases
    case (one D)
    with defs_cons.prems(2) have Typ: "D = dec_fld l U U" by (auto split: if_splits)
    from one(3) Typ have Old: "sd B W G x d (dec_fld l U U)" by simp
    from sd_write[OF Old defs_cons.prems(3)] obtain v where D: "d = def_fld l (avar_f v)"
      and M: "sd B W G x (def_fld l (avar_f a)) (dec_fld l U U)" by auto
    have R: "defs_update (defs_cons ds d) l a (defs_cons defs_nil (def_fld l (avar_f a)))"
      unfolding one(1) D by (rule defs_update.intros(1))
    have P: "ss B W G x (defs_cons defs_nil (def_fld l (avar_f a))) T"
      using ss_one[OF M] one Typ by simp
    from R P show ?thesis by blast
  next
    case (more S D)
    from more have E: "def_label d = dec_label D" by (blast dest: sd_labels)
    show ?thesis
    proof (cases "def_label d = label_fld l")
      case True
      from True more(1) E defs_cons.prems(2) have Typ: "D = dec_fld l U U" by simp
      from more(3) Typ have Old: "sd B W G x d (dec_fld l U U)" by simp
      from sd_write[OF Old defs_cons.prems(3)] obtain v where D: "d = def_fld l (avar_f v)"
        and M: "sd B W G x (def_fld l (avar_f a)) (dec_fld l U U)" by auto
      have R: "defs_update (defs_cons ds d) l a (defs_cons ds (def_fld l (avar_f a)))"
        unfolding D by (rule defs_update.intros(1))
      from True more have F: "defs_hasnt ds (def_label (def_fld l (avar_f a)))" by simp
      have P: "ss B W G x (defs_cons ds (def_fld l (avar_f a))) T"
        using ss_cons[OF more(2) M F] more Typ by simp
      from R P show ?thesis by blast
    next
      case False
      with defs_cons more E obtain ds' where D: "defs_update ds l a ds'" "ss B W G x ds' S" by auto
      from D(2) more have "defs_hasnt ds' (def_label d)"
        by (metis defs_hasnt_def ss_sig_none)
      then have P: "ss B W G x (defs_cons ds' d) T" using ss_cons[OF D(2) more(3)] more by simp
      from defs_update.intros(2)[OF D(1) False] P show ?thesis by blast
    qed
  qed
qed

fun heap_def where
  "heap_def r (def_fld l x) = def_fld l x"
| "heap_def r (def_met l t) = def_met l (rn_trm r t)"
| "heap_def r (def_typ l T) = def_typ l (rn_typ r T)"

fun heap_defs where
  "heap_defs r defs_nil = defs_nil"
| "heap_defs r (defs_cons ds d) = defs_cons (heap_defs r ds) (heap_def r d)"

lemma heap_def_label [simp]:
  "def_label (heap_def r d) = def_label d"
  by (cases d) simp_all

lemma heap_get:
  "get_def l (heap_defs r ds) = map_option (heap_def r) (get_def l ds)"
  by (induction ds rule: defs_induct_simple) (simp_all split: if_splits)

lemma heap_def_cong:
  "(\<forall>x. x |\<in>| fv_def d \<longrightarrow> r x = s x) \<Longrightarrow> heap_def r d = heap_def s d"
  by (cases d) (auto intro: rn_typ_cong(1) rn_trm_cong(1))

lemma heap_defs_cong:
  "(\<forall>x. x |\<in>| fv_defs ds \<longrightarrow> r x = s x) \<Longrightarrow> heap_defs r ds = heap_defs s ds"
  by (induction ds rule: defs_induct_simple) (auto intro: heap_def_cong)

inductive_cases defs_update_consE: "defs_update (defs_cons ds d) l a ds'"

lemma heap_defs_update_raw:
  "defs_update (heap_defs r ds) l a v \<Longrightarrow>
   \<exists>ds'. v = heap_defs r ds' \<and> defs_update ds l a ds'"
proof (induction ds arbitrary: v rule: defs_induct_simple)
  case defs_nil
  then show ?case by (auto elim: defs_update.cases)
next
  case (defs_cons ds d)
  from defs_cons.prems have H: "defs_update (defs_cons (heap_defs r ds) (heap_def r d)) l a v" by simp
  from H consider (head) b where "heap_def r d = def_fld l b"
      "v = defs_cons (heap_defs r ds) (def_fld l (avar_f a))"
    | (tail) rest where "defs_update (heap_defs r ds) l a rest"
      "def_label (heap_def r d) \<noteq> label_fld l" "v = defs_cons rest (heap_def r d)"
    by (auto elim: defs_update_consE)
  then show ?case
  proof cases
    case (head b)
    then have D: "d = def_fld l b" by (cases d) auto
    let ?ds' = "defs_cons ds (def_fld l (avar_f a))"
    have R: "defs_update (defs_cons ds d) l a ?ds'" unfolding D by (rule defs_update.intros(1))
    have "v = heap_defs r ?ds'" using head by simp
    with R show ?thesis by blast
  next
    case (tail rest)
    from defs_cons.IH[OF tail(1)] obtain ds' where I: "rest = heap_defs r ds'" "defs_update ds l a ds'" by blast
    from tail have "def_label d \<noteq> label_fld l" by simp
    from defs_update.intros(2)[OF I(2) this] tail(3) I(1) show ?thesis
      by (intro exI[of _ "defs_cons ds' d"]) simp
  qed
qed

fun option_default where
  "option_default a None = a"
| "option_default a (Some b) = b"

definition addr where "addr e x = option_default 0 (map_of e x)"

lemma addr_cons [simp]: "addr ((x,a)#e) = (addr e)(x:=a)"
  by (rule ext) (simp add: addr_def)

lemma deref_avar_direct:
  "(\<forall>x a. (x,a) \<in> set e \<longrightarrow> a \<notin> set (map fst e)) \<Longrightarrow>
    deref_avar e (avar_f v) = avar_f (option_default v (map_of e v))"
proof (induction e arbitrary: v)
  case Nil
  then show ?case by simp
next
  case (Cons p e)
  obtain w a where p: "p = (w,a)" by (cases p)
  have G: "\<forall>x a. (x,a) \<in> set e \<longrightarrow> a \<notin> set (map fst e)"
    using Cons.prems p by auto
  have N: "map_of e a = None" using Cons.prems p by (auto simp: map_of_eq_None_iff)
  from Cons.IH[OF G, of v] Cons.IH[OF G, of a] N p show ?case by simp
qed

lemma rn_defs_nil_iff [simp]:
  "rn_defs r ds = defs_nil \<longleftrightarrow> ds = defs_nil"
  by (cases ds) auto

lemma heap_defs_alloc:
  "ss B W G x (rn_defs (addr e) ds) T \<Longrightarrow>
    (\<forall>a. (\<exists>S. (a,S) \<in> G) \<longrightarrow> a \<noteq> 0) \<Longrightarrow>
    (\<forall>w a. (w,a) \<in> set e \<longrightarrow> a \<notin> set (map fst e)) \<Longrightarrow>
    heap_defs (addr e) (deref_defs e ds) = rn_defs (addr e) ds"
proof (induction ds arbitrary: T rule: defs_induct_simple)
  case defs_nil
  then show ?case by simp
next
  case (defs_cons ds d)
  from defs_cons obtain D where D: "sd B W G x (rn_def (addr e) d) D"
    and ds: "ds = defs_nil \<or> (\<exists>S. ss B W G x (rn_defs (addr e) ds) S)"
    by (auto elim!: ss_consE)
  from ds defs_cons have IH: "heap_defs (addr e) (deref_defs e ds) = rn_defs (addr e) ds"
    by auto
  show ?case
  proof (cases d)
    case (def_fld l v)
    then obtain a where v: "v = avar_f a" and S: "sv B W G (addr e a) (case D of dec_fld _ S _ \<Rightarrow> S | _ \<Rightarrow> typ_top)"
      using D by (cases v; auto elim!: sd_fldE)
    then have "addr e a \<noteq> 0" using defs_cons.prems(2) sv_domain by blast
    with defs_cons.prems(3) have "deref_avar e (avar_f a) = avar_f (addr e a)"
      by (cases "map_of e a") (auto simp: addr_def deref_avar_direct)
    with def_fld v IH show ?thesis by simp
  qed (simp_all add: IH)
qed

definition heap_layout where
  "heap_layout W h e \<longleftrightarrow>
    W 0 = None \<and> distinct (map fst h) \<and> (\<forall>x. W x = None \<longleftrightarrow> map_of h x = None) \<and>
    (\<forall>x a. (x,a) \<in> set e \<longrightarrow> W x = None \<and> W a \<noteq> None)"

fun item_ok where
  "item_ok B W r x (item_obj ds) T = ss B W (heap_facts W) x (heap_defs r ds) T"
| "item_ok B W r x (item_fun t) T =
    (\<exists>S R. T = typ_fun S R \<and>
      (\<forall>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm r t)) (open_rec_typ 0 a R)))"

definition heap_ok where
  "heap_ok B W e h \<longleftrightarrow> (\<forall>x i T. map_of h x = Some i \<longrightarrow> W x = Some T \<longrightarrow> item_ok B W (addr e) x i T)"

lemma heap_layout_direct:
  assumes L: "heap_layout W h e" and P: "(w,a) \<in> set e"
  shows "a \<notin> set (map fst e)"
proof
  assume "a \<in> set (map fst e)"
  then obtain p where p: "p \<in> set e" "fst p = a" by auto
  have "p = (a,snd p)" using p(2) by (metis prod.collapse)
  with p(1) have A: "(a,snd p) \<in> set e" by simp
  from L have R: "\<forall>x a. (x,a) \<in> set e \<longrightarrow> W x = None \<and> W a \<noteq> None"
    unfolding heap_layout_def by (elim conjE) assumption
  from R[rule_format, OF P] R[rule_format, OF A] show False by simp
qed

lemma heap_layout_alias:
  "heap_layout W h e \<Longrightarrow> sv B W (heap_facts W) (addr e x) T \<Longrightarrow> binds x (addr e x) e"
  by (cases "map_of e x") (auto simp: binds_def addr_def heap_layout_def heap_facts_def dest: sv_domain)

lemma heap_layout_value:
  assumes L: "heap_layout W h e" and W: "W x = Some T"
  shows "\<exists>i. map_of h x = Some i"
proof -
  have "W x \<noteq> None" using W by simp
  moreover from L have agree: "\<forall>x. (W x = None) = (map_of h x = None)"
    unfolding heap_layout_def by (elim conjE) assumption
  ultimately have "map_of h x \<noteq> None" using agree[rule_format, of x] by simp
  then show ?thesis by (cases "map_of h x") auto
qed

lemma heap_facts_hold:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
  shows "facts_hold B W (heap_facts W)"
unfolding facts_hold_def
proof (intro allI impI)
  fix x T b
  assume "(x,T) \<in> heap_facts W"
  then have W: "W x = Some T" by (simp add: heap_facts_def)
  from L W obtain i where i: "map_of h x = Some i" by (blast dest: heap_layout_value)
  with H W have "item_ok B W (addr e) x i T" by (simp add: heap_ok_def)
  then show "holds B W (heap_facts W) x b T"
    by (cases i) (auto intro: ss_hold simp: signature_def W)
qed

lemma function_lookup:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and F: "sv B W (heap_facts W) x (typ_fun A R)"
  obtains t S T where "binds x (item_fun t) h"
    "rtranclp (fun_step B W (heap_facts W)) (S,T) (A,R)"
    "\<And>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm (addr e) t)) (open_rec_typ 0 a T)"
proof -
  from tight_sound(1)[OF F heap_facts_hold[OF L H], of False]
  obtain S T where W: "W x = Some (typ_fun S T)"
    and C: "rtranclp (fun_step B W (heap_facts W)) (S,T) (A,R)" by auto
  from L W obtain i where i: "map_of h x = Some i" by (blast dest: heap_layout_value)
  with H W have "item_ok B W (addr e) x i (typ_fun S T)" by (simp add: heap_ok_def)
  then obtain t where "i = item_fun t"
    and "\<forall>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm (addr e) t)) (open_rec_typ 0 a T)"
    by (cases i) (auto elim: ss.cases)
  with i C that show thesis by (auto simp: binds_def)
qed

lemma record_lookup:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and G: "signature W x (dec_label D) = Some D"
  obtains ds V d where "binds x (item_obj ds) h" "W x = Some V"
    "ss B W (heap_facts W) x (heap_defs (addr e) ds) V"
    "member_sig V (dec_label D) = Some D"
    "get_def (dec_label D) ds = Some d" "sd B W (heap_facts W) x (heap_def (addr e) d) D"
proof -
  from G obtain V where W: "W x = Some V" and M: "member_sig V (dec_label D) = Some D"
    by (auto simp: signature_def split: option.splits)
  from L W obtain i where i: "map_of h x = Some i" by (blast dest: heap_layout_value)
  with H W have OK: "item_ok B W (addr e) x i V" by (simp add: heap_ok_def)
  with M obtain ds where ds: "i = item_obj ds" "ss B W (heap_facts W) x (heap_defs (addr e) ds) V"
    by (cases i) auto
  from ss_sig_get[OF ds(2) M] obtain d where "get_def (dec_label D) ds = Some d"
    "sd B W (heap_facts W) x (heap_def (addr e) d) D"
    by (auto simp: heap_get split: option.splits)
  with ds i W M show thesis by (auto intro: that simp: binds_def)
qed

lemma fld_lookup:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and F: "sv B W (heap_facts W) x (typ_rcd (dec_fld l S T))"
  obtains ds V a U where "binds x (item_obj ds) h" "W x = Some V"
    "ss B W (heap_facts W) x (heap_defs (addr e) ds) V"
    "member_sig V (label_fld l) = Some (dec_fld l U U)"
    "defs_has ds (def_fld l (avar_f a))" "sv B W (heap_facts W) a U"
    "sb B False W (heap_facts W) S U" "sb B False W (heap_facts W) U T"
proof -
  from tight_sound(1)[OF F heap_facts_hold[OF L H], of False] obtain U where
    sig: "signature W x (label_fld l) = Some (dec_fld l U U)" and
    sub: "sb B True W (heap_facts W) S U" "sb B True W (heap_facts W) U T" by auto
  from record_lookup[OF L H, where D="dec_fld l U U" and x=x] sig obtain ds V d where
    D: "binds x (item_obj ds) h" "W x = Some V"
    "ss B W (heap_facts W) x (heap_defs (addr e) ds) V"
    "member_sig V (label_fld l) = Some (dec_fld l U U)"
    "get_def (label_fld l) ds = Some d" "sd B W (heap_facts W) x (heap_def (addr e) d) (dec_fld l U U)"
    by (simp only: dec_label.simps; blast)
  from D(6) obtain a where "d = def_fld l (avar_f a)" "sv B W (heap_facts W) a U"
    by (cases d) (auto elim!: sd.cases)
  with D sub show thesis by (auto simp: defs_has_def intro: that tight_as_sub(2))
qed

lemma met_lookup:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and F: "sv B W (heap_facts W) x (typ_rcd (dec_met l C A R))"
  obtains ds t C' A' R' where "binds x (item_obj ds) h" "defs_has ds (def_met l t)"
    "rtranclp (met_step B W (heap_facts W)) (C',A',R') (C,A,R)"
    "\<And>a. st B W (insert (x,open_rec_typ 0 a C') (insert (a,A') (heap_facts W)))
          (open2t a x (rn_trm (addr e) t)) (open2T a x R')"
proof -
  from tight_sound(1)[OF F heap_facts_hold[OF L H], of False] obtain C' A' R' where
    sig: "signature W x (label_met l) = Some (dec_met l C' A' R')" and
    cmp: "rtranclp (met_step B W (heap_facts W)) (C',A',R') (C,A,R)" by auto
  from record_lookup[OF L H, where D="dec_met l C' A' R'" and x=x] sig obtain ds d where
    ds: "binds x (item_obj ds) h" "get_def (label_met l) ds = Some d"
    "sd B W (heap_facts W) x (heap_def (addr e) d) (dec_met l C' A' R')" by (simp only: dec_label.simps; blast)
  from ds(3) obtain t where d: "d = def_met l t"
    and b: "\<forall>a. st B W (insert (x,open_rec_typ 0 a C') (insert (a,A') (heap_facts W)))
       (open2t a x (rn_trm (addr e) t)) (open2T a x R')"
    by (cases d) (auto elim!: sd.cases)
  from ds d cmp b show thesis by (auto simp: defs_has_def intro: that)
qed

lemma heap_facts_mono:
  "world_ext W V \<Longrightarrow> heap_facts W \<subseteq> heap_facts V"
  by (auto simp: world_ext_def heap_facts_def)

lemma world_allocate:
  "W y = None \<Longrightarrow> world_ext W (W(y \<mapsto> T))"
  by (auto simp: world_ext_def)

lemma allocation_facts:
  "W y = None \<Longrightarrow> heap_facts (W(y \<mapsto> T)) = insert (y,T) (heap_facts W)"
  by (auto simp: heap_facts_def split: if_splits)

lemma layout_add_alias:
  "heap_layout W h e \<Longrightarrow> W w = None \<Longrightarrow> W a \<noteq> None \<Longrightarrow> heap_layout W h ((w,a)#e)"
  by (simp only: heap_layout_def list.set; blast)

lemma layout_allocate:
  "heap_layout W h e \<Longrightarrow> W y = None \<Longrightarrow> W w = None \<Longrightarrow> y \<noteq> 0 \<Longrightarrow> w \<noteq> y \<Longrightarrow>
   y \<notin> set (map fst e) \<Longrightarrow> heap_layout (W(y \<mapsto> T)) ((y,i)#h) ((w,y)#e)"
  by (auto simp: heap_layout_def map_of_eq_None_iff image_iff split: if_splits)

lemma addr_fv_values:
  "w |\<notin>| fv_values fv_item h \<Longrightarrow> map_of h x = Some i \<Longrightarrow>
    (\<forall>v. v |\<in>| fv_item i \<longrightarrow> addr ((w,a)#e) v = addr e v)"
  by (induction h) (auto split: prod.splits if_splits)

lemma ss_mono:
  "ss B W G x ds T \<Longrightarrow> world_ext W V \<Longrightarrow> G \<subseteq> H \<Longrightarrow> ss B V H x ds T"
  by (rule st_entail(4)) (auto intro: sv_fact)

lemma item_ok_extend:
  assumes I: "item_ok B W r x i T" and E: "world_ext W V"
    and A: "\<forall>v. v |\<in>| fv_item i \<longrightarrow> r v = s v"
  shows "item_ok B V s x i T"
proof (cases i)
  case (item_obj ds)
  with A have R: "heap_defs r ds = heap_defs s ds" by (simp add: heap_defs_cong)
  from I item_obj have "ss B W (heap_facts W) x (heap_defs r ds) T" by simp
  from ss_mono[OF this E heap_facts_mono[OF E]] item_obj R show ?thesis by simp
next
  case (item_fun t)
  with A have R: "rn_trm r t = rn_trm s t" by (simp add: rn_trm_cong(1))
  from I item_fun show ?thesis
    using st_mono[OF _ E facts_insert_mono[OF heap_facts_mono[OF E]]] R
    by (auto simp: item_fun; blast)
qed

lemma heap_ok_add_alias:
  assumes H: "heap_ok B W e h" and F: "w |\<notin>| fv_values fv_item h"
  shows "heap_ok B W ((w,a)#e) h"
  unfolding heap_ok_def
proof (intro allI impI)
  fix x i T
  assume M: "map_of h x = Some i" and X: "W x = Some T"
  from H M X have I: "item_ok B W (addr e) x i T" by (simp add: heap_ok_def)
  have A: "\<forall>v. v |\<in>| fv_item i \<longrightarrow> addr e v = addr ((w,a)#e) v"
  proof (intro allI impI)
    fix v
    assume "v |\<in>| fv_item i"
    then show "addr e v = addr ((w,a)#e) v"
      using addr_fv_values[OF F M, rule_format, of v a e] by metis
  qed
  show "item_ok B W (addr ((w,a)#e)) x i T"
    by (rule item_ok_extend[OF I world_ext_refl A])
qed

lemma heap_ok_allocate:
  assumes H: "heap_ok B W e h" and E: "W y = None" and F: "w |\<notin>| fv_values fv_item h"
    and I: "item_ok B (W(y \<mapsto> T)) (addr ((w,y)#e)) y i T"
  shows "heap_ok B (W(y \<mapsto> T)) ((w,y)#e) ((y,i)#h)"
proof (unfold heap_ok_def, intro allI impI)
  fix x j S
  assume j: "map_of ((y,i)#h) x = Some j" and S: "(W(y \<mapsto> T)) x = Some S"
  show "item_ok B (W(y \<mapsto> T)) (addr ((w,y)#e)) x j S"
  proof (cases "x = y")
    case True
    with j S I show ?thesis by simp
  next
    case False
    with j S H have "item_ok B W (addr e) x j S" by (simp add: heap_ok_def)
    moreover from False j have J: "map_of h x = Some j" by simp
    from addr_fv_values[OF F J, of y e] have "\<forall>v. v |\<in>| fv_item j \<longrightarrow> addr e v = addr ((w,y)#e) v"
      by metis
    ultimately show ?thesis by (rule item_ok_extend[OF _ world_allocate[where W=W and y=y, OF E]])
  qed
qed

definition replace_item where
  "replace_item h x i = map (\<lambda>(y,j). (y, if y = x then i else j)) h"

lemma replace_keys [simp]:
  "map fst (replace_item h x i) = map fst h"
  by (induction h) (auto simp: replace_item_def split: prod.splits)

lemma replace_lookup:
  "map_of (replace_item h x i) y = map_option (\<lambda>j. if y = x then i else j) (map_of h y)"
  by (induction h) (auto simp: replace_item_def split: prod.splits)

lemma replace_lookup_None [simp]:
  "(map_of (replace_item h x i) y = None) = (map_of h y = None)"
  by (simp add: replace_lookup split: option.splits)

lemma layout_replace:
  assumes "heap_layout W h e"
  shows "heap_layout W (replace_item h x i) e"
  proof -
  have "heap_layout W (replace_item h x i) e = heap_layout W h e"
    unfolding heap_layout_def by (simp only: replace_keys replace_lookup_None)
  then show ?thesis by (simp add: assms)
qed

lemma heap_ok_replace:
  "heap_ok B W e h \<Longrightarrow> W x = Some T \<Longrightarrow> item_ok B W (addr e) x i T \<Longrightarrow>
    heap_ok B W e (replace_item h x i)"
  unfolding heap_ok_def by (auto simp: replace_lookup split: option.splits if_splits)

lemma heap_update_replace:
  "heap_layout W h e \<Longrightarrow> binds x (item_obj ds) h \<Longrightarrow> defs_update ds l a ds' \<Longrightarrow>
    heap_update h x l a (replace_item h x (item_obj ds'))"
  unfolding heap_update_def
  by (auto simp: heap_layout_def dom_env_def binds_def replace_lookup)

fun stack_ok where
  "stack_ok B W r stack_nil T = True"
| "stack_ok B W r (stack_cons fr fs) S = (case fr of frame_let t \<Rightarrow>
    (\<exists>T. (\<forall>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm r t)) T) \<and>
      stack_ok B W r fs T))"

lemma stack_ok_extend:
  "stack_ok B W r fs T \<Longrightarrow> world_ext W V \<Longrightarrow>
     (\<forall>v. v |\<in>| stack_fv fs \<longrightarrow> r v = s v) \<Longrightarrow> stack_ok B V s fs T"
proof (induction fs arbitrary: T)
  case stack_nil
  then show ?case by simp
next
  case (stack_cons fr fs)
  obtain t where fr: "fr = frame_let t" by (cases fr) auto
  from stack_cons.prems(1) fr obtain U where
    P: "\<forall>a. st B W (insert (a,T) (heap_facts W)) (open_rec_trm 0 a (rn_trm r t)) U"
    and K: "stack_ok B W r fs U" by auto
  from stack_cons.prems(3) fr have R: "rn_trm r t = rn_trm s t" by (simp add: rn_trm_cong(1))
  have "st B V (insert (a,T) (heap_facts V)) (open_rec_trm 0 a (rn_trm s t)) U" for a
    using st_mono[OF P[rule_format] stack_cons.prems(2)
      facts_insert_mono[OF heap_facts_mono[OF stack_cons.prems(2)]]] R by simp
  moreover have "stack_ok B V s fs U"
    by (rule stack_cons.IH[OF K stack_cons.prems(2)]) (use fr stack_cons.prems(3) in \<open>simp\<close>)
  ultimately show ?case by (auto simp: fr)
qed

lemma st_narrow_insert:
  assumes T: "st B W (insert (x,T) G) t U" and S: "sb B False W G S T"
  shows "st B W (insert (x,S) G) t U"
proof (rule st_entail(1)[OF T world_ext_refl])
  have "sv B W (insert (x,S) G) x T"
    by (rule sv_sub[OF sv_fact sv_sb_mono(2)[OF S world_ext_refl subset_insertI]]) simp
  then show "\<forall>y A. (y,A) \<in> insert (x,T) G \<longrightarrow> sv B W (insert (x,S) G) y A"
    by (auto intro: sv_fact)
qed

lemma stack_input:
  assumes K: "stack_ok B W r fs T" and S: "sb B False W (heap_facts W) S T"
  shows "stack_ok B W r fs S"
proof (cases fs)
  case stack_nil
  then show ?thesis by simp
next
  case (stack_cons fr ks)
  obtain t where fr: "fr = frame_let t" by (cases fr) auto
  from K stack_cons fr obtain U where
    P: "\<forall>a. st B W (insert (a,T) (heap_facts W)) (open_rec_trm 0 a (rn_trm r t)) U"
    and K': "stack_ok B W r ks U" by auto
  have "st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm r t)) U" for a
    using st_narrow_insert[OF P[rule_format] S] .
  with stack_cons fr K' show ?thesis by auto
qed

definition ready where
  "ready B W S t fs h e \<longleftrightarrow>
   heap_layout W h e \<and> heap_ok B W e h \<and> stack_ok B W (addr e) fs S \<and>
   st B W (heap_facts W) (rn_trm (addr e) t) S"

fun safe_config where
  "safe_config B (config_mk t fs h e lv) = (\<exists>W T. ready B W T t fs h e)"

lemma readyI:
  "heap_layout W h e \<Longrightarrow> heap_ok B W e h \<Longrightarrow> stack_ok B W (addr e) fs T \<Longrightarrow>
   st B W (heap_facts W) (rn_trm (addr e) t) T \<Longrightarrow> safe_config B (config_mk t fs h e lv)"
  by (auto simp: ready_def)

lemma fresh_var:
  obtains x where "fresh_in_config [x] c" "x \<noteq> 0"
  using obtain_fresh[of "fv_config c |\<union>| {|0|}"] by (auto simp: fresh_in_config_def)

lemma fresh_pair:
  obtains y w where "fresh_in_config [y,w] c" "y \<noteq> 0" "w \<noteq> y"
proof -
  obtain y where y: "y |\<notin>| fv_config c |\<union>| {|0|}" by (rule obtain_fresh)
  obtain w where w: "w |\<notin>| fv_config c |\<union>| {|y|}" by (rule obtain_fresh)
  show thesis by (rule that[of y w]) (use y w in \<open>auto simp: fresh_in_config_def\<close>)
qed

lemma fresh_excludes:
  "fresh_in_config xs c \<Longrightarrow> x \<in> set xs \<Longrightarrow> x |\<notin>| fv_config c"
  by (auto simp: fresh_in_config_def)

lemma dom_env_members [simp]:
  "x |\<in>| dom_env e \<longleftrightarrow> x \<in> set (map fst e)"
  by (simp add: dom_env_def fset_of_list.rep_eq)

lemma layout_fresh:
  "heap_layout W h e \<Longrightarrow> x |\<notin>| dom_env h \<Longrightarrow> W x = None"
  by (auto simp: heap_layout_def map_of_eq_None_iff)

lemma sv_world:
  "sv B W (heap_facts W) a T \<Longrightarrow> W a \<noteq> None"
  by (auto dest: sv_domain simp: heap_facts_def)

lemma rn_avar_free_iff [simp]:
  "rn_avar r a = avar_f x \<longleftrightarrow> (\<exists>v. a = avar_f v \<and> r v = x)"
  by (cases a) auto

section \<open>Progress and executions\<close>

definition can_continue where
  "can_continue B c \<longleftrightarrow> answer c \<or> (\<exists>d. red c d \<and> safe_config B d)"

lemma can_step:
  "red c d \<Longrightarrow> safe_config B d \<Longrightarrow> can_continue B c"
  by (auto simp: can_continue_def)

lemma progress_var:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and X: "sv B W (heap_facts W) (addr e x) T"
  shows "can_continue B (config_mk (trm_var (avar_f x)) fs h e lv)"
proof (cases fs)
  case stack_nil
  then show ?thesis by (auto simp: can_continue_def intro: answer.intros)
next
  case (stack_cons fr ks)
  obtain t where fr: "fr = frame_let t" by (cases fr) auto
  with K stack_cons obtain U where
    P: "st B W (insert (addr e x,T) (heap_facts W)) (open_rec_trm 0 (addr e x) (rn_trm (addr e) t)) U"
    and K': "stack_ok B W (addr e) ks U" by auto
  let ?c = "config_mk (trm_var (avar_f x)) fs h e lv"
  let ?d = "config_mk (open_rec_trm 0 x t) ks h e (fv_config ?c)"
  have "red ?c ?d" unfolding stack_cons fr by (rule red_let_var)
  moreover have "safe_config B ?d"
    by (rule readyI[OF L H K']) (simp add: st_discharge[OF P X])
  ultimately show ?thesis by (rule can_step)
qed

lemma progress_read:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and X: "sv B W (heap_facts W) (addr e w) (typ_rcd (dec_fld l S T))"
  shows "can_continue B (config_mk (trm_read (avar_f w) l) fs h e lv)"
proof -
  let ?c = "config_mk (trm_read (avar_f w) l) fs h e lv"
  obtain v where V: "fresh_in_config [v] ?c" by (rule fresh_var)
  from fresh_excludes[OF V] have
    Vh: "v |\<notin>| dom_env h" and Vf: "v |\<notin>| fv_values fv_item h"
    and Vk: "v |\<notin>| stack_fv fs" by simp_all
  obtain ds A a U where
    D: "binds (addr e w) (item_obj ds) h" "defs_has ds (def_fld l (avar_f a))"
       "sv B W (heap_facts W) a U" "sb B False W (heap_facts W) U T"
    using fld_lookup[OF L H X] by blast
  have wa: "binds w (addr e w) e" using heap_layout_alias[OF L X] .
  have Sa: "sv B W (heap_facts W) a T" using sv_sub[OF D(3,4)] .
  let ?e = "(v,a)#e"
  let ?d = "config_mk (trm_var (avar_f v)) fs h ?e (fv_config ?c)"
  have "red ?c ?d" using red_read[OF V wa D(1,2)] .
  moreover have "safe_config B ?d"
  proof (rule readyI)
    show "heap_layout W h ?e"
      by (rule layout_add_alias[OF L layout_fresh[OF L Vh] sv_world[OF Sa]])
    show "heap_ok B W ?e h" using heap_ok_add_alias[OF H Vf] .
    show "stack_ok B W (addr ?e) fs T"
      using stack_ok_extend[OF K world_ext_refl, of "addr ?e"] Vk by simp
    show "st B W (heap_facts W) (rn_trm (addr ?e) (trm_var (avar_f v))) T"
      using st_var[OF Sa] by simp
  qed
  ultimately show ?thesis by (rule can_step)
qed

lemma progress_write:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and X: "sv B W (heap_facts W) (addr e w) (typ_rcd (dec_fld l S T))"
    and A: "sv B W (heap_facts W) (addr e v) S"
  shows "can_continue B (config_mk (trm_write (avar_f w) l (avar_f v)) fs h e lv)"
proof -
  let ?x = "addr e w"
  let ?a = "addr e v"
  obtain ds V U where D:
    "binds ?x (item_obj ds) h" "W ?x = Some V"
    "ss B W (heap_facts W) ?x (heap_defs (addr e) ds) V"
    "member_sig V (label_fld l) = Some (dec_fld l U U)"
    "sb B False W (heap_facts W) S U" "sb B False W (heap_facts W) U T"
    using fld_lookup[OF L H X] by blast
  have A': "sv B W (heap_facts W) ?a U" using sv_sub[OF A D(5)] .
  obtain u where U: "defs_update (heap_defs (addr e) ds) l ?a u"
    "ss B W (heap_facts W) ?x u V"
    using ss_field_update[OF D(3,4) A'] by blast
  obtain ds' where ds': "u = heap_defs (addr e) ds'" "defs_update ds l ?a ds'"
    using heap_defs_update_raw[OF U(1)] by blast
  let ?h = "replace_item h ?x (item_obj ds')"
  let ?c = "config_mk (trm_write (avar_f w) l (avar_f v)) fs h e lv"
  let ?d = "config_mk (trm_var (avar_f v)) fs ?h e (fv_config ?c)"
  have I: "item_ok B W (addr e) ?x (item_obj ds') V" using U(2) ds'(1) by simp
  have "red ?c ?d"
    by (rule red_write[OF heap_update_replace[OF L D(1) ds'(2)] heap_layout_alias[OF L X] heap_layout_alias[OF L A]])
  moreover have "safe_config B ?d"
    by (rule readyI[OF layout_replace[OF L] heap_ok_replace[OF H D(2) I] K],
        simp add: st_var[OF sv_sub[OF A' D(6)]])
  ultimately show ?thesis by (rule can_step)
qed

lemma progress_apply:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs (open_rec_typ 0 (addr e v) T)"
    and X: "sv B W (heap_facts W) (addr e w) (typ_fun S T)"
    and A: "sv B W (heap_facts W) (addr e v) S"
  shows "can_continue B (config_mk (trm_apply (avar_f w) (avar_f v)) fs h e lv)"
proof -
  let ?c = "config_mk (trm_apply (avar_f w) (avar_f v)) fs h e lv"
  obtain t A' R where F: "binds (addr e w) (item_fun t) h"
    "rtranclp (fun_step B W (heap_facts W)) (A',R) (S,T)"
    "\<And>a. st B W (insert (a,A') (heap_facts W)) (open_rec_trm 0 a (rn_trm (addr e) t)) (open_rec_typ 0 a R)"
    using function_lookup[OF L H X] by blast
  let ?d = "config_mk (open_rec_trm 0 v t) fs h e (fv_config ?c)"
  have "red ?c ?d" by (rule red_apply[OF F(1) heap_layout_alias[OF L X]])
  moreover have "safe_config B ?d"
  proof (rule readyI[OF L H K])
    have "st B W (heap_facts W) (open_rec_trm 0 (addr e v) (rn_trm (addr e) t)) (open_rec_typ 0 (addr e v) T)"
      by (rule fun_chain_apply[OF F(2) _ refl A]) (auto intro: st_discharge[OF F(3)])
    then show "st B W (heap_facts W) (rn_trm (addr e) (open_rec_trm 0 v t)) (open_rec_typ 0 (addr e v) T)"
      by simp
  qed
  ultimately show ?thesis by (rule can_step)
qed

lemma progress_call:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs (open2T (addr e v) (addr e w) R)"
    and X: "sv B W (heap_facts W) (addr e w) (typ_rcd (dec_met l C A R))"
    and A: "sv B W (heap_facts W) (addr e v) A"
    and C: "sv B W (heap_facts W) (addr e w) (open_rec_typ 0 (addr e v) C)"
  shows "can_continue B (config_mk (trm_call (avar_f w) l (avar_f v)) fs h e lv)"
proof -
  let ?x = "addr e w"
  let ?a = "addr e v"
  let ?c = "config_mk (trm_call (avar_f w) l (avar_f v)) fs h e lv"
  obtain ds t C' A' R' where F: "binds ?x (item_obj ds) h" "defs_has ds (def_met l t)"
    "rtranclp (met_step B W (heap_facts W)) (C',A',R') (C,A,R)"
    "\<And>a. st B W (insert (?x,open_rec_typ 0 a C') (insert (a,A') (heap_facts W)))
          (open2t a ?x (rn_trm (addr e) t)) (open2T a ?x R')"
    using met_lookup[OF L H X] by blast
  let ?d = "config_mk (open2t v w t) fs h e (fv_config ?c)"
  have "red ?c ?d" using red_call[OF F(1,2) heap_layout_alias[OF L X]] .
  moreover have "safe_config B ?d"
  proof (rule readyI[OF L H K])
    have "st B W (heap_facts W) (open2t ?a ?x (rn_trm (addr e) t)) (open2T ?a ?x R)"
      by (rule met_chain_call[OF F(3) _ refl A C]) (clarify; rule st_discharge_two[OF F(4)]; assumption)
    then show "st B W (heap_facts W) (rn_trm (addr e) (open2t v w t)) (open2T ?a ?x R)"
      by simp
  qed
  ultimately show ?thesis by (rule can_step)
qed

lemma progress_let:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and X: "st B W (heap_facts W) (rn_trm (addr e) t) S"
    and U: "\<forall>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm (addr e) u)) T"
  shows "can_continue B (config_mk (trm_let t u) fs h e lv)"
proof -
  let ?c = "config_mk (trm_let t u) fs h e lv"
  let ?d = "config_mk t (stack_cons (frame_let u) fs) h e (fv_config ?c)"
  have "red ?c ?d" by (rule red_let_push)
  moreover have "safe_config B ?d" by (rule readyI[OF L H _ X]) (use U K in \<open>auto\<close>)
  ultimately show ?thesis by (rule can_step)
qed

lemma allocation_continues:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and U: "\<forall>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm (addr e) u)) T"
    and F: "fresh_in_config [y,w] (config_mk (trm_lit l u) fs h e lv)"
    and y: "y \<noteq> 0" "w \<noteq> y"
    and I: "item_ok B (W(y \<mapsto> P)) (addr ((w,y)#e)) y i P"
    and Y: "sv B (W(y \<mapsto> P)) (heap_facts (W(y \<mapsto> P))) y S"
  shows "safe_config B (config_mk (open_rec_trm 0 w u) fs ((y,i)#h) ((w,y)#e) lv')"
proof -
  let ?V = "W(y \<mapsto> P)"
  let ?e = "(w,y)#e"
  let ?r = "addr ?e"
  from F have yw: "W y = None" "W w = None" "y \<notin> set (map fst e)"
    "w |\<notin>| fv_values fv_item h" "w |\<notin>| stack_fv fs" "w |\<notin>| fv_trm u"
    by (auto simp: fresh_in_config_def intro: layout_fresh[OF L])
  have E: "world_ext W ?V" using world_allocate[where W=W and y=y, OF yw(1)] .
  have U': "st B ?V (insert (y,S) (heap_facts ?V)) (open_rec_trm 0 y (rn_trm (addr e) u)) T"
    using st_mono[OF U[rule_format] E facts_insert_mono[OF heap_facts_mono[OF E]]] .
  show ?thesis
  proof (rule readyI)
    show "heap_layout ?V ((y,i)#h) ?e"
      by (rule layout_allocate[OF L yw(1,2) y yw(3)])
    show "heap_ok B ?V ?e ((y,i)#h)" using heap_ok_allocate[OF H yw(1,4) I] .
    show "stack_ok B ?V ?r fs T" using stack_ok_extend[OF K E, of ?r] yw(5) by simp
    show "st B ?V (heap_facts ?V) (rn_trm ?r (open_rec_trm 0 w u)) T"
      using st_discharge[OF U' Y] yw(6) by simp
  qed
qed

lemma progress_lit:
  assumes L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and X: "sl B W (heap_facts W) (rn_lit (addr e) l) S"
    and U: "\<forall>a. st B W (insert (a,S) (heap_facts W)) (open_rec_trm 0 a (rn_trm (addr e) u)) T"
  shows "can_continue B (config_mk (trm_lit l u) fs h e lv)"
proof -
  let ?c = "config_mk (trm_lit l u) fs h e lv"
  obtain y w where F: "fresh_in_config [y,w] ?c" and y: "y \<noteq> 0" "w \<noteq> y"
    by (rule fresh_pair)
  from F have yw: "W y = None" "W w = None" "y \<notin> set (map fst e)"
    by (auto simp: fresh_in_config_def intro: layout_fresh[OF L])
  let ?e = "(w,y)#e"
  let ?r = "addr ?e"
  show ?thesis
  proof (cases l)
    case (lit_fun A t)
    with X obtain R where S: "S = typ_fun (rn_typ (addr e) A) R"
      and Body: "\<forall>a. st B W (insert (a,rn_typ (addr e) A) (heap_facts W))
        (open_rec_trm 0 a (rn_trm (addr e) t)) (open_rec_typ 0 a R)"
      by (auto elim!: sl_funE)
    let ?V = "W(y \<mapsto> S)"
    from F lit_fun have Fr: "w |\<notin>| fv_trm t" by (auto simp: fresh_in_config_def)
    have E: "world_ext W ?V" by (rule world_allocate) (rule yw)
    have Body': "st B ?V (insert (a,rn_typ (addr e) A) (heap_facts ?V))
              (open_rec_trm 0 a (rn_trm ?r t)) (open_rec_typ 0 a R)" for a
      using st_mono[OF Body[rule_format] E facts_insert_mono[OF heap_facts_mono[OF E]]] Fr by simp
    have I: "item_ok B ?V ?r y (item_fun t) S"
      using Body' S by auto
    have Y: "sv B ?V (heap_facts ?V) y S" by (simp add: heap_facts_def sv_fact)
    have FF: "fresh_in_config [y,w] (config_mk (trm_lit (lit_fun A t) u) fs h e lv)"
      using F unfolding lit_fun .
    have distinct: "y \<noteq> w" using y(2) by auto
    have Step: "red ?c (config_mk (open_rec_trm 0 w u) fs ((y,item_fun t)#h) ?e (fv_config ?c))"
      unfolding lit_fun by (rule red_let_fun[OF FF distinct])
    show ?thesis by (rule can_step[OF Step allocation_continues[OF L H K U F y I Y]])
  next
    case (lit_obj A ds)
    let ?A = "rn_typ (addr e) A"
    let ?P = "open_rec_typ 0 y ?A"
    let ?V = "W(y \<mapsto> ?P)"
    let ?G = "heap_facts ?V"
    let ?ds = "deref_defs ?e (open_rec_defs 0 w ds)"
    from X lit_obj obtain m where S: "S = typ_and (typ_bnd ?A) (if m then cap typ_bot typ_bot else typ_top)"
      and Ds: "ss B W (insert (y,?P) (heap_facts W)) y (open_rec_defs 0 y (rn_defs (addr e) ds)) ?P"
      by (auto elim!: sl_objE)
    from F lit_obj have Fr: "w |\<notin>| fv_defs ds" by (auto simp: fresh_in_config_def)
    have R: "rn_defs ?r (open_rec_defs 0 w ds) = open_rec_defs 0 y (rn_defs (addr e) ds)"
      using Fr by simp
    have W': "world_ext W ?V" by (rule world_allocate[where W=W and y=y, OF yw(1)])
    have L': "heap_layout ?V ((y,item_obj ?ds)#h) ?e"
      by (rule layout_allocate[OF L yw(1,2) y yw(3)])
    have Dom: "heap_facts ?V = insert (y,?P) (heap_facts W)"
      by (rule allocation_facts[where W=W and y=y, OF yw(1)])
    have Ds': "ss B ?V ?G y (rn_defs ?r (open_rec_defs 0 w ds)) ?P"
      unfolding R by (rule ss_mono[OF Ds W']) (simp add: Dom)
    from L' have Zero: "?V 0 = None" unfolding heap_layout_def by (elim conjE) assumption
    have U0: "\<forall>a. (\<exists>S. (a,S) \<in> ?G) \<longrightarrow> a \<noteq> 0"
    proof (intro allI impI)
      fix a
      assume "\<exists>S. (a,S) \<in> ?G"
      then obtain S where A: "?V a = Some S" by (auto simp only: heap_facts_def mem_Collect_eq case_prod_conv)
      from A Zero show "a \<noteq> 0" by (cases "a = 0") simp_all
    qed
    have Direct: "\<forall>w a. (w,a) \<in> set ?e \<longrightarrow> a \<notin> set (map fst ?e)"
      using heap_layout_direct[OF L'] by blast
    from heap_defs_alloc[OF Ds' U0 Direct] Ds'
    have I: "item_ok B ?V ?r y (item_obj ?ds) ?P" by simp
    have Y0: "sv B ?V ?G y ?P" by (simp add: heap_facts_def sv_fact)
    have Cap: "sv B ?V ?G y (if m then cap typ_bot typ_bot else typ_top)"
      using sv_sub[OF Y0 sb_top] sv_sub[OF Y0 sb_trans[OF sb_top sb_cap]]
      by (cases m) simp_all
    have Y: "sv B ?V ?G y S" using sv_and[OF sv_recI[OF Y0] Cap] S by simp
    have FF: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj A ds) u) fs h e lv)"
      using F unfolding lit_obj .
    have Step: "red ?c (config_mk (open_rec_trm 0 w u) fs ((y,item_obj ?ds)#h) ?e (fv_config ?c))"
      unfolding lit_obj by (rule red_let_obj[OF FF y(2)])
    show ?thesis by (rule can_step[OF Step allocation_continues[OF L H K U F y I Y]])
  qed
qed

lemma rn_avar_eq_free [simp]:
  "avar_f x = rn_avar r a \<longleftrightarrow> (\<exists>v. a = avar_f v \<and> r v = x)"
  by (cases a) auto

lemma ready_progress_aux:
  "st B W G t T \<Longrightarrow> t = rn_trm (addr e) raw \<Longrightarrow> G = heap_facts W \<Longrightarrow>
   heap_layout W h e \<Longrightarrow> heap_ok B W e h \<Longrightarrow> stack_ok B W (addr e) fs T \<Longrightarrow>
   can_continue B (config_mk raw fs h e lv)"
  "sl B W G l T \<Longrightarrow> True"
  "sd B W G x d D \<Longrightarrow> True"
  "ss B W G x ds T \<Longrightarrow> True"
proof (induction arbitrary: raw fs h e lv rule: st_sl_sd_ss.inducts)
  case st_var
  then show ?case by (cases raw; auto intro: progress_var)
next
  case st_apply
  then show ?case by (cases raw; auto intro: progress_apply)
next
  case st_read
  then show ?case by (cases raw; auto intro: progress_read)
next
  case st_write
  then show ?case by (cases raw; auto intro: progress_write)
next
  case st_call
  then show ?case by (cases raw; auto intro: progress_call[unfolded One_nat_def])
next
  case st_let
  then show ?case by (cases raw; auto intro: progress_let)
next
  case st_lit
  then show ?case by (cases raw; auto intro: progress_lit)
next
  case st_sub
  then show ?case by (blast intro: stack_input)
next
  case sl_fun
  then show ?case by (simp)
next
  case sl_obj
  then show ?case by (simp)
next
  case sd_typ
  then show ?case by (simp)
next
  case sd_fld
  then show ?case by (simp)
next
  case sd_met
  then show ?case by (simp)
next
  case ss_one
  then show ?case by (simp)
next
  case ss_cons
  then show ?case by (simp)
qed


lemma safe_progress:
  assumes "safe_config B c"
  shows "can_continue B c"
proof (cases c)
  case (config_mk t fs h e lv)
  with assms obtain W T where R: "ready B W T t fs h e" by auto
  from R have L: "heap_layout W h e" and H: "heap_ok B W e h"
    and K: "stack_ok B W (addr e) fs T"
    and P: "st B W (heap_facts W) (rn_trm (addr e) t) T"
    by (simp_all add: ready_def)
  from ready_progress_aux(1)[OF P refl refl L H K] show ?thesis using config_mk by simp
qed

lemma safe_execution:
  assumes safe: "safe_config B c"
  shows "(\<exists>n ca. answer ca \<and> red_closure c n ca) \<or> (\<forall>n. \<exists>cn. red_closure c n cn)"
proof (cases "\<exists>n ca. answer ca \<and> red_closure c n ca")
  case True
  then show ?thesis by blast
next
  case False
  have "\<exists>cn. red_closure c n cn \<and> safe_config B cn" for n
  proof (induction n)
    case 0
    with safe show ?case by (blast intro: red_closure.intros)
  next
    case (Suc n)
    then obtain cn where R: "red_closure c n cn" and S: "safe_config B cn" by blast
    from safe_progress[OF S] False R obtain d where "red cn d" "safe_config B d"
      by (auto simp: can_continue_def)
    with R show ?case by (blast intro: red_closure.intros)
  qed
  then show ?thesis by blast
qed

theorem soundness_initial:
  "(\<forall>n x. open_rec_trm n x t = t) \<Longrightarrow> (\<forall>n x. open_rec_typ n x tT = tT) \<Longrightarrow>
   ty_trm md ctx_empty objctx_empty [] t tT \<Longrightarrow>
   \<exists>c. config_initial t c \<and> ((\<exists>n ca. answer ca \<and> red_closure c n ca) \<or>
    (\<forall>n. \<exists>cn. red_closure c n cn))"
proof -
  assume T: "ty_trm md ctx_empty objctx_empty [] t tT"
  let ?c = "config_mk t stack_nil [] [] lv"
  let ?W = "\<lambda>x. None :: typ option"
  have L: "heap_layout ?W [] []" by (simp add: heap_layout_def)
  have H: "heap_ok (wide md) ?W [] []" by (simp add: heap_ok_def)
  have P: "st (wide md) ?W (heap_facts ?W) (rn_trm (addr []) t) (rn_typ (addr []) tT)"
    by (rule source_terms(1)[OF T refl ctx_models_empty])
  have "safe_config (wide md) ?c" by (rule readyI[OF L H _ P]) simp
  then show ?thesis using safe_execution config_initial.intros by blast
qed
end
