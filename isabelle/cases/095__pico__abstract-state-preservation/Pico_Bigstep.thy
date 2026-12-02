theory Pico_Bigstep
  imports Pico_Typing
begin
definition get_this_var_mapping where "get_this_var_mapping vm = (case vm of Iot k # _ \<Rightarrow> Some k | _ \<Rightarrow> None)"
definition r_muttype where "r_muttype h k = map_option (rqtype \<circ> rt_type) (runtime_getObj h k)"
definition r_basetype where "r_basetype h k = map_option (rctype \<circ> rt_type) (runtime_getObj h k)"
definition r_type where "r_type h k = map_option rt_type (runtime_getObj h k)"
definition update_field where "update_field h k f v = (case runtime_getObj h k of None \<Rightarrow> h | Some obj \<Rightarrow> update k (set_fields_map obj (update f v (fields_map obj))) h)"
definition vpa_mutability_runtime_bound_agree where "vpa_mutability_runtime_bound_agree r c =
  (case (r,c) of (Imm_r,RDM_c) \<Rightarrow> True | (Mut_r,RDM_c) \<Rightarrow> True | (Imm_r,Imm_c) \<Rightarrow> True | (Mut_r,Mut_c) \<Rightarrow> True | _ \<Rightarrow> False)"
definition wf_rtypeuse where "wf_rtypeuse ct r c = (case bound ct c of None \<Rightarrow> False | Some q \<Rightarrow> c < length ct \<and> vpa_mutability_runtime_bound_agree r q)"
definition qualifier_typable_context where "qualifier_typable_context r s ctx =
  (let q = vpa_mutability_runtime ctx s in q = RO \<or> q = Lost \<or> (case r of Imm_r \<Rightarrow> q = Imm | Mut_r \<Rightarrow> q = Mut))"
definition qualifier_typable_heap where "qualifier_typable_heap r q = (q = RO \<or> (case r of Imm_r \<Rightarrow> q = Imm | Mut_r \<Rightarrow> q = Mut))"
definition wf_obj where "wf_obj ct h k = (case runtime_getObj h k of None \<Rightarrow> False | Some obj \<Rightarrow>
  wf_rtypeuse ct (rqtype (rt_type obj)) (rctype (rt_type obj)) \<and>
  (\<exists>fs. CollectFields ct (rctype (rt_type obj)) fs \<and> length (fields_map obj) = length fs \<and>
    list_all2 (\<lambda>v d. case v of Null_a \<Rightarrow> True | Iot l \<Rightarrow>
      (case runtime_getObj h l of None \<Rightarrow> False | Some _ \<Rightarrow>
        (\<exists>r. r_type h l = Some r \<and> base_subtype ct (rctype r) (f_base_type (ftype d)) \<and>
          qualifier_typable_heap (rqtype r) (vpa_mutability_rec_fld (rqtype (rt_type obj)) (mutability (ftype d)))))) (fields_map obj) fs))"
definition wf_renv :: "class_table \<Rightarrow> r_env \<Rightarrow> heap \<Rightarrow> bool" where "wf_renv ct g h =
  (length (vars g) > 0 \<and> (\<exists>k. get_this_var_mapping (vars g) = Some k \<and> k < length h) \<and>
   list_all (\<lambda>v. case v of Null_a \<Rightarrow> True | Iot l \<Rightarrow> runtime_getObj h l \<noteq> None) (vars g))"
definition wf_heap where "wf_heap ct h = (\<forall>k < length h. wf_obj ct h k)"
definition wf_r_typable where "wf_r_typable ct h k t ctx = (case r_type h k of None \<Rightarrow> False | Some r \<Rightarrow>
    base_subtype ct (rctype r) (sctype t) \<and> qualifier_typable_context (rqtype r) (sqtype t) ctx)"
definition wf_r_config where "wf_r_config ct sg rg h = (wf_class_table ct \<and> wf_heap ct h \<and> wf_renv ct rg h \<and> wf_senv ct sg \<and>
  length sg = length (vars rg) \<and> (\<forall>k ctx. get_this_var_mapping (vars rg) = Some k \<longrightarrow> r_muttype h k = Some ctx \<longrightarrow>
  (\<forall>i < length sg. \<forall>t. gget sg i = Some t \<longrightarrow> (case runtime_getVal rg i of Some (Iot l) \<Rightarrow> wf_r_typable ct h l t ctx | Some Null_a \<Rightarrow> True | None \<Rightarrow> False))))"
datatype eval_result = OK | MUTATIONEXP | NPE
definition runtime_vpa_assignability where "runtime_vpa_assignability q a = (case (q,a) of (_,Assignable) \<Rightarrow> Assignable | (Mut_r,RDA) \<Rightarrow> Assignable | _ \<Rightarrow> Final)"
inductive eval_expr :: "class_table \<Rightarrow> r_env \<Rightarrow> heap \<Rightarrow> expr \<Rightarrow> value \<Rightarrow> eval_result \<Rightarrow> r_env \<Rightarrow> heap \<Rightarrow> bool" where
  EBS_Null: "eval_expr CT rG h ENull Null_a OK rG h"
| EBS_Val: "runtime_getVal rG x = Some v \<Longrightarrow> eval_expr CT rG h (EVar x) v OK rG h"
| EBS_Field: "runtime_getVal rG x = Some (Iot v) \<Longrightarrow> runtime_getObj h v = Some obj \<Longrightarrow> getVal (fields_map obj) f = Some v1 \<Longrightarrow> eval_expr CT rG h (EField x f) v1 OK rG h"
| EBS_Field_NPE: "runtime_getVal rG x = Some (Null_a) \<Longrightarrow> eval_expr CT rG h (EField x f) Null_a NPE rG h"

inductive eval_stmt :: "class_table \<Rightarrow> r_env \<Rightarrow> heap \<Rightarrow> stmt \<Rightarrow> eval_result \<Rightarrow> r_env \<Rightarrow> heap \<Rightarrow> bool" where
  SBS_Skip: "eval_stmt CT rG h SSkip OK rG h"
| SBS_Local: "runtime_getVal rG x = None \<Longrightarrow> eval_stmt CT rG h (SLocal T x) OK (set_vars rG ((vars rG) @ [Null_a]) ) h"
| SBS_Assign: "runtime_getVal rG x = Some v1 \<Longrightarrow> eval_expr CT rG h e v2 OK rG h \<Longrightarrow> eval_stmt CT rG h (SVarAss x e) OK (set_vars rG (update x v2 (vars rG))) h"
| SBS_Assign_NPE: "runtime_getVal rG x = Some v1 \<Longrightarrow> eval_expr CT rG h e v2 NPE rG h \<Longrightarrow> eval_stmt CT rG h (SVarAss x e) NPE rG h"
| SBS_FldWrite: "runtime_getVal rG x = Some (Iot loc_x) \<Longrightarrow> runtime_getObj h loc_x = Some obj \<Longrightarrow> getVal (fields_map obj) f = Some vf \<Longrightarrow> sf_assignability_rel CT (rctype (rt_type obj)) f a \<Longrightarrow> runtime_getVal rG y = Some val_y \<Longrightarrow> runtime_vpa_assignability (rqtype (rt_type obj)) a = Assignable \<Longrightarrow> h' = update_field h loc_x f val_y \<Longrightarrow> eval_stmt CT rG h (SFldWrite x f y) OK rG h'"
| SBS_FldWrite_NPE: "runtime_getVal rG x = Some (Null_a) \<Longrightarrow> eval_stmt CT rG h (SFldWrite x f y) NPE rG h"
| SBS_FldWrite_MUTATIONEXP: "runtime_getVal rG x = Some (Iot loc_x) \<Longrightarrow> runtime_getObj h loc_x = Some obj \<Longrightarrow> getVal (fields_map obj) f = Some vf \<Longrightarrow> sf_assignability_rel CT (rctype (rt_type obj)) f a \<Longrightarrow> runtime_getVal rG y = Some val_y \<Longrightarrow> runtime_vpa_assignability (rqtype (rt_type obj)) a = Final \<Longrightarrow> eval_stmt CT rG h (SFldWrite x f y) MUTATIONEXP rG h"
| SBS_New: "runtime_getVal rG 0 = Some (Iot l1) \<Longrightarrow> runtime_lookup_list rG ys = Some vals \<Longrightarrow> r_muttype h l1 = Some qthisr \<Longrightarrow> vpa_mutability_object_creation qthisr q_c = qadapted \<Longrightarrow> obj = mkObj (mkruntime_type qadapted c) (vals) \<Longrightarrow> h' = h @ [obj] \<Longrightarrow> rG' = (set_vars rG (update x (Iot (length h)) (vars rG))) \<Longrightarrow> eval_stmt CT rG h (SNew x q_c c ys) OK rG' h'"
| SBS_Call: "runtime_getVal rG y = Some (Iot ly) \<Longrightarrow> r_basetype h ly = Some cy \<Longrightarrow> FindMethodWithName CT cy m mdef  \<and>  mb = mbody mdef \<Longrightarrow> mstmt = (mbody_stmt mb) \<Longrightarrow> retvar = (mreturn mb) \<Longrightarrow> runtime_lookup_list rG zs = Some vals \<Longrightarrow> rG' = mkr_env (Iot ly  #  vals) \<Longrightarrow> eval_stmt CT rG' h mstmt OK rG'' h' \<Longrightarrow> runtime_getVal rG'' retvar = Some retval \<Longrightarrow> rG''' = (set_vars rG (update x retval (vars rG))) \<Longrightarrow> eval_stmt CT rG h (SCall x m y zs) OK rG''' h'"
| SBS_Call_NPE: "runtime_getVal rG y = Some (Null_a) \<Longrightarrow> eval_stmt CT rG h (SCall x m y zs) NPE rG h"
| SBS_Call_NPE_Body: "runtime_getVal rG y = Some (Iot ly) \<Longrightarrow> r_basetype h ly = Some cy \<Longrightarrow> FindMethodWithName CT cy m mdef  \<and>  mb = mbody mdef \<Longrightarrow> mstmt = (mbody_stmt mb) \<Longrightarrow> retvar = (mreturn mb) \<Longrightarrow> runtime_lookup_list rG zs = Some vals \<Longrightarrow> rG' = mkr_env (Iot ly  #  vals) \<Longrightarrow> eval_stmt CT rG' h mstmt NPE rG'' h' \<Longrightarrow> eval_stmt CT rG h (SCall x m y zs) NPE rG'' h'"
| SBS_Call_MUTATIONEXP_Body: "runtime_getVal rG y = Some (Iot ly) \<Longrightarrow> r_basetype h ly = Some cy \<Longrightarrow> FindMethodWithName CT cy m mdef  \<and>  mb = mbody mdef \<Longrightarrow> mstmt = (mbody_stmt mb) \<Longrightarrow> retvar = (mreturn mb) \<Longrightarrow> runtime_lookup_list rG zs = Some vals \<Longrightarrow> rG' = mkr_env (Iot ly  #  vals) \<Longrightarrow> eval_stmt CT rG' h mstmt MUTATIONEXP rG'' h' \<Longrightarrow> eval_stmt CT rG h (SCall x m y zs) MUTATIONEXP rG'' h'"
| SBS_Seq: "eval_stmt CT rG h s1 OK rG' h' \<Longrightarrow> eval_stmt CT rG' h' s2 OK rG'' h'' \<Longrightarrow> eval_stmt CT rG h (SSeq s1 s2) OK rG'' h''"
| SBS_Seq_NPE_first: "eval_stmt CT rG h s1 NPE rG' h' \<Longrightarrow> eval_stmt CT rG h (SSeq s1 s2) NPE rG' h'"
| SBS_Seq_NPE_second: "eval_stmt CT rG h s1 OK rG' h' \<Longrightarrow> eval_stmt CT rG' h' s2 NPE rG'' h'' \<Longrightarrow> eval_stmt CT rG h (SSeq s1 s2) NPE rG'' h''"
| SBS_Seq_MUTATIONEXP_first: "eval_stmt CT rG h s1 MUTATIONEXP rG' h' \<Longrightarrow> eval_stmt CT rG h (SSeq s1 s2) MUTATIONEXP rG' h'"
| SBS_Seq_MUTATIONEXP_second: "eval_stmt CT rG h s1 OK rG' h' \<Longrightarrow> eval_stmt CT rG' h' s2 MUTATIONEXP rG'' h'' \<Longrightarrow> eval_stmt CT rG h (SSeq s1 s2) MUTATIONEXP rG'' h''"

end
