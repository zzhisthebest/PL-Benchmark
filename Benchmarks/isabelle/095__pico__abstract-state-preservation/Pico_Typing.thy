theory Pico_Typing
  imports Pico_Syntax
begin

inductive CollectFields :: "class_table \<Rightarrow> class_name \<Rightarrow> field_def list \<Rightarrow> bool" where
  CF_NotFound: "find_class CT C = None \<Longrightarrow> CollectFields CT C []"
| CF_Object: "find_class CT C = Some decl \<Longrightarrow> super (signature decl) = None \<Longrightarrow> CollectFields CT C []"
| CF_Inherit: "find_class CT C = Some decl \<Longrightarrow> super (signature decl) = Some parent \<Longrightarrow> CollectFields CT parent parent_fields \<Longrightarrow> own_fields = Pico_Syntax.fields (body decl) \<Longrightarrow> CollectFields CT C (parent_fields  @  own_fields)"

inductive FieldLookup :: "class_table \<Rightarrow> class_name \<Rightarrow> var \<Rightarrow> field_def \<Rightarrow> bool" where
  FL_Found: "CollectFields CT C fs \<Longrightarrow> gget fs f = Some fdef \<Longrightarrow> FieldLookup CT C f fdef"

definition sf_def_rel where "sf_def_rel ct c f d = FieldLookup ct c f d"
definition sf_assignability_rel where "sf_assignability_rel ct c f a = (\<exists>d. FieldLookup ct c f d \<and> assignability (ftype d) = a)"
definition sf_mutability_rel where "sf_mutability_rel ct c f qf = (\<exists>d. FieldLookup ct c f d \<and> mutability (ftype d) = qf)"
definition constructor_def_lookup where "constructor_def_lookup ct c = map_option (constructor \<circ> body) (find_class ct c)"
definition constructor_sig_lookup where "constructor_sig_lookup ct c = map_option csignature (constructor_def_lookup ct c)"
definition eq_method_name :: "method_name \<Rightarrow> method_name \<Rightarrow> bool" where "eq_method_name a b = (a=b)"
definition gget_method where "gget_method ms m = List.find (\<lambda>d. eq_method_name (mname (msignature d)) m) ms"
definition wf_stypeuse where "wf_stypeuse ct q c = (case bound ct c of None \<Rightarrow> False | Some b \<Rightarrow> q_subtype (vpa_mutability_bound q b) q \<and> c < length ct)"
fun qf2q where "qf2q Mut_f = Mut" | "qf2q Imm_f = Imm" | "qf2q RDM_f = RDM" | "qf2q RO_f = RO"
definition wf_field where "wf_field ct fd = wf_stypeuse ct (qf2q (mutability (ftype fd))) (f_base_type (ftype fd))"
definition wf_senv where "wf_senv ct g = (length g > 0 \<and> list_all (\<lambda>t. wf_stypeuse ct (sqtype t) (sctype t)) g)"
inductive FindMethodWithName :: "class_table \<Rightarrow> class_name \<Rightarrow> method_name \<Rightarrow> method_def \<Rightarrow> bool" where
  FOM_Here: "find_class CT C = Some decl \<Longrightarrow> own_methods = methods (body decl) \<Longrightarrow> gget_method own_methods m = Some mdef \<Longrightarrow> FindMethodWithName CT C m mdef"
| FOM_Super: "find_class CT C = Some decl \<Longrightarrow> own_methods = methods (body decl) \<Longrightarrow> gget_method own_methods m = None \<Longrightarrow> super (signature decl) = Some parent \<Longrightarrow> FindMethodWithName CT parent m mdef \<Longrightarrow> FindMethodWithName CT C m mdef"

inductive expr_has_type :: "class_table \<Rightarrow> s_env \<Rightarrow> method_scope \<Rightarrow> expr \<Rightarrow> qualified_type \<Rightarrow> bool" where
  ET_Null: "wf_senv CT G \<Longrightarrow> class_name < length CT \<Longrightarrow> expr_has_type CT G mt ENull (Build_qualified_type q class_name)"
| ET_Var: "wf_senv CT G \<Longrightarrow> static_getType G x = Some T \<Longrightarrow> expr_has_type CT G mt (EVar x) T"
| ET_Field_abstract_state: "wf_senv CT G \<Longrightarrow> static_getType G x = Some T \<Longrightarrow> sf_def_rel CT (sctype T) f fDef \<Longrightarrow> mt = AbstractState  \<or>  mt = ConcreteState \<Longrightarrow> expr_has_type CT G mt (EField x f) (Build_qualified_type (vpa_mutability_stype_fld_abstract_state (sqtype T) (mutability (ftype fDef))) (f_base_type (ftype fDef)))"
| ET_Field_readonly_state: "wf_senv CT G \<Longrightarrow> static_getType G x = Some T \<Longrightarrow> sf_def_rel CT (sctype T) f fDef \<Longrightarrow> mt = ReadonlyState  \<or>  mt = TransitiveState \<Longrightarrow> expr_has_type CT G mt (EField x f) (Build_qualified_type (vpa_mutability_stype_fld_readonly_state (sqtype T) (mutability (ftype fDef))) (f_base_type (ftype fDef)))"

fun qc2q where "qc2q RDM_c = RDM" | "qc2q Imm_c = Imm" | "qc2q Mut_c = Mut"
definition vpa_mutability_constructor_param where "vpa_mutability_constructor_param qc t = Build_qualified_type (vpa_mutability_qq_abstract_state (qc2q qc) (sqtype t)) (sctype t)"
definition vpa_mutability_override where "vpa_mutability_override qc t = Build_qualified_type (vpa_mutability_qq_abstract_state (qc2q qc) (sqtype t)) (sctype t)"
definition method_override_compatible where
  "method_override_compatible ct qc overriding overridden =
   (mname overriding = mname overridden \<and> mscope overriding = mscope overridden \<and>
    qualified_type_subtype ct (mret overriding) (vpa_mutability_override qc (mret overridden)) \<and>
    list_all2 (\<lambda>a b. qualified_type_subtype ct (vpa_mutability_override qc a) b) (mparams overridden) (mparams overriding) \<and>
    q_subtype (sqtype (vpa_mutability_override qc (mreceiver overridden))) (sqtype (mreceiver overriding)))"
definition is_nonmutable_qualifier where "is_nonmutable_qualifier q = (q = RO \<or> q = Lost \<or> q = RDM \<or> q = Imm)"
definition signature_has_no_mutable_roots where "signature_has_no_mutable_roots ms = (is_nonmutable_qualifier (sqtype (mreceiver ms)) \<and> list_all (\<lambda>t. is_nonmutable_qualifier (sqtype t)) (mparams ms))"
definition get_this_qualified_type :: "s_env \<Rightarrow> qualified_type option" where "get_this_qualified_type g = gget g 0"
inductive stmt_typing :: "class_table \<Rightarrow> s_env \<Rightarrow> method_scope \<Rightarrow> stmt \<Rightarrow> s_env \<Rightarrow> bool" where
  ST_Skip: "wf_senv CT sG \<Longrightarrow> stmt_typing CT sG mt SSkip sG"
| ST_Local: "wf_senv CT sG \<Longrightarrow> wf_stypeuse CT (sqtype T) (sctype T) \<Longrightarrow> static_getType sG x = None \<Longrightarrow> sG' = sG  @  [T] \<Longrightarrow> static_getType sG' x = Some T \<Longrightarrow> stmt_typing CT sG mt (SLocal T x) sG'"
| ST_VarAss: "wf_senv CT sG \<Longrightarrow> expr_has_type CT sG mt e Te \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> x  \<noteq>  0 \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> qualified_type_subtype CT Te Tx \<Longrightarrow> stmt_typing CT sG mt (SVarAss x e) sG"
| ST_FldWrite_abstract_state: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType sG y = Some Ty \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> sf_def_rel CT (sctype Tx) f fieldT \<Longrightarrow> sf_assignability_rel CT (sctype Tx) f a \<Longrightarrow> qualified_type_subtype CT Ty (Build_qualified_type (vpa_mutability_stype_fld_abstract_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) \<Longrightarrow> vpa_assignability (sqtype Tx) a = Assignable \<Longrightarrow> stmt_typing CT sG AbstractState (SFldWrite x f y) sG"
| ST_FldWrite_concrete_state: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType sG y = Some Ty \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> sf_def_rel CT (sctype Tx) f fieldT \<Longrightarrow> sf_assignability_rel CT (sctype Tx) f a \<Longrightarrow> qualified_type_subtype CT Ty (Build_qualified_type (vpa_mutability_stype_fld_abstract_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) \<Longrightarrow> vpa_assignability_cs_ts (sqtype Tx) a = Assignable \<Longrightarrow> stmt_typing CT sG ConcreteState (SFldWrite x f y) sG"
| ST_FldWrite_readonly_state: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType sG y = Some Ty \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> sf_def_rel CT (sctype Tx) f fieldT \<Longrightarrow> sf_assignability_rel CT (sctype Tx) f a \<Longrightarrow> qualified_type_subtype CT Ty (Build_qualified_type (vpa_mutability_stype_fld_readonly_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) \<Longrightarrow> vpa_assignability (sqtype Tx) a = Assignable \<Longrightarrow> stmt_typing CT sG ReadonlyState (SFldWrite x f y) sG"
| ST_FldWrite_transitive_state: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType sG y = Some Ty \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> sf_def_rel CT (sctype Tx) f fieldT \<Longrightarrow> sf_assignability_rel CT (sctype Tx) f a \<Longrightarrow> qualified_type_subtype CT Ty (Build_qualified_type (vpa_mutability_stype_fld_readonly_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) \<Longrightarrow> vpa_assignability_cs_ts (sqtype Tx) a = Assignable \<Longrightarrow> stmt_typing CT sG TransitiveState (SFldWrite x f y) sG"
| S_New: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType_list sG args = Some argtypes \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> constructor_sig_lookup CT C = Some consig \<Longrightarrow> x  \<noteq>  0 \<Longrightarrow> vpa_mutability_bound (qc2q qc) (cqualifier consig) = qc2q qc \<Longrightarrow> list_all2 (\<lambda>arg T. qualified_type_subtype CT arg T) argtypes (map (vpa_mutability_constructor_param qc) (cparams consig)) \<Longrightarrow> qualified_type_subtype CT (Build_qualified_type (qc2q qc) C) Tx \<Longrightarrow> stmt_typing CT sG mt (SNew x qc C args) sG"
| ST_Call: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType sG y = Some Ty \<Longrightarrow> static_getType_list sG args = Some argtypes \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> FindMethodWithName CT (sctype Ty) m mdef \<Longrightarrow> x  \<noteq>  0 \<Longrightarrow> qualified_type_subtype CT (vpa_mutability_tt_abstract_state Ty (mret (msignature mdef))) Tx \<Longrightarrow> qualified_type_subtype CT Ty (vpa_mutability_tt_abstract_state Ty (mreceiver (msignature mdef)))  \<or>  (sqtype Ty = RO  \<and>  (sqtype (mreceiver (msignature mdef))) = RDM  \<and>  base_subtype CT (sctype Ty) (sctype (mreceiver (msignature mdef)))) \<Longrightarrow> list_all2 (\<lambda>arg T. qualified_type_subtype CT arg (vpa_mutability_tt_abstract_state Ty T)) argtypes (mparams (msignature mdef)) \<Longrightarrow> mt = AbstractState  \<or>  (mt = ConcreteState  \<and>  method_scope_subtype (mscope (msignature mdef)) ConcreteState) \<Longrightarrow> stmt_typing CT sG mt (SCall x m y args) sG"
| ST_Call_readonly_state: "wf_senv CT sG \<Longrightarrow> static_getType sG x = Some Tx \<Longrightarrow> static_getType sG y = Some Ty \<Longrightarrow> static_getType_list sG args = Some argtypes \<Longrightarrow> get_this_qualified_type sG = Some Tthis \<Longrightarrow> FindMethodWithName CT (sctype Ty) m mdef \<Longrightarrow> x  \<noteq>  0 \<Longrightarrow> (mscope (msignature mdef))  \<noteq>  AbstractState \<Longrightarrow> (mscope (msignature mdef))  \<noteq>  ConcreteState \<Longrightarrow> qualified_type_subtype CT (vpa_mutability_tt_readonly_state Ty (mret (msignature mdef))) Tx \<Longrightarrow> qualified_type_subtype CT Ty (vpa_mutability_tt_readonly_state Ty (mreceiver (msignature mdef)))  \<or>  (sqtype Ty = RO  \<and>  (sqtype (mreceiver (msignature mdef))) = RDM  \<and>  base_subtype CT (sctype Ty) (sctype (mreceiver (msignature mdef)))) \<Longrightarrow> list_all2 (\<lambda>arg T. qualified_type_subtype CT arg (vpa_mutability_tt_readonly_state Ty T)) argtypes (mparams (msignature mdef)) \<Longrightarrow> mt  \<noteq>  AbstractState \<Longrightarrow> mt  \<noteq>  ConcreteState \<Longrightarrow> method_scope_subtype (mscope (msignature mdef)) mt \<Longrightarrow> stmt_typing CT sG mt (SCall x m y args) sG"
| ST_Seq: "wf_senv CT sG \<Longrightarrow> stmt_typing CT sG mt s1 sG' \<Longrightarrow> stmt_typing CT sG' mt s2 sG'' \<Longrightarrow> stmt_typing CT sG mt (SSeq s1 s2) sG''"

definition wf_constructor_object where "wf_constructor_object ct c ctor =
  (parent_lookup ct c = None \<and> constructor_def_lookup ct c = Some ctor \<and> bound ct c = Some (cqualifier (csignature ctor)) \<and> cparams (csignature ctor) = [] \<and> CollectFields ct c [])"
definition wf_constructor where "wf_constructor ct c ctor =
  (bound ct c = Some (cqualifier ctor) \<and> list_all (\<lambda>t. wf_stypeuse ct (sqtype t) (sctype t)) (cparams ctor) \<and>
   (\<exists>ds. CollectFields ct c ds \<and> length (cparams ctor) = length ds \<and>
    list_all2 (\<lambda>t d. qualified_type_subtype ct (vpa_mutability_constructor_param (cqualifier ctor) t)
      (Build_qualified_type (vpa_mutability_constructor_fld (cqualifier ctor) (mutability (ftype d))) (f_base_type (ftype d)))) (cparams ctor) ds))"
definition wf_method where "wf_method ct c d = (let ms = msignature d; mb = mbody d; g = mreceiver ms # mparams ms in
   wf_stypeuse ct (sqtype (mret ms)) (sctype (mret ms)) \<and>
   (\<exists>g' t. stmt_typing ct g (mscope ms) (mbody_stmt mb) g' \<and> mreturn mb < length g' \<and> gget g' (mreturn mb) = Some t \<and>
     qualified_type_subtype ct t (mret ms) \<and>
     (\<forall>pd p md qc. find_class ct c = Some pd \<longrightarrow> super (signature pd) = Some p \<longrightarrow> bound ct c = Some qc \<longrightarrow> FindMethodWithName ct p (mname ms) md \<longrightarrow> method_override_compatible ct qc ms (msignature md)) \<and>
     sctype (mreceiver ms) = c \<and> (readonly_state_method_scope (mscope ms) \<longrightarrow> signature_has_no_mutable_roots ms)))"
inductive wf_class :: "class_table \<Rightarrow> class_def \<Rightarrow> bool" where
  WFObjectDef: "(super (signature cdef)) = None \<Longrightarrow> (class_qualifier (signature cdef)) = RDM_c \<Longrightarrow> (fields (body cdef)) = [] \<Longrightarrow> (methods (body cdef)) = [] \<Longrightarrow> (cname (signature cdef)) = class_name \<Longrightarrow> wf_constructor_object CT class_name (constructor (body cdef)) \<Longrightarrow> list_all (wf_field CT) (fields (body cdef)) \<Longrightarrow> distinct (map (\<lambda>mdef. mname (msignature mdef)) (methods (body cdef))) \<Longrightarrow> wf_class CT cdef"
| WFOtherDef: "super (signature d) = Some p \<Longrightarrow> cname (signature d) = c \<Longrightarrow> c > p \<Longrightarrow>
   wf_constructor ct c (csignature (constructor (body d))) \<and> list_all (wf_method ct c) (methods (body d)) \<and>
   distinct (map (\<lambda>md. mname (msignature md)) (methods (body d))) \<and>
   (case bound ct p of Some qp \<Rightarrow> (\<exists>fs. CollectFields ct c fs \<and> (class_qualifier (signature d) = qp \<or> qp = RDM_c) \<and> list_all (wf_field ct) fs) | None \<Rightarrow> CollectFields ct c []) \<Longrightarrow> wf_class ct d"
definition wf_class_table where "wf_class_table ct =
  (list_all (wf_class ct) ct \<and> (\<exists>d. find_class ct 0 = Some d \<and> super (signature d) = None) \<and>
  (\<forall>i d. i > 0 \<longrightarrow> find_class ct i = Some d \<longrightarrow> super (signature d) \<noteq> None) \<and>
  (\<forall>i d. find_class ct i = Some d \<longrightarrow> cname (signature d) = i))"

end
