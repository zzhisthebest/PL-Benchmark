theory Pico_Syntax
  imports Main
begin

type_synonym var = "nat"
type_synonym method_name = "nat"
type_synonym class_name = "nat"
datatype q = Mut | Imm | RDM | RO | Lost | Bot
datatype q_f = Mut_f | Imm_f | RDM_f | RO_f
datatype q_c = Mut_c | Imm_c | RDM_c
datatype a = Assignable | Final | RDA
datatype qualified_type = Build_qualified_type (sqtype: "q") (sctype: "class_name")
type_synonym s_env = "qualified_type list"
datatype expr = ENull | EVar "var" | EField "var" "var"
datatype stmt = SSkip | SLocal "qualified_type" "var" | SVarAss "var" "expr" | SFldWrite "var" "var" "var" | SNew "var" "q_c" "class_name" "var list" | SCall "var" "var" "method_name" "var list" | SSeq "stmt" "stmt"
datatype field_type = Build_field_type (assignability: "a") (mutability: "q_f") (f_base_type: "class_name")
datatype field_def = Build_field_def (ftype: "field_type") (fname: "var")
datatype constructor_sig = Build_constructor_sig (cqualifier: "q_c") (cparams: "qualified_type list")
datatype constructor_def = Build_constructor_def (csignature: "constructor_sig")
datatype method_body = Build_method_body (mbody_stmt: "stmt") (mreturn: "var")
datatype method_scope = AbstractState | ConcreteState | ReadonlyState | TransitiveState
definition readonly_state_method_scope where "readonly_state_method_scope mt = (mt = ReadonlyState \<or> mt = TransitiveState)"
datatype method_sig = Build_method_sig (mscope: "method_scope") (mret: "qualified_type") (mname: "method_name") (mreceiver: "qualified_type") (mparams: "qualified_type list")
datatype method_def = Build_method_def (msignature: "method_sig") (mbody: "method_body")
datatype class_body = Build_class_body (fields: "field_def list") (constructor: "constructor_def") (methods: "method_def list")
datatype class_sig = Build_class_sig (class_qualifier: "q_c") (cname: "class_name") (super: "class_name option")
datatype class_def = Build_class_def (signature: "class_sig") (body: "class_body")
type_synonym class_table = "class_def list"
datatype q_r = Mut_r | Imm_r
datatype runtime_type = mkruntime_type (rqtype: "q_r") (rctype: "class_name")
type_synonym Loc = "nat"
datatype "value" = Null_a | Iot "Loc"
type_synonym var_mapping = "value list"
datatype r_env = mkr_env (vars: "var_mapping")
definition set_vars :: "r_env \<Rightarrow> var_mapping \<Rightarrow> r_env" where "set_vars r xs = mkr_env xs"
type_synonym fields_mapping = "value list"
datatype Obj = mkObj (rt_type: "runtime_type") (fields_map: "fields_mapping")
definition set_fields_map where "set_fields_map obj xs = mkObj (rt_type obj) xs"
type_synonym heap = "Obj list"

definition gget where "gget xs i = (if i < length xs then Some (xs ! i) else None)"
abbreviation runtime_getObj :: "heap \<Rightarrow> Loc \<Rightarrow> Obj option" where "runtime_getObj \<equiv> gget"
abbreviation getVal :: "value list \<Rightarrow> Loc \<Rightarrow> value option" where "getVal \<equiv> gget"
definition runtime_getVal where "runtime_getVal r = gget (vars r)"
abbreviation static_getType :: "s_env \<Rightarrow> Loc \<Rightarrow> qualified_type option" where "static_getType \<equiv> gget"
fun mapM :: "('a \<Rightarrow> 'b option) \<Rightarrow> 'a list \<Rightarrow> 'b list option" where
  "mapM f [] = Some []"
| "mapM f (x#xs) = (case (f x, mapM f xs) of (Some y, Some ys) \<Rightarrow> Some (y#ys) | _ \<Rightarrow> None)"
definition static_getType_list where "static_getType_list g = mapM (static_getType g)"
definition runtime_lookup_list where "runtime_lookup_list g = mapM (runtime_getVal g)"
definition update where "update i v xs = xs[i:=v]"
abbreviation find_class :: "class_table \<Rightarrow> class_name \<Rightarrow> class_def option" where "find_class \<equiv> gget"
definition bound where "bound ct c = map_option (class_qualifier \<circ> signature) (find_class ct c)"
definition vpa_mutability_qq_abstract_state :: "q \<Rightarrow> q \<Rightarrow> q" where
  "vpa_mutability_qq_abstract_state q1 q2 = (case (q1, q2) of (RO, RDM) \<Rightarrow> Lost | (q1, RDM) \<Rightarrow> q1 | (_, q2) \<Rightarrow> q2)"
definition vpa_mutability_tt_abstract_state :: "qualified_type \<Rightarrow> qualified_type \<Rightarrow> qualified_type" where
  "vpa_mutability_tt_abstract_state t1 t2 = Build_qualified_type (vpa_mutability_qq_abstract_state (sqtype t1) (sqtype t2)) (sctype t2)"
definition vpa_mutability_stype_fld_abstract_state :: "q \<Rightarrow> q_f \<Rightarrow> q" where
  "vpa_mutability_stype_fld_abstract_state q1 q2 = (case (q1, q2) of (RO, RDM_f) \<Rightarrow> Lost | (q1, RDM_f) \<Rightarrow> q1 | (_, Imm_f) \<Rightarrow> Imm | (_, Mut_f) \<Rightarrow> Mut | (_, RO_f) \<Rightarrow> RO)"
definition vpa_mutability_qq_readonly_state :: "q \<Rightarrow> q \<Rightarrow> q" where
  "vpa_mutability_qq_readonly_state q1 q2 = (case (q1, q2) of (RO, RDM) \<Rightarrow> Lost | (q1, RDM) \<Rightarrow> q1 | (Mut, Mut) \<Rightarrow> Mut | (_, Mut) \<Rightarrow> Lost | (_, q2) \<Rightarrow> q2)"
definition vpa_mutability_tt_readonly_state :: "qualified_type \<Rightarrow> qualified_type \<Rightarrow> qualified_type" where
  "vpa_mutability_tt_readonly_state t1 t2 = Build_qualified_type (vpa_mutability_qq_readonly_state (sqtype t1) (sqtype t2)) (sctype t2)"
definition vpa_mutability_stype_fld_readonly_state :: "q \<Rightarrow> q_f \<Rightarrow> q" where
  "vpa_mutability_stype_fld_readonly_state q1 q2 = (case (q1, q2) of (RO, RDM_f) \<Rightarrow> Lost | (q1, RDM_f) \<Rightarrow> q1 | (_, Imm_f) \<Rightarrow> Imm | (Mut, Mut_f) \<Rightarrow> Mut | (_, Mut_f) \<Rightarrow> Lost | (_, RO_f) \<Rightarrow> RO)"
definition vpa_assignability :: "q \<Rightarrow> a \<Rightarrow> a" where
  "vpa_assignability q1 a1 = (case (q1, a1) of (Mut, RDA) \<Rightarrow> Assignable | (_, Assignable) \<Rightarrow> Assignable | (_, _) \<Rightarrow> Final)"
definition vpa_assignability_cs_ts :: "q \<Rightarrow> a \<Rightarrow> a" where
  "vpa_assignability_cs_ts q1 a1 = (case (q1, a1) of (Mut, RDA) \<Rightarrow> Assignable | (Mut, Assignable) \<Rightarrow> Assignable | (_, _) \<Rightarrow> Final)"
definition vpa_mutability_bound :: "q \<Rightarrow> q_c \<Rightarrow> q" where
  "vpa_mutability_bound q1 q2 = (case (q1, q2) of (RO, RDM_c) \<Rightarrow> Lost | (q1, RDM_c) \<Rightarrow> q1 | (_, Imm_c) \<Rightarrow> Imm | (_, Mut_c) \<Rightarrow> Mut)"
definition vpa_mutability_constructor_fld :: "q_c \<Rightarrow> q_f \<Rightarrow> q" where
  "vpa_mutability_constructor_fld q1 q2 = (case (q1, q2) of (Imm_c, RDM_f) \<Rightarrow> Imm | (Mut_c, RDM_f) \<Rightarrow> Mut | (RDM_c, RDM_f) \<Rightarrow> RDM | (_, Imm_f) \<Rightarrow> Imm | (_, Mut_f) \<Rightarrow> Mut | (_, RO_f) \<Rightarrow> RO)"
definition vpa_mutability_rec_fld :: "q_r \<Rightarrow> q_f \<Rightarrow> q" where
  "vpa_mutability_rec_fld q1 q2 = (case (q1, q2) of (Imm_r, RDM_f) \<Rightarrow> Imm | (Mut_r, RDM_f) \<Rightarrow> Mut | (_, Imm_f) \<Rightarrow> Imm | (_, Mut_f) \<Rightarrow> Mut | (_, RO_f) \<Rightarrow> RO)"
definition vpa_mutability_runtime :: "q_r \<Rightarrow> q \<Rightarrow> q" where
  "vpa_mutability_runtime q1 q2 = (case (q1, q2) of (Imm_r, RDM) \<Rightarrow> Imm | (Mut_r, RDM) \<Rightarrow> Mut | (_, q2) \<Rightarrow> q2)"
definition vpa_mutability_object_creation :: "q_r \<Rightarrow> q_c \<Rightarrow> q_r" where
  "vpa_mutability_object_creation q1 q2 = (case (q1, q2) of (Imm_r, RDM_c) \<Rightarrow> Imm_r | (Mut_r, RDM_c) \<Rightarrow> Mut_r | (_, Imm_c) \<Rightarrow> Imm_r | (_, Mut_c) \<Rightarrow> Mut_r)"

inductive method_scope_subtype where
  "method_scope_subtype mt mt" | "method_scope_subtype ConcreteState AbstractState"
| "method_scope_subtype ReadonlyState AbstractState" | "method_scope_subtype TransitiveState AbstractState"
| "method_scope_subtype TransitiveState ConcreteState" | "method_scope_subtype TransitiveState ReadonlyState"
inductive q_subtype where
  "p \<noteq> Lost \<Longrightarrow> q_subtype p p" | "q_subtype p RO" | "q_subtype Bot p"
definition parent_lookup where "parent_lookup ct c = Option.bind (find_class ct c) (super \<circ> signature)"
inductive base_subtype where
  "c < length ct \<Longrightarrow> base_subtype ct c c"
| "base_subtype ct c d \<Longrightarrow> base_subtype ct d e \<Longrightarrow> base_subtype ct c e"
| "c < length ct \<Longrightarrow> d < length ct \<Longrightarrow> parent_lookup ct c = Some d \<Longrightarrow> base_subtype ct c d"
inductive qualified_type_subtype where
  "sctype a < length ct \<Longrightarrow> sctype b < length ct \<Longrightarrow> q_subtype (sqtype a) (sqtype b) \<Longrightarrow> base_subtype ct (sctype a) (sctype b) \<Longrightarrow> qualified_type_subtype ct a b"
| "qualified_type_subtype ct a b \<Longrightarrow> qualified_type_subtype ct b c \<Longrightarrow> qualified_type_subtype ct a c"
| "sctype a < length ct \<Longrightarrow> sqtype a \<noteq> Lost \<Longrightarrow> qualified_type_subtype ct a a"

end
