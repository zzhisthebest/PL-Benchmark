import PicoTyping

namespace Pico
open q q_f q_c a method_scope q_r value expr stmt qualified_type class_def class_sig class_body field_def field_type constructor_def constructor_sig method_sig method_def method_body runtime_type r_env Obj

def get_this_var_mapping : var_mapping → Option Loc
  | Iot l :: _ => some l
  | Null_a :: _ => none
  | [] => none
def r_muttype (h : heap) (l : Loc) := (runtime_getObj h l).map fun o => o.rt_type.rqtype
def r_basetype (h : heap) (l : Loc) := (runtime_getObj h l).map fun o => o.rt_type.rctype
def r_type (h : heap) (l : Loc) := (runtime_getObj h l).map Obj.rt_type
def update_field (h : heap) (l : Loc) (f : var) (v : value) :=
  match runtime_getObj h l with
  | none => h
  | some o => update l (set_fields_map o (update f v o.fields_map)) h
def vpa_mutability_runtime_bound_agree : q_r → q_c → Bool
  | Imm_r, Mut_c | Mut_r, Imm_c => false
  | Imm_r, Imm_c | Mut_r, Mut_c | Imm_r, RDM_c | Mut_r, RDM_c => true
def wf_rtypeuse (ct : class_table) (qr : q_r) (c : class_name) : Prop :=
  match bound ct c with
  | none => False
  | some b => c < ct.length ∧ vpa_mutability_runtime_bound_agree qr b = true
def qualifier_typable_context (qr : q_r) (qs : q) (qcontext : q_r) : Prop :=
  match qr, vpa_mutability_runtime qcontext qs with
  | Imm_r, Imm | Mut_r, Mut | Imm_r, RO | Mut_r, RO | Imm_r, Lost | Mut_r, Lost => True
  | Imm_r, Mut | Mut_r, Imm | Imm_r, Bot | Mut_r, Bot | Imm_r, RDM | Mut_r, RDM => False
def qualifier_typable_heap : q_r → q → Prop
  | Imm_r, Imm | Mut_r, Mut | Imm_r, RO | Mut_r, RO => True
  | Imm_r, Mut | Mut_r, Imm | Imm_r, Bot | Mut_r, Bot | Imm_r, RDM | Mut_r, RDM | Imm_r, Lost | Mut_r, Lost => False
def wf_obj (ct : class_table) (h : heap) (l : Loc) : Prop :=
  match runtime_getObj h l with
  | none => False
  | some o =>
    wf_rtypeuse ct o.rt_type.rqtype o.rt_type.rctype ∧
    ∃ fs, CollectFields ct o.rt_type.rctype fs ∧ o.fields_map.length = fs.length ∧
      Forall₂ (fun v (fd : field_def) => match v with
        | Null_a => True
        | Iot k => match runtime_getObj h k with
          | none => False
          | some _ => ∃ rt, r_type h k = some rt ∧ base_subtype ct rt.rctype fd.ftype.f_base_type ∧
              qualifier_typable_heap rt.rqtype (vpa_mutability_rec_fld o.rt_type.rqtype fd.ftype.mutability))
        o.fields_map fs
def wf_renv (_ : class_table) (g : r_env) (h : heap) : Prop :=
  g.vars.length > 0 ∧ (∃ l, get_this_var_mapping g.vars = some l ∧ l < h.length) ∧
  All (fun v => match v with
    | Null_a => True
    | Iot l => match runtime_getObj h l with
      | none => False
      | some _ => True) g.vars
def wf_heap (ct : class_table) (h : heap) := ∀ l, l < h.length → wf_obj ct h l
def wf_r_typable (ct : class_table) (h : heap) (l : Loc) (st : qualified_type) (qc : q_r) : Prop :=
  match r_type h l with
  | some rt => base_subtype ct rt.rctype st.sctype ∧ qualifier_typable_context rt.rqtype st.sqtype qc
  | none => False
def wf_r_config (ct : class_table) (sg : s_env) (rg : r_env) (h : heap) : Prop :=
  wf_class_table ct ∧ wf_heap ct h ∧ wf_renv ct rg h ∧ wf_senv ct sg ∧ sg.length = rg.vars.length ∧
  ∀ l qc, get_this_var_mapping rg.vars = some l → r_muttype h l = some qc →
    ∀ i, i < sg.length → ∀ st, gget sg i = some st →
      match runtime_getVal rg i with
      | some (Iot k) => wf_r_typable ct h k st qc
      | some Null_a => True
      | none => False

inductive eval_result where
  | OK | MUTATIONEXP | NPE
open eval_result
def runtime_vpa_assignability : q_r → a → a
  | Imm_r, Assignable | Mut_r, Assignable | Mut_r, RDA => Assignable
  | Imm_r, Final | Mut_r, Final | Imm_r, RDA => Final

inductive eval_expr : class_table → r_env → heap → expr → value → eval_result → r_env → heap → Prop where
  | EBS_Null : ∀ CT rΓ h, eval_expr CT rΓ h ENull Null_a OK rΓ h
  | EBS_Val : ∀ CT rΓ h x v
      (Hval : runtime_getVal rΓ x = some v), eval_expr CT rΓ h (EVar x) v OK rΓ h
  | EBS_Field : ∀ CT rΓ h x f v o v1
      (Hval : runtime_getVal rΓ x = some (Iot v))
      (Hobj : runtime_getObj h v = some o)
      (Hfield : getVal o.fields_map f = some v1), eval_expr CT rΓ h (EField x f) v1 OK rΓ h
  | EBS_Field_NPE : ∀ CT rΓ h x f
      (Hnull : runtime_getVal rΓ x = some (Null_a)), eval_expr CT rΓ h (EField x f) Null_a NPE rΓ h

inductive eval_stmt : class_table → r_env → heap → stmt → eval_result → r_env → heap → Prop where
  | SBS_Skip : ∀ CT rΓ h, eval_stmt CT rΓ h SSkip OK rΓ h
  | SBS_Local : ∀ CT rΓ h T x
      (Hnone : runtime_getVal rΓ x = none), eval_stmt CT rΓ h (SLocal T x) OK (set_vars rΓ (rΓ.vars++[Null_a]) ) h
  | SBS_Assign : ∀ CT rΓ h x e v1 v2
      (Hval : runtime_getVal rΓ x = some v1)
      (Heval : eval_expr CT rΓ h e v2 OK rΓ h), eval_stmt CT rΓ h (SVarAss x e) OK (set_vars rΓ (update x v2 rΓ.vars)) h
  | SBS_Assign_NPE : ∀ CT rΓ h x e v1 v2
      (Hval : runtime_getVal rΓ x = some v1)
      (Heval : eval_expr CT rΓ h e v2 NPE rΓ h), eval_stmt CT rΓ h (SVarAss x e) NPE rΓ h
  | SBS_FldWrite : ∀ CT rΓ h x f y loc_x o a vf val_y h'
      (Hval_x : runtime_getVal rΓ x = some (Iot loc_x))
      (Hobj : runtime_getObj h loc_x = some o)
      (Hfield : getVal o.fields_map f = some vf)
      (Hassign : sf_assignability_rel CT (rctype (rt_type o)) f a)
      (Hval_y : runtime_getVal rΓ y = some val_y)
      (Hruntime_assignable : runtime_vpa_assignability (rqtype (rt_type o)) a = Assignable)
      (Hupdate : h' = update_field h loc_x f val_y), eval_stmt CT rΓ h (SFldWrite x f y) OK rΓ h'
  | SBS_FldWrite_NPE : ∀ CT rΓ h x f y
      (Hnull : runtime_getVal rΓ x = some (Null_a)), eval_stmt CT rΓ h (SFldWrite x f y) NPE rΓ h
  | SBS_FldWrite_MUTATIONEXP : ∀ CT rΓ h x f y loc_x o a vf val_y
      (Hval_x : runtime_getVal rΓ x = some (Iot loc_x))
      (Hobj : runtime_getObj h loc_x = some o)
      (Hfield : getVal o.fields_map f = some vf)
      (Hassign : sf_assignability_rel CT (rctype (rt_type o)) f a)
      (Hval_y : runtime_getVal rΓ y = some val_y)
      (Hfinal : runtime_vpa_assignability (rqtype (rt_type o)) a = Final), eval_stmt CT rΓ h (SFldWrite x f y) MUTATIONEXP rΓ h
  | SBS_New : ∀ CT rΓ h x (q_c:q_c) c ys l1 qthisr vals o qadapted rΓ' h'
      (Hthis : runtime_getVal rΓ 0 = some (Iot l1))
      (Hargs : runtime_lookup_list rΓ ys = some vals)
      (Hmut : r_muttype h l1 = some qthisr)
      (Hadapt : vpa_mutability_object_creation qthisr q_c = qadapted)
      (Hobj : o = mkObj (mkruntime_type qadapted c) (vals))
      (Hheap : h' = h++[o])
      (Henv : rΓ' = (set_vars rΓ (update x (Iot (List.length h)) rΓ.vars))), eval_stmt CT rΓ h (SNew x q_c c ys) OK rΓ' h'
  | SBS_Call : ∀ CT rΓ h x y m zs vals ly cy mdef mbody mstmt mret retval h' rΓ' rΓ'' rΓ'''
      (Hval_y : runtime_getVal rΓ y = some (Iot ly))
      (Hbase : r_basetype h ly = some cy)
      (Hfind : FindMethodWithName CT cy m mdef ∧ mbody = method_def.mbody mdef)
      (Hstmt : mstmt = mbody.mbody_stmt)
      (Hret : mret = mbody.mreturn)
      (Hargs : runtime_lookup_list rΓ zs = some vals)
      (Hframe : rΓ' = mkr_env (Iot ly :: vals))
      (Heval_body : eval_stmt CT rΓ' h mstmt OK rΓ'' h')
      (Hretval : runtime_getVal rΓ'' mret = some retval)
      (Henv : rΓ''' = (set_vars rΓ (update x retval rΓ.vars))), eval_stmt CT rΓ h (SCall x m y zs) OK rΓ''' h'
  | SBS_Call_NPE : ∀ CT rΓ h x y m zs
      (Hnull : runtime_getVal rΓ y = some (Null_a)), eval_stmt CT rΓ h (SCall x m y zs) NPE rΓ h
  | SBS_Call_NPE_Body : ∀ CT rΓ h x y m zs vals ly cy mdef mbody mstmt mret h' rΓ' rΓ''
      (Hval_y : runtime_getVal rΓ y = some (Iot ly))
      (Hbase : r_basetype h ly = some cy)
      (Hfind : FindMethodWithName CT cy m mdef ∧ mbody = method_def.mbody mdef)
      (Hstmt : mstmt = mbody.mbody_stmt)
      (Hret : mret = mbody.mreturn)
      (Hargs : runtime_lookup_list rΓ zs = some vals)
      (Hframe : rΓ' = mkr_env (Iot ly :: vals))
      (Heval_body : eval_stmt CT rΓ' h mstmt NPE rΓ'' h'), eval_stmt CT rΓ h (SCall x m y zs) NPE rΓ'' h'
  | SBS_Call_MUTATIONEXP_Body : ∀ CT rΓ h x y m zs vals ly cy mdef mbody mstmt mret h' rΓ' rΓ''
      (Hval_y : runtime_getVal rΓ y = some (Iot ly))
      (Hbase : r_basetype h ly = some cy)
      (Hfind : FindMethodWithName CT cy m mdef ∧ mbody = method_def.mbody mdef)
      (Hstmt : mstmt = mbody.mbody_stmt)
      (Hret : mret = mbody.mreturn)
      (Hargs : runtime_lookup_list rΓ zs = some vals)
      (Hframe : rΓ' = mkr_env (Iot ly :: vals))
      (Heval_body : eval_stmt CT rΓ' h mstmt MUTATIONEXP rΓ'' h'), eval_stmt CT rΓ h (SCall x m y zs) MUTATIONEXP rΓ'' h'
  | SBS_Seq : ∀ CT rΓ h s1 s2 rΓ' h' rΓ'' h''
      (Heval1 : eval_stmt CT rΓ h s1 OK rΓ' h')
      (Heval2 : eval_stmt CT rΓ' h' s2 OK rΓ'' h''), eval_stmt CT rΓ h (SSeq s1 s2) OK rΓ'' h''
  | SBS_Seq_NPE_first : ∀ CT rΓ h s1 s2 rΓ' h'
      (Heval1 : eval_stmt CT rΓ h s1 NPE rΓ' h'), eval_stmt CT rΓ h (SSeq s1 s2) NPE rΓ' h'
  | SBS_Seq_NPE_second : ∀ CT rΓ h s1 s2 rΓ' h' rΓ'' h''
      (Heval1 : eval_stmt CT rΓ h s1 OK rΓ' h')
      (Heval2 : eval_stmt CT rΓ' h' s2 NPE rΓ'' h''), eval_stmt CT rΓ h (SSeq s1 s2) NPE rΓ'' h''
  | SBS_Seq_MUTATIONEXP_first : ∀ CT rΓ h s1 s2 rΓ' h'
      (Heval1 : eval_stmt CT rΓ h s1 MUTATIONEXP rΓ' h'), eval_stmt CT rΓ h (SSeq s1 s2) MUTATIONEXP rΓ' h'
  | SBS_Seq_MUTATIONEXP_second : ∀ CT rΓ h s1 s2 rΓ' h' rΓ'' h''
      (Heval1 : eval_stmt CT rΓ h s1 OK rΓ' h')
      (Heval2 : eval_stmt CT rΓ' h' s2 MUTATIONEXP rΓ'' h''), eval_stmt CT rΓ h (SSeq s1 s2) MUTATIONEXP rΓ'' h''

end Pico
