import PicoSyntax

namespace Pico
open q q_f q_c a method_scope q_r value expr stmt qualified_type class_def class_sig class_body field_def field_type constructor_def constructor_sig method_sig method_def method_body runtime_type r_env Obj

inductive Forall₂ (r : α → β → Prop) : List α → List β → Prop where
  | nil : Forall₂ r [] []
  | cons : r x y → Forall₂ r xs ys → Forall₂ r (x :: xs) (y :: ys)

inductive All (p : α → Prop) : List α → Prop where
  | nil : All p []
  | cons : p x → All p xs → All p (x :: xs)

inductive CollectFields : class_table → class_name → List field_def → Prop where
  | CF_NotFound : ∀ CT C
      (Hnone : find_class CT C = none), CollectFields CT C []
  | CF_Object : ∀ CT C decl
      (Hfind : find_class CT C = some decl)
      (Hsuper : super (signature decl) = none), CollectFields CT C []
  | CF_Inherit : ∀ CT C decl parent parent_fields own_fields
      (Hfind : find_class CT C = some decl)
      (Hsuper : super (signature decl) = some parent)
      (Hparent_cf : CollectFields CT parent parent_fields)
      (Hown_fields : own_fields = class_body.fields (body decl)), CollectFields CT C (parent_fields ++ own_fields)

inductive FieldLookup : class_table → class_name → var → field_def → Prop where
  | FL_Found : ∀ CT C fields f fdef
      (Hcf : CollectFields CT C fields)
      (Hget : gget fields f = some fdef), FieldLookup CT C f fdef

def sf_def_rel (CT: class_table) (C: class_name) (f: var) (fdef: field_def) : Prop :=
  FieldLookup CT C f fdef

def sf_assignability_rel (CT: class_table) (C: class_name) (f: var) (a: a) : Prop :=
  ∃ fdef, FieldLookup CT C f fdef ∧ assignability (ftype fdef) = a

def constructor_def_lookup (CT : class_table) (C : class_name) : Option constructor_def :=
  match find_class CT C with | some decl => some (constructor (body decl)) | none => none 

def constructor_sig_lookup (CT : class_table) (C : class_name) : Option constructor_sig :=
  match constructor_def_lookup CT C with | some ctor => some (csignature ctor) | none => none 

def eq_method_name (m1 m2 : method_name) : Bool :=
  m1 == m2

def gget_method (methods : List method_def) (m : method_name) : Option method_def :=
  methods.find? (fun (mdef : method_def) => eq_method_name (mname (msignature mdef)) m)

def wf_stypeuse (CT : class_table) (q_use: q) (c: class_name) : Prop :=
  match bound CT c with | some q_bound => q_subtype (vpa_mutability_bound q_use q_bound) q_use ∧ c < List.length CT | none => False 

def qf2q (qf : q_f) : q :=
  match qf with | Mut_f => Mut | Imm_f => Imm | RDM_f => RDM | RO_f => RO 

def wf_field (CT : class_table) (fdef: field_def) : Prop :=
  wf_stypeuse CT (qf2q (mutability (ftype fdef))) (f_base_type (ftype fdef))

def wf_senv (CT : class_table) (sΓ : s_env) : Prop :=
  List.length sΓ > 0 ∧ All (fun T => wf_stypeuse CT (sqtype T) (sctype T)) sΓ

inductive FindMethodWithName : class_table → class_name → method_name → method_def → Prop where
  | FOM_Here : ∀ CT C decl own_methods m mdef
      (Hfind : find_class CT C = some decl)
      (Hown : own_methods = methods (body decl))
      (Hget_method : gget_method own_methods m = some mdef), FindMethodWithName CT C m mdef
  | FOM_Super : ∀ CT C decl parent m mdef own_methods
      (Hfind : find_class CT C = some decl)
      (Hown : own_methods = methods (body decl))
      (Hnot_here : gget_method own_methods m = none)
      (Hsuper : super (signature decl) = some parent)
      (Hparent_fmn : FindMethodWithName CT parent m mdef), FindMethodWithName CT C m mdef

inductive expr_has_type : class_table → s_env → method_scope → expr → qualified_type → Prop where
  | ET_Null : ∀ CT Γ mt q class_name
      (Hwf : wf_senv CT Γ)
      (Hdom : class_name < List.length CT), expr_has_type CT Γ mt ENull (qualified_type.mk q class_name)
  | ET_Var : ∀ CT Γ mt x T
      (Hwf : wf_senv CT Γ)
      (Hget : static_getType Γ x = some T), expr_has_type CT Γ mt (EVar x) T
  | ET_Field_abstract_state : ∀ CT Γ mt x T fDef f
      (Hwf : wf_senv CT Γ)
      (Hget_x : static_getType Γ x = some T)
      (Hfld_def : sf_def_rel CT (sctype T) f fDef)
      (Hmt : mt = AbstractState ∨ mt = ConcreteState), expr_has_type CT Γ mt (EField x f) (qualified_type.mk (vpa_mutability_stype_fld_abstract_state (sqtype T) (mutability (ftype fDef))) (f_base_type (ftype fDef)))
  | ET_Field_readonly_state : ∀ CT Γ mt x T fDef f
      (Hwf : wf_senv CT Γ)
      (Hget_x : static_getType Γ x = some T)
      (Hfld_def : sf_def_rel CT (sctype T) f fDef)
      (Hmt : mt = ReadonlyState ∨ mt = TransitiveState), expr_has_type CT Γ mt (EField x f) (qualified_type.mk (vpa_mutability_stype_fld_readonly_state (sqtype T) (mutability (ftype fDef))) (f_base_type (ftype fDef)))

def qc2q (qi : q_c) : q :=
  match qi with | RDM_c => RDM | Imm_c => Imm | Mut_c => Mut 

def vpa_mutability_constructor_param (qc : q_c) (T : qualified_type) : qualified_type :=
  qualified_type.mk (vpa_mutability_qq_abstract_state (qc2q qc) (sqtype T)) (sctype T)

def vpa_mutability_override (qc : q_c) (T : qualified_type) : qualified_type :=
  qualified_type.mk (vpa_mutability_qq_abstract_state (qc2q qc) (sqtype T)) (sctype T)

def method_override_compatible (CT : class_table) (qc : q_c)
    (overrider overridden : method_sig) : Prop :=
  mname overrider = mname overridden ∧ mscope overrider = mscope overridden ∧ qualified_type_subtype CT (mret overrider) (vpa_mutability_override qc (mret overridden)) ∧ Forall₂ (fun overridden_param overrider_param => qualified_type_subtype CT (vpa_mutability_override qc overridden_param) overrider_param) (mparams overridden) (mparams overrider) ∧ q_subtype (sqtype (vpa_mutability_override qc (mreceiver overridden))) (sqtype (mreceiver overrider))

def is_nonmutable_qualifier (qualifier : q) : Prop :=
  qualifier = RO ∨ qualifier = Lost ∨ qualifier = RDM ∨ qualifier = Imm

def signature_has_no_mutable_roots (msig : method_sig) : Prop :=
  is_nonmutable_qualifier (sqtype (mreceiver msig)) ∧ All (fun T => is_nonmutable_qualifier (sqtype T)) (mparams msig)

def get_this_qualified_type (sΓ : s_env) : Option qualified_type :=
  match sΓ with | [] => none | T_this :: _ => some T_this 

inductive stmt_typing : class_table → s_env → method_scope → stmt → s_env → Prop where
  | ST_Skip : ∀ CT sΓ mt
      (Hwf : wf_senv CT sΓ), stmt_typing CT sΓ mt SSkip sΓ
  | ST_Local : ∀ CT sΓ mt T x sΓ'
      (Hwf : wf_senv CT sΓ)
      (Hwf_T : wf_stypeuse CT (sqtype T) (sctype T))
      (Hnone : static_getType sΓ x = none)
      (Henv' : sΓ' = sΓ ++ [T])
      (Hget_x : static_getType sΓ' x = some T), stmt_typing CT sΓ mt (SLocal T x) sΓ'
  | ST_VarAss : ∀ CT sΓ mt x e Te Tthis Tx
      (Hwf : wf_senv CT sΓ)
      (Htype_e : expr_has_type CT sΓ mt e Te)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hnot_rcv : x ≠ 0)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hsub : qualified_type_subtype CT Te Tx), stmt_typing CT sΓ mt (SVarAss x e) sΓ
  | ST_FldWrite_abstract_state : ∀ CT sΓ x f y Tx Ty Tthis fieldT a
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_y : static_getType sΓ y = some Ty)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hfld_def : sf_def_rel CT (sctype Tx) f fieldT)
      (Hassign_rel : sf_assignability_rel CT (sctype Tx) f a)
      (Hsub : qualified_type_subtype CT Ty (qualified_type.mk (vpa_mutability_stype_fld_abstract_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))))
      (Hassignable : vpa_assignability (sqtype Tx) a = Assignable), stmt_typing CT sΓ AbstractState (SFldWrite x f y) sΓ
  | ST_FldWrite_concrete_state : ∀ CT sΓ x f y Tx Ty Tthis fieldT a
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_y : static_getType sΓ y = some Ty)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hfld_def : sf_def_rel CT (sctype Tx) f fieldT)
      (Hassign_rel : sf_assignability_rel CT (sctype Tx) f a)
      (Hsub : qualified_type_subtype CT Ty (qualified_type.mk (vpa_mutability_stype_fld_abstract_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))))
      (Hassignable : vpa_assignability_cs_ts (sqtype Tx) a = Assignable), stmt_typing CT sΓ ConcreteState (SFldWrite x f y) sΓ
  | ST_FldWrite_readonly_state : ∀ CT sΓ x f y Tx Ty Tthis fieldT a
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_y : static_getType sΓ y = some Ty)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hfld_def : sf_def_rel CT (sctype Tx) f fieldT)
      (Hassign_rel : sf_assignability_rel CT (sctype Tx) f a)
      (Hsub : qualified_type_subtype CT Ty (qualified_type.mk (vpa_mutability_stype_fld_readonly_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))))
      (Hassignable : vpa_assignability (sqtype Tx) a = Assignable), stmt_typing CT sΓ ReadonlyState (SFldWrite x f y) sΓ
  | ST_FldWrite_transitive_state : ∀ CT sΓ x f y Tx Ty Tthis fieldT a
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_y : static_getType sΓ y = some Ty)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hfld_def : sf_def_rel CT (sctype Tx) f fieldT)
      (Hassign_rel : sf_assignability_rel CT (sctype Tx) f a)
      (Hsub : qualified_type_subtype CT Ty (qualified_type.mk (vpa_mutability_stype_fld_readonly_state (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))))
      (Hassignable : vpa_assignability_cs_ts (sqtype Tx) a = Assignable), stmt_typing CT sΓ TransitiveState (SFldWrite x f y) sΓ
  | S_New : ∀ CT sΓ mt x Tx (qc:q_c) C args argtypes Tthis consig
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_args : static_getType_list sΓ args = some argtypes)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hconsig : constructor_sig_lookup CT C = some consig)
      (Hnot_rcv : x ≠ 0)
      (Hqc : vpa_mutability_bound (qc2q qc) (cqualifier consig) = qc2q qc)
      (Harg_sub : Forall₂ (fun arg T => qualified_type_subtype CT arg T) argtypes (List.map (vpa_mutability_constructor_param qc) consig.cparams))
      (Hresult_sub : qualified_type_subtype CT (qualified_type.mk (qc2q qc) C) Tx), stmt_typing CT sΓ mt (SNew x qc C args) sΓ
  | ST_Call : ∀ CT sΓ mt x m y args argtypes Tthis Tx Ty mdef
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_y : static_getType sΓ y = some Ty)
      (Hget_args : static_getType_list sΓ args = some argtypes)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hfind_m : FindMethodWithName CT (sctype Ty) m mdef)
      (Hnot_rcv : x ≠ 0)
      (Hret_sub : qualified_type_subtype CT (vpa_mutability_tt_abstract_state Ty (mret (msignature mdef))) Tx)
      (Hrcv_sub : qualified_type_subtype CT Ty (vpa_mutability_tt_abstract_state Ty (mreceiver (msignature mdef))) ∨ (sqtype Ty = RO ∧ mdef.msignature.mreceiver.sqtype = RDM ∧ base_subtype CT (sctype Ty) mdef.msignature.mreceiver.sctype))
      (Harg_sub : Forall₂ (fun arg T => qualified_type_subtype CT arg (vpa_mutability_tt_abstract_state Ty T)) argtypes (mparams (msignature mdef)))
      (Hscope : mt = AbstractState ∨ (mt = ConcreteState ∧ method_scope_subtype mdef.msignature.mscope ConcreteState)), stmt_typing CT sΓ mt (SCall x m y args) sΓ
  | ST_Call_readonly_state : ∀ CT sΓ mt x m y args argtypes Tthis Tx Ty mdef
      (Hwf : wf_senv CT sΓ)
      (Hget_x : static_getType sΓ x = some Tx)
      (Hget_y : static_getType sΓ y = some Ty)
      (Hget_args : static_getType_list sΓ args = some argtypes)
      (Hthis : get_this_qualified_type sΓ = some Tthis)
      (Hfind_m : FindMethodWithName CT (sctype Ty) m mdef)
      (Hnot_rcv : x ≠ 0)
      (Hmt_not_abs : mdef.msignature.mscope ≠ AbstractState)
      (Hmt_not_cs : mdef.msignature.mscope ≠ ConcreteState)
      (Hret_sub : qualified_type_subtype CT (vpa_mutability_tt_readonly_state Ty (mret (msignature mdef))) Tx)
      (Hrcv_sub : qualified_type_subtype CT Ty (vpa_mutability_tt_readonly_state Ty (mreceiver (msignature mdef))) ∨ (sqtype Ty = RO ∧ mdef.msignature.mreceiver.sqtype = RDM ∧ base_subtype CT (sctype Ty) mdef.msignature.mreceiver.sctype))
      (Harg_sub : Forall₂ (fun arg T => qualified_type_subtype CT arg (vpa_mutability_tt_readonly_state Ty T)) argtypes (mparams (msignature mdef)))
      (Hmt_not_abs2 : mt ≠ AbstractState)
      (Hmt_not_cs2 : mt ≠ ConcreteState)
      (Hmt_sub : method_scope_subtype mdef.msignature.mscope mt), stmt_typing CT sΓ mt (SCall x m y args) sΓ
  | ST_Seq : ∀ CT sΓ mt s1 sΓ' s2 sΓ''
      (Hwf : wf_senv CT sΓ)
      (Htype1 : stmt_typing CT sΓ mt s1 sΓ')
      (Htype2 : stmt_typing CT sΓ' mt s2 sΓ''), stmt_typing CT sΓ mt (SSeq s1 s2) sΓ''

def wf_constructor_object (CT : class_table) (C : class_name) (ctor : constructor_def) : Prop :=
  parent_lookup CT C = none ∧ constructor_def_lookup CT C = some ctor ∧ let signatureVal := csignature ctor; let q_c := cqualifier signatureVal; some q_c = bound CT C ∧ cparams signatureVal = [] ∧ CollectFields CT C []

def wf_constructor (CT : class_table) (c : class_name) (ctor : constructor_sig) : Prop :=
  bound CT c = some (cqualifier ctor) ∧ All (fun T => wf_stypeuse CT (sqtype T) (sctype T)) (cparams ctor) ∧ ∃ field_defs, CollectFields CT c field_defs ∧ List.length (cparams ctor) = List.length field_defs ∧ Forall₂ (fun param_type field_def => qualified_type_subtype CT (vpa_mutability_constructor_param (cqualifier ctor) param_type) { sqtype := vpa_mutability_constructor_fld (cqualifier ctor) (mutability (ftype field_def)), sctype := f_base_type (ftype field_def) }) (cparams ctor) field_defs

def wf_method (CT : class_table) (C : class_name) (mdef : method_def) : Prop :=
  let mscope := mdef.msignature.mscope; let msig := msignature mdef; let methodbody := mbody mdef; let mbodystmt := mbody_stmt methodbody; let sΓ := msig.mreceiver :: msig.mparams; wf_stypeuse CT (sqtype (mret msig)) (sctype (mret msig)) ∧ ∃ sΓ' mbodyrettype, stmt_typing CT sΓ mscope mbodystmt sΓ' ∧ let mbodyretvar := mreturn methodbody; mbodyretvar < List.length sΓ' ∧ gget sΓ' mbodyretvar = some mbodyrettype ∧ qualified_type_subtype CT mbodyrettype (mret msig) ∧ (∀ parent_def parent mdef_parent qc, find_class CT C = some parent_def → super (signature parent_def) = some parent → bound CT C = some qc → FindMethodWithName CT parent (mname msig) mdef_parent → method_override_compatible CT qc msig (msignature mdef_parent)) ∧ sctype (mreceiver msig) = C ∧ (readonly_state_method_scope mscope → signature_has_no_mutable_roots msig)

inductive wf_class : class_table → class_def → Prop where
  | WFObjectDef : ∀ CT (cdef : class_def) class_name
      (Hno_super : cdef.signature.super = none)
      (Hrdm : cdef.signature.class_qualifier = RDM_c)
      (Hno_fields : cdef.body.fields = [])
      (Hno_methods : cdef.body.methods = [])
      (Hcname : cdef.signature.cname = class_name)
      (Hwf_ctor : wf_constructor_object CT class_name cdef.body.constructor)
      (Hwf_fields : All (wf_field CT) cdef.body.fields)
      (Hnodup : List.Nodup (List.map (fun (mdef : method_def) => mname (msignature mdef)) cdef.body.methods)), wf_class CT cdef
  | WFOtherDef : ∀ CT (cdef : class_def) superC thisC
      (Hsuper : cdef.signature.super = some superC)
      (Hcname : cdef.signature.cname = thisC)
      (Hordering : thisC > superC), (let signatureVal := cdef.signature; let bod := cdef.body; let C := cname signatureVal; let qC := class_qualifier signatureVal; (wf_constructor CT C (csignature (constructor bod)) ∧ All (wf_method CT C) (methods bod) ∧ List.Nodup (List.map (fun (mdef : method_def) => mname (msignature mdef)) (methods bod)) ∧ match bound CT superC with | some q_super => ∃ fs, CollectFields CT C fs ∧ (qC = q_super ∨ q_super = RDM_c) ∧ All (wf_field CT) fs | none => CollectFields CT C [] )) → wf_class CT cdef

def wf_class_table (CT : class_table) : Prop :=
  let object_class_at_zero := ∃ obj_def, find_class CT 0 = some obj_def ∧ super (signature obj_def) = none; let non_object_classes_extend_object := ∀ i decl, i > 0 → find_class CT i = some decl → super (signature decl) ≠ none; let class_name_matches_index := ∀ i decl, find_class CT i = some decl → cname (signature decl) = i; All (wf_class CT) CT ∧ object_class_at_zero ∧ non_object_classes_extend_object ∧ class_name_matches_index

end Pico
