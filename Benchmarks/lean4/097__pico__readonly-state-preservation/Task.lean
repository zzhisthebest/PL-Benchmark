import PicoEval

namespace Pico
open q q_f q_c a method_scope q_r value expr stmt qualified_type class_def class_sig class_body field_def field_type constructor_def constructor_sig method_sig method_def method_body runtime_type r_env Obj eval_result

inductive reachable (h : heap) : Loc → Loc → Prop where
  | rch_heap : ∀ l
      (Hdom : l < List.length h),
      reachable h l l
  | rch_step : ∀ l0 l1 obj f
      (Hdom    : l1 < List.length h)
      (Hobj    : runtime_getObj h l0 = some obj)
      (Hfield  : getVal obj.fields_map f = some (Iot l1)),
      reachable h l0 l1
  | rch_trans : ∀ l0 l1 l2
      (Hreach1 : reachable h l0 l1)
      (Hreach2 : reachable h l1 l2),
      reachable h l0 l2

def reachable_locations_from_vals (h : heap) (vs : List value) (l : Loc) :=
  ∃ root, Iot root ∈ vs ∧ reachable h root l

theorem readonly_state_preservation :
  ∀ CT sΓ mt rΓ h stmt rΓ' h' sΓ' x y mindex Ty mdef zs vals ly
         loc_arg C anyrq vals_arg f
    (Hstmt : stmt = (SCall x mindex y zs))
    (Hstatic_type : static_getType sΓ y = some Ty)
    (Hmethod_lookup : FindMethodWithName CT (sctype Ty) mindex mdef)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Hreadonly_scope : readonly_state_method_scope mt)
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hget_y : runtime_getVal rΓ y = some (Iot ly))
    (Hget_zs : runtime_lookup_list rΓ zs = some vals)
    (HinP: (reachable_locations_from_vals h (Iot ly :: vals)) loc_arg)
    (Harg_obj : runtime_getObj h loc_arg = some (mkObj (mkruntime_type anyrq C) vals_arg))
    (Hassign : sf_assignability_rel CT C f Final ∨ sf_assignability_rel CT C f RDA),
    ∃ vals_arg',
      runtime_getObj h' loc_arg = some (mkObj (mkruntime_type anyrq C) vals_arg') ∧
      gget vals_arg f = gget vals_arg' f := by sorry

theorem transitive_state_preservation :
  ∀ CT sΓ rΓ h stmt rΓ' h' sΓ' x y mindex Ty mdef zs vals ly
         loc_arg C anyrq vals_arg f
    (Hstmt : stmt = (SCall x mindex y zs))
    (Hstatic_type : static_getType sΓ y = some Ty)
    (Hmethod_lookup : FindMethodWithName CT (sctype Ty) mindex mdef)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ TransitiveState stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hget_y : runtime_getVal rΓ y = some (Iot ly))
    (Hget_zs : runtime_lookup_list rΓ zs = some vals)
    (HinP: (reachable_locations_from_vals h (Iot ly :: vals)) loc_arg)
    (Harg_obj : runtime_getObj h loc_arg = some (mkObj (mkruntime_type anyrq C) vals_arg)),
    ∃ vals_arg',
      runtime_getObj h' loc_arg = some (mkObj (mkruntime_type anyrq C) vals_arg') ∧
      gget vals_arg f = gget vals_arg' f := by sorry

end Pico
