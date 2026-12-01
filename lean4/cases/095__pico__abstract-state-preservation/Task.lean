import PicoEval

namespace Pico
open q q_f q_c a method_scope q_r value expr stmt qualified_type class_def class_sig class_body field_def field_type constructor_def constructor_sig method_sig method_def method_body runtime_type r_env Obj eval_result

def sf_mutability_rel (ct : class_table) (c : class_name) (f : var) (qual : q_f) :=
  ∃ fd, FieldLookup ct c f fd ∧ fd.ftype.mutability = qual

inductive reachable_abs (CT : class_table) (h : heap) : Loc → Loc → Prop where
  | reachable_abs_heap : ∀ l
      (Hdom : l < List.length h),
      reachable_abs CT h l l
  | reachable_abs_step : ∀ l0 l1 any C vals k
      (Hdom        : l1 < List.length h)
      (Hobj        : runtime_getObj h l0 = some (mkObj (mkruntime_type any C) vals))
      (Hfield      : gget vals k = some (Iot l1))
      (Hmut_abs    : sf_mutability_rel CT C k RDM_f ∨ sf_mutability_rel CT C k Imm_f)
      (Hassign_abs : sf_assignability_rel CT C k RDA ∨ sf_assignability_rel CT C k Final),
      reachable_abs CT h l0 l1
  | reachable_abs_trans : ∀ l0 l1 l2
      (Hreach1 : reachable_abs CT h l0 l1)
      (Hreach2 : reachable_abs CT h l1 l2),
      reachable_abs CT h l0 l2

theorem abstract_state_preservation :
  ∀ CT sΓ mt rΓ h stmt rΓ' h' sΓ' root C0 vals0 l C qr vals f
    (Himm_root : runtime_getObj h root = some (mkObj (mkruntime_type Imm_r C0) vals0))
    (Hreach : reachable_abs CT h root l)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hobj : runtime_getObj h l = some (mkObj (mkruntime_type qr C) vals))
    (Hprotected : sf_assignability_rel CT C f Final ∨
                  sf_assignability_rel CT C f RDA),
    ∃ vals',
      runtime_getObj h' l = some (mkObj (mkruntime_type qr C) vals') ∧
      gget vals f = gget vals' f := by sorry

end Pico
