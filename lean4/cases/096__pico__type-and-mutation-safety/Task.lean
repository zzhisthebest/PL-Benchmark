import PicoEval

namespace Pico
open q q_f q_c a method_scope q_r value expr stmt qualified_type class_def class_sig class_body field_def field_type constructor_def constructor_sig method_sig method_def method_body runtime_type r_env Obj eval_result

theorem preservation_pico :
  ∀ CT sΓ mt rΓ h stmt rΓ' h' sΓ'
    (Hwf     : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval   : eval_stmt CT rΓ h stmt OK rΓ' h'),
    wf_r_config CT sΓ' rΓ' h' := by sorry

theorem well_typed_no_mutation_exp :
  ∀ CT sΓ mt rΓ h stmt rΓ' h' sΓ'
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt MUTATIONEXP rΓ' h'),
    False := by sorry

end Pico
