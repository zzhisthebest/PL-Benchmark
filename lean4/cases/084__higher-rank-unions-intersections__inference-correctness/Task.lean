import Calculus

namespace HigherRank
open aworklist typ work conts

open typing_mode

theorem a_wl_red_chk_soundness (e : exp) (A : typ) :
    a_wf_exp [] e → a_wf_typ [] A → a_wl_red (aworklist_cons_work aworklist_empty (work_check e A)) →
    d_chk_inf [] e typingmode__chk A := by sorry

theorem a_wl_red_inf_soundness (e : exp) :
    a_wf_exp [] e → a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))) →
    ∃ A, d_chk_inf [] e typingmode__inf A := by sorry

theorem a_wl_red_chk_completeness (e : exp) (A : typ) :
    d_wf_exp [] e → d_wf_typ [] A → d_chk_inf [] e typingmode__chk A →
    a_wl_red (aworklist_cons_work aworklist_empty (work_check e A)) := by sorry

theorem a_wl_red_inf_completeness (e : exp) (A : typ) :
    d_wf_exp [] e → d_chk_inf [] e typingmode__inf A →
    a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))) := by sorry

end HigherRank
