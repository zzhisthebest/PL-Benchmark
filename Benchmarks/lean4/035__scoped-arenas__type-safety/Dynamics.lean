import Typing
namespace Scoped
open Tm Ty Binding
local infixr:65 " ⊔ " => qor
local infix:40 " ⊑ " => Subq

inductive value : Tm → Prop
  | value_ttabs : value (ttabs t)
  | value_abs : value (tabs t)
  | value_cst : value tunit
  | value_loc : value (tloc l o)

inductive step : Tm → Store → Tm → Store → Prop
  | step_ttapp : step (ttapp (ttabs t)) σ (open_tm (ttabs t) tunit t) σ
  | step_beta : value v → step (tapp (tabs t) v) σ (open_tm (tabs t) v t) σ
  | step_ref : value v → step (tref v) σ (tloc (List.length σ) 0) ((some [v]) :: σ)
  | step_refat : value v → indexr l σ = some (some s) → step (trefat v (tloc l o)) σ (tloc l (List.length s)) (cinsert σ l (v))
  | step_deref : indexr l σ = some (some s) → indexr o s = some (v) → step (tderef (tloc l o)) σ v σ
  | step_assign : l < (List.length σ) → indexr l σ = some (some s) → o < (List.length s) → value v → step (tassign (tloc l o) v) σ tunit (supdate σ l o v)
  | step_twithr : value v → step (twithr v t) σ (twithc ((List.length σ)) (open_tm tunit (tloc (List.length σ) 0) t)) ((some [v]) :: σ)
  | step_twithc : value v → step (twithc l v) σ v (update σ l none)
  | step_c_tapp : step t σ t' σ' → step (ttapp t) σ (ttapp t') σ'
  | step_c_ref : step t σ t' σ' → step (tref t) σ (tref t') σ'
  | step_c_refat_l : value t2 → step t1 σ t1' σ' → step (trefat t1 t2) σ (trefat t1' t2) σ'
  | step_c_refat_r : step t2 σ t2' σ' → step (trefat t1 t2) σ (trefat t1 t2') σ'
  | step_c_deref : step t σ t' σ' → step (tderef t) σ (tderef t') σ'
  | step_c_app_l : step t1 σ t1' σ' → step (tapp t1 t2) σ (tapp t1' t2) σ'
  | step_c_app_r : value v → step t2 σ t2' σ' → step (tapp v t2) σ (tapp v t2') σ'
  | step_c_assign_l : step t1 σ t1' σ' → step (tassign t1 t2) σ (tassign t1' t2) σ'
  | step_c_assign_r : value v → step t2 σ t2' σ' → step (tassign v t2) σ (tassign v t2') σ'
  | step_c_twithr_l : step t1 σ t1' σ' → step (twithr t1 t2) σ (twithr t1' t2) σ'
  | step_c_twithc : step t σ t' σ' → step (twithc l t) σ (twithc l t') σ'

inductive vtp : SEnv → Qual → Qual → Tm → Ty → Qual → Prop
  | vtp_tabs : closed_tm 2 0 (List.length st) t → closed_ty 0 0 (List.length st) (TAll d3 d4 T3 T4) → closed_ty 0 0 (List.length st) (TAll d1 d2 T1 T2) → has_type [entry bind_ty false (T1) d1, entry bind_tm true ((TAll d1 d2 T1 T2)) df1] (df1 ⊔ (qF 0) ⊔ (qF 1)) st (open_tm' ([] : TEnv) t) (open_ty' ([] : TEnv) T2) (openq' ([] : TEnv) d2) → stp [] st T3 d3 T1 d1 → qstp [] st df1 df2 → stp [entry bind_ty false (T3) d3, entry bind_tm true ((TAll d1 d2 T1 T2)) (qFresh true)] st (open_ty' ([] : TEnv) T2) (openq' ([] : TEnv) d2) (open_ty' ([] : TEnv) T4) (openq' ([] : TEnv) d4) → d1 ⊑ df1 ⊔ (qFresh true) → ¬ Qual.fresh df1 → kill_sep ϰ df2 → kill_sep (local_locs t) df2 → vtp st ϰ φ (ttabs t) (TAll d3 d4 T3 T4) df2
  | vtp_base : closedQ 0 0 (List.length st) d → kill_sep ϰ d → vtp st ϰ φ tunit TUnit d
  | vtp_loc : closedQ 0 0 (List.length st) d → closed_ty 0 0 (List.length st) T → closedQ 0 0 (List.length st) q1 → closedQ 0 0 (List.length st) q2 → Qual.loc φ l → sindexr l o st = some (T,q1) → stp [] st T q_empty U q_empty → stp [] st U q_empty T q_empty → qstp [] st (qL l) d → ¬ Qual.fresh q1 → qstp [] st q1 q2 → qstp [] st q2 q1 → kill_sep ϰ d → vtp st ϰ φ (tloc l o) (TRef q2 U) d
  | vtp_abs : closed_tm 2 0 (List.length st) t → closedQ 0 0 (List.length st) df2 → closed_ty 0 0 (List.length st) (TFun d3 d4 T3 T4) → closed_ty 0 0 (List.length st) (TFun d1 d2 T1 T2) → has_type [entry bind_tm false (T1) d1, entry bind_tm true ((TFun d1 d2 T1 T2)) df1] (df1 ⊔ (qF 0) ⊔ (qF 1)) st (open_tm' ([] : TEnv) t) (open_ty' ([] : TEnv) T2) (openq' ([] : TEnv) d2) → stp [] st T3 d3 T1 d1 → qstp [] st df1 df2 → stp [entry bind_tm false (T3) d3, entry bind_tm true ((TFun d1 d2 T1 T2)) (qFresh true)] st (open_ty' ([] : TEnv) T2) (openq' ([] : TEnv) d2) (open_ty' ([] : TEnv) T4) (openq' ([] : TEnv) d4) → d1 ⊑ df1 ⊔ (qFresh true) → ¬ Qual.fresh df1 → kill_sep ϰ df2 → kill_sep (local_locs t) df2 → vtp st ϰ φ (tabs t) (TFun d3 d4 T3 T4) df2
  | vtp_top : vtp st ϰ φ t T d → vtp st ϰ φ t TTop d

end Scoped
