import QualEnv
namespace Scoped
open Var Tm Ty Binding

def entry (tag : Binding) (self : Bool) (t : Ty) (q : Qual) : Entry := (((tag,self),t),q)

local infixr:65 " ⊔ " => qor
local infix:40 " ⊑ " => Subq

inductive qstp : TEnv → SEnv → Qual → Qual → Prop
  | qs_sq : d1 ⊑ d2 → closedQ 0 ((List.length Γ)) ((List.length st)) d2 → qstp Γ st d1 d2
  | qs_self : indexr f Γ = some ((entry bind_tm true ((TFun d1 d2 T1 T2)) df)) → closedQ 0 f ((List.length st)) df → ¬ Qual.fresh df → qstp Γ st (df ⊔ (qF f)) (qF f)
  | qs_self_all : indexr f Γ = some ((entry bind_tm true ((TAll d1 d2 T1 T2)) df)) → closedQ 0 f ((List.length st)) df → ¬ Qual.fresh df → qstp Γ st (df ⊔ (qF f)) (qF f)
  | qs_qvar : indexr x Γ = some ((entry bind_tm b (U) q1)) → closed_ty 0 x ((List.length st)) U → closedQ 0 x ((List.length st)) q1 → ¬ Qual.fresh q1 → qstp Γ st (qF x) q1
  | qs_qvar_ty : indexr x Γ = some ((entry bind_ty b (U) q1)) → closed_ty 0 x ((List.length st)) U → closedQ 0 x ((List.length st)) q1 → ¬ Qual.fresh q1 → qstp Γ st (qF x) q1
  | qs_cong : qstp Γ st d1 d2 → closedQ 0 ((List.length Γ)) ((List.length st)) q → qstp Γ st (q ⊔ d1) (q ⊔ d2)
  | qs_trans : qstp Γ st d1 d2 → qstp Γ st d2 d3 → qstp Γ st d1 d3

inductive stp : TEnv → SEnv → Ty → Qual → Ty → Qual → Prop
  | s_top : closed_ty 0 ((List.length Γ)) ((List.length st)) T → qstp Γ st d1 d2 → stp Γ st T d1 TTop d2
  | s_tvar_refl : indexr x Γ = some v → qstp Γ st d1 d2 → stp Γ st (TVar (varF x)) d1 (TVar (varF x)) d2
  | s_tvar_trans : indexr x Γ = some ((entry bind_ty false (T1) d0)) → closed_ty 0 0 ((List.length st)) T1 → stp Γ st T1 d1 T2 d2 → stp Γ st (TVar (varF x)) d1 T2 d2
  | s_all : closed_ty 0 ((List.length Γ)) ((List.length st)) (TAll d1 d2 T1 T2) → closed_ty 0 ((List.length Γ)) ((List.length st)) (TAll d3 d4 T3 T4) → qstp Γ st d5 d6 → stp Γ st T3 d3 T1 d1 → stp ((entry bind_ty false (T3) d3) :: (entry bind_tm true (TAll d1 d2 T1 T2) (qFresh true)) :: Γ) st (open_ty' Γ T2) (openq' Γ d2) (open_ty' Γ T4) (openq' Γ d4) → stp Γ st (TAll d1 d2 T1 T2) d5 (TAll d3 d4 T3 T4) d6
  | s_base : qstp Γ st d1 d2 → stp Γ st TUnit d1 TUnit d2
  | s_ref : qstp Γ st d1 d2 → stp Γ st T1 q_empty T2 q_empty → stp Γ st T2 q_empty T1 q_empty → qstp Γ st q1 q2 → qstp Γ st q2 q1 → stp Γ st (TRef q1 T1) d1 (TRef q2 T2) d2
  | s_fun : closed_ty 0 ((List.length Γ)) ((List.length st)) (TFun d1 d2 T1 T2) → closed_ty 0 ((List.length Γ)) ((List.length st)) (TFun d3 d4 T3 T4) → qstp Γ st d5 d6 → stp Γ st T3 d3 T1 d1 → stp ((entry bind_tm false (T3) d3) :: (entry bind_tm true (TFun d1 d2 T1 T2) (qFresh true)) :: Γ) st (open_ty' Γ T2) (openq' Γ d2) (open_ty' Γ T4) (openq' Γ d4) → stp Γ st (TFun d1 d2 T1 T2) d5 (TFun d3 d4 T3 T4) d6
  | s_trans : stp Γ st T1 d1 T2 d2 → stp Γ st T2 d2 T3 d3 → stp Γ st T1 d1 T3 d3

def not_free (v : Nat) (t : Ty) := open_rec_ty v .TUnit q_empty t = t

def local_locs : Tm → Qual
  | .ttabs t | .ttapp t | .tabs t | .tref t | .tderef t => local_locs t
  | .tapp t u | .trefat t u | .tassign t u | .twithr t u => qor (local_locs t) (local_locs u)
  | .twithc l t => qor (qL l) (local_locs t)
  | .tunit | .tvar _ | .tloc _ _ => q_empty

end Scoped
