import Syntax
namespace Scoped
open Var Ty Tm Binding

inductive closed_tm : Nat → Nat → Nat → Tm → Prop
  | cl_ttabs : closed_tm (b+2) f l t → closed_tm b f l (ttabs t)
  | cl_ttapp : closed_tm b f l t → closed_tm b f l (ttapp t)
  | cl_tsct : closed_tm b f l tunit
  | cl_tvarb : x < b → closed_tm b f l (tvar (varB x))
  | cl_tvarf : x < f → closed_tm b f l (tvar (varF x))
  | cl_tabs : closed_tm (b+2) f l tm → closed_tm b f l (tabs tm)
  | cl_tapp : closed_tm b f l tm1 → closed_tm b f l tm2 → closed_tm b f l (tapp tm1 tm2)
  | cl_tloc : l' < l → closed_tm b f l (tloc l' o')
  | cl_tref : closed_tm b f l tm → closed_tm b f l (tref tm)
  | cl_trefat : closed_tm b f l tm1 → closed_tm b f l tm2 → closed_tm b f l (trefat tm1 tm2)
  | cl_tderef : closed_tm b f l tm → closed_tm b f l (tderef tm)
  | cl_tassign : closed_tm b f l tm1 → closed_tm b f l tm2 → closed_tm b f l (tassign tm1 tm2)
  | cl_twithr : closed_tm b f l tm1 → closed_tm (b+2) f l tm2 → closed_tm b f l (twithr tm1 tm2)
  | cl_twithc : l' < l → closed_tm b f l t → closed_tm b f l (twithc l' t)

inductive closed_ty : Nat → Nat → Nat → Ty → Prop
  | cl_TTop : closed_ty b f l TTop
  | cl_ttvarf : x < f → closed_ty b f l (TVar (varF x))
  | cl_ttvarb : x < b → closed_ty b f l (TVar (varB x))
  | cl_TAll : closedQ b f l d1 → closedQ (b+2) f l d2 → closed_ty b f l T1 → closed_ty (b+2) f l T2 → closed_ty b f l (TAll d1 d2 T1 T2)
  | cl_TUnit : closed_ty b f l TUnit
  | cl_TRef : closed_ty b f l T → closedQ b f l q → closed_ty b f l (TRef q T)
  | cl_TFun : closedQ b f l d1 → closedQ (b+2) f l d2 → closed_ty b f l T1 → closed_ty (b+2) f l T2 → closed_ty b f l (TFun d1 d2 T1 T2)

abbrev Entry := ((Binding × Bool) × Ty) × Qual
abbrev TEnv := List Entry
abbrev Cell := List (Ty × Qual)
abbrev SEnv := List Cell
abbrev Store := List (Option (List Tm))
def wf_senvs (l : Nat) (c : Cell) := ∀ x t q, indexr x c = some (t,q) →
  ¬ q.fresh ∧ closed_ty 0 0 l t ∧ closedQ 0 0 l q
def wf_senvc (l : Nat) (c : Cell) := c.length > 0 ∧ wf_senvs l c
def wf_senv (s : SEnv) := ∀ l c, indexr l s = some c → wf_senvc s.length c

def q_trans_one : TEnv → Qual → Qual
  | [], q => q
  | a::es, q => if q.fv es.length then qor (q_trans_one es q) a.2 else q_trans_one es q
def q_trans_iter (env : TEnv) (q : Qual) : Nat → Qual
  | 0 => q
  | n+1 => q_trans_iter env (q_trans_one env q) n
def q_trans_tenv (env : TEnv) (q : Qual) := q_trans_iter env q env.length
def extends_2D (s' s : SEnv) := ∀ l c, indexr l s = some c → ∃ c', indexr l s' = some c' ∧ extendsList c' c
def kill_sep (k q : Qual) := Subq (qand q k) (qFresh true)
def q_remove' (k : Nat) (q : Qual) : Nat → Qual
  | 0 => q_empty
  | n+1 => if q.loc n && !(k == n) then qor (q_remove' k q n) (qL n) else q_remove' k q n
def q_remove (s : SEnv) (k : Nat) (q : Qual) := qor (q_remove' k q s.length) {q with loc := n_empty}

end Scoped
