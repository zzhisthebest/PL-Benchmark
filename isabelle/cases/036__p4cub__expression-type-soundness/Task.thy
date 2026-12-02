theory Task
  imports P4_Expression
begin
inductive numeric_width where "numeric_width w (TBit w)" | "numeric_width (width w) (TInt w)"
definition numeric where "numeric t=(\<exists>w. numeric_width w t)"
inductive una_type where "una_type BNot TBool TBool" | "numeric t \<Longrightarrow> una_type BitNot t t" | "numeric t \<Longrightarrow> una_type UMinus t t"
| "una_type IsValid (TStruct True ts) TBool" | "una_type (SetValidity b) (TStruct True ts) (TStruct True ts)"
inductive bin_type where
"numeric t \<Longrightarrow> bin_type Plus t t t"
| "numeric t \<Longrightarrow> bin_type PlusSat t t t"
| "numeric t \<Longrightarrow> bin_type Minus t t t"
| "numeric t \<Longrightarrow> bin_type MinusSat t t t"
| "numeric t \<Longrightarrow> bin_type Times t t t"
| "numeric t \<Longrightarrow> bin_type BitAnd t t t"
| "numeric t \<Longrightarrow> bin_type BitXor t t t"
| "numeric t \<Longrightarrow> bin_type BitOr t t t"
| "numeric t \<Longrightarrow> bin_type Le t t TBool"
| "numeric t \<Longrightarrow> bin_type Lt t t TBool"
| "numeric t \<Longrightarrow> bin_type Ge t t TBool"
| "numeric t \<Longrightarrow> bin_type Gt t t TBool"
| "numeric t \<Longrightarrow> bin_type Shl t (TBit w) t"
| "numeric t \<Longrightarrow> bin_type Shr t (TBit w) t"
| "bin_type BoolAnd TBool TBool TBool" | "bin_type BoolOr TBool TBool TBool"
| "bin_type Eq t t TBool" | "bin_type NotEq t t TBool"
| "numeric_width k u \<Longrightarrow> bin_type Cat (TBit w) u (TBit (w+k))"
| "numeric_width (width k) u \<Longrightarrow> bin_type Cat (TInt w) u (TInt (add_width w (width k)))"
| "numeric_width 0 u \<Longrightarrow> bin_type Cat (TInt w) u (TInt w)"
inductive proper_cast where
 "proper_cast TBool (TBit 1)" | "proper_cast (TBit 1) TBool"
| "proper_cast (TBit (width w)) (TInt w)" | "proper_cast (TInt w) (TBit (width w))"
| "proper_cast (TBit w) (TBit k)" | "proper_cast (TInt w) (TInt k)"
| "proper_cast (TStruct True ts) (TStruct False ts)"
inductive typ_ok :: "nat \<Rightarrow> ptype \<Rightarrow> bool" where
 "typ_ok d TBool" | "typ_ok d (TBit w)" | "typ_ok d (TInt w)" | "typ_ok d (TVarBit w)" | "typ_ok d TError"
| "typ_ok d t \<Longrightarrow> typ_ok d (TArray n t)" | "(\<forall>t\<in>set ts. typ_ok d t) \<Longrightarrow> typ_ok d (TStruct b ts)" | "x<d \<Longrightarrow> typ_ok d (TVar x)"
inductive typ_ok_lists where "typ_ok d t \<Longrightarrow> typ_ok_lists d (ArrayK t)" | "typ_ok_lists d StructK" | "typ_ok_lists d (HeaderK b)"
inductive type_lst_ok where
 "type_lst_ok (ArrayK t) (TArray n t) (replicate n t)"
| "type_lst_ok StructK (TStruct False ts) ts" | "type_lst_ok (HeaderK b) (TStruct True ts) ts"
inductive type_val where
 "type_val (VBool b) TBool" | "ubound w n \<Longrightarrow> type_val (VBit w n) (TBit w)"
| "sbound w x \<Longrightarrow> type_val (VInt w x) (TInt w)" | "w\<le>m \<Longrightarrow> ubound w n \<Longrightarrow> type_val (VVarBit m w n) (TVarBit m)"
| "type_lst_ok k t ts \<Longrightarrow> list_all2 type_val vs ts \<Longrightarrow> type_val (VLists k vs) t" | "type_val (VError err) TError"
inductive type_exp where
 "type_exp d g (EBool b) TBool" | "ubound w n \<Longrightarrow> type_exp d g (EBit w n) (TBit w)" | "sbound w x \<Longrightarrow> type_exp d g (EInt w x) (TInt w)"
| "w\<le>m \<Longrightarrow> ubound w n \<Longrightarrow> type_exp d g (EVarBit m w n) (TVarBit m)"
| "x<length g \<Longrightarrow> g!x=t \<Longrightarrow> typ_ok d t \<Longrightarrow> type_exp d g (EVar t og x) t"
| "width lo\<le>width hi \<Longrightarrow> width hi<w \<Longrightarrow> numeric_width w t \<Longrightarrow> type_exp d g e t \<Longrightarrow> type_exp d g (ESlice hi lo e) (TBit (width hi-width lo+1))"
| "proper_cast u t \<Longrightarrow> typ_ok d t \<Longrightarrow> type_exp d g e u \<Longrightarrow> type_exp d g (ECast t e) t"
| "una_type opn u t \<Longrightarrow> typ_ok d t \<Longrightarrow> type_exp d g e u \<Longrightarrow> type_exp d g (EUop t opn e) t"
| "bin_type opn a b t \<Longrightarrow> typ_ok d t \<Longrightarrow> type_exp d g e a \<Longrightarrow> type_exp d g f b \<Longrightarrow> type_exp d g (EBop t opn e f) t"
| "typ_ok d t \<Longrightarrow> type_exp d g e (TArray (nat (modulus w)) t) \<Longrightarrow> type_exp d g f (TBit w) \<Longrightarrow> type_exp d g (EIndex t e f) t"
| "x<length ts \<Longrightarrow> ts!x=t \<Longrightarrow> typ_ok d t \<Longrightarrow> type_exp d g e (TStruct b ts) \<Longrightarrow> type_exp d g (EMember t x e) t"
| "typ_ok_lists d k \<Longrightarrow> type_lst_ok k t ts \<Longrightarrow> list_all2 (type_exp d g) es ts \<Longrightarrow> type_exp d g (ELists k es) t"
| "type_exp d g (EError err) TError"
inductive exp_big_step where
 "exp_big_step env (EBool b) (VBool b)" | "exp_big_step env (EBit w n) (VBit w n)" | "exp_big_step env (EInt w n) (VInt w n)"
| "exp_big_step env (EVarBit m w n) (VVarBit m w n)" | "x<length env \<Longrightarrow> env!x=v \<Longrightarrow> exp_big_step env (EVar t og x) v"
| "slice_val hi lo v=Some w \<Longrightarrow> exp_big_step env e v \<Longrightarrow> exp_big_step env (ESlice hi lo e) w"
| "eval_cast t v=Some w \<Longrightarrow> exp_big_step env e v \<Longrightarrow> exp_big_step env (ECast t e) w" | "exp_big_step env (EError err) (VError err)"
| "eval_una opn v=Some w \<Longrightarrow> exp_big_step env e v \<Longrightarrow> exp_big_step env (EUop t opn e) w"
| "eval_bin opn v w=Some z \<Longrightarrow> exp_big_step env e v \<Longrightarrow> exp_big_step env f w \<Longrightarrow> exp_big_step env (EBop t opn e f) z"
| "x<length vs \<Longrightarrow> vs!x=v \<Longrightarrow> exp_big_step env e (VLists k vs) \<Longrightarrow> exp_big_step env (EMember t x e) v"
| "nat n<length vs \<Longrightarrow> vs!nat n=v \<Longrightarrow> exp_big_step env e (VLists k vs) \<Longrightarrow> exp_big_step env f (VBit w n) \<Longrightarrow> exp_big_step env (EIndex t e f) v"
| "list_all2 (exp_big_step env) es vs \<Longrightarrow> exp_big_step env (ELists k es) (VLists k vs)"
theorem exp_big_step_preservation:
  "exp_big_step env e v \<Longrightarrow> list_all2 type_val env g \<Longrightarrow> type_exp d g e t \<Longrightarrow> type_val v t"
  sorry
theorem exp_big_step_progress:
  "list_all2 type_val env g \<Longrightarrow> type_exp d g e t \<Longrightarrow> \<exists>v. exp_big_step env e v"
  sorry
end
