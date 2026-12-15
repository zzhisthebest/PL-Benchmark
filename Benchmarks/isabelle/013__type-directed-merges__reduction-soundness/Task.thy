theory Task
  imports Main
begin

datatype dtyp = TInt | TopT | Arr dtyp dtyp | Inter dtyp dtyp
datatype tm = BV nat | FV nat | ETop | Lit nat | AbsT dtyp tm dtyp | FixT tm dtyp | App tm tm | Merge tm tm | Ann tm dtyp
fun oprec where
  "oprec k u (BV i) = (if i<k then BV i else if i=k then u else BV (i-1))"
| "oprec k u (FV x) = FV x" | "oprec k u ETop = ETop" | "oprec k u (Lit i) = Lit i"
| "oprec k u (AbsT a e b) = AbsT a (oprec (Suc k) u e) b"
| "oprec k u (FixT e a) = FixT (oprec (Suc k) u e) a"
| "oprec k u (App e f) = App (oprec k u e) (oprec k u f)"
| "oprec k u (Merge e f) = Merge (oprec k u e) (oprec k u f)"
| "oprec k u (Ann e a) = Ann (oprec k u e) a"
abbreviation opn where "opn e u \<equiv> oprec 0 u e"
datatype dtm = DBV nat | DFV nat | DTop | DLit nat | DAbs dtm | DFix dtm | DApp dtm dtm | DMerge dtm dtm
fun doprec where
  "doprec k u (DBV i) = (if i<k then DBV i else if i=k then u else DBV (i-1))"
| "doprec k u (DFV x) = DFV x" | "doprec k u DTop = DTop" | "doprec k u (DLit i) = DLit i"
| "doprec k u (DAbs e) = DAbs (doprec (Suc k) u e)" | "doprec k u (DFix e) = DFix (doprec (Suc k) u e)"
| "doprec k u (DApp e f) = DApp (doprec k u e) (doprec k u f)" | "doprec k u (DMerge e f) = DMerge (doprec k u e) (doprec k u f)"
abbreviation dopn where "dopn e u \<equiv> doprec 0 u e"

inductive lc_dexp :: "dtm \<Rightarrow> bool" where
  lc_de_var_f: "(lc_dexp (DFV x))"
| lc_de_top: "(lc_dexp DTop)"
| lc_de_lit: "(lc_dexp (DLit i5))"
| lc_de_abs: "( \<And>x. lc_dexp ( dopn ee (DFV x) ) ) \<Longrightarrow> (lc_dexp (DAbs ee))"
| lc_de_app: "(lc_dexp ee1) \<Longrightarrow> (lc_dexp ee2) \<Longrightarrow> (lc_dexp (DApp ee1 ee2))"
| lc_de_merge: "(lc_dexp ee1) \<Longrightarrow> (lc_dexp ee2) \<Longrightarrow> (lc_dexp (DMerge ee1 ee2))"
| lc_de_fixpoint: "( \<And>x. lc_dexp ( dopn ee (DFV x) ) ) \<Longrightarrow> (lc_dexp (DFix ee))"

inductive lc_exp :: "tm \<Rightarrow> bool" where
  lc_e_var_f: "(lc_exp (FV x))"
| lc_e_top: "(lc_exp ETop)"
| lc_e_lit: "(lc_exp (Lit i5))"
| lc_e_abs: "( \<And>x. lc_exp ( opn e (FV x) ) ) \<Longrightarrow> (lc_exp (AbsT A e B))"
| lc_e_fixpoint: "( \<And>x. lc_exp ( opn e (FV x) ) ) \<Longrightarrow> (lc_exp (FixT e A))"
| lc_e_app: "(lc_exp e1) \<Longrightarrow> (lc_exp e2) \<Longrightarrow> (lc_exp (App e1 e2))"
| lc_e_merge: "(lc_exp e1) \<Longrightarrow> (lc_exp e2) \<Longrightarrow> (lc_exp (Merge e1 e2))"
| lc_e_anno: "(lc_exp e) \<Longrightarrow> (lc_exp (Ann e A))"

inductive is_val :: "tm \<Rightarrow> bool" where
  value_unit: "is_val ETop"
| value_lit: "is_val (Lit i5)"
| value_anno: "lc_exp (AbsT A e B) \<Longrightarrow> is_val (AbsT A e B)"
| value_merge: "is_val v1 \<Longrightarrow> is_val v2 \<Longrightarrow> is_val (Merge v1 v2)"

inductive topLike :: "dtyp \<Rightarrow> bool" where
  TL_top: "topLike TopT"
| TL_and: "topLike A \<Longrightarrow> topLike B \<Longrightarrow> topLike (Inter A B)"
| TL_arr: "topLike B \<Longrightarrow> topLike (Arr A B)"

inductive ordinary :: "dtyp \<Rightarrow> bool" where
  O_top: "ordinary TopT"
| O_int: "ordinary TInt"
| O_arrow: "ordinary (Arr A B)"

inductive sub :: "dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  S_z: "sub TInt TInt"
| S_top: "sub A TopT"
| S_toparr: "sub TopT B2 \<Longrightarrow> sub A (Arr B1 B2)"
| S_arr: "sub B1 A1 \<Longrightarrow> sub A2 B2 \<Longrightarrow> sub (Arr A1 A2) (Arr B1 B2)"
| S_andl1: "sub A1 A3 \<Longrightarrow> sub (Inter A1 A2) A3"
| S_andl2: "sub A2 A3 \<Longrightarrow> sub (Inter A1 A2) A3"
| S_andr: "sub A1 A2 \<Longrightarrow> sub A1 A3 \<Longrightarrow> sub A1 (Inter A2 A3)"

inductive TypedReduce :: "tm \<Rightarrow> dtyp \<Rightarrow> tm \<Rightarrow> bool" where
  TReduce_lit: "TypedReduce (Lit i5) TInt (Lit i5)"
| TReduce_top: "lc_exp v \<Longrightarrow> TypedReduce v TopT ETop"
| TReduce_toparr: "lc_exp v \<Longrightarrow> topLike B \<Longrightarrow> TypedReduce v (Arr A B) (AbsT TopT ETop B)"
| TReduce_arrow: "lc_exp (AbsT A e B) \<Longrightarrow> \<not> ( topLike D ) \<Longrightarrow> sub C A \<Longrightarrow> sub B D \<Longrightarrow> TypedReduce (AbsT A e B) (Arr C D) (AbsT A e D)"
| TReduce_mergevl: "lc_exp v2 \<Longrightarrow> TypedReduce v1 A v1' \<Longrightarrow> ordinary A \<Longrightarrow> TypedReduce (Merge v1 v2) A v1'"
| TReduce_mergevr: "lc_exp v1 \<Longrightarrow> TypedReduce v2 A v2' \<Longrightarrow> ordinary A \<Longrightarrow> TypedReduce (Merge v1 v2) A v2'"
| TReduce_and: "TypedReduce v A v1 \<Longrightarrow> TypedReduce v B v2 \<Longrightarrow> TypedReduce v (Inter A B) (Merge v1 v2)"

inductive step :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  Step_beta: "lc_exp (AbsT A e D) \<Longrightarrow> is_val v \<Longrightarrow> TypedReduce v A v' \<Longrightarrow> step (App ( (AbsT A e D) ) v) (Ann ( (opn e v' ) ) D)"
| Step_annov: "is_val v \<Longrightarrow> TypedReduce v A v' \<Longrightarrow> step (Ann v A) v'"
| Step_appl: "lc_exp e2 \<Longrightarrow> step e1 e1' \<Longrightarrow> step (App e1 e2) (App e1' e2)"
| Step_appr: "is_val v1 \<Longrightarrow> step e2 e2' \<Longrightarrow> step (App v1 e2) (App v1 e2')"
| Step_mergel: "lc_exp e2 \<Longrightarrow> step e1 e1' \<Longrightarrow> step (Merge e1 e2) (Merge e1' e2)"
| Step_merger: "is_val v1 \<Longrightarrow> step e2 e2' \<Longrightarrow> step (Merge v1 e2) (Merge v1 e2')"
| Step_anno: "step e e' \<Longrightarrow> step (Ann e A) (Ann e' A)"
| Step_fix: "lc_exp (FixT e A) \<Longrightarrow> step (FixT e A) (opn e (FixT e A) )"

inductive DValue :: "dtm \<Rightarrow> bool" where
  DVal_var: "DValue (DFV x)"
| DVal_top: "DValue DTop"
| DVal_nat: "DValue (DLit i5)"
| DVal_abs: "lc_dexp (DAbs ee) \<Longrightarrow> DValue (DAbs ee)"
| DVal_merge: "DValue vv1 \<Longrightarrow> DValue vv2 \<Longrightarrow> DValue (DMerge vv1 vv2)"

inductive DunfieldStep :: "dtm \<Rightarrow> dtm \<Rightarrow> bool" where
  DStep_appl: "lc_dexp ee2 \<Longrightarrow> DunfieldStep ee1 ee1' \<Longrightarrow> DunfieldStep (DApp ee1 ee2) (DApp ee1' ee2)"
| DStep_appr: "DValue vv1 \<Longrightarrow> DunfieldStep ee2 ee2' \<Longrightarrow> DunfieldStep (DApp vv1 ee2) (DApp vv1 ee2')"
| DStep_beta: "lc_dexp (DAbs ee) \<Longrightarrow> DValue vv \<Longrightarrow> DunfieldStep (DApp ( (DAbs ee) ) vv) ( (dopn ee vv ) )"
| DStep_fix: "lc_dexp (DFix ee) \<Longrightarrow> DunfieldStep (DFix ee) (dopn ee (DFix ee) )"
| DStep_unmergel: "lc_dexp ee2 \<Longrightarrow> lc_dexp ee1 \<Longrightarrow> DunfieldStep (DMerge ee1 ee2) ee1"
| DStep_unmerger: "lc_dexp ee1 \<Longrightarrow> lc_dexp ee2 \<Longrightarrow> DunfieldStep (DMerge ee1 ee2) ee2"
| DStep_mergel: "lc_dexp ee2 \<Longrightarrow> DunfieldStep ee1 ee1' \<Longrightarrow> DunfieldStep (DMerge ee1 ee2) (DMerge ee1' ee2)"
| DStep_merger: "DValue vv1 \<Longrightarrow> DunfieldStep ee2 ee2' \<Longrightarrow> DunfieldStep (DMerge vv1 ee2) (DMerge vv1 ee2')"
| DStep_split: "lc_dexp ee \<Longrightarrow> DunfieldStep ee (DMerge ee ee)"
| DStep_top: "lc_dexp ee \<Longrightarrow> DunfieldStep ee DTop"
| DStep_toparr: "DunfieldStep DTop (DAbs DTop)"
fun erase_anno where
  "erase_anno (BV i) = DBV i" | "erase_anno (FV x) = DFV x" | "erase_anno ETop = DTop" | "erase_anno (Lit i) = DLit i"
| "erase_anno (AbsT a e b) = DAbs (erase_anno e)" | "erase_anno (FixT e a) = DFix (erase_anno e)"
| "erase_anno (App e f) = DApp (erase_anno e) (erase_anno f)" | "erase_anno (Merge e f) = DMerge (erase_anno e) (erase_anno f)"
| "erase_anno (Ann e a) = erase_anno e"
inductive star :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" for r where
  star_refl: "star r a a" | star_step: "r a b \<Longrightarrow> star r b c \<Longrightarrow> star r a c"

theorem reduction_soundness: "step e e' \<Longrightarrow> star DunfieldStep (erase_anno e) (erase_anno e')"
  sorry

end
