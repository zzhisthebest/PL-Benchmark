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
type_synonym env = "(nat \<times> dtyp) list"
abbreviation uniq where "uniq g \<equiv> distinct (map fst g)"
abbreviation binds where "binds x a g \<equiv> (x,a) \<in> set g"
definition disjointSpec where "disjointSpec a b \<longleftrightarrow> (\<forall>c. sub a c \<longrightarrow> sub b c \<longrightarrow> topLike c)"
definition consistencySpec where "consistencySpec v w \<longleftrightarrow> (\<forall>a x y. TypedReduce v a x \<longrightarrow> TypedReduce w a y \<longrightarrow> x=y)"

inductive Etyping :: "env \<Rightarrow> tm \<Rightarrow> dtyp \<Rightarrow> bool" where
  Etyp_top: "uniq G \<Longrightarrow> Etyping G ETop TopT"
| Etyp_lit: "uniq G \<Longrightarrow> Etyping G (Lit i5) TInt"
| Etyp_var: "uniq G \<Longrightarrow> binds x A G \<Longrightarrow> Etyping G (FV x) A"
| Etyp_abs: "finite L \<Longrightarrow> ( \<And>x. x \<notin> L \<Longrightarrow> Etyping (Cons ( x , A ) G ) ( opn e (FV x) ) B ) \<Longrightarrow> sub C A \<Longrightarrow> sub B D \<Longrightarrow> Etyping G ( (AbsT A e D) ) (Arr C D)"
| Etyp_app: "Etyping G e2 A \<Longrightarrow> Etyping G e1 (Arr A B) \<Longrightarrow> Etyping G (App e1 e2) B"
| Etyp_merge: "Etyping G e1 A \<Longrightarrow> Etyping G e2 B \<Longrightarrow> disjointSpec A B \<Longrightarrow> Etyping G (Merge e1 e2) (Inter A B)"
| Etyp_anno: "Etyping G e B \<Longrightarrow> sub B A \<Longrightarrow> Etyping G ( (Ann e A) ) A"
| Etyp_fix: "finite L \<Longrightarrow> ( \<And>x. x \<notin> L \<Longrightarrow> Etyping (Cons ( x , A ) G ) ( opn e (FV x) ) A ) \<Longrightarrow> Etyping G ( (FixT e A) ) A"
| Etyp_mergev: "uniq G \<Longrightarrow> is_val (Merge v1 v2) \<Longrightarrow> Etyping [] v1 A \<Longrightarrow> Etyping [] v2 B \<Longrightarrow> consistencySpec v1 v2 \<Longrightarrow> Etyping G (Merge v1 v2) (Inter A B)"

theorem preservation: "Etyping [] e a \<Longrightarrow> step e e' \<Longrightarrow> Etyping [] e' a"
  sorry

theorem progress: "Etyping [] e a \<Longrightarrow> is_val e \<or> (\<exists>e'. step e e')"
  sorry

end
