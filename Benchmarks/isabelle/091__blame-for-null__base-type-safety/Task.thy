theory Task
  imports Main
begin

datatype modality = Unsafe | Safe | NonNull
datatype label = Name nat | NegName nat
datatype dtyp = TNull | Arr modality dtyp dtyp
datatype trm = BV nat | FV nat | NullT | AbsT dtyp trm | App trm trm | SafeApp trm trm trm | Cast trm dtyp label dtyp
datatype res = TermR trm | BlameR label
type_synonym env = "(nat \<times> dtyp) list"
abbreviation uniq where "uniq g \<equiv> distinct (map fst g)"
abbreviation binds where "binds x t g \<equiv> (x,t) \<in> set g"

fun is_val_of_trm where
  "is_val_of_trm NullT = True" | "is_val_of_trm (AbsT a t) = True"
| "is_val_of_trm (Cast t a p b) = is_val_of_trm t" | "is_val_of_trm _ = False"

fun oprec where
  "oprec k u (BV i) = (if i<k then BV i else if i=k then u else BV (i-1))"
| "oprec k u (FV x) = FV x" | "oprec k u NullT = NullT"
| "oprec k u (AbsT a t) = AbsT a (oprec (Suc k) u t)"
| "oprec k u (App s t) = App (oprec k u s) (oprec k u t)"
| "oprec k u (SafeApp f s t) = SafeApp (oprec k u f) (oprec k u s) (oprec k u t)"
| "oprec k u (Cast s a p b) = Cast (oprec k u s) a p b"
abbreviation opn where "opn t u \<equiv> oprec 0 u t"

inductive lc_trm :: "trm \<Rightarrow> bool" where
  lc_t_var_f: "(lc_trm (FV x))"
| lc_t_null: "(lc_trm NullT)"
| lc_t_abs: "( \<And>x. lc_trm ( opn t (FV x) ) ) \<Longrightarrow> (lc_trm (AbsT T t))"
| lc_t_app: "(lc_trm s) \<Longrightarrow> (lc_trm t) \<Longrightarrow> (lc_trm (App s t))"
| lc_t_app_safe: "(lc_trm f) \<Longrightarrow> (lc_trm s) \<Longrightarrow> (lc_trm t) \<Longrightarrow> (lc_trm (SafeApp f s t))"
| lc_t_cast: "(lc_trm s) \<Longrightarrow> (lc_trm (Cast s V p T))"

inductive compat :: "dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  compat_null_refl: "compat TNull TNull"
| compat_null: "M \<noteq> NonNull \<Longrightarrow> compat TNull (Arr M T1 T2)"
| compat_arrow: "compat V' V \<Longrightarrow> compat T T' \<Longrightarrow> compat (Arr M1 V T) (Arr M2 V' T')"

inductive typing :: "env \<Rightarrow> trm \<Rightarrow> dtyp \<Rightarrow> bool" where
  typing_var: "uniq G \<Longrightarrow> binds x T G \<Longrightarrow> typing G (FV x) T"
| typing_null: "uniq G \<Longrightarrow> typing G NullT TNull"
| typing_abs: "finite L \<Longrightarrow> ( \<And>x. x \<notin> L \<Longrightarrow> typing ((x,V)#G) ( opn s (FV x) ) T ) \<Longrightarrow> typing G (AbsT V s) (Arr NonNull V T)"
| typing_app: "typing G s (Arr M V T) \<Longrightarrow> M \<noteq> Safe \<Longrightarrow> typing G t V \<Longrightarrow> typing G (App s t) T"
| typing_safe_app: "typing G f (Arr M V T) \<Longrightarrow> M \<noteq> NonNull \<Longrightarrow> typing G s V \<Longrightarrow> typing G t T \<Longrightarrow> typing G (SafeApp f s t) T"
| typing_cast: "typing G s V \<Longrightarrow> compat V T \<Longrightarrow> typing G ( (Cast s V p T) ) T"

inductive isnull :: "trm \<Rightarrow> bool" where
  isnull_null: "isnull NullT"
| isnull_cast: "isnull v \<Longrightarrow> isnull ( (Cast v V p T) )"

inductive isabs :: "trm \<Rightarrow> bool" where
  isabs_abs: "lc_trm (AbsT T t) \<Longrightarrow> isabs (AbsT T t)"
| isabs_cast: "isabs v \<Longrightarrow> isabs ( (Cast v V p T) )"

inductive neglabel :: "label \<Rightarrow> label \<Rightarrow> bool" where
  nl_l: "neglabel (Name l) (NegName l)"
| nl_nl: "neglabel (NegName l) (Name l)"

inductive norm_t :: "trm \<Rightarrow> trm \<Rightarrow> bool" where
  norm_abs: "lc_trm (AbsT T s) \<Longrightarrow> norm_t (AbsT T s) (AbsT T s)"
| norm_cast: "norm_t v v' \<Longrightarrow> norm_t (Cast v ( (Arr M1 V1 V2) ) p ( (Arr M2 T1 T2) ) ) (Cast v' (Arr NonNull V1 V2) p (Arr NonNull T1 T2))"

inductive unwrap :: "trm \<Rightarrow> label \<Rightarrow> bool" where
  unwrap_null_bang: "lc_trm v \<Longrightarrow> neglabel p p' \<Longrightarrow> unwrap ( (Cast v TNull p ( (Arr Unsafe T1 T2) ) ) ) p'"
| unwrap_hash: "unwrap v p' \<Longrightarrow> unwrap ( (Cast v ( (Arr NonNull T1 T2) ) p T3) ) p'"
| unwrap_bang_hash: "lc_trm v \<Longrightarrow> unwrap ( (Cast v ( (Arr Unsafe T1 T2) ) p ( (Arr NonNull T3 T4) ) ) ) p"
| unwrap_bang_bang: "unwrap v p' \<Longrightarrow> unwrap ( (Cast v ( (Arr Unsafe T1 T2) ) p ( (Arr Unsafe T3 T4) ) ) ) p'"
| unwrap_question_hash: "lc_trm v \<Longrightarrow> unwrap ( (Cast v ( (Arr Safe T1 T2) ) p ( (Arr NonNull T3 T4) ) ) ) p"
| unwrap_question_bang: "lc_trm v \<Longrightarrow> neglabel p p' \<Longrightarrow> unwrap ( (Cast v ( (Arr Safe T1 T2) ) p ( (Arr Unsafe T3 T4) ) ) ) p'"

inductive step :: "trm \<Rightarrow> res \<Rightarrow> bool" where
  step_cast_ctx: "step t (TermR t') \<Longrightarrow> step (Cast t V p V') (TermR (Cast t' V p V'))"
| step_cast_err: "step t (BlameR q) \<Longrightarrow> step (Cast t V p V') (BlameR q)"
| step_app: "(is_val_of_trm v) \<Longrightarrow> lc_trm (AbsT T t) \<Longrightarrow> lc_trm v \<Longrightarrow> step (App ( (AbsT T t) ) v) (TermR ( (opn t v ) ) )"
| step_app_ctxL: "lc_trm t \<Longrightarrow> step s (TermR s') \<Longrightarrow> step (App s t) (TermR (App s' t))"
| step_app_ctxR: "(is_val_of_trm v) \<Longrightarrow> lc_trm v \<Longrightarrow> step t (TermR t') \<Longrightarrow> step (App v t) (TermR (App v t'))"
| step_app_errL: "lc_trm t \<Longrightarrow> step s (BlameR p) \<Longrightarrow> step (App s t) (BlameR p)"
| step_app_errR: "(is_val_of_trm v) \<Longrightarrow> lc_trm v \<Longrightarrow> step t (BlameR p) \<Longrightarrow> step (App v t) (BlameR p)"
| step_app_fail: "(is_val_of_trm v) \<Longrightarrow> (is_val_of_trm u) \<Longrightarrow> lc_trm u \<Longrightarrow> isnull v \<Longrightarrow> unwrap v p \<Longrightarrow> step (App v u) (BlameR p)"
| step_app_norm: "(is_val_of_trm v) \<Longrightarrow> (is_val_of_trm u) \<Longrightarrow> (is_val_of_trm v') \<Longrightarrow> lc_trm u \<Longrightarrow> isabs v \<Longrightarrow> norm_t v v' \<Longrightarrow> step (App v u) (TermR (App v' u))"
| step_app_cast: "(is_val_of_trm v) \<Longrightarrow> (is_val_of_trm v') \<Longrightarrow> lc_trm v' \<Longrightarrow> isabs v \<Longrightarrow> neglabel p p' \<Longrightarrow> step (App ( (Cast v ( (Arr NonNull V1 V2) ) p ( (Arr NonNull T1 T2) ) ) ) v') (TermR (Cast ( (App v ( (Cast v' T1 p' V1) ) ) ) V2 p T2))"
| step_safe_app_null: "(is_val_of_trm v) \<Longrightarrow> lc_trm t1 \<Longrightarrow> lc_trm t2 \<Longrightarrow> isnull v \<Longrightarrow> step (SafeApp v t1 t2) (TermR t2)"
| step_safe_app_norm: "(is_val_of_trm v) \<Longrightarrow> (is_val_of_trm v') \<Longrightarrow> lc_trm t2 \<Longrightarrow> lc_trm t1 \<Longrightarrow> isabs v \<Longrightarrow> norm_t v v' \<Longrightarrow> step (SafeApp v t1 t2) (TermR (App v' t1))"
| step_safe_app_ctxL: "lc_trm t1 \<Longrightarrow> lc_trm t2 \<Longrightarrow> step t (TermR t') \<Longrightarrow> step (SafeApp t t1 t2) (TermR (SafeApp t' t1 t2))"
| step_safe_app_errL: "lc_trm t1 \<Longrightarrow> lc_trm t2 \<Longrightarrow> step t (BlameR p) \<Longrightarrow> step (SafeApp t t1 t2) (BlameR p)"

theorem preservation: "typing g t a \<Longrightarrow> step t r \<Longrightarrow> (\<exists>p. r = BlameR p) \<or> (\<exists>u. r = TermR u \<and> typing g u a)"
  sorry

theorem progress: "typing [] t a \<Longrightarrow> (\<exists>r. step t r) \<or> is_val_of_trm t"
  sorry

end
