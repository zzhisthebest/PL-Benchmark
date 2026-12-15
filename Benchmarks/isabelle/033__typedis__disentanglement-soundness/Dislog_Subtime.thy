theory Dislog_Subtime
  imports Dislog_Conversion
begin
inductive valid_variable_typ :: "constraints \<Rightarrow> string \<Rightarrow> stimestamp \<Rightarrow> dtyp \<Rightarrow> stimestamp \<Rightarrow> bool"
and valid_variable_typat :: "constraints \<Rightarrow> string \<Rightarrow> stimestamp \<Rightarrow> typat \<Rightarrow> stimestamp \<Rightarrow> bool" where
  WVar: "(x=y \<longrightarrow> reachable g d u) \<Longrightarrow> valid_variable_typ g x d (TVar y) u"
| WBase: "valid_variable_typ g x d (TBase c) u"
| WTYpat: "valid_variable_typat g x d s u \<Longrightarrow> valid_variable_typ g x d (TTypat s u) w"
| WTYForall: "(b \<noteq> Some x \<longrightarrow> valid_variable_typ g x d t u) \<Longrightarrow> valid_variable_typ g x d (TForall b k t) u"
| WTRec: "x \<notin> fvv_typat s - {y} \<Longrightarrow> valid_variable_typ g x d (TRec y s w) u"
| WProd: "valid_variable_typ g x d t u \<Longrightarrow> valid_variable_typ g x d r u \<Longrightarrow> valid_variable_typat g x d (TProd t r) u"
| WSum: "valid_variable_typ g x d t u \<Longrightarrow> valid_variable_typ g x d r u \<Longrightarrow> valid_variable_typat g x d (TSum t r) u"
| WArray: "x \<notin> fvv_typat (TArray t) \<Longrightarrow> valid_variable_typat g x d (TArray t) u"
| WFun: "x \<notin> fvv_typat (TArrow bs h v ts t) \<Longrightarrow> valid_variable_typat g x d (TArrow bs h v ts t) u"
fun valid_variable_typat_b where
 "valid_variable_typat_b g None d s u = True"
| "valid_variable_typat_b g (Some x) d s u = valid_variable_typat g x d s u"
definition all_reachable where "all_reachable g h = (\<forall>(x,y)\<in>fset h. reachable g x y)"
inductive subtime_typ :: "constraints \<Rightarrow> stimestamp \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool"
and subtime_typat :: "constraints \<Rightarrow> stimestamp \<Rightarrow> typat \<Rightarrow> typat \<Rightarrow> bool"
and subtime_forall2 :: "constraints \<Rightarrow> stimestamp \<Rightarrow> dtyp list \<Rightarrow> dtyp list \<Rightarrow> bool" where
  SRefl: "subtime_typ g d t t"
| STypat: "reachable g d u \<Longrightarrow> (d \<noteq> u \<longrightarrow> reachable g u w) \<Longrightarrow> subtime_typat g u s r \<Longrightarrow> subtime_typ g w (TTypat s d) (TTypat r u)"
| SForall: "subtime_typ g d t r \<Longrightarrow> subtime_typ g d (TForall b k t) (TForall b k r)"
| SRec: "reachable g d u \<Longrightarrow> valid_variable_typat_b g (Some x) u r u \<Longrightarrow> (d \<noteq> u \<longrightarrow> reachable g u w) \<Longrightarrow> subtime_typat g u s r \<Longrightarrow> subtime_typ g w (TRec x s d) (TRec x r u)"
| SARefl: "subtime_typat g d s s"
| SAProd: "subtime_typ g d t t' \<Longrightarrow> subtime_typ g d r r' \<Longrightarrow> subtime_typat g d (TProd t r) (TProd t' r')"
| SASum: "subtime_typ g d t t' \<Longrightarrow> subtime_typ g d r r' \<Longrightarrow> subtime_typat g d (TSum t r) (TSum t' r')"
| SAFun: "binders_set bs \<inter> fv_constraints g = {} \<Longrightarrow> all_reachable (g |\<union>| h2) h1 \<Longrightarrow> subtime_forall2 (g |\<union>| h2) d ts' ts \<Longrightarrow> subtime_typ (g |\<union>| h2) d t t' \<Longrightarrow> subtime_typat g w (TArrow bs h1 d ts t) (TArrow bs h2 d ts' t')"
| SFNil: "subtime_forall2 g d [] []"
| SFCons: "subtime_typ g d t t' \<Longrightarrow> subtime_forall2 g d ts ts' \<Longrightarrow> subtime_forall2 g d (t#ts) (t'#ts')"
end
