theory Task
  imports Main
begin


datatype modality = Unsafe | Safe | NonNull
datatype label = Name nat | NegName nat
datatype dtyp = TNull | Arr modality dtyp dtyp
datatype trm = BV nat | FV nat | NullT | AbsT dtyp trm | App trm trm | SafeApp trm trm trm | Cast trm dtyp label dtyp
type_synonym env = "(nat \<times> dtyp) list"
abbreviation uniq where "uniq g \<equiv> distinct (map fst g)"
abbreviation binds where "binds x t g \<equiv> (x,t) \<in> set g"

datatype typI = typI_null | typI_unsafe_arrow typI typI
datatype typE = typE_null | typE_nonnull_arrow typE typE | typE_safe_arrow typE typE
datatype mode = mode_explicit | mode_implicit
datatype trmEI = tei_var_b nat | tei_var_f nat | tei_null mode | tei_abs_exp typE trmEI | tei_abs_imp typI trmEI typI | tei_app trmEI trmEI mode | tei_app_safe trmEI trmEI trmEI mode | tei_cast_exp trmEI typE typE | tei_cast_imp trmEI typI label typI | tei_import_exp typE trmEI typI trmEI | tei_import_imp typI trmEI typE trmEI
type_synonym ctxE = "(nat \<times> typE) list"
type_synonym ctxI = "(nat \<times> typI) list"
fun opEIrec where
  "opEIrec k u (tei_var_b i) = (if i<k then tei_var_b i else if i=k then u else tei_var_b (i-1))"
| "opEIrec k u (tei_var_f xei) = tei_var_f xei"
| "opEIrec k u (tei_null m) = tei_null m"
| "opEIrec k u (tei_abs_exp Te tei) = tei_abs_exp Te (opEIrec (Suc k) u tei)"
| "opEIrec k u (tei_abs_imp Ti sei Ui) = tei_abs_imp Ti (opEIrec (Suc k) u sei) Ui"
| "opEIrec k u (tei_app sei tei m) = tei_app (opEIrec k u sei) (opEIrec k u tei) m"
| "opEIrec k u (tei_app_safe sei tei uei m) = tei_app_safe (opEIrec k u sei) (opEIrec k u tei) (opEIrec k u uei) m"
| "opEIrec k u (tei_cast_exp sei Ve Te) = tei_cast_exp (opEIrec k u sei) Ve Te"
| "opEIrec k u (tei_cast_imp sei Vi p Ti) = tei_cast_imp (opEIrec k u sei) Vi p Ti"
| "opEIrec k u (tei_import_exp Te tei Ti uei) = tei_import_exp Te (opEIrec k u tei) Ti (opEIrec (Suc k) u uei)"
| "opEIrec k u (tei_import_imp Ti tei Te uei) = tei_import_imp Ti (opEIrec k u tei) Te (opEIrec (Suc k) u uei)"
abbreviation opEI where "opEI t u \<equiv> opEIrec 0 u t"

inductive isExplicit :: "trmEI \<Rightarrow> bool" and isImplicit :: "trmEI \<Rightarrow> bool" where
  exp_var: "isExplicit (tei_var_f xei)"
| exp_null: "isExplicit (tei_null mode_explicit)"
| exp_abs: "finite L \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isExplicit ( opEI tei (tei_var_f xei) ) ) \<Longrightarrow> isExplicit (tei_abs_exp Te tei)"
| exp_app: "isExplicit sei \<Longrightarrow> isExplicit tei \<Longrightarrow> isExplicit (tei_app sei tei mode_explicit)"
| exp_safe_app: "isExplicit sei \<Longrightarrow> isExplicit tei \<Longrightarrow> isExplicit uei \<Longrightarrow> isExplicit (tei_app_safe sei tei uei mode_explicit)"
| exp_cast: "isExplicit tei \<Longrightarrow> isExplicit (tei_cast_exp tei Ve Te)"
| exp_import: "finite L \<Longrightarrow> isImplicit tei \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isExplicit ( opEI uei (tei_var_f xei) ) ) \<Longrightarrow> isExplicit (tei_import_exp Te tei Ti uei)"
| imp_var: "isImplicit (tei_var_f xei)"
| imp_null: "isImplicit (tei_null mode_implicit)"
| imp_abs: "finite L \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isImplicit ( opEI tei (tei_var_f xei) ) ) \<Longrightarrow> isImplicit (tei_abs_imp Ti tei Ui)"
| imp_app: "isImplicit sei \<Longrightarrow> isImplicit tei \<Longrightarrow> isImplicit (tei_app sei tei mode_implicit)"
| imp_safe_app: "isImplicit sei \<Longrightarrow> isImplicit tei \<Longrightarrow> isImplicit uei \<Longrightarrow> isImplicit (tei_app_safe sei tei uei mode_implicit)"
| imp_cast: "isImplicit tei \<Longrightarrow> isImplicit (tei_cast_imp tei Vi p Ti)"
| imp_import: "finite L \<Longrightarrow> isExplicit tei \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isImplicit ( opEI uei (tei_var_f xei) ) ) \<Longrightarrow> isImplicit (tei_import_imp Ti tei Te uei)"

inductive nullify :: "typI \<Rightarrow> typE \<Rightarrow> bool" where
  nullify_null: "nullify typI_null typE_null"
| nullify_arrow: "nullify Vi Ve \<Longrightarrow> nullify Ti Te \<Longrightarrow> nullify (typI_unsafe_arrow Vi Ti) (typE_safe_arrow Ve Te)"

inductive erase :: "typE \<Rightarrow> typI \<Rightarrow> bool" where
  erase_null: "erase typE_null typI_null"
| erase_arrow1: "erase Ve Vi \<Longrightarrow> erase Te Ti \<Longrightarrow> erase (typE_safe_arrow Ve Te) (typI_unsafe_arrow Vi Ti)"
| erase_arrow2: "erase Ve Vi \<Longrightarrow> erase Te Ti \<Longrightarrow> erase (typE_nonnull_arrow Ve Te) (typI_unsafe_arrow Vi Ti)"

inductive compatI :: "typI \<Rightarrow> typI \<Rightarrow> bool" where
  compatI_null_refl: "compatI typI_null typI_null"
| compatI_null: "compatI typI_null (typI_unsafe_arrow Ti1 Ti2)"
| compatI_arrow: "compatI Vi' Vi \<Longrightarrow> compatI Ti Ti' \<Longrightarrow> compatI (typI_unsafe_arrow Vi Ti) (typI_unsafe_arrow Vi' Ti')"

inductive ssub :: "typE \<Rightarrow> typE \<Rightarrow> bool" where
  ssub_null: "ssub typE_null typE_null"
| ssub_null_arrow: "ssub typE_null (typE_safe_arrow Ve Te)"
| ssub_arrow1: "ssub Ve' Ve \<Longrightarrow> ssub Te Te' \<Longrightarrow> ssub (typE_nonnull_arrow Ve Te) (typE_nonnull_arrow Ve' Te')"
| ssub_arrow2: "ssub Ve' Ve \<Longrightarrow> ssub Te Te' \<Longrightarrow> ssub (typE_nonnull_arrow Ve Te) (typE_safe_arrow Ve' Te')"
| ssub_safe_arrow: "ssub Ve' Ve \<Longrightarrow> ssub Te Te' \<Longrightarrow> ssub (typE_safe_arrow Ve Te) (typE_safe_arrow Ve' Te')"

inductive typingE :: "ctxE \<Rightarrow> trmEI \<Rightarrow> typE \<Rightarrow> bool" and typingI :: "ctxI \<Rightarrow> trmEI \<Rightarrow> typI \<Rightarrow> bool" where
  typingE_var: "uniq Ge \<Longrightarrow> binds xei Te Ge \<Longrightarrow> typingE Ge (tei_var_f xei) Te"
| typingE_null: "uniq Ge \<Longrightarrow> typingE Ge (tei_null mode_explicit) typE_null"
| typingE_abs: "finite L \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isExplicit ( opEI sei (tei_var_f xei) ) ) \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> typingE ((xei,Ve)#Ge) ( opEI sei (tei_var_f xei) ) Te ) \<Longrightarrow> typingE Ge (tei_abs_exp Ve sei) (typE_nonnull_arrow Ve Te)"
| typingE_app: "isExplicit sei \<Longrightarrow> isExplicit tei \<Longrightarrow> typingE Ge sei (typE_nonnull_arrow Ve Te) \<Longrightarrow> typingE Ge tei Ve \<Longrightarrow> typingE Ge (tei_app sei tei mode_explicit) Te"
| typingE_safe_app: "typingE Ge fei (typE_safe_arrow Ve Te) \<Longrightarrow> typingE Ge sei Ve \<Longrightarrow> typingE Ge tei Te \<Longrightarrow> typingE Ge (tei_app_safe fei sei tei mode_explicit) Te"
| typingE_cast: "isExplicit sei \<Longrightarrow> typingE Ge sei Ve \<Longrightarrow> ssub Ve Te \<Longrightarrow> typingE Ge ( (tei_cast_exp sei Ve Te) ) Te"
| typingE_import: "finite L \<Longrightarrow> isImplicit tei \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isExplicit ( opEI uei (tei_var_f xei) ) ) \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> typingE ((xei,Te)#Ge) ( opEI uei (tei_var_f xei) ) Ve ) \<Longrightarrow> typingI [] tei Ti \<Longrightarrow> nullify Ti Te \<Longrightarrow> typingE Ge ( (tei_import_exp Te tei Ti uei) ) Ve"
| typingI_var: "uniq Gi \<Longrightarrow> binds xei Ti Gi \<Longrightarrow> typingI Gi (tei_var_f xei) Ti"
| typingI_null: "uniq Gi \<Longrightarrow> typingI Gi (tei_null mode_implicit) typI_null"
| typingI_abs: "finite L \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isImplicit ( opEI sei (tei_var_f xei) ) ) \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> typingI ((xei,Vi)#Gi) ( opEI sei (tei_var_f xei) ) Ti ) \<Longrightarrow> typingI Gi ( (tei_abs_imp Vi sei Ti) ) ( (typI_unsafe_arrow Vi Ti) )"
| typingI_app: "isImplicit sei \<Longrightarrow> isImplicit tei \<Longrightarrow> typingI Gi sei (typI_unsafe_arrow Vi Ti) \<Longrightarrow> typingI Gi tei Vi \<Longrightarrow> typingI Gi (tei_app sei tei mode_implicit) Ti"
| typingI_safi_app: "isImplicit fei \<Longrightarrow> isImplicit sei \<Longrightarrow> isImplicit tei \<Longrightarrow> typingI Gi fei (typI_unsafe_arrow Vi Ti) \<Longrightarrow> typingI Gi sei Vi \<Longrightarrow> typingI Gi tei Ti \<Longrightarrow> typingI Gi (tei_app_safe fei sei tei mode_implicit) Ti"
| typingI_cast: "isImplicit sei \<Longrightarrow> typingI Gi sei Vi \<Longrightarrow> compatI Vi Ti \<Longrightarrow> typingI Gi (tei_cast_imp sei Vi p Ti) Ti"
| typingI_import: "finite L \<Longrightarrow> isExplicit tei \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> isImplicit ( opEI uei (tei_var_f xei) ) ) \<Longrightarrow> ( \<And>xei. xei \<notin> L \<Longrightarrow> typingI ((xei,Ti)#Gi) ( opEI uei (tei_var_f xei) ) Vi ) \<Longrightarrow> typingE [] tei Te \<Longrightarrow> erase Te Ti \<Longrightarrow> typingI Gi ( (tei_import_imp Ti tei Te uei) ) Vi"
fun oprec where
  "oprec k u (BV i) = (if i<k then BV i else if i=k then u else BV (i-1))"
| "oprec k u (FV x) = FV x" | "oprec k u NullT = NullT"
| "oprec k u (AbsT a t) = AbsT a (oprec (Suc k) u t)"
| "oprec k u (App s t) = App (oprec k u s) (oprec k u t)"
| "oprec k u (SafeApp f s t) = SafeApp (oprec k u f) (oprec k u s) (oprec k u t)"
| "oprec k u (Cast s a p b) = Cast (oprec k u s) a p b"
abbreviation opn where "opn t u \<equiv> oprec 0 u t"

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

fun desugarTe where
  "desugarTe (typE_null) = TNull"
| "desugarTe (typE_nonnull_arrow Se Ue) = Arr NonNull (desugarTe Se) (desugarTe Ue)"
| "desugarTe (typE_safe_arrow Se Ue) = Arr Safe (desugarTe Se) (desugarTe Ue)"
fun desugarTi where
  "desugarTi (typI_null) = TNull"
| "desugarTi (typI_unsafe_arrow Si Ui) = Arr Unsafe (desugarTi Si) (desugarTi Ui)"
definition fresh_label :: "nat list \<Rightarrow> nat" where "fresh_label xs = (LEAST n. n \<notin> set xs)"
definition E_l where "E_l = fresh_label []"
definition I_l where "I_l = fresh_label [E_l]"
definition E_intl where "E_intl = fresh_label [E_l,I_l]"
definition I_intl where "I_intl = fresh_label [E_l,I_l,E_intl]"
definition E_lab where "E_lab = Name E_l" 
definition I_lab where "I_lab = Name I_l"
definition E_int where "E_int = Name E_intl"
definition I_int where "I_int = Name I_intl"
fun desugar where
  "desugar (tei_var_b n) = BV n"
| "desugar (tei_var_f x) = FV x"
| "desugar (tei_null _) = NullT"
| "desugar (tei_abs_exp T t) = AbsT (desugarTe T) (desugar t)"
| "desugar (tei_abs_imp Ti t Ui) = Cast (AbsT (desugarTi Ti) (desugar t)) (Arr NonNull (desugarTi Ti) (desugarTi Ui)) I_int (Arr Unsafe (desugarTi Ti) (desugarTi Ui))"
| "desugar (tei_app t u _) = App (desugar t) (desugar u)"
| "desugar (tei_app_safe s t u m) = SafeApp (desugar s) (desugar t) (desugar u)"
| "desugar (tei_cast_exp t Te Ue) = Cast (desugar t) (desugarTe Te) E_int (desugarTe Ue)"
| "desugar (tei_cast_imp t Ti p Ui) = Cast (desugar t) (desugarTi Ti) p (desugarTi Ui)"
| "desugar (tei_import_exp Te t Ti u) = App (AbsT (desugarTe Te) (desugar u)) (Cast (desugar t) (desugarTi Ti) I_lab (desugarTe Te))"
| "desugar (tei_import_imp Ti t Te u) = App (AbsT (desugarTi Ti) (desugar u)) (Cast (desugar t) (desugarTe Te) E_lab (desugarTi Ti))"

theorem desugar_typing: "(\<forall>g t a. typingE g t a \<longrightarrow> typing (map (map_prod id desugarTe) g) (desugar t) (desugarTe a)) \<and>
  (\<forall>g t a. typingI g t a \<longrightarrow> typing (map (map_prod id desugarTi) g) (desugar t) (desugarTi a))"
  sorry

end
