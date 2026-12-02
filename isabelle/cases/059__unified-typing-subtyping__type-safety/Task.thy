theory Task
  imports Main
begin

datatype trm = BV nat | FV nat | Star | TopT | App trm trm | AbsT trm trm trm | ProdT trm trm trm | Up trm trm | Down trm | Ann trm trm
datatype binding = Bind trm trm
type_synonym env = "(nat \<times> binding) list"
abbreviation binds where "binds x b g \<equiv> map_of g x = Some b"
abbreviation push where "push g x b \<equiv> (x,b)#g"
abbreviation fresh where "fresh x g \<equiv> x \<notin> set (map fst g)"
fun oprec where
  "oprec k u (BV a) = (if k=a then u else BV a)"
| "oprec k u (FV a) = FV a"
| "oprec k u (Star) = Star"
| "oprec k u (TopT) = TopT"
| "oprec k u (App a b) = App (oprec k u a) (oprec k u b)"
| "oprec k u (AbsT a b c) = AbsT (oprec k u a) (oprec k u b) (oprec (Suc k) u c)"
| "oprec k u (ProdT a b c) = ProdT (oprec k u a) (oprec k u b) (oprec (Suc k) u c)"
| "oprec k u (Up a b) = Up (oprec k u a) (oprec k u b)"
| "oprec k u (Down a) = Down (oprec k u a)"
| "oprec k u (Ann a b) = Ann (oprec k u a) (oprec k u b)"
abbreviation opn where "opn t u \<equiv> oprec 0 u t"

inductive lc_trm :: "trm \<Rightarrow> bool" where
lc_trm_var_f: "(lc_trm (FV x5))"
| lc_trm_star: "(lc_trm Star)"
| lc_trm_top: "(lc_trm TopT)"
| lc_trm_app: "(lc_trm e1) \<Longrightarrow> (lc_trm e2) \<Longrightarrow> (lc_trm (App e1 e2))"
| lc_trm_abs: "finite L \<Longrightarrow> (lc_trm e1) \<Longrightarrow> (lc_trm A) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> lc_trm ( opn e2 (FV x5) ) ) \<Longrightarrow> (lc_trm (AbsT e1 A e2))"
| lc_trm_prod: "finite L \<Longrightarrow> (lc_trm e) \<Longrightarrow> (lc_trm A) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> lc_trm ( opn B (FV x5) ) ) \<Longrightarrow> (lc_trm (ProdT e A B))"
| lc_trm_castup: "(lc_trm A) \<Longrightarrow> (lc_trm e) \<Longrightarrow> (lc_trm (Up A e))"
| lc_trm_castdn: "(lc_trm e) \<Longrightarrow> (lc_trm (Down e))"
| lc_trm_anno: "(lc_trm e) \<Longrightarrow> (lc_trm A) \<Longrightarrow> (lc_trm (Ann e A))"

inductive reduct :: "trm \<Rightarrow> trm \<Rightarrow> bool" where
reduct_beta: "lc_trm e3 \<Longrightarrow> lc_trm A \<Longrightarrow> lc_trm (AbsT e3 A e1) \<Longrightarrow> lc_trm e2 \<Longrightarrow> reduct (App ( (AbsT e3 A e1) ) e2) (opn e1 e2 )"
| reduct_app: "lc_trm e2 \<Longrightarrow> reduct e1 e1' \<Longrightarrow> reduct (App e1 e2) (App e1' e2)"
| reduct_castdn: "reduct e1 e1' \<Longrightarrow> reduct (Down e1) (Down e1')"
| reduct_castelim: "lc_trm A \<Longrightarrow> lc_trm e \<Longrightarrow> reduct (Down ( (Up A e) ) ) e"

inductive sub :: "env \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> bool" and wf_env :: "env \<Rightarrow> bool" where
sub_ax: "wf_env G \<Longrightarrow> sub G Star Star Star"
| sub_var_refl: "wf_env G \<Longrightarrow> binds ( x5 ) ( (Bind e A) ) ( G ) \<Longrightarrow> sub G (FV x5) (FV x5) A"
| sub_var_trans: "binds ( x5 ) ( (Bind e1 A) ) ( G ) \<Longrightarrow> sub G e1 e2 A \<Longrightarrow> sub G (FV x5) e2 A"
| sub_top: "sub ( G ) ( e ) ( e ) ( A ) \<Longrightarrow> sub G e TopT A"
| sub_top_refl: "sub ( G ) ( A ) ( A ) ( Star ) \<Longrightarrow> sub G TopT TopT A"
| sub_abs: "finite L \<Longrightarrow> sub ( G ) ( e1 ) ( e1 ) ( A ) \<Longrightarrow> sub ( G ) ( A ) ( A ) ( Star ) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> sub ( push G x5 (Bind e1 A) ) ( opn e2 (FV x5) ) ( opn e2' (FV x5) ) ( opn B (FV x5) ) ) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> sub ( ( push G x5 (Bind e1 A) ) ) ( ( opn B (FV x5) ) ) ( ( opn B (FV x5) ) ) ( Star ) ) \<Longrightarrow> sub G ( (AbsT e1 A e2) ) ( (AbsT e1 A e2') ) (ProdT e1 A B)"
| sub_app: "sub G e1 e2 (ProdT e3 B C) \<Longrightarrow> sub G A e3 B \<Longrightarrow> sub G (App e1 A) (App e2 A) (opn C A )"
| sub_prod: "finite L \<Longrightarrow> sub G A' A Star \<Longrightarrow> sub G e' e A \<Longrightarrow> sub ( G ) ( A ) ( A ) ( Star ) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> sub ( ( push G x5 (Bind e A) ) ) ( ( opn B (FV x5) ) ) ( ( opn B (FV x5) ) ) ( Star ) ) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> sub ( push G x5 (Bind e' A') ) ( opn B (FV x5) ) ( opn B' (FV x5) ) Star ) \<Longrightarrow> sub ( G ) ( e ) ( e ) ( A ) \<Longrightarrow> sub ( G ) ( e' ) ( e' ) ( A' ) \<Longrightarrow> sub G ( (ProdT e A B) ) ( (ProdT e' A' B') ) Star"
| sub_castup: "sub ( G ) ( B ) ( B ) ( Star ) \<Longrightarrow> sub G e1 e2 A \<Longrightarrow> reduct B A \<Longrightarrow> sub G (Up B e1) (Up B e2) B"
| sub_castdn: "sub ( G ) ( B ) ( B ) ( Star ) \<Longrightarrow> sub G e1 e2 A \<Longrightarrow> reduct A B \<Longrightarrow> sub G (Down e1) (Down e2) B"
| sub_sub: "sub G e1 e2 A \<Longrightarrow> sub G A B Star \<Longrightarrow> sub G e1 e2 B"

|
wf_nil: "wf_env []"
| wf_cons: "sub ( G ) ( e ) ( e ) ( A ) \<Longrightarrow> sub ( G ) ( A ) ( A ) ( Star ) \<Longrightarrow> ( fresh x5 G) \<Longrightarrow> wf_env ( push G x5 (Bind e A) )"

inductive ivalue :: "trm \<Rightarrow> bool" where
ivalue_top: "ivalue TopT"
| ivalue_var: "ivalue (FV x5)"
| ivalue_app: "lc_trm e2 \<Longrightarrow> ivalue e1 \<Longrightarrow> ivalue (App e1 e2)"
| ivalue_castdn: "ivalue e \<Longrightarrow> ivalue (Down e)"

inductive is_val :: "trm \<Rightarrow> bool" where
value_star: "is_val Star"
| value_ivalue: "ivalue e \<Longrightarrow> is_val e"
| value_abs: "lc_trm e1 \<Longrightarrow> lc_trm A \<Longrightarrow> lc_trm (AbsT e1 A e2) \<Longrightarrow> is_val (AbsT e1 A e2)"
| value_prod: "lc_trm e \<Longrightarrow> lc_trm A \<Longrightarrow> lc_trm (ProdT e A B) \<Longrightarrow> is_val (ProdT e A B)"
| value_castup: "lc_trm A \<Longrightarrow> lc_trm e \<Longrightarrow> is_val (Up A e)"

theorem subject_reduction_wh: "sub e t t a \<Longrightarrow> reduct t t' \<Longrightarrow> sub e t' t' a"
  sorry

theorem progress_empty_wh: "sub [] t t a \<Longrightarrow> is_val t \<or> (\<exists>t'. reduct t t')"
  sorry

end
