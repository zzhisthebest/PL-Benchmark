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
| sub_prod: "finite L \<Longrightarrow> sub G A' A Star \<Longrightarrow> sub ( G ) ( e ) ( e ) ( A' ) \<Longrightarrow> sub ( G ) ( A ) ( A ) ( Star ) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> sub ( ( push G x5 (Bind e A) ) ) ( ( opn B (FV x5) ) ) ( ( opn B (FV x5) ) ) ( Star ) ) \<Longrightarrow> ( \<And>x5. x5 \<notin> L \<Longrightarrow> sub ( push G x5 (Bind e A') ) ( opn B (FV x5) ) ( opn B' (FV x5) ) Star ) \<Longrightarrow> sub G ( (ProdT e A B) ) ( (ProdT e A' B') ) Star"
| sub_castup: "sub ( G ) ( B ) ( B ) ( Star ) \<Longrightarrow> sub G e1 e2 A \<Longrightarrow> reduct B A \<Longrightarrow> sub G (Up B e1) (Up B e2) B"
| sub_castdn: "sub ( G ) ( B ) ( B ) ( Star ) \<Longrightarrow> sub G e1 e2 A \<Longrightarrow> reduct A B \<Longrightarrow> sub G (Down e1) (Down e2) B"
| sub_sub: "sub G e1 e2 A \<Longrightarrow> sub G A B Star \<Longrightarrow> sub G e1 e2 B"

|
wf_nil: "wf_env []"
| wf_cons: "sub ( G ) ( e ) ( e ) ( A ) \<Longrightarrow> sub ( G ) ( A ) ( A ) ( Star ) \<Longrightarrow> ( fresh x5 G) \<Longrightarrow> wf_env ( push G x5 (Bind e A) )"

fun erase where
  "erase (BV a) = BV a"
| "erase (FV a) = FV a"
| "erase (Star) = Star"
| "erase (TopT) = TopT"
| "erase (App a b) = App (erase a) (erase b)"
| "erase (AbsT a b c) = AbsT (erase a) (erase b) (erase c)"
| "erase (ProdT a b c) = ProdT (erase a) (erase b) (erase c)"
| "erase (Up a b) = Up (erase a) (erase b)"
| "erase (Down a) = Down (erase a)"
| "erase (Ann a b) = erase a"
fun erase_binding where "erase_binding (Bind e a) = Bind (erase e) (erase a)"
abbreviation ok_e where "ok_e g \<equiv> distinct (map fst g)"
datatype dir = Infer | Check

inductive dsub :: "env \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> bool" where
dsub_star: "ok_e G \<Longrightarrow> dsub G Star Star"
| dsub_var_refl: "ok_e G \<Longrightarrow> binds x (Bind e A) G \<Longrightarrow> dsub G (FV x) (FV x)"
| dsub_var_trans: "binds x (Bind e1 A) G \<Longrightarrow> dsub G e1 e2 \<Longrightarrow> dsub G (FV x) e2"
| dsub_top: "ok_e G \<Longrightarrow> lc_trm e \<Longrightarrow> dsub G e TopT"
| dsub_lam: "finite L \<Longrightarrow> ok_e G \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> dsub (push G x (Bind (erase e3) (erase A))) (opn e1 (FV x)) (opn e2 (FV x))) \<Longrightarrow> dsub G (AbsT e3 A e1) (AbsT e3 A e2)"
| dsub_app: "lc_trm A \<Longrightarrow> dsub G e1 e2 \<Longrightarrow> dsub G (App e1 A) (App e2 A)"
| dsub_pi: "finite L \<Longrightarrow> dsub G C A \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> dsub (push G x (Bind (erase e) (erase C))) (opn B (FV x)) (opn D (FV x))) \<Longrightarrow> dsub G (ProdT e A B) (ProdT e C D)"
| dsub_castup: "lc_trm A \<Longrightarrow> dsub G e1 e2 \<Longrightarrow> dsub G (Up A e1) (Up A e2)"
| dsub_castdn: "dsub G e1 e2 \<Longrightarrow> dsub G (Down e1) (Down e2)"

inductive dtyping :: "dir \<Rightarrow> env \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> bool" and dwf :: "env \<Rightarrow> bool" where
dtyping_star: "dwf G \<Longrightarrow> dtyping Infer G Star Star"
| dtyping_var: "dwf G \<Longrightarrow> binds x (Bind e A) G \<Longrightarrow> dtyping Infer G (FV x) A"
| dtyping_top: "dtyping Check G A Star \<Longrightarrow> dtyping Check G TopT A"
| dtyping_lam: "finite L \<Longrightarrow> dtyping Check G e1 (erase A) \<Longrightarrow> dtyping Check G A Star \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> dtyping Infer (push G x (Bind (erase e1) (erase A))) (opn e2 (FV x)) (opn B (FV x))) \<Longrightarrow> dtyping Infer G (AbsT e1 A e2) (ProdT (erase e1) (erase A) B)"
| dtyping_app: "dtyping Check G A B \<Longrightarrow> dsub G (erase A) e3 \<Longrightarrow> dtyping Infer G e (ProdT e3 B C) \<Longrightarrow> dtyping Infer G (App e A) (opn C (erase A))"
| dtyping_pi: "finite L \<Longrightarrow> dtyping Check G e (erase A) \<Longrightarrow> dtyping Check G A Star \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> dtyping Check (push G x (Bind (erase e) (erase A))) (opn B (FV x)) Star) \<Longrightarrow> dtyping Infer G (ProdT e A B) Star"
| dtyping_castup: "dtyping Check G B Star \<Longrightarrow> dtyping Infer G e A \<Longrightarrow> reduct (erase B) (erase A) \<Longrightarrow> dtyping Infer G (Up B e) (erase B)"
| dtyping_castdn: "dtyping Check G B Star \<Longrightarrow> dtyping Infer G e A \<Longrightarrow> reduct (erase A) (erase B) \<Longrightarrow> dtyping Check G (Down e) B"
| dtyping_anno: "dtyping Check G e A \<Longrightarrow> dtyping Check G A Star \<Longrightarrow> dtyping Infer G (Ann e A) (erase A)"
| dtyping_sub: "dtyping Infer G e A \<Longrightarrow> dsub G A (erase B) \<Longrightarrow> dtyping Check G B Star \<Longrightarrow> dtyping Check G e B"
| dtyping_chk: "dtyping Infer G e A \<Longrightarrow> dtyping Check G e A"

|
dwf_nil: "dwf []"
| dwf_cons: "fresh x G\<Longrightarrow> dtyping Check G e (erase A) \<Longrightarrow> dtyping Check G A Star \<Longrightarrow> dwf (push G x (Bind (erase e) (erase A)))"

theorem sub_to_bidir: "sub g e1 e2 a \<Longrightarrow> dsub g e1 e2 \<and> (\<exists>x y. dtyping Infer g x a \<and> dtyping Infer g y a \<and> erase x=e1 \<and> erase y=e2)"
  sorry

theorem bidir_to_sub: "dtyping d g e1 a \<Longrightarrow> dtyping d g e2 a \<Longrightarrow> dsub g e1 e2 \<Longrightarrow>
  sub (map (map_prod id erase_binding) g) (erase e1) (erase e2) (erase a)"
  sorry

end
