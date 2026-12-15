theory Task
  imports Main
begin

datatype dtyp = TInt | TopT | Inter dtyp dtyp | Rcd nat dtyp | Arr dtyp dtyp
datatype mode = Infer | Check
datatype fmode = Bl | Wh
datatype tm = Lit nat | EUnit | Ctx | Merge tm tm | Ann tm dtyp | RcdE nat tm | Proj tm nat | Lam fmode tm | App tm tm | Box tm tm

inductive sub :: "dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
sint: "sub TInt TInt"
| stop: "sub A TopT"
| sand: "sub A B \<Longrightarrow> sub A C \<Longrightarrow> sub A (Inter B C)"
| sandl: "sub A C \<Longrightarrow> sub (Inter A B) C"
| sandr: "sub B C \<Longrightarrow> sub (Inter A B) C"
| srcd: "sub A B \<Longrightarrow> sub (Rcd x A) (Rcd x B)"
| sarr: "sub C A \<Longrightarrow> sub B D \<Longrightarrow> sub (Arr A B) (Arr C D)"

inductive gord :: "dtyp \<Rightarrow> bool" where
GO_int: "gord TInt"
| GO_arrow: "gord B \<Longrightarrow> gord (Arr A B)"
| GO_rcd: "gord B \<Longrightarrow> gord (Rcd x B)"

definition cost_spec where "cost_spec a b \<longleftrightarrow> (\<exists>c. gord c \<and> sub a c \<and> sub b c)"
definition disjoint where "disjoint a b \<longleftrightarrow> \<not> cost_spec a b"

inductive is_val :: "tm \<Rightarrow> bool" where
vlit: "is_val (Lit i)"
| vunit: "is_val EUnit"
| vmrg: "is_val e1 \<Longrightarrow> is_val e2 \<Longrightarrow> is_val (Merge e1 e2)"
| vrec: "is_val e \<Longrightarrow> is_val (RcdE x e)"
| vclos: "is_val e1 \<Longrightarrow> is_val (Box e1 (Ann (Lam Bl e) (Arr A B)))"
| vsclos: "is_val e1 \<Longrightarrow> is_val (Box e1 (Ann (Lam Wh e) (Arr (Rcd l A) B)))"

inductive genv :: "dtyp \<Rightarrow> tm \<Rightarrow> bool" where
genv_top: "genv TopT EUnit"
| genv_arr: "genv B v \<Longrightarrow> genv (Arr A B) (Box EUnit (Ann (Lam Bl v) (Arr A B)))"
| genv_and: "genv A v1 \<Longrightarrow> genv B v2 \<Longrightarrow> genv (Inter A B) (Merge v1 v2)"
| genv_rcd: "genv A v \<Longrightarrow> genv (Rcd l A) (RcdE l v)"

inductive ordinary :: "dtyp \<Rightarrow> bool" where
O_int: "ordinary TInt"
| O_arrow: "ordinary (Arr A B)"
| O_rcd: "ordinary (Rcd x B)"

inductive toplike :: "dtyp \<Rightarrow> bool" where
TL_top: "toplike TopT"
| TL_and: "toplike A \<Longrightarrow> toplike B \<Longrightarrow> toplike (Inter A B)"
| TL_arr: "toplike B \<Longrightarrow> toplike (Arr A B)"
| TL_rcd: "toplike B \<Longrightarrow> toplike (Rcd x B)"

inductive ext_ty :: "dtyp \<Rightarrow> fmode \<Rightarrow> dtyp \<Rightarrow> bool" where
ext_bl: "ext_ty A Bl A"
| ext_wh: "ext_ty (Rcd x A) Wh A"

inductive casting :: "tm \<Rightarrow> dtyp \<Rightarrow> tm \<Rightarrow> bool" where
cast_top: "casting v TopT EUnit"
| cast_int: "casting (Lit i) TInt (Lit i)"
| cast_mrgl: "casting v1 A v1' \<Longrightarrow> ordinary A \<Longrightarrow> casting (Merge v1 v2) A v1'"
| cast_mrgr: "casting v2 A v2' \<Longrightarrow> ordinary A \<Longrightarrow> casting (Merge v1 v2) A v2'"
| cast_and: "casting v A v1 \<Longrightarrow> casting v B v2 \<Longrightarrow> casting v (Inter A B) (Merge v1 v2)"
| cast_rcd: "casting v A v' \<Longrightarrow> casting (RcdE x v) (Rcd x A) (RcdE x v')"
| cast_arr: "is_val v \<Longrightarrow> \<not> toplike D \<Longrightarrow> ext_ty A fm A' \<Longrightarrow> sub C A' \<Longrightarrow> sub B D \<Longrightarrow> casting (Box v (Ann (Lam fm e) (Arr A B))) (Arr C D) (Box v (Ann (Lam fm e) (Arr A D)))"
| cast_arr_tl: "is_val v \<Longrightarrow> toplike D \<Longrightarrow> ext_ty A fm A' \<Longrightarrow> sub C A' \<Longrightarrow> sub B D \<Longrightarrow> genv (Arr C D) v' \<Longrightarrow> casting (Box v (Ann (Lam fm e) (Arr A B))) (Arr C D) v'"

definition consistencySpec where "consistencySpec a b \<longleftrightarrow> (\<forall>t x y. casting a t x \<longrightarrow> casting b t y \<longrightarrow> x=y)"

inductive has_type :: "dtyp \<Rightarrow> tm \<Rightarrow> mode \<Rightarrow> dtyp \<Rightarrow> bool" where
tlit: "has_type G (Lit i) Infer TInt"
| tunit: "has_type G EUnit Infer TopT"
| tctx: "has_type G Ctx Infer G"
| tmrg: "has_type G e1 Infer A \<Longrightarrow> has_type (Inter G A) e2 Infer B \<Longrightarrow> disjoint A B \<Longrightarrow> disjoint G A \<Longrightarrow> has_type G (Merge e1 e2) Infer (Inter A B)"
| tcon: "has_type G v1 Infer A \<Longrightarrow> has_type G v2 Infer B \<Longrightarrow> is_val v1 \<Longrightarrow> is_val v2 \<Longrightarrow> consistencySpec v1 v2\<Longrightarrow> has_type G (Merge v1 v2) Infer (Inter A B)"
| tann: "has_type G e Check A \<Longrightarrow> has_type G (Ann e A) Infer A"
| tlam: "disjoint G A \<Longrightarrow> ext_ty A fm A' \<Longrightarrow> sub C A' \<Longrightarrow> has_type (Inter G A) e Check B \<Longrightarrow> has_type G (Ann (Lam fm e) (Arr A B)) Infer (Arr C B)"
| tapp: "has_type G e1 Infer (Arr A B) \<Longrightarrow> has_type G e2 Check A \<Longrightarrow> has_type G (App e1 e2) Infer B"
| tbox: "has_type G e1 Infer B \<Longrightarrow> has_type B e2 Infer A \<Longrightarrow> has_type G (Box e1 e2) Infer A"
| tsub: "has_type G e Infer A \<Longrightarrow> sub A B \<Longrightarrow> has_type G e Check B"
| trec: "has_type G e Infer A \<Longrightarrow> has_type G (RcdE x e) Infer (Rcd x A)"
| tproj: "has_type G e Infer (Rcd x A) \<Longrightarrow> has_type G (Proj e x) Infer A"

type_synonym scontext = "(nat \<times> dtyp) list"
datatype sexp = se_i nat | se_lit nat | se_unit | se_abs nat sexp | se_app sexp sexp | se_merge sexp sexp
inductive lityp :: "dtyp \<Rightarrow> bool" where
li_int: "lityp TInt"
| li_top: "lityp TopT"
| li_arr: "lityp A \<Longrightarrow> lityp B \<Longrightarrow> lityp (Arr A B)"
| li_and: "lityp A \<Longrightarrow> lityp B \<Longrightarrow> lityp (Inter A B)"
definition sbinds where "sbinds x a g \<longleftrightarrow> (x,a) \<in> set g"
definition sdom :: "scontext \<Rightarrow> nat list" where "sdom g = map fst g"
inductive suniq :: "scontext \<Rightarrow> bool" where
suniq_nil: "suniq []"
| suniq_push: "suniq E \<Longrightarrow> x \<notin> set (sdom E) \<Longrightarrow> suniq (Cons (x, A) E)"
fun ctx_sw where "ctx_sw [] = TopT" | "ctx_sw ((x,a)#g) = Inter (ctx_sw g) (Rcd x a)"
inductive contains :: "nat \<Rightarrow> dtyp \<Rightarrow> bool" where
ct_rcd: "contains x (Rcd x A)"
| ct_andl: "contains x A \<Longrightarrow> contains x (Inter A B)"
| ct_andr: "contains x B \<Longrightarrow> contains x (Inter A B)"
definition fresh where "fresh x a \<longleftrightarrow> \<not> contains x a"
inductive styping :: "scontext \<Rightarrow> sexp \<Rightarrow> dtyp \<Rightarrow> tm \<Rightarrow> bool" where
styping_lit: "suniq G \<Longrightarrow> styping G (se_lit i5) TInt (Lit i5)"
| styping_top: "suniq G \<Longrightarrow> styping G se_unit TopT EUnit"
| styping_var: "suniq G \<Longrightarrow> sbinds x A G \<Longrightarrow> lityp A \<Longrightarrow> styping G (se_i x) A (Proj ( (Ann Ctx (Rcd x A)) ) x)"
| styping_abs: "styping (Cons ( x , A ) G ) ee B e \<Longrightarrow> lityp A \<Longrightarrow> lityp B \<Longrightarrow> styping G (se_abs x ee) (Arr A B) (Ann (Lam Wh e) (Arr (Rcd x A) B))"
| styping_app: "styping G ee1 (Arr A B) e1 \<Longrightarrow> styping G ee2 A e2 \<Longrightarrow> lityp A \<Longrightarrow> lityp B \<Longrightarrow> styping G (se_app ee1 ee2) B (App e1 e2)"
| styping_merge: "styping G ee1 A e1 \<Longrightarrow> styping G ee2 B e2 \<Longrightarrow> lityp A \<Longrightarrow> lityp B \<Longrightarrow> disjoint A B \<Longrightarrow> fresh m A \<Longrightarrow> styping G (se_merge ee1 ee2) (Inter A B) (Box (RcdE m Ctx) (Merge (Box (Proj Ctx m) e1) (Box (Proj (Ann Ctx (Rcd m (ctx_sw G))) m) e2)))"
| styping_sub: "styping G ee1 A e1 \<Longrightarrow> lityp A \<Longrightarrow> lityp B \<Longrightarrow> sub A B \<Longrightarrow> styping G ee1 B (Ann e1 B)"

theorem encoding_complete: "styping g ee a e \<Longrightarrow> has_type (ctx_sw g) e Infer a"
  sorry

end
