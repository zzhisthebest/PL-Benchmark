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

inductive constr :: "dtyp \<Rightarrow> tm \<Rightarrow> fmode \<Rightarrow> tm \<Rightarrow> bool" where
constr_bl: "constr A v Bl v"
| constr_wh: "constr (Rcd x A) v Wh (RcdE x v)"

inductive step :: "tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
step_ctx: "is_val v \<Longrightarrow> step v Ctx v"
| step_annv: "is_val v \<Longrightarrow> casting v1 A v1' \<Longrightarrow> is_val v1 \<Longrightarrow> step v (Ann v1 A) v1'"
| step_anne: "step v e e' \<Longrightarrow> step v (Ann e A) (Ann e' A)"
| step_mrgr: "step (Merge v v1) e e' \<Longrightarrow> is_val v1 \<Longrightarrow> step v (Merge v1 e) (Merge v1 e')"
| step_mrgl: "step v e1 e1' \<Longrightarrow> step v (Merge e1 e2) (Merge e1' e2)"
| step_rcde: "step v e e' \<Longrightarrow> step v (RcdE x e) (RcdE x e')"
| step_projv: "is_val v \<Longrightarrow> is_val v1 \<Longrightarrow> step v (Proj (RcdE x v1) x) v1"
| step_proje: "step v e e' \<Longrightarrow> step v (Proj e x) (Proj e' x)"
| step_switch: "is_val v \<Longrightarrow> step v (Ann (Lam fm e) (Arr A B)) (Box v (Ann (Lam fm e) (Arr A B)))"
| step_beta: "ext_ty A fm A' \<Longrightarrow> casting v1 A' v1' \<Longrightarrow> is_val v \<Longrightarrow> is_val v1 \<Longrightarrow> is_val v2 \<Longrightarrow> constr A v1' fm v3 \<Longrightarrow> step v (App (Box v2 (Ann (Lam fm e) (Arr A B))) v1) (Box (Merge v2 v3) (Ann e B))"
| step_appl: "step v e1 e1' \<Longrightarrow> step v (App e1 e2) (App e1' e2)"
| step_appr: "step v e2 e2' \<Longrightarrow> is_val v1 \<Longrightarrow> step v (App v1 e2) (App v1 e2')"
| step_boxv: "is_val v \<Longrightarrow> is_val v1 \<Longrightarrow> is_val v2 \<Longrightarrow> step v (Box v1 v2) v2"
| step_boxe: "step v1 e e' \<Longrightarrow> is_val v \<Longrightarrow> \<not> is_val (Box v1 e) \<Longrightarrow> step v (Box v1 e) (Box v1 e')"
| step_boxc: "step v e1 e2 \<Longrightarrow> is_val v \<Longrightarrow> step v (Box e1 e) (Box e2 e)"

inductive star :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" for r where
  star_refl: "star r a a" | star_step: "r a b \<Longrightarrow> star r b c \<Longrightarrow> star r a c"

theorem gen_type_safety: "has_type g e m a \<Longrightarrow> is_val v \<Longrightarrow> has_type TopT v Infer g \<Longrightarrow> star (step v) e e' \<Longrightarrow>
    is_val e' \<or> (\<exists>w. step v e' w)"
  sorry

end
