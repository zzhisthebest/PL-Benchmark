theory Task
  imports Main
begin



datatype obj_ty = t_var_b nat | t_var_f nat | t_int | t_top | t_arrow obj_ty obj_ty | t_mu obj_ty

datatype castop = c_var_b nat | c_var_f nat | c_id | c_unfold obj_ty | c_fold obj_ty | c_arrow castop castop | c_seq castop castop | c_fixc castop

type_synonym tctx = "nat list"
type_synonym cctx = "(nat \<times> (obj_ty \<times> obj_ty)) list"

fun open_typ_wrt_typ_rec :: "nat \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> obj_ty" where
  "open_typ_wrt_typ_rec k u (t_var_b x) = (if x < k then t_var_b x else if x=k then u else t_var_b (x-1))"
| "open_typ_wrt_typ_rec k u (t_var_f x) = (t_var_f x)"
| "open_typ_wrt_typ_rec k u t_top = t_top"
| "open_typ_wrt_typ_rec k u (t_int) = (t_int)"
| "open_typ_wrt_typ_rec k u (t_arrow x y) = (t_arrow (open_typ_wrt_typ_rec k u x) (open_typ_wrt_typ_rec k u y))"
| "open_typ_wrt_typ_rec k u (t_mu x) = (t_mu (open_typ_wrt_typ_rec (Suc k) u x))"
abbreviation open_typ_wrt_typ where "open_typ_wrt_typ t u \<equiv> open_typ_wrt_typ_rec 0 u t"

fun open_castop_wrt_castop_rec :: "nat \<Rightarrow> castop \<Rightarrow> castop \<Rightarrow> castop" where
  "open_castop_wrt_castop_rec k u (c_var_b x) = (if x < k then c_var_b x else if x=k then u else c_var_b (x-1))"
| "open_castop_wrt_castop_rec k u (c_var_f x) = (c_var_f x)"
| "open_castop_wrt_castop_rec k u (c_id) = (c_id)"
| "open_castop_wrt_castop_rec k u (c_unfold x) = (c_unfold x)"
| "open_castop_wrt_castop_rec k u (c_fold x) = (c_fold x)"
| "open_castop_wrt_castop_rec k u (c_arrow x y) = (c_arrow (open_castop_wrt_castop_rec k u x) (open_castop_wrt_castop_rec k u y))"
| "open_castop_wrt_castop_rec k u (c_seq x y) = (c_seq (open_castop_wrt_castop_rec k u x) (open_castop_wrt_castop_rec k u y))"
| "open_castop_wrt_castop_rec k u (c_fixc x) = (c_fixc (open_castop_wrt_castop_rec (Suc k) u x))"
abbreviation open_castop_wrt_castop where "open_castop_wrt_castop t u \<equiv> open_castop_wrt_castop_rec 0 u t"

inductive WFT :: "tctx \<Rightarrow> obj_ty \<Rightarrow> bool" where
  WFT_top: "WFT D t_top"
| WFT_int: "WFT D t_int"
| WFT_var: "X \<in> set D \<Longrightarrow> WFT D (t_var_f X)"
| WFT_arrow: "WFT D A \<Longrightarrow> WFT D B \<Longrightarrow> WFT D (t_arrow A B)"
| WFT_rec: "finite L \<Longrightarrow> ( \<And>X. X \<notin> L \<Longrightarrow> WFT (X # D ) ( open_typ_wrt_typ A (t_var_f X) ) ) \<Longrightarrow> WFT D (t_mu A)"

inductive TypCast :: "tctx \<Rightarrow> cctx \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> castop \<Rightarrow> bool" where
  TCast_id: "WFT D A \<Longrightarrow> distinct (map fst E) \<Longrightarrow> TypCast D E A A c_id"
| TCast_arrow: "TypCast D E A1 A2 c1 \<Longrightarrow> TypCast D E B1 B2 c2 \<Longrightarrow> TypCast D E (t_arrow A1 B1) (t_arrow A2 B2) (c_arrow c1 c2)"
| TCast_unfold: "WFT D (t_mu A) \<Longrightarrow> distinct (map fst E) \<Longrightarrow> TypCast D E (t_mu A) (open_typ_wrt_typ A (t_mu A) ) (c_unfold (t_mu A))"
| TCast_fold: "WFT D (t_mu A) \<Longrightarrow> distinct (map fst E) \<Longrightarrow> TypCast D E (open_typ_wrt_typ A (t_mu A) ) (t_mu A) (c_fold (t_mu A))"
| TCast_seq: "TypCast D E A B c1 \<Longrightarrow> TypCast D E B C c2 \<Longrightarrow> TypCast D E A C (c_seq c1 c2)"
| TCast_var: "WFT D A \<Longrightarrow> WFT D B \<Longrightarrow> distinct (map fst E) \<Longrightarrow> ( cx , ( A , B )) \<in> set E \<Longrightarrow> TypCast D E A B (c_var_f cx)"
| TCast_fix: "finite L \<Longrightarrow> ( \<And>cx. cx \<notin> L \<Longrightarrow> TypCast D (( cx , ( (t_arrow A1 B1) , (t_arrow A2 B2) )) # E) A1 A2 ( open_castop_wrt_castop c1 (c_var_f cx) ) ) \<Longrightarrow> ( \<And>cx. cx \<notin> L \<Longrightarrow> TypCast D (( cx , ( (t_arrow A1 B1) , (t_arrow A2 B2) )) # E) B1 B2 ( open_castop_wrt_castop c2 (c_var_f cx) ) ) \<Longrightarrow> TypCast D E (t_arrow A1 B1) (t_arrow A2 B2) (c_fixc (c_arrow c1 c2) )"

datatype obj_exp = e_var_b nat | e_var_f nat | e_lit nat | e_abs obj_ty obj_exp | e_app obj_exp obj_exp | e_cast castop obj_exp
type_synonym ctx = "(nat \<times> obj_ty) list"
type_synonym acctx = "(nat \<times> nat) list"
fun open_exp_wrt_exp_rec where
  "open_exp_wrt_exp_rec k v (e_var_b j) = (if j<k then e_var_b j else if j=k then v else e_var_b (j-1))"
| "open_exp_wrt_exp_rec k v (e_var_f x) = e_var_f x"
| "open_exp_wrt_exp_rec k v (e_lit n) = e_lit n"
| "open_exp_wrt_exp_rec k v (e_abs a e) = e_abs a (open_exp_wrt_exp_rec (Suc k) v e)"
| "open_exp_wrt_exp_rec k v (e_app a b) = e_app (open_exp_wrt_exp_rec k v a) (open_exp_wrt_exp_rec k v b)"
| "open_exp_wrt_exp_rec k v (e_cast c e) = e_cast c (open_exp_wrt_exp_rec k v e)"
abbreviation open_exp_wrt_exp where "open_exp_wrt_exp t u \<equiv> open_exp_wrt_exp_rec 0 u t"
fun domA where "domA [] = {}" | "domA ((x,y)#e) = insert x (insert y (domA e))"
fun rev_cast where
"rev_cast (c_id) = c_id"
| "rev_cast (c_arrow c1 c2) = c_arrow (rev_cast c1) (rev_cast c2)"
| "rev_cast (c_fixc c) = c_fixc (rev_cast c)"
| "rev_cast (c_unfold t) = c_fold t"
| "rev_cast (c_fold t) = c_unfold t"
| "rev_cast (c_seq c1 c2) = c_seq (rev_cast c2) (rev_cast c1)"
| "rev_cast (c_var_f x) = c_var_f x"
| "rev_cast (c_var_b x) = c_var_b x"
inductive lc_typ :: "obj_ty \<Rightarrow> bool" where
  lc_t_var_f: "(lc_typ (t_var_f X))"
| lc_t_int: "(lc_typ t_int)"
| lc_t_top: "(lc_typ t_top)"
| lc_t_arrow: "(lc_typ A) \<Longrightarrow> (lc_typ B) \<Longrightarrow> (lc_typ (t_arrow A B))"
| lc_t_mu: "( \<forall>X.  lc_typ ( open_typ_wrt_typ A (t_var_f X) ) ) \<Longrightarrow> (lc_typ (t_mu A))"
inductive lc_castop :: "castop \<Rightarrow> bool" where
  lc_c_var_f: "(lc_castop (c_var_f cx))"
| lc_c_id: "(lc_castop c_id)"
| lc_c_unfold: "(lc_typ A) \<Longrightarrow> (lc_castop (c_unfold A))"
| lc_c_fold: "(lc_typ A) \<Longrightarrow> (lc_castop (c_fold A))"
| lc_c_arrow: "(lc_castop c1) \<Longrightarrow> (lc_castop c2) \<Longrightarrow> (lc_castop (c_arrow c1 c2))"
| lc_c_seq: "(lc_castop c1) \<Longrightarrow> (lc_castop c2) \<Longrightarrow> (lc_castop (c_seq c1 c2))"
| lc_c_fixc: "( \<forall>cx.  lc_castop ( open_castop_wrt_castop c (c_var_f cx) ) ) \<Longrightarrow> (lc_castop (c_fixc c))"
inductive lc_exp :: "obj_exp \<Rightarrow> bool" where
  lc_e_var_f: "(lc_exp (e_var_f x))"
| lc_e_lit: "(lc_exp (e_lit i))"
| lc_e_abs: "(lc_typ A) \<Longrightarrow> ( \<forall>x.  lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) \<Longrightarrow> (lc_exp (e_abs A e))"
| lc_e_app: "(lc_exp e1) \<Longrightarrow> (lc_exp e2) \<Longrightarrow> (lc_exp (e_app e1 e2))"
| lc_e_cast: "(lc_castop c) \<Longrightarrow> (lc_exp e) \<Longrightarrow> (lc_exp (e_cast c e))"
inductive WFTmE :: "ctx \<Rightarrow> bool" where
  WFTmE_empty: "WFTmE []"
| WFTmE_cons: "WFTmE G \<Longrightarrow> WFT [] A \<Longrightarrow> x \<notin> set (map fst G) \<Longrightarrow> WFTmE ((x,A) # G )"
inductive AmberWF :: "acctx \<Rightarrow> bool" where
  AWF_nil: "AmberWF []"
| AWF_cons: "AmberWF AE \<Longrightarrow> X \<notin> domA AE \<Longrightarrow> Y \<notin> domA AE \<Longrightarrow> X \<noteq> Y \<Longrightarrow> AmberWF ((X,Y) # AE )"
inductive AmberWFT :: "acctx \<Rightarrow> obj_ty \<Rightarrow> bool" where
  AWFT_nat: "AmberWF AE \<Longrightarrow> AmberWFT AE t_int"
| AWFT_top: "AmberWF AE \<Longrightarrow> AmberWFT AE t_top"
| AWFT_varl: "AmberWF AE \<Longrightarrow> (X,Y) \<in> set AE \<Longrightarrow> AmberWFT AE (t_var_f X)"
| AWFT_varr: "AmberWF AE \<Longrightarrow> (X,Y) \<in> set AE \<Longrightarrow> AmberWFT AE (t_var_f Y)"
| AWFT_arrow: "AmberWFT AE A1 \<Longrightarrow> AmberWFT AE A2 \<Longrightarrow> AmberWFT AE (t_arrow A1 A2)"
| AWFT_rec: "finite L \<Longrightarrow> ( \<forall>X.  X \<notin> L \<longrightarrow> (\<forall>Y.  Y \<notin> (insert X L) \<longrightarrow> AmberWFT ((X,Y) # AE ) ( open_typ_wrt_typ A (t_var_f X) ) ) ) \<Longrightarrow> AmberWFT AE (t_mu A)"
inductive AmberSubtyping :: "acctx \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  ASub_nat: "AmberWF AE \<Longrightarrow> AmberSubtyping AE t_int t_int"
| ASub_top: "AmberWF AE \<Longrightarrow> AmberWFT AE A \<Longrightarrow> AmberSubtyping AE A t_top"
| ASub_arrow: "AmberSubtyping AE B1 A1 \<Longrightarrow> AmberSubtyping AE A2 B2 \<Longrightarrow> AmberSubtyping AE (t_arrow A1 A2) (t_arrow B1 B2)"
| ASub_var: "AmberWF AE \<Longrightarrow> (X,Y) \<in> set AE \<Longrightarrow> AmberSubtyping AE (t_var_f X) (t_var_f Y)"
| ASub_rec: "finite L \<Longrightarrow> ( \<forall>Y.  Y \<notin> L \<longrightarrow> ( \<forall>X.  X \<notin> (insert Y L) \<longrightarrow> AmberSubtyping ((X,Y) # AE ) ( open_typ_wrt_typ A (t_var_f X) ) ( open_typ_wrt_typ B (t_var_f Y) ) ) ) \<Longrightarrow> AmberSubtyping AE (t_mu A) (t_mu B)"
| ASub_self: "AmberWF AE \<Longrightarrow> AmberWFT AE (t_mu A) \<Longrightarrow> AmberSubtyping AE (t_mu A) (t_mu A)"
inductive Typing :: "ctx \<Rightarrow> obj_exp \<Rightarrow> obj_ty \<Rightarrow> bool" where
  Typing_int: "WFTmE G \<Longrightarrow> Typing G (e_lit i) t_int"
| Typing_var: "WFTmE G \<Longrightarrow> (x,A) \<in> set G \<Longrightarrow> Typing G (e_var_f x) A"
| Typing_abs: "finite L \<Longrightarrow> ( \<forall>x.  x \<notin> L \<longrightarrow> Typing ((x,A1) # G ) ( open_exp_wrt_exp e (e_var_f x) ) A2 ) \<Longrightarrow> Typing G (e_abs A1 e) (t_arrow A1 A2)"
| Typing_app: "Typing G e1 (t_arrow A1 A2) \<Longrightarrow> Typing G e2 A1 \<Longrightarrow> Typing G (e_app e1 e2) A2"
| Typing_cast: "Typing G e A \<Longrightarrow> TypCast [] [] A B c \<Longrightarrow> Typing G (e_cast c e) B"
| Typing_sub: "Typing G e A \<Longrightarrow> AmberSubtyping [] A B \<Longrightarrow> Typing G e B"
inductive obj_value :: "obj_exp \<Rightarrow> bool" where
  V_lit: "obj_value (e_lit i)"
| V_abs: "lc_typ A \<Longrightarrow> lc_exp (e_abs A e) \<Longrightarrow> obj_value ( (e_abs A e) )"
| V_fold: "lc_typ A \<Longrightarrow> obj_value e \<Longrightarrow> obj_value ( (e_cast (c_fold A) e) )"
| V_arrow: "lc_castop c1 \<Longrightarrow> lc_castop c2 \<Longrightarrow> obj_value e \<Longrightarrow> obj_value ( (e_cast (c_arrow c1 c2) e) )"
inductive Reduction :: "obj_exp \<Rightarrow> obj_exp \<Rightarrow> bool" where
  Red_beta: "lc_typ A \<Longrightarrow> lc_exp (e_abs A e) \<Longrightarrow> obj_value e' \<Longrightarrow> Reduction (e_app ( (e_abs A e) ) e') (open_exp_wrt_exp e e' )"
| Red_appl: "lc_exp e2 \<Longrightarrow> Reduction e1 e1' \<Longrightarrow> Reduction (e_app e1 e2) (e_app e1' e2)"
| Red_appr: "obj_value v1 \<Longrightarrow> Reduction e2 e2' \<Longrightarrow> Reduction (e_app v1 e2) (e_app v1 e2')"
| Red_cast_arr: "lc_castop c2 \<Longrightarrow> lc_castop c1 \<Longrightarrow> obj_value e1 \<Longrightarrow> obj_value e2 \<Longrightarrow> Reduction (e_app ( (e_cast (c_arrow c1 c2) e1) ) e2) (e_cast c2 ( (e_app e1 ( (e_cast (rev_cast c1 ) e2) ) ) ) )"
| Red_cast_seq: "lc_castop c2 \<Longrightarrow> lc_castop c1 \<Longrightarrow> obj_value e \<Longrightarrow> Reduction (e_cast (c_seq c1 c2) e) (e_cast c2 ( (e_cast c1 e) ) )"
| Red_cast: "lc_castop c \<Longrightarrow> Reduction e e' \<Longrightarrow> Reduction (e_cast c e) (e_cast c e')"
| Red_castelim: "lc_typ A \<Longrightarrow> lc_typ B \<Longrightarrow> obj_value v \<Longrightarrow> Reduction (e_cast (c_unfold A) ( (e_cast (c_fold B) v) ) ) v"
| Red_castid: "obj_value v \<Longrightarrow> Reduction (e_cast c_id v) v"
| Red_castfix: "lc_castop (c_fixc c) \<Longrightarrow> obj_value e \<Longrightarrow> Reduction (e_cast (c_fixc c) e) (e_cast (open_castop_wrt_castop c (c_fixc c) ) e)"
theorem preservation: "Typing [] e t \<Longrightarrow> Reduction e e' \<Longrightarrow> Typing [] e' t"
  sorry
theorem progress: "Typing [] e t \<Longrightarrow> obj_value e \<or> (\<exists>e'. Reduction e e')"
  sorry

end
