theory Cast_Rules
  imports Main
begin

datatype obj_ty = t_var_b nat | t_var_f nat | t_int | t_arrow obj_ty obj_ty | t_mu obj_ty

datatype castop = c_var_b nat | c_var_f nat | c_id | c_unfold obj_ty | c_fold obj_ty | c_arrow castop castop | c_seq castop castop | c_fixc castop

datatype obj_exp = e_var_b nat | e_var_f nat | e_lit nat | e_abs obj_ty obj_exp | e_app obj_exp obj_exp | e_cast castop obj_exp

type_synonym tctx = "nat list"
type_synonym cctx = "(nat \<times> (obj_ty \<times> obj_ty)) list"
type_synonym ctx = "(nat \<times> obj_ty) list"

fun open_typ_wrt_typ_rec :: "nat \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> obj_ty" where
  "open_typ_wrt_typ_rec k u (t_var_b x) = (if x < k then t_var_b x else if x=k then u else t_var_b (x-1))"
| "open_typ_wrt_typ_rec k u (t_var_f x) = (t_var_f x)"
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

fun open_exp_wrt_exp_rec :: "nat \<Rightarrow> obj_exp \<Rightarrow> obj_exp \<Rightarrow> obj_exp" where
  "open_exp_wrt_exp_rec k u (e_var_b x) = (if x < k then e_var_b x else if x=k then u else e_var_b (x-1))"
| "open_exp_wrt_exp_rec k u (e_var_f x) = (e_var_f x)"
| "open_exp_wrt_exp_rec k u (e_lit x) = (e_lit x)"
| "open_exp_wrt_exp_rec k u (e_abs x y) = (e_abs x (open_exp_wrt_exp_rec (Suc k) u y))"
| "open_exp_wrt_exp_rec k u (e_app x y) = (e_app (open_exp_wrt_exp_rec k u x) (open_exp_wrt_exp_rec k u y))"
| "open_exp_wrt_exp_rec k u (e_cast x y) = (e_cast x (open_exp_wrt_exp_rec k u y))"
abbreviation open_exp_wrt_exp where "open_exp_wrt_exp t u \<equiv> open_exp_wrt_exp_rec 0 u t"

fun rev_cast where
  "rev_cast (c_var_b x) = c_var_b x"
| "rev_cast (c_var_f x) = c_var_f x"
| "rev_cast (c_id) = c_id"
| "rev_cast (c_unfold x) = c_fold x"
| "rev_cast (c_fold x) = c_unfold x"
| "rev_cast (c_arrow x y) = c_arrow (rev_cast x) (rev_cast y)"
| "rev_cast (c_seq x y) = c_seq (rev_cast y) (rev_cast x)"
| "rev_cast (c_fixc x) = c_fixc (rev_cast x)"

inductive lc_typ :: "obj_ty \<Rightarrow> bool" where
  lc_t_var_f: "(lc_typ (t_var_f X))"
| lc_t_int: "(lc_typ t_int)"
| lc_t_arrow: "(lc_typ A) \<Longrightarrow> (lc_typ B) \<Longrightarrow> (lc_typ (t_arrow A B))"
| lc_t_mu: "( \<And>X. lc_typ ( open_typ_wrt_typ A (t_var_f X) ) ) \<Longrightarrow> (lc_typ (t_mu A))"

inductive lc_castop :: "castop \<Rightarrow> bool" where
  lc_c_var_f: "(lc_castop (c_var_f cx))"
| lc_c_id: "(lc_castop c_id)"
| lc_c_unfold: "(lc_typ A) \<Longrightarrow> (lc_castop (c_unfold A))"
| lc_c_fold: "(lc_typ A) \<Longrightarrow> (lc_castop (c_fold A))"
| lc_c_arrow: "(lc_castop c1) \<Longrightarrow> (lc_castop c2) \<Longrightarrow> (lc_castop (c_arrow c1 c2))"
| lc_c_seq: "(lc_castop c1) \<Longrightarrow> (lc_castop c2) \<Longrightarrow> (lc_castop (c_seq c1 c2))"
| lc_c_fixc: "( \<And>cx. lc_castop ( open_castop_wrt_castop c (c_var_f cx) ) ) \<Longrightarrow> (lc_castop (c_fixc c))"

inductive lc_exp :: "obj_exp \<Rightarrow> bool" where
  lc_e_var_f: "(lc_exp (e_var_f x))"
| lc_e_lit: "(lc_exp (e_lit i))"
| lc_e_abs: "(lc_typ A) \<Longrightarrow> ( \<And>x. lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) \<Longrightarrow> (lc_exp (e_abs A e))"
| lc_e_app: "(lc_exp e1) \<Longrightarrow> (lc_exp e2) \<Longrightarrow> (lc_exp (e_app e1 e2))"
| lc_e_cast: "(lc_castop c) \<Longrightarrow> (lc_exp e) \<Longrightarrow> (lc_exp (e_cast c e))"

inductive WFT :: "tctx \<Rightarrow> obj_ty \<Rightarrow> bool" where
  WFT_int: "WFT D t_int"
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

inductive WFTmE :: "ctx \<Rightarrow> bool" where
  WFTmE_empty: "WFTmE []"
| WFTmE_cons: "WFTmE G \<Longrightarrow> WFT [] A \<Longrightarrow> x \<notin> set (map fst G) \<Longrightarrow> WFTmE (( x , A ) # G)"

inductive is_val :: "obj_exp \<Rightarrow> bool" where
  V_lit: "is_val (e_lit i)"
| V_abs: "lc_typ A \<Longrightarrow> lc_exp (e_abs A e) \<Longrightarrow> is_val ( (e_abs A e) )"
| V_fold: "lc_typ A \<Longrightarrow> is_val e \<Longrightarrow> is_val ( (e_cast (c_fold A) e) )"
| V_arrow: "lc_castop c1 \<Longrightarrow> lc_castop c2 \<Longrightarrow> is_val e \<Longrightarrow> is_val ( (e_cast (c_arrow c1 c2) e) )"

inductive Reduction :: "obj_exp \<Rightarrow> obj_exp \<Rightarrow> bool" where
  Red_beta: "lc_typ A \<Longrightarrow> lc_exp (e_abs A e) \<Longrightarrow> is_val e' \<Longrightarrow> Reduction (e_app ( (e_abs A e) ) e') (open_exp_wrt_exp e e' )"
| Red_appl: "lc_exp e2 \<Longrightarrow> Reduction e1 e1' \<Longrightarrow> Reduction (e_app e1 e2) (e_app e1' e2)"
| Red_appr: "is_val v1 \<Longrightarrow> Reduction e2 e2' \<Longrightarrow> Reduction (e_app v1 e2) (e_app v1 e2')"
| Red_cast_arr: "lc_castop c2 \<Longrightarrow> lc_castop c1 \<Longrightarrow> is_val e1 \<Longrightarrow> is_val e2 \<Longrightarrow> Reduction (e_app ( (e_cast (c_arrow c1 c2) e1) ) e2) (e_cast c2 ( (e_app e1 ( (e_cast (rev_cast c1 ) e2) ) ) ) )"
| Red_cast_seq: "lc_castop c2 \<Longrightarrow> lc_castop c1 \<Longrightarrow> is_val e \<Longrightarrow> Reduction (e_cast (c_seq c1 c2) e) (e_cast c2 ( (e_cast c1 e) ) )"
| Red_cast: "lc_castop c \<Longrightarrow> Reduction e e' \<Longrightarrow> Reduction (e_cast c e) (e_cast c e')"
| Red_castelim: "lc_typ A \<Longrightarrow> is_val v \<Longrightarrow> Reduction (e_cast (c_unfold A) ( (e_cast (c_fold A) v) ) ) v"
| Red_castid: "is_val v \<Longrightarrow> Reduction (e_cast c_id v) v"
| Red_castfix: "lc_castop (c_fixc c) \<Longrightarrow> is_val e \<Longrightarrow> Reduction (e_cast (c_fixc c) e) (e_cast (open_castop_wrt_castop c (c_fixc c) ) e)"

inductive EquiTypingC :: "ctx \<Rightarrow> obj_exp \<Rightarrow> obj_ty \<Rightarrow> obj_exp \<Rightarrow> bool" where
  ECTyping_int: "WFTmE G \<Longrightarrow> EquiTypingC G (e_lit i) t_int (e_lit i)"
| ECTyping_var: "WFTmE G \<Longrightarrow> (x,A) \<in> set G \<Longrightarrow> EquiTypingC G (e_var_f x) A (e_var_f x)"
| ECTyping_abs: "finite L \<Longrightarrow> ( \<And>x. x \<notin> L \<Longrightarrow> EquiTypingC (( x , A1 ) # G) ( open_exp_wrt_exp e (e_var_f x) ) A2 ( open_exp_wrt_exp e' (e_var_f x) ) ) \<Longrightarrow> EquiTypingC G (e_abs A1 e) (t_arrow A1 A2) (e_abs A1 e')"
| ECTyping_app: "EquiTypingC G e1 (t_arrow A1 A2) e1' \<Longrightarrow> EquiTypingC G e2 A1 e2' \<Longrightarrow> EquiTypingC G (e_app e1 e2) A2 (e_app e1' e2')"
| ECTyping_eq: "EquiTypingC G e A e' \<Longrightarrow> TypCast [] [] A B c \<Longrightarrow> EquiTypingC G e B (e_cast c e')"

end
