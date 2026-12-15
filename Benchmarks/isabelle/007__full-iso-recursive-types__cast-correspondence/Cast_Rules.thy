theory Cast_Rules
  imports Main
begin

datatype obj_ty = t_var_b nat | t_var_f nat | t_int | t_arrow obj_ty obj_ty | t_mu obj_ty

datatype castop = c_var_b nat | c_var_f nat | c_id | c_unfold obj_ty | c_fold obj_ty | c_arrow castop castop | c_seq castop castop | c_fixc castop

type_synonym tctx = "nat list"
type_synonym actx = "(obj_ty \<times> obj_ty) list"
type_synonym cctx = "(nat \<times> (obj_ty \<times> obj_ty)) list"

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

inductive eqe2 :: "tctx \<Rightarrow> actx \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  e2_assump: "( A , B ) \<in> set H \<Longrightarrow> WFT D A \<Longrightarrow> WFT D B \<Longrightarrow> eqe2 D H A B"
| e2_refl: "WFT D A \<Longrightarrow> eqe2 D H A A"
| e2_trans: "eqe2 D H A B \<Longrightarrow> eqe2 D H B C \<Longrightarrow> eqe2 D H A C"
| e2_symm: "eqe2 D H A B \<Longrightarrow> eqe2 D H B A"
| e2_fld: "WFT D (t_mu A) \<Longrightarrow> eqe2 D H (t_mu A) (open_typ_wrt_typ A (t_mu A) )"
| e2_arrfix: "eqe2 D (( (t_arrow A1 A2) , (t_arrow B1 B2) ) # H) A1 B1 \<Longrightarrow> eqe2 D (( (t_arrow A1 A2) , (t_arrow B1 B2) ) # H) A2 B2 \<Longrightarrow> eqe2 D H (t_arrow A1 A2) (t_arrow B1 B2)"

end
