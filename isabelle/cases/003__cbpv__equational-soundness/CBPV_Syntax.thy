theory CBPV_Syntax
  imports Main
begin

datatype valtm =
  VVar nat | VUnit | VPair valtm valtm | VInj bool valtm | VThunk ctm
and ctm =
  CUnit | CForce valtm | CLam ctm | CApp ctm valtm | CTuple ctm ctm | CRet valtm | CLet ctm ctm | CProj bool ctm | CCaseZ valtm | CCaseS valtm ctm ctm | CCaseP valtm ctm

fun scoped_v :: "nat \<Rightarrow> valtm \<Rightarrow> bool"
and scoped_c :: "nat \<Rightarrow> ctm \<Rightarrow> bool" where
  "scoped_v n (VVar x) = (x < n)"
| "scoped_v n (VUnit) = (True)"
| "scoped_v n (VPair x y) = (scoped_v n x \<and> scoped_v n y)"
| "scoped_v n (VInj x y) = (scoped_v n y)"
| "scoped_v n (VThunk x) = (scoped_c n x)"
| "scoped_c n (CUnit) = (True)"
| "scoped_c n (CForce x) = (scoped_v n x)"
| "scoped_c n (CLam x) = (scoped_c (Suc n) x)"
| "scoped_c n (CApp x y) = (scoped_c n x \<and> scoped_v n y)"
| "scoped_c n (CTuple x y) = (scoped_c n x \<and> scoped_c n y)"
| "scoped_c n (CRet x) = (scoped_v n x)"
| "scoped_c n (CLet x y) = (scoped_c n x \<and> scoped_c (Suc n) y)"
| "scoped_c n (CProj x y) = (scoped_c n y)"
| "scoped_c n (CCaseZ x) = (scoped_v n x)"
| "scoped_c n (CCaseS x y z) = (scoped_v n x \<and> scoped_c (Suc n) y \<and> scoped_c (Suc n) z)"
| "scoped_c n (CCaseP x y) = (scoped_v n x \<and> scoped_c (Suc (Suc n)) y)"

fun lift_ren :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "lift_ren f 0 = 0" | "lift_ren f (Suc i) = Suc (f i)"

fun ren_v :: "(nat \<Rightarrow> nat) \<Rightarrow> valtm \<Rightarrow> valtm"
and ren_c :: "(nat \<Rightarrow> nat) \<Rightarrow> ctm \<Rightarrow> ctm" where
  "ren_v f (VVar x) = (VVar (f x))"
| "ren_v f (VUnit) = (VUnit)"
| "ren_v f (VPair x y) = (VPair (ren_v f x) (ren_v f y))"
| "ren_v f (VInj x y) = (VInj x (ren_v f y))"
| "ren_v f (VThunk x) = (VThunk (ren_c f x))"
| "ren_c f (CUnit) = (CUnit)"
| "ren_c f (CForce x) = (CForce (ren_v f x))"
| "ren_c f (CLam x) = (CLam (ren_c (lift_ren f) x))"
| "ren_c f (CApp x y) = (CApp (ren_c f x) (ren_v f y))"
| "ren_c f (CTuple x y) = (CTuple (ren_c f x) (ren_c f y))"
| "ren_c f (CRet x) = (CRet (ren_v f x))"
| "ren_c f (CLet x y) = (CLet (ren_c f x) (ren_c (lift_ren f) y))"
| "ren_c f (CProj x y) = (CProj x (ren_c f y))"
| "ren_c f (CCaseZ x) = (CCaseZ (ren_v f x))"
| "ren_c f (CCaseS x y z) = (CCaseS (ren_v f x) (ren_c (lift_ren f) y) (ren_c (lift_ren f) z))"
| "ren_c f (CCaseP x y) = (CCaseP (ren_v f x) (ren_c (lift_ren (lift_ren f)) y))"

fun lift_sub :: "(nat \<Rightarrow> valtm) \<Rightarrow> nat \<Rightarrow> valtm" where
  "lift_sub f 0 = VVar 0" | "lift_sub f (Suc i) = ren_v Suc (f i)"

fun subst_v :: "(nat \<Rightarrow> valtm) \<Rightarrow> valtm \<Rightarrow> valtm"
and subst_c :: "(nat \<Rightarrow> valtm) \<Rightarrow> ctm \<Rightarrow> ctm" where
  "subst_v f (VVar x) = (f x)"
| "subst_v f (VUnit) = (VUnit)"
| "subst_v f (VPair x y) = (VPair (subst_v f x) (subst_v f y))"
| "subst_v f (VInj x y) = (VInj x (subst_v f y))"
| "subst_v f (VThunk x) = (VThunk (subst_c f x))"
| "subst_c f (CUnit) = (CUnit)"
| "subst_c f (CForce x) = (CForce (subst_v f x))"
| "subst_c f (CLam x) = (CLam (subst_c (lift_sub f) x))"
| "subst_c f (CApp x y) = (CApp (subst_c f x) (subst_v f y))"
| "subst_c f (CTuple x y) = (CTuple (subst_c f x) (subst_c f y))"
| "subst_c f (CRet x) = (CRet (subst_v f x))"
| "subst_c f (CLet x y) = (CLet (subst_c f x) (subst_c (lift_sub f) y))"
| "subst_c f (CProj x y) = (CProj x (subst_c f y))"
| "subst_c f (CCaseZ x) = (CCaseZ (subst_v f x))"
| "subst_c f (CCaseS x y z) = (CCaseS (subst_v f x) (subst_c (lift_sub f) y) (subst_c (lift_sub f) z))"
| "subst_c f (CCaseP x y) = (CCaseP (subst_v f x) (subst_c (lift_sub (lift_sub f)) y))"

fun vcons :: "valtm \<Rightarrow> (nat \<Rightarrow> valtm) \<Rightarrow> nat \<Rightarrow> valtm" where
  "vcons v f 0 = v" | "vcons v f (Suc n) = f n"

end
