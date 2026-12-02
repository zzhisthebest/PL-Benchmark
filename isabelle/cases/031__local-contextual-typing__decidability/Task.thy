theory Task
  imports Main
begin
datatype lty = TyInt | TVar nat | Arr lty lty | TyAll lty
datatype trm = Lit nat | Var nat | Lam trm | App trm trm | Ann trm lty | TLam trm | TApp trm lty
datatype ctx = CtxEmpty | CtxTyp lty | CtxTrm trm ctx | CtxTApp lty ctx
datatype env = EnvEmpty | TmCons env lty | ExCons env | TyCons env | ExTyCons env lty | SepCons env
datatype polar = Pos | Neg
fun negp where "negp Pos=Neg" | "negp Neg=Pos"
definition nonempty where "nonempty c=(c\<noteq>CtxEmpty)"
fun consumer where "consumer (Lit n)=True" | "consumer (Var x)=True" | "consumer (Ann e t)=True" | "consumer (TLam e)=True" | "consumer e=False"
definition punchIn :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "punchIn k x=(if k\<le>x then Suc x else x)"
fun ty_shift where
"ty_shift (TyInt) k = TyInt"
| "ty_shift (TVar X) k = TVar (punchIn k X)"
| "ty_shift (Arr A B) k = Arr (ty_shift A k) (ty_shift B k)"
| "ty_shift (TyAll A) k = TyAll (ty_shift A (Suc k))"
fun tm_shift where
"tm_shift (Lit n) k = Lit n"
| "tm_shift (Var x) k = Var (punchIn k x)"
| "tm_shift (Lam e) k = Lam (tm_shift e (Suc k))"
| "tm_shift (App e1 e2) k = App (tm_shift e1 k) (tm_shift e2 k)"
| "tm_shift (Ann e A) k = Ann (tm_shift e k) A"
| "tm_shift (TLam e) k = TLam (tm_shift e k)"
| "tm_shift (TApp e A) k = TApp (tm_shift e k) A"
fun ty_shift_tm where
"ty_shift_tm (Lit n) k = Lit n"
| "ty_shift_tm (Var x) k = Var x"
| "ty_shift_tm (Lam e) k = Lam (ty_shift_tm e k)"
| "ty_shift_tm (App e1 e2) k = App (ty_shift_tm e1 k) (ty_shift_tm e2 k)"
| "ty_shift_tm (Ann e A) k = Ann (ty_shift_tm e k) (ty_shift A k)"
| "ty_shift_tm (TLam e) k = TLam (ty_shift_tm e (Suc k))"
| "ty_shift_tm (TApp e A) k = TApp (ty_shift_tm e k) (ty_shift A k)"
fun ty_shift_ctx where
"ty_shift_ctx (CtxEmpty) k = CtxEmpty"
| "ty_shift_ctx (CtxTyp A) k = CtxTyp (ty_shift A k)"
| "ty_shift_ctx (CtxTrm e sg) k = CtxTrm (ty_shift_tm e k) (ty_shift_ctx sg k)"
| "ty_shift_ctx (CtxTApp A sg) k = CtxTApp (ty_shift A k) (ty_shift_ctx sg k)"
fun tm_shift_ctx where
"tm_shift_ctx (CtxEmpty) k = CtxEmpty"
| "tm_shift_ctx (CtxTyp A) k = CtxTyp A"
| "tm_shift_ctx (CtxTrm e sg) k = CtxTrm (tm_shift e k) (tm_shift_ctx sg k)"
| "tm_shift_ctx (CtxTApp A sg) k = CtxTApp A (tm_shift_ctx sg k)"
fun rm_sep where
"rm_sep (EnvEmpty) = EnvEmpty"
| "rm_sep (TmCons gm' A) = TmCons (rm_sep gm') A"
| "rm_sep (ExCons gm') = ExCons (rm_sep gm')"
| "rm_sep (TyCons gm') = TyCons (rm_sep gm')"
| "rm_sep (ExTyCons gm' A) = ExTyCons (rm_sep gm') A"
| "rm_sep (SepCons gm') = rm_sep gm'"
fun subst_ty where "subst_ty TyInt k t=TyInt" | "subst_ty (TVar x) k t=(if x<k then TVar x else if x=k then t else TVar (x-1))" | "subst_ty (Arr a b) k t=Arr (subst_ty a k t) (subst_ty b k t)" | "subst_ty (TyAll a) k t=TyAll (subst_ty a (Suc k) (ty_shift t 0))"
inductive lookupTm :: "env \<Rightarrow> nat \<Rightarrow> lty \<Rightarrow> bool" where
  l_tm_Z: "lookupTm (TmCons gm A) 0 A"
| l_tm_STm: "lookupTm gm x A \<Longrightarrow> lookupTm (TmCons gm B) (Suc x) A"
| l_tm_STy: "lookupTm gm x A \<Longrightarrow> lookupTm (TyCons gm) x (ty_shift A 0)"
| l_tm_SEx: "lookupTm gm x A \<Longrightarrow> lookupTm (ExCons gm) x (ty_shift A 0)"
| l_tm_SExTy: "lookupTm gm x A \<Longrightarrow> lookupTm (ExTyCons gm B) x (ty_shift A 0)"
inductive lookupTy :: "env \<Rightarrow> nat \<Rightarrow> bool" where
  l_ty_Z: "lookupTy (TyCons gm) 0"
| l_ty_STm: "lookupTy gm x \<Longrightarrow> lookupTy (TmCons gm A) x"
| l_ty_STy: "lookupTy gm x \<Longrightarrow> lookupTy (TyCons gm) (Suc x)"
| l_ty_SExTy: "lookupTy gm x \<Longrightarrow> lookupTy (ExTyCons gm A) (Suc x)"
| l_ty_SEx: "lookupTy gm x \<Longrightarrow> lookupTy (ExCons gm) (Suc x)"
| l_ty_SSep: "lookupTy gm x \<Longrightarrow> lookupTy (SepCons gm) x"
inductive lookupEx :: "env \<Rightarrow> nat \<Rightarrow> bool" where
  l_ex_Z: "lookupEx (ExCons gm) 0"
| l_ex_STm: "lookupEx gm x \<Longrightarrow> lookupEx (TmCons gm A) x"
| l_ex_STy: "lookupEx gm x \<Longrightarrow> lookupEx (TyCons gm) (Suc x)"
| l_ex_SEx: "lookupEx gm x \<Longrightarrow> lookupEx (ExCons gm) (Suc x)"
| l_ex_SExTy: "lookupEx gm x \<Longrightarrow> lookupEx (ExTyCons gm A) (Suc x)"
| l_ex_SSep: "lookupEx gm x \<Longrightarrow> lookupEx (SepCons gm) x"
inductive lookupExTy :: "env \<Rightarrow> nat \<Rightarrow> lty \<Rightarrow> bool" where
  l_exty_Z: "lookupExTy (ExTyCons gm A) 0 (ty_shift A 0)"
| l_exty_STy: "lookupExTy gm x A \<Longrightarrow> lookupExTy (TyCons gm) (Suc x) (ty_shift A 0)"
| l_exty_SEx: "lookupExTy gm x A \<Longrightarrow> lookupExTy (ExCons gm) (Suc x) (ty_shift A 0)"
| l_exty_SExTy: "lookupExTy gm x A \<Longrightarrow> lookupExTy (ExTyCons gm B) (Suc x) (ty_shift A 0)"
| l_exty_STm: "lookupExTy gm x A \<Longrightarrow> lookupExTy (TmCons gm B) x A"
inductive lookupExTy' :: "env \<Rightarrow> nat \<Rightarrow> bool" where
  l_exty'_Z: "lookupExTy' (ExTyCons gm A) 0"
| l_exty'_STy: "lookupExTy' gm x \<Longrightarrow> lookupExTy' (TyCons gm) (Suc x)"
| l_exty'_STEx: "lookupExTy' gm x \<Longrightarrow> lookupExTy' (ExCons gm) (Suc x)"
| l_exty'_STExTy: "lookupExTy' gm x \<Longrightarrow> lookupExTy' (ExTyCons gm B) (Suc x)"
| l_exty'_STm: "lookupExTy' gm x \<Longrightarrow> lookupExTy' (TmCons gm A) x"
inductive RegularTyp :: "env \<Rightarrow> lty \<Rightarrow> bool" where
  r_int: "RegularTyp gm TyInt"
| r_var: "lookupTy gm n \<Longrightarrow> RegularTyp gm (TVar n)"
| r_arr: "RegularTyp gm A \<Longrightarrow> RegularTyp gm B \<Longrightarrow> RegularTyp gm (Arr A B)"
| r_all: "RegularTyp (TyCons gm) A \<Longrightarrow> RegularTyp gm (TyAll A)"
inductive TRegular :: "env \<Rightarrow> bool" where
  treg_Z: "TRegular EnvEmpty"
| treg_STm: "TRegular gm \<Longrightarrow> RegularTyp gm A \<Longrightarrow> TRegular (TmCons gm A)"
| treg_STy: "TRegular gm \<Longrightarrow> TRegular (TyCons gm)"
| treg_SEx: "TRegular gm \<Longrightarrow> TRegular (ExCons gm)"
| treg_SExTy: "TRegular gm \<Longrightarrow> RegularTyp gm A \<Longrightarrow> TRegular (ExTyCons gm A)"
inductive SRegular :: "env \<Rightarrow> bool" where
  sreg_Z: "TRegular gm \<Longrightarrow> SRegular (SepCons gm)"
| sreg_STy: "SRegular dl \<Longrightarrow> SRegular (TyCons dl)"
| sreg_SEx: "SRegular dl \<Longrightarrow> SRegular (ExCons dl)"
| sreg_SExTy: "SRegular dl \<Longrightarrow> RegularTyp dl A \<Longrightarrow> SRegular (ExTyCons dl A)"
inductive substEnv :: "lty \<Rightarrow> nat \<Rightarrow> env \<Rightarrow> env \<Rightarrow> bool" where
  se_ExZ: "A' = ty_shift A 0 \<Longrightarrow> RegularTyp gm A \<Longrightarrow> SRegular gm \<Longrightarrow> substEnv A' 0 (ExCons gm) (ExTyCons gm A)"
| se_ExS: "substEnv A k gm gm' \<Longrightarrow> A' = ty_shift A 0 \<Longrightarrow> substEnv A' (Suc k) (ExCons gm) (ExCons gm')"
| se_TyS: "substEnv A k gm gm' \<Longrightarrow> A' = ty_shift A 0 \<Longrightarrow> substEnv A' (Suc k) (TyCons gm) (TyCons gm')"
| se_ExTyS: "substEnv A k gm gm' \<Longrightarrow> A' = ty_shift A 0 \<Longrightarrow> RegularTyp gm B \<Longrightarrow> substEnv A' (Suc k) (ExTyCons gm B) (ExTyCons gm' B)"
inductive openT :: "env \<Rightarrow> lty \<Rightarrow> bool" where
  o_var_ex: "lookupEx dl x \<Longrightarrow> openT dl (TVar x)"
| o_arr_l: "openT dl A \<Longrightarrow> openT dl (Arr A B)"
| o_arr_r: "openT dl B \<Longrightarrow> openT dl (Arr A B)"
| o_all: "openT (TyCons dl) A \<Longrightarrow> openT dl (TyAll A)"
inductive closeT :: "env \<Rightarrow> lty \<Rightarrow> bool" where
  c_int: "closeT dl TyInt"
| c_var_ty: "lookupTy dl x \<Longrightarrow> closeT dl (TVar x)"
| c_var_exty: "lookupExTy' dl x \<Longrightarrow> closeT dl (TVar x)"
| c_arr: "closeT dl A \<Longrightarrow> closeT dl B \<Longrightarrow> closeT dl (Arr A B)"
| c_all: "closeT (TyCons dl) A \<Longrightarrow> closeT dl (TyAll A)"
inductive asub :: "env \<Rightarrow> lty \<Rightarrow> polar \<Rightarrow> lty \<Rightarrow> env \<Rightarrow> bool" where
  s_int: "SRegular dl \<Longrightarrow> asub dl TyInt p TyInt dl"
| s_var_ty: "SRegular dl \<Longrightarrow> lookupTy dl x \<Longrightarrow> asub dl (TVar x) p (TVar x) dl"
| s_ex_l: "substEnv A x dl ps \<Longrightarrow> asub dl (TVar x) Pos A ps"
| s_ex_r: "substEnv A x dl ps \<Longrightarrow> asub dl A Neg (TVar x) ps"
| s_exty_l: "SRegular dl \<Longrightarrow> lookupExTy dl x A \<Longrightarrow> asub dl (TVar x) Pos A dl"
| s_exty_r: "SRegular dl \<Longrightarrow> lookupExTy dl x A \<Longrightarrow> asub dl A Neg (TVar x) dl"
| s_arr: "asub dl C (negp p) A om \<Longrightarrow> asub om B p D ps \<Longrightarrow> asub dl (Arr A B) p (Arr C D) ps"
| s_all: "asub (TyCons dl) A p B (TyCons ps) \<Longrightarrow> asub dl (TyAll A) p (TyAll B) ps"
inductive grd_typ :: "env \<Rightarrow> lty \<Rightarrow> lty \<Rightarrow> bool" where
  grd_int: "grd_typ dl TyInt TyInt"
| grd_var_exty: "lookupExTy dl x A \<Longrightarrow> grd_typ dl (TVar x) A"
| grd_var_ty: "lookupTy dl x \<Longrightarrow> grd_typ dl (TVar x) (TVar x)"
| grd_arr: "grd_typ dl A A' \<Longrightarrow> grd_typ dl B B' \<Longrightarrow> grd_typ dl (Arr A B) (Arr A' B')"
| grd_all: "grd_typ (TyCons dl) A A' \<Longrightarrow> grd_typ dl (TyAll A) (TyAll A')"
inductive atyp :: "env \<Rightarrow> ctx \<Rightarrow> trm \<Rightarrow> lty \<Rightarrow> bool" and sub_ctx :: "env \<Rightarrow> lty \<Rightarrow> ctx \<Rightarrow> env \<Rightarrow> lty \<Rightarrow> bool" and infs :: "env \<Rightarrow> ctx \<Rightarrow> lty \<Rightarrow> bool" where
  ty_lit: "TRegular gm \<Longrightarrow> atyp gm CtxEmpty (Lit n) TyInt"
| ty_var: "TRegular gm \<Longrightarrow> lookupTm gm x A \<Longrightarrow> atyp gm CtxEmpty (Var x) A"
| ty_ann: "atyp gm (CtxTyp A) e B \<Longrightarrow> atyp gm CtxEmpty (Ann e A) A"
| ty_app: "atyp gm (CtxTrm e2 sg) e1 (Arr A B) \<Longrightarrow> atyp gm sg (App e1 e2) B"
| ty_lam1: "atyp (TmCons gm A) (CtxTyp B) e C \<Longrightarrow> atyp gm (CtxTyp (Arr A B)) (Lam e) (Arr A C)"
| ty_lam2: "atyp gm CtxEmpty e2 A \<Longrightarrow> atyp (TmCons gm A) (tm_shift_ctx sg 0) e B \<Longrightarrow> atyp gm (CtxTrm e2 sg) (Lam e) (Arr A B)"
| ty_sub: "atyp gm CtxEmpty g A \<Longrightarrow> nonempty sg \<Longrightarrow> consumer g \<Longrightarrow> sub_ctx (SepCons gm) A sg (SepCons gm) B \<Longrightarrow> atyp gm sg g B"
| ty_tabs: "atyp (TyCons gm) CtxEmpty e A \<Longrightarrow> atyp gm CtxEmpty (TLam e) (TyAll A)"
| ty_tapp: "atyp gm (CtxTApp A sg) e (TyAll B) \<Longrightarrow> B' = subst_ty B 0 A \<Longrightarrow> atyp gm sg (TApp e A) B'"
| ty_tabs_ty: "atyp (TyCons gm) (CtxTyp A) e B \<Longrightarrow> atyp gm (CtxTyp (TyAll A)) (TLam e) (TyAll A)"
| s_empty: "SRegular dl \<Longrightarrow> closeT dl A \<Longrightarrow> grd_typ dl A A' \<Longrightarrow> sub_ctx dl A CtxEmpty dl A'"
| s_typ: "asub dl A Pos B ps \<Longrightarrow> sub_ctx dl A (CtxTyp B) ps B"
| s_trm_c: "closeT dl A \<Longrightarrow> grd_typ dl A A' \<Longrightarrow> atyp (rm_sep dl) (CtxTyp A') e A'' \<Longrightarrow> sub_ctx dl B sg ps D \<Longrightarrow> sub_ctx dl (Arr A B) (CtxTrm e sg) ps (Arr A' D)"
| s_trm_o: "openT dl A \<Longrightarrow> atyp (rm_sep dl) CtxEmpty e C \<Longrightarrow> asub dl C Neg A om \<Longrightarrow> sub_ctx om B sg ps D \<Longrightarrow> sub_ctx dl (Arr A B) (CtxTrm e sg) ps (Arr C D)"
| s_alll: "sub_ctx (ExCons dl) A (CtxTrm (ty_shift_tm e 0) (ty_shift_ctx sg 0)) (ExTyCons ps B) (Arr (ty_shift C 0) (ty_shift D 0)) \<Longrightarrow> sub_ctx dl (TyAll A) (CtxTrm e sg) ps (Arr C D)"
| s_alll_no: "sub_ctx (ExCons dl) A (CtxTrm (ty_shift_tm e 0) (ty_shift_ctx sg 0)) (ExCons ps) (Arr (ty_shift C 0) (ty_shift D 0)) \<Longrightarrow> sub_ctx dl (TyAll A) (CtxTrm e sg) ps (Arr C D)"
| s_tapp: "sub_ctx (ExTyCons dl B) A (ty_shift_ctx sg 0) (ExTyCons ps B) C \<Longrightarrow> sub_ctx dl (TyAll A) (CtxTApp B sg) ps (TyAll C)"
| s_svar_trm: "lookupExTy dl x A \<Longrightarrow> sub_ctx dl A (CtxTrm e sg) dl (Arr B C) \<Longrightarrow> sub_ctx dl (TVar x) (CtxTrm e sg) dl (Arr B C)"
| s_svar_tapp: "lookupExTy dl x A \<Longrightarrow> sub_ctx dl A (CtxTApp B sg) dl (TyAll C) \<Longrightarrow> sub_ctx dl (TVar x) (CtxTApp B sg) dl (TyAll C)"
| s_evar_infers: "infs dl (CtxTrm e sg) A \<Longrightarrow> substEnv A x dl ps \<Longrightarrow> sub_ctx dl (TVar x) (CtxTrm e sg) ps A"
| infs_z: "TRegular gm \<Longrightarrow> RegularTyp gm A \<Longrightarrow> infs gm (CtxTyp A) A"
| infs_s: "atyp gm CtxEmpty e A \<Longrightarrow> infs gm sg B \<Longrightarrow> infs gm (CtxTrm e sg) (Arr A B)"
(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition decide_sub :: "env \<Rightarrow> lty \<Rightarrow> polar \<Rightarrow> lty \<Rightarrow> env option" where
  "decide_sub d a p b = None"

definition infer_type :: "env \<Rightarrow> ctx \<Rightarrow> trm \<Rightarrow> lty option" where
  "infer_type g c e = None"

theorem dec_sub:
  "case decide_sub d a p b of Some outenv \<Rightarrow> asub d a p b outenv | None \<Rightarrow> \<not> (\<exists>outenv. asub d a p b outenv)"
  sorry

theorem dec_ty:
  "case infer_type g c e of Some t \<Rightarrow> atyp g c e t | None \<Rightarrow> \<not> (\<exists>t. atyp g c e t)"
  sorry

export_code decide_sub infer_type checking SML

end
