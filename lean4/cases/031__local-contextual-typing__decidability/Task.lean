namespace LocalTyping

inductive Typ where
| intT  : Typ
| TVar : Nat → Typ
| Arr  : Typ → Typ → Typ
| All  : Typ → Typ
open Typ

inductive Trm where
| Lit   : Nat → Trm
| Var   : Nat → Trm
| Lam   : Trm → Trm
| App   : Trm → Trm → Trm
| Ann   : Trm → Typ → Trm
| TLam  : Trm → Trm
| TApp  : Trm → Typ → Trm
open Trm

inductive Context where
| CtxEmpty : Context
| CtxTyp   : Typ → Context
| CtxTrm   : Trm → Context → Context
| CtxTApp  : Typ → Context → Context
open Context

inductive NonEmptyCtx : Context → Prop where
| ne_τ    : ∀ A,   NonEmptyCtx (CtxTyp A)
| ne_app  : ∀ e Ctxt, NonEmptyCtx (CtxTrm e Ctxt)
| ne_tapp : ∀ A Ctxt, NonEmptyCtx (CtxTApp A Ctxt)

def GenericConsumer (e : Trm) : Prop :=
  match e with
  | Lit _ => True
  | Var _ => True
  | Ann _ _ => True
  | TLam _ => True
  | Lam _ => False
  | App _ _ => False
  | TApp _ _ => False

inductive Env where
| EnvEmpty  : Env
| TmCons    : Env → Typ → Env
| ExCons    : Env → Env
| TyCons    : Env → Env
| ExTyCons  : Env → Typ → Env
| SepCons   : Env → Env
open Env

def punchIn (k : Nat) (X : Nat) : Nat :=
  if k ≤ X then Nat.succ X else X

def ty_shift (A : Typ) (k : Nat) : Typ :=
  match A with
  | intT     => intT
  | TVar X  => TVar (punchIn k X)
  | Arr A B => Arr (ty_shift A k) (ty_shift B k)
  | All A   => All (ty_shift A (Nat.succ k))

def tm_shift (e : Trm) (k : Nat) : Trm :=
  match e with
  | Lit n     => Lit n
  | Var x     => Var (punchIn k x)
  | Lam e     => Lam (tm_shift e (Nat.succ k))
  | App e1 e2 => App (tm_shift e1 k) (tm_shift e2 k)
  | Ann e A   => Ann (tm_shift e k) A
  | TLam e    => TLam (tm_shift e k)
  | TApp e A  => TApp (tm_shift e k) A

def ty_shift_tm (e : Trm) (k : Nat) : Trm :=
  match e with
  | Lit n     => Lit n
  | Var x     => Var x
  | Lam e     => Lam (ty_shift_tm e k)
  | App e1 e2 => App (ty_shift_tm e1 k) (ty_shift_tm e2 k)
  | Ann e A   => Ann (ty_shift_tm e k) (ty_shift A k)
  | TLam e    => TLam (ty_shift_tm e (Nat.succ k))
  | TApp e A  => TApp (ty_shift_tm e k) (ty_shift A k)

def ty_shift_ctx (Ctxt : Context) (k : Nat) : Context :=
  match Ctxt with
  | CtxEmpty    => CtxEmpty
  | CtxTyp A    => CtxTyp (ty_shift A k)
  | CtxTrm e Ctxt  => CtxTrm (ty_shift_tm e k) (ty_shift_ctx Ctxt k)
  | CtxTApp A Ctxt => CtxTApp (ty_shift A k) (ty_shift_ctx Ctxt k)

def tm_shift_ctx (Ctxt : Context) (k : Nat) : Context :=
  match Ctxt with
  | CtxEmpty    => CtxEmpty
  | CtxTyp A    => CtxTyp A
  | CtxTrm e Ctxt  => CtxTrm (tm_shift e k) (tm_shift_ctx Ctxt k)
  | CtxTApp A Ctxt => CtxTApp A (tm_shift_ctx Ctxt k)

inductive lookupTm : Env → Nat → Typ → Prop where
| l_tm_Z     : ∀ Γ A, lookupTm (TmCons Γ A) 0 A
| l_tm_STm   : ∀ Γ A B x, lookupTm Γ x A → lookupTm (TmCons Γ B) (Nat.succ x) A
| l_tm_STy   : ∀ Γ A x, lookupTm Γ x A → lookupTm (TyCons Γ) x (ty_shift A 0)
| l_tm_SEx   : ∀ Γ x A, lookupTm Γ x A → lookupTm (ExCons Γ) x (ty_shift A 0)
| l_tm_SExTy : ∀ Γ A B x, lookupTm Γ x A → lookupTm (ExTyCons Γ B) x (ty_shift A 0)

inductive lookupTy : Env → Nat → Prop where
| l_ty_Z     : ∀ Γ, lookupTy (TyCons Γ) 0
| l_ty_STm   : ∀ Γ A x, lookupTy Γ x → lookupTy (TmCons Γ A) x
| l_ty_STy   : ∀ Γ x, lookupTy Γ x → lookupTy (TyCons Γ) (Nat.succ x)
| l_ty_SExTy : ∀ Γ A x, lookupTy Γ x → lookupTy (ExTyCons Γ A) (Nat.succ x)
| l_ty_SEx   : ∀ Γ x, lookupTy Γ x → lookupTy (ExCons Γ) (Nat.succ x)
| l_ty_SSep  : ∀ Γ x, lookupTy Γ x → lookupTy (SepCons Γ) x

inductive lookupEx : Env → Nat → Prop where
| l_ex_Z     : ∀ Γ, lookupEx (ExCons Γ) 0
| l_ex_STm   : ∀ Γ A x, lookupEx Γ x → lookupEx (TmCons Γ A) x
| l_ex_STy   : ∀ Γ x, lookupEx Γ x → lookupEx (TyCons Γ) (Nat.succ x)
| l_ex_SEx   : ∀ Γ x, lookupEx Γ x → lookupEx (ExCons Γ) (Nat.succ x)
| l_ex_SExTy : ∀ Γ A x, lookupEx Γ x → lookupEx (ExTyCons Γ A) (Nat.succ x)
| l_ex_SSep  : ∀ Γ x, lookupEx Γ x → lookupEx (SepCons Γ) x

inductive lookupExTy : Env → Nat → Typ → Prop where
| l_exty_Z      : ∀ Γ A, lookupExTy (ExTyCons Γ A) 0 (ty_shift A 0)
| l_exty_STy    : ∀ Γ A x, lookupExTy Γ x A → lookupExTy (TyCons Γ) (Nat.succ x) (ty_shift A 0)
| l_exty_SEx    : ∀ Γ A x, lookupExTy Γ x A → lookupExTy (ExCons Γ) (Nat.succ x) (ty_shift A 0)
| l_exty_SExTy  : ∀ Γ A B x, lookupExTy Γ x A → lookupExTy (ExTyCons Γ B) (Nat.succ x) (ty_shift A 0)
| l_exty_STm    : ∀ Γ A B x, lookupExTy Γ x A → lookupExTy (TmCons Γ B) x A

inductive lookupExTy' : Env → Nat → Prop where
| l_exty'_Z      : ∀ Γ A, lookupExTy' (ExTyCons Γ A) 0
| l_exty'_STy    : ∀ Γ x, lookupExTy' Γ x → lookupExTy' (TyCons Γ) (Nat.succ x)
| l_exty'_STEx   : ∀ Γ x, lookupExTy' Γ x → lookupExTy' (ExCons Γ) (Nat.succ x)
| l_exty'_STExTy : ∀ Γ B x, lookupExTy' Γ x → lookupExTy' (ExTyCons Γ B) (Nat.succ x)
| l_exty'_STm    : ∀ Γ A x, lookupExTy' Γ x → lookupExTy' (TmCons Γ A) x

def subst (A : Typ) (k : Nat) (T : Typ) : Typ :=
  match A with
  | intT => intT
  | TVar X => if X < k then TVar X else if X = k then T else TVar (X-1)
  | Arr A B => Arr (subst A k T) (subst B k T)
  | All A => All (subst A (Nat.succ k) (ty_shift T 0))

inductive RegularTyp : Env → Typ → Prop where
| r_int : ∀ Γ, RegularTyp Γ intT
| r_var : ∀ Γ n,
    lookupTy Γ n →
    RegularTyp Γ (TVar n)
| r_arr : ∀ Γ A B,
    RegularTyp Γ A →
    RegularTyp Γ B →
    RegularTyp Γ (Arr A B)
| r_all : ∀ Γ A,
    RegularTyp (TyCons Γ) A →
    RegularTyp Γ (All A)

inductive TRegular : Env → Prop where
| treg_Z : TRegular EnvEmpty
| treg_STm : ∀ Γ A,
    TRegular Γ →
    RegularTyp Γ A →
    TRegular (TmCons Γ A)
| treg_STy : ∀ Γ,
    TRegular Γ →
    TRegular (TyCons Γ)
| treg_SEx : ∀ Γ,
    TRegular Γ →
    TRegular (ExCons Γ)
| treg_SExTy : ∀ Γ A,
    TRegular Γ →
    RegularTyp Γ A →
    TRegular (ExTyCons Γ A)

inductive SRegular : Env → Prop where
| sreg_Z : ∀ Γ, TRegular Γ → SRegular (SepCons Γ)
| sreg_STy : ∀ Δ,
    SRegular Δ →
    SRegular (TyCons Δ)
| sreg_SEx : ∀ Δ,
    SRegular Δ →
    SRegular (ExCons Δ)
| sreg_SExTy : ∀ Δ A,
    SRegular Δ →
    RegularTyp Δ A →
    SRegular (ExTyCons Δ A)

inductive substEnv : Typ → Nat → Env → Env → Prop where
| se_ExZ : ∀ A A' Γ,
    A' = ty_shift A 0 →
    RegularTyp Γ A →
    SRegular Γ →
    substEnv A' 0 (ExCons Γ) (ExTyCons Γ A)
| se_ExS : ∀ k A A' Γ Γ',
    substEnv A k Γ Γ' →
    A' = ty_shift A 0 →
    substEnv A' (Nat.succ k) (ExCons Γ) (ExCons Γ')
| se_TyS : ∀ k A A' Γ Γ',
    substEnv A k Γ Γ' →
    A' = ty_shift A 0 →
    substEnv A' (Nat.succ k) (TyCons Γ) (TyCons Γ')
| se_ExTyS : ∀ k A A' B Γ Γ',
    substEnv A k Γ Γ' →
    A' = ty_shift A 0 →
    RegularTyp Γ B →
    substEnv A' (Nat.succ k) (ExTyCons Γ B) (ExTyCons Γ' B)

inductive Polar where
| Pos : Polar
| Neg : Polar
open Polar

def neg (p : Polar) : Polar :=
  match p with
  | Pos => Neg
  | Polar.Neg => Pos

inductive OpenTy : Env → Typ → Prop where
| o_var_ex : ∀ Δ x,
    lookupEx Δ x →
    OpenTy Δ (TVar x)
| o_arr_l : ∀ Δ A B,
    OpenTy Δ A →
    OpenTy Δ (Arr A B)
| o_arr_r : ∀ Δ A B,
    OpenTy Δ B →
    OpenTy Δ (Arr A B)
| o_all : ∀ Δ A,
    OpenTy (TyCons Δ) A →
    OpenTy Δ (All A)

inductive close : Env → Typ → Prop where
| c_int : ∀ Δ, close Δ intT
| c_var_ty : ∀ Δ x,
    lookupTy Δ x →
    close Δ (TVar x)
| c_var_exty : ∀ Δ x,
    lookupExTy' Δ x →
    close Δ (TVar x)
| c_arr : ∀ Δ A B,
    close Δ A →
    close Δ B →
    close Δ (Arr A B)
| c_all : ∀ Δ A,
    close (TyCons Δ) A →
    close Δ (All A)

inductive sub : Env → Typ → Polar → Typ → Env → Prop where
| s_int : ∀ Δ p,
    SRegular Δ →
    sub Δ intT p intT Δ
| s_var_ty : ∀ Δ p x,
    SRegular Δ →
    lookupTy Δ x →
    sub Δ (TVar x) p (TVar x) Δ
| s_ex_l : ∀ Δ Ψ x A,
    substEnv A x Δ Ψ →
    sub Δ (TVar x) Pos A Ψ
| s_ex_r : ∀ Δ Ψ x A,
    substEnv A x Δ Ψ →
    sub Δ A Neg (TVar x) Ψ
| s_exty_l : ∀ Δ x A,
    SRegular Δ →
    lookupExTy Δ x A →
    sub Δ (TVar x) Pos A Δ
| s_exty_r : ∀ Δ x A,
    SRegular Δ →
    lookupExTy Δ x A →
    sub Δ A Neg (TVar x) Δ
| s_arr : ∀ Δ Ω Ψ p A B C D,
    sub Δ C (neg p) A Ω →
    sub Ω B p D Ψ →
    sub Δ (Arr A B) p (Arr C D) Ψ
| s_all : ∀ Δ Ψ p A B,
    sub (TyCons Δ) A p B (TyCons Ψ) →
    sub Δ (All A) p (All B) Ψ

inductive grd_typ : Env → Typ → Typ → Prop where
| grd_int : ∀ Δ, grd_typ Δ intT intT
| grd_var_exty : ∀ Δ x A,
    lookupExTy Δ x A →
    grd_typ Δ (TVar x) A
| grd_var_ty : ∀ Δ x,
    lookupTy Δ x →
    grd_typ Δ (TVar x) (TVar x)
| grd_arr : ∀ Δ A B A' B',
    grd_typ Δ A A' →
    grd_typ Δ B B' →
    grd_typ Δ (Arr A B) (Arr A' B')
| grd_all : ∀ Δ A A',
    grd_typ (TyCons Δ) A A' →
    grd_typ Δ (All A) (All A')

def rm_sep (Γ : Env) : Env :=
  match Γ with
  | EnvEmpty      => EnvEmpty
  | TmCons Γ' A   => TmCons (rm_sep Γ') A
  | ExCons Γ'     => ExCons (rm_sep Γ')
  | TyCons Γ'     => TyCons (rm_sep Γ')
  | ExTyCons Γ' A => ExTyCons (rm_sep Γ') A
  | SepCons Γ'    => rm_sep Γ'

mutual
inductive ty : Env → Context → Trm → Typ → Prop where
| ty_lit : ∀ Γ n,
    TRegular Γ →
    ty Γ CtxEmpty (Lit n) intT
| ty_var : ∀ Γ x A,
    TRegular Γ →
    lookupTm Γ x A →
    ty Γ CtxEmpty (Var x) A
| ty_ann : ∀ Γ e A B,
    ty Γ (CtxTyp A) e B →
    ty Γ CtxEmpty (Ann e A) A
| ty_app : ∀ Γ Ctxt e1 e2 A B,
    ty Γ (CtxTrm e2 Ctxt) e1 (Arr A B) →
    ty Γ Ctxt (App e1 e2) B
| ty_lam1 : ∀ Γ A B C e,
    ty (TmCons Γ A) (CtxTyp B) e C →
    ty Γ (CtxTyp (Arr A B)) (Lam e) (Arr A C)
| ty_lam2 : ∀ Γ Ctxt A B e e2,
    ty Γ CtxEmpty e2 A →
    ty (TmCons Γ A) (tm_shift_ctx Ctxt 0) e B →
    ty Γ (CtxTrm e2 Ctxt) (Lam e) (Arr A B)
| ty_sub : ∀ Γ Ctxt g A B,
    ty Γ CtxEmpty g A →
    NonEmptyCtx Ctxt →
    GenericConsumer g →
    sub_ctx (SepCons Γ) A Ctxt (SepCons Γ) B →
    ty Γ Ctxt g B
| ty_tabs : ∀ Γ e A,
    ty (TyCons Γ) CtxEmpty e A →
    ty Γ CtxEmpty (TLam e) (All A)
| ty_tapp : ∀ Γ Ctxt e A B B',
    ty Γ (CtxTApp A Ctxt) e (All B) →
    B' = subst B 0 A →
    ty Γ Ctxt (TApp e A) B'
| ty_tabs_ty : ∀ Γ e A B,
    ty (TyCons Γ) (CtxTyp A) e B →
    ty Γ (CtxTyp (All A)) (TLam e) (All A)

inductive sub_ctx : Env → Typ → Context → Env → Typ → Prop where
| s_empty : ∀ Δ A A',
    SRegular Δ →
    close Δ A →
    grd_typ Δ A A' →
    sub_ctx Δ A CtxEmpty Δ A'
| s_typ : ∀ Δ A B Ψ,
    sub Δ A Pos B Ψ →
    sub_ctx Δ A (CtxTyp B) Ψ B
| s_trm_c : ∀ Δ A B Ctxt Ψ e A' A'' D,
    close Δ A →
    grd_typ Δ A A' →
    ty (rm_sep Δ) (CtxTyp A') e A'' →
    sub_ctx Δ B Ctxt Ψ D →
    sub_ctx Δ (Arr A B) (CtxTrm e Ctxt) Ψ (Arr A' D)
| s_trm_o : ∀ Δ A B e Ctxt Ψ C D Ω,
    OpenTy Δ A →
    ty (rm_sep Δ) CtxEmpty e C →
    sub Δ C Neg A Ω →
    sub_ctx Ω B Ctxt Ψ D →
    sub_ctx Δ (Arr A B) (CtxTrm e Ctxt) Ψ (Arr C D)
| s_alll : ∀ Δ A e Ctxt Ψ B C D,
    sub_ctx (ExCons Δ) A (CtxTrm (ty_shift_tm e 0) (ty_shift_ctx Ctxt 0)) (ExTyCons Ψ B) (Arr (ty_shift C 0) (ty_shift D 0)) →
    sub_ctx Δ (All A) (CtxTrm e Ctxt) Ψ (Arr C D)
| s_alll_no : ∀ Δ A e Ctxt Ψ C D,
    sub_ctx (ExCons Δ) A (CtxTrm (ty_shift_tm e 0) (ty_shift_ctx Ctxt 0)) (ExCons Ψ) (Arr (ty_shift C 0) (ty_shift D 0)) →
    sub_ctx Δ (All A) (CtxTrm e Ctxt) Ψ (Arr C D)
| s_tapp : ∀ Δ A B Ctxt Ψ C,
    sub_ctx (ExTyCons Δ B) A (ty_shift_ctx Ctxt 0) (ExTyCons Ψ B) C →
    sub_ctx Δ (All A) (CtxTApp B Ctxt) Ψ (All C)
| s_svar_trm : ∀ Δ x e Ctxt A B C,
    lookupExTy Δ x A →
    sub_ctx Δ A (CtxTrm e Ctxt) Δ (Arr B C) →
    sub_ctx Δ (TVar x) (CtxTrm e Ctxt) Δ (Arr B C)
| s_svar_tapp : ∀ Δ x Ctxt A B C,
    lookupExTy Δ x A →
    sub_ctx Δ A (CtxTApp B Ctxt) Δ (All C) →
    sub_ctx Δ (TVar x) (CtxTApp B Ctxt) Δ (All C)
| s_evar_infers : ∀ Δ x e Ctxt Ψ A,
    infs Δ (CtxTrm e Ctxt) A →
    substEnv A x Δ Ψ →
    sub_ctx Δ (TVar x) (CtxTrm e Ctxt) Ψ A

inductive infs : Env → Context → Typ → Prop where
| infs_z : ∀ Γ A,
    TRegular Γ →
    RegularTyp Γ A →
    infs Γ (CtxTyp A) A
| infs_s : ∀ Γ e Ctxt A B,
    ty Γ CtxEmpty e A →
    infs Γ Ctxt B →
    infs Γ (CtxTrm e Ctxt) (Arr A B)
end

def dec_sub (Δ : Env) (A : Typ) (p : Polar) (B : Typ) :
    Sum {Ω // sub Δ A p B Ω} (PLift (¬ ∃ Ω, sub Δ A p B Ω)) := by
  sorry

def dec_ty (Γ : Env) (C : Context) (e : Trm) :
    Sum {A // ty Γ C e A} (PLift (¬ ∃ A, ty Γ C e A)) := by
  sorry
end LocalTyping
