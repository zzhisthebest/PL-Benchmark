namespace HigherRank

abbrev typvar := Nat
abbrev expvar := Nat
abbrev vars := List Nat
def dom (e : List (Nat × α)) := e.map Prod.fst
def binds (x : Nat) (b : α) (g : List (Nat × α)) := (x,b) ∈ g



inductive typ : Type where
  | typ_unit : typ
  | typ_top : typ
  | typ_bot : typ
  | typ_var_b (_:Nat) : typ
  | typ_var_f (X:typvar) : typ
  | typ_arrow (A1:typ) (A2:typ) : typ
  | typ_all (A:typ) : typ
  | typ_union (A1:typ) (A2:typ) : typ
  | typ_intersection (A1:typ) (A2:typ) : typ
open typ

inductive exp : Type where
  | exp_unit : exp
  | exp_var_b (_:Nat) : exp
  | exp_var_f (x:expvar) : exp
  | exp_abs (e:exp) : exp
  | exp_app (e1:exp) (e2:exp) : exp
  | exp_tabs (e:exp) : exp
  | exp_tapp (e:exp) (A:typ) : exp
  | exp_anno (e:exp) (A:typ) : exp
open exp

mutual
inductive conts : Type where
  | conts_infabs (cd:contd) : conts
  | conts_inftapp (A:typ) (cs:conts) : conts
  | conts_inftappunion (A1:typ) (A2:typ) (cs:conts) : conts
  | conts_unioninftapp (A2:typ) (cs:conts) : conts
  | conts_sub (A:typ) : conts
inductive contd : Type where
  | contd_infabsunion (A:typ) (cd:contd) : contd
  | contd_infapp (e:exp) (cs:conts) : contd
  | contd_unioninfabs (A:typ) (B:typ) (cd:contd) : contd
end
open conts contd

inductive dbind : Type where
  | dbind_tvar_empty : dbind
  | dbind_stvar_empty : dbind
  | dbind_typ (A:typ) : dbind
open dbind

inductive abind : Type where
  | abind_tvar_empty : abind
  | abind_stvar_empty : abind
  | abind_etvar_empty : abind
  | abind_var_typ (A:typ) : abind
open abind

inductive work : Type where
  | work_infer (e:exp) (cs:conts) : work
  | work_check (e:exp) (A:typ) : work
  | work_infabs (A:typ) (cd:contd) : work
  | work_infabsunion (A1:typ) (B1:typ) (A2:typ) (cd:contd) : work
  | work_infapp (A:typ) (B:typ) (e:exp) (cs:conts) : work
  | work_inftapp (A1:typ) (A2:typ) (cs:conts) : work
  | work_sub (A1:typ) (A2:typ) : work
  | work_inftappunion (A1:typ) (A2:typ) (B:typ) (cs:conts) : work
  | work_unioninftapp (A1:typ) (A2:typ) (cs:conts) : work
  | work_unioninfabs (A1:typ) (B1:typ) (A2:typ) (B2:typ) (cd:contd) : work
  | work_applys (cs:conts) (A:typ) : work
  | work_applyd (cd:contd) (A:typ) (B:typ) : work
open work

abbrev denv := List (Nat × dbind)

abbrev aenv := List (Nat × abind)

inductive aworklist : Type where
  | aworklist_empty : aworklist
  | aworklist_cons_var (Γ:aworklist) (X:typvar) (ab:abind) : aworklist
  | aworklist_cons_work (Γ:aworklist) (w:work) : aworklist
open aworklist

def open_typ_wrt_typ_rec (k:Nat) (A_5:typ) (A__6:typ) : typ :=
  match A__6 with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | (typ_var_b nat) =>
      if nat < k then typ_var_b nat else if nat = k then A_5 else typ_var_b (nat - 1)
  | (typ_var_f X) => typ_var_f X
  | (typ_arrow A1 A2) => typ_arrow (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
  | (typ_all A) => typ_all (open_typ_wrt_typ_rec (Nat.succ k) A_5 A)
  | (typ_union A1 A2) => typ_union (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
  | (typ_intersection A1 A2) => typ_intersection (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)

def open_exp_wrt_exp_rec (k:Nat) (e_5:exp) (e__6:exp) : exp :=
  match e__6 with
  | exp_unit => exp_unit
  | (exp_var_b nat) =>
      if nat < k then exp_var_b nat else if nat = k then e_5 else exp_var_b (nat - 1)
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_exp_rec (Nat.succ k) e_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_exp_rec k e_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_exp_rec k e_5 e) A
  | (exp_anno e A) => exp_anno (open_exp_wrt_exp_rec k e_5 e) A

def open_exp_wrt_typ_rec (k:Nat) (A_5:typ) (e_5:exp) : exp :=
  match e_5 with
  | exp_unit => exp_unit
  | (exp_var_b nat) => exp_var_b nat
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_typ_rec k A_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_typ_rec k A_5 e1) (open_exp_wrt_typ_rec k A_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_typ_rec (Nat.succ k) A_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A)
  | (exp_anno e A) => exp_anno (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A)

def open_typ_wrt_typ (A_5 : typ) (A__6 : typ) :=
  open_typ_wrt_typ_rec 0 A__6 A_5

def open_exp_wrt_exp (e_5 : exp) (e__6 : exp) :=
  open_exp_wrt_exp_rec 0 e__6 e_5

def open_exp_wrt_typ (A_5 : exp) (e_5 : typ) :=
  open_exp_wrt_typ_rec 0 e_5 A_5

inductive lc_typ : typ → Prop where
  | lc_typ_unit : (lc_typ typ_unit)
  | lc_typ_top : (lc_typ typ_top)
  | lc_typ_bot : (lc_typ typ_bot)
  | lc_typ_var_f : ∀ (X:typvar), (lc_typ (typ_var_f X))
  | lc_typ_arrow : ∀ (A1 A2:typ), (lc_typ A1) →
      (lc_typ A2) →
      (lc_typ (typ_arrow A1 A2))
  | lc_typ_all : ∀ (A:typ), ( ∀ X , lc_typ ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      (lc_typ (typ_all A))
  | lc_typ_union : ∀ (A1 A2:typ), (lc_typ A1) →
      (lc_typ A2) →
      (lc_typ (typ_union A1 A2))
  | lc_typ_intersection : ∀ (A1 A2:typ), (lc_typ A1) →
      (lc_typ A2) →
      (lc_typ (typ_intersection A1 A2))
open lc_typ

def ftvar_in_typ (A_5:typ) : vars :=
  match A_5 with
  | typ_unit => []
  | typ_top => []
  | typ_bot => []
  | (typ_var_b nat) => []
  | (typ_var_f X) => [X]
  | (typ_arrow A1 A2) => (ftvar_in_typ A1) ++ (ftvar_in_typ A2)
  | (typ_all A) => (ftvar_in_typ A)
  | (typ_union A1 A2) => (ftvar_in_typ A1) ++ (ftvar_in_typ A2)
  | (typ_intersection A1 A2) => (ftvar_in_typ A1) ++ (ftvar_in_typ A2)

def subst_typ_in_typ (A_5:typ) (X5:typvar) (A__6:typ)  : typ :=
  match A__6 with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | (typ_var_b nat) => typ_var_b nat
  | (typ_var_f X) => (if X = X5 then A_5 else (typ_var_f X))
  | (typ_arrow A1 A2) => typ_arrow (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (typ_all A) => typ_all (subst_typ_in_typ A_5 X5 A)
  | (typ_union A1 A2) => typ_union (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (typ_intersection A1 A2) => typ_intersection (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)

def subst_typ_in_exp (A_5:typ) (X5:typvar) (e_5:exp)  : exp :=
  match e_5 with
  | exp_unit => exp_unit
  | (exp_var_b nat) => exp_var_b nat
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (subst_typ_in_exp A_5 X5 e)
  | (exp_app e1 e2) => exp_app (subst_typ_in_exp A_5 X5 e1) (subst_typ_in_exp A_5 X5 e2)
  | (exp_tabs e) => exp_tabs (subst_typ_in_exp A_5 X5 e)
  | (exp_tapp e A) => exp_tapp (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
  | (exp_anno e A) => exp_anno (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)

mutual
def subst_typ_in_contd (A5:typ) (X5:typvar) (cd5:contd)  : contd :=
  match cd5 with
  | (contd_infabsunion A cd) => contd_infabsunion (subst_typ_in_typ A5 X5 A) (subst_typ_in_contd A5 X5 cd)
  | (contd_infapp e cs) => contd_infapp (subst_typ_in_exp A5 X5 e) (subst_typ_in_conts A5 X5 cs)
  | (contd_unioninfabs A B cd) => contd_unioninfabs (subst_typ_in_typ A5 X5 A) (subst_typ_in_typ A5 X5 B) (subst_typ_in_contd A5 X5 cd)
def subst_typ_in_conts (A_5:typ) (X5:typvar) (cs5:conts)  : conts :=
  match cs5 with
  | (conts_infabs cd) => conts_infabs (subst_typ_in_contd A_5 X5 cd)
  | (conts_inftapp A cs) => conts_inftapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_conts A_5 X5 cs)
  | (conts_inftappunion A1 A2 cs) => conts_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (conts_unioninftapp A2 cs) => conts_unioninftapp (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (conts_sub A) => conts_sub (subst_typ_in_typ A_5 X5 A)
end

def subst_typ_in_work (A_5:typ) (X5:typvar) (w5:work) : work :=
  match w5 with
  | (work_infer e cs) => work_infer (subst_typ_in_exp A_5 X5 e) (subst_typ_in_conts A_5 X5 cs)
  | (work_check e A) => work_check (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
  | (work_infabs A cd) => work_infabs (subst_typ_in_typ A_5 X5 A) (subst_typ_in_contd A_5 X5 cd)
  | (work_infabsunion A1 B1 A2 cd) => work_infabsunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 B1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_contd A_5 X5 cd)
  | (work_infapp A B e cs) => work_infapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_typ A_5 X5 B) (subst_typ_in_exp A_5 X5 e) (subst_typ_in_conts A_5 X5 cs)
  | (work_inftapp A1 A2 cs) => work_inftapp (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (work_sub A1 A2) => work_sub (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (work_inftappunion A1 A2 B cs) => work_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_typ A_5 X5 B) (subst_typ_in_conts A_5 X5 cs)
  | (work_unioninftapp A1 A2 cs) => work_unioninftapp (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (work_unioninfabs A1 B1 A2 B2 cd) => work_unioninfabs (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 B1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_typ A_5 X5 B2) (subst_typ_in_contd A_5 X5 cd)
  | (work_applys cs A) => work_applys (subst_typ_in_conts A_5 X5 cs) (subst_typ_in_typ A_5 X5 A)
  | (work_applyd cd A B) => work_applyd (subst_typ_in_contd A_5 X5 cd) (subst_typ_in_typ A_5 X5 A) (subst_typ_in_typ A_5 X5 B)

def subst_typ_in_abind (A5:typ) (X5:typvar) (ab5:abind) : abind :=
  match ab5 with
  | abind_tvar_empty => abind_tvar_empty
  | abind_stvar_empty => abind_stvar_empty
  | abind_etvar_empty => abind_etvar_empty
  | (abind_var_typ A) => abind_var_typ (subst_typ_in_typ A5 X5 A)

def subst_typ_in_aworklist (A5:typ) (X5:typvar) (Γ_5:aworklist)  : aworklist :=
  match Γ_5 with
  | aworklist_empty => aworklist_empty
  | (aworklist_cons_var Γ X ab) => aworklist_cons_var (subst_typ_in_aworklist A5 X5 Γ) X (subst_typ_in_abind A5 X5 ab)
  | (aworklist_cons_work Γ w) => aworklist_cons_work (subst_typ_in_aworklist A5 X5 Γ) (subst_typ_in_work A5 X5 w)

def awl_to_aenv (Γ : aworklist) : aenv :=
  match Γ with
  | aworklist_empty => []
  | aworklist_cons_work Γ' _ => awl_to_aenv Γ'
  | aworklist_cons_var Γ' x b => (x,b) :: awl_to_aenv Γ'

inductive s_in : typvar → typ → Prop where
  | s_in__var : ∀ (X:typvar), s_in X (typ_var_f X)
  | s_in__arrow1 : ∀ (X:typvar) (A1 A2:typ), lc_typ A2 →
      s_in X A1 →
      s_in X (typ_arrow A1 A2)
  | s_in__arrow2 : ∀ (X:typvar) (A1 A2:typ), lc_typ A1 →
      s_in X A2 →
      s_in X (typ_arrow A1 A2)
  | s_in__all : ∀ (L:vars) (X:typvar) (A:typ), ( ∀ Y , Y ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f Y) ) ) →
      s_in X (typ_all A)
  | s_in__union : ∀ (X:typvar) (A1 A2:typ), s_in X A1 →
      s_in X A2 →
      s_in X (typ_union A1 A2)
  | s_in__intersection : ∀ (X:typvar) (A1 A2:typ), s_in X A1 →
      s_in X A2 →
      s_in X (typ_intersection A1 A2)
open s_in

inductive d_wneq_all : denv → typ → Prop where
  | d_wneq_all__unit : ∀ (Ψ:denv), d_wneq_all Ψ typ_unit
  | d_wneq_all__top : ∀ (Ψ:denv), d_wneq_all Ψ typ_top
  | d_wneq_all__tvar : ∀ (Ψ:denv) (X:typvar), binds ( X ) ( dbind_tvar_empty ) ( Ψ ) →
      d_wneq_all Ψ (typ_var_f X)
  | d_wneq_all__arrow : ∀ (Ψ:denv) (A1 A2:typ), lc_typ A1 →
      lc_typ A2 →
      d_wneq_all Ψ (typ_arrow A1 A2)
  | d_wneq_all__union1 : ∀ (Ψ:denv) (A1 A2:typ), lc_typ A2 →
      d_wneq_all Ψ A1 →
      d_wneq_all Ψ (typ_union A1 A2)
  | d_wneq_all__union2 : ∀ (Ψ:denv) (A1 A2:typ), lc_typ A1 →
      d_wneq_all Ψ A2 →
      d_wneq_all Ψ (typ_union A1 A2)
  | d_wneq_all__intersection2 : ∀ (Ψ:denv) (A1 A2:typ), d_wneq_all Ψ A1 →
      d_wneq_all Ψ A2 →
      d_wneq_all Ψ (typ_intersection A1 A2)
open d_wneq_all

inductive d_wf_typ : denv → typ → Prop where
  | d_wf_typ__unit : ∀ (Ψ:denv), d_wf_typ Ψ typ_unit
  | d_wf_typ__bot : ∀ (Ψ:denv), d_wf_typ Ψ typ_bot
  | d_wf_typ__top : ∀ (Ψ:denv), d_wf_typ Ψ typ_top
  | d_wf_typ__tvar : ∀ (Ψ:denv) (X:typvar), binds ( X ) ( dbind_tvar_empty ) ( Ψ ) →
      d_wf_typ Ψ (typ_var_f X)
  | d_wf_typ__stvar : ∀ (Ψ:denv) (X:typvar), binds ( X ) ( dbind_stvar_empty ) ( Ψ ) →
      d_wf_typ Ψ (typ_var_f X)
  | d_wf_typ__arrow : ∀ (Ψ:denv) (A1 A2:typ), d_wf_typ Ψ A1 →
      d_wf_typ Ψ A2 →
      d_wf_typ Ψ (typ_arrow A1 A2)
  | d_wf_typ__all : ∀ (L:vars) (Ψ:denv) (A:typ), ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      ( ∀ X , X ∉ L →
      d_wf_typ ( (X,dbind_tvar_empty) :: Ψ ) ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      d_wf_typ Ψ (typ_all A)
  | d_wf_typ__union : ∀ (Ψ:denv) (A1 A2:typ), d_wf_typ Ψ A1 →
      d_wf_typ Ψ A2 →
      d_wf_typ Ψ (typ_union A1 A2)
  | d_wf_typ__intersection : ∀ (Ψ:denv) (A1 A2:typ), d_wf_typ Ψ A1 →
      d_wf_typ Ψ A2 →
      d_wf_typ Ψ (typ_intersection A1 A2)
open d_wf_typ

inductive d_wf_exp : denv → exp → Prop where
  | d_wf_exp__unit : ∀ (Ψ:denv), d_wf_exp Ψ exp_unit
  | d_wf_exp__var : ∀ (Ψ:denv) (x:expvar) (A:typ), binds ( x ) ( (dbind_typ A) ) ( Ψ ) →
      d_wf_exp Ψ (exp_var_f x)
  | d_wf_exp__abs : ∀ (L:vars) (Ψ:denv) (e:exp) (T:typ), d_wf_typ Ψ T →
      ( ∀ x , x ∉ L →
      d_wf_exp ( (x,(dbind_typ T)) :: Ψ ) ( open_exp_wrt_exp e (exp_var_f x) ) ) →
      d_wf_exp Ψ (exp_abs e)
  | d_wf_exp__app : ∀ (Ψ:denv) (e1 e2:exp), d_wf_exp Ψ e1 →
      d_wf_exp Ψ e2 →
      d_wf_exp Ψ (exp_app e1 e2)
  | d_wf_exp__tabs : ∀ (L:vars) (Ψ:denv) (e:exp) (A:typ), ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      ( ∀ X , X ∉ L →
      d_wf_exp ( (X,dbind_tvar_empty) :: Ψ ) (exp_anno ( open_exp_wrt_typ e (typ_var_f X) ) ( open_typ_wrt_typ A (typ_var_f X) ) ) ) →
      d_wf_exp Ψ (exp_tabs ( (exp_anno e A) ) )
  | d_wf_exp__tapp : ∀ (Ψ:denv) (e:exp) (A:typ), d_wf_typ Ψ A →
      d_wf_exp Ψ e →
      d_wf_exp Ψ (exp_tapp e A)
  | d_wf_exp__anno : ∀ (Ψ:denv) (e:exp) (A:typ), d_wf_typ Ψ A →
      d_wf_exp Ψ e →
      d_wf_exp Ψ (exp_anno e A)
open d_wf_exp

inductive d_wf_tenv : denv → Prop where
  | d_wf_tenv__empty : d_wf_tenv []
  | d_wf_tenv__tvar : ∀ (Ψ:denv) (X:typvar), d_wf_tenv Ψ →
      ( X ∉ dom ( Ψ )) →
      d_wf_tenv ( (X,dbind_tvar_empty) :: Ψ )
  | d_wf_tenv__typ : ∀ (Ψ:denv) (x:expvar) (A:typ), d_wf_tenv Ψ →
      d_wf_typ Ψ A →
      ( x ∉ dom ( Ψ )) →
      d_wf_tenv ( (x,(dbind_typ A)) :: Ψ )
open d_wf_tenv

inductive d_wf_env : denv → Prop where
  | d_wf_env__empty : ∀ (Ψ:denv), d_wf_tenv Ψ →
      d_wf_env Ψ
  | d_wf_env__stvar : ∀ (Ψ:denv) (X:typvar), d_wf_env Ψ →
      ( X ∉ dom ( Ψ )) →
      d_wf_env ( (X,dbind_stvar_empty) :: Ψ )
open d_wf_env

inductive d_mono_typ : denv → typ → Prop where
  | d_mono_typ__unit : ∀ (Ψ:denv), d_mono_typ Ψ typ_unit
  | d_mono_typ__tvar : ∀ (Ψ:denv) (X:typvar), binds ( X ) ( dbind_tvar_empty ) ( Ψ ) →
      d_mono_typ Ψ (typ_var_f X)
  | d_mono_typ__arrow : ∀ (Ψ:denv) (A1 A2:typ), d_mono_typ Ψ A1 →
      d_mono_typ Ψ A2 →
      d_mono_typ Ψ (typ_arrow A1 A2)
open d_mono_typ

inductive a_wneq_all : aenv → typ → Prop where
  | a_wneq_all__unit : ∀ (Ξ:aenv), a_wneq_all Ξ typ_unit
  | a_wneq_all__top : ∀ (Ξ:aenv), a_wneq_all Ξ typ_top
  | a_wneq_all__tvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_tvar_empty ) ( Ξ ) →
      a_wneq_all Ξ (typ_var_f X)
  | a_wneq_all__etvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_etvar_empty ) ( Ξ ) →
      a_wneq_all Ξ (typ_var_f X)
  | a_wneq_all__arrow : ∀ (Ξ:aenv) (A1 A2:typ), lc_typ A1 →
      lc_typ A2 →
      a_wneq_all Ξ (typ_arrow A1 A2)
  | a_wneq_all__union1 : ∀ (Ξ:aenv) (A1 A2:typ), lc_typ A2 →
      a_wneq_all Ξ A1 →
      a_wneq_all Ξ (typ_union A1 A2)
  | a_wneq_all__union2 : ∀ (Ξ:aenv) (A1 A2:typ), lc_typ A1 →
      a_wneq_all Ξ A2 →
      a_wneq_all Ξ (typ_union A1 A2)
  | a_wneq_all__intersection2 : ∀ (Ξ:aenv) (A1 A2:typ), a_wneq_all Ξ A1 →
      a_wneq_all Ξ A2 →
      a_wneq_all Ξ (typ_intersection A1 A2)
open a_wneq_all

inductive a_wf_typ : aenv → typ → Prop where
  | a_wf_typ__unit : ∀ (Ξ:aenv), a_wf_typ Ξ typ_unit
  | a_wf_typ__bot : ∀ (Ξ:aenv), a_wf_typ Ξ typ_bot
  | a_wf_typ__top : ∀ (Ξ:aenv), a_wf_typ Ξ typ_top
  | a_wf_typ__tvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_tvar_empty ) ( Ξ ) →
      a_wf_typ Ξ (typ_var_f X)
  | a_wf_typ__stvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_stvar_empty ) ( Ξ ) →
      a_wf_typ Ξ (typ_var_f X)
  | a_wf_typ__etvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_etvar_empty ) ( Ξ ) →
      a_wf_typ Ξ (typ_var_f X)
  | a_wf_typ__arrow : ∀ (Ξ:aenv) (A1 A2:typ), a_wf_typ Ξ A1 →
      a_wf_typ Ξ A2 →
      a_wf_typ Ξ (typ_arrow A1 A2)
  | a_wf_typ__all : ∀ (L:vars) (Ξ:aenv) (A:typ), ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      ( ∀ X , X ∉ L →
      a_wf_typ ( (X,abind_tvar_empty) :: Ξ ) ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      a_wf_typ Ξ (typ_all A)
  | a_wf_typ__union : ∀ (Ξ:aenv) (A1 A2:typ), a_wf_typ Ξ A1 →
      a_wf_typ Ξ A2 →
      a_wf_typ Ξ (typ_union A1 A2)
  | a_wf_typ__intersection : ∀ (Ξ:aenv) (A1 A2:typ), a_wf_typ Ξ A1 →
      a_wf_typ Ξ A2 →
      a_wf_typ Ξ (typ_intersection A1 A2)
open a_wf_typ

inductive a_mono_typ : aenv → typ → Prop where
  | a_mono_typ__unit : ∀ (Ξ:aenv), a_mono_typ Ξ typ_unit
  | a_mono_typ__tvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_tvar_empty ) ( Ξ ) →
      a_mono_typ Ξ (typ_var_f X)
  | a_mono_typ__etvar : ∀ (Ξ:aenv) (X:typvar), binds ( X ) ( abind_etvar_empty ) ( Ξ ) →
      a_mono_typ Ξ (typ_var_f X)
  | a_mono_typ__arrow : ∀ (Ξ:aenv) (A1 A2:typ), a_mono_typ Ξ A1 →
      a_mono_typ Ξ A2 →
      a_mono_typ Ξ (typ_arrow A1 A2)
open a_mono_typ

inductive a_wf_exp : aenv → exp → Prop where
  | a_wf_exp__unit : ∀ (Ξ:aenv), a_wf_exp Ξ exp_unit
  | a_wf_exp__var : ∀ (Ξ:aenv) (x:expvar) (A:typ), binds ( x ) ( (abind_var_typ A) ) ( Ξ ) →
      a_wf_exp Ξ (exp_var_f x)
  | a_wf_exp__abs : ∀ (L:vars) (Ξ:aenv) (e:exp) (T:typ), a_wf_typ Ξ T →
      ( ∀ x , x ∉ L →
      a_wf_exp ( (x,(abind_var_typ T)) :: Ξ ) ( open_exp_wrt_exp e (exp_var_f x) ) ) →
      a_wf_exp Ξ (exp_abs e)
  | a_wf_exp__app : ∀ (Ξ:aenv) (e1 e2:exp), a_wf_exp Ξ e1 →
      a_wf_exp Ξ e2 →
      a_wf_exp Ξ (exp_app e1 e2)
  | a_wf_exp__tabs : ∀ (L:vars) (Ξ:aenv) (e:exp) (A:typ), ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      ( ∀ X , X ∉ L →
      a_wf_exp ( (X,abind_tvar_empty) :: Ξ ) (exp_anno ( open_exp_wrt_typ e (typ_var_f X) ) ( open_typ_wrt_typ A (typ_var_f X) ) ) ) →
      a_wf_exp Ξ (exp_tabs ( (exp_anno e A) ) )
  | a_wf_exp__tapp : ∀ (Ξ:aenv) (e:exp) (A:typ), a_wf_typ Ξ A →
      a_wf_exp Ξ e →
      a_wf_exp Ξ (exp_tapp e A)
  | a_wf_exp__anno : ∀ (Ξ:aenv) (e:exp) (A:typ), a_wf_typ Ξ A →
      a_wf_exp Ξ e →
      a_wf_exp Ξ (exp_anno e A)
open a_wf_exp

inductive apply_conts : conts → typ → work → Prop where
  | apply_conts__infabs: ∀ A cs, apply_conts (conts_infabs cs) A (work_infabs A cs)
  | apply_conts__inftapp : ∀ A B cs, apply_conts (conts_inftapp B cs) A (work_inftapp A B cs)
  | apply_conts__inftappunion : ∀ A2 B C1 cs, apply_conts (conts_inftappunion A2 B cs) C1 (work_inftappunion C1 A2 B cs)
  | apply_conts__unioninftapp : ∀ A1 A2 cs, apply_conts (conts_unioninftapp A1 cs) A2 (work_unioninftapp A1 A2 cs)
  | apply_conts__sub : ∀ A B, apply_conts (conts_sub B) A (work_sub A B)
open apply_conts

inductive apply_contd : contd → typ → typ → work → Prop where
  | apply_contd__infapp : ∀ A B e c, apply_contd (contd_infapp e c) A B (work_infapp A B e c)
  | apply_contd__infabsunion : ∀ A2 B1 C1 c, apply_contd (contd_infabsunion A2 c) B1 C1 (work_infabsunion B1 C1 A2 c)
  | apply_contd__unioninfabs : ∀ B1 B2 C1 C2 c, apply_contd (contd_unioninfabs B1 C1 c) B2 C2 (work_unioninfabs B1 C1 B2 C2 c)
open apply_contd

inductive d_sub : denv → typ → typ → Prop where
  | d_sub__top : ∀ (Ψ:denv) (A:typ), d_wf_env Ψ →
      d_wf_typ Ψ A →
      d_sub Ψ A typ_top
  | d_sub__bot : ∀ (Ψ:denv) (B:typ), d_wf_env Ψ →
      d_wf_typ Ψ B →
      d_sub Ψ typ_bot B
  | d_sub__unit : ∀ (Ψ:denv), d_wf_env Ψ →
      d_sub Ψ typ_unit typ_unit
  | d_sub__tvar : ∀ (Ψ:denv) (X:typvar), d_wf_env Ψ →
      d_wf_typ Ψ (typ_var_f X) →
      d_sub Ψ (typ_var_f X) (typ_var_f X)
  | d_sub__arrow : ∀ (Ψ:denv) (A1 A2 B1 B2:typ), d_sub Ψ B1 A1 →
      d_sub Ψ A2 B2 →
      d_sub Ψ (typ_arrow A1 A2) (typ_arrow B1 B2)
  | d_sub__all : ∀ (L:vars) (Ψ:denv) (A B:typ), ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ B (typ_var_f X) ) ) →
      ( ∀ X , X ∉ L →
      d_sub ( (X,dbind_stvar_empty) :: Ψ ) ( open_typ_wrt_typ A (typ_var_f X) ) ( open_typ_wrt_typ B (typ_var_f X) ) ) →
      d_sub Ψ (typ_all A) (typ_all B)
  | d_sub__alll : ∀ (L:vars) (Ψ:denv) (A B T:typ), d_wneq_all Ψ B →
      ( ∀ X , X ∉ L →
      s_in X ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      d_mono_typ Ψ T →
      d_sub Ψ (open_typ_wrt_typ A T ) B →
      d_sub Ψ (typ_all A) B
  | d_sub__intersection1 : ∀ (Ψ:denv) (A B1 B2:typ), d_sub Ψ A B1 →
      d_sub Ψ A B2 →
      d_sub Ψ A (typ_intersection B1 B2)
  | d_sub__intersection2 : ∀ (Ψ:denv) (A1 A2 B:typ), d_sub Ψ A1 B →
      d_wf_typ Ψ A2 →
      d_sub Ψ (typ_intersection A1 A2) B
  | d_sub__intersection3 : ∀ (Ψ:denv) (A1 A2 B:typ), d_sub Ψ A2 B →
      d_wf_typ Ψ A1 →
      d_sub Ψ (typ_intersection A1 A2) B
  | d_sub__union1 : ∀ (Ψ:denv) (A B1 B2:typ), d_sub Ψ A B1 →
      d_wf_typ Ψ B2 →
      d_sub Ψ A (typ_union B1 B2)
  | d_sub__union2 : ∀ (Ψ:denv) (A B1 B2:typ), d_sub Ψ A B2 →
      d_wf_typ Ψ B1 →
      d_sub Ψ A (typ_union B1 B2)
  | d_sub__union3 : ∀ (Ψ:denv) (A1 A2 B:typ), d_sub Ψ A1 B →
      d_sub Ψ A2 B →
      d_sub Ψ (typ_union A1 A2) B
open d_sub

inductive d_inftapp : denv → typ → typ → typ → Prop where
  | d_inftapp__bot : ∀ (Ψ:denv) (B:typ), d_wf_tenv Ψ →
      d_wf_typ Ψ B →
      d_inftapp Ψ typ_bot B typ_bot
  | d_inftapp__all : ∀ (Ψ:denv) (A B:typ), d_wf_tenv Ψ →
      d_wf_typ Ψ (typ_all A) →
      d_wf_typ Ψ B →
      d_inftapp Ψ (typ_all A) B (open_typ_wrt_typ A B )
  | d_inftapp__intersection1 : ∀ (Ψ:denv) (A1 A2 B C:typ), d_wf_typ Ψ A2 →
      d_inftapp Ψ A1 B C →
      d_inftapp Ψ (typ_intersection A1 A2) B C
  | d_inftapp__intersection2 : ∀ (Ψ:denv) (A1 A2 B C:typ), d_wf_typ Ψ A1 →
      d_inftapp Ψ A2 B C →
      d_inftapp Ψ (typ_intersection A1 A2) B C
  | d_inftapp__union : ∀ (Ψ:denv) (A1 A2 B C1 C2:typ), d_inftapp Ψ A1 B C1 →
      d_inftapp Ψ A2 B C2 →
      d_inftapp Ψ (typ_union A1 A2) B (typ_union C1 C2)
open d_inftapp

inductive d_infabs : denv → typ → typ → typ → Prop where
  | d_infabs__bot : ∀ (Ψ:denv), d_wf_tenv Ψ →
      d_infabs Ψ typ_bot typ_top typ_bot
  | d_infabs__arr : ∀ (Ψ:denv) (A B:typ), d_wf_tenv Ψ →
      d_wf_typ Ψ A →
      d_wf_typ Ψ B →
      d_infabs Ψ (typ_arrow A B) A B
  | d_infabs__all : ∀ (Ψ:denv) (A B C T:typ), d_mono_typ Ψ T →
      d_wf_typ Ψ (typ_all A) →
      d_infabs Ψ (open_typ_wrt_typ A T ) B C →
      d_infabs Ψ (typ_all A) B C
  | d_infabs__intersection1 : ∀ (Ψ:denv) (A1 A2 B C:typ), d_wf_typ Ψ A2 →
      d_infabs Ψ A1 B C →
      d_infabs Ψ (typ_intersection A1 A2) B C
  | d_infabs__intersection2 : ∀ (Ψ:denv) (A1 A2 B C:typ), d_wf_typ Ψ A1 →
      d_infabs Ψ A2 B C→ d_infabs Ψ (typ_intersection A1 A2) B C
  | d_infabs__union : ∀ (Ψ:denv) (A1 A2 B1 B2 C1 C2:typ), d_infabs Ψ A1 B1 C1 →
      d_infabs Ψ A2 B2 C2 →
      d_infabs Ψ (typ_union A1 A2) (typ_intersection B1 B2) (typ_union C1 C2)
open d_infabs

inductive typing_mode where
  | typingmode__inf
  | typingmode__chk
open typing_mode

inductive d_chk_inf : denv → exp → typing_mode → typ → Prop where
  | d_chk_inf__inf_var : ∀ (Ψ:denv) (x:expvar) (A:typ), d_wf_tenv Ψ →
      binds ( x ) ( (dbind_typ A) ) ( Ψ ) →
      d_chk_inf Ψ (exp_var_f x) typingmode__inf A
  | d_chk_inf__inf_anno : ∀ (Ψ:denv) (e:exp) (A:typ), d_wf_typ Ψ A →
      d_chk_inf Ψ e typingmode__chk A →
      d_chk_inf Ψ ( (exp_anno e A) ) typingmode__inf A
  | d_chk_inf__inf_unit : ∀ (Ψ:denv), d_wf_tenv Ψ →
      d_chk_inf Ψ exp_unit typingmode__inf typ_unit
  | d_chk_inf__inf_app : ∀ (Ψ:denv) (e1 e2:exp) (A B C:typ), d_chk_inf Ψ e1 typingmode__inf A →
      d_infabs Ψ A B C →
      d_chk_inf Ψ e2 typingmode__chk B →
      d_chk_inf Ψ ( (exp_app e1 e2) ) typingmode__inf C
  | d_chk_inf__inf_abs_mono : ∀ (L:vars) (Ψ:denv) (e:exp) (A B:typ), d_mono_typ Ψ (typ_arrow A B) →
      ( ∀ x , x ∉ L →
      d_chk_inf ( (x,(dbind_typ A)) :: Ψ ) ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk B ) →
      d_chk_inf Ψ (exp_abs e) typingmode__inf (typ_arrow A B)
  | d_chk_inf__inf_tabs : ∀ (L:vars) (Ψ:denv) (e:exp) (A:typ), ( ∀ X, X ∉ L →
      s_in X (open_typ_wrt_typ A (typ_var_f X)) ) →
      ( ∀ X , X ∉ L →
      d_chk_inf ( (X,dbind_tvar_empty) :: Ψ ) ( open_exp_wrt_typ e (typ_var_f X) ) typingmode__chk ( open_typ_wrt_typ A (typ_var_f X) ) ) →
      d_chk_inf Ψ (exp_tabs (exp_anno e A)) typingmode__inf (typ_all A)
  | d_chk_inf__inf_tapp : ∀ (Ψ:denv) (e1:exp) (A B C:typ), d_wf_typ Ψ B →
      d_chk_inf Ψ e1 typingmode__inf A →
      d_inftapp Ψ A B C →
      d_chk_inf Ψ (exp_tapp e1 B) typingmode__inf C
  | d_chk_inf__chk_abstop : ∀ (L:vars) (Ψ:denv) (e:exp), ( ∀ x , x ∉ L →
      d_chk_inf ( (x,(dbind_typ typ_bot)) :: Ψ ) ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk typ_top ) →
      d_chk_inf Ψ (exp_abs e) typingmode__chk typ_top
  | d_chk_inf__chk_abs : ∀ (L:vars) (Ψ:denv) (e:exp) (A1 A2:typ), d_wf_typ Ψ A1 →
      ( ∀ x , x ∉ L →
      d_chk_inf ( (x,(dbind_typ A1)) :: Ψ ) ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk A2 ) →
      d_chk_inf Ψ (exp_abs e) typingmode__chk (typ_arrow A1 A2)
  | d_chk_inf__chk_sub : ∀ (Ψ:denv) (e:exp) (A B:typ), d_chk_inf Ψ e typingmode__inf B →
      d_sub Ψ B A →
      d_chk_inf Ψ e typingmode__chk A
  | d_chk_inf__chk_inter : ∀ (Ψ:denv) (e:exp) (A1 A2:typ), d_chk_inf Ψ e typingmode__chk A1 →
      d_chk_inf Ψ e typingmode__chk A2 →
      d_chk_inf Ψ e typingmode__chk (typ_intersection A1 A2)
  | d_chk_inf__chk_union1 : ∀ (Ψ:denv) (e:exp) (A1 A2:typ), d_chk_inf Ψ e typingmode__chk A1 →
      d_wf_typ Ψ A2 →
      d_chk_inf Ψ e typingmode__chk (typ_union A1 A2)
  | d_chk_inf__chk_union2 : ∀ (Ψ:denv) (e:exp) (A1 A2:typ), d_chk_inf Ψ e typingmode__chk A2 →
      d_wf_typ Ψ A1 →
      d_chk_inf Ψ e typingmode__chk (typ_union A1 A2)
open d_chk_inf

def awl_app (Γ1 Γ2 : aworklist) : aworklist :=
  match Γ1 with
  | aworklist_empty => Γ2
  | aworklist_cons_var Γ1' X b => aworklist_cons_var (awl_app Γ1' Γ2) X b
  | aworklist_cons_work Γ1' w => aworklist_cons_work (awl_app Γ1' Γ2) w

inductive aworklist_subst : aworklist → typvar → typ → aworklist → aworklist → Prop where
  | a_ws__stop : ∀ Γ X A , aworklist_subst (aworklist_cons_var Γ X (abind_etvar_empty)) X A Γ aworklist_empty
  | a_ws__var_stay : ∀ Γ X Y A B Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 →
      aworklist_subst (aworklist_cons_var Γ Y (abind_var_typ B)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_var_typ B))
  | a_ws__tvar_stay : ∀ Γ X Y A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 →
      Y ≠ X →
      Y ∉ ftvar_in_typ A →
      aworklist_subst (aworklist_cons_var Γ Y (abind_tvar_empty)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_tvar_empty))
  | a_ws__stvar_stay : ∀ Γ X Y A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 →
      Y ≠ X →
      Y ∉ ftvar_in_typ A →
      aworklist_subst (aworklist_cons_var Γ Y (abind_stvar_empty)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_stvar_empty))
  | a_ws__work_stay : ∀ Γ X A w Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 →
      aworklist_subst (aworklist_cons_work Γ w) X A Γ1 (aworklist_cons_work Γ2 w)
  | a_ws__etvar_stay : ∀ Γ X Y A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 →
      Y ≠ X →
      Y ∉ ftvar_in_typ A →
      aworklist_subst (aworklist_cons_var Γ Y (abind_etvar_empty)) X A Γ1 (aworklist_cons_var Γ2 Y (abind_etvar_empty))
  | a_ws__etvar_move : ∀ Γ1 Γ2 X Y A Γ'1 Γ'2, aworklist_subst (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty)) X A Γ'1 Γ'2 →
      Y ≠ X →
      Y ∈ ftvar_in_typ A →
      aworklist_subst (aworklist_cons_var (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) Y (abind_etvar_empty)) X A Γ'1 Γ'2
open aworklist_subst

inductive a_wl_red : aworklist → Prop where
  | a_wl_red__empty : a_wl_red aworklist_empty
  | a_wl_red__gc_var : ∀ (Γ:aworklist) (X:typvar) (b:abind), a_wl_red Γ →
      a_wl_red (aworklist_cons_var Γ X b)
  | a_wl_red__sub_top : ∀ (Γ:aworklist) (B1:typ), a_wl_red Γ →
      a_wl_red (aworklist_cons_work Γ (work_sub B1 typ_top))
  | a_wl_red__sub_bot : ∀ (Γ:aworklist) (A:typ), a_wl_red Γ →
      a_wl_red (aworklist_cons_work Γ (work_sub typ_bot A))
  | a_wl_red__sub_unit : ∀ (Γ:aworklist), a_wl_red Γ →
      a_wl_red (aworklist_cons_work Γ (work_sub typ_unit typ_unit))
  | a_wl_red__sub_tvar : ∀ (Γ:aworklist) (X:typvar), a_wl_red Γ →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_var_f X)))
  | a_wl_red__subarrow : ∀ (Γ:aworklist) (B1 B2 A1 A2:typ), a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2)))
  | a_wl_red__sub_alll : ∀ (L:vars) (Γ:aworklist) (B1 A1:typ), a_wneq_all (awl_to_aenv Γ) A1 →
      ( ∀ X , X ∉ L →
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_sub ( open_typ_wrt_typ B1 (typ_var_f X) ) A1)) ) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_all B1) A1))
  | a_wl_red__sub_all : ∀ (L:vars) (Γ:aworklist) (B1 A1:typ), ( ∀ X , X ∉ L →
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty) (work_sub ( open_typ_wrt_typ B1 (typ_var_f X) ) ( open_typ_wrt_typ A1 (typ_var_f X) ) )) ) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_all B1) (typ_all A1)))
  | a_wl_red__sub_arrow1 : ∀ (L:vars) (Γ:aworklist) (X:typvar) (A1 A2:typ), binds ( X ) ( abind_etvar_empty ) ( ( awl_to_aenv Γ ) ) →
      ( a_mono_typ ( awl_to_aenv Γ ) ( (typ_arrow A1 A2) ) →
      False ) →
      (∀ X1, X1 ∉ L →
      ∀ X2, X2 ∉ (L ++ [X1]) →
      ∀ Γ1 Γ2, (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_var_f X) (typ_arrow A1 A2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2) →
      (a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1 ) ) ) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_arrow A1 A2)))
  | a_wl_red__sub_arrow2 : ∀ (L:vars) (Γ:aworklist) (A1 A2:typ) (X:typvar), binds ( X ) ( abind_etvar_empty ) ( ( awl_to_aenv Γ ) ) →
      ( a_mono_typ ( awl_to_aenv Γ ) ( (typ_arrow A1 A2) ) →
      False ) →
      (∀ X1, X1 ∉ L →
      ∀ X2, X2 ∉ (L ++ [X1]) →
      ∀ Γ1 Γ2, (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_arrow A1 A2) (typ_var_f X))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2) →
      (a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1 ) ) ) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_arrow A1 A2) (typ_var_f X)))
  | a_wl_red__sub_etvarmono1 : ∀ (Γ Γ1 Γ2:aworklist) (X:typvar) (A:typ), binds ( X ) abind_etvar_empty ( ( awl_to_aenv Γ ) ) →
      a_mono_typ ( awl_to_aenv Γ ) A →
      X ∉ ftvar_in_typ A →
      (aworklist_subst Γ X A Γ1 Γ2) →
      a_wl_red (awl_app (subst_typ_in_aworklist A X Γ2) Γ1 ) →
      a_wl_red (aworklist_cons_work Γ (work_sub A (typ_var_f X)))
  | a_wl_red__sub_etvarmono2 : ∀ (Γ Γ1 Γ2:aworklist) (X:typvar) (B:typ), binds ( X ) abind_etvar_empty ( ( awl_to_aenv Γ ) ) →
      a_mono_typ ( awl_to_aenv Γ ) B →
      X ∉ ftvar_in_typ B →
      (aworklist_subst Γ X B Γ1 Γ2) →
      a_wl_red (awl_app (subst_typ_in_aworklist B X Γ2) Γ1 ) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_var_f X) B))
  | a_wl_red__sub_intersection1 : ∀ (Γ:aworklist) (A1 B1 B2:typ), a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub A1 B2)) →
      a_wl_red (aworklist_cons_work Γ (work_sub A1 (typ_intersection B1 B2)))
  | a_wl_red__sub_intersection2 : ∀ (Γ:aworklist) (B1 B2 A1:typ), a_wl_red (aworklist_cons_work Γ (work_sub B1 A1)) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1))
  | a_wl_red__sub_intersection3 : ∀ (Γ:aworklist) (B1 B2 A1:typ), a_wl_red (aworklist_cons_work Γ (work_sub B2 A1)) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1))
  | a_wl_red__sub_union1 : ∀ (Γ:aworklist) (B1 A1 A2:typ), a_wl_red (aworklist_cons_work Γ (work_sub B1 A1)) →
      a_wl_red (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2)))
  | a_wl_red__sub_union2 : ∀ (Γ:aworklist) (B1 A1 A2:typ), a_wl_red (aworklist_cons_work Γ (work_sub B1 A2)) →
      a_wl_red (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2)))
  | a_wl_red__sub_union3 : ∀ (Γ:aworklist) (B1 B2 A1:typ), a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A1)) (work_sub B2 A1)) →
      a_wl_red (aworklist_cons_work Γ (work_sub (typ_union B1 B2) A1))
  | a_wl_red__chk_sub : ∀ (Γ:aworklist) (e:exp) (A1:typ), a_wl_red (aworklist_cons_work Γ (work_infer e (conts_sub A1))) →
      a_wl_red (aworklist_cons_work Γ (work_check e A1))
  | a_wl_red__chk_absarrow : ∀ (L:vars) (Γ:aworklist) (e:exp) (A1 A2:typ), ( ∀ x , x ∉ L →
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1)) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) A2)) ) →
      a_wl_red (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2)))
  | a_wl_red__chk_absetvar : ∀ (L:vars) (Γ:aworklist) (e:exp) (X:typvar), binds ( X ) abind_etvar_empty ( ( awl_to_aenv Γ ) ) →
      ( ∀ x, x ∉ L →
      ∀ X1, X1 ∉ (L ++ ([x])) →
      ∀ X2, X2 ∉ (L ++ [x] ++ [X1]) →
      ∀ Γ1 Γ2, (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) (typ_var_f X2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2) →
      a_wl_red ( (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1 ) ) ) →
      a_wl_red (aworklist_cons_work Γ (work_check (exp_abs e) (typ_var_f X)))
  | a_wl_red__chk_abstop : ∀ (L:vars) (Γ:aworklist) (e:exp), ( ∀ x , x ∉ L →
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot)) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) typ_top)) ) →
      a_wl_red (aworklist_cons_work Γ (work_check (exp_abs e) typ_top))
  | a_wl_red__chk_inter : ∀ (Γ:aworklist) (e:exp) (A1 A2:typ), a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2)) →
      a_wl_red (aworklist_cons_work Γ (work_check e (typ_intersection A1 A2)))
  | a_wl_red__chk_union1 : ∀ (Γ:aworklist) (e:exp) (A1 A2:typ), a_wl_red (aworklist_cons_work Γ (work_check e A1)) →
      a_wl_red (aworklist_cons_work Γ (work_check e (typ_union A1 A2)))
  | a_wl_red__chk_union2 : ∀ (Γ:aworklist) (e:exp) (A1 A2:typ), a_wl_red (aworklist_cons_work Γ (work_check e A2)) →
      a_wl_red (aworklist_cons_work Γ (work_check e (typ_union A1 A2)))
  | a_wl_red__inf_var : ∀ (Γ:aworklist) (x:expvar) (cs:conts) (A:typ), binds ( x ) ( (abind_var_typ A) ) ( ( awl_to_aenv Γ ) ) →
      a_wl_red (aworklist_cons_work Γ (work_applys cs A)) →
      a_wl_red (aworklist_cons_work Γ (work_infer (exp_var_f x) cs))
  | a_wl_red__inf_anno : ∀ (Γ:aworklist) (e:exp) (A:typ) (cs:conts), a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs A)) (work_check e A)) →
      a_wl_red (aworklist_cons_work Γ (work_infer ( (exp_anno e A) ) cs))
  | a_wl_red__inf_tabs : ∀ (L:vars) (Γ:aworklist) (e:exp) (A:typ) (cs:conts), ( ∀ X , X ∉ L →
      a_wl_red (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs ( (typ_all A) ) )) X abind_tvar_empty) (work_check ( open_exp_wrt_typ e (typ_var_f X) ) ( open_typ_wrt_typ A (typ_var_f X) ) )) ) →
      a_wl_red (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs))
  | a_wl_red__inf_abs_mono : ∀ (L:vars) (Γ:aworklist) (e:exp) (cs:conts), (∀ x, x ∉ L →
      ∀ X1, X1 ∉ (L ++ [x]) →
      ∀ X2, X2 ∉ (L ++ [x] ++ [X1]) →
      a_wl_red (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)) ) (work_check ( open_exp_wrt_exp e (exp_var_f x) ) (typ_var_f X2))) ) →
      a_wl_red (aworklist_cons_work Γ (work_infer (exp_abs e) cs))
  | a_wl_red__inf_unit : ∀ (Γ:aworklist) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_applys cs typ_unit)) →
      a_wl_red (aworklist_cons_work Γ (work_infer exp_unit cs))
  | a_wl_red__inf_app : ∀ (Γ:aworklist) (e1 e2:exp) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_infer e1 ( (conts_infabs ( (contd_infapp e2 cs) ) ) ) )) →
      a_wl_red (aworklist_cons_work Γ (work_infer ( (exp_app e1 e2) ) cs))
  | a_wl_red__infapp : ∀ (Γ:aworklist) (A B:typ) (e:exp) (cs:conts), a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B) ) (work_check e A)) →
      a_wl_red (aworklist_cons_work Γ (work_infapp A B e cs))
  | a_wl_red__infabs_arr : ∀ (Γ:aworklist) (A B:typ) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_applyd cd A B)) →
      a_wl_red (aworklist_cons_work Γ (work_infabs (typ_arrow A B) cd))
  | a_wl_red__infabs_bot : ∀ (Γ:aworklist) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_infabs (typ_arrow typ_top typ_bot) cd)) →
      a_wl_red (aworklist_cons_work Γ (work_infabs typ_bot cd))
  | a_wl_red__infabs_all : ∀ (L:vars) (Γ:aworklist) (A:typ) (cd:contd), (∀ X, X ∉ L →
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)) ) →
      a_wl_red (aworklist_cons_work Γ (work_infabs (typ_all A) cd))
  | a_wl_red__infabs_inter1 : ∀ (Γ:aworklist) (A1 A2:typ) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_infabs A1 cd)) →
      a_wl_red (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd))
  | a_wl_red__infabs_inter2 : ∀ (Γ:aworklist) (A1 A2:typ) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_infabs A2 cd)) →
      a_wl_red (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd))
  | a_wl_red__infabs_union : ∀ (Γ:aworklist) (A1 A2:typ) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_infabs A1 ( (contd_infabsunion A2 cd) ) )) →
      a_wl_red (aworklist_cons_work Γ (work_infabs (typ_union A1 A2) cd))
  | a_wl_red__infabsunion : ∀ (Γ:aworklist) (B1 C1 A2:typ) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_infabs A2 ( (contd_unioninfabs B1 C1 cd) ) )) →
      a_wl_red (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd))
  | a_wl_red__unioninfabs : ∀ (Γ:aworklist) (B2 C2 B1 C1:typ) (cd:contd), a_wl_red (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) ( (typ_union C1 C2) ) )) →
      a_wl_red (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd))
  | a_wl_red__infabs_etvar : ∀ (L:vars) (Γ:aworklist) (X:typvar) (cd:contd), binds ( X ) abind_etvar_empty ( ( awl_to_aenv Γ ) ) →
      (∀ X1, X1 ∉ L →
      ∀ X2, X2 ∉ (L ++ [X1]) →
      ∀ Γ1 Γ2, (aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2) →
      a_wl_red ( (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1 ) ) ) →
      a_wl_red (aworklist_cons_work Γ (work_infabs (typ_var_f X) cd))
  | a_wl_red__inf_tapp : ∀ (Γ:aworklist) (e:exp) (B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs))) →
      a_wl_red (aworklist_cons_work Γ (work_infer (exp_tapp e B) cs))
  | a_wl_red__inftapp_all : ∀ (Γ:aworklist) (A B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B ) )) →
      a_wl_red (aworklist_cons_work Γ (work_inftapp (typ_all A) B cs))
  | a_wl_red__inftapp_bot : ∀ (Γ:aworklist) (B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_applys cs typ_bot)) →
      a_wl_red (aworklist_cons_work Γ (work_inftapp typ_bot B cs))
  | a_wl_red__inftapp_inter1 : ∀ (Γ:aworklist) (A1 A2 B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_inftapp A1 B cs)) →
      a_wl_red (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs))
  | a_wl_red__inftapp_inter2 : ∀ (Γ:aworklist) (A1 A2 B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_inftapp A2 B cs)) →
      a_wl_red (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs))
  | a_wl_red__inftapp_union : ∀ (Γ:aworklist) (A1 A2 B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_inftapp A1 B ( (conts_inftappunion A2 B cs) ) )) →
      a_wl_red (aworklist_cons_work Γ (work_inftapp (typ_union A1 A2) B cs))
  | a_wl_red__inftappunion : ∀ (Γ:aworklist) (C1 A2 B:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_inftapp A2 B ( (conts_unioninftapp C1 cs) ) )) →
      a_wl_red (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs))
  | a_wl_red__unioninftapp : ∀ (Γ:aworklist) (C2 C1:typ) (cs:conts), a_wl_red (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2))) →
      a_wl_red (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs))
  | a_wl_red__applys : ∀ (Γ:aworklist) (w:work) (A:typ) (cs:conts), apply_conts cs A w →
      a_wl_red (aworklist_cons_work Γ w) →
      a_wl_red (aworklist_cons_work Γ (work_applys cs A))
  | a_wl_red__applyd : ∀ (Γ:aworklist) (w:work) (A B:typ) (cd:contd), apply_contd cd A B w →
      a_wl_red (aworklist_cons_work Γ w) →
      a_wl_red (aworklist_cons_work Γ (work_applyd cd A B))
open a_wl_red

end HigherRank
