Require Import Bool.

Require Import Metalib.Metatheory.

Require Import List.

Definition typvar : Set := var.

Definition expvar : Set := var.

Inductive typ : Set :=
 | typ_unit : typ
 | typ_top : typ
 | typ_bot : typ
 | typ_var_b (_:nat)
 | typ_var_f (X:typvar)
 | typ_arrow (A1:typ) (A2:typ)
 | typ_all (A:typ)
 | typ_union (A1:typ) (A2:typ)
 | typ_intersection (A1:typ) (A2:typ).

Inductive exp : Set :=
 | exp_unit : exp
 | exp_var_b (_:nat)
 | exp_var_f (x:expvar)
 | exp_abs (e:exp)
 | exp_app (e1:exp) (e2:exp)
 | exp_tabs (e:exp)
 | exp_tapp (e:exp) (A:typ)
 | exp_anno (e:exp) (A:typ).

Inductive conts : Set :=
 | conts_infabs (cd:contd)
 | conts_inftapp (A:typ) (cs:conts)
 | conts_inftappunion (A1:typ) (A2:typ) (cs:conts)
 | conts_unioninftapp (A2:typ) (cs:conts)
 | conts_sub (A:typ)
with contd : Set :=
 | contd_infabsunion (A:typ) (cd:contd)
 | contd_infapp (e:exp) (cs:conts)
 | contd_unioninfabs (A:typ) (B:typ) (cd:contd).

Inductive dbind : Set :=
 | dbind_tvar_empty : dbind
 | dbind_stvar_empty : dbind
 | dbind_typ (A:typ).

Inductive abind : Set :=
 | abind_tvar_empty : abind
 | abind_stvar_empty : abind
 | abind_etvar_empty : abind
 | abind_var_typ (A:typ).

Inductive work : Set :=
 | work_infer (e:exp) (cs:conts)
 | work_check (e:exp) (A:typ)
 | work_infabs (A:typ) (cd:contd)
 | work_infabsunion (A1:typ) (B1:typ) (A2:typ) (cd:contd)
 | work_infapp (A:typ) (B:typ) (e:exp) (cs:conts)
 | work_inftapp (A1:typ) (A2:typ) (cs:conts)
 | work_sub (A1:typ) (A2:typ)
 | work_inftappunion (A1:typ) (A2:typ) (B:typ) (cs:conts)
 | work_unioninftapp (A1:typ) (A2:typ) (cs:conts)
 | work_unioninfabs (A1:typ) (B1:typ) (A2:typ) (B2:typ) (cd:contd)
 | work_applys (cs:conts) (A:typ)
 | work_applyd (cd:contd) (A:typ) (B:typ).

Definition denv : Set := list (atom*dbind).

Definition aenv : Set := list (atom*abind).

Inductive aworklist : Set :=
 | aworklist_empty : aworklist
 | aworklist_cons_var (Γ:aworklist) (X:typvar) (ab:abind)
 | aworklist_cons_work (Γ:aworklist) (w:work).

Fixpoint open_typ_wrt_typ_rec (k:nat) (A_5:typ) (A__6:typ) {struct A__6}: typ :=
  match A__6 with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | (typ_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => typ_var_b nat
        | inleft (right _) => A_5
        | inright _ => typ_var_b (nat - 1)
      end
  | (typ_var_f X) => typ_var_f X
  | (typ_arrow A1 A2) => typ_arrow (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
  | (typ_all A) => typ_all (open_typ_wrt_typ_rec (S k) A_5 A)
  | (typ_union A1 A2) => typ_union (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
  | (typ_intersection A1 A2) => typ_intersection (open_typ_wrt_typ_rec k A_5 A1) (open_typ_wrt_typ_rec k A_5 A2)
end.

Fixpoint open_exp_wrt_exp_rec (k:nat) (e_5:exp) (e__6:exp) {struct e__6}: exp :=
  match e__6 with
  | exp_unit => exp_unit
  | (exp_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => exp_var_b nat
        | inleft (right _) => e_5
        | inright _ => exp_var_b (nat - 1)
      end
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_exp_rec (S k) e_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_exp_rec k e_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_exp_rec k e_5 e) A
  | (exp_anno e A) => exp_anno (open_exp_wrt_exp_rec k e_5 e) A
end.

Fixpoint open_exp_wrt_typ_rec (k:nat) (A_5:typ) (e_5:exp) {struct e_5}: exp :=
  match e_5 with
  | exp_unit => exp_unit
  | (exp_var_b nat) => exp_var_b nat
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_typ_rec k A_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_typ_rec k A_5 e1) (open_exp_wrt_typ_rec k A_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_typ_rec (S k) A_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A)
  | (exp_anno e A) => exp_anno (open_exp_wrt_typ_rec k A_5 e) (open_typ_wrt_typ_rec k A_5 A)
end.

Definition open_typ_wrt_typ A_5 A__6 := open_typ_wrt_typ_rec 0 A__6 A_5.

Definition open_exp_wrt_exp e_5 e__6 := open_exp_wrt_exp_rec 0 e__6 e_5.

Definition open_exp_wrt_typ A_5 e_5 := open_exp_wrt_typ_rec 0 e_5 A_5.

Inductive lc_typ : typ -> Prop :=
 | lc_typ_unit :
     (lc_typ typ_unit)
 | lc_typ_top :
     (lc_typ typ_top)
 | lc_typ_bot :
     (lc_typ typ_bot)
 | lc_typ_var_f : forall (X:typvar),
     (lc_typ (typ_var_f X))
 | lc_typ_arrow : forall (A1 A2:typ),
     (lc_typ A1) ->
     (lc_typ A2) ->
     (lc_typ (typ_arrow A1 A2))
 | lc_typ_all : forall (A:typ),
      ( forall X , lc_typ  ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
     (lc_typ (typ_all A))
 | lc_typ_union : forall (A1 A2:typ),
     (lc_typ A1) ->
     (lc_typ A2) ->
     (lc_typ (typ_union A1 A2))
 | lc_typ_intersection : forall (A1 A2:typ),
     (lc_typ A1) ->
     (lc_typ A2) ->
     (lc_typ (typ_intersection A1 A2)).

Fixpoint ftvar_in_typ (A_5:typ) : vars :=
  match A_5 with
  | typ_unit => {}
  | typ_top => {}
  | typ_bot => {}
  | (typ_var_b nat) => {}
  | (typ_var_f X) => {{X}}
  | (typ_arrow A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
  | (typ_all A) => (ftvar_in_typ A)
  | (typ_union A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
  | (typ_intersection A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
end.

Fixpoint subst_typ_in_typ (A_5:typ) (X5:typvar) (A__6:typ) {struct A__6} : typ :=
  match A__6 with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | (typ_var_b nat) => typ_var_b nat
  | (typ_var_f X) => (if eq_var X X5 then A_5 else (typ_var_f X))
  | (typ_arrow A1 A2) => typ_arrow (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (typ_all A) => typ_all (subst_typ_in_typ A_5 X5 A)
  | (typ_union A1 A2) => typ_union (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (typ_intersection A1 A2) => typ_intersection (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
end.

Fixpoint subst_typ_in_exp (A_5:typ) (X5:typvar) (e_5:exp) {struct e_5} : exp :=
  match e_5 with
  | exp_unit => exp_unit
  | (exp_var_b nat) => exp_var_b nat
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (subst_typ_in_exp A_5 X5 e)
  | (exp_app e1 e2) => exp_app (subst_typ_in_exp A_5 X5 e1) (subst_typ_in_exp A_5 X5 e2)
  | (exp_tabs e) => exp_tabs (subst_typ_in_exp A_5 X5 e)
  | (exp_tapp e A) => exp_tapp (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
  | (exp_anno e A) => exp_anno (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
end.

Fixpoint subst_typ_in_contd (A5:typ) (X5:typvar) (cd5:contd) {struct cd5} : contd :=
  match cd5 with
  | (contd_infabsunion A cd) => contd_infabsunion (subst_typ_in_typ A5 X5 A) (subst_typ_in_contd A5 X5 cd)
  | (contd_infapp e cs) => contd_infapp (subst_typ_in_exp A5 X5 e) (subst_typ_in_conts A5 X5 cs)
  | (contd_unioninfabs A B cd) => contd_unioninfabs (subst_typ_in_typ A5 X5 A) (subst_typ_in_typ A5 X5 B) (subst_typ_in_contd A5 X5 cd)
end
with subst_typ_in_conts (A_5:typ) (X5:typvar) (cs5:conts) {struct cs5} : conts :=
  match cs5 with
  | (conts_infabs cd) => conts_infabs (subst_typ_in_contd A_5 X5 cd)
  | (conts_inftapp A cs) => conts_inftapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_conts A_5 X5 cs)
  | (conts_inftappunion A1 A2 cs) => conts_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (conts_unioninftapp A2 cs) => conts_unioninftapp (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (conts_sub A) => conts_sub (subst_typ_in_typ A_5 X5 A)
end.

Definition subst_typ_in_work (A_5:typ) (X5:typvar) (w5:work) : work :=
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
end.

Definition subst_typ_in_abind (A5:typ) (X5:typvar) (ab5:abind) : abind :=
  match ab5 with
  | abind_tvar_empty => abind_tvar_empty
  | abind_stvar_empty => abind_stvar_empty
  | abind_etvar_empty => abind_etvar_empty
  | (abind_var_typ A) => abind_var_typ (subst_typ_in_typ A5 X5 A)
end.

Fixpoint subst_typ_in_aworklist (A5:typ) (X5:typvar) (Γ_5:aworklist) {struct Γ_5} : aworklist :=
  match Γ_5 with
  | aworklist_empty => aworklist_empty
  | (aworklist_cons_var Γ X ab) => aworklist_cons_var (subst_typ_in_aworklist A5 X5 Γ) X (subst_typ_in_abind A5 X5 ab)
  | (aworklist_cons_work Γ w) => aworklist_cons_work (subst_typ_in_aworklist A5 X5 Γ) (subst_typ_in_work A5 X5 w)
end.

Fixpoint awl_to_aenv (Γ : aworklist) : aenv :=
  match Γ with
  | aworklist_empty => nil
  | aworklist_cons_work Γ' _ => awl_to_aenv Γ'
  | aworklist_cons_var Γ' x b => x ~ b ++ awl_to_aenv Γ'
  end.

Inductive s_in : typvar -> typ -> Prop :=
 | s_in__var : forall (X:typvar),
     s_in X (typ_var_f X)
 | s_in__arrow1 : forall (X:typvar) (A1 A2:typ),
     lc_typ A2 ->
     s_in X A1 ->
     s_in X (typ_arrow A1 A2)
 | s_in__arrow2 : forall (X:typvar) (A1 A2:typ),
     lc_typ A1 ->
     s_in X A2 ->
     s_in X (typ_arrow A1 A2)
 | s_in__all : forall (L:vars) (X:typvar) (A:typ),
      ( forall Y , Y \notin  L  -> s_in X  ( open_typ_wrt_typ A (typ_var_f Y) )  )  ->
     s_in X (typ_all A)
 | s_in__union : forall (X:typvar) (A1 A2:typ),
     s_in X A1 ->
     s_in X A2 ->
     s_in X (typ_union A1 A2)
 | s_in__intersection : forall (X:typvar) (A1 A2:typ),
     s_in X A1 ->
     s_in X A2 ->
     s_in X (typ_intersection A1 A2).

Inductive d_wneq_all : denv -> typ -> Prop :=
 | d_wneq_all__unit : forall (Ψ:denv),
     d_wneq_all Ψ typ_unit
 | d_wneq_all__top : forall (Ψ:denv),
     d_wneq_all Ψ typ_top
 | d_wneq_all__tvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_tvar_empty ) ( Ψ )  ->
     d_wneq_all Ψ (typ_var_f X)
 | d_wneq_all__arrow : forall (Ψ:denv) (A1 A2:typ),
     lc_typ A1 ->
     lc_typ A2 ->
     d_wneq_all Ψ (typ_arrow A1 A2)
 | d_wneq_all__union1 : forall (Ψ:denv) (A1 A2:typ),
     lc_typ A2 ->
     d_wneq_all Ψ A1 ->
     d_wneq_all Ψ (typ_union A1 A2)
 | d_wneq_all__union2 : forall (Ψ:denv) (A1 A2:typ),
     lc_typ A1 ->
     d_wneq_all Ψ A2 ->
     d_wneq_all Ψ (typ_union A1 A2)
 | d_wneq_all__intersection2 : forall (Ψ:denv) (A1 A2:typ),
     d_wneq_all Ψ A1 ->
     d_wneq_all Ψ A2 ->
     d_wneq_all Ψ (typ_intersection A1 A2).

Inductive d_wf_typ : denv -> typ -> Prop :=
 | d_wf_typ__unit : forall (Ψ:denv),
     d_wf_typ Ψ typ_unit
 | d_wf_typ__bot : forall (Ψ:denv),
     d_wf_typ Ψ typ_bot
 | d_wf_typ__top : forall (Ψ:denv),
     d_wf_typ Ψ typ_top
 | d_wf_typ__tvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_tvar_empty ) ( Ψ )  ->
     d_wf_typ Ψ (typ_var_f X)
 | d_wf_typ__stvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_stvar_empty ) ( Ψ )  ->
     d_wf_typ Ψ (typ_var_f X)
 | d_wf_typ__arrow : forall (Ψ:denv) (A1 A2:typ),
     d_wf_typ Ψ A1 ->
     d_wf_typ Ψ A2 ->
     d_wf_typ Ψ (typ_arrow A1 A2)
 | d_wf_typ__all : forall (L:vars) (Ψ:denv) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> d_wf_typ  ( X ~ dbind_tvar_empty  ++  Ψ )   ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
     d_wf_typ Ψ (typ_all A)
 | d_wf_typ__union : forall (Ψ:denv) (A1 A2:typ),
     d_wf_typ Ψ A1 ->
     d_wf_typ Ψ A2 ->
     d_wf_typ Ψ (typ_union A1 A2)
 | d_wf_typ__intersection : forall (Ψ:denv) (A1 A2:typ),
     d_wf_typ Ψ A1 ->
     d_wf_typ Ψ A2 ->
     d_wf_typ Ψ (typ_intersection A1 A2).

Inductive d_wf_exp : denv -> exp -> Prop :=
 | d_wf_exp__unit : forall (Ψ:denv),
     d_wf_exp Ψ exp_unit
 | d_wf_exp__var : forall (Ψ:denv) (x:expvar) (A:typ),
      binds ( x )  ( (dbind_typ A) ) ( Ψ )  ->
     d_wf_exp Ψ (exp_var_f x)
 | d_wf_exp__abs : forall (L:vars) (Ψ:denv) (e:exp) (T:typ),
     d_wf_typ Ψ T ->
      ( forall x , x \notin  L  -> d_wf_exp  ( x ~ (dbind_typ T)  ++  Ψ )   ( open_exp_wrt_exp e (exp_var_f x) )  )  ->
     d_wf_exp Ψ (exp_abs e)
 | d_wf_exp__app : forall (Ψ:denv) (e1 e2:exp),
     d_wf_exp Ψ e1 ->
     d_wf_exp Ψ e2 ->
     d_wf_exp Ψ (exp_app e1 e2)
 | d_wf_exp__tabs : forall (L:vars) (Ψ:denv) (e:exp) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> d_wf_exp  ( X ~ dbind_tvar_empty  ++  Ψ )  (exp_anno  ( open_exp_wrt_typ e (typ_var_f X) )   ( open_typ_wrt_typ A (typ_var_f X) ) ) )  ->
     d_wf_exp Ψ (exp_tabs  ( (exp_anno e A) ) )
 | d_wf_exp__tapp : forall (Ψ:denv) (e:exp) (A:typ),
     d_wf_typ Ψ A ->
     d_wf_exp Ψ e ->
     d_wf_exp Ψ (exp_tapp e A)
 | d_wf_exp__anno : forall (Ψ:denv) (e:exp) (A:typ),
     d_wf_typ Ψ A ->
     d_wf_exp Ψ e ->
     d_wf_exp Ψ (exp_anno e A).

Inductive d_wf_tenv : denv -> Prop :=
 | d_wf_tenv__empty :
     d_wf_tenv  nil
 | d_wf_tenv__tvar : forall (Ψ:denv) (X:typvar),
     d_wf_tenv Ψ ->
      ( X   `notin` dom ( Ψ ))  ->
     d_wf_tenv  ( X ~ dbind_tvar_empty  ++  Ψ )
 | d_wf_tenv__typ : forall (Ψ:denv) (x:expvar) (A:typ),
     d_wf_tenv Ψ ->
     d_wf_typ Ψ A ->
      ( x   `notin` dom ( Ψ ))  ->
     d_wf_tenv  ( x ~ (dbind_typ A)  ++  Ψ ) .

Inductive d_wf_env : denv -> Prop :=
 | d_wf_env__empty : forall (Ψ:denv),
     d_wf_tenv Ψ ->
     d_wf_env Ψ
 | d_wf_env__stvar : forall (Ψ:denv) (X:typvar),
     d_wf_env Ψ ->
      ( X   `notin` dom ( Ψ ))  ->
     d_wf_env  ( X ~ dbind_stvar_empty  ++  Ψ ) .

Inductive d_mono_typ : denv -> typ -> Prop :=
 | d_mono_typ__unit : forall (Ψ:denv),
     d_mono_typ Ψ typ_unit
 | d_mono_typ__tvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_tvar_empty ) ( Ψ )  ->
     d_mono_typ Ψ (typ_var_f X)
 | d_mono_typ__arrow : forall (Ψ:denv) (A1 A2:typ),
     d_mono_typ Ψ A1 ->
     d_mono_typ Ψ A2 ->
     d_mono_typ Ψ (typ_arrow A1 A2).

Inductive a_wneq_all : aenv -> typ -> Prop :=
 | a_wneq_all__unit : forall (Σ:aenv),
     a_wneq_all Σ typ_unit
 | a_wneq_all__top : forall (Σ:aenv),
     a_wneq_all Σ typ_top
 | a_wneq_all__tvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_tvar_empty ) ( Σ )  ->
     a_wneq_all Σ (typ_var_f X)
 | a_wneq_all__etvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_etvar_empty ) ( Σ )  ->
     a_wneq_all Σ (typ_var_f X)
 | a_wneq_all__arrow : forall (Σ:aenv) (A1 A2:typ),
     lc_typ A1 ->
     lc_typ A2 ->
     a_wneq_all Σ (typ_arrow A1 A2)
 | a_wneq_all__union1 : forall (Σ:aenv) (A1 A2:typ),
     lc_typ A2 ->
     a_wneq_all Σ A1 ->
     a_wneq_all Σ (typ_union A1 A2)
 | a_wneq_all__union2 : forall (Σ:aenv) (A1 A2:typ),
     lc_typ A1 ->
     a_wneq_all Σ A2 ->
     a_wneq_all Σ (typ_union A1 A2)
 | a_wneq_all__intersection2 : forall (Σ:aenv) (A1 A2:typ),
     a_wneq_all Σ A1 ->
     a_wneq_all Σ A2 ->
     a_wneq_all Σ (typ_intersection A1 A2).

Inductive a_wf_typ : aenv -> typ -> Prop :=
 | a_wf_typ__unit : forall (Σ:aenv),
     a_wf_typ Σ typ_unit
 | a_wf_typ__bot : forall (Σ:aenv),
     a_wf_typ Σ typ_bot
 | a_wf_typ__top : forall (Σ:aenv),
     a_wf_typ Σ typ_top
 | a_wf_typ__tvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_tvar_empty ) ( Σ )  ->
     a_wf_typ Σ (typ_var_f X)
 | a_wf_typ__stvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_stvar_empty ) ( Σ )  ->
     a_wf_typ Σ (typ_var_f X)
 | a_wf_typ__etvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_etvar_empty ) ( Σ )  ->
     a_wf_typ Σ (typ_var_f X)
 | a_wf_typ__arrow : forall (Σ:aenv) (A1 A2:typ),
     a_wf_typ Σ A1 ->
     a_wf_typ Σ A2 ->
     a_wf_typ Σ (typ_arrow A1 A2)
 | a_wf_typ__all : forall (L:vars) (Σ:aenv) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> a_wf_typ  ( X ~ abind_tvar_empty  ++  Σ )   ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
     a_wf_typ Σ (typ_all A)
 | a_wf_typ__union : forall (Σ:aenv) (A1 A2:typ),
     a_wf_typ Σ A1 ->
     a_wf_typ Σ A2 ->
     a_wf_typ Σ (typ_union A1 A2)
 | a_wf_typ__intersection : forall (Σ:aenv) (A1 A2:typ),
     a_wf_typ Σ A1 ->
     a_wf_typ Σ A2 ->
     a_wf_typ Σ (typ_intersection A1 A2).

Inductive a_mono_typ : aenv -> typ -> Prop :=
 | a_mono_typ__unit : forall (Σ:aenv),
     a_mono_typ Σ typ_unit
 | a_mono_typ__tvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_tvar_empty ) ( Σ )  ->
     a_mono_typ Σ (typ_var_f X)
 | a_mono_typ__etvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_etvar_empty ) ( Σ )  ->
     a_mono_typ Σ (typ_var_f X)
 | a_mono_typ__arrow : forall (Σ:aenv) (A1 A2:typ),
     a_mono_typ Σ A1 ->
     a_mono_typ Σ A2 ->
     a_mono_typ Σ (typ_arrow A1 A2).

Inductive a_wf_exp : aenv -> exp -> Prop :=
 | a_wf_exp__unit : forall (Σ:aenv),
     a_wf_exp Σ exp_unit
 | a_wf_exp__var : forall (Σ:aenv) (x:expvar) (A:typ),
      binds ( x )  ( (abind_var_typ A) ) ( Σ )  ->
     a_wf_exp Σ (exp_var_f x)
 | a_wf_exp__abs : forall (L:vars) (Σ:aenv) (e:exp) (T:typ),
     a_wf_typ Σ T ->
      ( forall x , x \notin  L  -> a_wf_exp  ( x ~ (abind_var_typ T)  ++  Σ )   ( open_exp_wrt_exp e (exp_var_f x) )  )  ->
     a_wf_exp Σ (exp_abs e)
 | a_wf_exp__app : forall (Σ:aenv) (e1 e2:exp),
     a_wf_exp Σ e1 ->
     a_wf_exp Σ e2 ->
     a_wf_exp Σ (exp_app e1 e2)
 | a_wf_exp__tabs : forall (L:vars) (Σ:aenv) (e:exp) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> a_wf_exp  ( X ~ abind_tvar_empty  ++  Σ )  (exp_anno  ( open_exp_wrt_typ e (typ_var_f X) )   ( open_typ_wrt_typ A (typ_var_f X) ) ) )  ->
     a_wf_exp Σ (exp_tabs  ( (exp_anno e A) ) )
 | a_wf_exp__tapp : forall (Σ:aenv) (e:exp) (A:typ),
     a_wf_typ Σ A ->
     a_wf_exp Σ e ->
     a_wf_exp Σ (exp_tapp e A)
 | a_wf_exp__anno : forall (Σ:aenv) (e:exp) (A:typ),
     a_wf_typ Σ A ->
     a_wf_exp Σ e ->
     a_wf_exp Σ (exp_anno e A).
