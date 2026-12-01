namespace NullBlame
abbrev Atom := Nat
abbrev vars := List Atom
def uniq (g : List (Atom × α)) := (g.map Prod.fst).Nodup
abbrev blame_label := Atom

inductive modality where
 | mod_unsafe
 | mod_safe
 | mod_non_nullable
open modality

inductive label where
 | label_name (l : blame_label)
 | label_not_label (l : blame_label)
open label

inductive typ where
 | typ_null
 | typ_mod_arrow (M : modality) (T : typ) (U : typ)
open typ

inductive trm where
 | t_var_b (_ : Nat)
 | t_var_f (x : Atom)
 | t_null
 | t_abs (T : typ) (t : trm)
 | t_app (s : trm) (t : trm)
 | t_app_safe (f : trm) (s : trm) (t : trm)
 | t_cast (s : trm) (V : typ) (p : label) (T : typ)
open trm

inductive res where
 | r_term (t : trm)
 | r_blame (p : label)
open res

abbrev ctx := List (Atom × typ)

def is_val_of_trm : trm → Bool
 | (t_var_b index) => false
 | (t_var_f x) => false
 | t_null => (true)
 | (t_abs T t) => (true)
 | (t_app s t) => false
 | (t_app_safe f s t) => false
 | (t_cast s V p T) => ((is_val_of_trm s))

def open_trm_wrt_trm_rec (k : Nat) (t_5 : trm) : trm → trm
 | (t_var_b index) =>
 if index < k then t_var_b index else if index = k then t_5 else t_var_b (index-1)
 | (t_var_f x) => t_var_f x
 | t_null => t_null
 | (t_abs T t) => t_abs T (open_trm_wrt_trm_rec (k+1) t_5 t)
 | (t_app s t) => t_app (open_trm_wrt_trm_rec k t_5 s) (open_trm_wrt_trm_rec k t_5 t)
 | (t_app_safe f s t) => t_app_safe (open_trm_wrt_trm_rec k t_5 f) (open_trm_wrt_trm_rec k t_5 s) (open_trm_wrt_trm_rec k t_5 t)
 | (t_cast s V p T) => t_cast (open_trm_wrt_trm_rec k t_5 s) V p T

def open_trm_wrt_trm t_5 t__6 := open_trm_wrt_trm_rec 0 t__6 t_5

inductive lc_trm : trm → Prop where
 | lc_t_var_f : ∀ (x : Atom),
 (lc_trm (t_var_f x))
 | lc_t_null :
 (lc_trm t_null)
 | lc_t_abs : ∀ (T : typ) (t : trm),
 ( ∀ x , lc_trm ( open_trm_wrt_trm t (t_var_f x) ) ) →
 (lc_trm (t_abs T t))
 | lc_t_app : ∀ (s t : trm),
 (lc_trm s) →
 (lc_trm t) →
 (lc_trm (t_app s t))
 | lc_t_app_safe : ∀ (f s t : trm),
 (lc_trm f) →
 (lc_trm s) →
 (lc_trm t) →
 (lc_trm (t_app_safe f s t))
 | lc_t_cast : ∀ (s : trm) (V : typ) (p : label) (T : typ),
 (lc_trm s) →
 (lc_trm (t_cast s V p T))

inductive compat : typ → typ → Prop where
 | compat_null_refl :
 compat typ_null typ_null
 | compat_null : ∀ (M : modality) (T1 T2 : typ),
 M ≠ mod_non_nullable →
 compat typ_null (typ_mod_arrow M T1 T2)
 | compat_arrow : ∀ (M1 : modality) (V T : typ) (M2 : modality) (V' T' : typ),
 compat V' V →
 compat T T' →
 compat (typ_mod_arrow M1 V T) (typ_mod_arrow M2 V' T')

inductive typing : ctx → trm → typ → Prop where
 | typing_var : ∀ (G : ctx) (x : Atom) (T : typ),
 uniq G →
 (x,T) ∈ G →
 typing G (t_var_f x) T
 | typing_null : ∀ (G : ctx),
 uniq G →
 typing G t_null typ_null
 | typing_abs : ∀ (L : vars) (G : ctx) (V : typ) (s : trm) (T : typ),
 ( ∀ x , x ∉ L → typing ((x,V) :: G) ( open_trm_wrt_trm s (t_var_f x) ) T ) →
 typing G (t_abs V s) (typ_mod_arrow mod_non_nullable V T)
 | typing_app : ∀ (G : ctx) (s t : trm) (T : typ) (M : modality) (V : typ),
 typing G s (typ_mod_arrow M V T) →
 M ≠ mod_safe →
 typing G t V →
 typing G (t_app s t) T
 | typing_safe_app : ∀ (G : ctx) (f s t : trm) (T : typ) (M : modality) (V : typ),
 typing G f (typ_mod_arrow M V T) →
 M ≠ mod_non_nullable →
 typing G s V →
 typing G t T →
 typing G (t_app_safe f s t) T
 | typing_cast : ∀ (G : ctx) (s : trm) (V : typ) (p : label) (T : typ),
 typing G s V →
 compat V T →
 typing G ( (t_cast s V p T) ) T

inductive isnull : trm → Prop where
 | isnull_null :
 isnull t_null
 | isnull_cast : ∀ (v : trm) (V : typ) (p : label) (T : typ),
 isnull v →
 isnull ( (t_cast v V p T) )

inductive isabs : trm → Prop where
 | isabs_abs : ∀ (T : typ) (t : trm),
 lc_trm (t_abs T t) →
 isabs (t_abs T t)
 | isabs_cast : ∀ (v : trm) (V : typ) (p : label) (T : typ),
 isabs v →
 isabs ( (t_cast v V p T) )

inductive neglabel : label → label → Prop where
 | nl_l : ∀ (l : blame_label),
 neglabel (label_name l) (label_not_label l)
 | nl_nl : ∀ (l : blame_label),
 neglabel (label_not_label l) (label_name l)

inductive norm : trm → trm → Prop where
 | norm_abs : ∀ (T : typ) (s : trm),
 lc_trm (t_abs T s) →
 norm (t_abs T s) (t_abs T s)
 | norm_cast : ∀ (v : trm) (M1 : modality) (V1 V2 : typ) (p : label) (M2 : modality) (T1 T2 : typ) (v' : trm),
 norm v v' →
 norm (t_cast v ( (typ_mod_arrow M1 V1 V2) ) p ( (typ_mod_arrow M2 T1 T2) ) ) (t_cast v' (typ_mod_arrow mod_non_nullable V1 V2) p (typ_mod_arrow mod_non_nullable T1 T2))

inductive unwrap : trm → label → Prop where
 | unwrap_null_bang : ∀ (v : trm) (p : label) (T1 T2 : typ) (p' : label),
 lc_trm v →
 neglabel p p' →
 unwrap ( (t_cast v typ_null p ( (typ_mod_arrow mod_unsafe T1 T2) ) ) ) p'
 | unwrap_hash : ∀ (v : trm) (T1 T2 : typ) (p : label) (T3 : typ) (p' : label),
 unwrap v p' →
 unwrap ( (t_cast v ( (typ_mod_arrow mod_non_nullable T1 T2) ) p T3) ) p'
 | unwrap_bang_hash : ∀ (v : trm) (T1 T2 : typ) (p : label) (T3 T4 : typ),
 lc_trm v →
 unwrap ( (t_cast v ( (typ_mod_arrow mod_unsafe T1 T2) ) p ( (typ_mod_arrow mod_non_nullable T3 T4) ) ) ) p
 | unwrap_bang_bang : ∀ (v : trm) (T1 T2 : typ) (p : label) (T3 T4 : typ) (p' : label),
 unwrap v p' →
 unwrap ( (t_cast v ( (typ_mod_arrow mod_unsafe T1 T2) ) p ( (typ_mod_arrow mod_unsafe T3 T4) ) ) ) p'
 | unwrap_question_hash : ∀ (v : trm) (T1 T2 : typ) (p : label) (T3 T4 : typ),
 lc_trm v →
 unwrap ( (t_cast v ( (typ_mod_arrow mod_safe T1 T2) ) p ( (typ_mod_arrow mod_non_nullable T3 T4) ) ) ) p
 | unwrap_question_bang : ∀ (v : trm) (T1 T2 : typ) (p : label) (T3 T4 : typ) (p' : label),
 lc_trm v →
 neglabel p p' →
 unwrap ( (t_cast v ( (typ_mod_arrow mod_safe T1 T2) ) p ( (typ_mod_arrow mod_unsafe T3 T4) ) ) ) p'

inductive step : trm → res → Prop where
 | step_cast_ctx : ∀ (t : trm) (V : typ) (p : label) (V' : typ) (t' : trm),
 step t (r_term t') →
 step (t_cast t V p V') (r_term (t_cast t' V p V'))
 | step_cast_err : ∀ (t : trm) (V : typ) (p : label) (V' : typ) (q : label),
 step t (r_blame q) →
 step (t_cast t V p V') (r_blame q)
 | step_app : ∀ (T : typ) (t v : trm),
 is_val_of_trm v = true →
 lc_trm (t_abs T t) →
 lc_trm v →
 step (t_app ( (t_abs T t) ) v) (r_term ( (open_trm_wrt_trm t v ) ) )
 | step_app_ctxL : ∀ (s t s' : trm),
 lc_trm t →
 step s (r_term s') →
 step (t_app s t) (r_term (t_app s' t))
 | step_app_ctxR : ∀ (t t' v : trm),
 is_val_of_trm v = true →
 lc_trm v →
 step t (r_term t') →
 step (t_app v t) (r_term (t_app v t'))
 | step_app_errL : ∀ (s t : trm) (p : label),
 lc_trm t →
 step s (r_blame p) →
 step (t_app s t) (r_blame p)
 | step_app_errR : ∀ (t : trm) (p : label) (v : trm),
 is_val_of_trm v = true →
 lc_trm v →
 step t (r_blame p) →
 step (t_app v t) (r_blame p)
 | step_app_fail : ∀ (p : label) (u v : trm),
 is_val_of_trm v = true →
 is_val_of_trm u = true →
 lc_trm u →
 isnull v →
 unwrap v p →
 step (t_app v u) (r_blame p)
 | step_app_norm : ∀ (u v v' : trm),
 is_val_of_trm v = true →
 is_val_of_trm u = true →
 is_val_of_trm v' = true →
 lc_trm u →
 isabs v →
 norm v v' →
 step (t_app v u) (r_term (t_app v' u))
 | step_app_cast : ∀ (V1 V2 : typ) (p : label) (T1 T2 : typ) (p' : label) (v' v : trm),
 is_val_of_trm v = true →
 is_val_of_trm v' = true →
 lc_trm v' →
 isabs v →
 neglabel p p' →
 step (t_app ( (t_cast v ( (typ_mod_arrow mod_non_nullable V1 V2) ) p ( (typ_mod_arrow mod_non_nullable T1 T2) ) ) ) v') (r_term (t_cast ( (t_app v ( (t_cast v' T1 p' V1) ) ) ) V2 p T2))
 | step_safe_app_null : ∀ (t1 t2 v : trm),
 is_val_of_trm v = true →
 lc_trm t1 →
 lc_trm t2 →
 isnull v →
 step (t_app_safe v t1 t2) (r_term t2)
 | step_safe_app_norm : ∀ (t1 t2 v v' : trm),
 is_val_of_trm v = true →
 is_val_of_trm v' = true →
 lc_trm t2 →
 lc_trm t1 →
 isabs v →
 norm v v' →
 step (t_app_safe v t1 t2) (r_term (t_app v' t1))
 | step_safe_app_ctxL : ∀ (t t1 t2 t' : trm),
 lc_trm t1 →
 lc_trm t2 →
 step t (r_term t') →
 step (t_app_safe t t1 t2) (r_term (t_app_safe t' t1 t2))
 | step_safe_app_errL : ∀ (t t1 t2 : trm) (p : label),
 lc_trm t1 →
 lc_trm t2 →
 step t (r_blame p) →
 step (t_app_safe t t1 t2) (r_blame p)

theorem preservation : ∀ G t r T, typing G t T → step t r →
    (∃ p, r = r_blame p) ∨ (∃ u, r = r_term u ∧ typing G u T) := by sorry

theorem progress : ∀ t T, typing [] t T → (∃ u, step t u) ∨ is_val_of_trm t = true := by sorry
end NullBlame
