namespace NullBlame
abbrev Atom := Nat
abbrev vars := List Atom
def uniq (g : List (Atom × α)) := (g.map Prod.fst).Nodup
abbrev varEI := Atom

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

inductive typI where
 | typI_null
 | typI_unsafe_arrow (Ti : typI) (Ui : typI)
open typI

inductive typE where
 | typE_null
 | typE_nonnull_arrow (Te : typE) (Ue : typE)
 | typE_safe_arrow (Te : typE) (Ue : typE)
open typE

inductive mode where
 | mode_explicit
 | mode_implicit
open mode

inductive trmEI where
 | tei_var_b (_ : Nat)
 | tei_var_f (xei : varEI)
 | tei_null (m : mode)
 | tei_abs_exp (Te : typE) (tei : trmEI)
 | tei_abs_imp (Ti : typI) (sei : trmEI) (Ui : typI)
 | tei_app (sei : trmEI) (tei : trmEI) (m : mode)
 | tei_app_safe (sei : trmEI) (tei : trmEI) (uei : trmEI) (m : mode)
 | tei_cast_exp (sei : trmEI) (Ve : typE) (Te : typE)
 | tei_cast_imp (sei : trmEI) (Vi : typI) (p : label) (Ti : typI)
 | tei_import_exp (Te : typE) (tei : trmEI) (Ti : typI) (uei : trmEI)
 | tei_import_imp (Ti : typI) (tei : trmEI) (Te : typE) (uei : trmEI)
open trmEI

abbrev ctxE := List (Atom × typE)

abbrev ctxI := List (Atom × typI)

def open_trmEI_wrt_trmEI_rec (k : Nat) (tei_5 : trmEI) : trmEI → trmEI
 | (tei_var_b index) =>
 if index < k then tei_var_b index else if index = k then tei_5 else tei_var_b (index-1)
 | (tei_var_f xei) => tei_var_f xei
 | (tei_null m) => tei_null m
 | (tei_abs_exp Te tei) => tei_abs_exp Te (open_trmEI_wrt_trmEI_rec (k+1) tei_5 tei)
 | (tei_abs_imp Ti sei Ui) => tei_abs_imp Ti (open_trmEI_wrt_trmEI_rec (k+1) tei_5 sei) Ui
 | (tei_app sei tei m) => tei_app (open_trmEI_wrt_trmEI_rec k tei_5 sei) (open_trmEI_wrt_trmEI_rec k tei_5 tei) m
 | (tei_app_safe sei tei uei m) => tei_app_safe (open_trmEI_wrt_trmEI_rec k tei_5 sei) (open_trmEI_wrt_trmEI_rec k tei_5 tei) (open_trmEI_wrt_trmEI_rec k tei_5 uei) m
 | (tei_cast_exp sei Ve Te) => tei_cast_exp (open_trmEI_wrt_trmEI_rec k tei_5 sei) Ve Te
 | (tei_cast_imp sei Vi p Ti) => tei_cast_imp (open_trmEI_wrt_trmEI_rec k tei_5 sei) Vi p Ti
 | (tei_import_exp Te tei Ti uei) => tei_import_exp Te (open_trmEI_wrt_trmEI_rec k tei_5 tei) Ti (open_trmEI_wrt_trmEI_rec (k+1) tei_5 uei)
 | (tei_import_imp Ti tei Te uei) => tei_import_imp Ti (open_trmEI_wrt_trmEI_rec k tei_5 tei) Te (open_trmEI_wrt_trmEI_rec (k+1) tei_5 uei)

def open_trmEI_wrt_trmEI tei_5 tei__6 := open_trmEI_wrt_trmEI_rec 0 tei__6 tei_5

mutual
inductive isExplicit : trmEI → Prop where
 | exp_var : ∀ (xei : varEI),
 isExplicit (tei_var_f xei)
 | exp_null :
 isExplicit (tei_null mode_explicit)
 | exp_abs : ∀ (L : vars) (Te : typE) (tei : trmEI),
 ( ∀ xei , xei ∉ L → isExplicit ( open_trmEI_wrt_trmEI tei (tei_var_f xei) ) ) →
 isExplicit (tei_abs_exp Te tei)
 | exp_app : ∀ (sei tei : trmEI),
 isExplicit sei →
 isExplicit tei →
 isExplicit (tei_app sei tei mode_explicit)
 | exp_safe_app : ∀ (sei tei uei : trmEI),
 isExplicit sei →
 isExplicit tei →
 isExplicit uei →
 isExplicit (tei_app_safe sei tei uei mode_explicit)
 | exp_cast : ∀ (tei : trmEI) (Ve Te : typE),
 isExplicit tei →
 isExplicit (tei_cast_exp tei Ve Te)
 | exp_import : ∀ (L : vars) (Te : typE) (tei : trmEI) (Ti : typI) (uei : trmEI),
 isImplicit tei →
 ( ∀ xei , xei ∉ L → isExplicit ( open_trmEI_wrt_trmEI uei (tei_var_f xei) ) ) →
 isExplicit (tei_import_exp Te tei Ti uei)
inductive isImplicit : trmEI → Prop where
 | imp_var : ∀ (xei : varEI),
 isImplicit (tei_var_f xei)
 | imp_null :
 isImplicit (tei_null mode_implicit)
 | imp_abs : ∀ (L : vars) (Ti : typI) (tei : trmEI) (Ui : typI),
 ( ∀ xei , xei ∉ L → isImplicit ( open_trmEI_wrt_trmEI tei (tei_var_f xei) ) ) →
 isImplicit (tei_abs_imp Ti tei Ui)
 | imp_app : ∀ (sei tei : trmEI),
 isImplicit sei →
 isImplicit tei →
 isImplicit (tei_app sei tei mode_implicit)
 | imp_safe_app : ∀ (sei tei uei : trmEI),
 isImplicit sei →
 isImplicit tei →
 isImplicit uei →
 isImplicit (tei_app_safe sei tei uei mode_implicit)
 | imp_cast : ∀ (tei : trmEI) (Vi : typI) (p : label) (Ti : typI),
 isImplicit tei →
 isImplicit (tei_cast_imp tei Vi p Ti)
 | imp_import : ∀ (L : vars) (Ti : typI) (tei : trmEI) (Te : typE) (uei : trmEI),
 isExplicit tei →
 ( ∀ xei , xei ∉ L → isImplicit ( open_trmEI_wrt_trmEI uei (tei_var_f xei) ) ) →
 isImplicit (tei_import_imp Ti tei Te uei)
end

inductive nullify : typI → typE → Prop where
 | nullify_null :
 nullify typI_null typE_null
 | nullify_arrow : ∀ (Vi Ti : typI) (Ve Te : typE),
 nullify Vi Ve →
 nullify Ti Te →
 nullify (typI_unsafe_arrow Vi Ti) (typE_safe_arrow Ve Te)

inductive erase : typE → typI → Prop where
 | erase_null :
 erase typE_null typI_null
 | erase_arrow1 : ∀ (Ve Te : typE) (Vi Ti : typI),
 erase Ve Vi →
 erase Te Ti →
 erase (typE_safe_arrow Ve Te) (typI_unsafe_arrow Vi Ti)
 | erase_arrow2 : ∀ (Ve Te : typE) (Vi Ti : typI),
 erase Ve Vi →
 erase Te Ti →
 erase (typE_nonnull_arrow Ve Te) (typI_unsafe_arrow Vi Ti)

inductive compatI : typI → typI → Prop where
 | compatI_null_refl :
 compatI typI_null typI_null
 | compatI_null : ∀ (Ti1 Ti2 : typI),
 compatI typI_null (typI_unsafe_arrow Ti1 Ti2)
 | compatI_arrow : ∀ (Vi Ti Vi' Ti' : typI),
 compatI Vi' Vi →
 compatI Ti Ti' →
 compatI (typI_unsafe_arrow Vi Ti) (typI_unsafe_arrow Vi' Ti')

inductive ssub : typE → typE → Prop where
 | ssub_null :
 ssub typE_null typE_null
 | ssub_null_arrow : ∀ (Ve Te : typE),
 ssub typE_null (typE_safe_arrow Ve Te)
 | ssub_arrow1 : ∀ (Ve Te Ve' Te' : typE),
 ssub Ve' Ve →
 ssub Te Te' →
 ssub (typE_nonnull_arrow Ve Te) (typE_nonnull_arrow Ve' Te')
 | ssub_arrow2 : ∀ (Ve Te Ve' Te' : typE),
 ssub Ve' Ve →
 ssub Te Te' →
 ssub (typE_nonnull_arrow Ve Te) (typE_safe_arrow Ve' Te')
 | ssub_safe_arrow : ∀ (Ve Te Ve' Te' : typE),
 ssub Ve' Ve →
 ssub Te Te' →
 ssub (typE_safe_arrow Ve Te) (typE_safe_arrow Ve' Te')

mutual
inductive typingE : ctxE → trmEI → typE → Prop where
 | typingE_var : ∀ (Ge : ctxE) (xei : varEI) (Te : typE),
 uniq Ge →
 (xei,Te) ∈ Ge →
 typingE Ge (tei_var_f xei) Te
 | typingE_null : ∀ (Ge : ctxE),
 uniq Ge →
 typingE Ge (tei_null mode_explicit) typE_null
 | typingE_abs : ∀ (L : vars) (Ge : ctxE) (Ve : typE) (sei : trmEI) (Te : typE),
 ( ∀ xei , xei ∉ L → isExplicit ( open_trmEI_wrt_trmEI sei (tei_var_f xei) ) ) →
 ( ∀ xei , xei ∉ L → typingE ((xei,Ve) :: Ge) ( open_trmEI_wrt_trmEI sei (tei_var_f xei) ) Te ) →
 typingE Ge (tei_abs_exp Ve sei) (typE_nonnull_arrow Ve Te)
 | typingE_app : ∀ (Ge : ctxE) (sei tei : trmEI) (Te Ve : typE),
 isExplicit sei →
 isExplicit tei →
 typingE Ge sei (typE_nonnull_arrow Ve Te) →
 typingE Ge tei Ve →
 typingE Ge (tei_app sei tei mode_explicit) Te
 | typingE_safe_app : ∀ (Ge : ctxE) (fei sei tei : trmEI) (Te Ve : typE),
 typingE Ge fei (typE_safe_arrow Ve Te) →
 typingE Ge sei Ve →
 typingE Ge tei Te →
 typingE Ge (tei_app_safe fei sei tei mode_explicit) Te
 | typingE_cast : ∀ (Ge : ctxE) (sei : trmEI) (Ve Te : typE),
 isExplicit sei →
 typingE Ge sei Ve →
 ssub Ve Te →
 typingE Ge ( (tei_cast_exp sei Ve Te) ) Te
 | typingE_import : ∀ (L : vars) (Ge : ctxE) (Te : typE) (tei : trmEI) (Ti : typI) (uei : trmEI) (Ve : typE),
 isImplicit tei →
 ( ∀ xei , xei ∉ L → isExplicit ( open_trmEI_wrt_trmEI uei (tei_var_f xei) ) ) →
 ( ∀ xei , xei ∉ L → typingE ((xei,Te) :: Ge) ( open_trmEI_wrt_trmEI uei (tei_var_f xei) ) Ve ) →
 typingI [] tei Ti →
 nullify Ti Te →
 typingE Ge ( (tei_import_exp Te tei Ti uei) ) Ve
inductive typingI : ctxI → trmEI → typI → Prop where
 | typingI_var : ∀ (Gi : ctxI) (xei : varEI) (Ti : typI),
 uniq Gi →
 (xei,Ti) ∈ Gi →
 typingI Gi (tei_var_f xei) Ti
 | typingI_null : ∀ (Gi : ctxI),
 uniq Gi →
 typingI Gi (tei_null mode_implicit) typI_null
 | typingI_abs : ∀ (L : vars) (Gi : ctxI) (Vi : typI) (sei : trmEI) (Ti : typI),
 ( ∀ xei , xei ∉ L → isImplicit ( open_trmEI_wrt_trmEI sei (tei_var_f xei) ) ) →
 ( ∀ xei , xei ∉ L → typingI ((xei,Vi) :: Gi) ( open_trmEI_wrt_trmEI sei (tei_var_f xei) ) Ti ) →
 typingI Gi ( (tei_abs_imp Vi sei Ti) ) ( (typI_unsafe_arrow Vi Ti) )
 | typingI_app : ∀ (Gi : ctxI) (sei tei : trmEI) (Ti Vi : typI),
 isImplicit sei →
 isImplicit tei →
 typingI Gi sei (typI_unsafe_arrow Vi Ti) →
 typingI Gi tei Vi →
 typingI Gi (tei_app sei tei mode_implicit) Ti
 | typingI_safi_app : ∀ (Gi : ctxI) (fei sei tei : trmEI) (Ti Vi : typI),
 isImplicit fei →
 isImplicit sei →
 isImplicit tei →
 typingI Gi fei (typI_unsafe_arrow Vi Ti) →
 typingI Gi sei Vi →
 typingI Gi tei Ti →
 typingI Gi (tei_app_safe fei sei tei mode_implicit) Ti
 | typingI_cast : ∀ (Gi : ctxI) (sei : trmEI) (Vi : typI) (p : label) (Ti : typI),
 isImplicit sei →
 typingI Gi sei Vi →
 compatI Vi Ti →
 typingI Gi (tei_cast_imp sei Vi p Ti) Ti
 | typingI_import : ∀ (L : vars) (Gi : ctxI) (Ti : typI) (tei : trmEI) (Te : typE) (uei : trmEI) (Vi : typI),
 isExplicit tei →
 ( ∀ xei , xei ∉ L → isImplicit ( open_trmEI_wrt_trmEI uei (tei_var_f xei) ) ) →
 ( ∀ xei , xei ∉ L → typingI ((xei,Ti) :: Gi) ( open_trmEI_wrt_trmEI uei (tei_var_f xei) ) Vi ) →
 typingE [] tei Te →
 erase Te Ti →
 typingI Gi ( (tei_import_imp Ti tei Te uei) ) Vi
end


def neglabel_fun : label → label
  | .label_name p => label_not_label p
  | .label_not_label p => label_name p
inductive null_mod : modality → Prop where
| null_mod_safe : null_mod mod_safe
| null_mod_unsafe : null_mod mod_unsafe

mutual
inductive psub : typ → typ → Prop where
| psub_null_refl : psub typ_null typ_null

 | psub_null : ∀ M S T, null_mod M → psub typ_null (typ_mod_arrow M S T)

 | psub_arrow_nn : ∀ M S T S' T', nsub S' S → psub T T' → psub (typ_mod_arrow mod_non_nullable S T) (typ_mod_arrow M S' T')

 | psub_arrow_nullable : ∀ M M' S T S' T', null_mod M → null_mod M' → nsub S' S → psub T T' → psub (typ_mod_arrow M S T) (typ_mod_arrow M' S' T')

inductive nsub : typ → typ → Prop where
     | nsub_null_refl : nsub typ_null typ_null

 | nsub_null : ∀ S T, nsub typ_null (typ_mod_arrow mod_safe S T)

 | nsub_arrow_nn : ∀ M S T S' T', psub S' S → nsub T T' → nsub (typ_mod_arrow mod_non_nullable S T) (typ_mod_arrow M S' T')

 | nsub_arrow_nullable : ∀ M S T S' T', psub S' S → nsub T T' → nsub (typ_mod_arrow mod_unsafe S T) (typ_mod_arrow M S' T')

 | nsub_arrow_nullable_safe : ∀ M S T S' T', (M = mod_non_nullable ∨ M = mod_safe) → psub S' S → nsub T T' → nsub (typ_mod_arrow mod_safe S T) (typ_mod_arrow M S' T')







end
inductive sfor : trm → label → Prop where

 | sfor_varb : ∀ n p, sfor (t_var_b n) p

 | sfor_var : ∀ x p, sfor (t_var_f x) p

 | sfor_null : ∀ p, sfor t_null p

 | sfor_abs : ∀ T s p, sfor s p → sfor (t_abs T s) p

 | sfor_app : ∀ t1 t2 p, sfor t1 p → sfor t2 p →  sfor (t_app t1 t2) p

 | sfor_safe_app : ∀ t1 t2 t3 p, sfor t1 p → sfor t2 p → sfor t3 p → sfor (t_app_safe t1 t2 t3) p

 | sfor_cast_pos : ∀ S T p s, psub S T → sfor s p → sfor (t_cast s S p T) p

 | sfor_cast_neg : ∀ S T p s, nsub S T → sfor s p → sfor (t_cast s S (neglabel_fun p) T) p

 | sfor_cast_diff : ∀ S T p q s, sfor s p → p ≠ q → p ≠ (neglabel_fun q) → sfor (t_cast s S q T) p

def desugarTe : typE → typ
  | typE_null => typ_null
  | typE_nonnull_arrow Se Ue => typ_mod_arrow mod_non_nullable (desugarTe Se) (desugarTe Ue)
  | typE_safe_arrow Se Ue => typ_mod_arrow mod_safe (desugarTe Se) (desugarTe Ue)


def desugarTi : typI → typ
  | typI_null => typ_null
  | typI_unsafe_arrow Si Ui => typ_mod_arrow mod_unsafe (desugarTi Si) (desugarTi Ui)


def fresh_label (xs : List blame_label) : blame_label := xs.foldr Nat.max 0 + 1

def E_l := fresh_label []

def I_l := fresh_label (E_l :: [])

def E_intl := fresh_label (E_l :: I_l :: [])

def I_intl := fresh_label (E_l :: I_l :: E_intl :: [])

def E_lab := label_name E_l

def I_lab := label_name I_l

def E_int := label_name E_intl

def I_int := label_name I_intl

def desugar : trmEI → trm
  | tei_var_b n =>
    t_var_b n
  | tei_var_f x =>
    t_var_f x
  | tei_null _ =>
    t_null
  | tei_abs_exp T t =>
    t_abs (desugarTe T) (desugar t)
  | tei_abs_imp Ti t Ui =>
    t_cast (t_abs (desugarTi Ti) (desugar t))
           (typ_mod_arrow mod_non_nullable (desugarTi Ti) (desugarTi Ui))
           I_int
           (typ_mod_arrow mod_unsafe (desugarTi Ti) (desugarTi Ui))
  | tei_app t u _ =>
    t_app (desugar t) (desugar u)
  | tei_app_safe s t u m =>
    t_app_safe (desugar s) (desugar t) (desugar u)
  | tei_cast_exp t Te Ue =>
    t_cast (desugar t) (desugarTe Te) E_int (desugarTe Ue)
  | tei_cast_imp t Ti p Ui =>
    t_cast (desugar t) (desugarTi Ti) p (desugarTi Ui)
  | tei_import_exp Te t Ti u =>
    t_app (t_abs (desugarTe Te) (desugar u))
          (t_cast (desugar t) (desugarTi Ti) I_lab (desugarTe Te))
  | tei_import_imp Ti t Te u =>
    t_app (t_abs (desugarTi Ti) (desugar u))
          (t_cast (desugar t) (desugarTe Te) E_lab (desugarTi Ti))



def EIlabels := [E_lab,I_lab,neglabel_fun E_lab,neglabel_fun I_lab,
  E_int,I_int,neglabel_fun E_int,neglabel_fun I_int]
def SafeLabels := [neglabel_fun I_lab,E_lab,I_int,neglabel_fun I_int,E_int,neglabel_fun E_int]
def labels : trmEI → List label
  | tei_var_b _ => []
  | tei_var_f _ => []
  | tei_null _ => []
  | tei_abs_exp _ t => labels t
  | tei_abs_imp _ t _ => labels t
  | tei_app t u _ => labels t ++ labels u
  | tei_app_safe s t u _ => labels s ++ labels t ++ labels u
  | tei_cast_exp t Te Ue => labels t
  | tei_cast_imp t Ti p Ui => p :: labels t
  | tei_import_exp Te t Ti u => labels t ++ labels u
  | tei_import_imp Ti t Te u => labels t ++ labels u
  


def disjoint (xs ys : List α) := ∀ x, x ∈ xs → x ∉ ys
def sfors (t : trm) (ls : List label) := ∀ l, l ∈ ls → sfor t l
theorem explicit_cant_be_blamed :
    (∀ Ge t Te, typingE Ge t Te → disjoint EIlabels (labels t) → sfors (desugar t) SafeLabels) ∧
    (∀ Gi t Ti, typingI Gi t Ti → disjoint EIlabels (labels t) → sfors (desugar t) SafeLabels) := by sorry
end NullBlame
