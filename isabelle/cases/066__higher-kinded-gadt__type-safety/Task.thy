theory Task
  imports Main
begin

datatype kind = KTyp | KArr kind kind
datatype tctor = tc_unit | tc_void | tc_arr | tc_sum | tc_prod | tc_all kind | tc_xist kind | tc_rec kind

fun ctor_kind where
  "ctor_kind tc_unit = KTyp"
| "ctor_kind tc_void = KTyp"
| "ctor_kind tc_arr = KArr KTyp (KArr KTyp KTyp)"
| "ctor_kind tc_sum = KArr KTyp (KArr KTyp KTyp)"
| "ctor_kind tc_prod = KArr KTyp (KArr KTyp KTyp)"
| "ctor_kind (tc_all k) = KArr (KArr k KTyp) KTyp"
| "ctor_kind (tc_xist k) = KArr (KArr k KTyp) KTyp"
| "ctor_kind (tc_rec k) = KArr (KArr k k) k"

datatype ty =
  t_var kind nat
| t_lam kind kind ty
| t_app kind kind ty ty
| t_ctor tctor
| t_carr constr ty
| t_cprod constr ty
and constr = c_eq kind ty ty

abbreviation t_arr where "t_arr a b \<equiv> t_app KTyp KTyp (t_app KTyp (KArr KTyp KTyp) (t_ctor tc_arr) a) b"
abbreviation t_prod where "t_prod a b \<equiv> t_app KTyp KTyp (t_app KTyp (KArr KTyp KTyp) (t_ctor tc_prod) a) b"
abbreviation t_sum where "t_sum a b \<equiv> t_app KTyp KTyp (t_app KTyp (KArr KTyp KTyp) (t_ctor tc_sum) a) b"
abbreviation t_all where "t_all k a \<equiv> t_app (KArr k KTyp) KTyp (t_ctor (tc_all k)) (t_lam k KTyp a)"
abbreviation t_xist where "t_xist k a \<equiv> t_app (KArr k KTyp) KTyp (t_ctor (tc_xist k)) (t_lam k KTyp a)"
abbreviation rec_type where "rec_type k a \<equiv> t_app (KArr k k) k (t_ctor (tc_rec k)) (t_lam k k a)"

fun has_kind :: "kind list \<Rightarrow> ty \<Rightarrow> kind \<Rightarrow> bool"
and wf_constr :: "kind list \<Rightarrow> constr \<Rightarrow> bool" where
  "has_kind d (t_var k x) p = (k = p \<and> x < length d \<and> d ! x = k)"
| "has_kind d (t_lam a r t) p = (p = KArr a r \<and> has_kind (a # d) t r)"
| "has_kind d (t_app a r f t) p = (p = r \<and> has_kind d f (KArr a r) \<and> has_kind d t a)"
| "has_kind d (t_ctor c) p = (ctor_kind c = p)"
| "has_kind d (t_carr c t) p = (p = KTyp \<and> wf_constr d c \<and> has_kind d t KTyp)"
| "has_kind d (t_cprod c t) p = (p = KTyp \<and> wf_constr d c \<and> has_kind d t KTyp)"
| "wf_constr d (c_eq k a b) = (has_kind d a k \<and> has_kind d b k)"

fun up_index where "up_index f 0 = 0" | "up_index f (Suc i) = Suc (f i)"

fun tmap and cmap where
  "tmap f (t_var k x) = t_var k (f x)"
| "tmap f (t_lam k r t) = t_lam k r (tmap (up_index f) t)"
| "tmap f (t_app k r a b) = t_app k r (tmap f a) (tmap f b)"
| "tmap f (t_ctor c) = t_ctor c"
| "tmap f (t_carr c a) = t_carr (cmap f c) (tmap f a)"
| "tmap f (t_cprod c a) = t_cprod (cmap f c) (tmap f a)"
| "cmap f (c_eq k a b) = c_eq k (tmap f a) (tmap f b)"

fun up_tsub where
  "up_tsub f k 0 = t_var k 0"
| "up_tsub f k (Suc i) = tmap Suc (f k i)"

fun tbind and cbind where
  "tbind f (t_var k i) = f k i"
| "tbind f (t_lam k r t) = t_lam k r (tbind (up_tsub f) t)"
| "tbind f (t_app k r a b) = t_app k r (tbind f a) (tbind f b)"
| "tbind f (t_ctor c) = t_ctor c"
| "tbind f (t_carr c a) = t_carr (cbind f c) (tbind f a)"
| "tbind f (t_cprod c a) = t_cprod (cbind f c) (tbind f a)"
| "cbind f (c_eq k a b) = c_eq k (tbind f a) (tbind f b)"

fun tsub_args where
  "tsub_args u k 0 = u"
| "tsub_args u k (Suc i) = t_var k i"
abbreviation tsubst where "tsubst t u \<equiv> tbind (tsub_args u) t"

datatype ax = L | R
datatype val =
  v_var nat | v_unit | v_lam expr | v_pair val val | v_inj ax val
| v_tlam expr | v_pack val | v_roll val | v_lamC expr | v_withC val | v_fix expr
and expr =
  e_val val | e_bind expr expr | e_app val val | e_tapp val | e_proj ax val
| e_abort val | e_case val expr expr | e_unpack val expr | e_unroll val
| e_cabort | e_capp val | e_lwith val expr

fun scoped_v and scoped_e where
  "scoped_v n (v_var x) = (x < n)"
| "scoped_v n v_unit = True"
| "scoped_v n (v_lam e) = scoped_e (Suc n) e"
| "scoped_v n (v_pair a b) = (scoped_v n a \<and> scoped_v n b)"
| "scoped_v n (v_inj s a) = scoped_v n a"
| "scoped_v n (v_tlam e) = scoped_e n e"
| "scoped_v n (v_pack a) = scoped_v n a"
| "scoped_v n (v_roll a) = scoped_v n a"
| "scoped_v n (v_lamC e) = scoped_e n e"
| "scoped_v n (v_withC a) = scoped_v n a"
| "scoped_v n (v_fix e) = scoped_e (Suc (Suc n)) e"
| "scoped_e n (e_val v) = scoped_v n v"
| "scoped_e n (e_bind a b) = (scoped_e n a \<and> scoped_e (Suc n) b)"
| "scoped_e n (e_app a b) = (scoped_v n a \<and> scoped_v n b)"
| "scoped_e n (e_tapp v) = scoped_v n v"
| "scoped_e n (e_proj s v) = scoped_v n v"
| "scoped_e n (e_abort v) = scoped_v n v"
| "scoped_e n (e_case v a b) = (scoped_v n v \<and> scoped_e (Suc n) a \<and> scoped_e (Suc n) b)"
| "scoped_e n (e_unpack v e) = (scoped_v n v \<and> scoped_e (Suc n) e)"
| "scoped_e n (e_unroll v) = scoped_v n v"
| "scoped_e n e_cabort = True"
| "scoped_e n (e_capp v) = scoped_v n v"
| "scoped_e n (e_lwith v e) = (scoped_v n v \<and> scoped_e (Suc n) e)"

fun vmap and emap where
  "vmap f (v_var x) = v_var (f x)"
| "vmap f (v_unit) = v_unit"
| "vmap f (v_lam e) = v_lam (emap (up_index f) e)"
| "vmap f (v_pair a b) = v_pair (vmap f a) (vmap f b)"
| "vmap f (v_inj s a) = v_inj s (vmap f a)"
| "vmap f (v_tlam e) = v_tlam (emap f e)"
| "vmap f (v_pack a) = v_pack (vmap f a)"
| "vmap f (v_roll a) = v_roll (vmap f a)"
| "vmap f (v_lamC e) = v_lamC (emap f e)"
| "vmap f (v_withC a) = v_withC (vmap f a)"
| "vmap f (v_fix e) = v_fix (emap (up_index (up_index f)) e)"
| "emap f (e_val v) = e_val (vmap f v)"
| "emap f (e_bind a b) = e_bind (emap f a) (emap (up_index f) b)"
| "emap f (e_app a b) = e_app (vmap f a) (vmap f b)"
| "emap f (e_tapp v) = e_tapp (vmap f v)"
| "emap f (e_proj s v) = e_proj s (vmap f v)"
| "emap f (e_abort v) = e_abort (vmap f v)"
| "emap f (e_case v a b) = e_case (vmap f v) (emap (up_index f) a) (emap (up_index f) b)"
| "emap f (e_unpack v e) = e_unpack (vmap f v) (emap (up_index f) e)"
| "emap f (e_unroll v) = e_unroll (vmap f v)"
| "emap f (e_cabort) = e_cabort"
| "emap f (e_capp v) = e_capp (vmap f v)"
| "emap f (e_lwith v e) = e_lwith (vmap f v) (emap (up_index f) e)"

fun up_vsub where
  "up_vsub f 0 = v_var 0"
| "up_vsub f (Suc i) = vmap Suc (f i)"

fun vbind and ebind where
  "vbind f (v_var x) = f x"
| "vbind f (v_unit) = v_unit"
| "vbind f (v_lam e) = v_lam (ebind (up_vsub f) e)"
| "vbind f (v_pair a b) = v_pair (vbind f a) (vbind f b)"
| "vbind f (v_inj s a) = v_inj s (vbind f a)"
| "vbind f (v_tlam e) = v_tlam (ebind f e)"
| "vbind f (v_pack a) = v_pack (vbind f a)"
| "vbind f (v_roll a) = v_roll (vbind f a)"
| "vbind f (v_lamC e) = v_lamC (ebind f e)"
| "vbind f (v_withC a) = v_withC (vbind f a)"
| "vbind f (v_fix e) = v_fix (ebind (up_vsub (up_vsub f)) e)"
| "ebind f (e_val v) = e_val (vbind f v)"
| "ebind f (e_bind a b) = e_bind (ebind f a) (ebind (up_vsub f) b)"
| "ebind f (e_app a b) = e_app (vbind f a) (vbind f b)"
| "ebind f (e_tapp v) = e_tapp (vbind f v)"
| "ebind f (e_proj s v) = e_proj s (vbind f v)"
| "ebind f (e_abort v) = e_abort (vbind f v)"
| "ebind f (e_case v a b) = e_case (vbind f v) (ebind (up_vsub f) a) (ebind (up_vsub f) b)"
| "ebind f (e_unpack v e) = e_unpack (vbind f v) (ebind (up_vsub f) e)"
| "ebind f (e_unroll v) = e_unroll (vbind f v)"
| "ebind f (e_cabort) = e_cabort"
| "ebind f (e_capp v) = e_capp (vbind f v)"
| "ebind f (e_lwith v e) = e_lwith (vbind f v) (ebind (up_vsub f) e)"

fun vsub_args where "vsub_args v 0 = v" | "vsub_args v (Suc i) = v_var i"
abbreviation esubst where "esubst e v \<equiv> ebind (vsub_args v) e"

inductive head_step :: "expr \<Rightarrow> expr \<Rightarrow> bool" where
  LamBetaRec: "scoped_e 2 e \<Longrightarrow> scoped_v 0 v \<Longrightarrow>
    head_step (e_app (v_fix e) v) (esubst (esubst e (vmap Suc v)) (v_fix e))"
| LamBetaE: "scoped_e 1 e \<Longrightarrow> scoped_v 0 v \<Longrightarrow> head_step (e_app (v_lam e) v) (esubst e v)"
| LamBetaT: "scoped_e 0 e \<Longrightarrow> head_step (e_tapp (v_tlam e)) e"
| LamBetaC: "scoped_e 0 e \<Longrightarrow> head_step (e_capp (v_lamC e)) e"
| ProjLE: "scoped_v 0 a \<Longrightarrow> scoped_v 0 b \<Longrightarrow> head_step (e_proj L (v_pair a b)) (e_val a)"
| ProjRE: "scoped_v 0 a \<Longrightarrow> scoped_v 0 b \<Longrightarrow> head_step (e_proj R (v_pair a b)) (e_val b)"
| CaseLE: "scoped_v 0 v \<Longrightarrow> scoped_e 1 a \<Longrightarrow> scoped_e 1 b \<Longrightarrow> head_step (e_case (v_inj L v) a b) (esubst a v)"
| CaseRE: "scoped_v 0 v \<Longrightarrow> scoped_e 1 a \<Longrightarrow> scoped_e 1 b \<Longrightarrow> head_step (e_case (v_inj R v) a b) (esubst b v)"
| UnpackE: "scoped_v 0 v \<Longrightarrow> scoped_e 1 e \<Longrightarrow> head_step (e_unpack (v_pack v) e) (esubst e v)"
| UnrollE: "scoped_v 0 v \<Longrightarrow> head_step (e_unroll (v_roll v)) (e_val v)"
| WithE: "scoped_v 0 v \<Longrightarrow> scoped_e 1 e \<Longrightarrow> head_step (e_lwith (v_withC v) e) (esubst e v)"
| BindE: "scoped_v 0 v \<Longrightarrow> scoped_e 1 e \<Longrightarrow> head_step (e_bind (e_val v) e) (esubst e v)"
| BindE': "scoped_e 1 e \<Longrightarrow> head_step a b \<Longrightarrow> head_step (e_bind a e) (e_bind b e)"

definition step where "step a b \<longleftrightarrow> scoped_e 0 a \<and> head_step\<^sup>*\<^sup>* a b"
definition safe where "safe e \<longleftrightarrow> (\<forall>e'. step e e' \<longrightarrow> (\<exists>v. e' = e_val v) \<or> (\<exists>e''. head_step e' e''))"

inductive rel_app :: "kind list \<Rightarrow> kind \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> kind \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> bool" where
  rel_app_refl: "has_kind d a k \<Longrightarrow> has_kind d b k \<Longrightarrow> rel_app d k a b k a b"
| rel_app_app: "rel_app d k a b (KArr ka kr) f g \<Longrightarrow> has_kind d t ka \<Longrightarrow>
    rel_app d k a b kr (t_app ka kr f t) (t_app ka kr g t)"

inductive tctd :: "kind list \<Rightarrow> ty \<Rightarrow> tctor \<Rightarrow> bool" where
  inj_ctor: "tctd d (t_ctor c) c"
| inj_app: "has_kind d f (KArr ka kr) \<Longrightarrow> has_kind d a ka \<Longrightarrow> tctd d f c \<Longrightarrow> tctd d (t_app ka kr f a) c"

inductive cdiscr :: "tctor \<Rightarrow> tctor \<Rightarrow> bool" where
  cd_unit_void: "cdiscr tc_unit tc_void"
| cd_void_unit: "cdiscr tc_void tc_unit"
| cd_all_xist: "cdiscr (tc_all k) (tc_xist k)"
| cd_xist_all: "cdiscr (tc_xist k) (tc_all k)"
| cd_all_rec: "cdiscr (tc_all KTyp) (tc_rec KTyp)"
| cd_rec_all: "cdiscr (tc_rec KTyp) (tc_all KTyp)"
| cd_xist_rec: "cdiscr (tc_xist KTyp) (tc_rec KTyp)"
| cd_rec_xist: "cdiscr (tc_rec KTyp) (tc_xist KTyp)"
| cd_arr_sum: "cdiscr tc_arr tc_sum"
| cd_sum_arr: "cdiscr tc_sum tc_arr"
| cd_arr_prod: "cdiscr tc_arr tc_prod"
| cd_prod_arr: "cdiscr tc_prod tc_arr"
| cd_prod_sum: "cdiscr tc_prod tc_sum"
| cd_sum_prod: "cdiscr tc_sum tc_prod"

definition cdiscrK where "cdiscrK a b \<longleftrightarrow> (if ctor_kind a = ctor_kind b then cdiscr a b else True)"

inductive tdiscr :: "kind list \<Rightarrow> constr \<Rightarrow> bool" where
  td_ctd: "has_kind d a k \<Longrightarrow> has_kind d b k \<Longrightarrow> tctd d a c1 \<Longrightarrow> tctd d b c2 \<Longrightarrow>
    cdiscrK c1 c2 \<Longrightarrow> tdiscr d (c_eq k a b)"
| td_carr_ctd: "wf_constr d p \<Longrightarrow> has_kind d t KTyp \<Longrightarrow> has_kind d u KTyp \<Longrightarrow> tctd d u c \<Longrightarrow> tdiscr d (c_eq KTyp (t_carr p t) u)"
| td_ctd_carr: "wf_constr d p \<Longrightarrow> has_kind d t KTyp \<Longrightarrow> has_kind d u KTyp \<Longrightarrow> tctd d u c \<Longrightarrow> tdiscr d (c_eq KTyp u (t_carr p t))"
| td_cprod_ctd: "wf_constr d p \<Longrightarrow> has_kind d t KTyp \<Longrightarrow> has_kind d u KTyp \<Longrightarrow> tctd d u c \<Longrightarrow> tdiscr d (c_eq KTyp (t_cprod p t) u)"
| td_ctd_cprod: "wf_constr d p \<Longrightarrow> has_kind d t KTyp \<Longrightarrow> has_kind d u KTyp \<Longrightarrow> tctd d u c \<Longrightarrow> tdiscr d (c_eq KTyp u (t_cprod p t))"
| td_carr_cprod: "wf_constr d p \<Longrightarrow> wf_constr d q \<Longrightarrow> has_kind d a KTyp \<Longrightarrow> has_kind d b KTyp \<Longrightarrow>
    tdiscr d (c_eq KTyp (t_carr p a) (t_cprod q b))"
| td_cprod_carr: "wf_constr d p \<Longrightarrow> wf_constr d q \<Longrightarrow> has_kind d a KTyp \<Longrightarrow> has_kind d b KTyp \<Longrightarrow>
    tdiscr d (c_eq KTyp (t_cprod q b) (t_carr p a))"

inductive tproves_i :: "kind list \<Rightarrow> constr list \<Rightarrow> constr \<Rightarrow> bool" where
  tpi_ax: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d p \<Longrightarrow> p \<in> set ps \<Longrightarrow> tproves_i d ps p"
| tpi_var: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq k (t_var k x) (t_var k x)) \<Longrightarrow> tproves_i d ps (c_eq k (t_var k x) (t_var k x))"
| tpi_lam: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq (KArr ka kr) (t_lam ka kr a) (t_lam ka kr b)) \<Longrightarrow> tproves_i (ka # d) (map (cmap Suc) ps) (c_eq kr a b) \<Longrightarrow> tproves_i d ps (c_eq (KArr ka kr) (t_lam ka kr a) (t_lam ka kr b))"
| tpi_app: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq kr (t_app ka kr f a) (t_app ka kr g b)) \<Longrightarrow> tproves_i d ps (c_eq (KArr ka kr) f g) \<Longrightarrow> tproves_i d ps (c_eq ka a b) \<Longrightarrow> tproves_i d ps (c_eq kr (t_app ka kr f a) (t_app ka kr g b))"
| tpi_ctor: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq (ctor_kind c) (t_ctor c) (t_ctor c)) \<Longrightarrow> tproves_i d ps (c_eq (ctor_kind c) (t_ctor c) (t_ctor c))"
| tpi_carr: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq KTyp (t_carr p a) (t_carr p b)) \<Longrightarrow> tproves_i d ps (c_eq KTyp a b) \<Longrightarrow> tproves_i d ps (c_eq KTyp (t_carr p a) (t_carr p b))"
| tpi_cprod: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq KTyp (t_cprod p a) (t_cprod p b)) \<Longrightarrow> tproves_i d ps (c_eq KTyp a b) \<Longrightarrow> tproves_i d ps (c_eq KTyp (t_cprod p a) (t_cprod p b))"
| tpi_symm: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq k b a) \<Longrightarrow> tproves_i d ps (c_eq k a b) \<Longrightarrow> tproves_i d ps (c_eq k b a)"
| tpi_trans: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq k a c) \<Longrightarrow> tproves_i d ps (c_eq k a b) \<Longrightarrow> tproves_i d ps (c_eq k b c) \<Longrightarrow> tproves_i d ps (c_eq k a c)"
| tpi_eta: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq (KArr ka kr) a (t_lam ka kr (t_app ka kr (tmap Suc a) (t_var ka 0)))) \<Longrightarrow> tproves_i d ps (c_eq (KArr ka kr) a (t_lam ka kr (t_app ka kr (tmap Suc a) (t_var ka 0))))"
| tpi_beta: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq kr (t_app ka kr (t_lam ka kr a) b) (tsubst a b)) \<Longrightarrow> has_kind (ka # d) a kr \<Longrightarrow> has_kind d b ka \<Longrightarrow> tproves_i d ps (c_eq kr (t_app ka kr (t_lam ka kr a) b) (tsubst a b))"
| tpi_appInjR: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq ka a b) \<Longrightarrow> tctd d f c \<Longrightarrow> tctd d g c \<Longrightarrow> tproves_i d ps (c_eq kr (t_app ka kr f a) (t_app ka kr g b)) \<Longrightarrow> tproves_i d ps (c_eq ka a b)"
| tpi_appInjL: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq (KArr ka kr) f g) \<Longrightarrow> tctd d f c \<Longrightarrow> tctd d g c \<Longrightarrow> tproves_i d ps (c_eq kr (t_app ka kr f a) (t_app ka kr g b)) \<Longrightarrow> tproves_i d ps (c_eq (KArr ka kr) f g)"
| tpi_carrInjR: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq KTyp a b) \<Longrightarrow> tproves_i d ps (c_eq KTyp (t_carr p a) (t_carr q b)) \<Longrightarrow> tproves_i d ps (c_eq KTyp a b)"
| tpi_cprodInjR: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d (c_eq KTyp a b) \<Longrightarrow> tproves_i d ps (c_eq KTyp (t_cprod p a) (t_cprod q b)) \<Longrightarrow> tproves_i d ps (c_eq KTyp a b)"
| tpi_cprodInjL: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d q \<Longrightarrow> tproves_i d ps (c_eq KTyp (t_cprod p a) (t_cprod q b)) \<Longrightarrow> tproves_i d ps p \<Longrightarrow> tproves_i d ps q"
| tpi_carrInjL: "list_all (wf_constr d) ps \<Longrightarrow> wf_constr d q \<Longrightarrow> tproves_i d ps (c_eq KTyp (t_carr p a) (t_carr q b)) \<Longrightarrow> tproves_i d ps p \<Longrightarrow> tproves_i d ps q"

definition typing_inputs where
 "typing_inputs d ps g t \<longleftrightarrow> list_all (wf_constr d) ps \<and> list_all (\<lambda>u. has_kind d u KTyp) g \<and> has_kind d t KTyp"

inductive typing_expr :: "kind list \<Rightarrow> constr list \<Rightarrow> ty list \<Rightarrow> expr \<Rightarrow> ty \<Rightarrow> bool"
and typing_val :: "kind list \<Rightarrow> constr list \<Rightarrow> ty list \<Rightarrow> val \<Rightarrow> ty \<Rightarrow> bool" where
  T_val: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_val v) \<Longrightarrow> typing_val d ps g v t \<Longrightarrow> typing_expr d ps g (e_val v) t"
| T_bind: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_bind a b) \<Longrightarrow> typing_expr d ps g a u \<Longrightarrow> typing_expr d ps (u # g) b t \<Longrightarrow> typing_expr d ps g (e_bind a b) t"
| T_congE: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) a \<Longrightarrow> tproves_i d ps (c_eq KTyp u t) \<Longrightarrow> typing_expr d ps g a u \<Longrightarrow> typing_expr d ps g a t"
| T_app: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_app a b) \<Longrightarrow> typing_val d ps g a (t_arr u t) \<Longrightarrow> typing_val d ps g b u \<Longrightarrow> typing_expr d ps g (e_app a b) t"
| T_tapp: "typing_inputs d ps g (tsubst a u) \<Longrightarrow> scoped_e (length g) (e_tapp v) \<Longrightarrow> has_kind d u k \<Longrightarrow> typing_val d ps g v (t_all k a) \<Longrightarrow> typing_expr d ps g (e_tapp v) (tsubst a u)"
| T_projL: "typing_inputs d ps g a \<Longrightarrow> scoped_e (length g) (e_proj L v) \<Longrightarrow> typing_val d ps g v (t_prod a b) \<Longrightarrow> typing_expr d ps g (e_proj L v) a"
| T_projR: "typing_inputs d ps g b \<Longrightarrow> scoped_e (length g) (e_proj R v) \<Longrightarrow> typing_val d ps g v (t_prod a b) \<Longrightarrow> typing_expr d ps g (e_proj R v) b"
| T_abort: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_abort v) \<Longrightarrow> typing_val d ps g v (t_ctor tc_void) \<Longrightarrow> typing_expr d ps g (e_abort v) t"
| T_case: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_case v el er) \<Longrightarrow> typing_expr d ps (a # g) el t \<Longrightarrow> typing_expr d ps (b # g) er t \<Longrightarrow> typing_val d ps g v (t_sum a b) \<Longrightarrow> typing_expr d ps g (e_case v el er) t"
| T_unpack: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_unpack v e) \<Longrightarrow> typing_val d ps g v (t_xist k a) \<Longrightarrow> typing_expr (k # d) (map (cmap Suc) ps) (a # map (tmap Suc) g) e (tmap Suc t) \<Longrightarrow> typing_expr d ps g (e_unpack v e) t"
| T_unroll: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_unroll v) \<Longrightarrow> has_kind (k # d) a k \<Longrightarrow> rel_app d k (rec_type k a) (tsubst a (rec_type k a)) KTyp u t \<Longrightarrow> typing_val d ps g v u \<Longrightarrow> typing_expr d ps g (e_unroll v) t"
| T_cabort: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) e_cabort \<Longrightarrow> tproves_i d ps p \<Longrightarrow> tdiscr d p \<Longrightarrow> typing_expr d ps g e_cabort t"
| T_capp: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_capp v) \<Longrightarrow> tproves_i d ps p \<Longrightarrow> typing_val d ps g v (t_carr p t) \<Longrightarrow> typing_expr d ps g (e_capp v) t"
| T_lwith: "typing_inputs d ps g t \<Longrightarrow> scoped_e (length g) (e_lwith v e) \<Longrightarrow> typing_val d ps g v (t_cprod p a) \<Longrightarrow> typing_expr d (p # ps) (a # g) e t \<Longrightarrow> typing_expr d ps g (e_lwith v e) t"
| T_var: "typing_inputs d ps g t \<Longrightarrow> scoped_v (length g) (v_var x) \<Longrightarrow> x < length g \<Longrightarrow> g ! x = t \<Longrightarrow> typing_val d ps g (v_var x) t"
| T_congV: "typing_inputs d ps g t \<Longrightarrow> scoped_v (length g) v \<Longrightarrow> tproves_i d ps (c_eq KTyp u t) \<Longrightarrow> typing_val d ps g v u \<Longrightarrow> typing_val d ps g v t"
| T_unit: "typing_inputs d ps g (t_ctor tc_unit) \<Longrightarrow> scoped_v (length g) v_unit \<Longrightarrow> typing_val d ps g v_unit (t_ctor tc_unit)"
| T_lam: "typing_inputs d ps g (t_arr a b) \<Longrightarrow> scoped_v (length g) (v_lam e) \<Longrightarrow> typing_expr d ps (a # g) e b \<Longrightarrow> typing_val d ps g (v_lam e) (t_arr a b)"
| T_pair: "typing_inputs d ps g (t_prod a b) \<Longrightarrow> scoped_v (length g) (v_pair v w) \<Longrightarrow> typing_val d ps g v a \<Longrightarrow> typing_val d ps g w b \<Longrightarrow> typing_val d ps g (v_pair v w) (t_prod a b)"
| T_injl: "typing_inputs d ps g (t_sum a b) \<Longrightarrow> scoped_v (length g) (v_inj L v) \<Longrightarrow> typing_val d ps g v a \<Longrightarrow> typing_val d ps g (v_inj L v) (t_sum a b)"
| T_injr: "typing_inputs d ps g (t_sum a b) \<Longrightarrow> scoped_v (length g) (v_inj R v) \<Longrightarrow> typing_val d ps g v b \<Longrightarrow> typing_val d ps g (v_inj R v) (t_sum a b)"
| T_tlam: "typing_inputs d ps g (t_all k a) \<Longrightarrow> scoped_v (length g) (v_tlam e) \<Longrightarrow> typing_expr (k # d) (map (cmap Suc) ps) (map (tmap Suc) g) e a \<Longrightarrow> typing_val d ps g (v_tlam e) (t_all k a)"
| T_pack: "typing_inputs d ps g (t_xist k a) \<Longrightarrow> scoped_v (length g) (v_pack v) \<Longrightarrow> has_kind d u k \<Longrightarrow> typing_val d ps g v (tsubst a u) \<Longrightarrow> typing_val d ps g (v_pack v) (t_xist k a)"
| T_roll: "typing_inputs d ps g t \<Longrightarrow> scoped_v (length g) (v_roll v) \<Longrightarrow> has_kind (k # d) a k \<Longrightarrow> rel_app d k (rec_type k a) (tsubst a (rec_type k a)) KTyp t u \<Longrightarrow> typing_val d ps g v u \<Longrightarrow> typing_val d ps g (v_roll v) t"
| T_lamC: "typing_inputs d ps g (t_carr p t) \<Longrightarrow> scoped_v (length g) (v_lamC e) \<Longrightarrow> typing_expr d (p # ps) g e t \<Longrightarrow> typing_val d ps g (v_lamC e) (t_carr p t)"
| T_withC: "typing_inputs d ps g (t_cprod p t) \<Longrightarrow> scoped_v (length g) (v_withC v) \<Longrightarrow> typing_val d ps g v t \<Longrightarrow> tproves_i d ps p \<Longrightarrow> typing_val d ps g (v_withC v) (t_cprod p t)"
| T_rec: "typing_inputs d ps g (t_arr a b) \<Longrightarrow> scoped_v (length g) (v_fix e) \<Longrightarrow> typing_expr d ps (a # t_arr a b # g) e b \<Longrightarrow> typing_val d ps g (v_fix e) (t_arr a b)"

theorem soundness:
 "typing_expr [] [] [] e t \<Longrightarrow> safe e"
 sorry
end
