theory Task
 imports Main
begin

datatype var =
  varF nat
| varB nat


type_synonym nats = "nat \<Rightarrow> bool"
type_synonym qual = "((bool \<times> nats) \<times> nats) \<times> nats"
type_synonym Qual = qual

fun s_update where
 "s_update [] l v = []"
| "s_update (a # s) l v = (if l = length s then v # s else a # s_update s l v)"
fun indexr where
 "indexr n [] = None"
| "indexr n (a # s) = (if n = length s then Some a else indexr n s)"
fun update' where "update' None off v = None" | "update' (Some c) off v = Some (s_update c off v)"
fun supdate where
 "supdate [] l off v = []"
| "supdate (a # s) l off v = (if l = length s then update' a off v # s else a # supdate s l off v)"
fun insert' where "insert' None v = None" | "insert' (Some c) v = Some (v # c)"
fun cinsert where
 "cinsert [] l v = []"
| "cinsert (a # s) l v = (if l = length s then insert' a v # s else a # cinsert s l v)"
fun sindexr where
 "sindexr l off [] = None"
| "sindexr l off (a # s) = (if l = length s then indexr off a else sindexr l off s)"
fun indexr' where "indexr' off None = None" | "indexr' off (Some c) = indexr off c"
fun sindexr' where
 "sindexr' l off [] = None"
| "sindexr' l off (a # s) = (if l = length s then indexr' off a else sindexr' l off s)"

definition n_empty :: nats where "n_empty x = False"
definition n_one :: "nat \<Rightarrow> nats" where "n_one x y = (y = x)"
definition n_and :: "nats \<Rightarrow> nats \<Rightarrow> nats" where "n_and p q x \<longleftrightarrow> p x \<and> q x"
definition n_or :: "nats \<Rightarrow> nats \<Rightarrow> nats" where "n_or p q x \<longleftrightarrow> p x \<or> q x"
definition n_diff :: "nats \<Rightarrow> nats \<Rightarrow> nats" where "n_diff p q x \<longleftrightarrow> p x \<and> \<not> q x"
definition n_dom where "n_dom s x \<longleftrightarrow> x < length s"
definition n_dom' where "n_dom' s x \<longleftrightarrow> x < length s \<and> (case indexr x s of Some (Some a) \<Rightarrow> True | _ \<Rightarrow> False)"
definition N_sub :: "nats \<Rightarrow> nats \<Rightarrow> bool" where "N_sub p q \<longleftrightarrow> (\<forall>x. p x \<longrightarrow> q x)"
abbreviation N_lift :: "nats \<Rightarrow> nats" where "N_lift p \<equiv> p"
definition closed_Nats :: "nat \<Rightarrow> nats \<Rightarrow> bool" where "closed_Nats m p \<longleftrightarrow> (\<forall>x. p x \<longrightarrow> x < m)"

abbreviation qfresh where "qfresh q \<equiv> fst (fst (fst q))"
abbreviation qfvs where "qfvs q \<equiv> snd (fst (fst q))"
abbreviation qbvs where "qbvs q \<equiv> snd (fst q)"
abbreviation qlocs where "qlocs q \<equiv> snd q"
abbreviation mkq where "mkq b f v l \<equiv> (((b,f),v),l)"

fun qmem :: "(var + nat) \<Rightarrow> qual \<Rightarrow> bool" where
 "qmem (Inl (varF v)) d = qfvs d v"
| "qmem (Inl (varB v)) d = qbvs d v"
| "qmem (Inr l) d = qlocs d l"
definition qdom where "qdom s = mkq True n_empty n_empty (n_dom s)"
definition qdom' where "qdom' s = mkq True n_empty n_empty (n_dom' s)"
definition qor where "qor d e = mkq (qfresh d \<or> qfresh e) (n_or (qfvs d) (qfvs e)) (n_or (qbvs d) (qbvs e)) (n_or (qlocs d) (qlocs e))"
definition qand where "qand d e = mkq (qfresh d \<and> qfresh e) (n_and (qfvs d) (qfvs e)) (n_and (qbvs d) (qbvs e)) (n_and (qlocs d) (qlocs e))"
definition qdiff where "qdiff d e = mkq (qfresh d \<and> \<not> qfresh e) (n_diff (qfvs d) (qfvs e)) (n_diff (qbvs d) (qbvs e)) (n_diff (qlocs d) (qlocs e))"
definition qqplus :: "qual \<Rightarrow> qual \<Rightarrow> qual" where "qqplus d e = (if qfresh d then qor d e else d)"
definition Subq :: "Qual \<Rightarrow> Qual \<Rightarrow> bool" where
 "Subq d e \<longleftrightarrow> (qfresh d \<longrightarrow> qfresh e) \<and> N_sub (qfvs d) (qfvs e) \<and> N_sub (qbvs d) (qbvs e) \<and> N_sub (qlocs d) (qlocs e)"
definition q_empty :: qual where "q_empty = mkq False n_empty n_empty n_empty"
abbreviation Q_lift :: "qual \<Rightarrow> Qual" where "Q_lift q \<equiv> q"
definition open_qual where "open_qual k d' d = (if qbvs d k then qor (mkq (qfresh d) (qfvs d) (n_diff (qbvs d) (n_one k)) (qlocs d)) d' else d)"
definition closed_Qual where "closed_Qual b f l q \<longleftrightarrow> closed_Nats f (qfvs q) \<and> closed_Nats b (qbvs q) \<and> closed_Nats l (qlocs q)"
abbreviation q_fvar where "q_fvar x \<equiv> mkq False (n_one x) n_empty n_empty"
abbreviation q_loc where "q_loc l \<equiv> mkq False n_empty n_empty (n_one l)"

datatype ty =
  TTop
| TVar var
| TAll qual qual ty ty
| TUnit
| TFun qual qual ty ty
| TRef qual ty

datatype tm =
  ttabs tm
| ttapp tm
| tunit
| tvar var
| tabs tm
| tapp tm tm
| tloc nat nat
| tref tm
| tderef tm
| tassign tm tm
| trefat tm tm
| twithr tm tm
| twithc nat tm

datatype binding =
  bind_tm
| bind_ty


fun open_rec_tm where
  "open_rec_tm k u (ttabs t0) = (ttabs (open_rec_tm (Suc (Suc k)) u t0))"
| "open_rec_tm k u (ttapp t0) = (ttapp (open_rec_tm k u t0))"
| "open_rec_tm k u (tunit) = tunit"
| "open_rec_tm k u (tvar (varF x)) = tvar (varF x)"
| "open_rec_tm k u (tvar (varB x)) = (if (k = x) then u else (tvar (varB x)))"
| "open_rec_tm k u (tabs t0) = (tabs (open_rec_tm (Suc (Suc k)) u t0))"
| "open_rec_tm k u (tapp t1 t2) = (tapp (open_rec_tm k u t1) (open_rec_tm k u t2))"
| "open_rec_tm k u (tloc l off) = (tloc l off)"
| "open_rec_tm k u (tref t0) = (tref (open_rec_tm k u t0))"
| "open_rec_tm k u (tderef t0) = (tderef (open_rec_tm k u t0))"
| "open_rec_tm k u (tassign t1 t2) = (tassign (open_rec_tm k u t1) (open_rec_tm k u t2))"
| "open_rec_tm k u (trefat t1 t2) = (trefat (open_rec_tm k u t1) (open_rec_tm k u t2))"
| "open_rec_tm k u (twithr t1 t2) = (twithr (open_rec_tm k u t1) (open_rec_tm (Suc (Suc k)) u t2))"
| "open_rec_tm k u (twithc l t0) = (twithc l (open_rec_tm k u t0))"

fun open_rec_ty where
  "open_rec_ty k U d' (TTop) = TTop"
| "open_rec_ty k U d' (TVar (varF x)) = (TVar (varF x))"
| "open_rec_ty k U d' (TVar (varB x)) = (if (k = x) then U else (TVar (varB x)))"
| "open_rec_ty k U d' (TAll d1 d2 T1 T2) = (TAll (open_qual k d' d1) (open_qual (Suc (Suc k)) d' d2) (open_rec_ty k U d' T1) (open_rec_ty (Suc (Suc k)) U d' T2))"
| "open_rec_ty k U d' (TUnit) = TUnit"
| "open_rec_ty k U d' (TFun d1 d2 T1 T2) = (TFun (open_qual k d' d1) (open_qual (Suc (Suc k)) d' d2) (open_rec_ty k U d' T1) (open_rec_ty (Suc (Suc k)) U d' T2))"
| "open_rec_ty k U d' (TRef d T0) = (TRef (open_qual k d' d) (open_rec_ty k U d' T0))"

type_synonym tenv = "((((binding \<times> bool) \<times> ty) \<times> qual)) list"
type_synonym senvs = "(ty \<times> qual) list"
type_synonym senv = "senvs list"
type_synonym store = "(tm list option) list"

definition extends where "extends a b \<longleftrightarrow> (\<exists>xs. a = xs @ b)"

definition open_tm where "open_tm u v t = open_rec_tm 1 v (open_rec_tm 0 u t)"
definition open_tm' where
 "open_tm' e t = open_tm (tvar (varF (length e))) (tvar (varF (Suc (length e)))) t"
definition openq where "openq u v q = open_qual 1 v (open_qual 0 u q)"
definition openq' where "openq' e q = openq (q_fvar (length e)) (q_fvar (Suc (length e))) q"
definition open_ty where "open_ty U du V dv T = open_rec_ty 1 V dv (open_rec_ty 0 U du T)"
definition open_ty' where
 "open_ty' e T = open_ty (TVar (varF (length e))) (q_fvar (length e)) (TVar (varF (Suc (length e)))) (q_fvar (Suc (length e))) T"

definition not_free where "not_free v T \<longleftrightarrow> open_rec_ty v TUnit q_empty T = T"

record 'a qenv =
  qenv_q :: "'a \<Rightarrow> qual"
  qenv_qn :: "qual \<Rightarrow> nats"
  qenv_Qn :: "Qual \<Rightarrow> nats"
definition tenv_qenv :: "(((binding \<times> bool) \<times> ty) \<times> qual) qenv" where
 "tenv_qenv = \<lparr>qenv_q = snd, qenv_qn = qfvs, qenv_Qn = qfvs\<rparr>"
fun q_trans_one where
 "q_trans_one h [] q = q"
| "q_trans_one h (a # e) q = (if qenv_qn h q (length e) then qor (q_trans_one h e q) (qenv_q h a) else q_trans_one h e q)"
fun q_trans'' where
 "q_trans'' h e q 0 = q"
| "q_trans'' h e q (Suc n) = q_trans'' h e (q_trans_one h e q) n"
definition q_trans_tenv where "q_trans_tenv g q = q_trans'' tenv_qenv g q (length g)"
definition extends_2D where
 "extends_2D s' s \<longleftrightarrow> (\<forall>l c. indexr l s = Some c \<longrightarrow> (\<exists>c'. indexr l s' = Some c' \<and> extends c' c))"

definition kill_sep where "kill_sep k q \<longleftrightarrow> Subq (Q_lift (qand q k)) (Q_lift (mkq True n_empty n_empty n_empty))"
fun q_remove' :: "senv \<Rightarrow> nat \<Rightarrow> qual \<Rightarrow> nat \<Rightarrow> qual" where
 "q_remove' s k q 0 = q_empty"
| "q_remove' s k q (Suc n) = (if qlocs q n \<and> \<not> qlocs (q_loc n) k then qor (q_remove' s k q n) (q_loc n) else q_remove' s k q n)"
definition q_remove where "q_remove s k q = qor (q_remove' s k q (length s)) (mkq (qfresh q) (qfvs q) (qbvs q) n_empty)"

inductive closed_tm :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  cl_ttabs: "(closed_tm (Suc (Suc b)) f l t) \<Longrightarrow> closed_tm b f l (ttabs t)"
| cl_ttapp: "(closed_tm b f l t) \<Longrightarrow> closed_tm b f l (ttapp t)"
| cl_tsct: "closed_tm b f l tunit"
| cl_tvarb: "(x < b) \<Longrightarrow> closed_tm b f l (tvar (varB x))"
| cl_tvarf: "(x < f) \<Longrightarrow> closed_tm b f l (tvar (varF x))"
| cl_tabs: "(closed_tm (Suc (Suc b)) f l tm) \<Longrightarrow> closed_tm b f l (tabs tm)"
| cl_tapp: "(closed_tm b f l tm1) \<Longrightarrow> (closed_tm b f l tm2) \<Longrightarrow> closed_tm b f l (tapp tm1 tm2)"
| cl_tloc: "(l' < l) \<Longrightarrow> closed_tm b f l (tloc l' off')"
| cl_tref: "(closed_tm b f l tm) \<Longrightarrow> closed_tm b f l (tref tm)"
| cl_trefat: "(closed_tm b f l tm1) \<Longrightarrow> (closed_tm b f l tm2) \<Longrightarrow> closed_tm b f l (trefat tm1 tm2)"
| cl_tderef: "(closed_tm b f l tm) \<Longrightarrow> closed_tm b f l (tderef tm)"
| cl_tassign: "(closed_tm b f l tm1) \<Longrightarrow> (closed_tm b f l tm2) \<Longrightarrow> closed_tm b f l (tassign tm1 tm2)"
| cl_twithr: "(closed_tm b f l tm1) \<Longrightarrow> (closed_tm (Suc (Suc b)) f l tm2) \<Longrightarrow> closed_tm b f l (twithr tm1 tm2)"
| cl_twithc: "(l' < l) \<Longrightarrow> (closed_tm b f l t) \<Longrightarrow> closed_tm b f l (twithc l' t)"


inductive closed_ty :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ty \<Rightarrow> bool" where
  cl_TTop: "closed_ty b f l TTop"
| cl_ttvarf: "(x < f) \<Longrightarrow> closed_ty b f l (TVar (varF x))"
| cl_ttvarb: "(x < b) \<Longrightarrow> closed_ty b f l (TVar (varB x))"
| cl_TAll: "(closed_Qual b f l (Q_lift d1)) \<Longrightarrow> (closed_Qual (Suc (Suc b)) f l (Q_lift d2)) \<Longrightarrow> (closed_ty b f l T1) \<Longrightarrow> (closed_ty (Suc (Suc b)) f l T2) \<Longrightarrow> closed_ty b f l (TAll d1 d2 T1 T2)"
| cl_TUnit: "closed_ty b f l TUnit"
| cl_TRef: "(closed_ty b f l T) \<Longrightarrow> (closed_Qual b f l (Q_lift q)) \<Longrightarrow> closed_ty b f l (TRef q T)"
| cl_TFun: "(closed_Qual b f l (Q_lift d1)) \<Longrightarrow> (closed_Qual (Suc (Suc b)) f l (Q_lift d2)) \<Longrightarrow> (closed_ty b f l T1) \<Longrightarrow> (closed_ty (Suc (Suc b)) f l T2) \<Longrightarrow> closed_ty b f l (TFun d1 d2 T1 T2)"


inductive qstp :: "tenv \<Rightarrow> senv \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> bool" where
  qs_sq: "(Subq (Q_lift d1) (Q_lift d2)) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift d2)) \<Longrightarrow> qstp gam se d1 d2"
| qs_self: "((indexr f gam) = (Some (((bind_tm, True), (TFun d1 d2 T1 T2)), df))) \<Longrightarrow> (closed_Qual 0 f (length se) (Q_lift df)) \<Longrightarrow> (\<not> (qfresh df)) \<Longrightarrow> qstp gam se (qor df (((False, (n_one f)), n_empty), n_empty)) (((False, (n_one f)), n_empty), n_empty)"
| qs_self_all: "((indexr f gam) = (Some (((bind_tm, True), (TAll d1 d2 T1 T2)), df))) \<Longrightarrow> (closed_Qual 0 f (length se) (Q_lift df)) \<Longrightarrow> (\<not> (qfresh df)) \<Longrightarrow> qstp gam se (qor df (((False, (n_one f)), n_empty), n_empty)) (((False, (n_one f)), n_empty), n_empty)"
| qs_qvar: "((indexr x gam) = (Some (((bind_tm, b), U), q1))) \<Longrightarrow> (closed_ty 0 x (length se) U) \<Longrightarrow> (closed_Qual 0 x (length se) (Q_lift q1)) \<Longrightarrow> (\<not> (qfresh q1)) \<Longrightarrow> qstp gam se (((False, (n_one x)), n_empty), n_empty) q1"
| qs_qvar_ty: "((indexr x gam) = (Some (((bind_ty, b), U), q1))) \<Longrightarrow> (closed_ty 0 x (length se) U) \<Longrightarrow> (closed_Qual 0 x (length se) (Q_lift q1)) \<Longrightarrow> (\<not> (qfresh q1)) \<Longrightarrow> qstp gam se (((False, (n_one x)), n_empty), n_empty) q1"
| qs_cong: "(qstp gam se d1 d2) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift q)) \<Longrightarrow> qstp gam se (qor q d1) (qor q d2)"
| qs_trans: "(qstp gam se d1 d2) \<Longrightarrow> (qstp gam se d2 d3) \<Longrightarrow> qstp gam se d1 d3"


inductive stp :: "tenv \<Rightarrow> senv \<Rightarrow> ty \<Rightarrow> qual \<Rightarrow> ty \<Rightarrow> qual \<Rightarrow> bool" where
  s_top: "(closed_ty 0 (length gam) (length se) T) \<Longrightarrow> (qstp gam se d1 d2) \<Longrightarrow> stp gam se T d1 TTop d2"
| s_tvar_refl: "((indexr x gam) = (Some v)) \<Longrightarrow> (qstp gam se d1 d2) \<Longrightarrow> stp gam se (TVar (varF x)) d1 (TVar (varF x)) d2"
| s_tvar_trans: "((indexr x gam) = (Some (((bind_ty, False), T1), d0))) \<Longrightarrow> (closed_ty 0 0 (length se) T1) \<Longrightarrow> (stp gam se T1 d1 T2 d2) \<Longrightarrow> stp gam se (TVar (varF x)) d1 T2 d2"
| s_all: "(closed_ty 0 (length gam) (length se) (TAll d1 d2 T1 T2)) \<Longrightarrow> (closed_ty 0 (length gam) (length se) (TAll d3 d4 T3 T4)) \<Longrightarrow> (qstp gam se d5 d6) \<Longrightarrow> (stp gam se T3 d3 T1 d1) \<Longrightarrow> (stp ((((bind_ty, False), T3), d3) # ((((bind_tm, True), (TAll d1 d2 T1 T2)), (((True, n_empty), n_empty), n_empty)) # gam)) se (open_ty' gam T2) (openq' gam d2) (open_ty' gam T4) (openq' gam d4)) \<Longrightarrow> stp gam se (TAll d1 d2 T1 T2) d5 (TAll d3 d4 T3 T4) d6"
| s_base: "(qstp gam se d1 d2) \<Longrightarrow> stp gam se TUnit d1 TUnit d2"
| s_ref: "(qstp gam se d1 d2) \<Longrightarrow> (stp gam se T1 q_empty T2 q_empty) \<Longrightarrow> (stp gam se T2 q_empty T1 q_empty) \<Longrightarrow> (qstp gam se q1 q2) \<Longrightarrow> (qstp gam se q2 q1) \<Longrightarrow> stp gam se (TRef q1 T1) d1 (TRef q2 T2) d2"
| s_fun: "(closed_ty 0 (length gam) (length se) (TFun d1 d2 T1 T2)) \<Longrightarrow> (closed_ty 0 (length gam) (length se) (TFun d3 d4 T3 T4)) \<Longrightarrow> (qstp gam se d5 d6) \<Longrightarrow> (stp gam se T3 d3 T1 d1) \<Longrightarrow> (stp ((((bind_tm, False), T3), d3) # ((((bind_tm, True), (TFun d1 d2 T1 T2)), (((True, n_empty), n_empty), n_empty)) # gam)) se (open_ty' gam T2) (openq' gam d2) (open_ty' gam T4) (openq' gam d4)) \<Longrightarrow> stp gam se (TFun d1 d2 T1 T2) d5 (TFun d3 d4 T3 T4) d6"
| s_trans: "(stp gam se T1 d1 T2 d2) \<Longrightarrow> (stp gam se T2 d2 T3 d3) \<Longrightarrow> stp gam se T1 d1 T3 d3"


definition wf_senvs where
 "wf_senvs l c \<longleftrightarrow>
   (\<forall>x T q. indexr x c = Some (T,q) \<longrightarrow>
     \<not> qfresh q \<and> closed_ty 0 0 l T \<and> closed_Qual 0 0 l (Q_lift q))"
definition wf_senvc where "wf_senvc l c \<longleftrightarrow> length c > 0 \<and> wf_senvs l c"
definition wf_senv where "wf_senv s \<longleftrightarrow> (\<forall>l c. indexr l s = Some c \<longrightarrow> wf_senvc (length s) c)"

fun local_locs where
  "local_locs (ttabs t0) = (local_locs t0)"
| "local_locs (ttapp t0) = (local_locs t0)"
| "local_locs (tabs t0) = (local_locs t0)"
| "local_locs (tref t0) = (local_locs t0)"
| "local_locs (tderef t0) = (local_locs t0)"
| "local_locs (tapp t1 t2) = (qor (local_locs t1) (local_locs t2))"
| "local_locs (tassign t1 t2) = (qor (local_locs t1) (local_locs t2))"
| "local_locs (trefat t1 t2) = (qor (local_locs t1) (local_locs t2))"
| "local_locs (twithr t1 t2) = (qor (local_locs t1) (local_locs t2))"
| "local_locs (twithc l t0) = (qor (((False, n_empty), n_empty), (n_one l)) (local_locs t0))"
| "local_locs (_) = q_empty"

inductive has_type :: "tenv \<Rightarrow> qual \<Rightarrow> senv \<Rightarrow> tm \<Rightarrow> ty \<Rightarrow> qual \<Rightarrow> bool" where
  t_tabs: "(closed_tm 2 (length gam) (length se) t) \<Longrightarrow> (closed_ty 0 (length gam) (length se) (TAll d1 d2 T1 T2)) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift phi)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift (qor df (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (Subq (Q_lift df) (Q_lift phi)) \<Longrightarrow> (\<not> (qfresh df)) \<Longrightarrow> (kill_sep (local_locs t) df) \<Longrightarrow> (has_type ((((bind_ty, False), T1), d1) # ((((bind_tm, True), (TAll d1 d2 T1 T2)), df) # gam)) (qor df (qor (((False, (n_one (length gam))), n_empty), n_empty) (((False, (n_one (Suc (length gam)))), n_empty), n_empty))) se (open_tm' gam t) (open_ty' gam T2) (openq' gam d2)) \<Longrightarrow> has_type gam phi se (ttabs t) (TAll d1 d2 T1 T2) df"
| t_tapp: "(has_type gam phi se t (TAll d1 d2 T1 T2) df) \<Longrightarrow> (closed_ty 0 (length gam) (length se) T1) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift d1)) \<Longrightarrow> (Subq (Q_lift (openq q_empty q_empty d2)) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (\<not> (qfresh d1)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift phi)) \<Longrightarrow> (not_free 0 T2) \<Longrightarrow> (kill_sep (local_locs t) d1) \<Longrightarrow> (kill_sep (local_locs t) d2) \<Longrightarrow> has_type gam phi se (ttapp t) (open_ty TUnit q_empty T1 d1 T2) (openq df d1 d2)"
| t_tapp_fresh: "(has_type gam phi se t (TAll (qor (qand (q_trans_tenv gam df) (q_trans_tenv gam d1)) (((True, n_empty), n_empty), n_empty)) d2 T1 T2) df) \<Longrightarrow> (closed_ty 0 (length gam) (length se) T1) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift d1)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> ((qfresh d1) \<longrightarrow> (not_free 1 T2)) \<Longrightarrow> (not_free 0 T2) \<Longrightarrow> (Subq (Q_lift (openq q_empty q_empty d2)) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (Subq (Q_lift (qor (qand (q_trans_tenv gam d1) (q_trans_tenv gam df)) (((True, n_empty), n_empty), n_empty))) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (kill_sep (local_locs t) d1) \<Longrightarrow> (kill_sep (local_locs t) d2) \<Longrightarrow> (kill_sep (local_locs t) (qor (qand (q_trans_tenv gam d1) (q_trans_tenv gam df)) (((True, n_empty), n_empty), n_empty))) \<Longrightarrow> has_type gam phi se (ttapp t) (open_ty TUnit q_empty T1 d1 T2) (openq df d1 d2)"
| t_base: "(closed_Qual 0 (length gam) (length se) (Q_lift phi)) \<Longrightarrow> has_type gam phi se tunit TUnit q_empty"
| t_var: "((indexr x gam) = (Some (((bind_tm, b), T), d))) \<Longrightarrow> (Subq (Q_lift (((False, (n_one x)), n_empty), n_empty)) (Q_lift phi)) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift phi)) \<Longrightarrow> (closed_ty 0 x (length se) T) \<Longrightarrow> (closed_Qual 0 x (length se) (Q_lift d)) \<Longrightarrow> has_type gam phi se (tvar (varF x)) T (((False, (n_one x)), n_empty), n_empty)"
| t_abs: "(closed_tm 2 (length gam) (length se) t) \<Longrightarrow> (closed_ty 0 (length gam) (length se) (TFun d1 d2 T1 T2)) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift phi)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift (qor df (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (Subq (Q_lift df) (Q_lift phi)) \<Longrightarrow> (\<not> (qfresh df)) \<Longrightarrow> (kill_sep (local_locs t) df) \<Longrightarrow> (has_type ((((bind_tm, False), T1), d1) # ((((bind_tm, True), (TFun d1 d2 T1 T2)), df) # gam)) (qor df (qor (((False, (n_one (length gam))), n_empty), n_empty) (((False, (n_one (Suc (length gam)))), n_empty), n_empty))) se (open_tm' gam t) (open_ty' gam T2) (openq' gam d2)) \<Longrightarrow> has_type gam phi se (tabs t) (TFun d1 d2 T1 T2) df"
| t_app: "(has_type gam phi se t1 (TFun d1 d2 T1 T2) df) \<Longrightarrow> (has_type gam phid se t2 T1 d1) \<Longrightarrow> (Subq (Q_lift (openq q_empty q_empty d2)) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (\<not> (qfresh d1)) \<Longrightarrow> (not_free 0 T2) \<Longrightarrow> ((qdiff phi (local_locs t1)) = phid) \<Longrightarrow> (kill_sep (local_locs t2) df) \<Longrightarrow> (kill_sep (qor (local_locs t1) (local_locs t2)) d2) \<Longrightarrow> has_type gam phi se (tapp t1 t2) (open_ty TUnit q_empty T1 d1 T2) (openq df d1 d2)"
| t_app_fresh: "(has_type gam phi se t1 (TFun (qor (qand (q_trans_tenv gam df) (q_trans_tenv gam d1)) (((True, n_empty), n_empty), n_empty)) d2 T1 T2) df) \<Longrightarrow> (has_type gam phid se t2 T1 d1) \<Longrightarrow> ((qfresh d1) \<longrightarrow> (not_free 1 T2)) \<Longrightarrow> (not_free 0 T2) \<Longrightarrow> (Subq (Q_lift (openq q_empty q_empty d2)) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (Subq (Q_lift (qor (qand (q_trans_tenv gam d1) (q_trans_tenv gam df)) (((True, n_empty), n_empty), n_empty))) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> ((qdiff phi (local_locs t1)) = phid) \<Longrightarrow> (kill_sep (local_locs t2) df) \<Longrightarrow> (kill_sep (qor (local_locs t1) (local_locs t2)) d2) \<Longrightarrow> (kill_sep (local_locs t1) (qor (qand (q_trans_tenv gam d1) (q_trans_tenv gam df)) (((True, n_empty), n_empty), n_empty))) \<Longrightarrow> has_type gam phi se (tapp t1 t2) (open_ty TUnit q_empty T1 d1 T2) (openq df d1 d2)"
| t_loc: "(closed_Qual 0 (length gam) (length se) (Q_lift phi)) \<Longrightarrow> ((sindexr l off se) = (Some (T, q))) \<Longrightarrow> (closed_ty 0 0 (length se) T) \<Longrightarrow> (closed_Qual 0 0 (length se) (Q_lift q)) \<Longrightarrow> (Subq (Q_lift (((False, n_empty), n_empty), (n_one l))) (Q_lift phi)) \<Longrightarrow> (\<not> (qfresh q)) \<Longrightarrow> has_type gam phi se (tloc l off) (TRef q T) (((False, n_empty), n_empty), (n_one l))"
| t_ref: "(has_type gam phi se t T d1) \<Longrightarrow> (closed_ty 0 (length gam) (length se) T) \<Longrightarrow> (\<not> (qfresh d1)) \<Longrightarrow> has_type gam phi se (tref t) (TRef d1 T) (((True, n_empty), n_empty), n_empty)"
| t_refat: "(has_type gam phid se t1 T d) \<Longrightarrow> (\<not> (qfresh d)) \<Longrightarrow> (has_type gam phi se t2 (TRef d1 T1) d2) \<Longrightarrow> ((qdiff phi (local_locs t2)) = phid) \<Longrightarrow> (kill_sep (local_locs t1) d2) \<Longrightarrow> has_type gam phi se (trefat t1 t2) (TRef d T) d2"
| t_deref: "(has_type gam phi se t (TRef d1 T) d) \<Longrightarrow> (\<not> (qfresh d1)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift phi)) \<Longrightarrow> (kill_sep (local_locs t) d1) \<Longrightarrow> has_type gam phi se (tderef t) T d1"
| t_assign: "(has_type gam phi se t1 (TRef d1 T) d) \<Longrightarrow> (has_type gam phid se t2 T d1) \<Longrightarrow> (\<not> (qfresh d1)) \<Longrightarrow> ((qdiff phi (local_locs t1)) = phid) \<Longrightarrow> (kill_sep (local_locs t2) d) \<Longrightarrow> has_type gam phi se (tassign t1 t2) TUnit q_empty"
| t_sub: "(has_type gam phi se e T1 d1) \<Longrightarrow> (stp gam se T1 d1 T2 d2) \<Longrightarrow> (Subq (Q_lift d2) (Q_lift (qor phi (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (kill_sep (local_locs e) d2) \<Longrightarrow> has_type gam phi se e T2 d2"
| t_withr: "(has_type gam phi se t1 T1 d1) \<Longrightarrow> (\<not> (qfresh d1)) \<Longrightarrow> (closed_ty 0 (length gam) (length se) T2) \<Longrightarrow> (closed_Qual 0 (length gam) (length se) (Q_lift d2)) \<Longrightarrow> (closed_tm 2 (length gam) (length se) t2) \<Longrightarrow> (has_type ((((bind_tm, False), (TRef d1 T1)), (((True, n_empty), n_empty), n_empty)) # ((((bind_tm, True), TUnit), (((True, n_empty), n_empty), n_empty)) # gam)) (qor phid (((False, (n_one (Suc (length gam)))), n_empty), n_empty)) se (open_tm' gam t2) T2 d2) \<Longrightarrow> (Subq (Q_lift phid) (Q_lift phi)) \<Longrightarrow> (kill_sep (local_locs t1) phid) \<Longrightarrow> has_type gam phi se (twithr t1 t2) T2 d2"
| t_withc: "(l < (length se)) \<Longrightarrow> (has_type gam phi se t T d) \<Longrightarrow> (closed_ty 0 0 (length se) T) \<Longrightarrow> (closed_Qual 0 0 (length se) (Q_lift d)) \<Longrightarrow> (kill_sep (((False, n_empty), n_empty), (n_one l)) d) \<Longrightarrow> has_type gam phi se (twithc l t) T d"


inductive is_value :: "tm \<Rightarrow> bool" where
  value_ttabs: "is_value (ttabs t)"
| value_abs: "is_value (tabs t)"
| value_cst: "is_value tunit"
| value_loc: "is_value (tloc l off)"


inductive step :: "tm \<Rightarrow> store \<Rightarrow> tm \<Rightarrow> store \<Rightarrow> bool" where
  step_ttapp: "step (ttapp (ttabs t)) st (open_tm (ttabs t) tunit t) st"
| step_beta: "(is_value v) \<Longrightarrow> step (tapp (tabs t) v) st (open_tm (tabs t) v t) st"
| step_ref: "(is_value v) \<Longrightarrow> step (tref v) st (tloc (length st) 0) ((Some (v # [])) # st)"
| step_refat: "(is_value v) \<Longrightarrow> ((indexr l st) = (Some (Some s))) \<Longrightarrow> step (trefat v (tloc l off)) st (tloc l (length s)) (cinsert st l v)"
| step_deref: "((indexr l st) = (Some (Some s))) \<Longrightarrow> ((indexr off s) = (Some v)) \<Longrightarrow> step (tderef (tloc l off)) st v st"
| step_assign: "(l < (length st)) \<Longrightarrow> ((indexr l st) = (Some (Some s))) \<Longrightarrow> (off < (length s)) \<Longrightarrow> (is_value v) \<Longrightarrow> step (tassign (tloc l off) v) st tunit (supdate st l off v)"
| step_twithr: "(is_value v) \<Longrightarrow> step (twithr v t) st (twithc (length st) (open_tm tunit (tloc (length st) 0) t)) ((Some (v # [])) # st)"
| step_twithc: "(is_value v) \<Longrightarrow> step (twithc l v) st v (s_update st l None)"
| step_c_tapp: "(step t st t' st') \<Longrightarrow> step (ttapp t) st (ttapp t') st'"
| step_c_ref: "(step t st t' st') \<Longrightarrow> step (tref t) st (tref t') st'"
| step_c_refat_l: "(is_value t2) \<Longrightarrow> (step t1 st t1' st') \<Longrightarrow> step (trefat t1 t2) st (trefat t1' t2) st'"
| step_c_refat_r: "(step t2 st t2' st') \<Longrightarrow> step (trefat t1 t2) st (trefat t1 t2') st'"
| step_c_deref: "(step t st t' st') \<Longrightarrow> step (tderef t) st (tderef t') st'"
| step_c_app_l: "(step t1 st t1' st') \<Longrightarrow> step (tapp t1 t2) st (tapp t1' t2) st'"
| step_c_app_r: "(is_value v) \<Longrightarrow> (step t2 st t2' st') \<Longrightarrow> step (tapp v t2) st (tapp v t2') st'"
| step_c_assign_l: "(step t1 st t1' st') \<Longrightarrow> step (tassign t1 t2) st (tassign t1' t2) st'"
| step_c_assign_r: "(is_value v) \<Longrightarrow> (step t2 st t2' st') \<Longrightarrow> step (tassign v t2) st (tassign v t2') st'"
| step_c_twithr_l: "(step t1 st t1' st') \<Longrightarrow> step (twithr t1 t2) st (twithr t1' t2) st'"
| step_c_twithc: "(step t st t' st') \<Longrightarrow> step (twithc l t) st (twithc l t') st'"


inductive vtp :: "senv \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> tm \<Rightarrow> ty \<Rightarrow> qual \<Rightarrow> bool" where
  vtp_tabs: "(closed_tm 2 0 (length se) t) \<Longrightarrow> (closed_ty 0 0 (length se) (TAll d3 d4 T3 T4)) \<Longrightarrow> (closed_ty 0 0 (length se) (TAll d1 d2 T1 T2)) \<Longrightarrow> (has_type ((((bind_ty, False), T1), d1) # ((((bind_tm, True), (TAll d1 d2 T1 T2)), df1) # [])) (qor df1 (qor (((False, (n_one 0)), n_empty), n_empty) (((False, (n_one 1)), n_empty), n_empty))) se (open_tm' ([] :: tenv) t) (open_ty' ([] :: tenv) T2) (openq' ([] :: tenv) d2)) \<Longrightarrow> (stp [] se T3 d3 T1 d1) \<Longrightarrow> (qstp [] se df1 df2) \<Longrightarrow> (stp ((((bind_ty, False), T3), d3) # ((((bind_tm, True), (TAll d1 d2 T1 T2)), (((True, n_empty), n_empty), n_empty)) # [])) se (open_ty' ([] :: tenv) T2) (openq' ([] :: tenv) d2) (open_ty' ([] :: tenv) T4) (openq' ([] :: tenv) d4)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift (qor df1 (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (\<not> (qfresh df1)) \<Longrightarrow> (kill_sep killed df2) \<Longrightarrow> (kill_sep (local_locs t) df2) \<Longrightarrow> vtp se killed phi (ttabs t) (TAll d3 d4 T3 T4) df2"
| vtp_base: "(closed_Qual 0 0 (length se) (Q_lift d)) \<Longrightarrow> (kill_sep killed d) \<Longrightarrow> vtp se killed phi tunit TUnit d"
| vtp_loc: "(closed_Qual 0 0 (length se) (Q_lift d)) \<Longrightarrow> (closed_ty 0 0 (length se) T) \<Longrightarrow> (closed_Qual 0 0 (length se) (Q_lift q1)) \<Longrightarrow> (closed_Qual 0 0 (length se) (Q_lift q2)) \<Longrightarrow> (qmem (Inr l) phi) \<Longrightarrow> ((sindexr l off se) = (Some (T, q1))) \<Longrightarrow> (stp [] se T q_empty U q_empty) \<Longrightarrow> (stp [] se U q_empty T q_empty) \<Longrightarrow> (qstp [] se (((False, n_empty), n_empty), (n_one l)) d) \<Longrightarrow> (\<not> (qfresh q1)) \<Longrightarrow> (qstp [] se q1 q2) \<Longrightarrow> (qstp [] se q2 q1) \<Longrightarrow> (kill_sep killed d) \<Longrightarrow> vtp se killed phi (tloc l off) (TRef q2 U) d"
| vtp_abs: "(closed_tm 2 0 (length se) t) \<Longrightarrow> (closed_Qual 0 0 (length se) (Q_lift df2)) \<Longrightarrow> (closed_ty 0 0 (length se) (TFun d3 d4 T3 T4)) \<Longrightarrow> (closed_ty 0 0 (length se) (TFun d1 d2 T1 T2)) \<Longrightarrow> (has_type ((((bind_tm, False), T1), d1) # ((((bind_tm, True), (TFun d1 d2 T1 T2)), df1) # [])) (qor df1 (qor (((False, (n_one 0)), n_empty), n_empty) (((False, (n_one 1)), n_empty), n_empty))) se (open_tm' ([] :: tenv) t) (open_ty' ([] :: tenv) T2) (openq' ([] :: tenv) d2)) \<Longrightarrow> (stp [] se T3 d3 T1 d1) \<Longrightarrow> (qstp [] se df1 df2) \<Longrightarrow> (stp ((((bind_tm, False), T3), d3) # ((((bind_tm, True), (TFun d1 d2 T1 T2)), (((True, n_empty), n_empty), n_empty)) # [])) se (open_ty' ([] :: tenv) T2) (openq' ([] :: tenv) d2) (open_ty' ([] :: tenv) T4) (openq' ([] :: tenv) d4)) \<Longrightarrow> (Subq (Q_lift d1) (Q_lift (qor df1 (((True, n_empty), n_empty), n_empty)))) \<Longrightarrow> (\<not> (qfresh df1)) \<Longrightarrow> (kill_sep killed df2) \<Longrightarrow> (kill_sep (local_locs t) df2) \<Longrightarrow> vtp se killed phi (tabs t) (TFun d3 d4 T3 T4) df2"
| vtp_top: "(vtp se killed phi t T d) \<Longrightarrow> vtp se killed phi t TTop d"


inductive disjointq :: "senv \<Rightarrow> senv \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> bool" where
  disj_bot: "disjointq se se' q q_empty"
| disj_loc: "(closed_ty 0 0 (length se) T) \<Longrightarrow> (closed_Qual 0 0 (length se) (Q_lift q)) \<Longrightarrow> (\<not> (qfresh q)) \<Longrightarrow> (se' = (((T, q) # []) # se)) \<Longrightarrow> disjointq se se' q' (((False, n_empty), n_empty), (n_one (length se)))"


fun wf_step where
  "wf_step (ttabs t1) = ((local_locs t1) = q_empty)"
| "wf_step (tabs t1) = ((local_locs t1) = q_empty)"
| "wf_step (tapp t1 t2) = ((wf_step t1) \<and> ((wf_step t2) \<and> ((is_value t1) \<or> ((local_locs t2) = q_empty))))"
| "wf_step (tassign t1 t2) = ((wf_step t1) \<and> ((wf_step t2) \<and> ((is_value t1) \<or> ((local_locs t2) = q_empty))))"
| "wf_step (trefat t1 t2) = ((wf_step t1) \<and> ((wf_step t2) \<and> (((local_locs t1) = q_empty) \<or> (is_value t2))))"
| "wf_step (twithr t1 t2) = ((wf_step t1) \<and> ((wf_step t2) \<and> ((local_locs t2) = q_empty)))"
| "wf_step (ttapp t1) = (wf_step t1)"
| "wf_step (tref t1) = (wf_step t1)"
| "wf_step (tderef t1) = (wf_step t1)"
| "wf_step (twithc _ t1) = (wf_step t1)"
| "wf_step (_) = True"

definition CtxOK :: "tenv \<Rightarrow> qual \<Rightarrow> senv \<Rightarrow> qual \<Rightarrow> store \<Rightarrow> bool" where
 "CtxOK g p s k st \<longleftrightarrow>
   Subq (Q_lift (qdom' st)) (Q_lift (qdom s)) \<and> length st = length s \<and>
   Subq (Q_lift p) (Q_lift (qdom s)) \<and> closed_Qual 0 0 (length s) (Q_lift k) \<and> kill_sep k p \<and>
   (\<forall>l off cty T q.
     (qmem (Inr l) k \<longrightarrow> indexr l st = Some None) \<and>
     (\<not> qmem (Inr l) k \<longrightarrow> qmem (Inr l) p \<longrightarrow> indexr l s = Some cty \<longrightarrow>
       (\<exists>ctm. (indexr l st = Some (Some ctm) \<and> length cty = length ctm) \<and>
         (indexr off cty = Some (T,q) \<longrightarrow>
           (\<exists>v. indexr off ctm = Some v \<and> is_value v \<and> (Subq (Q_lift q) (Q_lift p) \<longrightarrow> vtp s k p v T q))))))"

definition wf_store where
 "wf_store st \<longleftrightarrow> (\<forall>l off v. sindexr' l off st = Some v \<longrightarrow> wf_step v \<and> is_value v)"

inductive envUpdate :: "senv \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> senv \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> bool" where
  env_phi: "(extends_2D se' se) \<Longrightarrow> ((length se') = (length se)) \<Longrightarrow> envUpdate se phi killed LC se' phi killed"
| env_fresh: "(kill_sep killed q) \<Longrightarrow> envUpdate se phi killed LC (((T, q) # []) # se) (qor phi (((False, n_empty), n_empty), (n_one (length se)))) killed"
| env_kill: "(l < (length se)) \<Longrightarrow> (qmem (Inr l) LC) \<Longrightarrow> envUpdate se phi killed LC se (q_remove se l phi) (qor killed (((False, n_empty), n_empty), (n_one l)))"


inductive preserve :: "tenv \<Rightarrow> senv \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> qual \<Rightarrow> tm \<Rightarrow> ty \<Rightarrow> qual \<Rightarrow> store \<Rightarrow> bool" where
  Preserve: "(extends_2D se' se) \<Longrightarrow> (envUpdate se phi killed LC se' phi' killed') \<Longrightarrow> (Subq (Q_lift d') (Q_lift phi')) \<Longrightarrow> (wf_senv se') \<Longrightarrow> (CtxOK gam phi' se' killed' st') \<Longrightarrow> (disjointq se se' d d') \<Longrightarrow> (has_type gam phi' se' t' T (qqplus d d')) \<Longrightarrow> (wf_store st') \<Longrightarrow> (wf_step t') \<Longrightarrow> preserve gam se killed phi LC t' T d st'"



theorem type_safety:
 "has_type [] p s t T d \<Longrightarrow> wf_senv s \<Longrightarrow> wf_step t \<Longrightarrow>
   is_value t \<or> (\<forall>st. CtxOK [] p s k st \<longrightarrow> wf_store st \<longrightarrow>
    (\<exists>t' st'. step t st t' st' \<and> preserve [] s k p (local_locs t) t' T d st'))"
 sorry
end
