theory Task
 imports Main
begin

typedecl base
type_synonym concrete_qua = base
typedecl label

datatype qua =
 qua_base base
| qua_bvar nat
| qua_fvar nat
| qua_meet qua qua
| qua_join qua qua
| qua_negate qua

datatype ftype =
 typ_top
| typ_int
| typ_bvar nat
| typ_fvar nat
| typ_arrow qtyp qtyp
| typ_all ftype qtyp
| typ_qall qua qtyp
| typ_sum qtyp qtyp
| typ_pair qtyp qtyp
| typ_ref qtyp
and qtyp =
 qtyp_qtyp qua ftype

datatype etrm =
 exp_int qua int
| exp_bvar nat
| exp_fvar nat
| exp_abs qua qtyp etrm
| exp_app etrm etrm
| exp_tabs qua ftype etrm
| exp_tapp etrm ftype
| exp_qabs qua qua etrm
| exp_qapp etrm qua
| exp_let etrm etrm
| exp_inl qua etrm
| exp_inr qua etrm
| exp_case etrm etrm etrm
| exp_pair qua etrm etrm
| exp_first etrm
| exp_second etrm
| exp_ref qua etrm
| exp_ref_label qua label
| exp_deref etrm
| exp_set_ref etrm etrm
| exp_upqual qua etrm
| exp_check qua etrm
| exp_without qua etrm
| exp_do base
| exp_if0 etrm etrm etrm

locale qual_lattice =
 fixes ord :: "base \<Rightarrow> base \<Rightarrow> bool"
   and meet join :: "base \<Rightarrow> base \<Rightarrow> base" and hi lo :: base
   and negate :: "base \<Rightarrow> base"
 assumes refl: "ord x x" and antisym: "ord x y \<Longrightarrow> ord y x \<Longrightarrow> x=y"
   and trans: "ord x y \<Longrightarrow> ord y z \<Longrightarrow> ord x z"
   and mcomm: "meet x y=meet y x" and massoc: "meet (meet x y) z=meet x (meet y z)"
   and mabs: "meet x (join x y)=x" and midem: "meet x x=x"
   and jcomm: "join x y=join y x" and jassoc: "join (join x y) z=join x (join y z)"
   and jabs: "join x (meet x y)=x" and jidem: "join x x=x"
   and mt: "meet x hi=x" and mb: "meet x lo=lo" and jt: "join x hi=hi" and jb: "join x lo=x"
   and nontrivial: "hi \<noteq> lo"
   and meet_consistent: "ord x y \<longleftrightarrow> x=meet x y"
   and join_consistent: "ord x y \<longleftrightarrow> y=join x y"
   and distrib: "meet a (join b c)=join (meet a b) (meet a c)"
   and neg_lo: "meet a (negate a)=lo" and neg_hi: "join a (negate a)=hi"
begin
fun concretize where
 "concretize (qua_base b)=Some b"
| "concretize (qua_bvar i)=None" | "concretize (qua_fvar x)=None"
| "concretize (qua_join a b)=(case (concretize a,concretize b) of (Some x,Some y) \<Rightarrow> Some (join x y) | _ \<Rightarrow> None)"
| "concretize (qua_meet a b)=(case (concretize a,concretize b) of (Some x,Some y) \<Rightarrow> Some (meet x y) | _ \<Rightarrow> None)"
| "concretize (qua_negate q)=map_option negate (concretize q)"
abbreviation abstractize where "abstractize s \<equiv> qua_base s"

fun open_qq_rec :: "nat \<Rightarrow> qua \<Rightarrow> qua \<Rightarrow> qua" where
 "open_qq_rec K R (qua_base b) = (qua_base b)"
| "open_qq_rec K R (qua_bvar J) = (if (K = J) then R else (qua_bvar J))"
| "open_qq_rec K R (qua_fvar X) = (qua_fvar X)"
| "open_qq_rec K R (qua_meet Q1 Q2) = (qua_meet (open_qq_rec K R Q1) (open_qq_rec K R Q2))"
| "open_qq_rec K R (qua_join Q1 Q2) = (qua_join (open_qq_rec K R Q1) (open_qq_rec K R Q2))"
| "open_qq_rec K R (qua_negate Q1) = (qua_negate (open_qq_rec K R Q1))"

fun open_tt_rec :: "nat \<Rightarrow> ftype \<Rightarrow> ftype \<Rightarrow> ftype" and open_tqt_rec :: "nat \<Rightarrow> ftype \<Rightarrow> qtyp \<Rightarrow> qtyp" where
 "open_tt_rec K U (typ_top) = (typ_top)"
| "open_tt_rec K U (typ_int) = (typ_int)"
| "open_tt_rec K U (typ_bvar J) = (if K = J then U else (typ_bvar J))"
| "open_tt_rec K U (typ_fvar X) = (typ_fvar X)"
| "open_tt_rec K U (typ_arrow T1 T2) = (typ_arrow (open_tqt_rec K U T1) (open_tqt_rec (Suc K) U T2))"
| "open_tt_rec K U (typ_all T1 T2) = (typ_all (open_tt_rec K U T1) (open_tqt_rec (Suc K) U T2))"
| "open_tt_rec K U (typ_qall Q T) = (typ_qall Q (open_tqt_rec (Suc K) U T))"
| "open_tt_rec K U (typ_sum T1 T2) = (typ_sum (open_tqt_rec K U T1) (open_tqt_rec K U T2))"
| "open_tt_rec K U (typ_pair T1 T2) = (typ_pair (open_tqt_rec K U T1) (open_tqt_rec K U T2))"
| "open_tt_rec K U (typ_ref T1) = (typ_ref (open_tqt_rec K U T1))"
| "open_tqt_rec K U (qtyp_qtyp Q T) = (qtyp_qtyp Q (open_tt_rec K U T))"

fun open_qt_rec :: "nat \<Rightarrow> qua \<Rightarrow> ftype \<Rightarrow> ftype" and open_qqt_rec :: "nat \<Rightarrow> qua \<Rightarrow> qtyp \<Rightarrow> qtyp" where
 "open_qt_rec K R (typ_top) = (typ_top)"
| "open_qt_rec K R (typ_int) = (typ_int)"
| "open_qt_rec K R (typ_bvar J) = (typ_bvar J)"
| "open_qt_rec K R (typ_fvar X) = (typ_fvar X)"
| "open_qt_rec K R (typ_arrow T1 T2) = (typ_arrow (open_qqt_rec K R T1) (open_qqt_rec (Suc K) R T2))"
| "open_qt_rec K R (typ_all T1 T2) = (typ_all (open_qt_rec K R T1) (open_qqt_rec (Suc K) R T2))"
| "open_qt_rec K R (typ_qall Q T) = (typ_qall (open_qq_rec K R Q) (open_qqt_rec (Suc K) R T))"
| "open_qt_rec K R (typ_sum T1 T2) = (typ_sum (open_qqt_rec K R T1) (open_qqt_rec K R T2))"
| "open_qt_rec K R (typ_pair T1 T2) = (typ_pair (open_qqt_rec K R T1) (open_qqt_rec K R T2))"
| "open_qt_rec K R (typ_ref T1) = (typ_ref (open_qqt_rec K R T1))"
| "open_qqt_rec K R (qtyp_qtyp Q T) = (qtyp_qtyp (open_qq_rec K R Q) (open_qt_rec K R T))"

fun open_te_rec :: "nat \<Rightarrow> ftype \<Rightarrow> etrm \<Rightarrow> etrm" where
 "open_te_rec K U (exp_int Q i) = (exp_int Q i)"
| "open_te_rec K U (exp_bvar i) = (exp_bvar i)"
| "open_te_rec K U (exp_fvar x) = (exp_fvar x)"
| "open_te_rec K U (exp_abs P V e1) = (exp_abs P (open_tqt_rec K U V) (open_te_rec (Suc K) U e1))"
| "open_te_rec K U (exp_app e1 e2) = (exp_app (open_te_rec K U e1) (open_te_rec K U e2))"
| "open_te_rec K U (exp_tabs P V e1) = (exp_tabs P (open_tt_rec K U V) (open_te_rec (Suc K) U e1))"
| "open_te_rec K U (exp_tapp e1 V) = (exp_tapp (open_te_rec K U e1) (open_tt_rec K U V))"
| "open_te_rec K U (exp_qabs P Q e1) = (exp_qabs P Q (open_te_rec (Suc K) U e1))"
| "open_te_rec K U (exp_qapp e1 Q) = (exp_qapp (open_te_rec K U e1) Q)"
| "open_te_rec K U (exp_let e1 e2) = (exp_let (open_te_rec K U e1) (open_te_rec (Suc K) U e2))"
| "open_te_rec K U (exp_inl P e1) = (exp_inl P (open_te_rec K U e1))"
| "open_te_rec K U (exp_inr P e2) = (exp_inr P (open_te_rec K U e2))"
| "open_te_rec K U (exp_case e1 e2 e3) = (exp_case (open_te_rec K U e1) (open_te_rec (Suc K) U e2) (open_te_rec (Suc K) U e3))"
| "open_te_rec K U (exp_pair R e1 e2) = (exp_pair R (open_te_rec K U e1) (open_te_rec K U e2))"
| "open_te_rec K U (exp_first e1) = (exp_first (open_te_rec K U e1))"
| "open_te_rec K U (exp_second e2) = (exp_second (open_te_rec K U e2))"
| "open_te_rec K U (exp_ref P e1) = (exp_ref P (open_te_rec K U e1))"
| "open_te_rec K U (exp_ref_label P l) = (exp_ref_label P l)"
| "open_te_rec K U (exp_deref e1) = (exp_deref (open_te_rec K U e1))"
| "open_te_rec K U (exp_set_ref e1 e2) = (exp_set_ref (open_te_rec K U e1) (open_te_rec K U e2))"
| "open_te_rec K U (exp_check P e1) = (exp_check P (open_te_rec K U e1))"
| "open_te_rec K U (exp_upqual P e1) = (exp_upqual P (open_te_rec K U e1))"
| "open_te_rec K U (exp_without P e1) = (exp_without P (open_te_rec K U e1))"
| "open_te_rec K U (exp_do b) = (exp_do b)"
| "open_te_rec K U (exp_if0 e1 e2 e3) = (exp_if0 (open_te_rec K U e1) (open_te_rec K U e2) (open_te_rec K U e3))"

fun open_qe_rec :: "nat \<Rightarrow> qua \<Rightarrow> etrm \<Rightarrow> etrm" where
 "open_qe_rec K R (exp_int P i) = (exp_int (open_qq_rec K R P) i)"
| "open_qe_rec K R (exp_bvar i) = (exp_bvar i)"
| "open_qe_rec K R (exp_fvar x) = (exp_fvar x)"
| "open_qe_rec K R (exp_abs P V e1) = (exp_abs (open_qq_rec K R P) (open_qqt_rec K R V) (open_qe_rec (Suc K) R e1))"
| "open_qe_rec K R (exp_app e1 e2) = (exp_app (open_qe_rec K R e1) (open_qe_rec K R e2))"
| "open_qe_rec K R (exp_tabs P V e1) = (exp_tabs (open_qq_rec K R P) (open_qt_rec K R V) (open_qe_rec (Suc K) R e1))"
| "open_qe_rec K R (exp_tapp e1 V) = (exp_tapp (open_qe_rec K R e1) (open_qt_rec K R V))"
| "open_qe_rec K R (exp_qabs P Q e1) = (exp_qabs (open_qq_rec K R P) (open_qq_rec K R Q) (open_qe_rec (Suc K) R e1))"
| "open_qe_rec K R (exp_qapp e1 Q) = (exp_qapp (open_qe_rec K R e1) (open_qq_rec K R Q))"
| "open_qe_rec K R (exp_let e1 e2) = (exp_let (open_qe_rec K R e1) (open_qe_rec (Suc K) R e2))"
| "open_qe_rec K R (exp_inl P e1) = (exp_inl (open_qq_rec K R P) (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_inr P e2) = (exp_inr (open_qq_rec K R P) (open_qe_rec K R e2))"
| "open_qe_rec K R (exp_case e1 e2 e3) = (exp_case (open_qe_rec K R e1) (open_qe_rec (Suc K) R e2) (open_qe_rec (Suc K) R e3))"
| "open_qe_rec K R (exp_pair P e1 e2) = (exp_pair (open_qq_rec K R P) (open_qe_rec K R e1) (open_qe_rec K R e2))"
| "open_qe_rec K R (exp_first e1) = (exp_first (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_second e2) = (exp_second (open_qe_rec K R e2))"
| "open_qe_rec K R (exp_ref P e1) = (exp_ref (open_qq_rec K R P) (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_ref_label P l) = (exp_ref_label (open_qq_rec K R P) l)"
| "open_qe_rec K R (exp_deref e1) = (exp_deref (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_set_ref e1 e2) = (exp_set_ref (open_qe_rec K R e1) (open_qe_rec K R e2))"
| "open_qe_rec K R (exp_check P e1) = (exp_check (open_qq_rec K R P) (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_upqual P e1) = (exp_upqual (open_qq_rec K R P) (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_without P e1) = (exp_without (open_qq_rec K R P) (open_qe_rec K R e1))"
| "open_qe_rec K R (exp_do b) = (exp_do b)"
| "open_qe_rec K R (exp_if0 e1 e2 e3) = (exp_if0 (open_qe_rec K R e1) (open_qe_rec K R e2) (open_qe_rec K R e3))"

fun open_ee_rec :: "nat \<Rightarrow> etrm \<Rightarrow> etrm \<Rightarrow> etrm" where
 "open_ee_rec k f (exp_int P i) = (exp_int P i)"
| "open_ee_rec k f (exp_bvar i) = (if k = i then f else (exp_bvar i))"
| "open_ee_rec k f (exp_fvar x) = (exp_fvar x)"
| "open_ee_rec k f (exp_abs P V e1) = (exp_abs P V (open_ee_rec (Suc k) f e1))"
| "open_ee_rec k f (exp_app e1 e2) = (exp_app (open_ee_rec k f e1) (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_tabs P V e1) = (exp_tabs P V (open_ee_rec (Suc k) f e1))"
| "open_ee_rec k f (exp_tapp e1 V) = (exp_tapp (open_ee_rec k f e1) V)"
| "open_ee_rec k f (exp_qabs P Q e1) = (exp_qabs P Q (open_ee_rec (Suc k) f e1))"
| "open_ee_rec k f (exp_qapp e1 Q) = (exp_qapp (open_ee_rec k f e1) Q)"
| "open_ee_rec k f (exp_let e1 e2) = (exp_let (open_ee_rec k f e1) (open_ee_rec (Suc k) f e2))"
| "open_ee_rec k f (exp_inl P e1) = (exp_inl P (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_inr P e2) = (exp_inr P (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_case e1 e2 e3) = (exp_case (open_ee_rec k f e1) (open_ee_rec (Suc k) f e2) (open_ee_rec (Suc k) f e3))"
| "open_ee_rec k f (exp_pair P e1 e2) = (exp_pair P (open_ee_rec k f e1) (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_first e1) = (exp_first (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_second e2) = (exp_second (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_ref P e1) = (exp_ref P (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_ref_label P l) = (exp_ref_label P l)"
| "open_ee_rec k f (exp_deref e1) = (exp_deref (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_set_ref e1 e2) = (exp_set_ref (open_ee_rec k f e1) (open_ee_rec k f e2))"
| "open_ee_rec k f (exp_check P e1) = (exp_check P (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_upqual P e1) = (exp_upqual P (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_without P e1) = (exp_without P (open_ee_rec k f e1))"
| "open_ee_rec k f (exp_do b) = (exp_do b)"
| "open_ee_rec k f (exp_if0 e1 e2 e3) = (exp_if0 (open_ee_rec k f e1) (open_ee_rec k f e2) (open_ee_rec k f e3))"
abbreviation open_te where "open_te e U \<equiv> open_te_rec 0 U e"
abbreviation open_ee where "open_ee e1 e2 \<equiv> open_ee_rec 0 e2 e1"
abbreviation open_qe where "open_qe e R \<equiv> open_qe_rec 0 R e"
abbreviation open_qqt where "open_qqt T R \<equiv> open_qqt_rec 0 R T"
abbreviation open_tqt where "open_tqt T R \<equiv> open_tqt_rec 0 R T"

inductive qual :: "qua \<Rightarrow> bool" where
 qual_base: "qual (qua_base b)"
| qual_fvar: "qual (qua_fvar X)"
| qual_meet: "qual Q1 \<Longrightarrow> qual Q2 \<Longrightarrow> qual (qua_meet Q1 Q2)"
| qual_join: "qual Q1 \<Longrightarrow> qual Q2 \<Longrightarrow> qual (qua_join Q1 Q2)"
| qual_negate: "qual Q1 \<Longrightarrow> qual (qua_negate Q1)"

inductive local_type :: "ftype \<Rightarrow> bool" and qtype :: "qtyp \<Rightarrow> bool" where
 type_top: "local_type typ_top"
| type_int: "local_type typ_int"
| type_var: "local_type (typ_fvar X)"
| type_arrow: "qtype T1 \<Longrightarrow> qtype T2 \<Longrightarrow> local_type (typ_arrow T1 T2)"
| type_all: "local_type T1 \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> qtype (open_tqt T2 (typ_fvar X))) \<Longrightarrow> local_type (typ_all T1 T2)"
| type_qall: "qual Q \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> qtype (open_qqt T (qua_fvar X))) \<Longrightarrow> local_type (typ_qall Q T)"
| type_sum: "qtype T1 \<Longrightarrow> qtype T2 \<Longrightarrow> local_type (typ_sum T1 T2)"
| type_pair: "qtype T1 \<Longrightarrow> qtype T2 \<Longrightarrow> local_type (typ_pair T1 T2)"
| qtype_qtyp: "qual Q \<Longrightarrow> local_type T \<Longrightarrow> qtype (qtyp_qtyp Q T)"

inductive expr :: "etrm \<Rightarrow> bool" where
 expr_int: "qual P \<Longrightarrow> expr (exp_int P i)"
| expr_var: "expr (exp_fvar x)"
| expr_abs: "qual P \<Longrightarrow> qtype T \<Longrightarrow> qual P \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> expr (open_ee e1 (exp_fvar x))) \<Longrightarrow> expr (exp_abs P T e1)"
| expr_app: "expr e1 \<Longrightarrow> expr e2 \<Longrightarrow> expr (exp_app e1 e2)"
| expr_tabs: "qual P \<Longrightarrow> local_type T \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> expr (open_te e1 (typ_fvar X))) \<Longrightarrow> expr (exp_tabs P T e1)"
| expr_tapp: "expr e1 \<Longrightarrow> local_type V \<Longrightarrow> expr (exp_tapp e1 V)"
| expr_qabs: "qual P \<Longrightarrow> qual Q \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> expr (open_qe e1 (qua_fvar X))) \<Longrightarrow> expr (exp_qabs P Q e1)"
| expr_qapp: "expr e1 \<Longrightarrow> qual Q \<Longrightarrow> expr (exp_qapp e1 Q)"
| expr_let: "expr e1 \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> expr (open_ee e2 (exp_fvar x))) \<Longrightarrow> expr (exp_let e1 e2)"
| expr_inl: "qual P \<Longrightarrow> expr e1 \<Longrightarrow> expr (exp_inl P e1)"
| expr_inr: "qual P \<Longrightarrow> expr e1 \<Longrightarrow> expr (exp_inr P e1)"
| expr_case: "expr e1 \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> expr (open_ee e2 (exp_fvar x))) \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> expr (open_ee e3 (exp_fvar x))) \<Longrightarrow> expr (exp_case e1 e2 e3)"
| expr_pair: "qual P \<Longrightarrow> expr e1 \<Longrightarrow> expr e2 \<Longrightarrow> expr (exp_pair P e1 e2)"
| expr_first: "expr e1 \<Longrightarrow> expr (exp_first e1)"
| expr_second: "expr e1 \<Longrightarrow> expr (exp_second e1)"
| expr_upqual: "qual P \<Longrightarrow> expr e1 \<Longrightarrow> expr (exp_upqual P e1)"
| expr_check: "qual P \<Longrightarrow> expr e1 \<Longrightarrow> expr (exp_check P e1)"
| expr_without: "qual P \<Longrightarrow> expr e1 \<Longrightarrow> expr (exp_without P e1)"
| expr_do: "expr (exp_do b)"
| expr_if0: "expr e1 \<Longrightarrow> expr e2 \<Longrightarrow> expr e3 \<Longrightarrow> expr (exp_if0 e1 e2 e3)"

datatype binding =
 bind_sub ftype
| bind_typ qtyp
| bind_qua qua
type_synonym env = "(nat \<times> binding) list"
abbreviation binds where "binds x v g \<equiv> (x,v) \<in> set g"

inductive wf_qua :: "env \<Rightarrow> qua \<Rightarrow> bool" where
 wf_qua_base: "wf_qua E (qua_base b)"
| wf_qua_fvar: "binds X (bind_qua R) E \<Longrightarrow> wf_qua E (qua_fvar X)"
| wf_qua_meet: "wf_qua E Q1 \<Longrightarrow> wf_qua E Q2 \<Longrightarrow> wf_qua E (qua_meet Q1 Q2)"
| wf_qua_join: "wf_qua E Q1 \<Longrightarrow> wf_qua E Q2 \<Longrightarrow> wf_qua E (qua_join Q1 Q2)"
| wf_qua_negate: "wf_qua E Q1 \<Longrightarrow> wf_qua E (qua_negate Q1)"

inductive wf_typ :: "env \<Rightarrow> ftype \<Rightarrow> bool" and wf_qtyp :: "env \<Rightarrow> qtyp \<Rightarrow> bool" where
 wf_typ_top: "wf_typ E typ_top"
| wf_typ_int: "wf_typ E typ_int"
| wf_typ_var: "binds X (bind_sub U) E \<Longrightarrow> wf_typ E (typ_fvar X)"
| wf_typ_arrow: "wf_qtyp E T1 \<Longrightarrow> wf_qtyp E T2 \<Longrightarrow> wf_typ E (typ_arrow T1 T2)"
| wf_typ_all: "wf_typ E T1 \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> wf_qtyp ((X,bind_sub T1) # E) (open_tqt T2 (typ_fvar X))) \<Longrightarrow> wf_typ E (typ_all T1 T2)"
| wf_typ_qall: "wf_qua E T1 \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> wf_qtyp ((X,bind_qua T1) # E) (open_qqt T2 (qua_fvar X))) \<Longrightarrow> wf_typ E (typ_qall T1 T2)"
| wf_typ_sum: "wf_qtyp E T1 \<Longrightarrow> wf_qtyp E T2 \<Longrightarrow> wf_typ E (typ_sum T1 T2)"
| wf_typ_pair: "wf_qtyp E T1 \<Longrightarrow> wf_qtyp E T2 \<Longrightarrow> wf_typ E (typ_pair T1 T2)"
| wf_qtyp_qtyp: "wf_qua E Q \<Longrightarrow> wf_typ E T \<Longrightarrow> wf_qtyp E (qtyp_qtyp Q T)"

inductive wf_env :: "env \<Rightarrow> bool" where
 wf_env_empty: "wf_env []"
| wf_env_sub: "wf_env E \<Longrightarrow> wf_typ E T \<Longrightarrow> X \<notin> fst ` set E \<Longrightarrow> wf_env ((X,bind_sub T) # E)"
| wf_env_typ: "wf_env E \<Longrightarrow> wf_qtyp E T \<Longrightarrow> x \<notin> fst ` set E \<Longrightarrow> wf_env ((x,bind_typ T) # E)"
| wf_env_qua: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> X \<notin> fst ` set E \<Longrightarrow> wf_env ((X,bind_qua Q) # E)"

inductive subqual :: "env \<Rightarrow> qua \<Rightarrow> qua \<Rightarrow> bool" where
 subqual_top: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> subqual E Q (qua_base hi)"
| subqual_bot: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> subqual E (qua_base lo) Q"
| subqual_eval_elim: "subqual E Q Q' \<Longrightarrow> concretize Q' = Some b \<Longrightarrow> subqual E (qua_base b) R \<Longrightarrow> subqual E Q R"
| subqual_eval_intro: "subqual E Q' R \<Longrightarrow> concretize Q' = Some b \<Longrightarrow> subqual E Q (qua_base b) \<Longrightarrow> subqual E Q R"
| subqual_lift_elem: "wf_env E \<Longrightarrow> ord b1 b2 \<Longrightarrow> subqual E (qua_base b1) (qua_base b2)"
| subqual_refl_qvar: "wf_env E \<Longrightarrow> wf_qua E (qua_fvar X) \<Longrightarrow> subqual E (qua_fvar X) (qua_fvar X)"
| subqual_trans_qvar: "binds X (bind_qua R) E \<Longrightarrow> subqual E R Q \<Longrightarrow> subqual E (qua_fvar X) Q"
| subqual_join_inl: "subqual E Q R1 \<Longrightarrow> wf_qua E R2 \<Longrightarrow> subqual E Q (qua_join R1 R2)"
| subqual_join_inr: "wf_qua E R1 \<Longrightarrow> subqual E Q R2 \<Longrightarrow> subqual E Q (qua_join R1 R2)"
| subqual_join_elim: "subqual E R1 Q \<Longrightarrow> subqual E R2 Q \<Longrightarrow> subqual E (qua_join R1 R2) Q"
| subqual_meet_eliml: "subqual E R1 Q \<Longrightarrow> wf_qua E R2 \<Longrightarrow> subqual E (qua_meet R1 R2) Q"
| subqual_meet_elimr: "wf_qua E R1 \<Longrightarrow> subqual E R2 Q \<Longrightarrow> subqual E (qua_meet R1 R2) Q"
| subqual_meet_intro: "subqual E Q R1 \<Longrightarrow> subqual E Q R2 \<Longrightarrow> subqual E Q (qua_meet R1 R2)"
| subqual_dist: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> wf_qua E R \<Longrightarrow> wf_qua E S \<Longrightarrow> subqual E (qua_meet Q (qua_join R S)) (qua_join (qua_meet Q R) (qua_meet Q S))"
| subqual_trans: "subqual E Q R \<Longrightarrow> subqual E R S \<Longrightarrow> subqual E Q S"
| subqual_negate_intro: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> subqual E (qua_base hi) (qua_join Q (qua_negate Q))"
| subqual_negate_elim: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> subqual E (qua_meet Q (qua_negate Q)) (qua_base lo)"
| subqual_refl_negate: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> subqual E (qua_negate Q) (qua_negate Q)"

inductive sub :: "env \<Rightarrow> ftype \<Rightarrow> ftype \<Rightarrow> bool" and subqtype :: "env \<Rightarrow> qtyp \<Rightarrow> qtyp \<Rightarrow> bool" where
 sub_top: "wf_env E \<Longrightarrow> wf_typ E S \<Longrightarrow> sub E S typ_top"
| sub_refl_int: "wf_env E \<Longrightarrow> sub E typ_int typ_int"
| sub_refl_tvar: "wf_env E \<Longrightarrow> wf_typ E (typ_fvar X) \<Longrightarrow> sub E (typ_fvar X) (typ_fvar X)"
| sub_trans_tvar: "binds X (bind_sub U) E \<Longrightarrow> sub E U T \<Longrightarrow> sub E (typ_fvar X) T"
| sub_arrow: "subqtype E T1 S1 \<Longrightarrow> subqtype E S2 T2 \<Longrightarrow> sub E (typ_arrow S1 S2) (typ_arrow T1 T2)"
| sub_all: "sub E T1 S1 \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> subqtype ((X,bind_sub T1) # E) (open_tqt S2 (typ_fvar X)) (open_tqt T2 (typ_fvar X))) \<Longrightarrow> sub E (typ_all S1 S2) (typ_all T1 T2)"
| sub_qall: "subqual E T1 S1 \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> subqtype ((X,bind_qua T1) # E) (open_qqt S2 (qua_fvar X)) (open_qqt T2 (qua_fvar X))) \<Longrightarrow> sub E (typ_qall S1 S2) (typ_qall T1 T2)"
| sub_sum: "subqtype E S1 T1 \<Longrightarrow> subqtype E S2 T2 \<Longrightarrow> sub E (typ_sum S1 S2) (typ_sum T1 T2)"
| sub_pair: "subqtype E S1 T1 \<Longrightarrow> subqtype E S2 T2 \<Longrightarrow> sub E (typ_pair S1 S2) (typ_pair T1 T2)"
| sub_qtyp_qtyp: "subqual E Q1 Q2 \<Longrightarrow> sub E T1 T2 \<Longrightarrow> subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2)"

inductive typing :: "env \<Rightarrow> qua \<Rightarrow> etrm \<Rightarrow> qtyp \<Rightarrow> bool" where
 typing_int: "wf_env E \<Longrightarrow> wf_qua E P \<Longrightarrow> typing E (qua_base lo) (exp_int P i) (qtyp_qtyp P typ_int)"
| typing_var: "wf_env E \<Longrightarrow> binds x (bind_typ T) E \<Longrightarrow> typing E (qua_base lo) (exp_fvar x) T"
| typing_abs: "(\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ V) # E) P (open_ee e1 (exp_fvar x)) T1) \<Longrightarrow> typing E (qua_base lo) (exp_abs P V e1) (qtyp_qtyp P (typ_arrow V T1))"
| typing_app: "typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) \<Longrightarrow> typing E Q e2 T1 \<Longrightarrow> typing E Q (exp_app e1 e2) T2"
| typing_tabs: "(\<forall>X. X \<notin> set L \<longrightarrow> typing ((X,bind_sub V) # E) P (open_te e1 (typ_fvar X)) (open_tqt T1 (typ_fvar X))) \<Longrightarrow> typing E (qua_base lo) (exp_tabs P V e1) (qtyp_qtyp P (typ_all V T1))"
| typing_tapp: "typing E Q e1 (qtyp_qtyp Q (typ_all T1 T2)) \<Longrightarrow> sub E T T1 \<Longrightarrow> typing E Q (exp_tapp e1 T) (open_tqt T2 T)"
| typing_qabs: "wf_qua E P \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> typing ((X,bind_qua Q) # E) P (open_qe e1 (qua_fvar X)) (open_qqt T1 (qua_fvar X))) \<Longrightarrow> typing E (qua_base lo) (exp_qabs P Q e1) (qtyp_qtyp P (typ_qall Q T1))"
| typing_qapp: "typing E Q e1 (qtyp_qtyp Q (typ_qall Q1 T)) \<Longrightarrow> subqual E Q Q1 \<Longrightarrow> typing E Q (exp_qapp e1 Q) (open_qqt T Q)"
| typing_sub: "typing E Q e S \<Longrightarrow> subqtype E S T \<Longrightarrow> typing E Q e T"
| typing_subqual: "typing E Q e T \<Longrightarrow> subqual E Q R \<Longrightarrow> typing E R e T"
| typing_let: "typing E Q e1 T1 \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ T1) # E) Q (open_ee e2 (exp_fvar x)) T2) \<Longrightarrow> typing E Q (exp_let e1 e2) T2"
| typing_inl: "wf_qua E P \<Longrightarrow> typing E Q e1 T1 \<Longrightarrow> wf_qtyp E T2 \<Longrightarrow> typing E Q (exp_inl P e1) (qtyp_qtyp P (typ_sum T1 T2))"
| typing_inr: "wf_qua E P \<Longrightarrow> typing E Q e1 T2 \<Longrightarrow> wf_qtyp E T1 \<Longrightarrow> typing E Q (exp_inr P e1) (qtyp_qtyp P (typ_sum T1 T2))"
| typing_case: "typing E Q e1 (qtyp_qtyp P (typ_sum T1 T2)) \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ T1) # E) Q (open_ee e2 (exp_fvar x)) T) \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ T2) # E) Q (open_ee e3 (exp_fvar x)) T) \<Longrightarrow> typing E Q (exp_case e1 e2 e3) T"
| typing_pair: "wf_qua E P \<Longrightarrow> typing E Q e1 T1 \<Longrightarrow> typing E Q e2 T2 \<Longrightarrow> typing E Q (exp_pair P e1 e2) (qtyp_qtyp P (typ_pair T1 T2))"
| typing_first: "typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) \<Longrightarrow> typing E Q (exp_first e) T1"
| typing_second: "typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) \<Longrightarrow> typing E Q (exp_second e) T2"
| typing_upqual: "typing E R e (qtyp_qtyp Q T) \<Longrightarrow> subqual E Q P \<Longrightarrow> typing E R (exp_upqual P e) (qtyp_qtyp P T)"
| typing_check: "typing E R e (qtyp_qtyp Q T) \<Longrightarrow> subqual E Q P \<Longrightarrow> typing E R (exp_check P e) (qtyp_qtyp Q T)"
| typing_without: "typing E R e (qtyp_qtyp Q T) \<Longrightarrow> subqual E R (qua_negate P) \<Longrightarrow> typing E R (exp_without P e) (qtyp_qtyp Q T)"
| typing_do: "wf_env E \<Longrightarrow> typing E (qua_base b) (exp_do b) (qtyp_qtyp (qua_base lo) typ_int)"
| typing_if0: "typing E R e1 (qtyp_qtyp Q typ_int) \<Longrightarrow> typing E R e2 T \<Longrightarrow> typing E R e3 T \<Longrightarrow> typing E R (exp_if0 e1 e2 e3) T"

inductive is_value :: "etrm \<Rightarrow> bool" where
 value_int: "qual P \<Longrightarrow> is_value (exp_int P x)"
| value_abs: "expr (exp_abs P T e1) \<Longrightarrow> is_value (exp_abs P T e1)"
| value_tabs: "expr (exp_tabs P T e1) \<Longrightarrow> is_value (exp_tabs P T e1)"
| value_qabs: "expr (exp_qabs P Q e1) \<Longrightarrow> is_value (exp_qabs P Q e1)"
| value_inl: "qual P \<Longrightarrow> is_value e1 \<Longrightarrow> is_value (exp_inl P e1)"
| value_inr: "qual P \<Longrightarrow> is_value e1 \<Longrightarrow> is_value (exp_inr P e1)"
| value_pair: "qual P \<Longrightarrow> is_value e1 \<Longrightarrow> is_value e2 \<Longrightarrow> is_value (exp_pair P e1 e2)"

datatype frame = frame_abs etrm
| frame_app etrm
| frame_tabs ftype
| frame_qabs qua
| frame_let etrm
| frame_inl qua
| frame_inr qua
| frame_case etrm etrm
| frame_pair_1 qua etrm
| frame_pair_2 qua etrm
| frame_first
| frame_second
| frame_upqual qua
| frame_check qua
| frame_without base
| frame_barrier base
| frame_if0 etrm etrm
type_synonym ctx = "frame list"

inductive typing_ctx :: "env \<Rightarrow> qua \<Rightarrow> ctx \<Rightarrow> qtyp \<Rightarrow> qtyp \<Rightarrow> bool" where
 typing_ctx_done: "wf_env E \<Longrightarrow> wf_qua E Q \<Longrightarrow> wf_qtyp E T \<Longrightarrow> typing_ctx E Q [] T T"
| typing_ctx_abs: "typing_ctx E Q c T2 U \<Longrightarrow> typing E Q e1 T1 \<Longrightarrow> typing_ctx E Q (frame_abs e1 # c) (qtyp_qtyp Q (typ_arrow T1 T2)) U"
| typing_ctx_app: "typing_ctx E Q c T2 U \<Longrightarrow> is_value e1 \<Longrightarrow> typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) \<Longrightarrow> typing_ctx E Q (frame_app e1 # c) T1 U"
| typing_ctx_tabs: "typing_ctx E Q c (open_tqt T2 T1') U \<Longrightarrow> sub E T1' T1 \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> wf_qtyp ((X,bind_sub T1) # E) (open_tqt T2 (typ_fvar X))) \<Longrightarrow> typing_ctx E Q (frame_tabs T1' # c) (qtyp_qtyp Q (typ_all T1 T2)) U"
| typing_ctx_qabs: "typing_ctx E Q c (open_qqt T2 R') U \<Longrightarrow> subqual E R' R \<Longrightarrow> (\<forall>X. X \<notin> set L \<longrightarrow> wf_qtyp ((X,bind_qua R) # E) (open_qqt T2 (qua_fvar X))) \<Longrightarrow> typing_ctx E Q (frame_qabs R' # c) (qtyp_qtyp Q (typ_qall R T2)) U"
| typing_ctx_let: "typing_ctx E Q c T2 U \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ T1) # E) Q (open_ee e1 (exp_fvar x)) T2) \<Longrightarrow> typing_ctx E Q (frame_let e1 # c) T1 U"
| typing_ctx_inl: "typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)) U \<Longrightarrow> typing_ctx E Q (frame_inl P # c) T1 U"
| typing_ctx_inr: "typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)) U \<Longrightarrow> typing_ctx E Q (frame_inr P # c) T2 U"
| typing_ctx_case: "wf_qua E P \<Longrightarrow> typing_ctx E Q c T U \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ T1) # E) Q (open_ee e2 (exp_fvar x)) T) \<Longrightarrow> (\<forall>x. x \<notin> set L \<longrightarrow> typing ((x,bind_typ T2) # E) Q (open_ee e3 (exp_fvar x)) T) \<Longrightarrow> typing_ctx E Q (frame_case e2 e3 # c) (qtyp_qtyp P (typ_sum T1 T2)) U"
| typing_ctx_pair_1: "wf_qua E P \<Longrightarrow> typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) U \<Longrightarrow> typing E Q e T2 \<Longrightarrow> typing_ctx E Q (frame_pair_1 P e # c) T1 U"
| typing_ctx_pair_2: "wf_qua E P \<Longrightarrow> typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) U \<Longrightarrow> is_value v \<Longrightarrow> typing E Q v T1 \<Longrightarrow> typing_ctx E Q (frame_pair_2 P v # c) T2 U"
| typing_ctx_first: "wf_qua E P \<Longrightarrow> typing_ctx E Q c T1 U \<Longrightarrow> wf_qtyp E T2 \<Longrightarrow> typing_ctx E Q (frame_first # c) (qtyp_qtyp P (typ_pair T1 T2)) U"
| typing_ctx_second: "wf_qua E P \<Longrightarrow> typing_ctx E Q c T2 U \<Longrightarrow> wf_qtyp E T1 \<Longrightarrow> typing_ctx E Q (frame_second # c) (qtyp_qtyp P (typ_pair T1 T2)) U"
| typing_ctx_barrier: "typing_ctx E Q c T U \<Longrightarrow> (concretize Q) = Some s \<Longrightarrow> ord t s \<Longrightarrow> typing_ctx E (abstractize t) (frame_barrier t # c) T U"
| typing_ctx_upqual: "typing_ctx E Q c (qtyp_qtyp P T) U \<Longrightarrow> typing_ctx E Q (frame_upqual P # c) (qtyp_qtyp P T) U"
| typing_ctx_check: "wf_qua E R \<Longrightarrow> typing_ctx E Q c (qtyp_qtyp P T) U \<Longrightarrow> typing_ctx E Q (frame_check R # c) (qtyp_qtyp (qua_meet P R) T) U"
| typing_ctx_sub: "typing_ctx E Q c T U \<Longrightarrow> subqtype E S T \<Longrightarrow> typing_ctx E Q c S U"
| typing_ctx_subqual: "typing_ctx E Q c T U \<Longrightarrow> subqual E R Q \<Longrightarrow> typing_ctx E R c T U"
| typing_ctx_without: "typing_ctx E Q c T U \<Longrightarrow> typing_ctx E (qua_meet (abstractize (negate t)) Q) (frame_without t # c) T U"
| typing_ctx_if0: "wf_qua E Q \<Longrightarrow> typing_ctx E R c T U \<Longrightarrow> typing E R e2 T \<Longrightarrow> typing E R e3 T \<Longrightarrow> typing_ctx E R (frame_if0 e2 e3 # c) (qtyp_qtyp Q typ_int) U"
datatype state = state_step etrm ctx

inductive typing_state :: "env \<Rightarrow> state \<Rightarrow> qtyp \<Rightarrow> bool" where
 typing_step: "typing E Q e T \<Longrightarrow> typing_ctx E Q c T U \<Longrightarrow> typing_state E  (state_step (e) (c)) U"

inductive barrier_compatible :: "ctx \<Rightarrow> concrete_qua \<Rightarrow> bool" where
 barrier_compatible_done: "barrier_compatible [] s"
| barrier_compatible_frame: "barrier_compatible c s \<Longrightarrow> ord s t \<Longrightarrow> barrier_compatible (frame_barrier t # c) s"
| barrier_compatible_without: "barrier_compatible c s \<Longrightarrow> ord s (negate t) \<Longrightarrow> barrier_compatible (frame_without t # c) s"
| barrier_compatible_other: "barrier_compatible c s \<Longrightarrow> (\<forall>t. f \<noteq> frame_barrier t) \<Longrightarrow> (\<forall>t. f \<noteq> frame_without t) \<Longrightarrow> barrier_compatible (f # c) s"

inductive step :: "state \<Rightarrow> state \<Rightarrow> bool" where
 step_barrier: "is_value e \<Longrightarrow> step (state_step (e) (frame_barrier s # k))  (state_step (e) (k)) "
| step_app_1: "step (state_step ((exp_app e1 e2)) (k))   (state_step (e1) (frame_abs e2 # k)) "
| step_app_2: "is_value v \<Longrightarrow> step (state_step (v) (frame_abs e2 # k))   (state_step (e2) (frame_app v # k)) "
| step_tapp: "step (state_step ((exp_tapp e1 T)) (k))   (state_step (e1) (frame_tabs T # k)) "
| step_qapp: "step (state_step ((exp_qapp e1 Q)) (k))   (state_step (e1) (frame_qabs Q # k)) "
| step_let: "step (state_step ((exp_let e1 e2)) (k))   (state_step (e1) (frame_let e2 # k)) "
| step_inl: "step (state_step ((exp_inl P e1)) (k))   (state_step (e1) (frame_inl P # k)) "
| step_inr: "step (state_step ((exp_inr P e1)) (k))   (state_step (e1) (frame_inr P # k)) "
| step_case: "step (state_step ((exp_case e1 e2 e3)) (k))   (state_step (e1) (frame_case e2 e3 # k)) "
| step_pair_1: "step (state_step ((exp_pair P e1 e2)) (k))   (state_step (e1) (frame_pair_1 P e2 # k)) "
| step_pair_2: "is_value v \<Longrightarrow> step (state_step (v) (frame_pair_1 P e2 # k))   (state_step (e2) (frame_pair_2 P v # k)) "
| step_first: "step (state_step ((exp_first e1)) (k))   (state_step (e1) (frame_first # k)) "
| step_second: "step (state_step ((exp_second e1)) (k))   (state_step (e1) (frame_second # k)) "
| step_app_abs: "is_value e2 \<Longrightarrow> concretize Q = Some t \<Longrightarrow> barrier_compatible k t \<Longrightarrow> step (state_step (e2) (frame_app (exp_abs Q V e1) # k))   (state_step ((open_ee e1 e2)) (frame_barrier t # k)) "
| step_app_tabs: "local_type V \<Longrightarrow> concretize P = Some t \<Longrightarrow> barrier_compatible k t \<Longrightarrow> step (state_step ((exp_tabs P T e1)) (frame_tabs V # k))   (state_step ((open_te e1 V)) (frame_barrier t # k)) "
| step_app_qabs: "qual R \<Longrightarrow> concretize P = Some t \<Longrightarrow> barrier_compatible k t \<Longrightarrow> step (state_step ((exp_qabs P Q e1)) (frame_qabs R # k))   (state_step ((open_qe e1 R)) (frame_barrier t # k)) "
| step_let_value: "is_value v1 \<Longrightarrow> step (state_step (v1) (frame_let e2 # k))   (state_step ((open_ee e2 v1)) (k)) "
| step_case_inl: "is_value v1 \<Longrightarrow> step (state_step ((exp_inl P v1)) (frame_case e2 e3 # k))   (state_step ((open_ee e2 v1)) (k)) "
| step_case_inr: "is_value v1 \<Longrightarrow> step (state_step ((exp_inr P v1)) (frame_case e2 e3 # k))   (state_step ((open_ee e3 v1)) (k)) "
| step_first_pair: "is_value v1 \<Longrightarrow> is_value v2 \<Longrightarrow> step (state_step ((exp_pair P v1 v2)) (frame_first # k))   (state_step (v1) (k)) "
| step_second_pair: "is_value v1 \<Longrightarrow> is_value v2 \<Longrightarrow> step (state_step ((exp_pair P v1 v2)) (frame_second # k))   (state_step (v2) (k)) "
| step_make_inl: "is_value v1 \<Longrightarrow> step (state_step (v1) (frame_inl P # k))   (state_step ((exp_inl P v1)) (k)) "
| step_make_inr: "is_value v1 \<Longrightarrow> step (state_step (v1) (frame_inr P # k))   (state_step ((exp_inr P v1)) (k)) "
| step_make_pair: "is_value v2 \<Longrightarrow> is_value v1 \<Longrightarrow> step (state_step (v2) (frame_pair_2 P v1 # k))   (state_step ((exp_pair P v1 v2)) (k)) "
| step_upqual_1: "step  (state_step ((exp_upqual P e1)) (k))   (state_step (e1) ((frame_upqual P # k))) "
| step_upqual_int: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_int Q z)) (frame_upqual P # k))   (state_step ((exp_int P z)) (k)) "
| step_upqual_abs: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_abs Q V e1)) (frame_upqual P # k))   (state_step ((exp_abs P V e1)) (k)) "
| step_upqual_tabs: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_tabs Q V e1)) (frame_upqual P # k))   (state_step ((exp_tabs P V e1)) (k)) "
| step_upqual_qabs: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_qabs Q V e1)) (frame_upqual P # k))   (state_step ((exp_qabs P V e1)) (k)) "
| step_upqual_inl: "is_value v1 \<Longrightarrow> concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_inl Q v1)) (frame_upqual P # k))   (state_step ((exp_inl P v1)) (k)) "
| step_upqual_inr: "is_value v1 \<Longrightarrow> concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_inr Q v1)) (frame_upqual P # k))   (state_step ((exp_inr P v1)) (k)) "
| step_upqual_pair: "is_value v1 \<Longrightarrow> is_value v2 \<Longrightarrow> ord cQ cP \<Longrightarrow> concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> step  (state_step ((exp_pair Q v1 v2)) (frame_upqual P # k))   (state_step ((exp_pair P v1 v2)) (k)) "
| step_check_1: "step  (state_step ((exp_check P e1)) (k))   (state_step (e1) ((frame_check P # k))) "
| step_check_int: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_int Q z)) (frame_check P # k))   (state_step ((exp_int Q z)) (k)) "
| step_check_abs: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_abs Q V e1)) (frame_check P # k))   (state_step ((exp_abs Q V e1)) (k)) "
| step_check_tabs: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_tabs Q V e1)) (frame_check P # k))   (state_step ((exp_tabs Q V e1)) (k)) "
| step_check_qabs: "concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_qabs Q V e1)) (frame_check P # k))   (state_step ((exp_qabs Q V e1)) (k)) "
| step_check_inl: "is_value v1 \<Longrightarrow> concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_inl Q v1)) (frame_check P # k))   (state_step ((exp_inl Q v1)) (k)) "
| step_check_inr: "is_value v1 \<Longrightarrow> concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> ord cQ cP \<Longrightarrow> step  (state_step ((exp_inr Q v1)) (frame_check P # k))   (state_step ((exp_inr Q v1)) (k)) "
| step_check_pair: "is_value v1 \<Longrightarrow> is_value v2 \<Longrightarrow> concretize P = Some cP \<Longrightarrow> concretize Q = Some cQ \<Longrightarrow> step  (state_step ((exp_pair Q v1 v2)) (frame_check P # k))   (state_step ((exp_pair Q v1 v2)) (k)) "
| step_without: "concretize Q = Some t \<Longrightarrow> step (state_step (exp_without Q e1) (k))   (state_step (e1) (frame_without t # k)) "
| step_elim_without: "is_value e \<Longrightarrow> step (state_step (e) (frame_without s # k))  (state_step (e) (k)) "
| step_do: "barrier_compatible k b \<Longrightarrow> step  (state_step (exp_do b) (k))  (state_step ((exp_int (qua_base lo) 42)) (k)) "
| step_if0: "step  (state_step ((exp_if0 e1 e2 e3)) (k))   (state_step (e1) (frame_if0 e2 e3 # k)) "
| step_if0_zero: "step  (state_step ((exp_int Q 0)) (frame_if0 e2 e3 # k))   (state_step (e2) (k)) "
| step_if0_nonzero: "(n\<noteq>0) \<Longrightarrow> step  (state_step ((exp_int Q n)) (frame_if0 e2 e3 # k))   (state_step (e3) (k)) "

inductive done_state :: "state \<Rightarrow> bool" where
 done_value: "is_value v \<Longrightarrow> done_state (state_step v [])"

theorem preservation:
 "typing_state E s U \<Longrightarrow> step s s' \<Longrightarrow> typing_state E s' U"
 sorry
theorem progress:
 "typing_state [] s U \<Longrightarrow> done_state s \<or> (\<exists>s'. step s s')"
 sorry
end
end
