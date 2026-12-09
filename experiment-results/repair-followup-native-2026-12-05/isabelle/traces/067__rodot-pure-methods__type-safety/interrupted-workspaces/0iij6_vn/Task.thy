theory Task
  imports Rodot_Typing
begin
inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"


text \<open>
  The semantic values describe the permanent signatures of allocations. Fields
  may change contents, but their signatures, as well as function and method
  contracts, stay fixed.
\<close>

datatype signature_value =
    Signature_Other
  | Signature_Fun "typ" "typ" "var \<Rightarrow> signature_value"
  | Signature_Obj "typ" "var \<Rightarrow> signature_value"

type_synonym valuation = "var \<Rightarrow> signature_value"
type_synonym type_model = "bool \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> typ \<Rightarrow> signature_value \<Rightarrow> bool"

abbreviation no_bound :: valuation where "no_bound \<equiv> (\<lambda>_. Signature_Other)"

fun aval :: "valuation \<Rightarrow> valuation \<Rightarrow> avar \<Rightarrow> signature_value" where
  "aval E B (avar_f x) = E x"
| "aval E B (avar_b n) = B n"

fun declaration_label :: "dec \<Rightarrow> label" where
  "declaration_label (dec_typ a S T) = label_typ a"
| "declaration_label (dec_fld a S T) = label_fld a"
| "declaration_label (dec_met a C S T) = label_met a"

fun signature_decl :: "typ \<Rightarrow> label \<Rightarrow> dec option" where
  "signature_decl (typ_and S (typ_rcd d)) a =
     (if declaration_label d = a then Some d else signature_decl S a)"
| "signature_decl (typ_rcd d) a = (if declaration_label d = a then Some d else None)"
| "signature_decl _ _ = None"

definition model_le :: "type_model set \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> typ \<Rightarrow>
    valuation \<Rightarrow> valuation \<Rightarrow> typ \<Rightarrow> bool" where
  "model_le K E B S F C T \<longleftrightarrow> (\<forall>P\<in>K. \<forall>i v. P i E B S v \<longrightarrow> P i F C T v)"

inductive realizes :: "bool \<Rightarrow> type_model set \<Rightarrow> type_model set \<Rightarrow> type_model"
  for b K L where
    top: "realizes b K L i E B typ_top v"
  | nocap: "b \<Longrightarrow> realizes b K L True E B typ_nocap v"
  | inter: "realizes b K L i E B S v \<Longrightarrow> realizes b K L i E B T v \<Longrightarrow>
      realizes b K L i E B (typ_and S T) v"
  | union_left: "realizes b K L i E B S v \<Longrightarrow> realizes b K L i E B (typ_or S T) v"
  | union_right: "realizes b K L i E B T v \<Longrightarrow> realizes b K L i E B (typ_or S T) v"
  | recursive_shape: "(\<And>j. realizes b K L j E (case_nat v B) T v) \<Longrightarrow> realizes b K L False E B (typ_bnd T) v"
  | recursive_test: "realizes b K L True E B (typ_bnd T) v"
  | member_test: "realizes b K L True E B (typ_rcd (dec_typ (typ_label_normal a) S T)) v"
  | field_test: "realizes b K L True E B (typ_rcd (dec_fld a S T)) v"
  | function_test: "realizes b K L True E B (typ_fun S T) v"
  | method_test: "realizes b K L True E B (typ_rcd (dec_met a C S T)) v"
  | capability: "(b \<and> \<not> i) \<or> (\<forall>P\<in>L. \<forall>w j v. \<not> P j E (case_nat w B) S v) \<Longrightarrow>
      realizes b K L i E B (typ_rcd (dec_typ (typ_label_refcap a) S T)) v"
  | selection: "aval E B x = Signature_Obj A F \<Longrightarrow>
      signature_decl A (label_typ (typ_label_normal a)) = Some (dec_typ (typ_label_normal a) U U) \<Longrightarrow>
      realizes b K L i F (case_nat (aval E B z) (case_nat (Signature_Obj A F) no_bound)) U v \<Longrightarrow>
      realizes b K L i E B (typ_sel x (typ_label_normal a) z) v"
  | member: "signature_decl A (label_typ (typ_label_normal a)) = Some (dec_typ (typ_label_normal a) U U) \<Longrightarrow>
      (\<And>w. model_le L E (case_nat w B) S F (case_nat w (case_nat (Signature_Obj A F) no_bound)) U) \<Longrightarrow>
      (\<And>w. model_le L F (case_nat w (case_nat (Signature_Obj A F) no_bound)) U E (case_nat w B) T) \<Longrightarrow>
      realizes b K L False E B (typ_rcd (dec_typ (typ_label_normal a) S T)) (Signature_Obj A F)"
  | field: "signature_decl A (label_fld a) = Some (dec_fld a U U) \<Longrightarrow>
      model_le K E B S F (case_nat (Signature_Obj A F) no_bound) U \<Longrightarrow>
      model_le K F (case_nat (Signature_Obj A F) no_bound) U E B T \<Longrightarrow>
      realizes b K L False E B (typ_rcd (dec_fld a S T)) (Signature_Obj A F)"
  | function_shape: "(\<And>P w. P \<in> K \<Longrightarrow> (\<forall>i. P i E B S w) \<Longrightarrow>
         (\<forall>i. P i F no_bound U w) \<and> (\<forall>i v. P i F (case_nat w no_bound) V v \<longrightarrow> P i E (case_nat w B) T v)) \<Longrightarrow>
      realizes b K L False E B (typ_fun S T) (Signature_Fun U V F)"
  | method_shape: "signature_decl A (label_met a) = Some (dec_met a C' S' T') \<Longrightarrow>
      (\<And>P w. P \<in> K \<Longrightarrow> (\<forall>i. P i E B S w) \<Longrightarrow>
         (\<forall>i. P i E (case_nat w B) C (Signature_Obj A F)) \<Longrightarrow>
         (\<forall>i. P i F (case_nat (Signature_Obj A F) no_bound) S' w) \<and>
         (\<forall>i. P i F (case_nat w (case_nat (Signature_Obj A F) no_bound)) C' (Signature_Obj A F)) \<and>
         (\<forall>i v. P i F (case_nat w (case_nat (Signature_Obj A F) (case_nat (Signature_Obj A F) no_bound))) T' v
           \<longrightarrow> P i E (case_nat w (case_nat (Signature_Obj A F) B)) T v)) \<Longrightarrow>
      realizes b K L False E B (typ_rcd (dec_met a C S T)) (Signature_Obj A F)"

primrec depth_history :: "bool \<Rightarrow> type_model set \<Rightarrow> type_model set \<Rightarrow> nat \<Rightarrow> type_model set" where
  "depth_history b K L 0 = L"
| "depth_history b K L (Suc d) = insert (realizes b K (depth_history b K L d)) (depth_history b K L d)"

definition at_depth where "at_depth b K L d = realizes b K (depth_history b K L d)"
definition fully where "fully b K L i E B T v \<longleftrightarrow> (\<forall>d. at_depth b K L d i E B T v)"

primrec time_history :: "bool \<Rightarrow> nat \<Rightarrow> type_model set \<times> type_model set" where
  "time_history b 0 = ({}, {})"
| "time_history b (Suc n) =
     (case time_history b n of (K,L) \<Rightarrow>
        (insert (fully b K L) K, range (at_depth b K L) \<union> L))"

definition sem_at where "sem_at b n d = (case time_history b n of (K,L) \<Rightarrow> at_depth b K L d)"
definition sem_val where "sem_val b n i E B T v \<longleftrightarrow> (\<forall>d. sem_at b n d i E B T v)"
abbreviation value_has where "value_has b n E B T v \<equiv> (\<forall>i. sem_val b n i E B T v)"

lemma at_depth_history:
  "depth_history b K L d = L \<union> at_depth b K L ` {..<d}"
  by (induction d) (auto simp: at_depth_def lessThan_Suc)

lemma time_history_sem:
  "time_history b n = (sem_val b ` {..<n}, {P. \<exists>m<n. \<exists>d. P = sem_at b m d})"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain X Y where H: "time_history b n = (X,Y)" by (cases "time_history b n") auto
  have full: "fully b X Y = sem_val b n"
    by (rule ext)+ (simp add: fully_def sem_val_def sem_at_def H)
  have depth: "at_depth b X Y = sem_at b n"
    by (rule ext) (simp add: sem_at_def H)
  from Suc.IH H have "X = sem_val b ` {..<n}" "Y = {P. \<exists>m<n. \<exists>d. P = sem_at b m d}"
    by auto
  then show ?case unfolding time_history.simps H prod.case full depth lessThan_Suc
    by (auto simp: less_Suc_eq)
qed

lemma sem_at_unfold:
  "sem_at b n d = realizes b (sem_val b ` {..<n})
    {P. \<exists>m j. (m < n \<or> (m = n \<and> j < d)) \<and> P = sem_at b m j}"
proof -
  obtain X Y where H: "time_history b n = (X,Y)" by (cases "time_history b n") auto
  have depth: "at_depth b X Y = sem_at b n"
    by (rule ext) (simp add: sem_at_def H)
  from H time_history_sem[of b n]
  have X: "X = sem_val b ` {..<n}" and Y: "Y = {P. \<exists>m<n. \<exists>d. P = sem_at b m d}" by auto
  have "depth_history b X Y d = {P. \<exists>m j. (m < n \<or> (m = n \<and> j < d)) \<and> P = sem_at b m j}"
    unfolding at_depth_history depth Y by auto
  then show ?thesis unfolding sem_at_def H prod.case at_depth_def using X by simp
qed

lemma realizes_mono:
  assumes "realizes b K L i E B T v" "K' \<subseteq> K" "L' \<subseteq> L"
  shows "realizes b K' L' i E B T v"
  using assms
  by (induction rule: realizes.induct) (auto intro!: realizes.intros simp: model_le_def; blast dest: subsetD)

lemma sem_at_time_mono:
  assumes "m \<le> n" "sem_at b n d i E B T v"
  shows "sem_at b m d i E B T v"
proof -
  have K: "sem_val b ` {..<m} \<subseteq> sem_val b ` {..<n}"
    using assms(1) by (auto dest: less_le_trans)
  have L: "{P. \<exists>k j. (k < m \<or> (k = m \<and> j < d)) \<and> P = sem_at b k j}
       \<subseteq> {P. \<exists>k j. (k < n \<or> (k = n \<and> j < d)) \<and> P = sem_at b k j}"
    using assms(1) by (blast intro: less_le_trans le_neq_implies_less)
  show ?thesis
    apply (subst sem_at_unfold)
    apply (rule realizes_mono[OF _ K L])
    using assms(2) by (subst (asm) sem_at_unfold)
qed

lemma sem_val_time_mono:
  "m \<le> n \<Longrightarrow> sem_val b n i E B T v \<Longrightarrow> sem_val b m i E B T v"
  unfolding sem_val_def by (meson sem_at_time_mono)

inductive related_typ :: "typ \<Rightarrow> typ \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> bool"
  and related_dec :: "dec \<Rightarrow> dec \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> valuation \<Rightarrow> bool"
where
  top: "related_typ typ_top typ_top E B F C"
| bot: "related_typ typ_bot typ_bot E B F C"
| nocap: "related_typ typ_nocap typ_nocap E B F C"
| inter: "related_typ S S' E B F C \<Longrightarrow> related_typ T T' E B F C \<Longrightarrow>
    related_typ (typ_and S T) (typ_and S' T') E B F C"
| union: "related_typ S S' E B F C \<Longrightarrow> related_typ T T' E B F C \<Longrightarrow>
    related_typ (typ_or S T) (typ_or S' T') E B F C"
| sel: "aval E B x = aval F C x' \<Longrightarrow> aval E B z = aval F C z' \<Longrightarrow>
    related_typ (typ_sel x a z) (typ_sel x' a z') E B F C"
| rcd: "related_dec D D' E B F C \<Longrightarrow> related_typ (typ_rcd D) (typ_rcd D') E B F C"
| bnd: "(\<And>w. related_typ T U E (case_nat w B) F (case_nat w C)) \<Longrightarrow>
    related_typ (typ_bnd T) (typ_bnd U) E B F C"
| fn: "related_typ S S' E B F C \<Longrightarrow>
    (\<And>w. related_typ T T' E (case_nat w B) F (case_nat w C)) \<Longrightarrow>
    related_typ (typ_fun S T) (typ_fun S' T') E B F C"
| decl: "(\<And>w. related_typ S S' E (case_nat w B) F (case_nat w C)) \<Longrightarrow>
    (\<And>w. related_typ T T' E (case_nat w B) F (case_nat w C)) \<Longrightarrow>
    related_dec (dec_typ a S T) (dec_typ a S' T') E B F C"
| fld: "related_typ S S' E B F C \<Longrightarrow> related_typ T T' E B F C \<Longrightarrow>
    related_dec (dec_fld a S T) (dec_fld a S' T') E B F C"
| met: "(\<And>w. related_typ R R' E (case_nat w B) F (case_nat w C)) \<Longrightarrow>
    related_typ S S' E B F C \<Longrightarrow>
    (\<And>w u. related_typ T T' E (case_nat w (case_nat u B)) F (case_nat w (case_nat u C))) \<Longrightarrow>
    related_dec (dec_met a R S T) (dec_met a R' S' T') E B F C"

lemmas related_intros = related_typ_related_dec.intros
lemmas related_cases = related_typ.cases related_dec.cases

lemma related_sym:
  "related_typ T U E B F C \<Longrightarrow> related_typ U T F C E B"
  "related_dec D J E B F C \<Longrightarrow> related_dec J D F C E B"
  by (induction rule: related_typ_related_dec.inducts) (auto intro: related_intros)

lemma aval_agreement:
  "(\<And>x. x |\<in>| fv_avar a \<Longrightarrow> E x = F x) \<Longrightarrow> aval E B a = aval F B a"
  by (cases a) auto

lemma related_unchanged:
  "(\<And>x. x |\<in>| fv_typ T \<Longrightarrow> E x = F x) \<Longrightarrow> related_typ T T E B F B"
  "(\<And>x. x |\<in>| fv_dec D \<Longrightarrow> E x = F x) \<Longrightarrow> related_dec D D E B F B"
  by (induction T D arbitrary: E B F rule: typ_dec.inducts)
    (auto intro!: related_intros aval_agreement)

lemma case_nat_update:
  "(case_nat w B)(Suc k := v) = case_nat w (B(k := v))"
  "B(0 := v) = case_nat v (\<lambda>k. B (Suc k))"
  by (rule ext; rename_tac i; case_tac i; simp)+

lemma aval_open:
  "aval E B (open_rec_avar k x a) = aval E (B(k := E x)) a"
  by (cases a) auto

lemma related_open:
  "related_typ (open_rec_typ k x T) T E B E (B(k := E x))"
  "related_dec (open_rec_dec k x D) D E B E (B(k := E x))"
  by (induction T D arbitrary: k x E B rule: typ_dec.inducts)
    (auto intro!: related_intros simp: case_nat_update(1) aval_open)

definition coherent where
  "coherent P \<longleftrightarrow>
    (\<forall>T U E B F C. related_typ T U E B F C \<longrightarrow> (\<forall>i v. P i E B T v = P i F C U v))"

lemma coherentD:
  "coherent P \<Longrightarrow> related_typ T U E B F C \<Longrightarrow> P i E B T v \<Longrightarrow> P i F C U v"
  by (auto simp: coherent_def)

lemma realizes_coherent:
  assumes "realizes b K L i E B T v" "related_typ T U E B F C"
    "\<And>P. P \<in> K \<Longrightarrow> coherent P" "\<And>P. P \<in> L \<Longrightarrow> coherent P"
  shows "realizes b K L i F C U v"
  using assms(1,2)
  by (induction arbitrary: U F C rule: realizes.induct)
    (fastforce elim!: related_cases intro!: realizes.intros dest: related_sym coherentD assms(3,4)
      simp: model_le_def)+

lemma coherent_realizes:
  "(\<And>P. P \<in> K \<Longrightarrow> coherent P) \<Longrightarrow>
   (\<And>P. P \<in> L \<Longrightarrow> coherent P) \<Longrightarrow> coherent (realizes b K L)"
  by (meson coherent_def realizes_coherent related_sym(1))

lemma coherent_sem_at: "coherent (sem_at b n d)"
proof (induction n arbitrary: d rule: less_induct)
  case (less n)
  note previous = less.IH
  show ?case
  proof (induction d rule: less_induct)
    case (less d)
    have full: "coherent (sem_val b m)" if "m < n" for m
      using previous[OF that] unfolding coherent_def sem_val_def by blast
    show ?case
      by (subst sem_at_unfold) (auto intro!: coherent_realizes full previous less.IH)
  qed
qed

lemma coherent_sem_val: "coherent (sem_val b n)"
  using coherent_sem_at unfolding coherent_def sem_val_def by blast

lemma semantic_open:
  "sem_at b n d i E B (open_rec_typ k x T) v =
    sem_at b n d i E (B(k := E x)) T v"
  "sem_val b n i E B (open_rec_typ k x T) v =
    sem_val b n i E (B(k := E x)) T v"
  using coherent_sem_at coherent_sem_val related_open(1)
  by (auto simp: coherent_def)

inductive_cases realizes_topE: "realizes b K L i E B typ_top v"
inductive_cases realizes_botE: "realizes b K L i E B typ_bot v"
inductive_cases realizes_nocapE: "realizes b K L i E B typ_nocap v"
inductive_cases realizes_andE: "realizes b K L i E B (typ_and S T) v"
inductive_cases realizes_orE: "realizes b K L i E B (typ_or S T) v"
inductive_cases realizes_bndE: "realizes b K L i E B (typ_bnd T) v"
inductive_cases realizes_capE: "realizes b K L i E B (typ_rcd (dec_typ (typ_label_refcap a) S T)) v"
inductive_cases realizes_refselE: "realizes b K L i E B (typ_sel x (typ_label_refcap a) z) v"
inductive_cases realizes_normselE: "realizes b K L i E B (typ_sel x (typ_label_normal a) z) v"
inductive_cases realizes_nomE: "realizes b K L i E B (typ_rcd (dec_typ (typ_label_normal a) S T)) v"
inductive_cases realizes_fldE: "realizes b K L i E B (typ_rcd (dec_fld a S T)) v"
inductive_cases realizes_funE: "realizes b K L i E B (typ_fun S T) v"
inductive_cases realizes_metE: "realizes b K L i E B (typ_rcd (dec_met a C S T)) v"

definition earlier where "earlier n d m j \<longleftrightarrow> m < n \<or> (m = n \<and> j < d)"

lemma at_top[simp]: "sem_at b n d i E B typ_top v"
  by (subst sem_at_unfold) (rule realizes.top)

lemma at_bot[simp]: "\<not> sem_at b n d i E B typ_bot v"
  by (subst sem_at_unfold) (auto elim: realizes_botE)

lemma at_nocap[simp]: "sem_at b n d i E B typ_nocap v \<longleftrightarrow> b \<and> i"
  by (subst sem_at_unfold) (cases i; auto elim: realizes_nocapE intro: realizes.nocap)

lemma at_and[simp]:
  "sem_at b n d i E B (typ_and S T) v \<longleftrightarrow> sem_at b n d i E B S v \<and> sem_at b n d i E B T v"
  by (subst (1 2 3) sem_at_unfold) (auto elim: realizes_andE intro: realizes.inter)

lemma at_or[simp]:
  "sem_at b n d i E B (typ_or S T) v \<longleftrightarrow> sem_at b n d i E B S v \<or> sem_at b n d i E B T v"
  by (subst (1 2 3) sem_at_unfold) (auto elim: realizes_orE intro: realizes.union_left realizes.union_right)

lemma at_bnd:
  "sem_at b n d i E B (typ_bnd T) v \<longleftrightarrow> i \<or> (\<forall>j. sem_at b n d j E (case_nat v B) T v)"
  by (subst (1 2) sem_at_unfold) (cases i; auto elim: realizes_bndE intro: realizes.recursive_shape realizes.recursive_test)

lemma at_cap:
  "sem_at b n d i E B (typ_rcd (dec_typ (typ_label_refcap a) S T)) v \<longleftrightarrow>
    (b \<and> \<not> i) \<or> (\<forall>m j. earlier n d m j \<longrightarrow>
     (\<forall>w k u. \<not> sem_at b m j k E (case_nat w B) S u))"
  apply (subst sem_at_unfold)
  unfolding earlier_def
  by (fastforce elim!: realizes_capE intro!: realizes.capability)

lemma at_refsel[simp]: "\<not> sem_at b n d i E B (typ_sel x (typ_label_refcap a) z) v"
  by (subst sem_at_unfold) (auto elim: realizes_refselE)

lemma at_normsel:
  "sem_at b n d i E B (typ_sel x (typ_label_normal a) z) v \<longleftrightarrow>
    (\<exists>A F U. aval E B x = Signature_Obj A F \<and>
     signature_decl A (label_typ (typ_label_normal a)) = Some (dec_typ (typ_label_normal a) U U) \<and>
     sem_at b n d i F (case_nat (aval E B z) (case_nat (Signature_Obj A F) no_bound)) U v)"
  by (subst (1 2) sem_at_unfold) (auto elim: realizes_normselE intro: realizes.selection)

lemma at_member:
  "sem_at b n d i E B (typ_rcd (dec_typ (typ_label_normal a) S T)) v \<longleftrightarrow>
    i \<or> (\<exists>A F U. v = Signature_Obj A F \<and>
     signature_decl A (label_typ (typ_label_normal a)) = Some (dec_typ (typ_label_normal a) U U) \<and>
     (\<forall>w m j k u. earlier n d m j \<longrightarrow>
       (sem_at b m j k E (case_nat w B) S u \<longrightarrow> sem_at b m j k F (case_nat w (case_nat v no_bound)) U u) \<and>
       (sem_at b m j k F (case_nat w (case_nat v no_bound)) U u \<longrightarrow> sem_at b m j k E (case_nat w B) T u)))"
  apply (subst sem_at_unfold)
  by (cases i; fastforce elim!: realizes_nomE intro!: realizes.member realizes.member_test simp: earlier_def model_le_def)

lemma at_field:
  "sem_at b n d i E B (typ_rcd (dec_fld a S T)) v \<longleftrightarrow>
    i \<or> (\<exists>A F U. v = Signature_Obj A F \<and>
     signature_decl A (label_fld a) = Some (dec_fld a U U) \<and>
     (\<forall>m<n. \<forall>k u.
       (sem_val b m k E B S u \<longrightarrow> sem_val b m k F (case_nat v no_bound) U u) \<and>
       (sem_val b m k F (case_nat v no_bound) U u \<longrightarrow> sem_val b m k E B T u)))"
  apply (subst sem_at_unfold)
  by (cases i; fastforce elim!: realizes_fldE intro!: realizes.field realizes.field_test simp: model_le_def)

lemma at_function:
  "sem_at b n d i E B (typ_fun S T) v \<longleftrightarrow>
    i \<or> (\<exists>U V F. v = Signature_Fun U V F \<and>
     (\<forall>m<n. \<forall>w. value_has b m E B S w \<longrightarrow>
       value_has b m F no_bound U w \<and>
       (\<forall>k u. sem_val b m k F (case_nat w no_bound) V u \<longrightarrow>
          sem_val b m k E (case_nat w B) T u)))"
  apply (subst sem_at_unfold)
  by (cases i; fastforce elim!: realizes_funE intro!: realizes.function_shape realizes.function_test)

lemma at_method:
  "sem_at b n d i E B (typ_rcd (dec_met a C S T)) v \<longleftrightarrow>
    i \<or> (\<exists>A F C' S' T'. v = Signature_Obj A F \<and>
     signature_decl A (label_met a) = Some (dec_met a C' S' T') \<and>
     (\<forall>m<n. \<forall>w. value_has b m E B S w \<longrightarrow>
       value_has b m E (case_nat w B) C v \<longrightarrow>
       value_has b m F (case_nat v no_bound) S' w \<and>
       value_has b m F (case_nat w (case_nat v no_bound)) C' v \<and>
       (\<forall>k u. sem_val b m k F (case_nat w (case_nat v (case_nat v no_bound))) T' u \<longrightarrow>
          sem_val b m k E (case_nat w (case_nat v B)) T u)))"
  apply (subst sem_at_unfold)
  by (cases i; fastforce elim!: realizes_metE intro!: realizes.method_shape realizes.method_test)

lemma semantic_unchanged:
  assumes "(\<And>x. x |\<in>| fv_typ T \<Longrightarrow> E x = F x)"
  shows "sem_at b n d i E B T v = sem_at b n d i F B T v"
    and "sem_val b n i E B T v = sem_val b n i F B T v"
  using coherent_sem_at coherent_sem_val related_unchanged(1)[OF assms]
  by (auto simp: coherent_def)

lemma semantic_open_fresh:
  assumes "x |\<notin>| fv_typ T"
  shows "sem_at b n d i (E(x := w)) B (open_rec_typ k x T) v = sem_at b n d i E (B(k := w)) T v"
    and "sem_val b n i (E(x := w)) B (open_rec_typ k x T) v = sem_val b n i E (B(k := w)) T v"
  using assms by (auto simp: semantic_open intro!: semantic_unchanged)

lemma fresh_fset:
  obtains x :: var where "x |\<notin>| L"
  by (metis finite_fset infinite_UNIV_nat UNIV_I)

fun ctx_support :: "ctx \<Rightarrow> var fset" where
  "ctx_support ctx_empty = {||}"
| "ctx_support (ctx_push G x k T) = finsert x (ctx_support G |\<union>| fv_typ T)"
| "ctx_support (ctx_hide G) = ctx_support G"
| "ctx_support (ctx_stop G) = ctx_support G"

lemma ctx_binds_support:
  "ctx_binds x T G \<Longrightarrow> x |\<in>| ctx_support G \<and> fv_typ T |\<subseteq>| ctx_support G"
  by (induction rule: ctx_binds.induct) auto

abbreviation boundless where
  "boundless md \<equiv> mode_top_nm' md = mode_top_nm_subtype"

definition valid_ctx where
  "valid_ctx b n E G \<longleftrightarrow> (\<forall>x T. ctx_binds x T G \<longrightarrow> value_has b n E no_bound T (E x))"

lemma valid_ctx_mono:
  "valid_ctx b n E G \<Longrightarrow> m \<le> n \<Longrightarrow> valid_ctx b m E G"
  unfolding valid_ctx_def by (meson sem_val_time_mono)

lemma valid_ctx_update:
  assumes "valid_ctx b n E G" "x |\<notin>| ctx_support G"
  shows "valid_ctx b n (E(x := w)) G"
  using assms unfolding valid_ctx_def
  by (fastforce simp: semantic_unchanged(2) dest: ctx_binds_support fsubsetD)

lemma valid_ctx_push:
  "valid_ctx b n E G \<Longrightarrow> value_has b n E no_bound T (E x) \<Longrightarrow> valid_ctx b n E (ctx_push G x k T)"
  unfolding valid_ctx_def by (auto elim: ctx_binds.cases)

theorem soundness_initial:
  "(\<forall>n x. open_rec_trm n x t = t) \<Longrightarrow> (\<forall>n x. open_rec_typ n x tT = tT) \<Longrightarrow>
   ty_trm md ctx_empty objctx_empty [] t tT \<Longrightarrow>
   \<exists>c. config_initial t c \<and> ((\<exists>n ca. answer ca \<and> red_closure c n ca) \<or>
    (\<forall>n. \<exists>cn. red_closure c n cn))"
  sorry
end
