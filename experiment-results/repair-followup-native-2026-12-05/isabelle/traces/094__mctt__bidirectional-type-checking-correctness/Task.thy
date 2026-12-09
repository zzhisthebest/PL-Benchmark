theory Task
  imports Main
begin


datatype exp = a_typ "nat" | a_nat | a_zero | a_succ "exp" | a_natrec "exp" "exp" "exp" "exp" | a_pi "exp" "exp" | a_fn "exp" "exp" | a_app "exp" "exp" | a_sigma "exp" "exp" | a_pair "exp" "exp" "exp" "exp" | a_fst "exp" | a_snd "exp" | a_eq "exp" "exp" "exp" | a_refl "exp" "exp" | a_eqrec "exp" "exp" "exp" "exp" "exp" "exp" | a_var "nat" | a_sub "exp" "sub"
and sub = a_id | a_weaken | a_compose "sub" "sub" | a_extend "sub" "exp"
datatype nf = nf_typ "nat" | nf_nat | nf_zero | nf_succ "nf" | nf_pi "nf" "nf" | nf_fn "nf" "nf" | nf_sigma "nf" "nf" | nf_pair "nf" "nf" "nf" "nf" | nf_eq "nf" "nf" "nf" | nf_refl "nf" "nf" | nf_neut "ne"
and ne = ne_natrec "nf" "nf" "nf" "ne" | ne_app "ne" "nf" | ne_fst "ne" | ne_snd "ne" | ne_var "nat" | ne_eqrec "nf" "nf" "nf" "nf" "nf" "ne"
datatype domain = d_univ nat | d_nat | d_zero | d_succ "domain" | d_pi "domain" "(nat \<Rightarrow> domain)" "exp" | d_fn "(nat \<Rightarrow> domain)" "exp" | d_sigma "domain" "(nat \<Rightarrow> domain)" "exp" | d_pair "domain" "domain" | d_eq "domain" "domain" "domain" | d_refl "domain" | d_neut "domain" "domain_ne"
and domain_ne = d_var nat | d_app "domain_ne" "domain_nf" | d_fst "domain_ne" | d_snd "domain_ne" | d_natrec "(nat \<Rightarrow> domain)" "exp" "domain" "exp" "domain_ne" | d_eqrec "(nat \<Rightarrow> domain)" "domain" "exp" "exp" "domain" "domain" "domain_ne"
and domain_nf = d_dom "domain" "domain"
type_synonym env = "nat \<Rightarrow> domain"
definition q where "q s = a_extend (a_compose s a_weaken) (a_var 0)"
definition empty_env :: env where "empty_env x = d_zero"
fun extend_env :: "env \<Rightarrow> domain \<Rightarrow> env" where
  "extend_env r d 0 = d" | "extend_env r d (Suc n) = r n"
definition drop_env :: "env \<Rightarrow> env" where "drop_env r n = r (Suc n)"

fun nf_to_exp :: "nf \<Rightarrow> exp" and ne_to_exp :: "ne \<Rightarrow> exp" where
"nf_to_exp (nf_typ t0) = a_typ t0"
| "nf_to_exp (nf_nat) = a_nat"
| "nf_to_exp (nf_zero) = a_zero"
| "nf_to_exp (nf_succ t0) = a_succ (nf_to_exp t0)"
| "nf_to_exp (nf_pi t0 t1) = a_pi (nf_to_exp t0) (nf_to_exp t1)"
| "nf_to_exp (nf_fn t0 t1) = a_fn (nf_to_exp t0) (nf_to_exp t1)"
| "nf_to_exp (nf_sigma t0 t1) = a_sigma (nf_to_exp t0) (nf_to_exp t1)"
| "nf_to_exp (nf_pair t0 t1 t2 t3) = a_pair (nf_to_exp t0) (nf_to_exp t1) (nf_to_exp t2) (nf_to_exp t3)"
| "nf_to_exp (nf_eq t0 t1 t2) = a_eq (nf_to_exp t0) (nf_to_exp t1) (nf_to_exp t2)"
| "nf_to_exp (nf_refl t0 t1) = a_refl (nf_to_exp t0) (nf_to_exp t1)"
| "nf_to_exp (nf_neut t0) = (ne_to_exp t0)"
| "ne_to_exp (ne_natrec t0 t1 t2 t3) = a_natrec (nf_to_exp t0) (nf_to_exp t1) (nf_to_exp t2) (ne_to_exp t3)"
| "ne_to_exp (ne_app t0 t1) = a_app (ne_to_exp t0) (nf_to_exp t1)"
| "ne_to_exp (ne_fst t0) = a_fst (ne_to_exp t0)"
| "ne_to_exp (ne_snd t0) = a_snd (ne_to_exp t0)"
| "ne_to_exp (ne_var t0) = a_var t0"
| "ne_to_exp (ne_eqrec t0 t1 t2 t3 t4 t5) = a_eqrec (nf_to_exp t0) (nf_to_exp t1) (nf_to_exp t2) (nf_to_exp t3) (nf_to_exp t4) (ne_to_exp t5)"
inductive ctx_lookup :: "nat \<Rightarrow> exp \<Rightarrow> exp list \<Rightarrow> bool" where
here: "ctx_lookup 0 (a_sub vA a_weaken) (Cons vA vGamma)"
| there: "ctx_lookup vn vA vGamma \<Longrightarrow> ctx_lookup (Suc vn) (a_sub vA a_weaken) (Cons vB vGamma)"
inductive wf_ctx :: "exp list \<Rightarrow> bool"
and wf_ctx_sub :: "exp list \<Rightarrow> exp list \<Rightarrow> bool"
and wf_exp :: "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> bool"
and wf_sub :: "exp list \<Rightarrow> exp list \<Rightarrow> sub \<Rightarrow> bool"
and wf_exp_eq :: "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> bool"
and wf_sub_eq :: "exp list \<Rightarrow> exp list \<Rightarrow> sub \<Rightarrow> sub \<Rightarrow> bool"
and wf_subtyp :: "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> bool" where
wf_ctx_empty: "wf_ctx Nil"
| wf_ctx_extend: "wf_ctx vGamma \<Longrightarrow> wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_ctx (Cons vA vGamma)"
| wf_ctx_sub_empty: "wf_ctx_sub Nil Nil"
| wf_ctx_sub_extend: "wf_ctx_sub vGamma vDelta \<Longrightarrow> wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vDelta (a_typ vi) vA' \<Longrightarrow> wf_subtyp vGamma vA vA' \<Longrightarrow> wf_ctx_sub (Cons vA vGamma) (Cons vA' vDelta)"
| wf_typ: "wf_ctx vGamma \<Longrightarrow> wf_exp vGamma (a_typ (Suc vi)) (a_typ vi)"
| wf_nat: "wf_ctx vGamma \<Longrightarrow> wf_exp vGamma (a_typ 0) a_nat"
| wf_zero: "wf_ctx vGamma \<Longrightarrow> wf_exp vGamma a_nat a_zero"
| wf_succ: "wf_exp vGamma a_nat vM \<Longrightarrow> wf_exp vGamma a_nat (a_succ vM)"
| wf_natrec: "wf_exp (Cons a_nat vGamma) (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_sub vA (a_extend a_id a_zero)) vMZ \<Longrightarrow> wf_exp (Cons vA (Cons a_nat vGamma)) (a_sub vA (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) vMS \<Longrightarrow> wf_exp vGamma a_nat vM \<Longrightarrow> wf_exp vGamma (a_sub vA (a_extend a_id vM)) (a_natrec vA vMZ vMS vM)"
| wf_pi: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_typ vi) (a_pi vA vB)"
| wf_fn: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) vB vM \<Longrightarrow> wf_exp vGamma (a_pi vA vB) (a_fn vA vM)"
| wf_app: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_pi vA vB) vM \<Longrightarrow> wf_exp vGamma vA vN \<Longrightarrow> wf_exp vGamma (a_sub vB (a_extend a_id vN)) (a_app vM vN)"
| wf_sigma: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_typ vi) (a_sigma vA vB)"
| wf_pair: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma vA vM \<Longrightarrow> wf_exp vGamma (a_sub vB (a_extend a_id vM)) vN \<Longrightarrow> wf_exp vGamma (a_sigma vA vB) (a_pair vM vA vN vB)"
| wf_fst: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_sigma vA vB) vM \<Longrightarrow> wf_exp vGamma vA (a_fst vM)"
| wf_snd: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_sigma vA vB) vM \<Longrightarrow> wf_exp vGamma (a_sub vB (a_extend a_id (a_fst vM))) (a_snd vM)"
| wf_vlookup: "wf_ctx vGamma \<Longrightarrow> ctx_lookup vx vA vGamma \<Longrightarrow> wf_exp vGamma vA (a_var vx)"
| wf_eq: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma vA vM \<Longrightarrow> wf_exp vGamma vA vN \<Longrightarrow> wf_exp vGamma (a_typ vi) (a_eq vA vM vN)"
| wf_refl: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma vA vM \<Longrightarrow> wf_exp vGamma (a_eq vA vM vM) (a_refl vA vM)"
| wf_eqrec: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma vA vM1 \<Longrightarrow> wf_exp vGamma vA vM2 \<Longrightarrow> wf_exp (Cons (a_eq (a_sub vA (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (Cons (a_sub vA a_weaken) (Cons vA vGamma))) (a_typ vj) vB \<Longrightarrow> wf_exp (Cons vA vGamma) (a_sub vB (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub vA a_weaken) (a_var 0)))) vBR \<Longrightarrow> wf_exp vGamma (a_eq vA vM1 vM2) vN \<Longrightarrow> wf_exp vGamma (a_sub vB (a_extend (a_extend (a_extend a_id vM1) vM2) vN)) (a_eqrec vA vB vBR vM1 vM2 vN)"
| wf_exp_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta vA vM \<Longrightarrow> wf_exp vGamma (a_sub vA vSigma) (a_sub vM vSigma)"
| wf_exp_subtyp: "wf_exp vGamma vA vM \<Longrightarrow> wf_exp vGamma (a_typ vi) vA' \<Longrightarrow> wf_subtyp vGamma vA vA' \<Longrightarrow> wf_exp vGamma vA' vM"
| wf_sub_id: "wf_ctx vGamma \<Longrightarrow> wf_sub vGamma vGamma a_id"
| wf_sub_weaken: "wf_ctx (Cons vA vGamma) \<Longrightarrow> wf_sub (Cons vA vGamma) vGamma a_weaken"
| wf_sub_compose: "wf_sub vGamma1 vGamma2 vSigma2 \<Longrightarrow> wf_sub vGamma2 vGamma3 vSigma1 \<Longrightarrow> wf_sub vGamma1 vGamma3 (a_compose vSigma1 vSigma2)"
| wf_sub_extend: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_sub vA vSigma) vM \<Longrightarrow> wf_sub vGamma (Cons vA vDelta) (a_extend vSigma vM)"
| wf_sub_subtyp: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_ctx vDelta' \<Longrightarrow> wf_ctx_sub vDelta vDelta' \<Longrightarrow> wf_sub vGamma vDelta' vSigma"
| wf_exp_eq_typ_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp_eq vGamma (a_typ (Suc vi)) (a_sub (a_typ vi) vSigma) (a_typ vi)"
| wf_exp_eq_nat_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp_eq vGamma (a_typ 0) (a_sub a_nat vSigma) a_nat"
| wf_exp_eq_zero_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp_eq vGamma a_nat (a_sub a_zero vSigma) a_zero"
| wf_exp_eq_succ_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta a_nat vM \<Longrightarrow> wf_exp_eq vGamma a_nat (a_sub (a_succ vM) vSigma) (a_succ (a_sub vM vSigma))"
| wf_exp_eq_succ_cong: "wf_exp_eq vGamma a_nat vM vM' \<Longrightarrow> wf_exp_eq vGamma a_nat (a_succ vM) (a_succ vM')"
| wf_exp_eq_natrec_cong: "wf_exp (Cons a_nat vGamma) (a_typ vi) vA \<Longrightarrow> wf_exp_eq (Cons a_nat vGamma) (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq vGamma (a_sub vA (a_extend a_id a_zero)) vMZ vMZ' \<Longrightarrow> wf_exp_eq (Cons vA (Cons a_nat vGamma)) (a_sub vA (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) vMS vMS' \<Longrightarrow> wf_exp_eq vGamma a_nat vM vM' \<Longrightarrow> wf_exp_eq vGamma (a_sub vA (a_extend a_id vM)) (a_natrec vA vMZ vMS vM) (a_natrec vA' vMZ' vMS' vM')"
| wf_exp_eq_natrec_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp (Cons a_nat vDelta) (a_typ vi) vA \<Longrightarrow> wf_exp vDelta (a_sub vA (a_extend a_id a_zero)) vMZ \<Longrightarrow> wf_exp (Cons vA (Cons a_nat vDelta)) (a_sub vA (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) vMS \<Longrightarrow> wf_exp vDelta a_nat vM \<Longrightarrow> wf_exp_eq vGamma (a_sub vA (a_extend vSigma (a_sub vM vSigma))) (a_sub (a_natrec vA vMZ vMS vM) vSigma) (a_natrec (a_sub vA (q vSigma)) (a_sub vMZ vSigma) (a_sub vMS (q (q vSigma))) (a_sub vM vSigma))"
| wf_exp_eq_nat_beta_zero: "wf_exp (Cons a_nat vGamma) (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_sub vA (a_extend a_id a_zero)) vMZ \<Longrightarrow> wf_exp (Cons vA (Cons a_nat vGamma)) (a_sub vA (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) vMS \<Longrightarrow> wf_exp_eq vGamma (a_sub vA (a_extend a_id a_zero)) (a_natrec vA vMZ vMS a_zero) vMZ"
| wf_exp_eq_nat_beta_succ: "wf_exp (Cons a_nat vGamma) (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_sub vA (a_extend a_id a_zero)) vMZ \<Longrightarrow> wf_exp (Cons vA (Cons a_nat vGamma)) (a_sub vA (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) vMS \<Longrightarrow> wf_exp vGamma a_nat vM \<Longrightarrow> wf_exp_eq vGamma (a_sub vA (a_extend a_id (a_succ vM))) (a_natrec vA vMZ vMS (a_succ vM)) (a_sub vMS (a_extend (a_extend a_id vM) (a_natrec vA vMZ vMS vM)))"
| wf_exp_eq_pi_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) (a_typ vi) vB \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) (a_sub (a_pi vA vB) vSigma) (a_pi (a_sub vA vSigma) (a_sub vB (q vSigma)))"
| wf_exp_eq_pi_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq (Cons vA vGamma) (a_typ vi) vB vB' \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) (a_pi vA vB) (a_pi vA' vB')"
| wf_exp_eq_fn_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq (Cons vA vGamma) vB vM vM' \<Longrightarrow> wf_exp_eq vGamma (a_pi vA vB) (a_fn vA vM) (a_fn vA' vM')"
| wf_exp_eq_fn_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) vB vM \<Longrightarrow> wf_exp_eq vGamma (a_sub (a_pi vA vB) vSigma) (a_sub (a_fn vA vM) vSigma) (a_fn (a_sub vA vSigma) (a_sub vM (q vSigma)))"
| wf_exp_eq_app_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp_eq vGamma (a_pi vA vB) vM vM' \<Longrightarrow> wf_exp_eq vGamma vA vN vN' \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend a_id vN)) (a_app vM vN) (a_app vM' vN')"
| wf_exp_eq_app_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) (a_typ vi) vB \<Longrightarrow> wf_exp vDelta (a_pi vA vB) vM \<Longrightarrow> wf_exp vDelta vA vN \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend vSigma (a_sub vN vSigma))) (a_sub (a_app vM vN) vSigma) (a_app (a_sub vM vSigma) (a_sub vN vSigma))"
| wf_exp_eq_pi_beta: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp (Cons vA vGamma) vB vM \<Longrightarrow> wf_exp vGamma vA vN \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend a_id vN)) (a_app (a_fn vA vM) vN) (a_sub vM (a_extend a_id vN))"
| wf_exp_eq_pi_eta: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_pi vA vB) vM \<Longrightarrow> wf_exp_eq vGamma (a_pi vA vB) vM (a_fn vA (a_app (a_sub vM a_weaken) (a_var 0)))"
| wf_exp_eq_sigma_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) (a_typ vi) vB \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) (a_sub (a_sigma vA vB) vSigma) (a_sigma (a_sub vA vSigma) (a_sub vB (q vSigma)))"
| wf_exp_eq_sigma_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq (Cons vA vGamma) (a_typ vi) vB vB' \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) (a_sigma vA vB) (a_sigma vA' vB')"
| wf_exp_eq_pair_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq (Cons vA vGamma) (a_typ vi) vB vB' \<Longrightarrow> wf_exp_eq vGamma vA vM vM' \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend a_id vM)) vN vN' \<Longrightarrow> wf_exp_eq vGamma (a_sigma vA vB) (a_pair vM vA vN vB) (a_pair vM' vA' vN' vB')"
| wf_exp_eq_pair_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) (a_typ vi) vB \<Longrightarrow> wf_exp vDelta vA vM \<Longrightarrow> wf_exp vDelta (a_sub vB (a_extend a_id vM)) vN \<Longrightarrow> wf_exp_eq vGamma (a_sub (a_sigma vA vB) vSigma) (a_sub (a_pair vM vA vN vB) vSigma) (a_pair (a_sub vM vSigma) (a_sub vA vSigma) (a_sub vN vSigma) (a_sub vB (q vSigma)))"
| wf_exp_eq_fst_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp_eq vGamma (a_sigma vA vB) vM vM' \<Longrightarrow> wf_exp_eq vGamma vA (a_fst vM) (a_fst vM')"
| wf_exp_eq_fst_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) (a_typ vi) vB \<Longrightarrow> wf_exp vDelta (a_sigma vA vB) vM \<Longrightarrow> wf_exp_eq vGamma (a_sub vA vSigma) (a_sub (a_fst vM) vSigma) (a_fst (a_sub vM vSigma))"
| wf_exp_eq_snd_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp_eq vGamma (a_sigma vA vB) vM vM' \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend a_id (a_fst vM))) (a_snd vM) (a_snd vM')"
| wf_exp_eq_snd_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vDelta) (a_typ vi) vB \<Longrightarrow> wf_exp vDelta (a_sigma vA vB) vM \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend vSigma (a_fst (a_sub vM vSigma)))) (a_sub (a_snd vM) vSigma) (a_snd (a_sub vM vSigma))"
| wf_exp_eq_fst_beta: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma vA vM \<Longrightarrow> wf_exp vGamma (a_sub vB (a_extend a_id vM)) vN \<Longrightarrow> wf_exp_eq vGamma vA (a_fst (a_pair vM vA vN vB)) vM"
| wf_exp_eq_snd_beta: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma vA vM \<Longrightarrow> wf_exp vGamma (a_sub vB (a_extend a_id vM)) vN \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend a_id vM)) (a_snd (a_pair vM vA vN vB)) vN"
| wf_exp_eq_sigma_eta: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp vGamma (a_sigma vA vB) vM \<Longrightarrow> wf_exp_eq vGamma (a_sigma vA vB) vM (a_pair (a_fst vM) vA (a_snd vM) vB)"
| wf_exp_eq_eq_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp vDelta vA vM \<Longrightarrow> wf_exp vDelta vA vN \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) (a_sub (a_eq vA vM vN) vSigma) (a_eq (a_sub vA vSigma) (a_sub vM vSigma) (a_sub vN vSigma))"
| wf_exp_eq_refl_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp vDelta vA vM \<Longrightarrow> wf_exp_eq vGamma (a_sub (a_eq vA vM vM) vSigma) (a_sub (a_refl vA vM) vSigma) (a_refl (a_sub vA vSigma) (a_sub vM vSigma))"
| wf_exp_eq_eqrec_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp vDelta vA vM1 \<Longrightarrow> wf_exp vDelta vA vM2 \<Longrightarrow> wf_exp (Cons (a_eq (a_sub vA (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (Cons (a_sub vA a_weaken) (Cons vA vDelta))) (a_typ vj) vB \<Longrightarrow> wf_exp (Cons vA vDelta) (a_sub vB (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub vA a_weaken) (a_var 0)))) vBR \<Longrightarrow> wf_exp vDelta (a_eq vA vM1 vM2) vN \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend (a_extend (a_extend vSigma (a_sub vM1 vSigma)) (a_sub vM2 vSigma)) (a_sub vN vSigma))) (a_sub (a_eqrec vA vB vBR vM1 vM2 vN) vSigma) (a_eqrec (a_sub vA vSigma) (a_sub vB (q (q (q vSigma)))) (a_sub vBR (q vSigma)) (a_sub vM1 vSigma) (a_sub vM2 vSigma) (a_sub vN vSigma))"
| wf_exp_eq_eq_cong: "wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq vGamma vA vM vM' \<Longrightarrow> wf_exp_eq vGamma vA vN vN' \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) (a_eq vA vM vN) (a_eq vA' vM' vN')"
| wf_exp_eq_refl_cong: "wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq vGamma vA vM vM' \<Longrightarrow> wf_exp_eq vGamma (a_eq vA vM vM) (a_refl vA vM) (a_refl vA' vM')"
| wf_exp_eq_eqrec_cong: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma vA vM1 \<Longrightarrow> wf_exp vGamma vA vM2 \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp_eq vGamma vA vM1 vM1' \<Longrightarrow> wf_exp_eq vGamma vA vM2 vM2' \<Longrightarrow> wf_exp_eq (Cons (a_eq (a_sub vA (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (Cons (a_sub vA a_weaken) (Cons vA vGamma))) (a_typ vj) vB vB' \<Longrightarrow> wf_exp_eq (Cons vA vGamma) (a_sub vB (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub vA a_weaken) (a_var 0)))) vBR vBR' \<Longrightarrow> wf_exp_eq vGamma (a_eq vA vM1 vM2) vN vN' \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend (a_extend (a_extend a_id vM1) vM2) vN)) (a_eqrec vA vB vBR vM1 vM2 vN) (a_eqrec vA' vB' vBR' vM1' vM2' vN')"
| wf_exp_eq_eqrec_beta: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma vA vM \<Longrightarrow> wf_exp (Cons (a_eq (a_sub vA (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (Cons (a_sub vA a_weaken) (Cons vA vGamma))) (a_typ vj) vB \<Longrightarrow> wf_exp (Cons vA vGamma) (a_sub vB (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub vA a_weaken) (a_var 0)))) vBR \<Longrightarrow> wf_exp_eq vGamma (a_sub vB (a_extend (a_extend (a_extend a_id vM) vM) (a_refl vA vM))) (a_eqrec vA vB vBR vM vM (a_refl vA vM)) (a_sub vBR (a_extend a_id vM))"
| wf_exp_eq_var: "wf_ctx vGamma \<Longrightarrow> ctx_lookup vx vA vGamma \<Longrightarrow> wf_exp_eq vGamma vA (a_var vx) (a_var vx)"
| wf_exp_eq_var_0_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_sub vA vSigma) vM \<Longrightarrow> wf_exp_eq vGamma (a_sub vA vSigma) (a_sub (a_var 0) (a_extend vSigma vM)) vM"
| wf_exp_eq_var_S_sub: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_sub vA vSigma) vM \<Longrightarrow> ctx_lookup vx vB vDelta \<Longrightarrow> wf_exp_eq vGamma (a_sub vB vSigma) (a_sub (a_var (Suc vx)) (a_extend vSigma vM)) (a_sub (a_var vx) vSigma)"
| wf_exp_eq_var_weaken: "wf_ctx (Cons vB vGamma) \<Longrightarrow> ctx_lookup vx vA vGamma \<Longrightarrow> wf_exp_eq (Cons vB vGamma) (a_sub vA a_weaken) (a_sub (a_var vx) a_weaken) (a_var (Suc vx))"
| wf_exp_eq_sub_cong: "wf_exp_eq vDelta vA vM vM' \<Longrightarrow> wf_sub_eq vGamma vDelta vSigma vSigma' \<Longrightarrow> wf_exp_eq vGamma (a_sub vA vSigma) (a_sub vM vSigma) (a_sub vM' vSigma')"
| wf_exp_eq_sub_id: "wf_exp vGamma vA vM \<Longrightarrow> wf_exp_eq vGamma vA (a_sub vM a_id) vM"
| wf_exp_eq_sub_compose: "wf_sub vGamma vGamma' vTau \<Longrightarrow> wf_sub vGamma' vGamma'' vSigma \<Longrightarrow> wf_exp vGamma'' vA vM \<Longrightarrow> wf_exp_eq vGamma (a_sub vA (a_compose vSigma vTau)) (a_sub vM (a_compose vSigma vTau)) (a_sub (a_sub vM vSigma) vTau)"
| wf_exp_eq_subtyp: "wf_exp_eq vGamma vA vM vM' \<Longrightarrow> wf_exp vGamma (a_typ vi) vA' \<Longrightarrow> wf_subtyp vGamma vA vA' \<Longrightarrow> wf_exp_eq vGamma vA' vM vM'"
| wf_exp_eq_sym: "wf_exp_eq vGamma vA vM vM' \<Longrightarrow> wf_exp_eq vGamma vA vM' vM"
| wf_exp_eq_trans: "wf_exp_eq vGamma vA vM vM' \<Longrightarrow> wf_exp_eq vGamma vA vM' vM'' \<Longrightarrow> wf_exp_eq vGamma vA vM vM''"
| wf_sub_eq_id: "wf_ctx vGamma \<Longrightarrow> wf_sub_eq vGamma vGamma a_id a_id"
| wf_sub_eq_weaken: "wf_ctx (Cons vA vGamma) \<Longrightarrow> wf_sub_eq (Cons vA vGamma) vGamma a_weaken a_weaken"
| wf_sub_eq_compose_cong: "wf_sub_eq vGamma vGamma' vTau vTau' \<Longrightarrow> wf_sub_eq vGamma' vGamma'' vSigma vSigma' \<Longrightarrow> wf_sub_eq vGamma vGamma'' (a_compose vSigma vTau) (a_compose vSigma' vTau')"
| wf_sub_eq_extend_cong: "wf_sub_eq vGamma vDelta vSigma vSigma' \<Longrightarrow> wf_exp vDelta (a_typ vi) vA \<Longrightarrow> wf_exp_eq vGamma (a_sub vA vSigma) vM vM' \<Longrightarrow> wf_sub_eq vGamma (Cons vA vDelta) (a_extend vSigma vM) (a_extend vSigma' vM')"
| wf_sub_eq_id_compose_right: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_sub_eq vGamma vDelta (a_compose a_id vSigma) vSigma"
| wf_sub_eq_id_compose_left: "wf_sub vGamma vDelta vSigma \<Longrightarrow> wf_sub_eq vGamma vDelta (a_compose vSigma a_id) vSigma"
| wf_sub_eq_compose_assoc: "wf_sub vGamma' vGamma vSigma \<Longrightarrow> wf_sub vGamma'' vGamma' vSigma' \<Longrightarrow> wf_sub vGamma''' vGamma'' vSigma'' \<Longrightarrow> wf_sub_eq vGamma''' vGamma (a_compose (a_compose vSigma vSigma') vSigma'') (a_compose vSigma (a_compose vSigma' vSigma''))"
| wf_sub_eq_extend_compose: "wf_sub vGamma' vGamma'' vSigma \<Longrightarrow> wf_exp vGamma'' (a_typ vi) vA \<Longrightarrow> wf_exp vGamma' (a_sub vA vSigma) vM \<Longrightarrow> wf_sub vGamma vGamma' vTau \<Longrightarrow> wf_sub_eq vGamma (Cons vA vGamma'') (a_compose (a_extend vSigma vM) vTau) (a_extend (a_compose vSigma vTau) (a_sub vM vTau))"
| wf_sub_eq_p_extend: "wf_sub vGamma' vGamma vSigma \<Longrightarrow> wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma' (a_sub vA vSigma) vM \<Longrightarrow> wf_sub_eq vGamma' vGamma (a_compose a_weaken (a_extend vSigma vM)) vSigma"
| wf_sub_eq_extend: "wf_sub vGamma' (Cons vA vGamma) vSigma \<Longrightarrow> wf_sub_eq vGamma' (Cons vA vGamma) vSigma (a_extend (a_compose a_weaken vSigma) (a_sub (a_var 0) vSigma))"
| wf_sub_eq_sym: "wf_sub_eq vGamma vDelta vSigma vSigma' \<Longrightarrow> wf_sub_eq vGamma vDelta vSigma' vSigma"
| wf_sub_eq_trans: "wf_sub_eq vGamma vDelta vSigma vSigma' \<Longrightarrow> wf_sub_eq vGamma vDelta vSigma' vSigma'' \<Longrightarrow> wf_sub_eq vGamma vDelta vSigma vSigma''"
| wf_sub_eq_subtyp: "wf_sub_eq vGamma vDelta vSigma vSigma' \<Longrightarrow> wf_ctx vDelta' \<Longrightarrow> wf_ctx_sub vDelta vDelta' \<Longrightarrow> wf_sub_eq vGamma vDelta' vSigma vSigma'"
| wf_subtyp_refl: "wf_exp vGamma (a_typ vi) vM' \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vM vM' \<Longrightarrow> wf_subtyp vGamma vM vM'"
| wf_subtyp_trans: "wf_subtyp vGamma vM vM' \<Longrightarrow> wf_subtyp vGamma vM' vM'' \<Longrightarrow> wf_subtyp vGamma vM vM''"
| wf_subtyp_univ: "wf_ctx vGamma \<Longrightarrow> (<) vi vj \<Longrightarrow> wf_subtyp vGamma (a_typ vi) (a_typ vj)"
| wf_subtyp_pi: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_typ vi) vA' \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp (Cons vA' vGamma) (a_typ vi) vB' \<Longrightarrow> wf_subtyp (Cons vA' vGamma) vB vB' \<Longrightarrow> wf_subtyp vGamma (a_pi vA vB) (a_pi vA' vB')"
| wf_subtyp_sigma: "wf_exp vGamma (a_typ vi) vA \<Longrightarrow> wf_exp vGamma (a_typ vi) vA' \<Longrightarrow> wf_exp_eq vGamma (a_typ vi) vA vA' \<Longrightarrow> wf_exp (Cons vA vGamma) (a_typ vi) vB \<Longrightarrow> wf_exp (Cons vA' vGamma) (a_typ vi) vB' \<Longrightarrow> wf_subtyp (Cons vA' vGamma) vB vB' \<Longrightarrow> wf_subtyp vGamma (a_sigma vA vB) (a_sigma vA' vB')"

inductive eval_fst :: "domain \<Rightarrow> domain \<Rightarrow> bool" where
eval_fst_pair: "eval_fst (d_pair va vb) va"
| eval_fst_neut: "eval_fst (d_neut (d_sigma va vRho vB) vm) (d_neut va (d_fst vm))"
inductive eval_exp :: "exp \<Rightarrow> (nat \<Rightarrow> domain) \<Rightarrow> domain \<Rightarrow> bool"
and eval_natrec :: "exp \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> domain \<Rightarrow> (nat \<Rightarrow> domain) \<Rightarrow> domain \<Rightarrow> bool"
and eval_app :: "domain \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> bool"
and eval_snd :: "domain \<Rightarrow> domain \<Rightarrow> bool"
and eval_eqrec :: "domain \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> (nat \<Rightarrow> domain) \<Rightarrow> domain \<Rightarrow> bool"
and eval_sub :: "sub \<Rightarrow> (nat \<Rightarrow> domain) \<Rightarrow> (nat \<Rightarrow> domain) \<Rightarrow> bool" where
eval_exp_typ: "eval_exp (a_typ vi) vRho (d_univ vi)"
| eval_exp_var: "eval_exp (a_var vx) vRho (vRho vx)"
| eval_exp_nat: "eval_exp a_nat vRho d_nat"
| eval_exp_zero: "eval_exp a_zero vRho d_zero"
| eval_exp_succ: "eval_exp vM vRho vm \<Longrightarrow> eval_exp (a_succ vM) vRho (d_succ vm)"
| eval_exp_natrec: "eval_exp vM vRho vm \<Longrightarrow> eval_natrec vA vMZ vMS vm vRho vr \<Longrightarrow> eval_exp (a_natrec vA vMZ vMS vM) vRho vr"
| eval_exp_pi: "eval_exp vA vRho va \<Longrightarrow> eval_exp (a_pi vA vB) vRho (d_pi va vRho vB)"
| eval_exp_fn: "eval_exp (a_fn vA vM) vRho (d_fn vRho vM)"
| eval_exp_app: "eval_exp vM vRho vm \<Longrightarrow> eval_exp vN vRho vn \<Longrightarrow> eval_app vm vn vr \<Longrightarrow> eval_exp (a_app vM vN) vRho vr"
| eval_exp_sigma: "eval_exp vA vRho va \<Longrightarrow> eval_exp (a_sigma vA vB) vRho (d_sigma va vRho vB)"
| eval_exp_pair: "eval_exp vM vRho va \<Longrightarrow> eval_exp vN vRho vb \<Longrightarrow> eval_exp (a_pair vM vA vN vB) vRho (d_pair va vb)"
| eval_exp_fst: "eval_exp vM vRho vm \<Longrightarrow> eval_fst vm vr \<Longrightarrow> eval_exp (a_fst vM) vRho vr"
| eval_exp_snd: "eval_exp vM vRho vm \<Longrightarrow> eval_snd vm vr \<Longrightarrow> eval_exp (a_snd vM) vRho vr"
| eval_exp_eq: "eval_exp vA vRho va \<Longrightarrow> eval_exp vM1 vRho vm1 \<Longrightarrow> eval_exp vM2 vRho vm2 \<Longrightarrow> eval_exp (a_eq vA vM1 vM2) vRho (d_eq va vm1 vm2)"
| eval_exp_refl: "eval_exp vM vRho vm \<Longrightarrow> eval_exp (a_refl vA vM) vRho (d_refl vm)"
| eval_exp_eqrec: "eval_exp vA vRho va \<Longrightarrow> eval_exp vM1 vRho vm1 \<Longrightarrow> eval_exp vM2 vRho vm2 \<Longrightarrow> eval_exp vN vRho vn \<Longrightarrow> eval_eqrec va vB vBR vm1 vm2 vn vRho vr \<Longrightarrow> eval_exp (a_eqrec vA vB vBR vM1 vM2 vN) vRho vr"
| eval_exp_sub: "eval_sub vSigma vRho vRho' \<Longrightarrow> eval_exp vM vRho' vm \<Longrightarrow> eval_exp (a_sub vM vSigma) vRho vm"
| eval_natrec_zero: "eval_exp vMZ vRho vmz \<Longrightarrow> eval_natrec vA vMZ vMS d_zero vRho vmz"
| eval_natrec_succ: "eval_natrec vA vMZ vMS vb vRho vr \<Longrightarrow> eval_exp vMS (extend_env (extend_env vRho vb) vr) vms \<Longrightarrow> eval_natrec vA vMZ vMS (d_succ vb) vRho vms"
| eval_natrec_neut: "eval_exp vMZ vRho vmz \<Longrightarrow> eval_exp vA (extend_env vRho (d_neut vb vm)) va \<Longrightarrow> eval_natrec vA vMZ vMS (d_neut vb vm) vRho (d_neut va (d_natrec vRho vA vmz vMS vm))"
| eval_app_fn: "eval_exp vM (extend_env vRho vn) vm \<Longrightarrow> eval_app (d_fn vRho vM) vn vm"
| eval_app_neut: "eval_exp vB (extend_env vRho vn) vb \<Longrightarrow> eval_app (d_neut (d_pi va vRho vB) vm) vn (d_neut vb (d_app vm (d_dom va vn)))"
| eval_snd_pair: "eval_snd (d_pair va vb) vb"
| eval_snd_neut: "eval_exp vB (extend_env vRho (d_neut va (d_fst vm))) vb \<Longrightarrow> eval_snd (d_neut (d_sigma va vRho vB) vm) (d_neut vb (d_snd vm))"
| eval_eqrec_refl: "eval_exp vBR (extend_env vRho vn) vbr \<Longrightarrow> eval_eqrec va vB vBR vm1 vm2 (d_refl vn) vRho vbr"
| eval_eqrec_neut: "eval_exp vB (extend_env (extend_env (extend_env vRho vm1) vm2) (d_neut vc vn)) vb \<Longrightarrow> eval_eqrec va vB vBR vm1 vm2 (d_neut vc vn) vRho (d_neut vb (d_eqrec vRho va vB vBR vm1 vm2 vn))"
| eval_sub_id: "eval_sub a_id vRho vRho"
| eval_sub_weaken: "eval_sub a_weaken vRho (drop_env vRho)"
| eval_sub_extend: "eval_sub vSigma vRho vRhoSigma \<Longrightarrow> eval_exp vM vRho vm \<Longrightarrow> eval_sub (a_extend vSigma vM) vRho (extend_env vRhoSigma vm)"
| eval_sub_compose: "eval_sub vTau vRho vRhoTau \<Longrightarrow> eval_sub vSigma vRhoTau vRhoTauSigma \<Longrightarrow> eval_sub (a_compose vSigma vTau) vRho vRhoTauSigma"
inductive read_nf :: "nat \<Rightarrow> domain_nf \<Rightarrow> nf \<Rightarrow> bool"
and read_ne :: "nat \<Rightarrow> domain_ne \<Rightarrow> ne \<Rightarrow> bool"
and read_typ :: "nat \<Rightarrow> domain \<Rightarrow> nf \<Rightarrow> bool" where
read_nf_type: "read_typ vs va vA \<Longrightarrow> read_nf vs (d_dom (d_univ vi) va) vA"
| read_nf_zero: "read_nf vs (d_dom d_nat d_zero) nf_zero"
| read_nf_succ: "read_nf vs (d_dom d_nat vm) vM \<Longrightarrow> read_nf vs (d_dom d_nat (d_succ vm)) (nf_succ vM)"
| read_nf_nat_neut: "read_ne vs vm vM \<Longrightarrow> read_nf vs (d_dom d_nat (d_neut va vm)) (nf_neut vM)"
| read_nf_fn: "read_typ vs va vA \<Longrightarrow> eval_app vm (d_neut va (d_var vs)) vm' \<Longrightarrow> eval_exp vB (extend_env vRho (d_neut va (d_var vs))) vb \<Longrightarrow> read_nf (Suc vs) (d_dom vb vm') vM \<Longrightarrow> read_nf vs (d_dom (d_pi va vRho vB) vm) (nf_fn vA vM)"
| read_nf_sigma: "read_typ vs va vA \<Longrightarrow> eval_exp vB (extend_env vRho (d_neut va (d_var vs))) vb \<Longrightarrow> read_typ (Suc vs) vb vB' \<Longrightarrow> eval_fst vm vm' \<Longrightarrow> eval_snd vm vn \<Longrightarrow> eval_exp vB (extend_env vRho vm') vb' \<Longrightarrow> read_nf vs (d_dom va vm') vM \<Longrightarrow> read_nf vs (d_dom vb' vn) vN \<Longrightarrow> read_nf vs (d_dom (d_sigma va vRho vB) vm) (nf_pair vM vA vN vB')"
| read_nf_refl: "read_typ vs va vA \<Longrightarrow> read_nf vs (d_dom va vm') vM' \<Longrightarrow> read_nf vs (d_dom (d_eq va vm1 vm2) (d_refl vm')) (nf_refl vA vM')"
| read_nf_eq_neut: "read_ne vs vn vN \<Longrightarrow> read_nf vs (d_dom (d_eq va vm1 vm2) (d_neut vb vn)) (nf_neut vN)"
| read_nf_neut: "read_ne vs vm vM \<Longrightarrow> read_nf vs (d_dom (d_neut va vb) (d_neut vc vm)) (nf_neut vM)"
| read_ne_var: "read_ne vs (d_var vx) (ne_var ((-) ((-) vs vx) 1))"
| read_ne_natrec: "eval_exp vB (extend_env vRho (d_neut d_nat (d_var vs))) vb \<Longrightarrow> read_typ (Suc vs) vb vB' \<Longrightarrow> eval_exp vB (extend_env vRho d_zero) vbz \<Longrightarrow> read_nf vs (d_dom vbz vmz) vMZ \<Longrightarrow> eval_exp vB (extend_env vRho (d_succ (d_neut d_nat (d_var vs)))) vbs \<Longrightarrow> eval_exp vMS (extend_env (extend_env vRho (d_neut d_nat (d_var vs))) (d_neut vb (d_var (Suc vs)))) vms \<Longrightarrow> read_nf (Suc (Suc vs)) (d_dom vbs vms) vMS' \<Longrightarrow> read_ne vs vm vM \<Longrightarrow> read_ne vs (d_natrec vRho vB vmz vMS vm) (ne_natrec vB' vMZ vMS' vM)"
| read_ne_app: "read_ne vs vm vM \<Longrightarrow> read_nf vs vn vN \<Longrightarrow> read_ne vs (d_app vm vn) (ne_app vM vN)"
| read_ne_fst: "read_ne vs vm vM \<Longrightarrow> read_ne vs (d_fst vm) (ne_fst vM)"
| read_ne_snd: "read_ne vs vm vM \<Longrightarrow> read_ne vs (d_snd vm) (ne_snd vM)"
| read_ne_eqrec: "read_typ vs va vA \<Longrightarrow> read_nf vs (d_dom va vm1) vM1 \<Longrightarrow> read_nf vs (d_dom va vm2) vM2 \<Longrightarrow> eval_exp vB (extend_env (extend_env (extend_env vRho (d_neut va (d_var vs))) (d_neut va (d_var (Suc vs)))) (d_neut (d_eq va (d_neut va (d_var vs)) (d_neut va (d_var (Suc vs)))) (d_var (Suc (Suc vs))))) vb \<Longrightarrow> read_typ (Suc (Suc (Suc vs))) vb vB' \<Longrightarrow> eval_exp vB (extend_env (extend_env (extend_env vRho (d_neut va (d_var vs))) (d_neut va (d_var vs))) (d_refl (d_neut va (d_var vs)))) vbbr \<Longrightarrow> eval_exp vBR (extend_env vRho (d_neut va (d_var vs))) vbr \<Longrightarrow> read_nf (Suc vs) (d_dom vbbr vbr) vBR' \<Longrightarrow> read_ne vs vn vN \<Longrightarrow> read_ne vs (d_eqrec vRho va vB vBR vm1 vm2 vn) (ne_eqrec vA vB' vBR' vM1 vM2 vN)"
| read_typ_univ: "read_typ vs (d_univ vi) (nf_typ vi)"
| read_typ_nat: "read_typ vs d_nat nf_nat"
| read_typ_pi: "read_typ vs va vA \<Longrightarrow> eval_exp vB (extend_env vRho (d_neut va (d_var vs))) vb \<Longrightarrow> read_typ (Suc vs) vb vB' \<Longrightarrow> read_typ vs (d_pi va vRho vB) (nf_pi vA vB')"
| read_typ_sigma: "read_typ vs va vA \<Longrightarrow> eval_exp vB (extend_env vRho (d_neut va (d_var vs))) vb \<Longrightarrow> read_typ (Suc vs) vb vB' \<Longrightarrow> read_typ vs (d_sigma va vRho vB) (nf_sigma vA vB')"
| read_typ_eq: "read_typ vs va vA \<Longrightarrow> read_nf vs (d_dom va vm1) vM1 \<Longrightarrow> read_nf vs (d_dom va vm2) vM2 \<Longrightarrow> read_typ vs (d_eq va vm1 vm2) (nf_eq vA vM1 vM2)"
| read_typ_neut: "read_ne vs vb vB \<Longrightarrow> read_typ vs (d_neut va vb) (nf_neut vB)"
inductive initial_env :: "exp list \<Rightarrow> (nat \<Rightarrow> domain) \<Rightarrow> bool" where
initial_env_nil: "initial_env Nil empty_env"
| initial_env_cons: "initial_env vGamma vRho \<Longrightarrow> eval_exp vA vRho va \<Longrightarrow> initial_env (Cons vA vGamma) (extend_env vRho (d_neut va (d_var (length vGamma))))"
inductive nbe :: "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> nf \<Rightarrow> bool" where
nbe_run: "initial_env vGamma vRho \<Longrightarrow> eval_exp vA vRho va \<Longrightarrow> eval_exp vM vRho vm \<Longrightarrow> read_nf (length vGamma) (d_dom va vm) vw \<Longrightarrow> nbe vGamma vM vA vw"

definition not_univ_pi_sigma where "not_univ_pi_sigma a = (case a of nf_typ _ \<Rightarrow> False | nf_pi _ _ \<Rightarrow> False | nf_sigma _ _ \<Rightarrow> False | _ \<Rightarrow> True)"
inductive nbe_ty :: "exp list \<Rightarrow> exp \<Rightarrow> nf \<Rightarrow> bool" where
nbe_ty_run: "initial_env vGamma vRho \<Longrightarrow> eval_exp vM vRho vm \<Longrightarrow> read_typ (length vGamma) vm vW \<Longrightarrow> nbe_ty vGamma vM vW"
inductive alg_subtyping_nf :: "nf \<Rightarrow> nf \<Rightarrow> bool" where
asnf_refl: "not_univ_pi_sigma vA \<Longrightarrow> (=) vA vA' \<Longrightarrow> alg_subtyping_nf vA vA'"
| asnf_univ: "(\<le>) vi vj \<Longrightarrow> alg_subtyping_nf (nf_typ vi) (nf_typ vj)"
| asnf_pi: "(=) vA vA' \<Longrightarrow> alg_subtyping_nf vB vB' \<Longrightarrow> alg_subtyping_nf (nf_pi vA vB) (nf_pi vA' vB')"
| asnf_sigma: "(=) vA vA' \<Longrightarrow> alg_subtyping_nf vB vB' \<Longrightarrow> alg_subtyping_nf (nf_sigma vA vB) (nf_sigma vA' vB')"
inductive alg_subtyping :: "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> bool" where
alg_subtyp_run: "nbe_ty vGamma vA vA' \<Longrightarrow> nbe_ty vGamma vB vB' \<Longrightarrow> alg_subtyping_nf vA' vB' \<Longrightarrow> alg_subtyping vGamma vA vB"
inductive alg_type_check :: "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> bool"
and alg_type_infer :: "exp list \<Rightarrow> nf \<Rightarrow> exp \<Rightarrow> bool" where
atc_ati: "alg_type_infer vGamma vA vM \<Longrightarrow> alg_subtyping vGamma (nf_to_exp vA) vB \<Longrightarrow> alg_type_check vGamma vB vM"
| ati_typ: "alg_type_infer vGamma (nf_typ (Suc vi)) (a_typ vi)"
| ati_nat: "alg_type_infer vGamma (nf_typ 0) a_nat"
| ati_zero: "alg_type_infer vGamma nf_nat a_zero"
| ati_succ: "alg_type_check vGamma a_nat vM \<Longrightarrow> alg_type_infer vGamma nf_nat (a_succ vM)"
| ati_natrec: "alg_type_infer (Cons a_nat vGamma) (nf_typ vi) vA \<Longrightarrow> alg_type_check vGamma (a_sub vA (a_extend a_id a_zero)) vMZ \<Longrightarrow> alg_type_check (Cons vA (Cons a_nat vGamma)) (a_sub vA (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) vMS \<Longrightarrow> alg_type_check vGamma a_nat vM \<Longrightarrow> nbe_ty vGamma (a_sub vA (a_extend a_id vM)) vB \<Longrightarrow> alg_type_infer vGamma vB (a_natrec vA vMZ vMS vM)"
| ati_pi: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_infer (Cons vA vGamma) (nf_typ vj) vB \<Longrightarrow> alg_type_infer vGamma (nf_typ (max vi vj)) (a_pi vA vB)"
| ati_fn: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_infer (Cons vA vGamma) vB vM \<Longrightarrow> nbe_ty vGamma vA vC \<Longrightarrow> alg_type_infer vGamma (nf_pi vC vB) (a_fn vA vM)"
| ati_app: "alg_type_infer vGamma (nf_pi vA vB) vM \<Longrightarrow> alg_type_check vGamma (nf_to_exp vA) vN \<Longrightarrow> nbe_ty vGamma (a_sub (nf_to_exp vB) (a_extend a_id vN)) vC \<Longrightarrow> alg_type_infer vGamma vC (a_app vM vN)"
| ati_sigma: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_infer (Cons vA vGamma) (nf_typ vj) vB \<Longrightarrow> alg_type_infer vGamma (nf_typ (max vi vj)) (a_sigma vA vB)"
| ati_pair: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_infer (Cons vA vGamma) (nf_typ vj) vB \<Longrightarrow> alg_type_check vGamma vA vM1 \<Longrightarrow> alg_type_check vGamma (a_sub vB (a_extend a_id vM1)) vM2 \<Longrightarrow> nbe_ty vGamma vA vA' \<Longrightarrow> nbe_ty (Cons vA vGamma) vB vC \<Longrightarrow> alg_type_infer vGamma (nf_sigma vA' vC) (a_pair vM1 vA vM2 vB)"
| ati_fst: "alg_type_infer vGamma (nf_sigma vA vB) vM \<Longrightarrow> alg_type_infer vGamma vA (a_fst vM)"
| ati_snd: "alg_type_infer vGamma (nf_sigma vA vB) vM \<Longrightarrow> nbe_ty vGamma (a_sub (nf_to_exp vB) (a_extend a_id (a_fst vM))) vC \<Longrightarrow> alg_type_infer vGamma vC (a_snd vM)"
| ati_eq: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_check vGamma vA vM1 \<Longrightarrow> alg_type_check vGamma vA vM2 \<Longrightarrow> alg_type_infer vGamma (nf_typ vi) (a_eq vA vM1 vM2)"
| ati_refl: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_check vGamma vA vM \<Longrightarrow> nbe_ty vGamma vA vC \<Longrightarrow> nbe vGamma vM vA vN \<Longrightarrow> alg_type_infer vGamma (nf_eq vC vN vN) (a_refl vA vM)"
| ati_eqrec: "alg_type_infer vGamma (nf_typ vi) vA \<Longrightarrow> alg_type_check vGamma vA vM1 \<Longrightarrow> alg_type_check vGamma vA vM2 \<Longrightarrow> alg_type_infer (Cons (a_eq (a_sub vA (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)) (Cons (a_sub vA a_weaken) (Cons vA vGamma))) (nf_typ vj) vB \<Longrightarrow> alg_type_check (Cons vA vGamma) (a_sub vB (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub vA a_weaken) (a_var 0)))) vBR \<Longrightarrow> alg_type_check vGamma (a_eq vA vM1 vM2) vN \<Longrightarrow> nbe_ty vGamma (a_sub vB (a_extend (a_extend (a_extend a_id vM1) vM2) vN)) vC \<Longrightarrow> alg_type_infer vGamma vC (a_eqrec vA vB vBR vM1 vM2 vN)"
| ati_vlookup: "ctx_lookup vx vA vGamma \<Longrightarrow> nbe_ty vGamma vA vB \<Longrightarrow> alg_type_infer vGamma vB (a_var vx)"
inductive user_exp :: "exp \<Rightarrow> bool" where
user_exp_typ: "user_exp (a_typ vi)"
| user_exp_nat: "user_exp a_nat"
| user_exp_zero: "user_exp a_zero"
| user_exp_succ: "user_exp vM \<Longrightarrow> user_exp (a_succ vM)"
| user_exp_natrec: "user_exp vA \<Longrightarrow> user_exp vMZ \<Longrightarrow> user_exp vMS \<Longrightarrow> user_exp vM \<Longrightarrow> user_exp (a_natrec vA vMZ vMS vM)"
| user_exp_pi: "user_exp vA \<Longrightarrow> user_exp vB \<Longrightarrow> user_exp (a_pi vA vB)"
| user_exp_fn: "user_exp vA \<Longrightarrow> user_exp vM \<Longrightarrow> user_exp (a_fn vA vM)"
| user_exp_app: "user_exp vM \<Longrightarrow> user_exp vN \<Longrightarrow> user_exp (a_app vM vN)"
| user_exp_sigma: "user_exp vA \<Longrightarrow> user_exp vB \<Longrightarrow> user_exp (a_sigma vA vB)"
| user_exp_pair: "user_exp vM \<Longrightarrow> user_exp vA \<Longrightarrow> user_exp vN \<Longrightarrow> user_exp vB \<Longrightarrow> user_exp (a_pair vM vA vN vB)"
| user_exp_fst: "user_exp vM \<Longrightarrow> user_exp (a_fst vM)"
| user_exp_snd: "user_exp vM \<Longrightarrow> user_exp (a_snd vM)"
| user_exp_eq: "user_exp vA \<Longrightarrow> user_exp vM1 \<Longrightarrow> user_exp vM2 \<Longrightarrow> user_exp (a_eq vA vM1 vM2)"
| user_exp_refl: "user_exp vA \<Longrightarrow> user_exp vM \<Longrightarrow> user_exp (a_refl vA vM)"
| user_exp_eqrec: "user_exp vA \<Longrightarrow> user_exp vB \<Longrightarrow> user_exp vBR \<Longrightarrow> user_exp vM1 \<Longrightarrow> user_exp vM2 \<Longrightarrow> user_exp vN \<Longrightarrow> user_exp (a_eqrec vA vB vBR vM1 vM2 vN)"
| user_exp_vlookup: "user_exp (a_var vx)"

lemma wf_ctx_consE:
  assumes "wf_ctx (a # g)"
  obtains i where "wf_ctx g" "wf_exp g (a_typ i) a"
  using assms by (cases rule: wf_ctx.cases) auto

lemma wf_contexts:
  "(wf_ctx g \<longrightarrow> True) \<and>
   (wf_ctx_sub g d \<longrightarrow> wf_ctx g \<and> wf_ctx d) \<and>
   (wf_exp g a m \<longrightarrow> wf_ctx g) \<and>
   (wf_sub g d s \<longrightarrow> wf_ctx g \<and> wf_ctx d) \<and>
   (wf_exp_eq g a m n \<longrightarrow> wf_ctx g) \<and>
   (wf_sub_eq g d s t \<longrightarrow> wf_ctx g \<and> wf_ctx d) \<and>
   (wf_subtyp g a b \<longrightarrow> wf_ctx g)"
  by (rule wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
     (auto intro: wf_ctx_empty wf_ctx_extend elim: wf_ctx_consE)

lemma alg_subtyping_nf_refl:
  "alg_subtyping_nf a a"
  by (induction a) (auto intro: alg_subtyping_nf.intros simp: not_univ_pi_sigma_def)

lemma alg_subtyping_nf_trans:
  "alg_subtyping_nf a b \<Longrightarrow> alg_subtyping_nf b c \<Longrightarrow> alg_subtyping_nf a c"
  by (induction arbitrary: c rule: alg_subtyping_nf.induct)
     (auto elim: alg_subtyping_nf.cases intro: alg_subtyping_nf.intros order_trans
        simp: not_univ_pi_sigma_def)

lemma wf_exp_eq_refl:
  "wf_exp g a m \<Longrightarrow> wf_exp_eq g a m m"
  by (meson wf_exp_eq_sub_id wf_exp_eq_sym wf_exp_eq_trans)

lemma wf_exp_cumulative:
  assumes "wf_ctx g" "wf_exp g (a_typ i) a" "i \<le> j"
  shows "wf_exp g (a_typ j) a"
proof (cases "i = j")
  case True
  with assms show ?thesis by simp
next
  case False
  with assms have "wf_subtyp g (a_typ i) (a_typ j)"
    by (meson le_neq_implies_less wf_subtyp_univ)
  with assms show ?thesis by (meson wf_exp_subtyp wf_typ)
qed

lemma wf_exp_sub_universe:
  assumes "wf_ctx g" "wf_sub g d s" "wf_exp d (a_typ i) a"
  shows "wf_exp g (a_typ i) (a_sub a s)"
  using assms by (meson wf_exp_sub wf_exp_eq_typ_sub wf_exp_subtyp wf_subtyp_refl wf_typ)

lemma ctx_lookup_wellformed:
  "ctx_lookup n a g \<Longrightarrow> wf_ctx g \<Longrightarrow> \<exists>i. wf_exp g (a_typ i) a"
  by (induction rule: ctx_lookup.induct)
     (meson wf_ctx_consE wf_sub_weaken wf_exp_sub_universe)+

lemma wf_dependent_type_components:
  assumes "wf_exp g t m" "m = a_pi a b \<or> m = a_sigma a b"
  shows "\<exists>i. wf_exp g (a_typ i) a \<and> wf_exp (a # g) (a_typ i) b"
proof -
  have aux:
    "(wf_ctx g \<longrightarrow> True) \<and>
     (wf_ctx_sub g d \<longrightarrow> True) \<and>
     (wf_exp g t m \<longrightarrow> (\<forall>a b. m = a_pi a b \<or> m = a_sigma a b \<longrightarrow>
       (\<exists>i. wf_exp g (a_typ i) a \<and> wf_exp (a # g) (a_typ i) b))) \<and>
     (wf_sub g d s \<longrightarrow> True) \<and>
     (wf_exp_eq g t m n \<longrightarrow> True) \<and>
     (wf_sub_eq g d s u \<longrightarrow> True) \<and>
     (wf_subtyp g t m \<longrightarrow> True)" for g d t m n s u
    by (rule wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct) auto
  with assms show ?thesis by blast
qed

lemma wf_dependent_types_common_level:
  assumes "wf_ctx g"
    "wf_exp g t m" "m = a_pi a b \<or> m = a_sigma a b"
    "wf_exp g u n" "n = a_pi a c \<or> n = a_sigma a c"
  obtains k where "wf_exp g (a_typ k) a"
    "wf_exp (a # g) (a_typ k) b" "wf_exp (a # g) (a_typ k) c"
proof -
  from assms obtain i j where
    ai: "wf_exp g (a_typ i) a" and bi: "wf_exp (a # g) (a_typ i) b"
    and cj: "wf_exp (a # g) (a_typ j) c"
    by (meson wf_dependent_type_components)
  from assms(1) ai have ga: "wf_ctx (a # g)" by (rule wf_ctx_extend)
  show ?thesis
    using wf_exp_cumulative[OF assms(1) ai, of "max i j"]
      wf_exp_cumulative[OF ga bi, of "max i j"] wf_exp_cumulative[OF ga cj, of "max i j"]
    by (auto intro: that)
qed

lemma alg_subtyping_nf_sound:
  assumes "alg_subtyping_nf a b" "wf_ctx g"
    "wf_exp g (a_typ i) (nf_to_exp a)" "wf_exp g (a_typ j) (nf_to_exp b)"
  shows "wf_subtyp g (nf_to_exp a) (nf_to_exp b)"
  using assms
proof (induction arbitrary: g i j rule: alg_subtyping_nf.induct)
  case (asnf_refl a b)
  then show ?case by (meson wf_exp_eq_refl wf_subtyp_refl)
next
  case (asnf_univ i j)
  then show ?case by (auto simp: le_less intro: wf_exp_eq_refl wf_subtyp_refl wf_subtyp_univ)
next
  case (asnf_pi a a' b b')
  from asnf_pi.prems asnf_pi.hyps(1) obtain k where
    a: "wf_exp g (a_typ k) (nf_to_exp a)"
    and b: "wf_exp (nf_to_exp a # g) (a_typ k) (nf_to_exp b)"
    and b': "wf_exp (nf_to_exp a # g) (a_typ k) (nf_to_exp b')"
    by (auto elim: wf_dependent_types_common_level)
  from asnf_pi.prems(1) a have "wf_ctx (nf_to_exp a # g)" by (rule wf_ctx_extend)
  with asnf_pi.IH b b' have "wf_subtyp (nf_to_exp a # g) (nf_to_exp b) (nf_to_exp b')" by blast
  with a b b' asnf_pi.hyps(1) show ?case
    by (auto intro: wf_subtyp_pi wf_exp_eq_refl)
next
  case (asnf_sigma a a' b b')
  from asnf_sigma.prems asnf_sigma.hyps(1) obtain k where
    a: "wf_exp g (a_typ k) (nf_to_exp a)"
    and b: "wf_exp (nf_to_exp a # g) (a_typ k) (nf_to_exp b)"
    and b': "wf_exp (nf_to_exp a # g) (a_typ k) (nf_to_exp b')"
    by (auto elim: wf_dependent_types_common_level)
  from asnf_sigma.prems(1) a have "wf_ctx (nf_to_exp a # g)" by (rule wf_ctx_extend)
  with asnf_sigma.IH b b' have "wf_subtyp (nf_to_exp a # g) (nf_to_exp b) (nf_to_exp b')" by blast
  with a b b' asnf_sigma.hyps(1) show ?case
    by (auto intro: wf_subtyp_sigma wf_exp_eq_refl)
qed

lemma alg_subtyping_sound_from_readback:
  assumes readback:
    "\<And>t k n. wf_exp g (a_typ k) t \<Longrightarrow> nbe_ty g t n \<Longrightarrow>
      wf_exp g (a_typ k) (nf_to_exp n) \<and> wf_exp_eq g (a_typ k) t (nf_to_exp n)"
  assumes "alg_subtyping g a b" "wf_ctx g" "wf_exp g (a_typ i) a" "wf_exp g (a_typ j) b"
  shows "wf_subtyp g a b"
proof -
  from assms(2) obtain x y where "nbe_ty g a x" "nbe_ty g b y" "alg_subtyping_nf x y"
    by (cases rule: alg_subtyping.cases)
  from readback[OF assms(4) \<open>nbe_ty g a x\<close>] readback[OF assms(5) \<open>nbe_ty g b y\<close>]
  have x: "wf_exp g (a_typ i) (nf_to_exp x)" "wf_exp_eq g (a_typ i) a (nf_to_exp x)"
    and y: "wf_exp g (a_typ j) (nf_to_exp y)" "wf_exp_eq g (a_typ j) b (nf_to_exp y)" by blast+
  have "wf_subtyp g a (nf_to_exp x)" using x by (rule wf_subtyp_refl)
  moreover have "wf_subtyp g (nf_to_exp x) (nf_to_exp y)"
    using \<open>alg_subtyping_nf x y\<close> assms(3) x(1) y(1) by (rule alg_subtyping_nf_sound)
  moreover have "wf_subtyp g (nf_to_exp y) b"
    using assms(5) y(2) by (meson wf_exp_eq_sym wf_subtyp_refl)
  ultimately show ?thesis by (meson wf_subtyp_trans)
qed

inductive_simps eval_constructor_simps:
  "eval_exp (a_typ i) r v"
  "eval_exp (a_var n) r v"
  "eval_exp a_nat r v"
  "eval_exp a_zero r v"
  "eval_exp (a_succ m) r v"
  "eval_exp (a_natrec a z s m) r v"
  "eval_exp (a_pi a b) r v"
  "eval_exp (a_fn a m) r v"
  "eval_exp (a_app m n) r v"
  "eval_exp (a_sigma a b) r v"
  "eval_exp (a_pair m a n b) r v"
  "eval_exp (a_fst m) r v"
  "eval_exp (a_snd m) r v"
  "eval_exp (a_eq a m n) r v"
  "eval_exp (a_refl a m) r v"
  "eval_exp (a_eqrec a b p m n k) r v"
  "eval_exp (a_sub m t) r v"
  "eval_natrec a z s d_zero r v"
  "eval_natrec a z s (d_succ d) r v"
  "eval_natrec a z s (d_neut d k) r v"
  "eval_app (d_fn r m) d v"
  "eval_app (d_neut (d_pi a r b) k) d v"
  "eval_snd (d_pair a b) v"
  "eval_snd (d_neut (d_sigma a r b) k) v"
  "eval_eqrec a b p d e (d_refl f) r v"
  "eval_eqrec a b p d e (d_neut f k) r v"
  "eval_sub a_id r r'"
  "eval_sub a_weaken r r'"
  "eval_sub (a_extend t m) r r'"
  "eval_sub (a_compose t u) r r'"

lemma eval_fst_unique:
  "eval_fst d x \<Longrightarrow> eval_fst d y \<Longrightarrow> x = y"
  by (cases rule: eval_fst.cases) (auto elim: eval_fst.cases)

lemma eval_unique_aux:
  "(eval_exp m r v \<longrightarrow> (\<forall>w. eval_exp m r w \<longrightarrow> v = w)) \<and>
   (eval_natrec a z s d r v \<longrightarrow> (\<forall>w. eval_natrec a z s d r w \<longrightarrow> v = w)) \<and>
   (eval_app f d v \<longrightarrow> (\<forall>w. eval_app f d w \<longrightarrow> v = w)) \<and>
   (eval_snd d v \<longrightarrow> (\<forall>w. eval_snd d w \<longrightarrow> v = w)) \<and>
   (eval_eqrec t b p d e f r v \<longrightarrow> (\<forall>w. eval_eqrec t b p d e f r w \<longrightarrow> v = w)) \<and>
   (eval_sub u r r' \<longrightarrow> (\<forall>q. eval_sub u r q \<longrightarrow> r' = q))"
proof (induct rule: eval_exp_eval_natrec_eval_app_eval_snd_eval_eqrec_eval_sub.induct)
  case eval_exp_typ
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_var
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_nat
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_zero
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_succ
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_natrec
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_pi
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_fn
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_app
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_sigma
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_pair
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_fst
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12 intro: eval_fst_unique)
next
  case eval_exp_snd
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_eq
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_refl
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_eqrec
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_exp_sub
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_natrec_zero
  then show ?case by (simp add: eval_constructor_simps)
next
  case eval_natrec_succ
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_natrec_neut
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_app_fn
  then show ?case by (simp add: eval_constructor_simps)
next
  case eval_app_neut
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_snd_pair
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_snd_neut
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_eqrec_refl
  then show ?case by (simp add: eval_constructor_simps)
next
  case eval_eqrec_neut
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_sub_id
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_sub_weaken
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_sub_extend
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
next
  case eval_sub_compose
  then show ?case by (simp (no_asm) only: eval_constructor_simps; blast 12)
qed

lemmas eval_unique =
  eval_unique_aux[THEN conjunct1, rule_format]
  eval_unique_aux[THEN conjunct2, THEN conjunct1, rule_format]
  eval_unique_aux[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  eval_unique_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

inductive_simps read_constructor_simps:
  "read_nf k (d_dom (d_univ i) a) m"
  "read_nf k (d_dom d_nat d_zero) m"
  "read_nf k (d_dom d_nat (d_succ a)) m"
  "read_nf k (d_dom d_nat (d_neut a n)) m"
  "read_nf k (d_dom (d_pi a r b) v) m"
  "read_nf k (d_dom (d_sigma a r b) v) m"
  "read_nf k (d_dom (d_eq a d e) (d_refl v)) m"
  "read_nf k (d_dom (d_eq a d e) (d_neut v n)) m"
  "read_nf k (d_dom (d_neut a n) (d_neut v p)) m"
  "read_ne k (d_var i) l"
  "read_ne k (d_natrec r b v s n) l"
  "read_ne k (d_app n v) l"
  "read_ne k (d_fst n) l"
  "read_ne k (d_snd n) l"
  "read_ne k (d_eqrec r a b s d e n) l"
  "read_typ k (d_univ i) m"
  "read_typ k d_nat m"
  "read_typ k (d_pi a r b) m"
  "read_typ k (d_sigma a r b) m"
  "read_typ k (d_eq a d e) m"
  "read_typ k (d_neut a n) m"

lemma read_unique_aux:
  "(read_nf k v x \<longrightarrow> (\<forall>y. read_nf k v y \<longrightarrow> x = y)) \<and>
   (read_ne k n l \<longrightarrow> (\<forall>p. read_ne k n p \<longrightarrow> l = p)) \<and>
   (read_typ k a x \<longrightarrow> (\<forall>y. read_typ k a y \<longrightarrow> x = y))"
proof (induct rule: read_nf_read_ne_read_typ.induct)
  case read_nf_type
  then show ?case by (simp add: read_constructor_simps)
next
  case read_nf_zero
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_nf_succ
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_nf_nat_neut
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_nf_fn
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 16 dest: eval_unique(1,3))
next
  case read_nf_sigma
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 18 dest: eval_fst_unique eval_unique(1,4))
next
  case read_nf_refl
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_nf_eq_neut
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_nf_neut
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_ne_var
  show ?case by (simp add: read_constructor_simps)
next
  case read_ne_natrec
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 18 dest: eval_unique(1))
next
  case read_ne_app
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_ne_fst
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_ne_snd
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_ne_eqrec
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 18 dest: eval_unique(1))
next
  case read_typ_univ
  show ?case by (simp add: read_constructor_simps)
next
  case read_typ_nat
  show ?case by (simp add: read_constructor_simps)
next
  case read_typ_pi
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 14 dest: eval_unique(1))
next
  case read_typ_sigma
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 14 dest: eval_unique(1))
next
  case read_typ_eq
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
next
  case read_typ_neut
  then show ?case by (simp (no_asm) only: read_constructor_simps; blast 12)
qed

lemmas read_unique =
  read_unique_aux[THEN conjunct1, rule_format]
  read_unique_aux[THEN conjunct2, THEN conjunct1, rule_format]
  read_unique_aux[THEN conjunct2, THEN conjunct2, rule_format]

inductive_simps initial_env_simps: "initial_env [] r" "initial_env (a # g) r"

lemma initial_env_unique:
  "initial_env g r \<Longrightarrow> initial_env g s \<Longrightarrow> r = s"
  by (induction g arbitrary: r s) (auto simp: initial_env_simps dest: eval_unique(1))

lemma drop_extend_env [simp]:
  "drop_env (extend_env r a) = r"
  by (rule ext) (simp add: drop_env_def)

lemma eval_sub_lift:
  "eval_sub (q s) (extend_env r a) t \<longleftrightarrow>
    (\<exists>u. eval_sub s r u \<and> t = extend_env u a)"
  by (auto simp: q_def eval_constructor_simps)

lemma initial_env_lookup:
  assumes "ctx_lookup x a g" "initial_env g r"
  shows "\<exists>v. eval_exp a r v \<and> r x = d_neut v (d_var (length g - Suc x)) \<and> x < length g"
  using assms
  by (induction arbitrary: r rule: ctx_lookup.induct)
     (fastforce simp: initial_env_simps eval_constructor_simps)+

lemma nbe_ty_unique:
  assumes "nbe_ty g a x" "nbe_ty g a y"
  shows "x = y"
proof -
  from assms(1) obtain r d where left: "initial_env g r" "eval_exp a r d"
    "read_typ (length g) d x" by (cases rule: nbe_ty.cases)
  from assms(2) obtain s e where right: "initial_env g s" "eval_exp a s e"
    "read_typ (length g) e y" by (cases rule: nbe_ty.cases)
  have "r = s" using left(1) right(1) by (rule initial_env_unique)
  with left(2) right(2) have "d = e" by (meson eval_unique(1))
  with left(3) right(3) show ?thesis by (meson read_unique(3))
qed

lemma nbe_unique:
  assumes "nbe g m a x" "nbe g m a y"
  shows "x = y"
proof -
  from assms(1) obtain r d v where left: "initial_env g r" "eval_exp a r d"
    "eval_exp m r v" "read_nf (length g) (d_dom d v) x" by (cases rule: nbe.cases)
  from assms(2) obtain s e w where right: "initial_env g s" "eval_exp a s e"
    "eval_exp m s w" "read_nf (length g) (d_dom e w) y" by (cases rule: nbe.cases)
  have "r = s" using left(1) right(1) by (rule initial_env_unique)
  with left(2,3) right(2,3) have "d = e" "v = w" by (meson eval_unique(1))+
  with left(4) right(4) show ?thesis by (meson read_unique(1))
qed

lemma alg_subtyping_trans:
  assumes "alg_subtyping g a b" "alg_subtyping g b c"
  shows "alg_subtyping g a c"
proof -
  from assms(1) obtain x y where left: "nbe_ty g a x" "nbe_ty g b y" "alg_subtyping_nf x y"
    by (cases rule: alg_subtyping.cases)
  from assms(2) obtain y' z where right: "nbe_ty g b y'" "nbe_ty g c z" "alg_subtyping_nf y' z"
    by (cases rule: alg_subtyping.cases)
  have "y = y'" using left(2) right(1) by (rule nbe_ty_unique)
  with left(3) right(3) have "alg_subtyping_nf x z" by (meson alg_subtyping_nf_trans)
  with left(1) right(2) show ?thesis by (rule alg_subtyp_run)
qed

lemma alg_type_check_subsumption:
  assumes "alg_type_check g a m" "alg_subtyping g a b"
  shows "alg_type_check g b m"
  using assms by (cases rule: alg_type_check.cases) (meson atc_ati alg_subtyping_trans)

lemmas wf_exp_context = wf_contexts[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas wf_sub_contexts = wf_contexts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

lemma convert_wf_exp:
  "wf_exp g a m \<Longrightarrow> wf_exp g (a_typ i) b \<Longrightarrow> wf_exp_eq g (a_typ i) a b
    \<Longrightarrow> wf_exp g b m"
  by (meson wf_exp_subtyp wf_subtyp_refl)

lemma convert_wf_exp_eq:
  "wf_exp_eq g a m n \<Longrightarrow> wf_exp g (a_typ i) b \<Longrightarrow> wf_exp_eq g (a_typ i) a b
    \<Longrightarrow> wf_exp_eq g b m n"
  by (meson wf_exp_eq_subtyp wf_subtyp_refl)

lemma wf_sub_eq_refl:
  "wf_sub g d s \<Longrightarrow> wf_sub_eq g d s s"
  by (meson wf_sub_eq_id_compose_right wf_sub_eq_sym wf_sub_eq_trans)

lemma wf_exp_eq_sub_universe:
  assumes "wf_sub g d s" "wf_sub_eq g d s s'" "wf_exp_eq d (a_typ i) a b"
  shows "wf_exp_eq g (a_typ i) (a_sub a s) (a_sub b s')"
proof -
  have "wf_exp_eq g (a_sub (a_typ i) s) (a_sub a s) (a_sub b s')"
    using assms(3,2) by (rule wf_exp_eq_sub_cong)
  then show ?thesis
    using assms(1) by (meson wf_exp_eq_typ_sub wf_sub_contexts wf_typ convert_wf_exp_eq)
qed

lemma wf_exp_eq_compose_universe:
  assumes "wf_sub g d t" "wf_sub d h s" "wf_exp h (a_typ i) a"
  shows "wf_exp_eq g (a_typ i) (a_sub a (a_compose s t)) (a_sub (a_sub a s) t)"
proof -
  have "wf_exp_eq g (a_sub (a_typ i) (a_compose s t))
      (a_sub a (a_compose s t)) (a_sub (a_sub a s) t)"
    using assms by (rule wf_exp_eq_sub_compose)
  with assms show ?thesis
    by (meson wf_sub_compose wf_exp_eq_typ_sub wf_sub_contexts wf_typ convert_wf_exp_eq)
qed

lemma wf_sub_instantiate:
  assumes "wf_exp g (a_typ i) a" "wf_exp g a m"
  shows "wf_sub g (a # g) (a_extend a_id m)"
proof -
  from assms(1) have "wf_ctx g" by (rule wf_exp_context)
  then have sub: "wf_sub g g a_id" by (rule wf_sub_id)
  have "wf_exp g (a_typ i) (a_sub a a_id)"
    using \<open>wf_ctx g\<close> sub assms(1) by (rule wf_exp_sub_universe)
  with assms have "wf_exp g (a_sub a a_id) m"
    by (meson wf_exp_eq_sub_id wf_exp_eq_sym convert_wf_exp)
  with sub assms(1) show ?thesis by (meson wf_sub_extend)
qed

lemma wf_exp_instantiate:
  "wf_exp g (a_typ i) a \<Longrightarrow> wf_exp (a # g) (a_typ j) b \<Longrightarrow> wf_exp g a m
    \<Longrightarrow> wf_exp g (a_typ j) (a_sub b (a_extend a_id m))"
  by (meson wf_exp_context wf_sub_instantiate wf_exp_sub_universe)

lemma wf_exp_eq_weaken_extend:
  assumes "wf_sub g d s" "wf_exp d (a_typ i) a" "wf_exp g (a_sub a s) m"
    "wf_exp d (a_typ j) b"
  shows "wf_exp_eq g (a_typ j)
    (a_sub (a_sub b a_weaken) (a_extend s m)) (a_sub b s)"
proof -
  have sub: "wf_sub g (a # d) (a_extend s m)" using assms(1,2,3) by (rule wf_sub_extend)
  have "wf_ctx (a # d)" using sub wf_sub_contexts by blast
  then have weaken: "wf_sub (a # d) d a_weaken" by (rule wf_sub_weaken)
  have comp: "wf_sub g d (a_compose a_weaken (a_extend s m))"
    using sub weaken by (rule wf_sub_compose)
  have "wf_sub_eq g d (a_compose a_weaken (a_extend s m)) s"
    using assms(1,2,3) by (rule wf_sub_eq_p_extend)
  with comp wf_exp_eq_refl[OF assms(4)] have
    "wf_exp_eq g (a_typ j) (a_sub b (a_compose a_weaken (a_extend s m))) (a_sub b s)"
    by (meson wf_exp_eq_sub_universe)
  moreover have "wf_exp_eq g (a_typ j) (a_sub b (a_compose a_weaken (a_extend s m)))
    (a_sub (a_sub b a_weaken) (a_extend s m))"
    using sub weaken assms(4) by (rule wf_exp_eq_compose_universe)
  ultimately show ?thesis by (meson wf_exp_eq_sym wf_exp_eq_trans)
qed

lemma wf_natrec_step_type:
  assumes "wf_exp (a_nat # g) (a_typ i) b"
  shows "wf_exp (b # a_nat # g) (a_typ i)
    (a_sub b (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))))"
proof -
  let ?h = "b # a_nat # g"
  have ng: "wf_ctx (a_nat # g)" using assms by (rule wf_exp_context)
  have hg: "wf_ctx ?h" using ng assms by (rule wf_ctx_extend)
  have g: "wf_ctx g" using ng by (rule wf_ctx_consE)
  have w1: "wf_sub (a_nat # g) g a_weaken" using ng by (rule wf_sub_weaken)
  have w2: "wf_sub ?h (a_nat # g) a_weaken" using hg by (rule wf_sub_weaken)
  have w: "wf_sub ?h g (a_compose a_weaken a_weaken)" using w2 w1 by (rule wf_sub_compose)
  have lookup: "ctx_lookup 1 (a_sub (a_sub a_nat a_weaken) a_weaken) ?h"
    by (simp only: One_nat_def, rule ctx_lookup.there, rule ctx_lookup.here)
  have "wf_exp ?h (a_sub (a_sub a_nat a_weaken) a_weaken) (a_var 1)"
    using hg lookup by (rule wf_vlookup)
  moreover have "wf_exp_eq ?h (a_typ 0) (a_sub (a_sub a_nat a_weaken) a_weaken) a_nat"
    using wf_exp_eq_compose_universe[OF w2 w1 wf_nat[OF g]] wf_exp_eq_nat_sub[OF w]
    by (meson wf_exp_eq_sym wf_exp_eq_trans)
  ultimately have "wf_exp ?h a_nat (a_var 1)" using wf_nat[OF hg] by (meson convert_wf_exp)
  then have "wf_exp ?h a_nat (a_succ (a_var 1))" by (rule wf_succ)
  moreover have "wf_exp ?h (a_typ 0) (a_sub a_nat (a_compose a_weaken a_weaken))"
    using hg w wf_nat[OF g] by (rule wf_exp_sub_universe)
  moreover have "wf_exp_eq ?h (a_typ 0) a_nat (a_sub a_nat (a_compose a_weaken a_weaken))"
    using wf_exp_eq_nat_sub[OF w] by (rule wf_exp_eq_sym)
  ultimately have "wf_exp ?h (a_sub a_nat (a_compose a_weaken a_weaken)) (a_succ (a_var 1))"
    by (rule convert_wf_exp)
  with w wf_nat[OF g] have "wf_sub ?h (a_nat # g)
      (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))"
    by (meson wf_sub_extend)
  with hg assms show ?thesis by (meson wf_exp_sub_universe)
qed

abbreviation eqrec_endpoints where
  "eqrec_endpoints a g \<equiv> a_sub a a_weaken # a # g"

abbreviation eqrec_equation where
  "eqrec_equation a \<equiv> a_eq (a_sub a (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)"

lemma wf_eqrec_equation_parts:
  assumes "wf_exp g (a_typ i) a"
  shows "wf_exp (eqrec_endpoints a g) (a_typ i) (a_sub a (a_compose a_weaken a_weaken))"
    and "wf_exp (eqrec_endpoints a g) (a_sub a (a_compose a_weaken a_weaken)) (a_var 1)"
    and "wf_exp (eqrec_endpoints a g) (a_sub a (a_compose a_weaken a_weaken)) (a_var 0)"
proof -
  let ?h = "eqrec_endpoints a g"
  have g: "wf_ctx g" using assms by (rule wf_exp_context)
  have ag: "wf_ctx (a # g)" using g assms by (rule wf_ctx_extend)
  have w1: "wf_sub (a # g) g a_weaken" using ag by (rule wf_sub_weaken)
  have a1: "wf_exp (a # g) (a_typ i) (a_sub a a_weaken)"
    using ag w1 assms by (rule wf_exp_sub_universe)
  have hg: "wf_ctx ?h" using ag a1 by (rule wf_ctx_extend)
  have w2: "wf_sub ?h (a # g) a_weaken" using hg by (rule wf_sub_weaken)
  have w: "wf_sub ?h g (a_compose a_weaken a_weaken)" using w2 w1 by (rule wf_sub_compose)
  have a2: "wf_exp ?h (a_typ i) (a_sub a (a_compose a_weaken a_weaken))"
    using hg w assms by (rule wf_exp_sub_universe)
  have eq: "wf_exp_eq ?h (a_typ i)
      (a_sub (a_sub a a_weaken) a_weaken) (a_sub a (a_compose a_weaken a_weaken))"
    using wf_exp_eq_compose_universe[OF w2 w1 assms] by (rule wf_exp_eq_sym)
  have x0: "ctx_lookup 0 (a_sub (a_sub a a_weaken) a_weaken) ?h"
    by (rule ctx_lookup.here)
  have x1: "ctx_lookup 1 (a_sub (a_sub a a_weaken) a_weaken) ?h"
    by (simp only: One_nat_def, rule ctx_lookup.there, rule ctx_lookup.here)
  have ty: "wf_exp ?h (a_sub a (a_compose a_weaken a_weaken)) (a_var 0)"
    "wf_exp ?h (a_sub a (a_compose a_weaken a_weaken)) (a_var 1)"
    using wf_vlookup[OF hg x0] wf_vlookup[OF hg x1] a2 eq by (meson convert_wf_exp)+
  show "wf_exp ?h (a_typ i) (a_sub a (a_compose a_weaken a_weaken))" using a2 .
  show "wf_exp ?h (a_sub a (a_compose a_weaken a_weaken)) (a_var 1)" using ty(2) .
  show "wf_exp ?h (a_sub a (a_compose a_weaken a_weaken)) (a_var 0)" using ty(1) .
qed

lemma wf_eqrec_equation:
  "wf_exp g (a_typ i) a \<Longrightarrow> wf_exp (eqrec_endpoints a g) (a_typ i) (eqrec_equation a)"
  by (meson wf_eqrec_equation_parts wf_eq)

lemma wf_eqrec_context:
  "wf_exp g (a_typ i) a \<Longrightarrow> wf_ctx (eqrec_equation a # eqrec_endpoints a g)"
  by (meson wf_eqrec_equation wf_exp_context wf_ctx_extend)


lemma wf_eqrec_equation_substitution:
  assumes a: "wf_exp g (a_typ i) a"
    and sub: "wf_sub h (a # g) s"
    and t: "wf_exp h (a_typ i) t"
    and base: "wf_exp_eq h (a_typ i) (a_sub (a_sub a a_weaken) s) t"
    and fst: "wf_exp_eq h t (a_sub (a_var 0) s) x"
    and snd: "wf_exp h t y"
  shows "wf_sub h (eqrec_endpoints a g) (a_extend s y)"
    and "wf_exp_eq h (a_typ i) (a_sub (eqrec_equation a) (a_extend s y)) (a_eq t x y)"
proof -
  let ?a1 = "a_sub a a_weaken"
  let ?a2 = "a_sub a (a_compose a_weaken a_weaken)"
  let ?s2 = "a_extend s y"
  let ?u = "a_sub ?a1 s"
  let ?v = "a_sub ?a2 ?s2"
  have h: "wf_ctx h" and ag: "wf_ctx (a # g)" using sub wf_sub_contexts by blast+
  have a1: "wf_exp (a # g) (a_typ i) ?a1"
    using ag a by (meson wf_sub_weaken wf_exp_sub_universe)
  have u: "wf_exp h (a_typ i) ?u" using h sub a1 by (rule wf_exp_sub_universe)
  have y: "wf_exp h ?u y" using snd u base by (meson convert_wf_exp wf_exp_eq_sym)
  have s2: "wf_sub h (eqrec_endpoints a g) ?s2"
    using sub a1 y by (rule wf_sub_extend)
  then show "wf_sub h (eqrec_endpoints a g) (a_extend s y)" .
  have w1: "wf_sub (a # g) g a_weaken" using ag by (rule wf_sub_weaken)
  have w2: "wf_sub (eqrec_endpoints a g) (a # g) a_weaken"
    using ag a1 by (meson wf_ctx_extend wf_sub_weaken)
  have "wf_exp_eq h (a_typ i) ?v (a_sub (a_sub ?a1 a_weaken) ?s2)"
    using s2 wf_sub_eq_refl[OF s2] wf_exp_eq_compose_universe[OF w2 w1 a]
    by (rule wf_exp_eq_sub_universe)
  moreover have "wf_exp_eq h (a_typ i) (a_sub (a_sub ?a1 a_weaken) ?s2) ?u"
    using sub a1 y a1 by (rule wf_exp_eq_weaken_extend)
  ultimately have vu: "wf_exp_eq h (a_typ i) ?v ?u" by (rule wf_exp_eq_trans)
  have vt: "wf_exp_eq h (a_typ i) ?v t" using vu base by (rule wf_exp_eq_trans)
  have v: "wf_exp h (a_typ i) ?v"
    using h s2 wf_eqrec_equation_parts(1)[OF a] by (rule wf_exp_sub_universe)
  have "ctx_lookup 0 ?a1 (a # g)" by (rule ctx_lookup.here)
  with sub a1 y have "wf_exp_eq h ?u (a_sub (a_var 1) ?s2) (a_sub (a_var 0) s)"
    by (simp only: One_nat_def, meson wf_exp_eq_var_S_sub)
  then have l: "wf_exp_eq h ?v (a_sub (a_var 1) ?s2) (a_sub (a_var 0) s)"
    using v vu by (meson convert_wf_exp_eq wf_exp_eq_sym)
  have "wf_exp_eq h ?v (a_sub (a_var 0) s) x"
    using fst v vt by (meson convert_wf_exp_eq wf_exp_eq_sym)
  with l have lx: "wf_exp_eq h ?v (a_sub (a_var 1) ?s2) x" by (meson wf_exp_eq_trans)
  have "wf_exp_eq h ?u (a_sub (a_var 0) ?s2) y"
    using sub a1 y by (rule wf_exp_eq_var_0_sub)
  then have ry: "wf_exp_eq h ?v (a_sub (a_var 0) ?s2) y"
    using v vu by (meson convert_wf_exp_eq wf_exp_eq_sym)
  have "wf_exp_eq h (a_typ i) (a_sub (eqrec_equation a) ?s2)
      (a_eq ?v (a_sub (a_var 1) ?s2) (a_sub (a_var 0) ?s2))"
    using s2 wf_eqrec_equation_parts[OF a] by (rule wf_exp_eq_eq_sub)
  moreover have "wf_exp_eq h (a_typ i) (a_eq ?v (a_sub (a_var 1) ?s2) (a_sub (a_var 0) ?s2))
      (a_eq t x y)"
    using vt lx ry by (rule wf_exp_eq_eq_cong)
  ultimately show "wf_exp_eq h (a_typ i) (a_sub (eqrec_equation a) (a_extend s y)) (a_eq t x y)"
    by (rule wf_exp_eq_trans)
qed

lemma wf_eqrec_finish_substitution:
  assumes a: "wf_exp g (a_typ i) a"
    and sub: "wf_sub h (eqrec_endpoints a g) s"
    and eq: "wf_exp_eq h (a_typ i) (a_sub (eqrec_equation a) s) t"
    and n: "wf_exp h t n"
  shows "wf_sub h (eqrec_equation a # eqrec_endpoints a g) (a_extend s n)"
proof -
  have h: "wf_ctx h" using sub wf_sub_contexts by blast
  have raw: "wf_exp (eqrec_endpoints a g) (a_typ i) (eqrec_equation a)"
    using a by (rule wf_eqrec_equation)
  have "wf_exp h (a_typ i) (a_sub (eqrec_equation a) s)"
    using h sub raw by (rule wf_exp_sub_universe)
  with eq n have "wf_exp h (a_sub (eqrec_equation a) s) n"
    by (meson convert_wf_exp wf_exp_eq_sym)
  with sub raw show ?thesis by (meson wf_sub_extend)
qed

lemma wf_sub_lift:
  assumes sub: "wf_sub g d s" and a: "wf_exp d (a_typ i) a"
  shows "wf_sub (a_sub a s # g) (a # d) (q s)"
proof -
  let ?h = "a_sub a s # g"
  have g: "wf_ctx g" using sub wf_sub_contexts by blast
  have a': "wf_exp g (a_typ i) (a_sub a s)" using g sub a by (rule wf_exp_sub_universe)
  have h: "wf_ctx ?h" using g a' by (rule wf_ctx_extend)
  have w: "wf_sub ?h g a_weaken" using h by (rule wf_sub_weaken)
  have comp: "wf_sub ?h d (a_compose s a_weaken)" using w sub by (rule wf_sub_compose)
  have "wf_exp ?h (a_sub (a_sub a s) a_weaken) (a_var 0)"
    using h ctx_lookup.here by (rule wf_vlookup)
  moreover have "wf_exp ?h (a_typ i) (a_sub a (a_compose s a_weaken))"
    using h comp a by (rule wf_exp_sub_universe)
  moreover have "wf_exp_eq ?h (a_typ i) (a_sub (a_sub a s) a_weaken) (a_sub a (a_compose s a_weaken))"
    using wf_exp_eq_compose_universe[OF w sub a] by (rule wf_exp_eq_sym)
  ultimately have "wf_exp ?h (a_sub a (a_compose s a_weaken)) (a_var 0)"
    by (rule convert_wf_exp)
  with comp a show ?thesis unfolding q_def by (meson wf_sub_extend)
qed

lemma wf_eqrec_result_substitution:
  assumes a: "wf_exp g (a_typ i) a" and x: "wf_exp g a x" and y: "wf_exp g a y"
    and n: "wf_exp g (a_eq a x y) n"
  shows "wf_sub g (eqrec_equation a # eqrec_endpoints a g) (a_extend (a_extend (a_extend a_id x) y) n)"
proof -
  have g: "wf_ctx g" using a by (rule wf_exp_context)
  have id: "wf_sub g g a_id" using g by (rule wf_sub_id)
  have "wf_exp g (a_typ i) (a_sub a a_id)"
    using g id a by (rule wf_exp_sub_universe)
  with x wf_exp_eq_sub_id[OF a] have x': "wf_exp g (a_sub a a_id) x"
    by (meson convert_wf_exp wf_exp_eq_sym)
  have s1: "wf_sub g (a # g) (a_extend a_id x)" using id a x' by (rule wf_sub_extend)
  have "wf_exp_eq g (a_typ i) (a_sub (a_sub a a_weaken) (a_extend a_id x)) (a_sub a a_id)"
    using id a x' a by (rule wf_exp_eq_weaken_extend)
  then have base: "wf_exp_eq g (a_typ i) (a_sub (a_sub a a_weaken) (a_extend a_id x)) a"
    using wf_exp_eq_sub_id[OF a] by (rule wf_exp_eq_trans)
  have "wf_exp_eq g (a_sub a a_id) (a_sub (a_var 0) (a_extend a_id x)) x"
    using id a x' by (rule wf_exp_eq_var_0_sub)
  then have fst: "wf_exp_eq g a (a_sub (a_var 0) (a_extend a_id x)) x"
    using a wf_exp_eq_sub_id[OF a] by (rule convert_wf_exp_eq)
  show ?thesis
    using a wf_eqrec_equation_substitution[OF a s1 a base fst y] n
    by (rule wf_eqrec_finish_substitution)
qed

lemma wf_eqrec_branch_substitution:
  assumes a: "wf_exp g (a_typ i) a"
  shows "wf_sub (a # g) (eqrec_equation a # eqrec_endpoints a g)
     (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0)))"
proof -
  have ag: "wf_ctx (a # g)" using a wf_exp_context wf_ctx_extend by blast
  have a1: "wf_exp (a # g) (a_typ i) (a_sub a a_weaken)"
    using ag a by (meson wf_sub_weaken wf_exp_sub_universe)
  have v0: "wf_exp (a # g) (a_sub a a_weaken) (a_var 0)"
    using ag ctx_lookup.here by (rule wf_vlookup)
  have sub: "wf_sub (a # g) (a # g) a_id" using ag by (rule wf_sub_id)
  have "wf_exp (a # g) (a_eq (a_sub a a_weaken) (a_var 0) (a_var 0))
    (a_refl (a_sub a a_weaken) (a_var 0))"
    using a1 v0 by (rule wf_refl)
  with a wf_eqrec_equation_substitution[OF a sub a1 wf_exp_eq_sub_id[OF a1]
      wf_exp_eq_sub_id[OF v0] v0] show ?thesis
    by (meson wf_eqrec_finish_substitution)
qed

lemma wf_eqrec_result_type:
  "wf_exp g (a_typ i) a \<Longrightarrow> wf_exp g a x \<Longrightarrow> wf_exp g a y \<Longrightarrow>
    wf_exp g (a_eq a x y) n \<Longrightarrow>
    wf_exp (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b \<Longrightarrow>
    wf_exp g (a_typ j) (a_sub b (a_extend (a_extend (a_extend a_id x) y) n))"
  by (meson wf_exp_context wf_eqrec_result_substitution wf_exp_sub_universe)

lemma wf_eqrec_branch_type:
  "wf_exp g (a_typ i) a \<Longrightarrow>
    wf_exp (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b \<Longrightarrow>
    wf_exp (a # g) (a_typ j)
      (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0))))"
  by (meson wf_sub_contexts wf_eqrec_branch_substitution wf_exp_sub_universe)

lemma wf_dependent_types_mixed_levels:
  assumes "wf_exp g (a_typ i) a" "wf_exp (a # g) (a_typ j) b"
  shows "wf_exp g (a_typ (max i j)) (a_pi a b)"
    and "wf_exp g (a_typ (max i j)) (a_sigma a b)"
proof -
  have a: "wf_exp g (a_typ (max i j)) a"
    using assms(1) wf_exp_context wf_exp_cumulative by (meson max.cobounded1)
  have b: "wf_exp (a # g) (a_typ (max i j)) b"
    using assms(2) wf_exp_context wf_exp_cumulative by (meson max.cobounded2)
  show "wf_exp g (a_typ (max i j)) (a_pi a b)" using a b by (rule wf_pi)
  show "wf_exp g (a_typ (max i j)) (a_sigma a b)" using a b by (rule wf_sigma)
qed

lemma wf_exp_type_formed:
  assumes "wf_exp g a m"
  shows "\<exists>i. wf_exp g (a_typ i) a"
proof -
  have "(wf_ctx g \<longrightarrow> True) \<and>
    (wf_ctx_sub g d \<longrightarrow> True) \<and>
    (wf_exp g a m \<longrightarrow> (\<exists>i. wf_exp g (a_typ i) a)) \<and>
    (wf_sub g d s \<longrightarrow> True) \<and>
    (wf_exp_eq g a m n \<longrightarrow> True) \<and>
    (wf_sub_eq g d s t \<longrightarrow> True) \<and>
    (wf_subtyp g a b \<longrightarrow> True)"
  proof (induct rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
    case wf_typ
    then show ?case by (meson Task.wf_typ)
  next
    case wf_nat
    then show ?case by (meson Task.wf_typ)
  next
    case wf_zero
    then show ?case by (meson Task.wf_nat)
  next
    case wf_succ
    then show ?case by blast
  next
    case wf_natrec
    then show ?case by (meson wf_nat wf_exp_context wf_exp_instantiate)
  next
    case wf_pi
    then show ?case by (meson Task.wf_typ wf_exp_context)
  next
    case wf_fn
    then show ?case by (meson wf_dependent_types_mixed_levels(1))
  next
    case wf_app
    then show ?case by (meson wf_exp_instantiate)
  next
    case wf_sigma
    then show ?case by (meson Task.wf_typ wf_exp_context)
  next
    case wf_pair
    then show ?case by (meson Task.wf_sigma)
  next
    case wf_fst
    then show ?case by blast
  next
    case wf_snd
    then show ?case by (meson Task.wf_fst wf_exp_instantiate)
  next
    case wf_vlookup
    then show ?case by (meson ctx_lookup_wellformed)
  next
    case wf_eq
    then show ?case by (meson Task.wf_typ wf_exp_context)
  next
    case wf_refl
    then show ?case by (meson Task.wf_eq)
  next
    case wf_eqrec
    then show ?case by (meson wf_eqrec_result_type)
  next
    case wf_exp_sub
    then show ?case by (meson wf_sub_contexts wf_exp_sub_universe)
  next
    case wf_exp_subtyp
    then show ?case by blast
  qed simp_all
  with assms show ?thesis by blast
qed

inductive ctx_equiv :: "exp list \<Rightarrow> exp list \<Rightarrow> bool" where
  nil: "ctx_equiv [] []"
| cons: "ctx_equiv d g \<Longrightarrow> wf_exp g (a_typ i) a \<Longrightarrow>
    wf_exp d (a_typ i) a \<Longrightarrow> wf_exp d (a_typ i) a' \<Longrightarrow>
    wf_exp_eq d (a_typ i) a' a \<Longrightarrow> ctx_equiv (a' # d) (a # g)"

inductive_cases ctx_equiv_consE: "ctx_equiv h (a # g)"

lemma ctx_equiv_contexts:
  "ctx_equiv d g \<Longrightarrow> wf_ctx d \<and> wf_ctx g \<and> wf_ctx_sub d g"
  by (induction rule: ctx_equiv.induct)
     (auto intro: wf_ctx_empty wf_ctx_extend wf_ctx_sub_empty wf_ctx_sub_extend wf_subtyp_refl)

lemma ctx_equiv_refl:
  "wf_ctx g \<Longrightarrow> ctx_equiv g g"
  by (induction g) (auto intro: ctx_equiv.intros wf_exp_eq_refl elim: wf_ctx_consE)

lemma ctx_equiv_extend:
  "ctx_equiv d g \<Longrightarrow> wf_exp g (a_typ i) a \<Longrightarrow> wf_exp d (a_typ i) a
    \<Longrightarrow> ctx_equiv (a # d) (a # g)"
  by (meson ctx_equiv.cons wf_exp_eq_refl)

lemma ctx_equiv_extend_nat:
  "ctx_equiv d g \<Longrightarrow> ctx_equiv (a_nat # d) (a_nat # g)"
  by (meson ctx_equiv_contexts ctx_equiv_extend wf_nat)

lemma ctx_equiv_extend_eqrec:
  assumes gd: "ctx_equiv d g" and a: "wf_exp g (a_typ i) a" "wf_exp d (a_typ i) a"
  shows "ctx_equiv (eqrec_equation a # eqrec_endpoints a d) (eqrec_equation a # eqrec_endpoints a g)"
proof -
  have a_gd: "ctx_equiv (a # d) (a # g)" using gd a by (rule ctx_equiv_extend)
  then have ag: "wf_ctx (a # g)" and ad: "wf_ctx (a # d)" using ctx_equiv_contexts by blast+
  have "wf_exp (a # g) (a_typ i) (a_sub a a_weaken)"
    using ag a(1) by (meson wf_sub_weaken wf_exp_sub_universe)
  moreover have "wf_exp (a # d) (a_typ i) (a_sub a a_weaken)"
    using ad a(2) by (meson wf_sub_weaken wf_exp_sub_universe)
  ultimately have "ctx_equiv (eqrec_endpoints a d) (eqrec_endpoints a g)"
    using a_gd by (meson ctx_equiv_extend)
  with wf_eqrec_equation[OF a(1)] wf_eqrec_equation[OF a(2)] show ?thesis
    by (meson ctx_equiv_extend)
qed

lemma ctx_equiv_lookup:
  assumes "ctx_lookup x a g" "ctx_equiv d g"
  shows "\<exists>a' i. ctx_lookup x a' d \<and> wf_exp d (a_typ i) a \<and> wf_exp_eq d (a_typ i) a' a"
  using assms
proof (induction arbitrary: d rule: ctx_lookup.induct)
  case (here a g)
  from here.prems obtain d' a' i where h: "d = a' # d'" "ctx_equiv d' g"
    "wf_exp d' (a_typ i) a" "wf_exp_eq d' (a_typ i) a' a"
    by (cases rule: ctx_equiv_consE) blast
  have d: "wf_ctx d" using here ctx_equiv_contexts by blast
  have w: "wf_sub d d' a_weaken" using h(1) d by (meson wf_sub_weaken)
  have "wf_exp d (a_typ i) (a_sub a a_weaken)"
    using d w h(3) by (rule wf_exp_sub_universe)
  moreover have "wf_exp_eq d (a_typ i) (a_sub a' a_weaken) (a_sub a a_weaken)"
    using w wf_sub_eq_refl[OF w] h(4) by (rule wf_exp_eq_sub_universe)
  ultimately show ?case using h(1) ctx_lookup.here by blast
next
  case (there x a g b)
  from there.prems obtain d' b' where h: "d = b' # d'" "ctx_equiv d' g"
    by (cases rule: ctx_equiv_consE) blast
  from there.IH[OF h(2)] obtain a' i where lookup: "ctx_lookup x a' d'"
    and a: "wf_exp d' (a_typ i) a" and eq: "wf_exp_eq d' (a_typ i) a' a" by blast
  have "wf_ctx d" using there.prems ctx_equiv_contexts by blast
  then have w: "wf_sub d d' a_weaken" using h(1) by (meson wf_sub_weaken)
  have "wf_exp d (a_typ i) (a_sub a a_weaken)"
    using \<open>wf_ctx d\<close> w a by (rule wf_exp_sub_universe)
  moreover have "wf_exp_eq d (a_typ i) (a_sub a' a_weaken) (a_sub a a_weaken)"
    using w wf_sub_eq_refl[OF w] eq by (rule wf_exp_eq_sub_universe)
  ultimately show ?case using h(1) lookup by (meson ctx_lookup.there)
qed

lemma ctx_equiv_sub_weaken:
  assumes "ctx_equiv h (a # g)"
  shows "wf_sub h g a_weaken" and "wf_sub_eq h g a_weaken a_weaken"
proof -
  from assms obtain d a' where h: "h = a' # d" "ctx_equiv d g"
    by (cases rule: ctx_equiv_consE) blast
  have "wf_ctx h" using assms ctx_equiv_contexts by blast
  moreover have "wf_ctx g" "wf_ctx_sub d g" using h(2) ctx_equiv_contexts by blast+
  ultimately show "wf_sub h g a_weaken" "wf_sub_eq h g a_weaken a_weaken"
    using h(1) by (meson wf_sub_weaken wf_sub_subtyp wf_sub_eq_weaken wf_sub_eq_subtyp)+
qed

lemma ctx_equiv_var_weaken:
  assumes equiv: "ctx_equiv h (b # g)" and lookup: "ctx_lookup x a g"
  shows "wf_exp_eq h (a_sub a a_weaken) (a_sub (a_var x) a_weaken) (a_var (Suc x))"
proof -
  from equiv obtain d b' where h: "h = b' # d" "ctx_equiv d g"
    by (cases rule: ctx_equiv_consE) blast
  from ctx_equiv_lookup[OF lookup h(2)] obtain a' i where lookup': "ctx_lookup x a' d"
    and a: "wf_exp d (a_typ i) a" and eq: "wf_exp_eq d (a_typ i) a' a" by blast
  have ctx: "wf_ctx h" using equiv ctx_equiv_contexts by blast
  have w: "wf_sub h d a_weaken" using h(1) ctx by (meson wf_sub_weaken)
  have "wf_exp_eq h (a_sub a' a_weaken) (a_sub (a_var x) a_weaken) (a_var (Suc x))"
    using h(1) ctx lookup' by (meson wf_exp_eq_var_weaken)
  moreover have "wf_exp h (a_typ i) (a_sub a a_weaken)"
    using ctx w a by (rule wf_exp_sub_universe)
  moreover have "wf_exp_eq h (a_typ i) (a_sub a' a_weaken) (a_sub a a_weaken)"
    using w wf_sub_eq_refl[OF w] eq by (rule wf_exp_eq_sub_universe)
  ultimately show ?thesis by (rule convert_wf_exp_eq)
qed

lemma ctx_equiv_preserves:
  "(wf_ctx g \<longrightarrow> True) \<and>
   (wf_ctx_sub g d \<longrightarrow> True) \<and>
   (wf_exp g a m \<longrightarrow> (\<forall>h. ctx_equiv h g \<longrightarrow> wf_exp h a m)) \<and>
   (wf_sub g d s \<longrightarrow> (\<forall>h. ctx_equiv h g \<longrightarrow> wf_sub h d s)) \<and>
   (wf_exp_eq g a m n \<longrightarrow> (\<forall>h. ctx_equiv h g \<longrightarrow> wf_exp_eq h a m n)) \<and>
   (wf_sub_eq g d s t \<longrightarrow> (\<forall>h. ctx_equiv h g \<longrightarrow> wf_sub_eq h d s t)) \<and>
   (wf_subtyp g a b \<longrightarrow> (\<forall>h. ctx_equiv h g \<longrightarrow> wf_subtyp h a b))"
proof (induct rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
  case wf_ctx_empty
  then show ?case by (simp)
next
  case wf_ctx_extend
  then show ?case by (simp)
next
  case wf_ctx_sub_empty
  then show ?case by (simp)
next
  case wf_ctx_sub_extend
  then show ?case by (simp)
next
  case wf_typ
  then show ?case by (meson Task.wf_typ ctx_equiv_contexts)
next
  case wf_nat
  then show ?case by (meson Task.wf_nat ctx_equiv_contexts)
next
  case wf_zero
  then show ?case by (meson Task.wf_zero ctx_equiv_contexts)
next
  case wf_succ
  then show ?case by (meson Task.wf_succ)
next
  case wf_natrec
  then show ?case by (meson Task.wf_natrec ctx_equiv_extend ctx_equiv_extend_nat)
next
  case wf_pi
  then show ?case by (meson Task.wf_pi ctx_equiv_extend)
next
  case wf_fn
  then show ?case by (meson Task.wf_fn ctx_equiv_extend)
next
  case wf_app
  then show ?case by (meson Task.wf_app ctx_equiv_extend)
next
  case wf_sigma
  then show ?case by (meson Task.wf_sigma ctx_equiv_extend)
next
  case wf_pair
  then show ?case by (meson Task.wf_pair ctx_equiv_extend)
next
  case wf_fst
  then show ?case by (meson Task.wf_fst ctx_equiv_extend)
next
  case wf_snd
  then show ?case by (meson Task.wf_snd ctx_equiv_extend)
next
  case wf_vlookup
  then show ?case by (meson Task.wf_vlookup ctx_equiv_contexts ctx_equiv_lookup convert_wf_exp)
next
  case wf_eq
  then show ?case by (meson Task.wf_eq)
next
  case wf_refl
  then show ?case by (meson Task.wf_refl)
next
  case wf_eqrec
  then show ?case by (meson Task.wf_eqrec ctx_equiv_extend ctx_equiv_extend_eqrec)
next
  case wf_exp_sub
  then show ?case by (meson Task.wf_exp_sub)
next
  case wf_exp_subtyp
  then show ?case by (meson Task.wf_exp_subtyp)
next
  case wf_sub_id
  then show ?case by (meson Task.wf_sub_id ctx_equiv_contexts wf_sub_subtyp)
next
  case wf_sub_weaken
  then show ?case by (meson ctx_equiv_sub_weaken(1))
next
  case wf_sub_compose
  then show ?case by (meson Task.wf_sub_compose)
next
  case wf_sub_extend
  then show ?case by (meson Task.wf_sub_extend)
next
  case wf_sub_subtyp
  then show ?case by (meson Task.wf_sub_subtyp)
next
  case wf_exp_eq_typ_sub
  then show ?case by (meson Task.wf_exp_eq_typ_sub)
next
  case wf_exp_eq_nat_sub
  then show ?case by (meson Task.wf_exp_eq_nat_sub)
next
  case wf_exp_eq_zero_sub
  then show ?case by (meson Task.wf_exp_eq_zero_sub)
next
  case wf_exp_eq_succ_sub
  then show ?case by (meson Task.wf_exp_eq_succ_sub)
next
  case wf_exp_eq_succ_cong
  then show ?case by (meson Task.wf_exp_eq_succ_cong)
next
  case wf_exp_eq_natrec_cong
  then show ?case by (meson Task.wf_exp_eq_natrec_cong ctx_equiv_extend ctx_equiv_extend_nat)
next
  case wf_exp_eq_natrec_sub
  then show ?case by (meson Task.wf_exp_eq_natrec_sub)
next
  case wf_exp_eq_nat_beta_zero
  then show ?case by (meson Task.wf_exp_eq_nat_beta_zero ctx_equiv_extend ctx_equiv_extend_nat)
next
  case wf_exp_eq_nat_beta_succ
  then show ?case by (meson Task.wf_exp_eq_nat_beta_succ ctx_equiv_extend ctx_equiv_extend_nat)
next
  case wf_exp_eq_pi_sub
  then show ?case by (meson Task.wf_exp_eq_pi_sub)
next
  case wf_exp_eq_pi_cong
  then show ?case by (meson Task.wf_exp_eq_pi_cong ctx_equiv_extend)
next
  case wf_exp_eq_fn_cong
  then show ?case by (meson Task.wf_exp_eq_fn_cong ctx_equiv_extend)
next
  case wf_exp_eq_fn_sub
  then show ?case by (meson Task.wf_exp_eq_fn_sub)
next
  case wf_exp_eq_app_cong
  then show ?case by (meson Task.wf_exp_eq_app_cong ctx_equiv_extend)
next
  case wf_exp_eq_app_sub
  then show ?case by (meson Task.wf_exp_eq_app_sub)
next
  case wf_exp_eq_pi_beta
  then show ?case by (meson Task.wf_exp_eq_pi_beta ctx_equiv_extend)
next
  case wf_exp_eq_pi_eta
  then show ?case by (meson Task.wf_exp_eq_pi_eta ctx_equiv_extend)
next
  case wf_exp_eq_sigma_sub
  then show ?case by (meson Task.wf_exp_eq_sigma_sub)
next
  case wf_exp_eq_sigma_cong
  then show ?case by (meson Task.wf_exp_eq_sigma_cong ctx_equiv_extend)
next
  case wf_exp_eq_pair_cong
  then show ?case by (meson Task.wf_exp_eq_pair_cong ctx_equiv_extend)
next
  case wf_exp_eq_pair_sub
  then show ?case by (meson Task.wf_exp_eq_pair_sub)
next
  case wf_exp_eq_fst_cong
  then show ?case by (meson Task.wf_exp_eq_fst_cong ctx_equiv_extend)
next
  case wf_exp_eq_fst_sub
  then show ?case by (meson Task.wf_exp_eq_fst_sub)
next
  case wf_exp_eq_snd_cong
  then show ?case by (meson Task.wf_exp_eq_snd_cong ctx_equiv_extend)
next
  case wf_exp_eq_snd_sub
  then show ?case by (meson Task.wf_exp_eq_snd_sub)
next
  case wf_exp_eq_fst_beta
  then show ?case by (meson Task.wf_exp_eq_fst_beta ctx_equiv_extend)
next
  case wf_exp_eq_snd_beta
  then show ?case by (meson Task.wf_exp_eq_snd_beta ctx_equiv_extend)
next
  case wf_exp_eq_sigma_eta
  then show ?case by (meson Task.wf_exp_eq_sigma_eta ctx_equiv_extend)
next
  case wf_exp_eq_eq_sub
  then show ?case by (meson Task.wf_exp_eq_eq_sub)
next
  case wf_exp_eq_refl_sub
  then show ?case by (meson Task.wf_exp_eq_refl_sub)
next
  case wf_exp_eq_eqrec_sub
  then show ?case by (meson Task.wf_exp_eq_eqrec_sub)
next
  case wf_exp_eq_eq_cong
  then show ?case by (meson Task.wf_exp_eq_eq_cong)
next
  case wf_exp_eq_refl_cong
  then show ?case by (meson Task.wf_exp_eq_refl_cong)
next
  case wf_exp_eq_eqrec_cong
  then show ?case by (meson Task.wf_exp_eq_eqrec_cong ctx_equiv_extend ctx_equiv_extend_eqrec)
next
  case wf_exp_eq_eqrec_beta
  then show ?case by (meson Task.wf_exp_eq_eqrec_beta ctx_equiv_extend ctx_equiv_extend_eqrec)
next
  case wf_exp_eq_var
  then show ?case by (meson Task.wf_exp_eq_var ctx_equiv_contexts ctx_equiv_lookup convert_wf_exp_eq)
next
  case wf_exp_eq_var_0_sub
  then show ?case by (meson Task.wf_exp_eq_var_0_sub)
next
  case wf_exp_eq_var_S_sub
  then show ?case by (meson Task.wf_exp_eq_var_S_sub)
next
  case wf_exp_eq_var_weaken
  then show ?case by (meson ctx_equiv_var_weaken)
next
  case wf_exp_eq_sub_cong
  then show ?case by (meson Task.wf_exp_eq_sub_cong)
next
  case wf_exp_eq_sub_id
  then show ?case by (meson Task.wf_exp_eq_sub_id)
next
  case wf_exp_eq_sub_compose
  then show ?case by (meson Task.wf_exp_eq_sub_compose)
next
  case wf_exp_eq_subtyp
  then show ?case by (meson Task.wf_exp_eq_subtyp)
next
  case wf_exp_eq_sym
  then show ?case by (meson Task.wf_exp_eq_sym)
next
  case wf_exp_eq_trans
  then show ?case by (meson Task.wf_exp_eq_trans)
next
  case wf_sub_eq_id
  then show ?case by (meson Task.wf_sub_eq_id ctx_equiv_contexts wf_sub_eq_subtyp)
next
  case wf_sub_eq_weaken
  then show ?case by (meson ctx_equiv_sub_weaken(2))
next
  case wf_sub_eq_compose_cong
  then show ?case by (meson Task.wf_sub_eq_compose_cong)
next
  case wf_sub_eq_extend_cong
  then show ?case by (meson Task.wf_sub_eq_extend_cong)
next
  case wf_sub_eq_id_compose_right
  then show ?case by (meson Task.wf_sub_eq_id_compose_right)
next
  case wf_sub_eq_id_compose_left
  then show ?case by (meson Task.wf_sub_eq_id_compose_left)
next
  case wf_sub_eq_compose_assoc
  then show ?case by (meson Task.wf_sub_eq_compose_assoc)
next
  case wf_sub_eq_extend_compose
  then show ?case by (meson Task.wf_sub_eq_extend_compose)
next
  case wf_sub_eq_p_extend
  then show ?case by (meson Task.wf_sub_eq_p_extend)
next
  case wf_sub_eq_extend
  then show ?case by (meson Task.wf_sub_eq_extend)
next
  case wf_sub_eq_sym
  then show ?case by (meson Task.wf_sub_eq_sym)
next
  case wf_sub_eq_trans
  then show ?case by (meson Task.wf_sub_eq_trans)
next
  case wf_sub_eq_subtyp
  then show ?case by (meson Task.wf_sub_eq_subtyp)
next
  case wf_subtyp_refl
  then show ?case by (meson Task.wf_subtyp_refl)
next
  case wf_subtyp_trans
  then show ?case by (meson Task.wf_subtyp_trans)
next
  case wf_subtyp_univ
  then show ?case by (meson Task.wf_subtyp_univ ctx_equiv_contexts)
next
  case wf_subtyp_pi
  then show ?case by (meson Task.wf_subtyp_pi ctx_equiv_extend)
next
  case wf_subtyp_sigma
  then show ?case by (meson Task.wf_subtyp_sigma ctx_equiv_extend)
qed

lemma wf_exp_change_domain:
  assumes a: "wf_exp g (a_typ i) a" and a': "wf_exp g (a_typ i) a'"
    and eq: "wf_exp_eq g (a_typ i) a a'" and b: "wf_exp (a # g) (a_typ j) b"
  shows "wf_exp (a' # g) (a_typ j) b"
proof -
  have "ctx_equiv g g" using a by (meson wf_exp_context ctx_equiv_refl)
  then have "ctx_equiv (a' # g) (a # g)" using a a' eq by (meson ctx_equiv.cons wf_exp_eq_sym)
  with b show ?thesis by (meson ctx_equiv_preserves)
qed

lemma wf_subtyp_substitution:
  assumes subty: "wf_subtyp d a b" and sub: "wf_sub g d s"
  shows "wf_subtyp g (a_sub a s) (a_sub b s)"
proof -
  have "(wf_ctx d \<longrightarrow> True) \<and>
    (wf_ctx_sub d e \<longrightarrow> True) \<and>
    (wf_exp d t m \<longrightarrow> True) \<and>
    (wf_sub d e u \<longrightarrow> True) \<and>
    (wf_exp_eq d t m n \<longrightarrow> True) \<and>
    (wf_sub_eq d e u v \<longrightarrow> True) \<and>
    (wf_subtyp d a b \<longrightarrow> (\<forall>g s. wf_sub g d s \<longrightarrow> wf_subtyp g (a_sub a s) (a_sub b s)))"
  proof (induct rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
    case wf_subtyp_refl
    then show ?case
      by (meson wf_exp_eq_sub_universe wf_sub_eq_refl wf_sub_contexts wf_exp_sub_universe Task.wf_subtyp_refl)
  next
    case wf_subtyp_univ
    then show ?case
      by (meson wf_exp_eq_typ_sub wf_exp_eq_sym wf_sub_contexts wf_typ wf_exp_sub_universe
         wf_subtyp_refl wf_subtyp_trans Task.wf_subtyp_univ)
  next
    case (wf_subtyp_pi d i a a' b b')
    show ?case
    proof (intro allI impI)
      fix g s
      assume s: "wf_sub g d s"
      have g: "wf_ctx g" using s wf_sub_contexts by blast
      let ?a = "a_sub a s"
      let ?a' = "a_sub a' s"
      let ?b = "a_sub b (q s)"
      let ?b' = "a_sub b' (q s)"
      have a: "wf_exp g (a_typ i) ?a" and a': "wf_exp g (a_typ i) ?a'"
        using g s wf_subtyp_pi.hyps by (meson wf_exp_sub_universe)+
      have eq: "wf_exp_eq g (a_typ i) ?a ?a'"
        using s wf_sub_eq_refl[OF s] wf_subtyp_pi.hyps by (meson wf_exp_eq_sub_universe)
      have l: "wf_sub (?a # g) (a # d) (q s)" and r: "wf_sub (?a' # g) (a' # d) (q s)"
        using s wf_subtyp_pi.hyps by (meson wf_sub_lift)+
      have b: "wf_exp (?a # g) (a_typ i) ?b" and b': "wf_exp (?a' # g) (a_typ i) ?b'"
        using l r wf_subtyp_pi.hyps wf_sub_contexts by (meson wf_exp_sub_universe)+
      have "wf_subtyp (?a' # g) ?b ?b'" using r wf_subtyp_pi.hyps by blast
      then have mid: "wf_subtyp g (a_pi ?a ?b) (a_pi ?a' ?b')"
        using a a' eq b b' by (meson Task.wf_subtyp_pi)
      have left: "wf_subtyp g (a_sub (a_pi a b) s) (a_pi ?a ?b)"
        using s a b wf_subtyp_pi.hyps by (meson wf_exp_eq_pi_sub wf_pi wf_subtyp_refl)
      have "wf_exp g (a_typ i) (a_sub (a_pi a' b') s)"
        using g s wf_subtyp_pi.hyps by (meson wf_exp_sub_universe wf_pi)
      then have right: "wf_subtyp g (a_pi ?a' ?b') (a_sub (a_pi a' b') s)"
        using s wf_subtyp_pi.hyps by (meson wf_exp_eq_pi_sub wf_exp_eq_sym wf_subtyp_refl)
      from left wf_subtyp_trans[OF mid right] show "wf_subtyp g (a_sub (a_pi a b) s) (a_sub (a_pi a' b') s)"
        by (rule wf_subtyp_trans)
    qed
  next
    case (wf_subtyp_sigma d i a a' b b')
    show ?case
    proof (intro allI impI)
      fix g s
      assume s: "wf_sub g d s"
      have g: "wf_ctx g" using s wf_sub_contexts by blast
      let ?a = "a_sub a s"
      let ?a' = "a_sub a' s"
      let ?b = "a_sub b (q s)"
      let ?b' = "a_sub b' (q s)"
      have a: "wf_exp g (a_typ i) ?a" and a': "wf_exp g (a_typ i) ?a'"
        using g s wf_subtyp_sigma.hyps by (meson wf_exp_sub_universe)+
      have eq: "wf_exp_eq g (a_typ i) ?a ?a'"
        using s wf_sub_eq_refl[OF s] wf_subtyp_sigma.hyps by (meson wf_exp_eq_sub_universe)
      have l: "wf_sub (?a # g) (a # d) (q s)" and r: "wf_sub (?a' # g) (a' # d) (q s)"
        using s wf_subtyp_sigma.hyps by (meson wf_sub_lift)+
      have b: "wf_exp (?a # g) (a_typ i) ?b" and b': "wf_exp (?a' # g) (a_typ i) ?b'"
        using l r wf_subtyp_sigma.hyps wf_sub_contexts by (meson wf_exp_sub_universe)+
      have "wf_subtyp (?a' # g) ?b ?b'" using r wf_subtyp_sigma.hyps by blast
      then have mid: "wf_subtyp g (a_sigma ?a ?b) (a_sigma ?a' ?b')"
        using a a' eq b b' by (meson Task.wf_subtyp_sigma)
      have left: "wf_subtyp g (a_sub (a_sigma a b) s) (a_sigma ?a ?b)"
        using s a b wf_subtyp_sigma.hyps by (meson wf_exp_eq_sigma_sub wf_sigma wf_subtyp_refl)
      have "wf_exp g (a_typ i) (a_sub (a_sigma a' b') s)"
        using g s wf_subtyp_sigma.hyps by (meson wf_exp_sub_universe wf_sigma)
      then have right: "wf_subtyp g (a_sigma ?a' ?b') (a_sub (a_sigma a' b') s)"
        using s wf_subtyp_sigma.hyps by (meson wf_exp_eq_sigma_sub wf_exp_eq_sym wf_subtyp_refl)
      from left wf_subtyp_trans[OF mid right] show "wf_subtyp g (a_sub (a_sigma a b) s) (a_sub (a_sigma a' b') s)"
        by (rule wf_subtyp_trans)
    qed
  qed (meson TrueI Task.wf_subtyp_trans)+
  with assms show ?thesis by blast
qed

lemma nbe_ty_sigma_intro:
  assumes "nbe_ty g a x" "nbe_ty (a # g) b y"
  shows "nbe_ty g (a_sigma a b) (nf_sigma x y)"
proof -
  from assms(1) obtain r d where left: "initial_env g r" "eval_exp a r d" "read_typ (length g) d x"
    by (cases rule: nbe_ty.cases)
  from assms(2) obtain s e where right: "initial_env (a # g) s" "eval_exp b s e"
    "read_typ (Suc (length g)) e y" by (cases rule: nbe_ty.cases) auto
  from right(1) obtain t f where tf: "initial_env g t" "eval_exp a t f"
    "s = extend_env t (d_neut f (d_var (length g)))" by (auto simp: initial_env_simps)
  from tf(1) left(1) have "t = r" by (rule initial_env_unique)
  with tf(2) left(2) have "f = d" by (meson eval_unique(1))
  with \<open>t = r\<close> tf(3) have "s = extend_env r (d_neut d (d_var (length g)))" by simp
  with right(2,3) left(3) have "read_typ (length g) (d_sigma d r b) (nf_sigma x y)"
    by (meson read_typ_sigma)
  moreover have "eval_exp (a_sigma a b) r (d_sigma d r b)" using left(2) by (rule eval_exp_sigma)
  ultimately show ?thesis using left(1) by (meson nbe_ty_run)
qed

lemma nbe_ty_as_nbe:
  "nbe_ty g a n \<longleftrightarrow> nbe g a (a_typ i) n"
proof
  assume "nbe_ty g a n"
  then show "nbe g a (a_typ i) n"
    by (cases rule: nbe_ty.cases) (meson nbe_run eval_exp_typ read_nf_type)
next
  assume "nbe g a (a_typ i) n"
  then obtain r u v where steps: "initial_env g r" "eval_exp (a_typ i) r u"
    "eval_exp a r v" "read_nf (length g) (d_dom u v) n"
    by (cases rule: nbe.cases) blast
  have "u = d_univ i" using steps(2) by (simp add: eval_constructor_simps)
  with steps(4) have "read_typ (length g) v n" by (simp add: read_constructor_simps)
  with steps(1,3) show "nbe_ty g a n" by (meson nbe_ty_run)
qed

lemma alg_typing_sound_from_readback:
  assumes term_readback:
    "\<And>g a m n. wf_exp g a m \<Longrightarrow> nbe g m a n \<Longrightarrow>
      wf_exp g a (nf_to_exp n) \<and> wf_exp_eq g a m (nf_to_exp n)"
  shows "(alg_type_check g a m \<longrightarrow> wf_ctx g \<longrightarrow>
      (\<forall>i. wf_exp g (a_typ i) a \<longrightarrow> wf_exp g a m)) \<and>
    (alg_type_infer g n m \<longrightarrow> wf_ctx g \<longrightarrow> wf_exp g (nf_to_exp n) m)"
proof -
  have type_readback:
    "wf_exp h (a_typ i) t \<Longrightarrow> nbe_ty h t w \<Longrightarrow>
      wf_exp h (a_typ i) (nf_to_exp w) \<and> wf_exp_eq h (a_typ i) t (nf_to_exp w)" for h i t w
    by (meson nbe_ty_as_nbe term_readback)
  have normalize_type:
    "wf_exp h (a_typ i) t \<Longrightarrow> nbe_ty h t w \<Longrightarrow> wf_exp h t p
      \<Longrightarrow> wf_exp h (nf_to_exp w) p" for h i t w p
    by (meson type_readback convert_wf_exp)
  show ?thesis
  proof (induct rule: alg_type_check_alg_type_infer.induct)
    case (atc_ati g a m b)
    show ?case
    proof (intro impI allI)
      fix i
      assume g: "wf_ctx g" and b: "wf_exp g (a_typ i) b"
      have m: "wf_exp g (nf_to_exp a) m" using atc_ati g by blast
      then obtain j where a: "wf_exp g (a_typ j) (nf_to_exp a)" by (meson wf_exp_type_formed)
      have alg: "alg_subtyping g (nf_to_exp a) b" using atc_ati by blast
      have "wf_subtyp g (nf_to_exp a) b"
      proof (rule alg_subtyping_sound_from_readback[OF _ alg g a b])
        fix t k w
        assume "wf_exp g (a_typ k) t" "nbe_ty g t w"
        then show "wf_exp g (a_typ k) (nf_to_exp w) \<and> wf_exp_eq g (a_typ k) t (nf_to_exp w)"
          by (rule type_readback)
      qed
      with m b show "wf_exp g b m" by (meson wf_exp_subtyp)
    qed
  next
    case ati_typ
    then show ?case by (auto intro: wf_typ)
  next
    case ati_nat
    then show ?case by (auto intro: wf_nat)
  next
    case ati_zero
    then show ?case by (auto intro: wf_zero)
  next
    case ati_succ
    then show ?case by (auto intro: wf_succ wf_nat)
  next
    case (ati_natrec g i a z s m b)
    show ?case
    proof
      assume g: "wf_ctx g"
      have nat: "wf_exp g (a_typ 0) a_nat" using g by (rule wf_nat)
      have "wf_ctx (a_nat # g)" using g nat by (rule wf_ctx_extend)
      with ati_natrec have a: "wf_exp (a_nat # g) (a_typ i) a" by simp
      from ati_natrec g nat have m: "wf_exp g a_nat m" by blast
      have z: "wf_exp g (a_sub a (a_extend a_id a_zero)) z"
        using g a nat ati_natrec by (meson wf_zero wf_exp_instantiate)
      have s: "wf_exp (a # a_nat # g)
          (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) s"
        using ati_natrec a wf_natrec_step_type wf_exp_context by blast
      have "wf_exp g (a_sub a (a_extend a_id m)) (a_natrec a z s m)"
        using a z s m by (rule wf_natrec)
      with ati_natrec nat a m show "wf_exp g (nf_to_exp b) (a_natrec a z s m)"
        by (meson normalize_type wf_exp_instantiate)
    qed
  next
    case ati_pi
    then show ?case by (auto intro: wf_ctx_extend wf_dependent_types_mixed_levels)
  next
    case (ati_fn g i a b m c)
    show ?case
    proof
      assume g: "wf_ctx g"
      let ?a' = "nf_to_exp c"
      let ?b = "nf_to_exp b"
      have a: "wf_exp g (a_typ i) a" using ati_fn g by simp
      from g a have "wf_ctx (a # g)" by (rule wf_ctx_extend)
      with ati_fn have m: "wf_exp (a # g) ?b m" by blast
      have a': "wf_exp g (a_typ i) ?a'" and aa': "wf_exp_eq g (a_typ i) a ?a'"
        using ati_fn a type_readback by blast+
      from m obtain j where b: "wf_exp (a # g) (a_typ j) ?b" by (meson wf_exp_type_formed)
      have b': "wf_exp (?a' # g) (a_typ j) ?b" using a a' aa' b by (rule wf_exp_change_domain)
      have old: "wf_exp g (a_pi a ?b) (a_fn a m)" using a m by (rule wf_fn)
      have new: "wf_exp g (a_typ (max i j)) (a_pi ?a' ?b)"
        using a' b' by (rule wf_dependent_types_mixed_levels(1))
      have amax: "wf_exp g (a_typ (max i j)) a"
        using wf_exp_cumulative[OF g a, of "max i j"] by simp
      have aeq: "wf_exp_eq g (a_typ (max i j)) a ?a'"
      proof (cases "i = max i j")
        case True
        with aa' show ?thesis by simp
      next
        case False
        then have "i < max i j" using max.cobounded1 by (meson le_neq_implies_less)
        with g have "wf_subtyp g (a_typ i) (a_typ (max i j))" by (meson wf_subtyp_univ)
        with aa' wf_typ[OF g] show ?thesis by (meson wf_exp_eq_subtyp)
      qed
      have "wf_exp (a # g) (a_typ (max i j)) ?b"
        using b wf_exp_context wf_exp_cumulative by (meson max.cobounded2)
      then have beq: "wf_exp_eq (a # g) (a_typ (max i j)) ?b ?b" by (rule wf_exp_eq_refl)
      have "wf_exp_eq g (a_typ (max i j)) (a_pi a ?b) (a_pi ?a' ?b)"
        using amax aeq beq by (rule wf_exp_eq_pi_cong)
      with old new show "wf_exp g (nf_to_exp (nf_pi c b)) (a_fn a m)"
        by (simp, meson convert_wf_exp)
    qed
  next
    case (ati_app g a b m n c)
    show ?case
    proof
      assume g: "wf_ctx g"
      let ?a = "nf_to_exp a"
      let ?b = "nf_to_exp b"
      have m: "wf_exp g (a_pi ?a ?b) m" using g ati_app by simp
      from m obtain i where a: "wf_exp g (a_typ i) ?a" and b: "wf_exp (?a # g) (a_typ i) ?b"
        by (meson wf_exp_type_formed wf_dependent_type_components)
      have n: "wf_exp g ?a n" using g a ati_app by blast
      have "wf_exp g (a_sub ?b (a_extend a_id n)) (a_app m n)" using a b m n by (rule wf_app)
      moreover have "wf_exp g (a_typ i) (a_sub ?b (a_extend a_id n))"
        using a b n by (rule wf_exp_instantiate)
      ultimately show "wf_exp g (nf_to_exp c) (a_app m n)"
        using ati_app by (meson normalize_type)
    qed
  next
    case ati_sigma
    then show ?case by (auto intro: wf_ctx_extend wf_dependent_types_mixed_levels)
  next
    case (ati_pair g i a j b m n a' c)
    show ?case
    proof
      assume g: "wf_ctx g"
      have a: "wf_exp g (a_typ i) a" using g ati_pair by simp
      from g a have ag: "wf_ctx (a # g)" by (rule wf_ctx_extend)
      then have b: "wf_exp (a # g) (a_typ j) b" using ati_pair by simp
      have m: "wf_exp g a m" using g a ati_pair by blast
      have n: "wf_exp g (a_sub b (a_extend a_id m)) n"
        using g wf_exp_instantiate[OF a b m] ati_pair by blast
      have ai: "wf_exp g (a_typ (max i j)) a"
        using wf_exp_cumulative[OF g a max.cobounded1] .
      have bj: "wf_exp (a # g) (a_typ (max i j)) b"
        using wf_exp_cumulative[OF ag b max.cobounded2] .
      have "wf_exp g (a_sigma a b) (a_pair m a n b)" using ai bj m n by (rule wf_pair)
      moreover have "nbe_ty g (a_sigma a b) (nf_sigma a' c)"
        using ati_pair by (meson nbe_ty_sigma_intro)
      ultimately show "wf_exp g (nf_to_exp (nf_sigma a' c)) (a_pair m a n b)"
        using wf_dependent_types_mixed_levels(2)[OF a b] by (meson normalize_type)
    qed
  next
    case (ati_fst g a b m)
    show ?case
    proof
      assume "wf_ctx g"
      then have m: "wf_exp g (a_sigma (nf_to_exp a) (nf_to_exp b)) m"
        using ati_fst by simp
      then obtain i where "wf_exp g (a_typ i) (nf_to_exp a)"
        "wf_exp (nf_to_exp a # g) (a_typ i) (nf_to_exp b)"
        by (meson wf_exp_type_formed wf_dependent_type_components)
      with m show "wf_exp g (nf_to_exp a) (a_fst m)" by (meson wf_fst)
    qed
  next
    case (ati_snd g a b m c)
    show ?case
    proof
      assume g: "wf_ctx g"
      let ?a = "nf_to_exp a"
      let ?b = "nf_to_exp b"
      have m: "wf_exp g (a_sigma ?a ?b) m" using g ati_snd by simp
      then obtain i where a: "wf_exp g (a_typ i) ?a" and b: "wf_exp (?a # g) (a_typ i) ?b"
        by (meson wf_exp_type_formed wf_dependent_type_components)
      have "wf_exp g ?a (a_fst m)" using a b m by (rule wf_fst)
      with a b have "wf_exp g (a_typ i) (a_sub ?b (a_extend a_id (a_fst m)))"
        by (meson wf_exp_instantiate)
      moreover have "wf_exp g (a_sub ?b (a_extend a_id (a_fst m))) (a_snd m)"
        using a b m by (rule wf_snd)
      ultimately show "wf_exp g (nf_to_exp c) (a_snd m)" using ati_snd by (meson normalize_type)
    qed
  next
    case ati_eq
    then show ?case by (auto intro: wf_eq)
  next
    case (ati_refl g i a m c n)
    show ?case
    proof
      assume g: "wf_ctx g"
      have a: "wf_exp g (a_typ i) a" and m: "wf_exp g a m" using ati_refl g by auto
      have a': "wf_exp g (a_typ i) (nf_to_exp c)" and eq_a: "wf_exp_eq g (a_typ i) a (nf_to_exp c)"
        using type_readback a ati_refl by blast+
      have n: "wf_exp g a (nf_to_exp n)" and eq_m: "wf_exp_eq g a m (nf_to_exp n)"
        using term_readback m ati_refl by blast+
      have "wf_exp_eq g (a_typ i) (a_eq a m m) (a_eq (nf_to_exp c) (nf_to_exp n) (nf_to_exp n))"
        using eq_a eq_m eq_m by (rule wf_exp_eq_eq_cong)
      moreover have "wf_exp g (a_typ i) (a_eq (nf_to_exp c) (nf_to_exp n) (nf_to_exp n))"
        using a' eq_a n by (meson wf_eq convert_wf_exp)
      moreover have "wf_exp g (a_eq a m m) (a_refl a m)" using a m by (rule wf_refl)
      ultimately show "wf_exp g (nf_to_exp (nf_eq c n n)) (a_refl a m)"
        by (simp, meson convert_wf_exp)
    qed
  next
    case (ati_eqrec g i a x y j b p n c)
    show ?case
    proof
      assume g: "wf_ctx g"
      have a: "wf_exp g (a_typ i) a" and x: "wf_exp g a x" and y: "wf_exp g a y"
        using ati_eqrec g by auto
      have b: "wf_exp (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b"
        using ati_eqrec wf_eqrec_context[OF a] by simp
      have p: "wf_exp (a # g)
        (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0)))) p"
        using ati_eqrec wf_eqrec_branch_type[OF a b] wf_ctx_extend[OF g a] by blast
      have n: "wf_exp g (a_eq a x y) n" using ati_eqrec g a x y by (meson wf_eq)
      have "wf_exp g (a_sub b (a_extend (a_extend (a_extend a_id x) y) n)) (a_eqrec a b p x y n)"
        using a x y b p n by (rule wf_eqrec)
      with ati_eqrec wf_eqrec_result_type[OF a x y n b]
      show "wf_exp g (nf_to_exp c) (a_eqrec a b p x y n)" by (meson normalize_type)
    qed
  next
    case ati_vlookup
    then show ?case by (meson wf_vlookup ctx_lookup_wellformed normalize_type)
  qed
qed

definition neutral_agree where
  "neutral_agree p qv \<longleftrightarrow> (\<forall>k. \<exists>n. read_ne k p n \<and> read_ne k qv n)"

definition type_agree where
  "type_agree a b \<longleftrightarrow> (\<forall>k. \<exists>n. read_typ k a n \<and> read_typ k b n)"

definition value_agree where
  "value_agree a b x y \<longleftrightarrow>
    (\<forall>k. \<exists>n. read_nf k (d_dom a x) n \<and> read_nf k (d_dom b y) n)"

inductive nat_value :: "domain \<Rightarrow> domain \<Rightarrow> bool" where
  nat_zero: "nat_value d_zero d_zero"
| nat_succ: "nat_value x y \<Longrightarrow> nat_value (d_succ x) (d_succ y)"
| nat_neutral: "neutral_agree p qv \<Longrightarrow> nat_value (d_neut a p) (d_neut b qv)"

definition function_value where
  "function_value R S f g \<longleftrightarrow>
    (\<forall>x y. R x y \<longrightarrow> (\<exists>u v. eval_app f x u \<and> eval_app g y v \<and> S x y u v))"

definition pair_value where
  "pair_value R S p qv \<longleftrightarrow>
    (\<exists>x y u v. eval_fst p x \<and> eval_fst qv y \<and> R x y \<and>
      eval_snd p u \<and> eval_snd qv v \<and> S x y u v)"

inductive equality_value ::
  "(domain \<Rightarrow> domain \<Rightarrow> bool) \<Rightarrow> domain \<Rightarrow> domain
    \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> bool"
  for R x x' where
  eq_reflexive: "R x u \<Longrightarrow> R x' u \<Longrightarrow> R u v
    \<Longrightarrow> equality_value R x x' (d_refl u) (d_refl v)"
| eq_neutral: "neutral_agree p qv \<Longrightarrow> equality_value R x x' (d_neut a p) (d_neut b qv)"

inductive semantic_type ::
  "(nat \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> domain \<Rightarrow> domain
    \<Rightarrow> (domain \<Rightarrow> domain \<Rightarrow> bool) \<Rightarrow> bool"
  for lower level where
  sem_universe: "i < level \<Longrightarrow> semantic_type lower level (d_univ i) (d_univ i) (lower i)"
| sem_nat: "semantic_type lower level d_nat d_nat nat_value"
| sem_pi: "semantic_type lower level a a' R \<Longrightarrow>
    (\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
        semantic_type lower level c c' (S x y)) \<Longrightarrow>
    semantic_type lower level (d_pi a r b) (d_pi a' r' b') (function_value R S)"
| sem_sigma: "semantic_type lower level a a' R \<Longrightarrow>
    (\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
        semantic_type lower level c c' (S x y)) \<Longrightarrow>
    semantic_type lower level (d_sigma a r b) (d_sigma a' r' b') (pair_value R S)"
| sem_eq: "semantic_type lower level a a' R \<Longrightarrow> R x y \<Longrightarrow> R x' y' \<Longrightarrow>
    semantic_type lower level (d_eq a x x') (d_eq a' y y') (equality_value R x x')"
| sem_neutral: "neutral_agree p qv \<Longrightarrow>
    semantic_type lower level (d_neut a p) (d_neut b qv)
      (\<lambda>x y. \<exists>c d n m. x = d_neut c n \<and> y = d_neut d m \<and> neutral_agree n m)"

lemma neutral_agree_var:
  "neutral_agree (d_var l) (d_var l)"
  unfolding neutral_agree_def by (meson read_ne_var)

lemma neutral_agree_app:
  "neutral_agree p qv \<Longrightarrow> value_agree a b x y \<Longrightarrow>
    neutral_agree (d_app p (d_dom a x)) (d_app qv (d_dom b y))"
  unfolding neutral_agree_def value_agree_def by (meson read_ne_app)

lemma neutral_agree_projections:
  "neutral_agree p qv \<Longrightarrow> neutral_agree (d_fst p) (d_fst qv)"
  "neutral_agree p qv \<Longrightarrow> neutral_agree (d_snd p) (d_snd qv)"
  unfolding neutral_agree_def by (meson read_ne_fst read_ne_snd)+

lemma nat_values_agree:
  "nat_value x y \<Longrightarrow> value_agree d_nat d_nat x y"
  unfolding value_agree_def neutral_agree_def
  by (induction rule: nat_value.induct)
     (auto intro: read_nf_zero read_nf_succ, meson neutral_agree_def read_nf_nat_neut)

definition semantic_readback where
  "semantic_readback a b R \<longleftrightarrow>
    type_agree a b \<and>
    (\<forall>x y. R x y \<longrightarrow> value_agree a b x y) \<and>
    (\<forall>p qv. neutral_agree p qv \<longrightarrow> R (d_neut a p) (d_neut b qv))"

lemma readback_domain:
  "semantic_readback a b R \<Longrightarrow> type_agree a b"
  by (simp add: semantic_readback_def)

lemma readback_value:
  "semantic_readback a b R \<Longrightarrow> R x y \<Longrightarrow> value_agree a b x y"
  by (auto simp: semantic_readback_def)

lemma readback_reflect:
  "semantic_readback a b R \<Longrightarrow> neutral_agree p qv \<Longrightarrow> R (d_neut a p) (d_neut b qv)"
  by (auto simp: semantic_readback_def)

lemma readback_binder:
  assumes arg: "semantic_readback a a' R"
    and cod: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
        semantic_readback c c' (S x y)"
  shows "\<exists>c c' u v. R (d_neut a (d_var k)) (d_neut a' (d_var k)) \<and>
    read_typ k a u \<and> read_typ k a' u \<and>
    eval_exp b (extend_env r (d_neut a (d_var k))) c \<and>
    eval_exp b' (extend_env r' (d_neut a' (d_var k))) c' \<and>
    semantic_readback c c' (S (d_neut a (d_var k)) (d_neut a' (d_var k))) \<and>
    read_typ (Suc k) c v \<and> read_typ (Suc k) c' v"
proof -
  let ?x = "d_neut a (d_var k)"
  let ?y = "d_neut a' (d_var k)"
  from arg neutral_agree_var have rr: "R ?x ?y" by (rule readback_reflect)
  from readback_domain[OF arg] obtain u where a: "read_typ k a u" "read_typ k a' u"
    unfolding type_agree_def by blast
  from cod[OF rr] obtain c c' where c: "eval_exp b (extend_env r ?x) c"
    "eval_exp b' (extend_env r' ?y) c'" "semantic_readback c c' (S ?x ?y)" by blast
  from readback_domain[OF c(3)] obtain v where d: "read_typ (Suc k) c v" "read_typ (Suc k) c' v"
    unfolding type_agree_def by blast
  show ?thesis using rr a c d by blast
qed

lemma semantic_readback_pi:
  assumes arg: "semantic_readback a a' R"
    and cod: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
        semantic_readback c c' (S x y)"
  shows "semantic_readback (d_pi a r b) (d_pi a' r' b') (function_value R S)"
proof -
  let ?t = "d_pi a r b"
  let ?t' = "d_pi a' r' b'"
  have type_norm: "type_agree ?t ?t'"
    unfolding type_agree_def
  proof
    fix k
    from readback_binder[where a=a and a'=a' and R=R and b=b and b'=b' and r=r and r'=r' and S=S and k=k, OF arg cod] obtain c c' u v where
      a: "read_typ k a u" "read_typ k a' u"
      and c: "eval_exp b (extend_env r (d_neut a (d_var k))) c"
        "eval_exp b' (extend_env r' (d_neut a' (d_var k))) c'"
        "read_typ (Suc k) c v" "read_typ (Suc k) c' v"
      by blast
    have "read_typ k ?t (nf_pi u v)" using a(1) c(1,3) by (rule read_typ_pi)
    moreover have "read_typ k ?t' (nf_pi u v)" using a(2) c(2,4) by (rule read_typ_pi)
    ultimately show "\<exists>n. read_typ k ?t n \<and> read_typ k ?t' n" by blast
  qed
  have value_norm: "value_agree ?t ?t' f g" if fg: "function_value R S f g" for f g
    unfolding value_agree_def
  proof
    fix k
    let ?x = "d_neut a (d_var k)"
    let ?y = "d_neut a' (d_var k)"
    from readback_binder[where a=a and a'=a' and R=R and b=b and b'=b' and r=r and r'=r' and S=S and k=k, OF arg cod] obtain c c' u where basis:
      "R ?x ?y" "read_typ k a u" "read_typ k a' u"
      "eval_exp b (extend_env r ?x) c" "eval_exp b' (extend_env r' ?y) c'"
      "semantic_readback c c' (S ?x ?y)" by blast
    from fg basis(1) obtain p qv where pq: "eval_app f ?x p" "eval_app g ?y qv" "S ?x ?y p qv"
      unfolding function_value_def by blast
    from readback_value[OF basis(6) pq(3)] obtain w where forms:
      "read_nf (Suc k) (d_dom c p) w" "read_nf (Suc k) (d_dom c' qv) w"
      unfolding value_agree_def by blast
    have "read_nf k (d_dom ?t f) (nf_fn u w)" using basis(2) pq(1) basis(4) forms(1) by (rule read_nf_fn)
    moreover have "read_nf k (d_dom ?t' g) (nf_fn u w)"
      using basis(3) pq(2) basis(5) forms(2) by (rule read_nf_fn)
    ultimately show "\<exists>n. read_nf k (d_dom ?t f) n \<and> read_nf k (d_dom ?t' g) n" by blast
  qed
  have reflect: "function_value R S (d_neut ?t p) (d_neut ?t' qv)"
    if pq: "neutral_agree p qv" for p qv
    unfolding function_value_def
  proof (intro allI impI)
    fix x y
    assume rr: "R x y"
    from cod[OF rr] obtain c c' where cs: "eval_exp b (extend_env r x) c"
      "eval_exp b' (extend_env r' y) c'" "semantic_readback c c' (S x y)" by blast
    let ?n = "d_app p (d_dom a x)"
    let ?n' = "d_app qv (d_dom a' y)"
    from pq readback_value[OF arg rr] have "neutral_agree ?n ?n'" by (rule neutral_agree_app)
    from readback_reflect[OF cs(3) this] have "S x y (d_neut c ?n) (d_neut c' ?n')" .
    moreover have "eval_app (d_neut ?t p) x (d_neut c ?n)" using cs(1) by (rule eval_app_neut)
    moreover have "eval_app (d_neut ?t' qv) y (d_neut c' ?n')" using cs(2) by (rule eval_app_neut)
    ultimately show "\<exists>u v. eval_app (d_neut ?t p) x u \<and> eval_app (d_neut ?t' qv) y v \<and> S x y u v"
      by blast
  qed
  show ?thesis using type_norm value_norm reflect unfolding semantic_readback_def by blast
qed

lemma semantic_readback_sigma:
  assumes arg: "semantic_readback a a' R"
    and cod: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
        semantic_readback c c' (S x y)"
  shows "semantic_readback (d_sigma a r b) (d_sigma a' r' b') (pair_value R S)"
proof -
  let ?t = "d_sigma a r b"
  let ?t' = "d_sigma a' r' b'"
  have type_norm: "type_agree ?t ?t'"
    unfolding type_agree_def
  proof
    fix k
    from readback_binder[where a=a and a'=a' and R=R and b=b and b'=b' and r=r and r'=r' and S=S and k=k, OF arg cod] obtain c c' u v where
      a: "read_typ k a u" "read_typ k a' u"
      and c: "eval_exp b (extend_env r (d_neut a (d_var k))) c"
        "eval_exp b' (extend_env r' (d_neut a' (d_var k))) c'"
        "read_typ (Suc k) c v" "read_typ (Suc k) c' v"
      by blast
    have "read_typ k ?t (nf_sigma u v)" using a(1) c(1,3) by (rule read_typ_sigma)
    moreover have "read_typ k ?t' (nf_sigma u v)" using a(2) c(2,4) by (rule read_typ_sigma)
    ultimately show "\<exists>n. read_typ k ?t n \<and> read_typ k ?t' n" by blast
  qed
  have value_norm: "value_agree ?t ?t' p qv" if pair: "pair_value R S p qv" for p qv
    unfolding value_agree_def
  proof
    fix k
    let ?x = "d_neut a (d_var k)"
    let ?y = "d_neut a' (d_var k)"
    from readback_binder[where a=a and a'=a' and R=R and b=b and b'=b' and r=r and r'=r' and S=S and k=k, OF arg cod] obtain c c' u v where basis:
      "read_typ k a u" "read_typ k a' u" "read_typ (Suc k) c v" "read_typ (Suc k) c' v"
      "eval_exp b (extend_env r ?x) c" "eval_exp b' (extend_env r' ?y) c'" by blast
    from pair obtain x y m n where pair': "eval_fst p x" "eval_fst qv y" "R x y"
      "eval_snd p m" "eval_snd qv n" "S x y m n" unfolding pair_value_def by blast
    from cod[OF pair'(3)] obtain d d' where ds: "eval_exp b (extend_env r x) d"
      "eval_exp b' (extend_env r' y) d'" "semantic_readback d d' (S x y)" by blast
    from readback_value[OF arg pair'(3), unfolded value_agree_def] obtain xm where xm:
      "read_nf k (d_dom a x) xm" "read_nf k (d_dom a' y) xm" by blast
    from readback_value[OF ds(3) pair'(6), unfolded value_agree_def] obtain xn where xn:
      "read_nf k (d_dom d m) xn" "read_nf k (d_dom d' n) xn" by blast
    have "read_nf k (d_dom ?t p) (nf_pair xm u xn v)"
      using basis(1,5,3) pair'(1,4) ds(1) xm(1) xn(1) by (rule read_nf_sigma)
    moreover have "read_nf k (d_dom ?t' qv) (nf_pair xm u xn v)"
      using basis(2,6,4) pair'(2,5) ds(2) xm(2) xn(2) by (rule read_nf_sigma)
    ultimately show "\<exists>w. read_nf k (d_dom ?t p) w \<and> read_nf k (d_dom ?t' qv) w" by blast
  qed
  have reflect: "pair_value R S (d_neut ?t p) (d_neut ?t' qv)"
    if pq: "neutral_agree p qv" for p qv
  proof -
    let ?x = "d_neut a (d_fst p)"
    let ?y = "d_neut a' (d_fst qv)"
    have rr: "R ?x ?y" using arg neutral_agree_projections(1)[OF pq] by (rule readback_reflect)
    from cod[OF rr] obtain d d' where ds: "eval_exp b (extend_env r ?x) d"
      "eval_exp b' (extend_env r' ?y) d'" "semantic_readback d d' (S ?x ?y)" by blast
    let ?v = "d_neut d (d_snd p)"
    let ?v' = "d_neut d' (d_snd qv)"
    have "S ?x ?y ?v ?v'" using ds(3) neutral_agree_projections(2)[OF pq] by (rule readback_reflect)
    moreover have "eval_fst (d_neut ?t p) ?x" by (rule eval_fst_neut)
    moreover have "eval_fst (d_neut ?t' qv) ?y" by (rule eval_fst_neut)
    moreover have "eval_snd (d_neut ?t p) ?v" using ds(1) by (rule eval_snd_neut)
    moreover have "eval_snd (d_neut ?t' qv) ?v'" using ds(2) by (rule eval_snd_neut)
    ultimately show ?thesis unfolding pair_value_def using rr by blast
  qed
  show ?thesis using type_norm value_norm reflect unfolding semantic_readback_def by blast
qed

lemma semantic_readback_eq:
  assumes a: "semantic_readback a a' R" and xy: "R x y" and xy': "R x' y'"
  shows "semantic_readback (d_eq a x x') (d_eq a' y y') (equality_value R x x')"
proof -
  let ?t = "d_eq a x x'"
  let ?t' = "d_eq a' y y'"
  have type_norm: "type_agree ?t ?t'"
    unfolding type_agree_def
  proof
    fix k
    from readback_domain[OF a] obtain u where au: "read_typ k a u" "read_typ k a' u"
      unfolding type_agree_def by blast
    from readback_value[OF a xy] obtain v where xv:
      "read_nf k (d_dom a x) v" "read_nf k (d_dom a' y) v" unfolding value_agree_def by blast
    from readback_value[OF a xy'] obtain w where xw:
      "read_nf k (d_dom a x') w" "read_nf k (d_dom a' y') w" unfolding value_agree_def by blast
    have "read_typ k ?t (nf_eq u v w)" using au(1) xv(1) xw(1) by (rule read_typ_eq)
    moreover have "read_typ k ?t' (nf_eq u v w)" using au(2) xv(2) xw(2) by (rule read_typ_eq)
    ultimately show "\<exists>n. read_typ k ?t n \<and> read_typ k ?t' n" by blast
  qed
  have value_norm: "value_agree ?t ?t' u v" if "equality_value R x x' u v" for u v
    using that
  proof cases
    case (eq_reflexive left right)
    show ?thesis
      unfolding value_agree_def
    proof
      fix k
      from readback_domain[OF a] obtain l where l: "read_typ k a l" "read_typ k a' l"
        unfolding type_agree_def by blast
      have "R left right" using eq_reflexive by blast
      from readback_value[OF a this] obtain w where w:
        "read_nf k (d_dom a left) w" "read_nf k (d_dom a' right) w" unfolding value_agree_def by blast
      have "read_nf k (d_dom ?t (d_refl left)) (nf_refl l w)" using l(1) w(1) by (rule read_nf_refl)
      moreover have "read_nf k (d_dom ?t' (d_refl right)) (nf_refl l w)" using l(2) w(2) by (rule read_nf_refl)
      ultimately show "\<exists>n. read_nf k (d_dom ?t u) n \<and> read_nf k (d_dom ?t' v) n"
        using eq_reflexive by blast
    qed
  next
    case (eq_neutral p qv b b')
    then show ?thesis
      unfolding value_agree_def neutral_agree_def by (meson read_nf_eq_neut)
  qed
  show ?thesis using type_norm value_norm unfolding semantic_readback_def
    by (meson equality_value.eq_neutral)
qed

lemma semantic_type_readback:
  assumes sem: "semantic_type lower level a b R"
    and universe_read: "\<And>i x y. i < level \<Longrightarrow> lower i x y \<Longrightarrow> type_agree x y"
    and universe_reflect: "\<And>i c d p qv. i < level \<Longrightarrow> neutral_agree p qv \<Longrightarrow>
      lower i (d_neut c p) (d_neut d qv)"
  shows "semantic_readback a b R"
  using sem
proof (induction rule: semantic_type.induct)
  case (sem_universe i)
  have "type_agree (d_univ i) (d_univ i)" unfolding type_agree_def by (meson read_typ_univ)
  moreover have "value_agree (d_univ i) (d_univ i) x y" if "lower i x y" for x y
    unfolding value_agree_def
  proof
    fix k
    from universe_read[OF sem_universe.hyps that] obtain n where "read_typ k x n" "read_typ k y n"
      unfolding type_agree_def by blast
    then show "\<exists>n. read_nf k (d_dom (d_univ i) x) n \<and> read_nf k (d_dom (d_univ i) y) n"
      by (meson read_nf_type)
  qed
  moreover have "lower i (d_neut (d_univ i) p) (d_neut (d_univ i) qv)" if "neutral_agree p qv" for p qv
    using universe_reflect[OF sem_universe.hyps that] .
  ultimately show ?case unfolding semantic_readback_def by blast
next
  case sem_nat
  have "type_agree d_nat d_nat" unfolding type_agree_def by (meson read_typ_nat)
  with nat_values_agree nat_neutral show ?case unfolding semantic_readback_def by blast
next
  case (sem_pi a a' R b r b' r' S)
  show ?case
  proof (rule semantic_readback_pi[where R=R and S=S and r=r and r'=r' and b=b and b'=b',
                                  OF sem_pi.IH(1)])
    fix x y
    assume "R x y"
    from sem_pi.IH(2)[OF this] show "\<exists>c c'.
      eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
      semantic_readback c c' (S x y)" by blast
  qed
next
  case (sem_sigma a a' R b r b' r' S)
  show ?case
  proof (rule semantic_readback_sigma[where R=R and S=S and r=r and r'=r' and b=b and b'=b',
                                     OF sem_sigma.IH(1)])
    fix x y
    assume "R x y"
    from sem_sigma.IH(2)[OF this] show "\<exists>c c'.
      eval_exp b (extend_env r x) c \<and> eval_exp b' (extend_env r' y) c' \<and>
      semantic_readback c c' (S x y)" by blast
  qed
next
  case sem_eq
  show ?case using sem_eq.IH sem_eq.hyps(2,3) by (rule semantic_readback_eq)
next
  case (sem_neutral p qv a b)
  let ?R = "\<lambda>x y. \<exists>c d n m. x = d_neut c n \<and> y = d_neut d m \<and> neutral_agree n m"
  have "type_agree (d_neut a p) (d_neut b qv)"
    using sem_neutral.hyps unfolding type_agree_def neutral_agree_def by (meson read_typ_neut)
  moreover have "value_agree (d_neut a p) (d_neut b qv) x y" if "?R x y" for x y
  proof -
    from that obtain c d n m where "x = d_neut c n" "y = d_neut d m" "neutral_agree n m" by blast
    then show ?thesis unfolding value_agree_def neutral_agree_def by (meson read_nf_neut)
  qed
  moreover have "?R (d_neut (d_neut a p) n) (d_neut (d_neut b qv) m)"
    if "neutral_agree n m" for n m using that by blast
  ultimately show ?case unfolding semantic_readback_def by blast
qed

fun universe_chain :: "nat \<Rightarrow> nat \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> bool" where
  "universe_chain 0 j a b = False"
| "universe_chain (Suc i) j a b =
    (if j = i then \<exists>R. semantic_type (universe_chain i) i a b R
     else universe_chain i j a b)"

abbreviation type_relation where
  "type_relation i a b R \<equiv> semantic_type (universe_chain i) i a b R"

lemma universe_chain_below:
  "j < i \<Longrightarrow> universe_chain i j a b \<longleftrightarrow> (\<exists>R. type_relation j a b R)"
proof (induction i)
  case 0
  then show ?case by simp
next
  case (Suc i)
  then show ?case by (cases "j = i") simp_all
qed

lemma universe_readback:
  "type_relation i a b R \<Longrightarrow> semantic_readback a b R"
proof (induction i arbitrary: a b R rule: less_induct)
  case (less i)
  show ?case
  proof (rule semantic_type_readback[OF less.prems])
    fix j x y
    assume j: "j < i" and "universe_chain i j x y"
    then obtain S where "type_relation j x y S" by (auto simp: universe_chain_below)
    from less.IH[OF j this] show "type_agree x y" by (rule readback_domain)
  next
    fix j c d p qv
    assume "j < i" "neutral_agree p qv"
    then show "universe_chain i j (d_neut c p) (d_neut d qv)"
      by (auto simp: universe_chain_below intro: sem_neutral)
  qed
qed

lemma nbe_ty_from_type_relation:
  assumes env: "initial_env g r"
    and ev: "eval_exp a r d" "eval_exp b r e"
    and sem: "type_relation i d e R"
  shows "\<exists>v. nbe_ty g a v \<and> nbe_ty g b v"
proof -
  from readback_domain[OF universe_readback[OF sem]] obtain v where
    "read_typ (length g) d v" "read_typ (length g) e v"
    unfolding type_agree_def by blast
  with env ev show ?thesis by (meson nbe_ty_run)
qed

lemma nbe_from_value_relation:
  assumes env: "initial_env g r"
    and ev: "eval_exp a r d" "eval_exp m r x" "eval_exp n r y"
    and sem: "type_relation i d d R" and rel: "R x y"
  shows "\<exists>v. nbe g m a v \<and> nbe g n a v"
proof -
  from readback_value[OF universe_readback[OF sem] rel] obtain v where
    "read_nf (length g) (d_dom d x) v" "read_nf (length g) (d_dom d y) v"
    unfolding value_agree_def by blast
  with env ev show ?thesis by (meson nbe_run)
qed

lemma nbe_ty_equal_from_type_relation:
  assumes "nbe_ty g a x" "nbe_ty g b y" "initial_env g r"
    "eval_exp a r d" "eval_exp b r e" "type_relation i d e R"
  shows "x = y"
proof -
  from nbe_ty_from_type_relation[OF assms(3,4,5,6)] obtain v where nf: "nbe_ty g a v" "nbe_ty g b v"
    by blast
  from nbe_ty_unique[OF assms(1) nf(1)] nbe_ty_unique[OF assms(2) nf(2)] show ?thesis by simp
qed

lemma function_value_cong:
  assumes "\<And>x y. R x y \<Longrightarrow> S x y = T x y"
  shows "function_value R S = function_value R T"
  using assms unfolding function_value_def by (intro ext) metis

lemma pair_value_cong:
  assumes "\<And>x y. R x y \<Longrightarrow> S x y = T x y"
  shows "pair_value R S = pair_value R T"
  using assms unfolding pair_value_def by (intro ext) metis

lemma semantic_type_unique_left:
  assumes "semantic_type lower k a b R" "semantic_type lower k a c T"
  shows "R = T"
  using assms
proof (induction arbitrary: c T rule: semantic_type.induct)
  case (sem_universe i)
  from sem_universe.prems show ?case by (cases rule: semantic_type.cases) auto
next
  case sem_nat
  from sem_nat.prems show ?case by (cases rule: semantic_type.cases) auto
next
  case (sem_pi a a' R e r e' s S)
  from sem_pi.prems obtain c' t e'' T' U where
    dom: "semantic_type lower k a c' T'"
    and out: "T = function_value T' U"
    and fibers: "\<And>x y. T' x y \<Longrightarrow>
      \<exists>d d'. eval_exp e (extend_env r x) d \<and> eval_exp e'' (extend_env t y) d' \<and>
        semantic_type lower k d d' (U x y)"
    by (cases rule: semantic_type.cases) (auto intro!: that)
  have rt: "R = T'" by (rule sem_pi.IH(1)[OF dom])
  show ?case unfolding out rt
  proof (rule function_value_cong)
    fix x y assume xy: "T' x y"
    obtain d d' where ev: "eval_exp e (extend_env r x) d"
      and st: "semantic_type lower k d d' (U x y)"
      using fibers[OF xy] by blast
    have "R x y" using xy rt by simp
    then show "S x y = U x y"
      using sem_pi.IH(2) ev st eval_unique(1) by metis
  qed
next
  case (sem_sigma a a' R e r e' s S)
  from sem_sigma.prems obtain c' t e'' T' U where
    dom: "semantic_type lower k a c' T'"
    and out: "T = pair_value T' U"
    and fibers: "\<And>x y. T' x y \<Longrightarrow>
      \<exists>d d'. eval_exp e (extend_env r x) d \<and> eval_exp e'' (extend_env t y) d' \<and>
        semantic_type lower k d d' (U x y)"
    by (cases rule: semantic_type.cases) (auto intro!: that)
  have rt: "R = T'" by (rule sem_sigma.IH(1)[OF dom])
  show ?case unfolding out rt
  proof (rule pair_value_cong)
    fix x y assume xy: "T' x y"
    obtain d d' where ev: "eval_exp e (extend_env r x) d"
      and st: "semantic_type lower k d d' (U x y)"
      using fibers[OF xy] by blast
    have "R x y" using xy rt by simp
    then show "S x y = U x y"
      using sem_sigma.IH(2) ev st eval_unique(1) by metis
  qed
next
  case (sem_eq a a' R x y x' y')
  from sem_eq.prems obtain c' T' where
    "semantic_type lower k a c' T'" "T = equality_value T' x x'"
    by (cases rule: semantic_type.cases) (auto intro!: that)
  with sem_eq.IH show ?case by blast
next
  case sem_neutral
  from sem_neutral.prems show ?case by (cases rule: semantic_type.cases) auto
qed

lemma semantic_type_cumulative:
  assumes "semantic_type lower k a b R" "k \<le> l"
    and "\<And>j. j < k \<Longrightarrow> lower j = upper j"
  shows "semantic_type upper l a b R"
  using assms(1)
proof (induction rule: semantic_type.induct)
  case sem_universe
  with assms(2,3) show ?case by (metis less_le_trans semantic_type.sem_universe)
next
  case sem_nat
  then show ?case by (rule semantic_type.sem_nat)
next
  case sem_pi
  then show ?case by (metis semantic_type.sem_pi)
next
  case sem_sigma
  then show ?case by (metis semantic_type.sem_sigma)
next
  case sem_eq
  then show ?case by (metis semantic_type.sem_eq)
next
  case sem_neutral
  then show ?case by (rule semantic_type.sem_neutral)
qed

lemma type_relation_cumulative:
  assumes "type_relation i a b R" "i \<le> j"
  shows "type_relation j a b R"
proof (rule semantic_type_cumulative[OF assms])
  fix k assume "k < i"
  then have "k < j" using assms(2) by simp
  with \<open>k < i\<close> show "universe_chain i k = universe_chain j k"
    by (intro ext) (simp add: universe_chain_below)
qed

definition partial_equiv where
  "partial_equiv R \<longleftrightarrow> symp R \<and> transp R"

lemma partial_equiv_sym:
  "partial_equiv R \<Longrightarrow> R x y \<Longrightarrow> R y x"
  unfolding partial_equiv_def symp_def by blast

lemma partial_equiv_trans:
  "partial_equiv R \<Longrightarrow> R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
  unfolding partial_equiv_def transp_def by blast

lemma partial_equiv_refl:
  "partial_equiv R \<Longrightarrow> R x y \<Longrightarrow> R x x \<and> R y y"
  by (meson partial_equiv_sym partial_equiv_trans)

lemma neutral_agree_per: "partial_equiv neutral_agree"
  unfolding partial_equiv_def symp_def transp_def
proof (intro conjI allI impI)
  fix p qv assume "neutral_agree p qv"
  then show "neutral_agree qv p" unfolding neutral_agree_def by blast
next
  fix p qv r assume pq: "neutral_agree p qv" and qr: "neutral_agree qv r"
  show "neutral_agree p r"
  unfolding neutral_agree_def
  proof
    fix k
    from pq qr obtain u v where "read_ne k p u" "read_ne k qv u" "read_ne k qv v" "read_ne k r v"
      unfolding neutral_agree_def by blast
    then show "\<exists>n. read_ne k p n \<and> read_ne k r n"
      by (metis read_unique(2))
  qed
qed

lemma nat_value_sym:
  "nat_value x y \<Longrightarrow> nat_value y x"
  by (induction rule: nat_value.induct) (auto intro: nat_value.intros partial_equiv_sym[OF neutral_agree_per])

lemma nat_value_trans:
  "nat_value x y \<Longrightarrow> nat_value y z \<Longrightarrow> nat_value x z"
proof (induction arbitrary: z rule: nat_value.induct)
  case nat_zero
  from nat_zero.prems show ?case by (cases rule: nat_value.cases) (auto intro: nat_value.intros)
next
  case nat_succ
  from nat_succ.prems show ?case using nat_succ.IH
    by (cases rule: nat_value.cases) (auto intro: nat_value.nat_succ)
next
  case nat_neutral
  from nat_neutral.prems show ?case using nat_neutral.hyps
    by (cases rule: nat_value.cases) (auto intro: nat_value.nat_neutral partial_equiv_trans[OF neutral_agree_per])
qed

lemma nat_value_per: "partial_equiv nat_value"
  unfolding partial_equiv_def symp_def transp_def using nat_value_sym nat_value_trans by blast

lemma neutral_value_per:
  "partial_equiv (\<lambda>x y. \<exists>c d p qv. x = d_neut c p \<and> y = d_neut d qv \<and> neutral_agree p qv)"
  unfolding partial_equiv_def symp_def transp_def
  by (auto dest: partial_equiv_sym[OF neutral_agree_per] partial_equiv_trans[OF neutral_agree_per])

inductive_simps equality_value_simps:
  "equality_value R x x' (d_refl u) v"
  "equality_value R x x' (d_neut a p) v"

lemma equality_value_per:
  assumes "partial_equiv R"
  shows "partial_equiv (equality_value R x x')"
proof -
  have sy: "\<And>u v. equality_value R x x' u v \<Longrightarrow> equality_value R x x' v u"
    by (erule equality_value.cases)
      (meson equality_value.intros partial_equiv_sym[OF assms] partial_equiv_trans[OF assms]
        partial_equiv_sym[OF neutral_agree_per])+
  have tr: "\<And>u v w. equality_value R x x' u v \<Longrightarrow> equality_value R x x' v w
      \<Longrightarrow> equality_value R x x' u w"
  proof -
    fix u v w assume "equality_value R x x' u v" "equality_value R x x' v w"
    then show "equality_value R x x' u w"
      by (cases rule: equality_value.cases)
        (auto simp: equality_value_simps intro: equality_value.intros partial_equiv_trans[OF assms]
          partial_equiv_trans[OF neutral_agree_per])
  qed
  show ?thesis unfolding partial_equiv_def symp_def transp_def using sy tr by blast
qed

lemma equality_value_change_endpoints:
  assumes r: "partial_equiv R" and xy: "R x y" and xy': "R x' y'"
  shows "equality_value R x x' = equality_value R y y'"
proof (intro ext iffI)
  fix u v
  assume "equality_value R x x' u v"
  then show "equality_value R y y' u v"
    by cases (meson equality_value.intros partial_equiv_trans[OF r] partial_equiv_sym[OF r] xy xy')+
next
  fix u v
  assume "equality_value R y y' u v"
  then show "equality_value R x x' u v"
    by cases (meson equality_value.intros partial_equiv_trans[OF r] xy xy')+
qed

definition fiber_coherent where
  "fiber_coherent R S \<longleftrightarrow>
    (\<forall>x y z w. R x y \<longrightarrow> R z w \<longrightarrow> R x z \<longrightarrow> S x y = S z w)"

lemma fiber_coherent_on:
  "fiber_coherent R S \<Longrightarrow> R x y \<Longrightarrow> R z w \<Longrightarrow> R x z \<Longrightarrow> S x y = S z w"
  unfolding fiber_coherent_def by blast

lemma function_value_per:
  assumes r: "partial_equiv R"
    and s: "\<And>x y. R x y \<Longrightarrow> partial_equiv (S x y)"
    and co: "fiber_coherent R S"
  shows "partial_equiv (function_value R S)"
proof (unfold partial_equiv_def symp_def transp_def, intro conjI allI impI)
  fix f g assume fg: "function_value R S f g"
  show "function_value R S g f"
    unfolding function_value_def
  proof (intro allI impI)
    fix x y assume xy: "R x y"
    from partial_equiv_sym[OF r xy] have yx: "R y x" .
    from fg yx obtain u v where "eval_app f y v" "eval_app g x u" "S y x v u"
      unfolding function_value_def by blast
    with fiber_coherent_on[OF co yx xy yx] partial_equiv_sym[OF s[OF xy]]
    show "\<exists>u v. eval_app g x u \<and> eval_app f y v \<and> S x y u v" by metis
  qed
next
  fix f g h assume fg: "function_value R S f g" and gh: "function_value R S g h"
  show "function_value R S f h"
    unfolding function_value_def
  proof (intro allI impI)
    fix x y assume xy: "R x y"
    have yy: "R y y" using partial_equiv_refl[OF r xy] by blast
    from fg xy obtain u v where "eval_app f x u" "eval_app g y v" "S x y u v"
      unfolding function_value_def by blast
    moreover from gh yy obtain v' w where "eval_app g y v'" "eval_app h y w" "S y y v' w"
      unfolding function_value_def by blast
    ultimately show "\<exists>u w. eval_app f x u \<and> eval_app h y w \<and> S x y u w"
      using eval_unique(3) fiber_coherent_on[OF co xy yy xy] partial_equiv_trans[OF s[OF xy]]
      by metis
  qed
qed

lemma pair_value_per:
  assumes r: "partial_equiv R"
    and s: "\<And>x y. R x y \<Longrightarrow> partial_equiv (S x y)"
    and co: "fiber_coherent R S"
  shows "partial_equiv (pair_value R S)"
proof (unfold partial_equiv_def symp_def transp_def, intro conjI allI impI)
  fix f g assume fg: "pair_value R S f g"
  then obtain x y u v where ev: "eval_fst f x" "eval_fst g y" "eval_snd f u" "eval_snd g v"
     and xy: "R x y" and uv: "S x y u v"
    unfolding pair_value_def by blast
  have yx: "R y x" by (rule partial_equiv_sym[OF r xy])
  from fiber_coherent_on[OF co xy yx xy] uv partial_equiv_sym[OF s[OF yx]]
  have "S y x v u" by metis
  with ev yx show "pair_value R S g f" unfolding pair_value_def by blast
next
  fix f g h assume fg: "pair_value R S f g" and gh: "pair_value R S g h"
  from fg obtain x y u v where ev: "eval_fst f x" "eval_fst g y" "eval_snd f u" "eval_snd g v"
     and xy: "R x y" and uv: "S x y u v"
    unfolding pair_value_def by blast
  from gh obtain y' z v' w where "eval_fst g y'" "eval_fst h z" "eval_snd g v'" "eval_snd h w"
    "R y' z" "S y' z v' w" unfolding pair_value_def by blast
  with eval_fst_unique[OF ev(2)] eval_unique(4)[OF ev(4)]
  have yz: "R y z" and vw: "S y z v w" and hz: "eval_fst h z" "eval_snd h w" by metis+
  have xz: "R x z" by (rule partial_equiv_trans[OF r xy yz])
  have "S x z u w"
    using uv vw fiber_coherent_on[OF co xy xz] fiber_coherent_on[OF co xz yz xy]
      partial_equiv_refl[OF r xy] partial_equiv_trans[OF s[OF xz]]
    by metis
  with ev hz xz show "pair_value R S f h" unfolding pair_value_def by blast
qed

lemma semantic_fiber_coherence:
  assumes r: "partial_equiv R"
    and fibers: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env e x) c \<and> eval_exp b' (extend_env e' y) c' \<and>
        semantic_type lower k c c' (S x y) \<and> semantic_type lower k c' c (S x y)"
  shows "fiber_coherent R S"
proof (unfold fiber_coherent_def, intro allI impI)
  fix x y z w assume xy: "R x y" and zw: "R z w" and xz: "R x z"
  from fibers[OF xy] obtain c d where c: "eval_exp b (extend_env e x) c"
    and cd: "semantic_type lower k c d (S x y)" by blast
  from fibers[OF partial_equiv_trans[OF r xz zw]] obtain c' f where
    c': "eval_exp b (extend_env e x) c'" and f: "eval_exp b' (extend_env e' w) f"
    and cf: "semantic_type lower k c' f (S x w)" and fc: "semantic_type lower k f c' (S x w)" by blast
  from fibers[OF zw] obtain f' g where f': "eval_exp b' (extend_env e' w) f'"
    and fg: "semantic_type lower k f' g (S z w)" by blast
  from cd cf eval_unique(1)[OF c c'] have "S x y = S x w"
    by (metis semantic_type_unique_left)
  moreover from fc fg eval_unique(1)[OF f f'] have "S x w = S z w"
    by (metis semantic_type_unique_left)
  ultimately show "S x y = S z w" by simp
qed

lemma semantic_fiber_swap:
  assumes r: "partial_equiv R" and co: "fiber_coherent R S"
    and fibers: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env e x) c \<and> eval_exp b' (extend_env e' y) c' \<and>
        semantic_type lower k c' c (S x y)"
    and xy: "R x y"
  shows "\<exists>c' c. eval_exp b' (extend_env e' x) c' \<and> eval_exp b (extend_env e y) c \<and>
        semantic_type lower k c' c (S x y)"
proof -
  have yx: "R y x" by (rule partial_equiv_sym[OF r xy])
  from fibers[OF yx] fiber_coherent_on[OF co xy yx xy] show ?thesis by metis
qed

lemma semantic_type_per_sym:
  assumes "semantic_type lower k a b R"
    and per: "\<And>i. i < k \<Longrightarrow> partial_equiv (lower i)"
  shows "partial_equiv R \<and> semantic_type lower k b a R"
  using assms(1)
proof (induction rule: semantic_type.induct)
  case sem_universe
  then show ?case by (meson per semantic_type.sem_universe)
next
  case sem_nat
  show ?case by (blast intro: nat_value_per semantic_type.sem_nat)
next
  case (sem_pi a a' R b e b' e' S)
  from sem_pi.IH(1) have dom: "partial_equiv R" "semantic_type lower k a' a R" by blast+
  from sem_pi.IH(2) have fibers: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env e x) c \<and> eval_exp b' (extend_env e' y) c' \<and>
        semantic_type lower k c c' (S x y) \<and> semantic_type lower k c' c (S x y)"
    and fibers_per: "\<And>x y. R x y \<Longrightarrow> partial_equiv (S x y)"
    by blast+
  have co: "fiber_coherent R S" by (rule semantic_fiber_coherence[OF dom(1) fibers])
  have swap: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c' c. eval_exp b' (extend_env e' x) c' \<and> eval_exp b (extend_env e y) c \<and>
        semantic_type lower k c' c (S x y)"
    by (rule semantic_fiber_swap[OF dom(1) co]) (use fibers in blast)+
  from function_value_per[OF dom(1) fibers_per co] semantic_type.sem_pi[OF dom(2) swap]
  show ?case by blast
next
  case (sem_sigma a a' R b e b' e' S)
  from sem_sigma.IH(1) have dom: "partial_equiv R" "semantic_type lower k a' a R" by blast+
  from sem_sigma.IH(2) have fibers: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env e x) c \<and> eval_exp b' (extend_env e' y) c' \<and>
        semantic_type lower k c c' (S x y) \<and> semantic_type lower k c' c (S x y)"
    and fibers_per: "\<And>x y. R x y \<Longrightarrow> partial_equiv (S x y)"
    by blast+
  have co: "fiber_coherent R S" by (rule semantic_fiber_coherence[OF dom(1) fibers])
  have swap: "\<And>x y. R x y \<Longrightarrow>
      \<exists>c' c. eval_exp b' (extend_env e' x) c' \<and> eval_exp b (extend_env e y) c \<and>
        semantic_type lower k c' c (S x y)"
    by (rule semantic_fiber_swap[OF dom(1) co]) (use fibers in blast)+
  from pair_value_per[OF dom(1) fibers_per co] semantic_type.sem_sigma[OF dom(2) swap]
  show ?case by blast
next
  case (sem_eq a a' R x y x' y')
  from sem_eq.IH have per: "partial_equiv R" and dom: "semantic_type lower k a' a R" by blast+
  from partial_equiv_sym[OF per sem_eq.hyps(2)] partial_equiv_sym[OF per sem_eq.hyps(3)]
  have "semantic_type lower k (d_eq a' y y') (d_eq a x x') (equality_value R y y')"
    by (rule semantic_type.sem_eq[OF dom])
  with equality_value_per[OF per] equality_value_change_endpoints[OF per sem_eq.hyps(2,3)]
  show ?case by metis
next
  case (sem_neutral p qv a b)
  show ?case
  proof (intro conjI)
    show "partial_equiv (\<lambda>x y. \<exists>c d p qv. x = d_neut c p \<and> y = d_neut d qv \<and> neutral_agree p qv)"
      by (rule neutral_value_per)
  next
    from partial_equiv_sym[OF neutral_agree_per sem_neutral.hyps]
    show "semantic_type lower k (d_neut b qv) (d_neut a p)
      (\<lambda>x y. \<exists>c d p qv. x = d_neut c p \<and> y = d_neut d qv \<and> neutral_agree p qv)"
      by (rule semantic_type.sem_neutral)
  qed
qed

lemma semantic_pi_leftE:
  assumes "semantic_type lower k (d_pi a e b) p T"
  obtains a' e' b' R S where "p = d_pi a' e' b'" "T = function_value R S"
    "semantic_type lower k a a' R"
    "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env e x) c \<and> eval_exp b' (extend_env e' y) c' \<and>
        semantic_type lower k c c' (S x y)"
  using assms by (cases rule: semantic_type.cases) (auto intro!: that)

lemma semantic_sigma_leftE:
  assumes "semantic_type lower k (d_sigma a e b) p T"
  obtains a' e' b' R S where "p = d_sigma a' e' b'" "T = pair_value R S"
    "semantic_type lower k a a' R"
    "\<And>x y. R x y \<Longrightarrow>
      \<exists>c c'. eval_exp b (extend_env e x) c \<and> eval_exp b' (extend_env e' y) c' \<and>
        semantic_type lower k c c' (S x y)"
  using assms by (cases rule: semantic_type.cases) (auto intro!: that)

lemma semantic_eq_leftE:
  assumes "semantic_type lower k (d_eq a x x') p T"
  obtains a' y y' R where "p = d_eq a' y y'" "T = equality_value R x x'"
    "semantic_type lower k a a' R" "R x y" "R x' y'"
  using assms by (cases rule: semantic_type.cases) (auto intro!: that)

lemma semantic_type_trans:
  assumes "semantic_type lower k a b R" "semantic_type lower k b c T"
    and per: "\<And>i. i < k \<Longrightarrow> partial_equiv (lower i)"
  shows "semantic_type lower k a c R"
  using assms(1,2)
proof (induction arbitrary: c T rule: semantic_type.induct)
  case sem_universe
  from sem_universe.prems show ?case by (cases rule: semantic_type.cases) (auto intro: semantic_type.sem_universe)
next
  case sem_nat
  from sem_nat.prems show ?case by (cases rule: semantic_type.cases) (auto intro: semantic_type.sem_nat)
next
  case (sem_pi a a' R b r b' r' S)
  obtain a'' r'' b'' T' U where
    c: "c = d_pi a'' r'' b''" and dom: "semantic_type lower k a' a'' T'" and
    fibers: "\<And>x y. T' x y \<Longrightarrow>
      \<exists>d d'. eval_exp b' (extend_env r' x) d \<and> eval_exp b'' (extend_env r'' y) d' \<and>
        semantic_type lower k d d' (U x y)"
  proof (rule semantic_pi_leftE[OF sem_pi.prems])
    fix u v w Q V
    assume "c = d_pi u v w" "T = function_value Q V"
      "semantic_type lower k a' u Q"
      "\<And>x y. Q x y \<Longrightarrow>
        \<exists>d d'. eval_exp b' (extend_env r' x) d \<and> eval_exp w (extend_env v y) d' \<and>
          semantic_type lower k d d' (V x y)"
    from this(1,3,4) show thesis by (rule that)
  qed
  from semantic_type_per_sym[OF sem_pi.hyps(1) per] have pr: "partial_equiv R"
    and rev: "semantic_type lower k a' a R" by blast+
  have eq: "T' = R" by (rule semantic_type_unique_left[OF dom rev])
  have left: "semantic_type lower k a a'' R" by (rule sem_pi.IH(1)[OF dom])
  show ?case unfolding c
  proof (rule semantic_type.sem_pi[OF left])
    fix x y assume xy: "R x y"
    have yy: "T' y y" using eq partial_equiv_refl[OF pr xy] by simp
    from fibers[OF yy] obtain d d' where
      d: "eval_exp b' (extend_env r' y) d" and d': "eval_exp b'' (extend_env r'' y) d'"
      and st: "semantic_type lower k d d' (U y y)" by blast
    from sem_pi.IH(2)[OF xy] obtain v w where ev: "eval_exp b (extend_env r x) v"
      "eval_exp b' (extend_env r' y) w"
      and tr: "\<And>c T. semantic_type lower k w c T \<Longrightarrow> semantic_type lower k v c (S x y)"
      by blast
    from eval_unique(1)[OF ev(2) d] st have "semantic_type lower k w d' (U y y)" by simp
    from tr[OF this] ev(1) d'
    show "\<exists>v v'. eval_exp b (extend_env r x) v \<and> eval_exp b'' (extend_env r'' y) v' \<and>
      semantic_type lower k v v' (S x y)" by blast
  qed
next
  case (sem_sigma a a' R b r b' r' S)
  obtain a'' r'' b'' T' U where
    c: "c = d_sigma a'' r'' b''" and dom: "semantic_type lower k a' a'' T'" and
    fibers: "\<And>x y. T' x y \<Longrightarrow>
      \<exists>d d'. eval_exp b' (extend_env r' x) d \<and> eval_exp b'' (extend_env r'' y) d' \<and>
        semantic_type lower k d d' (U x y)"
  proof (rule semantic_sigma_leftE[OF sem_sigma.prems])
    fix u v w Q V
    assume "c = d_sigma u v w" "T = pair_value Q V"
      "semantic_type lower k a' u Q"
      "\<And>x y. Q x y \<Longrightarrow>
        \<exists>d d'. eval_exp b' (extend_env r' x) d \<and> eval_exp w (extend_env v y) d' \<and>
          semantic_type lower k d d' (V x y)"
    from this(1,3,4) show thesis by (rule that)
  qed
  from semantic_type_per_sym[OF sem_sigma.hyps(1) per] have pr: "partial_equiv R"
    and rev: "semantic_type lower k a' a R" by blast+
  have eq: "T' = R" by (rule semantic_type_unique_left[OF dom rev])
  have left: "semantic_type lower k a a'' R" by (rule sem_sigma.IH(1)[OF dom])
  show ?case unfolding c
  proof (rule semantic_type.sem_sigma[OF left])
    fix x y assume xy: "R x y"
    have yy: "T' y y" using eq partial_equiv_refl[OF pr xy] by simp
    from fibers[OF yy] obtain d d' where
      d: "eval_exp b' (extend_env r' y) d" and d': "eval_exp b'' (extend_env r'' y) d'"
      and st: "semantic_type lower k d d' (U y y)" by blast
    from sem_sigma.IH(2)[OF xy] obtain v w where ev: "eval_exp b (extend_env r x) v"
      "eval_exp b' (extend_env r' y) w"
      and tr: "\<And>c T. semantic_type lower k w c T \<Longrightarrow> semantic_type lower k v c (S x y)"
      by blast
    from eval_unique(1)[OF ev(2) d] st have "semantic_type lower k w d' (U y y)" by simp
    from tr[OF this] ev(1) d'
    show "\<exists>v v'. eval_exp b (extend_env r x) v \<and> eval_exp b'' (extend_env r'' y) v' \<and>
      semantic_type lower k v v' (S x y)" by blast
  qed
next
  case (sem_eq a a' R x y x' y')
  obtain a'' z z' T' where
    c: "c = d_eq a'' z z'" and dom: "semantic_type lower k a' a'' T'"
    and yz: "T' y z" "T' y' z'"
  proof (rule semantic_eq_leftE[OF sem_eq.prems])
    fix u v w Q
    assume "c = d_eq u v w" "T = equality_value Q y y'" "semantic_type lower k a' u Q" "Q y v" "Q y' w"
    from this(1,3,4,5) show thesis by (rule that)
  qed
  from semantic_type_per_sym[OF sem_eq.hyps(1) per] have pr: "partial_equiv R"
    and rev: "semantic_type lower k a' a R" by blast+
  have eq: "T' = R" by (rule semantic_type_unique_left[OF dom rev])
  from sem_eq.hyps(2,3) yz[unfolded eq] partial_equiv_trans[OF pr]
  show ?case unfolding c by (meson semantic_type.sem_eq sem_eq.IH[OF dom])
next
  case (sem_neutral p qv a b)
  from sem_neutral.prems obtain d n where "c = d_neut d n" "neutral_agree qv n"
    by (cases rule: semantic_type.cases) (auto intro: that)
  from semantic_type.sem_neutral[OF partial_equiv_trans[OF neutral_agree_per sem_neutral.hyps this(2)]]
    this(1) show ?case by simp
qed

lemma type_relation_properties:
  "(\<forall>j < k. partial_equiv (universe_chain k j)) \<and>
   (\<forall>a b R. type_relation k a b R \<longrightarrow>
     partial_equiv R \<and> type_relation k b a R \<and>
     (\<forall>c T. type_relation k b c T \<longrightarrow> type_relation k a c R))"
proof (induction k rule: less_induct)
  case (less k)
  have per: "\<And>j. j < k \<Longrightarrow> partial_equiv (universe_chain k j)"
  proof (unfold partial_equiv_def symp_def transp_def, intro conjI allI impI)
    fix j a b assume j: "j < k" and ab: "universe_chain k j a b"
    from ab obtain R where R: "type_relation j a b R"
      unfolding universe_chain_below[OF j] by blast
    from less.IH[OF j] R have "type_relation j b a R" by blast
    then show "universe_chain k j b a" unfolding universe_chain_below[OF j] by blast
  next
    fix j a b c assume j: "j < k" and ab: "universe_chain k j a b" and bc: "universe_chain k j b c"
    from ab bc obtain R T where "type_relation j a b R" "type_relation j b c T"
      unfolding universe_chain_below[OF j] by blast
    with less.IH[OF j] have "type_relation j a c R" by blast
    then show "universe_chain k j a c" unfolding universe_chain_below[OF j] by blast
  qed
  show ?case
  proof (intro conjI allI impI)
    fix j assume "j < k"
    then show "partial_equiv (universe_chain k j)" by (rule per)
  next
    fix a b R assume ab: "type_relation k a b R"
    from semantic_type_per_sym[OF ab per] show "partial_equiv R" "type_relation k b a R" by blast+
  next
    fix a b c R T assume ab: "type_relation k a b R" and bc: "type_relation k b c T"
    show "type_relation k a c R" by (rule semantic_type_trans[OF ab bc per])
  qed
qed

lemma type_relation_per:
  "type_relation k a b R \<Longrightarrow> partial_equiv R"
  using type_relation_properties by blast

lemma type_relation_sym:
  "type_relation k a b R \<Longrightarrow> type_relation k b a R"
  using type_relation_properties by blast

lemma type_relation_trans:
  "type_relation k a b R \<Longrightarrow> type_relation k b c T \<Longrightarrow> type_relation k a c R"
  using type_relation_properties by blast

lemma type_relation_unique:
  assumes "type_relation i a b R" "type_relation j a c S"
  shows "R = S"
proof -
  have "type_relation (max i j) a b R" "type_relation (max i j) a c S"
    by (meson assms max.cobounded1 max.cobounded2 type_relation_cumulative)+
  then show ?thesis by (rule semantic_type_unique_left)
qed

inductive related_env :: "exp list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> bool" where
  related_empty: "related_env [] r s"
| related_extend: "related_env g r s \<Longrightarrow> eval_exp a r d \<Longrightarrow> eval_exp a s e
    \<Longrightarrow> type_relation i d e R \<Longrightarrow> R u v
    \<Longrightarrow> related_env (a # g) (extend_env r u) (extend_env s v)"

lemma related_env_consE:
  assumes "related_env (a # g) r s"
  obtains d e R i where "related_env g (drop_env r) (drop_env s)"
    "eval_exp a (drop_env r) d" "eval_exp a (drop_env s) e"
    "type_relation i d e R" "R (r 0) (s 0)"
  using assms by (cases rule: related_env.cases) (auto intro: that)

lemma extend_drop_env: "extend_env (drop_env r) (r 0) = r"
  by (rule ext) (rename_tac n, case_tac n, simp_all add: drop_env_def)

lemma related_env_sym:
  assumes "related_env g r s"
  shows "related_env g s r"
  using assms
proof induction
  case related_empty
  show ?case by (rule related_env.related_empty)
next
  case related_extend
  from related_extend.IH related_extend.hyps(3,2)
    type_relation_sym[OF related_extend.hyps(4)]
    partial_equiv_sym[OF type_relation_per[OF related_extend.hyps(4)] related_extend.hyps(5)]
  show ?case by (rule related_env.related_extend)
qed

lemma related_env_trans:
  assumes "related_env g r s" "related_env g s t"
  shows "related_env g r t"
  using assms
proof (induction arbitrary: t rule: related_env.induct)
  case related_empty
  show ?case by (rule related_env.related_empty)
next
  case (related_extend g r s a d e i R u v)
  obtain e' f S j where
    envs: "related_env g s (drop_env t)"
    and e': "eval_exp a s e'" and f: "eval_exp a (drop_env t) f"
    and ef: "type_relation j e' f S" and v: "S v (t 0)"
    by (rule related_env_consE[OF related_extend.prems]) (auto intro: that)
  have co: "e' = e" by (rule eval_unique(1)[OF e' related_extend.hyps(3)])
  have de: "type_relation (max i j) d e R"
    by (rule type_relation_cumulative[OF related_extend.hyps(4)]) simp
  have ef': "type_relation (max i j) e f S"
    using type_relation_cumulative[OF ef, of "max i j"] co by simp
  have "type_relation (max i j) d f R" by (rule type_relation_trans[OF de ef'])
  moreover have "R = S" by (rule type_relation_unique[OF type_relation_sym[OF de] ef'])
  ultimately have "related_env (a # g) (extend_env r u) (extend_env (drop_env t) (t 0))"
    using related_extend.IH[OF envs] related_extend.hyps(2,5) f v
      partial_equiv_trans[OF type_relation_per[OF de]]
    by (meson related_env.related_extend)
  then show ?case unfolding extend_drop_env .
qed

lemma related_env_refl:
  "related_env g r s \<Longrightarrow> related_env g r r \<and> related_env g s s"
  by (meson related_env_sym related_env_trans)

definition semantic_expression where
  "semantic_expression g a m n \<longleftrightarrow> (\<exists>i. \<forall>r s. related_env g r s \<longrightarrow>
     (\<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp m r x \<and> eval_exp n s y \<and> R x y))"

lemma semantic_expression_universe:
  "semantic_expression g (a_typ i) a b \<longleftrightarrow>
    (\<forall>r s. related_env g r s \<longrightarrow>
      (\<exists>d e R. eval_exp a r d \<and> eval_exp b s e \<and> type_relation i d e R))"
proof
  assume "semantic_expression g (a_typ i) a b"
  then obtain k where ev: "\<And>r s. related_env g r s \<Longrightarrow>
     \<exists>d e x y R. eval_exp (a_typ i) r d \<and> eval_exp (a_typ i) s e \<and> type_relation k d e R \<and>
       eval_exp a r x \<and> eval_exp b s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show "\<forall>r s. related_env g r s \<longrightarrow>
      (\<exists>d e R. eval_exp a r d \<and> eval_exp b s e \<and> type_relation i d e R)"
  proof (intro allI impI)
    fix r s assume "related_env g r s"
    from ev[OF this] obtain x y R where evs: "eval_exp a r x" "eval_exp b s y"
      and ty: "type_relation k (d_univ i) (d_univ i) R" and xy: "R x y"
      by (auto simp: eval_constructor_simps)
    from ty have "i < k" "R = universe_chain k i" by (cases rule: semantic_type.cases; simp)+
    with xy evs show "\<exists>d e R. eval_exp a r d \<and> eval_exp b s e \<and> type_relation i d e R"
      using universe_chain_below[of i k x y] by blast
  qed
next
  assume h: "\<forall>r s. related_env g r s \<longrightarrow>
    (\<exists>d e R. eval_exp a r d \<and> eval_exp b s e \<and> type_relation i d e R)"
  show "semantic_expression g (a_typ i) a b"
    unfolding semantic_expression_def
  proof (intro exI[of _ "Suc i"] allI impI)
    fix r s assume "related_env g r s"
    with h obtain d e R where "eval_exp a r d" "eval_exp b s e" "type_relation i d e R" by blast
    then have "eval_exp a r d" "eval_exp b s e" "universe_chain (Suc i) i d e" by auto
    moreover have "type_relation (Suc i) (d_univ i) (d_univ i) (universe_chain (Suc i) i)"
      by (intro semantic_type.sem_universe) simp
    ultimately show "\<exists>d e x y R. eval_exp (a_typ i) r d \<and> eval_exp (a_typ i) s e \<and>
      type_relation (Suc i) d e R \<and> eval_exp a r x \<and> eval_exp b s y \<and> R x y"
      by (meson eval_exp_typ)
  qed
qed

inductive semantic_context :: "exp list \<Rightarrow> bool" where
  semantic_empty: "semantic_context []"
| semantic_extend: "semantic_context g \<Longrightarrow> semantic_expression g (a_typ i) a a
    \<Longrightarrow> semantic_context (a # g)"

lemma semantic_initial_env:
  assumes "semantic_context g"
  shows "\<exists>r. initial_env g r \<and> related_env g r r"
  using assms
proof induction
  case semantic_empty
  show ?case by (meson related_env.related_empty initial_env_nil)
next
  case (semantic_extend g i a)
  from semantic_extend.IH obtain r where r: "initial_env g r" "related_env g r r" by blast
  from semantic_extend.hyps(2) r(2) obtain d e R where
    d: "eval_exp a r d" and e: "eval_exp a r e" and de: "type_relation i d e R"
    unfolding semantic_expression_universe by blast
  let ?v = "d_neut d (d_var (length g))"
  from eval_unique(1)[OF d e] de have ty: "type_relation i d d R" by simp
  from readback_reflect[OF universe_readback[OF ty] neutral_agree_var]
  have "R ?v ?v" .
  with d r(2) ty have "related_env (a # g) (extend_env r ?v) (extend_env r ?v)"
    by (meson related_env.related_extend)
  with initial_env_cons[OF r(1) d] show ?case by blast
qed

lemma semantic_expression_total:
  assumes "semantic_context g" "semantic_expression g a m n"
  shows "\<exists>v. nbe g m a v \<and> nbe g n a v"
proof -
  from semantic_initial_env[OF assms(1)] obtain r where r: "initial_env g r" "related_env g r r"
    by blast
  from assms(2) r(2) obtain i d e x y R where
    a: "eval_exp a r d" "eval_exp a r e" and ev: "eval_exp m r x" "eval_exp n r y"
    and de: "type_relation i d e R" and rel: "R x y"
    unfolding semantic_expression_def by blast
  from eval_unique(1)[OF a] de have "type_relation i d d R" by simp
  from nbe_from_value_relation[OF r(1) a(1) ev this rel] show ?thesis .
qed

lemma semantic_expression_type_agreement:
  assumes "semantic_context g" "semantic_expression g (a_typ i) a b"
  shows "\<exists>v. nbe_ty g a v \<and> nbe_ty g b v"
proof -
  from semantic_initial_env[OF assms(1)] obtain r where r: "initial_env g r" "related_env g r r"
    by blast
  from assms(2) r(2) obtain d e R where
    "eval_exp a r d" "eval_exp b r e" "type_relation i d e R"
    unfolding semantic_expression_universe by blast
  from nbe_ty_from_type_relation[OF r(1) this] show ?thesis .
qed

lemma semantic_natrec:
  assumes scrutinee: "nat_value x y"
    and motive: "\<And>x y. nat_value x y \<Longrightarrow>
      \<exists>d e. eval_exp a (extend_env r x) d \<and> eval_exp b (extend_env s y) e \<and>
        type_relation i d e (P x y)"
    and zero: "eval_exp mz r z" "eval_exp nz s z'" "P d_zero d_zero z z'"
    and step: "\<And>x y u v. nat_value x y \<Longrightarrow> P x y u v \<Longrightarrow>
      \<exists>u' v'. eval_exp ms (extend_env (extend_env r x) u) u' \<and>
        eval_exp ns (extend_env (extend_env s y) v) v' \<and> P (d_succ x) (d_succ y) u' v'"
  shows "\<exists>u v. eval_natrec a mz ms x r u \<and> eval_natrec b nz ns y s v \<and> P x y u v"
  using scrutinee
proof (induction rule: nat_value.induct)
  case nat_zero
  from zero show ?case by (meson eval_natrec_zero)
next
  case (nat_succ x y)
  from nat_succ.IH obtain u v where rec: "eval_natrec a mz ms x r u" "eval_natrec b nz ns y s v"
    and uv: "P x y u v" by blast
  from step[OF nat_succ.hyps uv] obtain u' v' where
    "eval_exp ms (extend_env (extend_env r x) u) u'" "eval_exp ns (extend_env (extend_env s y) v) v'"
    "P (d_succ x) (d_succ y) u' v'" by blast
  with rec show ?case by (meson eval_natrec_succ)
next
  case (nat_neutral p qv c c')
  let ?nr = "d_natrec r a z ms p"
  let ?ns = "d_natrec s b z' ns qv"
  from motive[OF nat_value.nat_neutral[OF nat_neutral.hyps, of c c']]
  obtain d e where m: "eval_exp a (extend_env r (d_neut c p)) d"
    "eval_exp b (extend_env s (d_neut c' qv)) e" and
    ty: "type_relation i d e (P (d_neut c p) (d_neut c' qv))" by blast
  have ne: "neutral_agree ?nr ?ns"
    unfolding neutral_agree_def
  proof
    fix k
    let ?n = "d_neut d_nat (d_var k)"
    have nn: "nat_value ?n ?n" by (rule nat_value.nat_neutral[OF neutral_agree_var])
    from motive[OF nn] obtain v w where ab: "eval_exp a (extend_env r ?n) v"
      "eval_exp b (extend_env s ?n) w" and st: "type_relation i v w (P ?n ?n)" by blast
    from readback_domain[OF universe_readback[OF st]] obtain n where n:
      "read_typ (Suc k) v n" "read_typ (Suc k) w n" unfolding type_agree_def by blast
    from motive[OF nat_value.nat_zero] obtain v0 w0 where b0:
      "eval_exp a (extend_env r d_zero) v0" "eval_exp b (extend_env s d_zero) w0"
      and st0: "type_relation i v0 w0 (P d_zero d_zero)" by blast
    from readback_value[OF universe_readback[OF st0] zero(3)] obtain n0 where n0:
      "read_nf k (d_dom v0 z) n0" "read_nf k (d_dom w0 z') n0"
      unfolding value_agree_def by blast
    let ?p = "d_neut v (d_var (Suc k))"
    let ?q = "d_neut w (d_var (Suc k))"
    have "P ?n ?n ?p ?q" by (rule readback_reflect[OF universe_readback[OF st] neutral_agree_var])
    from step[OF nn this] obtain u u' where evs:
      "eval_exp ms (extend_env (extend_env r ?n) ?p) u" "eval_exp ns (extend_env (extend_env s ?n) ?q) u'"
      and ss: "P (d_succ ?n) (d_succ ?n) u u'" by blast
    from motive[OF nat_value.nat_succ[OF nn]] obtain vS wS where bS:
      "eval_exp a (extend_env r (d_succ ?n)) vS" "eval_exp b (extend_env s (d_succ ?n)) wS"
      and stS: "type_relation i vS wS (P (d_succ ?n) (d_succ ?n))" by blast
    from readback_value[OF universe_readback[OF stS] ss] obtain nS where nS:
      "read_nf (Suc (Suc k)) (d_dom vS u) nS" "read_nf (Suc (Suc k)) (d_dom wS u') nS"
      unfolding value_agree_def by blast
    from nat_neutral.hyps obtain p' where p': "read_ne k p p'" "read_ne k qv p'"
      unfolding neutral_agree_def by blast
    from read_ne_natrec[OF ab(1) n(1) b0(1) n0(1) bS(1) evs(1) nS(1) p'(1)]
      read_ne_natrec[OF ab(2) n(2) b0(2) n0(2) bS(2) evs(2) nS(2) p'(2)]
    show "\<exists>n. read_ne k ?nr n \<and> read_ne k ?ns n" by blast
  qed
  from eval_natrec_neut[OF zero(1) m(1)] eval_natrec_neut[OF zero(2) m(2)]
    readback_reflect[OF universe_readback[OF ty] ne]
  show ?case by blast
qed

lemma semantic_eqrec:
  assumes dom: "type_relation i a a' R"
    and endpoints: "R x x'" "R y y'"
    and witness: "equality_value R x y p qv"
    and motive: "\<And>x x' y y' p qv. R x x' \<Longrightarrow> R y y' \<Longrightarrow> equality_value R x y p qv
      \<Longrightarrow> \<exists>d e.
        eval_exp b (extend_env (extend_env (extend_env r x) y) p) d \<and>
        eval_exp b' (extend_env (extend_env (extend_env s x') y') qv) e \<and>
        type_relation j d e (P x x' y y' p qv)"
    and branch: "\<And>u v. R u v \<Longrightarrow> \<exists>f g.
        eval_exp br (extend_env r u) f \<and> eval_exp br' (extend_env s v) g \<and>
        P u v u v (d_refl u) (d_refl v) f g"
  shows "\<exists>f g. eval_eqrec a b br x y p r f \<and>
    eval_eqrec a' b' br' x' y' qv s g \<and> P x x' y y' p qv f g"
  using witness
proof cases
  case (eq_reflexive u v)
  have pr: "partial_equiv R" by (rule type_relation_per[OF dom])
  from eq_reflexive have xu: "R x u" and yu: "R y u" and uv: "R u v" by blast+
  from branch[OF uv] obtain f g where ev:
    "eval_exp br (extend_env r u) f" "eval_exp br' (extend_env s v) g" and fg:
    "P u v u v (d_refl u) (d_refl v) f g" by blast
  have uu: "R u u" using partial_equiv_refl[OF pr uv] by blast
  have refl: "equality_value R u u (d_refl u) (d_refl v)"
    by (rule equality_value.eq_reflexive[where R=R, OF uu uu uv])
  from motive[OF uv uv refl] obtain d e where evR:
    "eval_exp b' (extend_env (extend_env (extend_env s v) v) (d_refl v)) e"
    and st: "type_relation j d e (P u v u v (d_refl u) (d_refl v))" by blast
  from motive[OF endpoints witness] obtain d' e' where evL:
    "eval_exp b (extend_env (extend_env (extend_env r x) y) (d_refl u)) d'"
    and st': "type_relation j d' e' (P x x' y y' p qv)" using eq_reflexive by blast
  from motive[OF partial_equiv_trans[OF pr xu uv] partial_equiv_trans[OF pr yu uv]
      equality_value.eq_reflexive[where R=R, OF xu yu uv]]
  obtain d'' e'' where
    "eval_exp b (extend_env (extend_env (extend_env r x) y) (d_refl u)) d''"
    "eval_exp b' (extend_env (extend_env (extend_env s v) v) (d_refl v)) e''"
    "type_relation j d'' e'' (P x v y v (d_refl u) (d_refl v))" by blast
  with eval_unique(1)[OF evL] eval_unique(1)[OF evR]
  have st'': "type_relation j d' e (P x v y v (d_refl u) (d_refl v))" by metis
  have "P u v u v (d_refl u) (d_refl v) = P x v y v (d_refl u) (d_refl v)"
    by (rule type_relation_unique[OF type_relation_sym[OF st] type_relation_sym[OF st'']])
  also have "... = P x x' y y' p qv" by (rule type_relation_unique[OF st'' st'])
  finally have "P x x' y y' p qv f g" using fg by simp
  with eval_eqrec_refl[OF ev(1), of a b x y] eval_eqrec_refl[OF ev(2), of a' b' x' y'] eq_reflexive
  show ?thesis by blast
next
  case (eq_neutral m n c c')
  let ?n = "d_eqrec r a b br x y m"
  let ?n' = "d_eqrec s a' b' br' x' y' n"
  have r: "semantic_readback a a' R" by (rule universe_readback[OF dom])
  have ag: "neutral_agree m n" using eq_neutral by blast
  have "neutral_agree ?n ?n'"
    unfolding neutral_agree_def
  proof
    fix k
    let ?x = "d_neut a (d_var k)"
    let ?x' = "d_neut a' (d_var k)"
    let ?y = "d_neut a (d_var (Suc k))"
    let ?y' = "d_neut a' (d_var (Suc k))"
    let ?p = "d_neut (d_eq a ?x ?y) (d_var (Suc (Suc k)))"
    let ?p' = "d_neut (d_eq a' ?x' ?y') (d_var (Suc (Suc k)))"
    from readback_domain[OF r] obtain A where A: "read_typ k a A" "read_typ k a' A"
      unfolding type_agree_def by blast
    from readback_value[OF r endpoints(1)] obtain M where M: "read_nf k (d_dom a x) M" "read_nf k (d_dom a' x') M"
      unfolding value_agree_def by blast
    from readback_value[OF r endpoints(2)] obtain N where N: "read_nf k (d_dom a y) N" "read_nf k (d_dom a' y') N"
      unfolding value_agree_def by blast
    have xx: "R ?x ?x'" and yy: "R ?y ?y'" by (rule readback_reflect[OF r neutral_agree_var])+
    have pp: "equality_value R ?x ?y ?p ?p'"
      by (rule equality_value.eq_neutral[OF neutral_agree_var])
    from motive[OF xx yy pp]
    obtain d d' where m:
      "eval_exp b (extend_env (extend_env (extend_env r ?x) ?y) ?p) d"
      "eval_exp b' (extend_env (extend_env (extend_env s ?x') ?y') ?p') d'"
      and st: "type_relation j d d' (P ?x ?x' ?y ?y' ?p ?p')" by blast
    from readback_domain[OF universe_readback[OF st]] obtain B where B:
      "read_typ (Suc (Suc (Suc k))) d B" "read_typ (Suc (Suc (Suc k))) d' B"
      unfolding type_agree_def by blast
    from partial_equiv_refl[OF type_relation_per[OF dom] xx] have "R ?x ?x" by blast
    from motive[OF xx xx equality_value.eq_reflexive[where R=R, OF this this xx]] obtain e e' where b:
      "eval_exp b (extend_env (extend_env (extend_env r ?x) ?x) (d_refl ?x)) e"
      "eval_exp b' (extend_env (extend_env (extend_env s ?x') ?x') (d_refl ?x')) e'"
      and st': "type_relation j e e' (P ?x ?x' ?x ?x' (d_refl ?x) (d_refl ?x'))" by blast
    from branch[OF xx] obtain f g where ev:
      "eval_exp br (extend_env r ?x) f" "eval_exp br' (extend_env s ?x') g"
      and fg: "P ?x ?x' ?x ?x' (d_refl ?x) (d_refl ?x') f g" by blast
    from readback_value[OF universe_readback[OF st'] fg] obtain BR where BR:
      "read_nf (Suc k) (d_dom e f) BR" "read_nf (Suc k) (d_dom e' g) BR"
      unfolding value_agree_def by blast
    from ag obtain V where V: "read_ne k m V" "read_ne k n V"
      unfolding neutral_agree_def by blast
    from read_ne_eqrec[OF A(1) M(1) N(1) m(1) B(1) b(1) ev(1) BR(1) V(1)]
      read_ne_eqrec[OF A(2) M(2) N(2) m(2) B(2) b(2) ev(2) BR(2) V(2)]
    show "\<exists>v. read_ne k ?n v \<and> read_ne k ?n' v" by blast
  qed
  from motive[OF endpoints witness] obtain d e where ev:
    "eval_exp b (extend_env (extend_env (extend_env r x) y) p) d"
    "eval_exp b' (extend_env (extend_env (extend_env s x') y') qv) e"
    and st: "type_relation j d e (P x x' y y' p qv)" by blast
  from readback_reflect[OF universe_readback[OF st] \<open>neutral_agree ?n ?n'\<close>]
    ev eq_neutral show ?thesis by (meson eval_eqrec_neut)
qed

lemma semantic_expression_sym:
  assumes "semantic_expression g a m n"
  shows "semantic_expression g a n m"
proof -
  from assms obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis unfolding semantic_expression_def
  proof (intro exI[of _ i] allI impI)
    fix r s assume "related_env g r s"
    from h[OF related_env_sym[OF this]] obtain d e x y R where
      ev: "eval_exp a s d" "eval_exp a r e" "eval_exp m s x" "eval_exp n r y"
      and ty: "type_relation i d e R" and rel: "R x y" by blast
    from ev type_relation_sym[OF ty] partial_equiv_sym[OF type_relation_per[OF ty] rel]
    show "\<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp n r x \<and> eval_exp m s y \<and> R x y" by blast
  qed
qed

lemma semantic_expression_trans:
  assumes "semantic_expression g a l m" "semantic_expression g a m n"
  shows "semantic_expression g a l n"
proof -
  from assms(1) obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp l r x \<and> eval_exp m s y \<and> R x y"
    unfolding semantic_expression_def by blast
  from assms(2) obtain j where j: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation j d e R \<and>
       eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis unfolding semantic_expression_def
  proof (intro exI[of _ i] allI impI)
    fix r s assume rs: "related_env g r s"
    from h[OF rs] obtain d e x y R where
      ev: "eval_exp a r d" "eval_exp a s e" "eval_exp l r x" "eval_exp m s y"
      and ty: "type_relation i d e R" and rel: "R x y" by blast
    from j[of s s] related_env_refl[OF rs] obtain e' f y' z S where
      ev': "eval_exp a s e'" "eval_exp m s y'" "eval_exp n s z"
      and ty': "type_relation j e' f S" and rel': "S y' z" by blast
    from eval_unique(1)[OF ev(2) ev'(1)] ty' have "type_relation j e f S" by simp
    from type_relation_unique[OF type_relation_sym[OF ty] this]
      eval_unique(1)[OF ev(4) ev'(2)] rel'
    have "R y z" by simp
    from partial_equiv_trans[OF type_relation_per[OF ty] rel this] ev ev'(3) ty
    show "\<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp l r x \<and> eval_exp n s y \<and> R x y" by blast
  qed
qed

lemma semantic_expression_refl:
  "semantic_expression g a m n \<Longrightarrow> semantic_expression g a m m \<and> semantic_expression g a n n"
  by (meson semantic_expression_sym semantic_expression_trans)

definition semantic_substitution where
  "semantic_substitution g h t u \<longleftrightarrow> (\<forall>r s. related_env g r s \<longrightarrow>
    (\<exists>r' s'. eval_sub t r r' \<and> eval_sub u s s' \<and> related_env h r' s'))"

definition semantic_subtyping where
  "semantic_subtyping g a b \<longleftrightarrow> (\<exists>i. \<forall>r s. related_env g r s \<longrightarrow>
    (\<exists>d d' e e' R S. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp b r e \<and> eval_exp b s e'
      \<and> type_relation i d d' R \<and> type_relation i e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y)))"

lemma semantic_subtyping_univ:
  assumes "i \<le> j"
  shows "semantic_subtyping g (a_typ i) (a_typ j)"
proof -
  let ?k = "Suc j"
  have i: "i < ?k" using assms by simp
  have j: "j < ?k" by simp
  have incl: "\<And>x y. universe_chain ?k i x y \<Longrightarrow> universe_chain ?k j x y"
    unfolding universe_chain_below[OF i] universe_chain_below[OF j]
    using type_relation_cumulative[OF _ assms] by blast
  show ?thesis unfolding semantic_subtyping_def
    using semantic_type.sem_universe[OF i] semantic_type.sem_universe[OF j] incl
    by (meson eval_exp_typ)
qed

lemma semantic_expression_subtype:
  assumes "semantic_expression g a m n" "semantic_subtyping g a b"
  shows "semantic_expression g b m n"
proof -
  from assms(1) obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  from assms(2) obtain j where j: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d d' e e' R S. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp b r e \<and> eval_exp b s e'
      \<and> type_relation j d d' R \<and> type_relation j e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y)"
    unfolding semantic_subtyping_def by blast
  show ?thesis unfolding semantic_expression_def
  proof (intro exI[of _ j] allI impI)
    fix r s assume rs: "related_env g r s"
    from h[OF rs] obtain d e x y R where
      ev: "eval_exp a r d" "eval_exp m r x" "eval_exp n s y"
      and ty: "type_relation i d e R" and rel: "R x y" by blast
    from j[OF rs] obtain d' f e' f' T S where
      d': "eval_exp a r d'" and ev': "eval_exp b r e'" "eval_exp b s f'"
      and t: "type_relation j d' f T" and st: "type_relation j e' f' S"
      and incl: "\<And>x y. T x y \<Longrightarrow> S x y" by blast
    from eval_unique(1)[OF ev(1) d'] type_relation_unique[OF ty] t have "R = T" by metis
    with incl rel have "S x y" by blast
    with ev(2,3) ev' st
    show "\<exists>d e x y R. eval_exp b r d \<and> eval_exp b s e \<and> type_relation j d e R \<and>
       eval_exp m r x \<and> eval_exp n s y \<and> R x y" by blast
  qed
qed

lemma semantic_expression_substitution:
  assumes "semantic_substitution g h t u" "semantic_expression h a m n"
  shows "semantic_expression g (a_sub a t) (a_sub m t) (a_sub n u)"
proof -
  from assms(2) obtain i where h: "\<And>r s. related_env h r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
       eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis unfolding semantic_expression_def
  proof (intro exI[of _ i] allI impI)
    fix r s assume rs: "related_env g r s"
    from assms(1) rs obtain r' s' where sub: "eval_sub t r r'" "eval_sub u s s'"
      and valid: "related_env h r' s'" unfolding semantic_substitution_def by blast
    from related_env_refl[OF rs] assms(1) obtain s'' s''' where sub': "eval_sub t s s''"
      "eval_sub u s s'''" and ss: "related_env h s'' s'''" unfolding semantic_substitution_def by blast
    have "s''' = s'" using sub(2) sub'(2) eval_unique_aux by blast
    with ss have "related_env h s' s''" using related_env_sym by blast
    from h[OF valid] obtain d e x y R where
      ev: "eval_exp a r' d" "eval_exp a s' e" "eval_exp m r' x" "eval_exp n s' y"
      and ty: "type_relation i d e R" and rel: "R x y" by blast
    from h[OF \<open>related_env h s' s''\<close>] obtain e' f T where
      e': "eval_exp a s' e'" and f: "eval_exp a s'' f" and ty': "type_relation i e' f T" by blast
    from eval_unique(1)[OF ev(2) e'] ty' have "type_relation i e f T" by simp
    from type_relation_trans[OF ty this] rel
      eval_exp_sub[OF sub(1) ev(1)] eval_exp_sub[OF sub'(1) f]
      eval_exp_sub[OF sub(1) ev(3)] eval_exp_sub[OF sub(2) ev(4)]
    show "\<exists>d e x y R. eval_exp (a_sub a t) r d \<and> eval_exp (a_sub a t) s e \<and> type_relation i d e R \<and>
       eval_exp (a_sub m t) r x \<and> eval_exp (a_sub n u) s y \<and> R x y" by blast
  qed
qed

lemma semantic_expressionI:
  assumes "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp n s y \<and> R x y"
  shows "semantic_expression g a m n"
  using assms unfolding semantic_expression_def by blast

lemma semantic_expressionE:
  assumes "semantic_expression g a m n"
  obtains i where "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp n s y \<and> R x y"
  using assms unfolding semantic_expression_def by blast

lemma semantic_substitutionI:
  assumes "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>r' s'. eval_sub t r r' \<and> eval_sub u s s' \<and> related_env h r' s'"
  shows "semantic_substitution g h t u"
  using assms unfolding semantic_substitution_def by blast

lemma semantic_substitution_id: "semantic_substitution g g a_id a_id"
  by (rule semantic_substitutionI) (meson eval_sub_id)

lemma semantic_substitution_weaken: "semantic_substitution (a # g) g a_weaken a_weaken"
  by (rule semantic_substitutionI) (meson eval_sub_weaken related_env_consE)

lemma semantic_substitution_sym:
  "semantic_substitution g h x y \<Longrightarrow> semantic_substitution g h y x"
  unfolding semantic_substitution_def by (meson related_env_sym)

lemma semantic_substitution_trans:
  assumes "semantic_substitution g h t u" "semantic_substitution g h u v"
  shows "semantic_substitution g h t v"
proof (rule semantic_substitutionI)
  fix r s assume rs: "related_env g r s"
  from assms(1) rs obtain r' s' where ev: "eval_sub t r r'" "eval_sub u s s'"
    and h: "related_env h r' s'" unfolding semantic_substitution_def by blast
  from assms(2) related_env_refl[OF rs] obtain s'' t' where ev': "eval_sub u s s''" "eval_sub v s t'"
    and h': "related_env h s'' t'" unfolding semantic_substitution_def by blast
  have "s' = s''" using eval_unique_aux ev(2) ev'(1) by blast
  from related_env_trans[OF h] h' this ev(1) ev'(2)
  show "\<exists>r' s'. eval_sub t r r' \<and> eval_sub v s s' \<and> related_env h r' s'" by blast
qed

lemma semantic_substitution_compose:
  "semantic_substitution g h t u \<Longrightarrow> semantic_substitution h k p qv \<Longrightarrow>
    semantic_substitution g k (a_compose p t) (a_compose qv u)"
  unfolding semantic_substitution_def by (meson eval_sub_compose)

lemma semantic_substitution_extend:
  assumes "semantic_substitution g h t u" "semantic_expression g (a_sub a t) m n"
    and "semantic_expression h (a_typ i) a a"
  shows "semantic_substitution g (a # h) (a_extend t m) (a_extend u n)"
proof (rule semantic_substitutionI)
  fix r s assume rs: "related_env g r s"
  from assms(1) rs obtain r' s' where sub: "eval_sub t r r'" "eval_sub u s s'"
    and env: "related_env h r' s'" unfolding semantic_substitution_def by blast
  from assms(2) rs obtain j d e x y R where ty: "type_relation j d e R" and
    ev: "eval_exp (a_sub a t) r d" "eval_exp m r x" "eval_exp n s y" and xy: "R x y"
    unfolding semantic_expression_def by blast
  from ev(1) sub(1) have d: "eval_exp a r' d"
    using eval_unique_aux by (auto simp: eval_constructor_simps) blast
  from assms(3) env obtain d' e' S where
    eval: "eval_exp a r' d'" "eval_exp a s' e'" and st: "type_relation i d' e' S"
    unfolding semantic_expression_universe by blast
  from eval_unique(1)[OF d eval(1)] st ty have "R = S" by (metis type_relation_unique)
  with xy have "S x y" by simp
  from related_env.related_extend[OF env eval st this]
    eval_sub_extend[OF sub(1) ev(2)] eval_sub_extend[OF sub(2) ev(3)]
  show "\<exists>r' s'. eval_sub (a_extend t m) r r' \<and> eval_sub (a_extend u n) s s' \<and>
    related_env (a # h) r' s'" by blast
qed

lemma semantic_variable:
  assumes "ctx_lookup x a g" "semantic_context g"
  shows "semantic_expression g a (a_var x) (a_var x)"
  using assms
proof induction
  case (here a g)
  from here.prems obtain i where a: "semantic_expression g (a_typ i) a a"
    by (cases rule: semantic_context.cases) auto
  show ?case
  proof (rule semantic_expressionI)
    fix r s assume rs: "related_env (a # g) r s"
    obtain d e R j where env: "related_env g (drop_env r) (drop_env s)"
      and de: "eval_exp a (drop_env r) d" "eval_exp a (drop_env s) e"
      and st: "type_relation j d e R" and v: "R (r 0) (s 0)"
      by (rule related_env_consE[OF rs]) (auto intro: that)
    from a env obtain d' e' S where
      de': "eval_exp a (drop_env r) d'" "eval_exp a (drop_env s) e'"
      and "type_relation i d' e' S" unfolding semantic_expression_universe by blast
    with eval_unique(1)[OF de(1) de'(1)] eval_unique(1)[OF de(2) de'(2)]
    have st': "type_relation i d e S" by simp
    from type_relation_unique[OF st st'] v have "S (r 0) (s 0)" by simp
    from this st' eval_exp_sub[OF eval_sub_weaken de(1)] eval_exp_sub[OF eval_sub_weaken de(2)]
    show "\<exists>d e x y R. eval_exp (a_sub a a_weaken) r d \<and> eval_exp (a_sub a a_weaken) s e \<and>
      type_relation i d e R \<and> eval_exp (a_var 0) r x \<and> eval_exp (a_var 0) s y \<and> R x y"
      using eval_exp_var by blast
  qed
next
  case (there x a g b)
  from there.prems have g: "semantic_context g" by (cases rule: semantic_context.cases) auto
  from there.IH[OF g] obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e u v R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
      eval_exp (a_var x) r u \<and> eval_exp (a_var x) s v \<and> R u v"
    unfolding semantic_expression_def by blast
  show ?case
  proof (rule semantic_expressionI)
    fix r s assume rs: "related_env (b # g) r s"
    have "related_env g (drop_env r) (drop_env s)" by (rule related_env_consE[OF rs])
    from h[OF this] obtain d e R where ev: "eval_exp a (drop_env r) d" "eval_exp a (drop_env s) e"
      and st: "type_relation i d e R" and xy: "R (r (Suc x)) (s (Suc x))"
      by (auto simp: eval_constructor_simps drop_env_def)
    show "\<exists>d e u v R. eval_exp (a_sub a a_weaken) r d \<and> eval_exp (a_sub a a_weaken) s e \<and>
      type_relation i d e R \<and> eval_exp (a_var (Suc x)) r u \<and> eval_exp (a_var (Suc x)) s v \<and> R u v"
      using ev st xy eval_sub_weaken eval_exp_sub eval_exp_var by blast
  qed
qed

lemma semantic_universe:
  "semantic_expression g (a_typ (Suc i)) (a_typ i) (a_typ i)"
  unfolding semantic_expression_universe
  by (meson eval_exp_typ lessI semantic_type.sem_universe)

lemma semantic_nat:
  "semantic_expression g (a_typ 0) a_nat a_nat"
  unfolding semantic_expression_universe using eval_exp_nat semantic_type.sem_nat by blast

lemma semantic_zero:
  "semantic_expression g a_nat a_zero a_zero"
  by (rule semantic_expressionI[where i=0])
    (meson eval_exp_nat semantic_type.sem_nat eval_exp_zero nat_value.nat_zero)

lemma semantic_succ:
  assumes "semantic_expression g a_nat m n"
  shows "semantic_expression g a_nat (a_succ m) (a_succ n)"
proof (rule semantic_expressionI[where i=0])
  fix r s assume rs: "related_env g r s"
  from assms obtain i where valid: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a_nat r d \<and> eval_exp a_nat s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  from valid[OF rs] obtain x y R where st: "type_relation i d_nat d_nat R"
    and ev: "eval_exp m r x" "eval_exp n s y" and rel: "R x y"
    by (simp only: eval_constructor_simps) blast
  from st have "R = nat_value" by (cases rule: semantic_type.cases) auto
  with rel have "nat_value (d_succ x) (d_succ y)" by (auto intro: nat_value.nat_succ)
  from this eval_exp_succ[OF ev(1)] eval_exp_succ[OF ev(2)] semantic_type.sem_nat[of "universe_chain 0" 0]
  show "\<exists>d e x y R. eval_exp a_nat r d \<and> eval_exp a_nat s e \<and> type_relation 0 d e R \<and>
    eval_exp (a_succ m) r x \<and> eval_exp (a_succ n) s y \<and> R x y"
    using eval_exp_nat by blast
qed

lemma semantic_binderE:
  assumes aa': "semantic_expression g (a_typ i) a a'"
    and bb': "semantic_expression (a # g) (a_typ j) b b'"
    and env: "related_env g r s"
  obtains d e R S where "eval_exp a r d" "eval_exp a' s e" "type_relation (max i j) d e R"
    "\<And>x y. R x y \<Longrightarrow> \<exists>f h. eval_exp b (extend_env r x) f \<and>
      eval_exp b' (extend_env s y) h \<and> type_relation (max i j) f h (S x y)"
proof -
  from aa' env obtain d e R where ev: "eval_exp a r d" "eval_exp a' s e"
    and ty: "type_relation i d e R" unfolding semantic_expression_universe by blast
  from semantic_expression_refl[OF aa'] env obtain d' e' Q where
    ev': "eval_exp a r d'" "eval_exp a s e'" and ty': "type_relation i d' e' Q"
    unfolding semantic_expression_universe by blast
  from ty' eval_unique(1)[OF ev(1) ev'(1)] have tr: "type_relation i d e' Q" by simp
  have "R = Q" by (rule type_relation_unique[OF ty tr])
  have rs: "related_env (a # g) (extend_env r x) (extend_env s y)" if "R x y" for x y
    by (rule related_env.related_extend[OF env ev(1) ev'(2) tr]) (use that \<open>R = Q\<close> in simp)
  have "\<exists>S. \<forall>x y. R x y \<longrightarrow> (\<exists>f h. eval_exp b (extend_env r x) f \<and>
      eval_exp b' (extend_env s y) h \<and> type_relation (max i j) f h (S x y))"
  proof (rule choice, rule allI)
    fix x
    show "\<exists>U. \<forall>y. R x y \<longrightarrow> (\<exists>f h. eval_exp b (extend_env r x) f \<and>
      eval_exp b' (extend_env s y) h \<and> type_relation (max i j) f h (U y))"
    proof (rule choice, rule allI)
      fix y
      show "\<exists>T. R x y \<longrightarrow> (\<exists>f h. eval_exp b (extend_env r x) f \<and>
        eval_exp b' (extend_env s y) h \<and> type_relation (max i j) f h T)"
      proof (cases "R x y")
        case True
        from bb' rs[OF True] obtain f h T where
          ev: "eval_exp b (extend_env r x) f" "eval_exp b' (extend_env s y) h"
          and st: "type_relation j f h T" unfolding semantic_expression_universe by blast
        have "type_relation (max i j) f h T" by (rule type_relation_cumulative[OF st]) simp
        with ev show ?thesis by blast
      next
        case False
        then show ?thesis by (intro exI[of _ nat_value]) simp
      qed
    qed
  qed
  then obtain S where fiber: "\<And>x y. R x y \<Longrightarrow> \<exists>f h. eval_exp b (extend_env r x) f \<and>
      eval_exp b' (extend_env s y) h \<and> type_relation (max i j) f h (S x y)" by blast
  have "type_relation (max i j) d e R" by (rule type_relation_cumulative[OF ty]) simp
  from ev this fiber show thesis by (rule that[where R=R and S=S])
qed

lemma semantic_pi:
  assumes "semantic_expression g (a_typ i) a a'" "semantic_expression (a # g) (a_typ i) b b'"
  shows "semantic_expression g (a_typ i) (a_pi a b) (a_pi a' b')"
  unfolding semantic_expression_universe
proof (intro allI impI)
  fix r s assume "related_env g r s"
  show "\<exists>d e R. eval_exp (a_pi a b) r d \<and> eval_exp (a_pi a' b') s e \<and> type_relation i d e R"
  proof (rule semantic_binderE[OF assms \<open>related_env g r s\<close>])
    fix d e R S
    assume ev: "eval_exp a r d" "eval_exp a' s e"
      and st: "type_relation (max i i) d e R"
      and fiber: "\<And>x y. R x y \<Longrightarrow> \<exists>f h. eval_exp b (extend_env r x) f \<and>
        eval_exp b' (extend_env s y) h \<and> type_relation (max i i) f h (S x y)"
    from semantic_type.sem_pi[OF st fiber, simplified] eval_exp_pi[OF ev(1)] eval_exp_pi[OF ev(2)]
    show "\<exists>d e R. eval_exp (a_pi a b) r d \<and> eval_exp (a_pi a' b') s e \<and> type_relation i d e R" by blast
  qed
qed

lemma semantic_sigma:
  assumes "semantic_expression g (a_typ i) a a'" "semantic_expression (a # g) (a_typ i) b b'"
  shows "semantic_expression g (a_typ i) (a_sigma a b) (a_sigma a' b')"
  unfolding semantic_expression_universe
proof (intro allI impI)
  fix r s assume "related_env g r s"
  show "\<exists>d e R. eval_exp (a_sigma a b) r d \<and> eval_exp (a_sigma a' b') s e \<and> type_relation i d e R"
  proof (rule semantic_binderE[OF assms \<open>related_env g r s\<close>])
    fix d e R S
    assume ev: "eval_exp a r d" "eval_exp a' s e"
      and st: "type_relation (max i i) d e R"
      and fiber: "\<And>x y. R x y \<Longrightarrow> \<exists>f h. eval_exp b (extend_env r x) f \<and>
        eval_exp b' (extend_env s y) h \<and> type_relation (max i i) f h (S x y)"
    from semantic_type.sem_sigma[OF st fiber, simplified] eval_exp_sigma[OF ev(1)] eval_exp_sigma[OF ev(2)]
    show "\<exists>d e R. eval_exp (a_sigma a b) r d \<and> eval_exp (a_sigma a' b') s e \<and> type_relation i d e R" by blast
  qed
qed

lemma semantic_fn:
  assumes aa: "semantic_expression g (a_typ i) a a"
    and body: "semantic_expression (a # g) b m n"
  shows "semantic_expression g (a_pi a b) (a_fn u m) (a_fn v n)"
proof -
  from body obtain j where bb: "\<And>r s. related_env (a # g) r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp b r d \<and> eval_exp b s e \<and> type_relation j d e R \<and>
      eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis
  proof (rule semantic_expressionI[where i="max i j"])
    fix r s assume env: "related_env g r s"
    from aa env obtain d e R where ev: "eval_exp a r d" "eval_exp a s e"
      and rel: "type_relation i d e R" unfolding semantic_expression_universe by blast
    have "\<exists>S. \<forall>x y. R x y \<longrightarrow>
      (\<exists>f h z w. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) h \<and>
        type_relation (max i j) f h (S x y) \<and> eval_exp m (extend_env r x) z \<and>
        eval_exp n (extend_env s y) w \<and> S x y z w)"
    proof (rule choice, rule allI)
      fix x
      show "\<exists>S. \<forall>y. R x y \<longrightarrow>
        (\<exists>f h z w. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) h \<and>
          type_relation (max i j) f h (S y) \<and> eval_exp m (extend_env r x) z \<and>
          eval_exp n (extend_env s y) w \<and> S y z w)"
      proof (rule choice, rule allI)
        fix y
        have "related_env (a # g) (extend_env r x) (extend_env s y)" if "R x y"
          by (rule related_env.related_extend[OF env ev rel that])
        note envs = this
        show "\<exists>T. R x y \<longrightarrow>
          (\<exists>f h z w. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) h \<and>
            type_relation (max i j) f h T \<and> eval_exp m (extend_env r x) z \<and>
            eval_exp n (extend_env s y) w \<and> T z w)"
        proof (cases "R x y")
          case True
          from bb[OF envs[OF True]] obtain f h z w T where
            b: "eval_exp b (extend_env r x) f" "eval_exp b (extend_env s y) h"
            and mm: "eval_exp m (extend_env r x) z" "eval_exp n (extend_env s y) w"
            and st: "type_relation j f h T" and zw: "T z w" by blast
          have "type_relation (max i j) f h T" by (rule type_relation_cumulative[OF st]) simp
          with b mm zw show ?thesis by blast
        next
          case False
          then show ?thesis by (intro exI[of _ nat_value]) simp
        qed
      qed
    qed
    then obtain S where S: "\<And>x y. R x y \<Longrightarrow>
      \<exists>f h z w. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) h \<and>
        type_relation (max i j) f h (S x y) \<and> eval_exp m (extend_env r x) z \<and>
        eval_exp n (extend_env s y) w \<and> S x y z w" by blast
    from S have fibers: "\<And>x y. R x y \<Longrightarrow>
      \<exists>f h. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) h \<and>
        type_relation (max i j) f h (S x y)" by blast
    from S have fn: "function_value R S (d_fn r m) (d_fn s n)"
      unfolding function_value_def by (meson eval_app_fn)
    have "type_relation (max i j) d e R" by (rule type_relation_cumulative[OF rel]) simp
    from semantic_type.sem_pi[OF this fibers] fn eval_exp_pi[OF ev(1)] eval_exp_pi[OF ev(2)]
      eval_exp_fn[of u m r] eval_exp_fn[of v n s]
    show "\<exists>d e x y R. eval_exp (a_pi a b) r d \<and> eval_exp (a_pi a b) s e \<and>
      type_relation (max i j) d e R \<and> eval_exp (a_fn u m) r x \<and>
      eval_exp (a_fn v n) s y \<and> R x y" by blast
  qed
qed

lemma semantic_subtyping_refl:
  assumes "semantic_expression g (a_typ i) a b"
  shows "semantic_subtyping g a b"
proof (unfold semantic_subtyping_def, intro exI[of _ i] allI impI)
  fix r s assume rs: "related_env g r s"
  from assms rs obtain d e R where ev: "eval_exp a r d" "eval_exp b s e"
    and de: "type_relation i d e R" unfolding semantic_expression_universe by blast
  from semantic_expression_refl[OF assms] rs obtain d' e' S T where
    ev': "eval_exp a s d'" "eval_exp b r e'" and st: "type_relation i d d' S" "type_relation i e' e T"
    unfolding semantic_expression_universe using eval_unique(1)[OF ev(1)] eval_unique(1)[OF ev(2)]
    by metis
  have "S = R" by (rule type_relation_unique[OF st(1) de])
  moreover have "T = R" by (rule type_relation_unique[OF type_relation_sym[OF st(2)] type_relation_sym[OF de]])
  ultimately show "\<exists>d d' e e' R S. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp b r e \<and> eval_exp b s e'
    \<and> type_relation i d d' R \<and> type_relation i e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y)"
    using ev ev' st by blast
qed

lemma semantic_subtyping_trans:
  assumes "semantic_subtyping g a b" "semantic_subtyping g b c"
  shows "semantic_subtyping g a c"
proof -
  from assms(1) obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d d' e e' R S. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp b r e \<and> eval_exp b s e'
      \<and> type_relation i d d' R \<and> type_relation i e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y)"
    unfolding semantic_subtyping_def by blast
  from assms(2) obtain j where k: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d d' e e' R S. eval_exp b r d \<and> eval_exp b s d' \<and> eval_exp c r e \<and> eval_exp c s e'
      \<and> type_relation j d d' R \<and> type_relation j e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y)"
    unfolding semantic_subtyping_def by blast
  show ?thesis unfolding semantic_subtyping_def
  proof (intro exI[of _ "max i j"] allI impI)
    fix r s assume rs: "related_env g r s"
    from h[OF rs] obtain d d' e e' R S where ev: "eval_exp a r d" "eval_exp a s d'" "eval_exp b r e"
      and de: "type_relation i d d' R" "type_relation i e e' S"
      and incl: "\<And>x y. R x y \<Longrightarrow> S x y" by blast
    from k[OF rs] obtain e'' e''' f f' T U where ev': "eval_exp b r e''" "eval_exp c r f" "eval_exp c s f'"
      and ef: "type_relation j e'' e''' T" "type_relation j f f' U"
      and incl': "\<And>x y. T x y \<Longrightarrow> U x y" by blast
    from eval_unique(1)[OF ev(3) ev'(1)] type_relation_unique[OF de(2)] ef(1) have "S = T" by metis
    with incl incl' have "\<forall>x y. R x y \<longrightarrow> U x y" by blast
    with ev ev' type_relation_cumulative[OF de(1), of "max i j"] type_relation_cumulative[OF ef(2), of "max i j"]
    show "\<exists>d d' e e' R S. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp c r e \<and> eval_exp c s e'
      \<and> type_relation (max i j) d d' R \<and> type_relation (max i j) e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y)"
      by (simp only: max.cobounded1 max.cobounded2) blast
  qed
qed

lemma related_env_subtype:
  assumes tail: "\<And>r s. related_env g r s \<Longrightarrow> related_env h r s"
    and head: "semantic_subtyping g a b"
    and env: "related_env (a # g) r s"
  shows "related_env (b # h) r s"
proof -
  obtain d e R i where env': "related_env g (drop_env r) (drop_env s)"
    and ev: "eval_exp a (drop_env r) d" and ty: "type_relation i d e R" and rel: "R (r 0) (s 0)"
    by (rule related_env_consE[OF env]) (auto intro: that)
  from head env' obtain j f f' b' c S T where
    ev': "eval_exp a (drop_env r) f" "eval_exp b (drop_env r) b'" "eval_exp b (drop_env s) c"
    and st: "type_relation j f f' S" "type_relation j b' c T"
    and incl: "\<And>x y. S x y \<Longrightarrow> T x y"
    unfolding semantic_subtyping_def by blast
  from eval_unique(1)[OF ev ev'(1)] type_relation_unique[OF ty] st(1) have "R = S" by metis
  with rel incl have "T (r 0) (s 0)" by blast
  from related_env.related_extend[OF tail[OF env'] ev'(2,3) st(2) this]
  show ?thesis unfolding extend_drop_env .
qed

lemma semantic_expression_type:
  assumes "semantic_expression g a m n"
  shows "\<exists>i. semantic_expression g (a_typ i) a a"
proof -
  from assms obtain i where "\<forall>r s. related_env g r s \<longrightarrow>
    (\<exists>d e R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R)"
    unfolding semantic_expression_def by blast
  then have "semantic_expression g (a_typ i) a a" unfolding semantic_expression_universe .
  then show ?thesis by blast
qed

lemma semantic_universe_substitution:
  assumes "semantic_substitution g h s t" "semantic_expression h (a_typ i) a b"
  shows "semantic_expression g (a_typ i) (a_sub a s) (a_sub b t)"
  using assms unfolding semantic_substitution_def semantic_expression_universe
  by (meson eval_exp_sub)

lemma semantic_instantiation:
  assumes "semantic_expression g (a_typ i) a a" "semantic_expression g a m n"
  shows "semantic_substitution g (a # g) (a_extend a_id m) (a_extend a_id n)"
proof (rule semantic_substitutionI)
  fix r s assume rs: "related_env g r s"
  from assms(1) rs obtain d e R where ev: "eval_exp a r d" "eval_exp a s e"
    and ty: "type_relation i d e R" unfolding semantic_expression_universe by blast
  from assms(2) rs obtain d' e' S j x y where ev': "eval_exp a r d'"
    "eval_exp m r x" "eval_exp n s y" and ty': "type_relation j d' e' S" and xy: "S x y"
    unfolding semantic_expression_def by blast
  from eval_unique(1)[OF ev(1) ev'(1)] type_relation_unique[OF ty] ty'
  have "R = S" by metis
  with xy have "R x y" by simp
  from related_env.related_extend[OF rs ev ty this] eval_sub_extend[OF eval_sub_id ev'(2)]
    eval_sub_extend[OF eval_sub_id ev'(3)]
  show "\<exists>r' s'. eval_sub (a_extend a_id m) r r' \<and> eval_sub (a_extend a_id n) s s' \<and>
    related_env (a # g) r' s'" by blast
qed

lemma semantic_expression_from_left_type:
  assumes ty: "semantic_expression g (a_typ i) a a"
    and ev: "\<And>r s. related_env g r s \<Longrightarrow>
      \<exists>d e x y R j. eval_exp a r d \<and> type_relation j d e R \<and>
        eval_exp m r x \<and> eval_exp n s y \<and> R x y"
  shows "semantic_expression g a m n"
proof (rule semantic_expressionI[where i=i])
  fix r s assume env: "related_env g r s"
  from ty env obtain d e R where de: "eval_exp a r d" "eval_exp a s e" "type_relation i d e R"
    unfolding semantic_expression_universe by blast
  from ev[OF env] obtain d' e' x y S j where d: "eval_exp a r d'"
    and st: "type_relation j d' e' S" and v: "eval_exp m r x" "eval_exp n s y" "S x y" by blast
  from type_relation_unique[OF de(3)] eval_unique(1)[OF de(1) d] st have "R = S" by metis
  with de v show "\<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp n s y \<and> R x y" by blast
qed

lemma semantic_app:
  assumes a: "semantic_expression g (a_typ i) a a"
    and b: "semantic_expression (a # g) (a_typ i) b b"
    and fn: "semantic_expression g (a_pi a b) m m'"
    and arg: "semantic_expression g a n n'"
  shows "semantic_expression g (a_sub b (a_extend a_id n)) (a_app m n) (a_app m' n')"
proof -
  from semantic_expression_refl[OF arg] have "semantic_expression g a n n" by blast
  from semantic_universe_substitution[OF semantic_instantiation[OF a this] b]
  have res: "semantic_expression g (a_typ i) (a_sub b (a_extend a_id n)) (a_sub b (a_extend a_id n))" .
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF res])
    fix r s assume env: "related_env g r s"
    from fn env obtain A B f f' T j where
      ty: "eval_exp (a_pi a b) r A" "eval_exp (a_pi a b) s B" "type_relation j A B T"
      and ff': "eval_exp m r f" "eval_exp m' s f'" "T f f'"
      unfolding semantic_expression_def by blast
    from ty(1,2) obtain d e where ev: "eval_exp a r d" "eval_exp a s e"
      and AB: "A = d_pi d r b" "B = d_pi e s b" by (auto simp: eval_constructor_simps)
    from ty(3) AB have st: "type_relation j (d_pi d r b) (d_pi e s b) T" by simp
    obtain R S where tr: "type_relation j d e R"
      and rel: "T = function_value R S"
      and fibers: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
        eval_exp b (extend_env s y) c' \<and> type_relation j c c' (S x y)"
    proof (rule semantic_pi_leftE[OF st])
      fix d' s' b' R S
      assume "d_pi e s b = d_pi d' s' b'" "T = function_value R S" "type_relation j d d' R"
         "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
           eval_exp b' (extend_env s' y) c' \<and> type_relation j c c' (S x y)"
      then show thesis by (intro that[where R=R and S=S]) auto
    qed
    from arg env obtain d' e' x y U k where dom: "eval_exp a r d'" "type_relation k d' e' U"
      and nn': "eval_exp n r x" "eval_exp n' s y" "U x y"
      unfolding semantic_expression_def by blast
    from eval_unique(1)[OF ev(1) dom(1)] tr dom(2) have "R = U" by (metis type_relation_unique)
    with nn'(3) have xy: "R x y" by simp
    from fibers[OF xy] obtain c c' where cc': "eval_exp b (extend_env r x) c" "type_relation j c c' (S x y)" by blast
    from xy ff'(3) rel obtain u v where uv: "eval_app f x u" "eval_app f' y v" "S x y u v"
      unfolding function_value_def by blast
    from eval_exp_sub[OF eval_sub_extend[OF eval_sub_id nn'(1)] cc'(1)] cc'(2)
      eval_exp_app[OF ff'(1) nn'(1) uv(1)] eval_exp_app[OF ff'(2) nn'(2) uv(2)] uv(3)
    show "\<exists>d e x y R j. eval_exp (a_sub b (a_extend a_id n)) r d \<and> type_relation j d e R \<and>
      eval_exp (a_app m n) r x \<and> eval_exp (a_app m' n') s y \<and> R x y" by blast
  qed
qed

lemma semantic_dependent_subtyping:
  assumes dom: "semantic_expression g (a_typ i) a a'"
    and cod: "semantic_subtyping (a' # g) b b'"
  shows "semantic_subtyping g (a_pi a b) (a_pi a' b') \<and>
    semantic_subtyping g (a_sigma a b) (a_sigma a' b')"
proof -
  from cod obtain j where fibers: "\<And>r s. related_env (a' # g) r s \<Longrightarrow>
    \<exists>f f' h h' S T. eval_exp b r f \<and> eval_exp b s f' \<and> eval_exp b' r h \<and> eval_exp b' s h' \<and>
      type_relation j f f' S \<and> type_relation j h h' T \<and> (\<forall>x y. S x y \<longrightarrow> T x y)"
    unfolding semantic_subtyping_def by blast
  let ?k = "max i j"
  have domains: "\<exists>d d' e e' R S T. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp a' r e \<and>
    eval_exp a' s e' \<and> type_relation ?k d d' R \<and> type_relation ?k e e' R \<and>
    (\<forall>x y. R x y \<longrightarrow>
      (\<exists>f f' h h'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and>
        eval_exp b' (extend_env r x) h \<and> eval_exp b' (extend_env s y) h' \<and>
        type_relation ?k f f' (S x y) \<and> type_relation ?k h h' (T x y) \<and>
        (\<forall>u v. S x y u v \<longrightarrow> T x y u v)))"
    if env: "related_env g r s" for r s
  proof -
    from dom env obtain d e' U where de': "eval_exp a r d" "eval_exp a' s e'"
      and st: "type_relation i d e' U" unfolding semantic_expression_universe by blast
    from semantic_expression_refl[OF dom] env obtain d' e R R' where ev: "eval_exp a s d'" "eval_exp a' r e"
      and ty: "type_relation i d d' R" "type_relation i e e' R'"
      unfolding semantic_expression_universe using eval_unique(1)[OF de'(1)] eval_unique(1)[OF de'(2)]
      by metis
    have "R = U" by (rule type_relation_unique[OF ty(1) st])
    moreover have "R' = U" by (rule type_relation_unique[OF type_relation_sym[OF ty(2)] type_relation_sym[OF st]])
    ultimately have ty': "type_relation i e e' R" using ty(2) by simp
    have lifted: "related_env (a' # g) (extend_env r x) (extend_env s y)" if "R x y" for x y
      by (rule related_env.related_extend[OF env ev(2) de'(2) ty' that])
    have "\<exists>W. \<forall>x y. R x y \<longrightarrow>
      (\<exists>f f' h h'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and>
        eval_exp b' (extend_env r x) h \<and> eval_exp b' (extend_env s y) h' \<and>
        type_relation ?k f f' (fst (W x y)) \<and> type_relation ?k h h' (snd (W x y)) \<and>
        (\<forall>u v. fst (W x y) u v \<longrightarrow> snd (W x y) u v))"
    proof (rule choice, rule allI)
      fix x
      show "\<exists>W. \<forall>y. R x y \<longrightarrow>
        (\<exists>f f' h h'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and>
          eval_exp b' (extend_env r x) h \<and> eval_exp b' (extend_env s y) h' \<and>
          type_relation ?k f f' (fst (W y)) \<and> type_relation ?k h h' (snd (W y)) \<and>
          (\<forall>u v. fst (W y) u v \<longrightarrow> snd (W y) u v))"
      proof (rule choice, rule allI)
        fix y
        show "\<exists>V. R x y \<longrightarrow>
          (\<exists>f f' h h'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and>
            eval_exp b' (extend_env r x) h \<and> eval_exp b' (extend_env s y) h' \<and>
            type_relation ?k f f' (fst V) \<and> type_relation ?k h h' (snd V) \<and>
            (\<forall>u v. fst V u v \<longrightarrow> snd V u v))"
        proof (cases "R x y")
          case True
          from fibers[OF lifted[OF True]] obtain f f' h h' S T where
            ev: "eval_exp b (extend_env r x) f" "eval_exp b (extend_env s y) f'"
              "eval_exp b' (extend_env r x) h" "eval_exp b' (extend_env s y) h'"
            and st: "type_relation j f f' S" "type_relation j h h' T"
            and incl: "\<forall>u v. S u v \<longrightarrow> T u v" by blast
          from True ev incl type_relation_cumulative[OF st(1), of ?k] type_relation_cumulative[OF st(2), of ?k]
          show ?thesis by (intro exI[of _ "(S,T)"]) (auto; blast)
        next
          case False
          then show ?thesis by (intro exI[of _ "(nat_value,nat_value)"]) simp
        qed
      qed
    qed
    then obtain W where W: "\<forall>x y. R x y \<longrightarrow>
      (\<exists>f f' h h'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and>
        eval_exp b' (extend_env r x) h \<and> eval_exp b' (extend_env s y) h' \<and>
        type_relation ?k f f' (fst (W x y)) \<and> type_relation ?k h h' (snd (W x y)) \<and>
        (\<forall>u v. fst (W x y) u v \<longrightarrow> snd (W x y) u v))" by blast
    from de' ev W type_relation_cumulative[OF ty(1), of ?k] type_relation_cumulative[OF ty', of ?k]
    show ?thesis
      by (intro exI[of _ d] exI[of _ d'] exI[of _ e] exI[of _ e'] exI[of _ R]
        exI[of _ "\<lambda>x y. fst (W x y)"] exI[of _ "\<lambda>x y. snd (W x y)"]) auto
  qed
  have both: "\<exists>d d' e e' R S T. eval_exp a r d \<and> eval_exp a s d' \<and> eval_exp a' r e \<and>
    eval_exp a' s e' \<and> type_relation ?k (d_pi d r b) (d_pi d' s b) (function_value R S) \<and>
    type_relation ?k (d_pi e r b') (d_pi e' s b') (function_value R T) \<and>
    type_relation ?k (d_sigma d r b) (d_sigma d' s b) (pair_value R S) \<and>
    type_relation ?k (d_sigma e r b') (d_sigma e' s b') (pair_value R T) \<and>
    (\<forall>u v. function_value R S u v \<longrightarrow> function_value R T u v) \<and>
    (\<forall>u v. pair_value R S u v \<longrightarrow> pair_value R T u v)"
    if "related_env g r s" for r s
  proof -
    from domains[OF that] obtain d d' e e' R S T where ev: "eval_exp a r d" "eval_exp a s d'" "eval_exp a' r e"
      "eval_exp a' s e'" and st: "type_relation ?k d d' R" "type_relation ?k e e' R"
      and h: "\<And>x y. R x y \<Longrightarrow>
         (\<exists>f f' h h'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and>
            eval_exp b' (extend_env r x) h \<and> eval_exp b' (extend_env s y) h' \<and>
            type_relation ?k f f' (S x y) \<and> type_relation ?k h h' (T x y) \<and>
            (\<forall>u v. S x y u v \<longrightarrow> T x y u v))" by blast
    from h have s: "\<And>x y. R x y \<Longrightarrow>
      \<exists>f f'. eval_exp b (extend_env r x) f \<and> eval_exp b (extend_env s y) f' \<and> type_relation ?k f f' (S x y)"
      and t: "\<And>x y. R x y \<Longrightarrow>
      \<exists>f f'. eval_exp b' (extend_env r x) f \<and> eval_exp b' (extend_env s y) f' \<and> type_relation ?k f f' (T x y)"
      and incl: "\<And>x y u v. R x y \<Longrightarrow> S x y u v \<Longrightarrow> T x y u v" by blast+
    have "\<forall>u v. function_value R S u v \<longrightarrow> function_value R T u v"
      unfolding function_value_def using incl by blast
    moreover have "\<forall>u v. pair_value R S u v \<longrightarrow> pair_value R T u v"
      unfolding pair_value_def using incl by blast
    ultimately show ?thesis
      using ev semantic_type.sem_pi[OF st(1) s] semantic_type.sem_pi[OF st(2) t]
        semantic_type.sem_sigma[OF st(1) s] semantic_type.sem_sigma[OF st(2) t] by blast
  qed
  from both have pi: "semantic_subtyping g (a_pi a b) (a_pi a' b')"
    unfolding semantic_subtyping_def by (intro exI[of _ ?k]) (meson eval_exp_pi)
  from both have sigma: "semantic_subtyping g (a_sigma a b) (a_sigma a' b')"
    unfolding semantic_subtyping_def by (intro exI[of _ ?k]) (meson eval_exp_sigma)
  show ?thesis using pi sigma by blast
qed

lemma semantic_related_values:
  assumes "semantic_expression g a m n" "related_env g r s"
    "eval_exp a r d" "type_relation i d e R"
  obtains x y where "eval_exp m r x" "eval_exp n s y" "R x y"
proof -
  from assms(1,2) obtain j d' e' x y S where
    d': "eval_exp a r d'" and st: "type_relation j d' e' S"
    and ev: "eval_exp m r x" "eval_exp n s y" and rel: "S x y"
    unfolding semantic_expression_def by blast
  from st type_relation_unique[OF assms(4)] eval_unique(1)[OF assms(3) d']
  have "R = S" by metis
  with ev rel show thesis by (intro that[of x y]) auto
qed

lemma semantic_eq:
  assumes a: "semantic_expression g (a_typ i) a a'"
    and m: "semantic_expression g a m m'" and n: "semantic_expression g a n n'"
  shows "semantic_expression g (a_typ i) (a_eq a m n) (a_eq a' m' n')"
  unfolding semantic_expression_universe
proof (intro allI impI)
  fix r s assume rs: "related_env g r s"
  from a rs obtain d e R where ev: "eval_exp a r d" "eval_exp a' s e"
    and ty: "type_relation i d e R" unfolding semantic_expression_universe by blast
  obtain x y where xy: "eval_exp m r x" "eval_exp m' s y" "R x y"
    by (rule semantic_related_values[OF m rs ev(1) ty]) (auto intro: that)
  obtain z w where zw: "eval_exp n r z" "eval_exp n' s w" "R z w"
    by (rule semantic_related_values[OF n rs ev(1) ty]) (auto intro: that)
  from semantic_type.sem_eq[OF ty xy(3) zw(3)]
    eval_exp_eq[OF ev(1) xy(1) zw(1)] eval_exp_eq[OF ev(2) xy(2) zw(2)]
  show "\<exists>d e R. eval_exp (a_eq a m n) r d \<and> eval_exp (a_eq a' m' n') s e \<and> type_relation i d e R" by blast
qed

lemma semantic_refl:
  assumes a: "semantic_expression g (a_typ i) a a" and m: "semantic_expression g a m n"
  shows "semantic_expression g (a_eq a m m) (a_refl a m) (a_refl a' n)"
proof -
  from semantic_expression_refl[OF m] have mm: "semantic_expression g a m m" by blast
  from semantic_eq[OF a mm mm] have target: "semantic_expression g (a_typ i) (a_eq a m m) (a_eq a m m)" .
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF target])
    fix r s assume rs: "related_env g r s"
    from a rs obtain d e R where ev: "eval_exp a r d" "eval_exp a s e"
      and ty: "type_relation i d e R" unfolding semantic_expression_universe by blast
    obtain x y where xy: "eval_exp m r x" "eval_exp n s y" "R x y"
      by (rule semantic_related_values[OF m rs ev(1) ty]) (auto intro: that)
    obtain x' z where xz: "eval_exp m r x'" "eval_exp m s z" "R x' z"
      by (rule semantic_related_values[OF mm rs ev(1) ty]) (auto intro: that)
    from eval_unique(1)[OF xy(1) xz(1)] xz(3) have xz': "R x z" by simp
    have rr: "R x x" using partial_equiv_refl[OF type_relation_per[OF ty] xy(3)] by blast
    from semantic_type.sem_eq[OF ty xz' xz'] equality_value.eq_reflexive[where R=R, OF rr rr xy(3)]
      eval_exp_eq[OF ev(1) xy(1) xy(1)] eval_exp_refl[OF xy(1), of a] eval_exp_refl[OF xy(2), of a']
    show "\<exists>d e x y R j. eval_exp (a_eq a m m) r d \<and> type_relation j d e R \<and>
      eval_exp (a_refl a m) r x \<and> eval_exp (a_refl a' n) s y \<and> R x y" by blast
  qed
qed

lemma semantic_fst:
  assumes a: "semantic_expression g (a_typ i) a a"
    and pair: "semantic_expression g (a_sigma a b) m n"
  shows "semantic_expression g a (a_fst m) (a_fst n)"
proof (rule semantic_expression_from_left_type[OF a])
  fix r s assume rs: "related_env g r s"
  from pair rs obtain A B j f f' T where ty: "eval_exp (a_sigma a b) r A" "eval_exp (a_sigma a b) s B"
    "type_relation j A B T" and ff': "eval_exp m r f" "eval_exp n s f'" "T f f'"
    unfolding semantic_expression_def by blast
  from ty(1,2) obtain d e where d: "eval_exp a r d"
    and AB: "A = d_sigma d r b" "B = d_sigma e s b" by (auto simp: eval_constructor_simps)
  from ty(3) AB have st: "type_relation j (d_sigma d r b) (d_sigma e s b) T" by simp
  obtain R S where tr: "type_relation j d e R" and rel: "T = pair_value R S"
    by (rule semantic_sigma_leftE[OF st]) (auto intro!: that)
  from ff'(3) rel obtain x y where ev: "eval_fst f x" "eval_fst f' y" "R x y"
    unfolding pair_value_def by blast
  from d tr eval_exp_fst[OF ff'(1) ev(1)] eval_exp_fst[OF ff'(2) ev(2)] ev(3)
  show "\<exists>d e x y R j. eval_exp a r d \<and> type_relation j d e R \<and>
    eval_exp (a_fst m) r x \<and> eval_exp (a_fst n) s y \<and> R x y" by blast
qed

lemma semantic_snd:
  assumes a: "semantic_expression g (a_typ i) a a"
    and b: "semantic_expression (a # g) (a_typ i) b b"
    and pair: "semantic_expression g (a_sigma a b) m n"
  shows "semantic_expression g (a_sub b (a_extend a_id (a_fst m))) (a_snd m) (a_snd n)"
proof -
  from semantic_fst[OF a pair] have "semantic_expression g a (a_fst m) (a_fst n)" .
  from semantic_expression_refl[OF this] have "semantic_expression g a (a_fst m) (a_fst m)" by blast
  from semantic_universe_substitution[OF semantic_instantiation[OF a this] b]
  have res: "semantic_expression g (a_typ i) (a_sub b (a_extend a_id (a_fst m))) (a_sub b (a_extend a_id (a_fst m)))" .
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF res])
    fix r s assume rs: "related_env g r s"
    from pair rs obtain A B j f f' T where ty: "eval_exp (a_sigma a b) r A" "eval_exp (a_sigma a b) s B"
      "type_relation j A B T" and ff': "eval_exp m r f" "eval_exp n s f'" "T f f'"
      unfolding semantic_expression_def by blast
    from ty(1,2) obtain d e where AB: "A = d_sigma d r b" "B = d_sigma e s b"
      by (auto simp: eval_constructor_simps)
    from ty(3) AB have st: "type_relation j (d_sigma d r b) (d_sigma e s b) T" by simp
    obtain R S where rel: "T = pair_value R S" and fibers:
      "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
        eval_exp b (extend_env s y) c' \<and> type_relation j c c' (S x y)"
    proof (rule semantic_sigma_leftE[OF st])
      fix d' s' b' R S
      assume "d_sigma e s b = d_sigma d' s' b'" "T = pair_value R S" "type_relation j d d' R"
        "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
          eval_exp b' (extend_env s' y) c' \<and> type_relation j c c' (S x y)"
      then show thesis by (intro that[where R=R and S=S]) auto
    qed
    from ff'(3) rel obtain x y u v where ev: "eval_fst f x" "eval_fst f' y" "eval_snd f u" "eval_snd f' v"
      and uv: "R x y" "S x y u v" unfolding pair_value_def by blast
    from fibers[OF uv(1)] obtain c c' where cc': "eval_exp b (extend_env r x) c"
      "type_relation j c c' (S x y)" by blast
    from eval_exp_sub[OF eval_sub_extend[OF eval_sub_id eval_exp_fst[OF ff'(1) ev(1)]] cc'(1)]
      cc'(2) eval_exp_snd[OF ff'(1) ev(3)] eval_exp_snd[OF ff'(2) ev(4)] uv(2)
    show "\<exists>d e x y R j. eval_exp (a_sub b (a_extend a_id (a_fst m))) r d \<and> type_relation j d e R \<and>
      eval_exp (a_snd m) r x \<and> eval_exp (a_snd n) s y \<and> R x y" by blast
  qed
qed

lemma semantic_pair:
  assumes a: "semantic_expression g (a_typ i) a a"
    and b: "semantic_expression (a # g) (a_typ i) b b"
    and fst: "semantic_expression g a m m'"
    and snd: "semantic_expression g (a_sub b (a_extend a_id m)) n n'"
  shows "semantic_expression g (a_sigma a b) (a_pair m a1 n b1) (a_pair m' a2 n' b2)"
proof -
  from semantic_sigma[OF a b] have target: "semantic_expression g (a_typ i) (a_sigma a b) (a_sigma a b)" .
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF target])
    fix r s assume rs: "related_env g r s"
    obtain d e R S where de: "eval_exp a r d" "eval_exp a s e" and st: "type_relation (max i i) d e R"
      and fibers: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
        eval_exp b (extend_env s y) c' \<and> type_relation (max i i) c c' (S x y)"
      by (rule semantic_binderE[OF a b rs]) (auto intro!: that)
    obtain x y where mm': "eval_exp m r x" "eval_exp m' s y" "R x y"
      by (rule semantic_related_values[OF fst rs de(1) st]) (auto intro: that)
    from fibers[OF mm'(3)] obtain d' e' where ev: "eval_exp b (extend_env r x) d'"
      and st': "type_relation (max i i) d' e' (S x y)" by blast
    have ev': "eval_exp (a_sub b (a_extend a_id m)) r d'"
      by (rule eval_exp_sub[OF eval_sub_extend[OF eval_sub_id mm'(1)] ev])
    obtain u v where nn': "eval_exp n r u" "eval_exp n' s v" "S x y u v"
      by (rule semantic_related_values[OF snd rs ev' st']) (auto intro: that)
    from mm'(3) nn'(3) have "pair_value R S (d_pair x u) (d_pair y v)"
      unfolding pair_value_def by (meson eval_fst_pair eval_snd_pair)
    from semantic_type.sem_sigma[OF st fibers] this
      eval_exp_sigma[OF de(1)] eval_exp_pair[OF mm'(1) nn'(1)] eval_exp_pair[OF mm'(2) nn'(2)]
    show "\<exists>d e x y R j. eval_exp (a_sigma a b) r d \<and> type_relation j d e R \<and>
      eval_exp (a_pair m a1 n b1) r x \<and> eval_exp (a_pair m' a2 n' b2) s y \<and> R x y" by blast
  qed
qed

lemma semantic_natrec_expression:
  assumes a: "semantic_expression (a_nat # g) (a_typ i) a b"
    and z: "semantic_expression g (a_sub a (a_extend a_id a_zero)) mz nz"
    and step: "semantic_expression (a # a_nat # g)
      (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ms ns"
    and arg: "semantic_expression g a_nat m n"
  shows "semantic_expression g (a_sub a (a_extend a_id m)) (a_natrec a mz ms m) (a_natrec b nz ns n)"
proof -
  from semantic_expression_refl[OF a] have aa: "semantic_expression (a_nat # g) (a_typ i) a a" by blast
  from semantic_expression_refl[OF arg] have mm: "semantic_expression g a_nat m m" by blast
  from semantic_universe_substitution[OF semantic_instantiation[OF semantic_nat mm] aa]
  have target: "semantic_expression g (a_typ i) (a_sub a (a_extend a_id m)) (a_sub a (a_extend a_id m))" .
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF target])
    fix r s assume rs: "related_env g r s"
    have nat_env: "related_env (a_nat # g) (extend_env r x) (extend_env s y)" if "nat_value x y" for x y
      by (rule related_env.related_extend[where R=nat_value and i=0,
          OF rs eval_exp_nat eval_exp_nat semantic_type.sem_nat that])
    have "\<exists>P. \<forall>x y. nat_value x y \<longrightarrow>
      (\<exists>d e. eval_exp a (extend_env r x) d \<and> eval_exp b (extend_env s y) e \<and> type_relation i d e (P x y))"
    proof (rule choice, rule allI)
      fix x
      show "\<exists>Q. \<forall>y. nat_value x y \<longrightarrow> (\<exists>d e. eval_exp a (extend_env r x) d \<and>
        eval_exp b (extend_env s y) e \<and> type_relation i d e (Q y))"
      proof (rule choice, rule allI)
        fix y
        show "\<exists>R. nat_value x y \<longrightarrow> (\<exists>d e. eval_exp a (extend_env r x) d \<and>
          eval_exp b (extend_env s y) e \<and> type_relation i d e R)"
        proof (cases "nat_value x y")
          case True
          from a nat_env[OF True] obtain d e R where "eval_exp a (extend_env r x) d"
            "eval_exp b (extend_env s y) e" "type_relation i d e R"
            unfolding semantic_expression_universe by blast
          then show ?thesis by blast
        next
          case False
          then show ?thesis by (intro exI[of _ nat_value]) simp
        qed
      qed
    qed
    then obtain P where P: "\<And>x y. nat_value x y \<Longrightarrow>
      \<exists>d e. eval_exp a (extend_env r x) d \<and> eval_exp b (extend_env s y) e \<and> type_relation i d e (P x y)"
      by blast
    from P[OF nat_value.nat_zero] obtain d e where der: "eval_exp a (extend_env r d_zero) d"
      and de: "type_relation i d e (P d_zero d_zero)" by blast
    from eval_exp_sub[OF eval_sub_extend[OF eval_sub_id eval_exp_zero] der]
    have zev: "eval_exp (a_sub a (a_extend a_id a_zero)) r d" .
    obtain u v where zz: "eval_exp mz r u" "eval_exp nz s v" "P d_zero d_zero u v"
      by (rule semantic_related_values[OF z rs zev de]) (auto intro: that)
    have branch: "\<exists>u' v'. eval_exp ms (extend_env (extend_env r x) u) u' \<and>
      eval_exp ns (extend_env (extend_env s y) v) v' \<and> P (d_succ x) (d_succ y) u' v'"
      if xy: "nat_value x y" and uv: "P x y u v" for x y u v
    proof -
      from P[OF xy] obtain f h where f: "eval_exp a (extend_env r x) f"
        and fh: "type_relation i f h (P x y)" by blast
      from aa nat_env[OF xy] obtain f' h' R where ev: "eval_exp a (extend_env r x) f'"
        "eval_exp a (extend_env s y) h'" and st: "type_relation i f' h' R"
        unfolding semantic_expression_universe by blast
      from eval_unique(1)[OF f ev(1)] fh st have "R = P x y" by (metis type_relation_unique)
      with uv have "R u v" by simp
      from related_env.related_extend[OF nat_env[OF xy] ev st this]
      have ctx: "related_env (a # a_nat # g) (extend_env (extend_env r x) u) (extend_env (extend_env s y) v)" .
      from P[OF nat_value.nat_succ[OF xy]] obtain fS hS where fS: "eval_exp a (extend_env r (d_succ x)) fS"
        and fhS: "type_relation i fS hS (P (d_succ x) (d_succ y))" by blast
      let ?t = "a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))"
      have "eval_sub ?t (extend_env (extend_env r x) u) (extend_env r (d_succ x))"
        by (simp add: eval_constructor_simps)
      from eval_exp_sub[OF this fS] have stp: "eval_exp (a_sub a ?t) (extend_env (extend_env r x) u) fS" .
      show ?thesis by (rule semantic_related_values[OF step ctx stp fhS]) blast
    qed
    obtain x y where mn: "eval_exp m r x" "eval_exp n s y" "nat_value x y"
      by (rule semantic_related_values[OF arg rs eval_exp_nat
            semantic_type.sem_nat[where lower="universe_chain 0" and level=0]]) (auto intro: that)
    from semantic_natrec[OF mn(3) P zz branch] obtain u' v' where
      rec: "eval_natrec a mz ms x r u'" "eval_natrec b nz ns y s v'" "P x y u' v'" by blast
    from P[OF mn(3)] obtain f h where fh: "eval_exp a (extend_env r x) f" "type_relation i f h (P x y)" by blast
    from eval_exp_sub[OF eval_sub_extend[OF eval_sub_id mn(1)] fh(1)] fh(2)
      eval_exp_natrec[OF mn(1) rec(1)] eval_exp_natrec[OF mn(2) rec(2)] rec(3)
    show "\<exists>d e x y R j. eval_exp (a_sub a (a_extend a_id m)) r d \<and> type_relation j d e R \<and>
      eval_exp (a_natrec a mz ms m) r x \<and> eval_exp (a_natrec b nz ns n) s y \<and> R x y" by blast
  qed
qed

abbreviation eqrec_env where
  "eqrec_env r x y p \<equiv> extend_env (extend_env (extend_env r x) y) p"

lemma related_eqrec_env:
  assumes rs: "related_env g r s" and de: "eval_exp a r d" "eval_exp a s e"
    and st: "type_relation i d e R" and xy: "R x x'" "R y y'"
    and pq: "equality_value R x y p qv"
  shows "related_env (eqrec_equation a # eqrec_endpoints a g) (eqrec_env r x y p) (eqrec_env s x' y' qv)"
proof -
  have x: "related_env (a # g) (extend_env r x) (extend_env s x')"
    by (rule related_env.related_extend[OF rs de st xy(1)])
  have wr: "eval_exp (a_sub a a_weaken) (extend_env r x) d"
    and ws: "eval_exp (a_sub a a_weaken) (extend_env s x') e"
    using de by (simp_all add: eval_constructor_simps)
  have y: "related_env (a_sub a a_weaken # a # g)
      (extend_env (extend_env r x) y) (extend_env (extend_env s x') y')"
    by (rule related_env.related_extend[OF x wr ws st xy(2)])
  let ?T = "a_eq (a_sub a (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)"
  have "eval_exp ?T (extend_env (extend_env r x) y) (d_eq d x y)"
    "eval_exp ?T (extend_env (extend_env s x') y') (d_eq e x' y')"
    using de by (simp_all add: eval_constructor_simps)
  from related_env.related_extend[OF y this semantic_type.sem_eq[OF st xy] pq] show ?thesis .
qed

lemma semantic_eqrec_inputsE:
  assumes a: "semantic_expression g (a_typ i) a a"
    and x: "semantic_expression g a x x'" and y: "semantic_expression g a y y'"
    and p: "semantic_expression g (a_eq a x y) p p'" and rs: "related_env g r s"
  obtains d e R u u' v v' w w' where
    "eval_exp a r d" "eval_exp a s e" "type_relation i d e R"
    "eval_exp x r u" "eval_exp x' s u'" "R u u'" "eval_exp y r v" "eval_exp y' s v'" "R v v'"
    "eval_exp p r w" "eval_exp p' s w'" "equality_value R u v w w'"
proof -
  from a rs obtain d e R where de: "eval_exp a r d" "eval_exp a s e"
    and st: "type_relation i d e R" unfolding semantic_expression_universe by blast
  obtain u u' where uu': "eval_exp x r u" "eval_exp x' s u'" "R u u'"
    by (rule semantic_related_values[OF x rs de(1) st]) (auto intro: that)
  obtain v v' where vv': "eval_exp y r v" "eval_exp y' s v'" "R v v'"
    by (rule semantic_related_values[OF y rs de(1) st]) (auto intro: that)
  obtain w w' where ww': "eval_exp p r w" "eval_exp p' s w'" "equality_value R u v w w'"
    by (rule semantic_related_values[OF p rs eval_exp_eq[OF de(1) uu'(1) vv'(1)]
          semantic_type.sem_eq[OF st uu'(3) vv'(3)]]) (auto intro: that)
  from de st uu' vv' ww' show thesis by (rule that)
qed

lemma semantic_eqrec_expression:
  assumes a: "semantic_expression g (a_typ i) a a'"
    and x: "semantic_expression g a x x'" and y: "semantic_expression g a y y'"
    and b: "semantic_expression (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b b'"
    and br: "semantic_expression (a # g)
      (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0)))) br br'"
    and p: "semantic_expression g (a_eq a x y) p p'"
  shows "semantic_expression g (a_sub b (a_extend (a_extend (a_extend a_id x) y) p))
    (a_eqrec a b br x y p) (a_eqrec a' b' br' x' y' p')"
proof -
  let ?ty = "a_sub b (a_extend (a_extend (a_extend a_id x) y) p)"
  from semantic_expression_refl[OF a] have aa: "semantic_expression g (a_typ i) a a" by blast
  from semantic_expression_refl[OF b] have bb: "semantic_expression (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b b" by blast
  from semantic_expression_refl[OF x] semantic_expression_refl[OF y] semantic_expression_refl[OF p]
  have args: "semantic_expression g a x x" "semantic_expression g a y y"
    "semantic_expression g (a_eq a x y) p p" by blast+
  have target: "semantic_expression g (a_typ j) ?ty ?ty"
    unfolding semantic_expression_universe
  proof (intro allI impI)
    fix r s assume rs: "related_env g r s"
    obtain d e R u u' v v' w w' where
      de: "eval_exp a r d" "eval_exp a s e" and st: "type_relation i d e R"
      and uv: "eval_exp x r u" "eval_exp x s u'" "R u u'" "eval_exp y r v" "eval_exp y s v'" "R v v'"
      and ww: "eval_exp p r w" "eval_exp p s w'" "equality_value R u v w w'"
      by (rule semantic_eqrec_inputsE[OF aa args rs]) (auto intro: that)
    from bb related_eqrec_env[OF rs de st uv(3,6) ww(3)] obtain c c' S where
      cc: "eval_exp b (eqrec_env r u v w) c" "eval_exp b (eqrec_env s u' v' w') c'"
      and rel: "type_relation j c c' S" unfolding semantic_expression_universe by blast
    from eval_exp_sub[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_id uv(1)] uv(4)] ww(1)] cc(1)]
      eval_exp_sub[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_id uv(2)] uv(5)] ww(2)] cc(2)]
      rel show "\<exists>d e R. eval_exp ?ty r d \<and> eval_exp ?ty s e \<and> type_relation j d e R" by blast
  qed
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF target])
    fix r s assume rs: "related_env g r s"
    obtain d e R u u' v v' w w' where
      de: "eval_exp a r d" "eval_exp a s e" and st: "type_relation i d e R"
      and uv: "eval_exp x r u" "eval_exp x' s u'" "R u u'" "eval_exp y r v" "eval_exp y' s v'" "R v v'"
      and ww: "eval_exp p r w" "eval_exp p' s w'" "equality_value R u v w w'"
      by (rule semantic_eqrec_inputsE[OF aa x y p rs]) (auto intro: that)
    from a rs obtain d' f S where df: "eval_exp a r d'" "eval_exp a' s f"
      and ty: "type_relation i d' f S" unfolding semantic_expression_universe by blast
    from type_relation_unique[OF st] eval_unique(1)[OF de(1) df(1)] ty
    have dt: "type_relation i d f R" by metis
    let ?choose = "\<lambda>x x' y y' p qv. (SOME T. \<exists>c c'. eval_exp b (eqrec_env r x y p) c \<and>
      eval_exp b' (eqrec_env s x' y' qv) c' \<and> type_relation j c c' T)"
    have motive: "\<exists>c c'. eval_exp b (eqrec_env r x y p) c \<and> eval_exp b' (eqrec_env s x' y' qv) c' \<and>
      type_relation j c c' (?choose x x' y y' p qv)"
      if xy: "R x x'" "R y y'" and pq: "equality_value R x y p qv" for x x' y y' p qv
    proof -
      from b related_eqrec_env[OF rs de st xy pq] have
        "\<exists>T c c'. eval_exp b (eqrec_env r x y p) c \<and> eval_exp b' (eqrec_env s x' y' qv) c' \<and> type_relation j c c' T"
        unfolding semantic_expression_universe by blast
      from someI_ex[OF this] show ?thesis .
    qed
    have branch: "\<exists>l k. eval_exp br (extend_env r x) l \<and> eval_exp br' (extend_env s y) k \<and>
      ?choose x y x y (d_refl x) (d_refl y) l k" if xy: "R x y" for x y
    proof -
      from partial_equiv_refl[OF type_relation_per[OF st] xy] have xx: "R x x" by blast
      from motive[OF xy xy equality_value.eq_reflexive[where R=R, OF xx xx xy]]
      obtain c c' where cc: "eval_exp b (eqrec_env r x x (d_refl x)) c"
        "type_relation j c c' (?choose x y x y (d_refl x) (d_refl y))" by blast
      have ev: "eval_exp (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0))))
          (extend_env r x) c"
        using cc(1) by (simp add: eval_constructor_simps)
      have "related_env (a # g) (extend_env r x) (extend_env s y)"
        by (rule related_env.related_extend[OF rs de st xy])
      show ?thesis
      proof (rule semantic_related_values[OF br \<open>related_env (a # g) (extend_env r x) (extend_env s y)\<close> ev cc(2)])
        fix l k
        assume "eval_exp br (extend_env r x) l" "eval_exp br' (extend_env s y) k"
          "?choose x y x y (d_refl x) (d_refl y) l k"
        then show ?thesis by blast
      qed
    qed
    from semantic_eqrec[where P="?choose", OF dt uv(3,6) ww(3) motive branch] obtain l k where rec:
      "eval_eqrec d b br u v w r l" "eval_eqrec f b' br' u' v' w' s k"
      "?choose u u' v v' w w' l k" by blast
    from motive[OF uv(3,6) ww(3)] obtain c c' where cc: "eval_exp b (eqrec_env r u v w) c"
      "type_relation j c c' (?choose u u' v v' w w')" by blast
    from eval_exp_sub[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_id uv(1)] uv(4)] ww(1)] cc(1)]
      cc(2) eval_exp_eqrec[OF de(1) uv(1,4) ww(1) rec(1)]
      eval_exp_eqrec[OF df(2) uv(2,5) ww(2) rec(2)] rec(3)
    show "\<exists>d e v1 v2 R j. eval_exp ?ty r d \<and> type_relation j d e R \<and>
      eval_exp (a_eqrec a b br x y p) r v1 \<and> eval_exp (a_eqrec a' b' br' x' y' p') s v2 \<and> R v1 v2" by blast
  qed
qed

lemma semantic_expression_rewrite:
  assumes valid: "semantic_expression g a m n"
    and typ_eval: "\<And>r s d. related_env g r s \<Longrightarrow> eval_exp a r d \<Longrightarrow> eval_exp a' r d"
    and left_eval: "\<And>r s x. related_env g r s \<Longrightarrow> eval_exp m r x \<Longrightarrow> eval_exp m' r x"
    and right_eval: "\<And>r s y. related_env g r s \<Longrightarrow> eval_exp n s y \<Longrightarrow> eval_exp n' s y"
  shows "semantic_expression g a' m' n'"
proof -
  from valid obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp a r d \<and> eval_exp a s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp n s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis
  proof (rule semantic_expressionI[where i=i])
    fix r s assume rs: "related_env g r s"
    from h[OF rs] obtain d e x y R where ev: "eval_exp a r d" "eval_exp a s e"
      "eval_exp m r x" "eval_exp n s y" and st: "type_relation i d e R" and xy: "R x y" by blast
    from typ_eval[OF rs ev(1)] typ_eval[OF related_env_sym[OF rs] ev(2)] left_eval[OF rs ev(3)] right_eval[OF rs ev(4)] st xy
    show "\<exists>d e x y R. eval_exp a' r d \<and> eval_exp a' s e \<and> type_relation i d e R \<and>
      eval_exp m' r x \<and> eval_exp n' s y \<and> R x y" by blast
  qed
qed

lemma semantic_substitution_rewrite:
  assumes "semantic_substitution g h t u"
    and "\<And>r s r'. related_env g r s \<Longrightarrow> eval_sub t r r' \<Longrightarrow> eval_sub t' r r'"
    and "\<And>r s s'. related_env g r s \<Longrightarrow> eval_sub u s s' \<Longrightarrow> eval_sub u' s s'"
  shows "semantic_substitution g h t' u'"
  using assms unfolding semantic_substitution_def by blast

lemma eval_pi_beta:
  "eval_exp (a_app (a_fn a m) n) r d \<longleftrightarrow> eval_exp (a_sub m (a_extend a_id n)) r d"
  by (auto simp: eval_constructor_simps)

lemma eval_sigma_beta_fst:
  "eval_exp (a_fst (a_pair m a n b)) r d \<longleftrightarrow>
    eval_exp m r d \<and> (\<exists>e. eval_exp n r e)"
  by (auto simp: eval_constructor_simps elim: eval_fst.cases intro: eval_fst_pair)

lemma eval_sigma_beta_snd:
  "eval_exp (a_snd (a_pair m a n b)) r e \<longleftrightarrow>
    eval_exp n r e \<and> (\<exists>d. eval_exp m r d)"
  by (auto simp: eval_constructor_simps; blast intro: eval_snd_pair)

lemma eval_sub_liftI:
  "eval_sub s r t \<Longrightarrow> eval_sub (q s) (extend_env r x) (extend_env t x)"
  unfolding eval_sub_lift by blast

lemma semantic_expression_exists:
  assumes "semantic_expression g a m n" "related_env g r s"
  shows "\<exists>x. eval_exp m r x"
  using assms unfolding semantic_expression_def by blast

lemma eval_sub_at:
  assumes "semantic_substitution g h t u" "related_env g r s"
  shows "\<exists>r'. eval_sub t r r'"
  using assms unfolding semantic_substitution_def by blast

lemma semantic_fn_substitution:
  assumes t: "semantic_substitution g h t t"
    and a: "semantic_expression h (a_typ i) a a"
    and m: "semantic_expression (a # h) b m m"
  shows "semantic_expression g (a_sub (a_pi a b) t) (a_sub (a_fn a m) t)
    (a_fn (a_sub a t) (a_sub m (q t)))"
proof -
  from semantic_expression_substitution[OF t semantic_fn[OF a m, where u=a and v=a]]
  have h: "semantic_expression g (a_sub (a_pi a b) t) (a_sub (a_fn a m) t) (a_sub (a_fn a m) t)" .
  from h obtain k where evidence: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp (a_sub (a_pi a b) t) r d \<and> eval_exp (a_sub (a_pi a b) t) s e \<and>
      type_relation k d e R \<and> eval_exp (a_sub (a_fn a m) t) r x \<and>
      eval_exp (a_sub (a_fn a m) t) s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis
  proof (rule semantic_expressionI[where i=k])
    fix r s assume rs: "related_env g r s"
    from t rs obtain r' s' where sub: "eval_sub t r r'" "eval_sub t s s'"
      unfolding semantic_substitution_def by blast
    from evidence[OF rs] obtain d e x y R where vals: "eval_exp (a_sub (a_pi a b) t) r d"
      "eval_exp (a_sub (a_pi a b) t) s e" "type_relation k d e R"
      "eval_exp (a_sub (a_fn a m) t) r x" "eval_exp (a_sub (a_fn a m) t) s y" "R x y" by blast
    from vals(1) obtain r'' c where ev: "eval_sub t r r''" and dc: "d = d_pi c r'' b"
      by (auto simp: eval_constructor_simps)
    have "r'' = r'"
      by (rule eval_unique_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
        THEN conjunct2, rule_format, OF ev sub(1)])
    with dc vals(3) have pi: "type_relation k (d_pi c r' b) e R" by simp
    obtain S V where rel: "R = function_value S V"
      by (rule semantic_pi_leftE[OF pi]) (auto intro: that)
    have "eval_exp (a_sub (a_fn a m) t) s (d_fn s' m)"
      by (rule eval_exp_sub[OF sub(2) eval_exp_fn])
    from eval_unique(1)[OF vals(5) this] have y: "y = d_fn s' m" .
    have moved: "eval_app (d_fn s (a_sub m (q t))) v w" if "eval_app y v w" for v w
    proof -
      from that y have "eval_exp m (extend_env s' v) w" by (simp add: eval_constructor_simps)
      from eval_exp_sub[OF eval_sub_liftI[OF sub(2)] this]
      show ?thesis by (rule eval_app_fn)
    qed
    from vals(6) moved have "R x (d_fn s (a_sub m (q t)))"
      unfolding rel function_value_def by blast
    with vals(1,2,3,4) eval_exp_fn[of "a_sub a t" "a_sub m (q t)" s]
    show "\<exists>d e x y R. eval_exp (a_sub (a_pi a b) t) r d \<and> eval_exp (a_sub (a_pi a b) t) s e \<and>
      type_relation k d e R \<and> eval_exp (a_sub (a_fn a m) t) r x \<and>
      eval_exp (a_fn (a_sub a t) (a_sub m (q t))) s y \<and> R x y" by blast
  qed
qed

lemma semantic_binder_substitution:
  assumes t: "semantic_substitution g h t t"
    and a: "semantic_expression h (a_typ i) a a"
    and b: "semantic_expression (a # h) (a_typ i) b b"
  shows "semantic_expression g (a_typ i) (a_sub (a_pi a b) t) (a_pi (a_sub a t) (a_sub b (q t)))"
    and "semantic_expression g (a_typ i) (a_sub (a_sigma a b) t) (a_sigma (a_sub a t) (a_sub b (q t)))"
proof -
  have both: "\<exists>d e R S r' s'. eval_sub t r r' \<and> eval_sub t s s' \<and>
    eval_exp a r' d \<and> eval_exp a s' e \<and> type_relation i d e R \<and>
    (\<forall>x y. R x y \<longrightarrow>
      (\<exists>c c'. eval_exp b (extend_env r' x) c \<and> eval_exp (a_sub b (q t)) (extend_env s y) c' \<and>
        type_relation i c c' (S x y)))"
    if rs: "related_env g r s" for r s
  proof -
    from t rs obtain r' s' where sub: "eval_sub t r r'" "eval_sub t s s'" and env: "related_env h r' s'"
      unfolding semantic_substitution_def by blast
    obtain d e R S where de: "eval_exp a r' d" "eval_exp a s' e"
      and tr: "type_relation (max i i) d e R"
      and fib: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r' x) c \<and>
        eval_exp b (extend_env s' y) c' \<and> type_relation (max i i) c c' (S x y)"
    proof (rule semantic_binderE[OF a b env])
      fix d e R S
      assume "eval_exp a r' d" "eval_exp a s' e" "type_relation (max i i) d e R"
        "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r' x) c \<and>
          eval_exp b (extend_env s' y) c' \<and> type_relation (max i i) c c' (S x y)"
      then show thesis by (rule that)
    qed
    from fib eval_exp_sub[OF eval_sub_liftI[OF sub(2)]]
    have "\<forall>x y. R x y \<longrightarrow>
      (\<exists>c c'. eval_exp b (extend_env r' x) c \<and> eval_exp (a_sub b (q t)) (extend_env s y) c' \<and>
        type_relation i c c' (S x y))" by (simp only: max.idem) blast
    with de sub tr show ?thesis by (simp only: max.idem) blast
  qed
  show "semantic_expression g (a_typ i) (a_sub (a_pi a b) t) (a_pi (a_sub a t) (a_sub b (q t)))"
    unfolding semantic_expression_universe
  proof (intro allI impI)
    fix r s assume rs: "related_env g r s"
    from both[OF rs] obtain d e R S r' s' where sub: "eval_sub t r r'" "eval_sub t s s'"
      and de: "eval_exp a r' d" "eval_exp a s' e" and tr: "type_relation i d e R"
      and fib: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r' x) c \<and>
        eval_exp (a_sub b (q t)) (extend_env s y) c' \<and> type_relation i c c' (S x y)" by blast
    from semantic_type.sem_pi[OF tr fib] eval_exp_sub[OF sub(1) eval_exp_pi[OF de(1)]]
      eval_exp_pi[OF eval_exp_sub[OF sub(2) de(2)]]
    show "\<exists>d e R. eval_exp (a_sub (a_pi a b) t) r d \<and>
      eval_exp (a_pi (a_sub a t) (a_sub b (q t))) s e \<and> type_relation i d e R" by blast
  qed
  show "semantic_expression g (a_typ i) (a_sub (a_sigma a b) t) (a_sigma (a_sub a t) (a_sub b (q t)))"
    unfolding semantic_expression_universe
  proof (intro allI impI)
    fix r s assume rs: "related_env g r s"
    from both[OF rs] obtain d e R S r' s' where sub: "eval_sub t r r'" "eval_sub t s s'"
      and de: "eval_exp a r' d" "eval_exp a s' e" and tr: "type_relation i d e R"
      and fib: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r' x) c \<and>
        eval_exp (a_sub b (q t)) (extend_env s y) c' \<and> type_relation i c c' (S x y)" by blast
    from semantic_type.sem_sigma[OF tr fib] eval_exp_sub[OF sub(1) eval_exp_sigma[OF de(1)]]
      eval_exp_sigma[OF eval_exp_sub[OF sub(2) de(2)]]
    show "\<exists>d e R. eval_exp (a_sub (a_sigma a b) t) r d \<and>
      eval_exp (a_sigma (a_sub a t) (a_sub b (q t))) s e \<and> type_relation i d e R" by blast
  qed
qed

lemma semantic_pi_eta:
  assumes valid: "semantic_expression g (a_pi a b) m m"
  shows "semantic_expression g (a_pi a b) m (a_fn a (a_app (a_sub m a_weaken) (a_var 0)))"
proof -
  from valid obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp (a_pi a b) r d \<and> eval_exp (a_pi a b) s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp m s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis
  proof (rule semantic_expressionI[where i=i])
    fix r s assume rs: "related_env g r s"
    let ?body = "a_app (a_sub m a_weaken) (a_var 0)"
    from h[OF rs] obtain d e x y R where ev: "eval_exp (a_pi a b) r d" "eval_exp (a_pi a b) s e"
      "eval_exp m r x" "eval_exp m s y" and st: "type_relation i d e R" and xy: "R x y" by blast
    from ev(1) obtain d' where dd': "d = d_pi d' r b" by (auto simp: eval_constructor_simps)
    obtain Q S where R: "R = function_value Q S"
      by (rule semantic_pi_leftE[OF st[unfolded dd']]) (auto intro: that)
    have "eval_app (d_fn s ?body) u v" if "eval_app y u v" for u v
      using that ev(4) by (auto simp: eval_constructor_simps)
    from xy this have "R x (d_fn s ?body)" unfolding R function_value_def by blast
    with ev(1,2,3) st eval_exp_fn[of a ?body s]
    show "\<exists>d e x y R. eval_exp (a_pi a b) r d \<and> eval_exp (a_pi a b) s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp (a_fn a ?body) s y \<and> R x y" by blast
  qed
qed

lemma semantic_sigma_eta:
  assumes valid: "semantic_expression g (a_sigma a b) m m"
  shows "semantic_expression g (a_sigma a b) m (a_pair (a_fst m) a (a_snd m) b)"
proof -
  from valid obtain i where h: "\<And>r s. related_env g r s \<Longrightarrow>
    \<exists>d e x y R. eval_exp (a_sigma a b) r d \<and> eval_exp (a_sigma a b) s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp m s y \<and> R x y"
    unfolding semantic_expression_def by blast
  show ?thesis
  proof (rule semantic_expressionI[where i=i])
    fix r s assume rs: "related_env g r s"
    from h[OF rs] obtain d e x y R where ev: "eval_exp (a_sigma a b) r d" "eval_exp (a_sigma a b) s e"
      "eval_exp m r x" "eval_exp m s y" and st: "type_relation i d e R" and xy: "R x y" by blast
    from ev(1) obtain d' where dd': "d = d_sigma d' r b" by (auto simp: eval_constructor_simps)
    obtain Q S where R: "R = pair_value Q S"
      by (rule semantic_sigma_leftE[OF st[unfolded dd']]) (auto intro: that)
    from xy obtain u v f h where p: "eval_fst x u" "eval_fst y v" "eval_snd x f" "eval_snd y h"
      "Q u v" "S u v f h" unfolding R pair_value_def by blast
    from p(1,3,5,6) eval_fst_pair[of v h] eval_snd_pair[of v h]
    have "R x (d_pair v h)" unfolding R pair_value_def by blast
    with ev(1,2,3) st eval_exp_pair[OF eval_exp_fst[OF ev(4) p(2)] eval_exp_snd[OF ev(4) p(4)]]
    show "\<exists>d e x y R. eval_exp (a_sigma a b) r d \<and> eval_exp (a_sigma a b) s e \<and> type_relation i d e R \<and>
      eval_exp m r x \<and> eval_exp (a_pair (a_fst m) a (a_snd m) b) s y \<and> R x y" by blast
  qed
qed

lemma semantic_var_zero_substitution:
  assumes "semantic_substitution g h t t" "semantic_expression g (a_sub a t) m m"
  shows "semantic_expression g (a_sub a t) (a_sub (a_var 0) (a_extend t m)) m"
proof (rule semantic_expression_rewrite[OF assms(2)])
  fix r s v assume rs: "related_env g r s" and ev: "eval_exp m r v"
  from eval_sub_at[OF assms(1) rs] obtain r' where evsub: "eval_sub t r r'" by blast
  have "eval_exp (a_var 0) (extend_env r' v) v" by (simp add: eval_constructor_simps)
  then show "eval_exp (a_sub (a_var 0) (a_extend t m)) r v"
    by (rule eval_exp_sub[OF eval_sub_extend[OF evsub ev]])
qed (assumption+)

lemma semantic_var_succ_substitution:
  assumes sub: "semantic_substitution g h t t"
    and env: "semantic_context h"
    and var: "ctx_lookup x b h"
    and m: "semantic_expression g (a_sub a t) m m"
  shows "semantic_expression g (a_sub b t) (a_sub (a_var (Suc x)) (a_extend t m)) (a_sub (a_var x) t)"
proof (rule semantic_expression_rewrite[OF semantic_expression_substitution[OF sub semantic_variable[OF var env]]])
  fix r s v assume rs: "related_env g r s" and ev: "eval_exp (a_sub (a_var x) t) r v"
  from ev obtain r' where t: "eval_sub t r r'" and v: "v = r' x"
    by (auto simp: eval_constructor_simps)
  from semantic_expression_exists[OF m rs] obtain d where md: "eval_exp m r d" by blast
  from v have "eval_exp (a_var (Suc x)) (extend_env r' d) v" by (simp add: eval_constructor_simps)
  then show "eval_exp (a_sub (a_var (Suc x)) (a_extend t m)) r v"
    by (rule eval_exp_sub[OF eval_sub_extend[OF t md]])
qed (assumption+)

lemma semantic_var_weaken:
  assumes "semantic_context (b # g)" "ctx_lookup x a g"
  shows "semantic_expression (b # g) (a_sub a a_weaken) (a_sub (a_var x) a_weaken) (a_var (Suc x))"
proof -
  from assms(1) have "semantic_context g" by cases auto
  from semantic_expression_substitution[OF semantic_substitution_weaken semantic_variable[OF assms(2) this]]
  show ?thesis
    by (rule semantic_expression_rewrite) (auto simp: eval_constructor_simps drop_env_def)
qed

lemma semantic_substitution_associativity:
  assumes "semantic_substitution g h t t" "semantic_substitution h j u u" "semantic_substitution j k v v"
  shows "semantic_substitution g k (a_compose (a_compose v u) t) (a_compose v (a_compose u t))"
  using semantic_substitution_compose[OF assms(1) semantic_substitution_compose[OF assms(2,3)]]
  by (rule semantic_substitution_rewrite) (auto simp: eval_constructor_simps)

lemma semantic_substitution_extend_compose:
  assumes "semantic_substitution h k t t" "semantic_expression k (a_typ i) a a"
    "semantic_expression h (a_sub a t) m m" "semantic_substitution g h u u"
  shows "semantic_substitution g (a # k) (a_compose (a_extend t m) u)
    (a_extend (a_compose t u) (a_sub m u))"
  using semantic_substitution_compose[OF assms(4) semantic_substitution_extend[OF assms(1,3,2)]]
  by (rule semantic_substitution_rewrite) (auto simp: eval_constructor_simps)

lemma semantic_substitution_projection:
  assumes "semantic_substitution g h t t" "semantic_expression g a m m"
  shows "semantic_substitution g h (a_compose a_weaken (a_extend t m)) t"
proof (rule semantic_substitution_rewrite[OF assms(1)])
  fix r s r' assume "related_env g r s" "eval_sub t r r'"
  from semantic_expression_exists[OF assms(2) this(1)] this(2) obtain v where
    "eval_sub t r r'" "eval_exp m r v" by blast
  from eval_sub_compose[OF eval_sub_extend[OF this] eval_sub_weaken]
  show "eval_sub (a_compose a_weaken (a_extend t m)) r r'" by simp
qed (assumption)

lemma semantic_substitution_eta:
  assumes "semantic_substitution g (a # h) t t"
  shows "semantic_substitution g (a # h) t (a_extend (a_compose a_weaken t) (a_sub (a_var 0) t))"
proof (rule semantic_substitution_rewrite[OF assms])
  fix r s s' assume "related_env g r s" and ev: "eval_sub t s s'"
  from eval_sub_extend[OF eval_sub_compose[OF ev eval_sub_weaken] eval_exp_sub[OF ev eval_exp_var[of 0 s']]]
  show "eval_sub (a_extend (a_compose a_weaken t) (a_sub (a_var 0) t)) s s'"
    by (simp add: extend_drop_env)
qed (assumption)

lemma semantic_natrec_substitution:
  assumes sub: "semantic_substitution g h t t"
    and a: "semantic_expression (a_nat # h) (a_typ i) a a"
    and z: "semantic_expression h (a_sub a (a_extend a_id a_zero)) mz mz"
    and step: "semantic_expression (a # a_nat # h)
      (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ms ms"
    and m: "semantic_expression h a_nat m m"
  shows "semantic_expression g (a_sub a (a_extend t (a_sub m t))) (a_sub (a_natrec a mz ms m) t)
    (a_natrec (a_sub a (q t)) (a_sub mz t) (a_sub ms (q (q t))) (a_sub m t))"
proof -
  let ?ty = "a_sub a (a_extend t (a_sub m t))"
  let ?a = "a_sub a (q t)"
  let ?z = "a_sub mz t"
  let ?s = "a_sub ms (q (q t))"
  let ?m = "a_sub m t"
  have typing: "semantic_expression g (a_typ i) (a_sub (a_sub a (a_extend a_id m)) t)
    (a_sub (a_sub a (a_extend a_id m)) t)"
    by (rule semantic_universe_substitution[OF sub
      semantic_universe_substitution[OF semantic_instantiation[OF semantic_nat m] a]])
  from typing have target: "semantic_expression g (a_typ i) ?ty ?ty"
    by (rule semantic_expression_rewrite) (auto simp: eval_constructor_simps)
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF target])
    fix r s assume rs: "related_env g r s"
    from sub rs obtain r' s' where t: "eval_sub t r r'" "eval_sub t s s'" and rel: "related_env h r' s'"
      unfolding semantic_substitution_def by blast
    have nat_env: "related_env (a_nat # h) (extend_env r' x) (extend_env s' y)" if "nat_value x y" for x y
      by (rule related_env.related_extend[where R=nat_value and i=0,
          OF rel eval_exp_nat eval_exp_nat semantic_type.sem_nat that])
    let ?P = "\<lambda>x y. (SOME R. \<exists>d e. eval_exp a (extend_env r' x) d \<and>
      eval_exp a (extend_env s' y) e \<and> type_relation i d e R)"
    have src: "\<exists>d e. eval_exp a (extend_env r' x) d \<and> eval_exp a (extend_env s' y) e
      \<and> type_relation i d e (?P x y)" if "nat_value x y" for x y
    proof -
      from a nat_env[OF that] have "\<exists>R d e. eval_exp a (extend_env r' x) d \<and>
        eval_exp a (extend_env s' y) e \<and> type_relation i d e R"
        unfolding semantic_expression_universe by blast
      from someI_ex[OF this] show ?thesis .
    qed
    have motive: "\<exists>d e. eval_exp a (extend_env r' x) d \<and> eval_exp ?a (extend_env s y) e
      \<and> type_relation i d e (?P x y)" if "nat_value x y" for x y
      using src[OF that] eval_exp_sub[OF eval_sub_liftI[OF t(2)]] by blast
    from src[OF nat_value.nat_zero] obtain d e where d: "eval_exp a (extend_env r' d_zero) d"
      and ty: "type_relation i d e (?P d_zero d_zero)" by blast
    obtain u v where zz: "eval_exp mz r' u" "eval_exp mz s' v" "?P d_zero d_zero u v"
      by (rule semantic_related_values[OF z rel
        eval_exp_sub[OF eval_sub_extend[OF eval_sub_id eval_exp_zero] d] ty]) (auto intro: that)
    have branch: "\<exists>u' v'. eval_exp ms (extend_env (extend_env r' x) u) u' \<and>
      eval_exp ?s (extend_env (extend_env s y) v) v' \<and> ?P (d_succ x) (d_succ y) u' v'"
      if xy: "nat_value x y" and uv: "?P x y u v" for x y u v
    proof -
      from src[OF xy] obtain c c' where env: "eval_exp a (extend_env r' x) c" "eval_exp a (extend_env s' y) c'"
        and tr: "type_relation i c c' (?P x y)" by blast
      from related_env.related_extend[where R="?P x y", OF nat_env[OF xy] env tr uv] have ctx:
        "related_env (a # a_nat # h) (extend_env (extend_env r' x) u) (extend_env (extend_env s' y) v)" .
      from src[OF nat_value.nat_succ[OF xy]] obtain f f' where f: "eval_exp a (extend_env r' (d_succ x)) f"
        and ff': "type_relation i f f' (?P (d_succ x) (d_succ y))" by blast
      have step_eval: "eval_exp (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))))
        (extend_env (extend_env r' x) u) f" using f by (auto simp: eval_constructor_simps)
      obtain u' v' where "eval_exp ms (extend_env (extend_env r' x) u) u'"
        "eval_exp ms (extend_env (extend_env s' y) v) v'" "?P (d_succ x) (d_succ y) u' v'"
        by (rule semantic_related_values[OF step ctx step_eval ff']) (auto intro: that)
      from this(1,3) eval_exp_sub[OF eval_sub_liftI[OF eval_sub_liftI[OF t(2)]] this(2)]
      show ?thesis by blast
    qed
    obtain x y where mm: "eval_exp m r' x" "eval_exp m s' y" "nat_value x y"
      by (rule semantic_related_values[OF m rel eval_exp_nat
        semantic_type.sem_nat[where lower="universe_chain 0" and level=0]]) (auto intro: that)
    from semantic_natrec[where P="?P", OF mm(3) motive zz(1) eval_exp_sub[OF t(2) zz(2)] zz(3) branch]
    obtain u' v' where rec: "eval_natrec a mz ms x r' u'" "eval_natrec ?a ?z ?s y s v'" "?P x y u' v'"
      by blast
    from src[OF mm(3)] obtain c c' where cc: "eval_exp a (extend_env r' x) c" "type_relation i c c' (?P x y)"
      by blast
    from eval_exp_sub[OF eval_sub_extend[OF t(1) eval_exp_sub[OF t(1) mm(1)]] cc(1)] cc(2)
      eval_exp_sub[OF t(1) eval_exp_natrec[OF mm(1) rec(1)]]
      eval_exp_natrec[OF eval_exp_sub[OF t(2) mm(2)] rec(2)] rec(3)
    show "\<exists>d e x y R j. eval_exp ?ty r d \<and> type_relation j d e R \<and>
      eval_exp (a_sub (a_natrec a mz ms m) t) r x \<and> eval_exp (a_natrec ?a ?z ?s ?m) s y \<and> R x y" by blast
  qed
qed

lemma semantic_eqrec_substitution:
  assumes sub: "semantic_substitution g h t t"
    and a: "semantic_expression h (a_typ i) a a"
    and x: "semantic_expression h a x x" and y: "semantic_expression h a y y"
    and b: "semantic_expression (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b b"
    and br: "semantic_expression (a # h)
      (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0)))) br br"
    and p: "semantic_expression h (a_eq a x y) p p"
  shows "semantic_expression g (a_sub b (a_extend (a_extend (a_extend t (a_sub x t)) (a_sub y t)) (a_sub p t)))
    (a_sub (a_eqrec a b br x y p) t)
    (a_eqrec (a_sub a t) (a_sub b (q (q (q t)))) (a_sub br (q t)) (a_sub x t) (a_sub y t) (a_sub p t))"
proof -
  let ?ty = "a_sub b (a_extend (a_extend (a_extend t (a_sub x t)) (a_sub y t)) (a_sub p t))"
  let ?b = "a_sub b (q (q (q t)))"
  let ?br = "a_sub br (q t)"
  from semantic_expression_type[OF semantic_eqrec_expression[OF a x y b br p]]
  obtain k where "semantic_expression h (a_typ k) (a_sub b (a_extend (a_extend (a_extend a_id x) y) p))
    (a_sub b (a_extend (a_extend (a_extend a_id x) y) p))" by blast
  note source = semantic_universe_substitution[OF sub this]
  have commute: "eval_exp ?ty r c"
    if "eval_exp (a_sub (a_sub b (a_extend (a_extend (a_extend a_id x) y) p)) t) r c" for r c
  proof -
    from that obtain r' u v w where ev: "eval_sub t r r'" "eval_exp x r' u" "eval_exp y r' v"
      "eval_exp p r' w" "eval_exp b (eqrec_env r' u v w) c"
      by (auto simp: eval_constructor_simps)
    from eval_sub_extend[OF eval_sub_extend[OF eval_sub_extend[OF ev(1) eval_exp_sub[OF ev(1) ev(2)]]
        eval_exp_sub[OF ev(1) ev(3)]] eval_exp_sub[OF ev(1) ev(4)]]
    show ?thesis using ev(5) by (rule eval_exp_sub)
  qed
  from source have target: "semantic_expression g (a_typ k) ?ty ?ty"
    by (rule semantic_expression_rewrite) (auto intro: commute)
  show ?thesis
  proof (rule semantic_expression_from_left_type[OF target])
    fix r s assume rs: "related_env g r s"
    from sub rs obtain r' s' where t: "eval_sub t r r'" "eval_sub t s s'" and env: "related_env h r' s'"
      unfolding semantic_substitution_def by blast
    obtain d e R u u' v v' w w' where
      de: "eval_exp a r' d" "eval_exp a s' e" and st: "type_relation i d e R"
      and uv: "eval_exp x r' u" "eval_exp x s' u'" "R u u'" "eval_exp y r' v" "eval_exp y s' v'" "R v v'"
      and ww: "eval_exp p r' w" "eval_exp p s' w'" "equality_value R u v w w'"
      by (rule semantic_eqrec_inputsE[OF a x y p env]) (auto intro: that)
    let ?P = "\<lambda>x x' y y' p qv. (SOME T. \<exists>c c'. eval_exp b (eqrec_env r' x y p) c \<and>
      eval_exp b (eqrec_env s' x' y' qv) c' \<and> type_relation j c c' T)"
    have original: "\<exists>c c'. eval_exp b (eqrec_env r' x y p) c \<and> eval_exp b (eqrec_env s' x' y' qv) c' \<and>
      type_relation j c c' (?P x x' y y' p qv)"
      if xy: "R x x'" "R y y'" and pq: "equality_value R x y p qv" for x x' y y' p qv
    proof -
      from b related_eqrec_env[OF env de st xy pq] have
        "\<exists>T c c'. eval_exp b (eqrec_env r' x y p) c \<and> eval_exp b (eqrec_env s' x' y' qv) c' \<and> type_relation j c c' T"
        unfolding semantic_expression_universe by blast
      from someI_ex[OF this] show ?thesis .
    qed
    have motive: "\<exists>c c'. eval_exp b (eqrec_env r' x y p) c \<and> eval_exp ?b (eqrec_env s x' y' qv) c' \<and>
      type_relation j c c' (?P x x' y y' p qv)"
      if "R x x'" "R y y'" "equality_value R x y p qv" for x x' y y' p qv
      using original[OF that]
        eval_exp_sub[OF eval_sub_liftI[OF eval_sub_liftI[OF eval_sub_liftI[OF t(2)]]]]
      by blast
    have branch: "\<exists>l k. eval_exp br (extend_env r' x) l \<and> eval_exp ?br (extend_env s y) k \<and>
      ?P x y x y (d_refl x) (d_refl y) l k" if xy: "R x y" for x y
    proof -
      from partial_equiv_refl[OF type_relation_per[OF st] xy] have xx: "R x x" by blast
      from original[OF xy xy equality_value.eq_reflexive[where R=R, OF xx xx xy]]
      obtain c c' where cc: "eval_exp b (eqrec_env r' x x (d_refl x)) c"
        "type_relation j c c' (?P x y x y (d_refl x) (d_refl y))" by blast
      have ev: "eval_exp (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0))))
          (extend_env r' x) c"
        using cc(1) by (simp add: eval_constructor_simps)
      have ctx: "related_env (a # h) (extend_env r' x) (extend_env s' y)"
        by (rule related_env.related_extend[OF env de st xy])
      obtain l k where "eval_exp br (extend_env r' x) l" "eval_exp br (extend_env s' y) k"
        "?P x y x y (d_refl x) (d_refl y) l k"
        by (rule semantic_related_values[OF br ctx ev cc(2)]) (auto intro: that)
      from this(1,3) eval_exp_sub[OF eval_sub_liftI[OF t(2)] this(2)] show ?thesis by blast
    qed
    from semantic_eqrec[where P="?P", OF st uv(3,6) ww(3) motive branch] obtain l k where rec:
      "eval_eqrec d b br u v w r' l" "eval_eqrec e ?b ?br u' v' w' s k"
      "?P u u' v v' w w' l k" by blast
    from original[OF uv(3,6) ww(3)] obtain c c' where cc: "eval_exp b (eqrec_env r' u v w) c"
      "type_relation j c c' (?P u u' v v' w w')" by blast
    have new: "eval_exp ?ty r c"
      by (rule eval_exp_sub[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_extend
          [OF t(1) eval_exp_sub[OF t(1) uv(1)]] eval_exp_sub[OF t(1) uv(4)]] eval_exp_sub[OF t(1) ww(1)]] cc(1)])
    from new cc(2) eval_exp_sub[OF t(1) eval_exp_eqrec[OF de(1) uv(1,4) ww(1) rec(1)]]
      eval_exp_eqrec[OF eval_exp_sub[OF t(2) de(2)] eval_exp_sub[OF t(2) uv(2)]
        eval_exp_sub[OF t(2) uv(5)] eval_exp_sub[OF t(2) ww(2)] rec(2)] rec(3)
    show "\<exists>d e v1 v2 R j. eval_exp ?ty r d \<and> type_relation j d e R \<and>
      eval_exp (a_sub (a_eqrec a b br x y p) t) r v1 \<and>
      eval_exp (a_eqrec (a_sub a t) ?b ?br (a_sub x t) (a_sub y t) (a_sub p t)) s v2 \<and> R v1 v2" by blast
  qed
qed

lemma declarative_semantics:
  "(wf_ctx g \<longrightarrow> semantic_context g) \<and>
    (wf_ctx_sub g h \<longrightarrow> (\<forall>r s. related_env g r s \<longrightarrow> related_env h r s)) \<and>
    (wf_exp g a m \<longrightarrow> semantic_expression g a m m) \<and>
    (wf_sub g h t \<longrightarrow> semantic_context g \<and> semantic_context h \<and> semantic_substitution g h t t) \<and>
    (wf_exp_eq g a m n \<longrightarrow> semantic_expression g a m n) \<and>
    (wf_sub_eq g h t u \<longrightarrow> semantic_substitution g h t u) \<and>
    (wf_subtyp g a b \<longrightarrow> semantic_subtyping g a b)"
proof (induction rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
  case wf_ctx_empty
  show ?case by (rule semantic_context.semantic_empty)
next
  case wf_ctx_extend
  show ?case by (rule semantic_context.semantic_extend[OF wf_ctx_extend.IH])
next
  case wf_ctx_sub_empty
  then show ?case by simp
next
  case wf_ctx_sub_extend
  then show ?case by (blast intro: related_env_subtype)
next
  case wf_typ
  show ?case by (rule semantic_universe)
next
  case wf_nat
  show ?case by (rule semantic_nat)
next
  case wf_zero
  show ?case by (rule semantic_zero)
next
  case wf_succ
  show ?case by (rule semantic_succ[OF wf_succ.IH])
next
  case wf_natrec
  show ?case by (rule semantic_natrec_expression[OF wf_natrec.IH])
next
  case wf_pi
  show ?case by (rule semantic_pi[OF wf_pi.IH])
next
  case wf_fn
  show ?case by (rule semantic_fn[OF wf_fn.IH])
next
  case wf_app
  show ?case by (rule semantic_app[OF wf_app.IH])
next
  case wf_sigma
  show ?case by (rule semantic_sigma[OF wf_sigma.IH])
next
  case wf_pair
  show ?case by (rule semantic_pair[OF wf_pair.IH])
next
  case wf_fst
  then show ?case by (meson semantic_fst)
next
  case wf_snd
  show ?case by (rule semantic_snd[OF wf_snd.IH])
next
  case wf_vlookup
  then show ?case by (meson semantic_variable)
next
  case wf_eq
  show ?case by (rule semantic_eq[OF wf_eq.IH])
next
  case wf_refl
  show ?case by (rule semantic_refl[OF wf_refl.IH])
next
  case wf_eqrec
  show ?case by (rule semantic_eqrec_expression[OF wf_eqrec.IH])
next
  case wf_exp_sub
  then show ?case by (meson semantic_expression_substitution)
next
  case wf_exp_subtyp
  then show ?case by (meson semantic_expression_subtype)
next
  case wf_sub_id
  then show ?case by (simp add: semantic_substitution_id)
next
  case wf_sub_weaken
  then show ?case by (auto intro: semantic_substitution_weaken elim: semantic_context.cases)
next
  case wf_sub_compose
  then show ?case by (meson semantic_substitution_compose)
next
  case wf_sub_extend
  then show ?case by (meson semantic_substitution_extend semantic_context.semantic_extend)
next
  case wf_sub_subtyp
  then show ?case unfolding semantic_substitution_def by blast
next
  case (wf_exp_eq_typ_sub g h t i)
  from wf_exp_eq_typ_sub.IH have ex: "\<And>r s. related_env g r s \<Longrightarrow> \<exists>r'. eval_sub t r r'"
    by (meson eval_sub_at)
  show ?case
    by (rule semantic_expression_rewrite[OF semantic_universe])
      (auto simp: eval_constructor_simps dest!: ex)
next
  case (wf_exp_eq_nat_sub g h t)
  from wf_exp_eq_nat_sub.IH have ex: "\<And>r s. related_env g r s \<Longrightarrow> \<exists>r'. eval_sub t r r'"
    by (meson eval_sub_at)
  show ?case
    by (rule semantic_expression_rewrite[OF semantic_nat])
      (auto simp: eval_constructor_simps dest!: ex)
next
  case (wf_exp_eq_zero_sub g h t)
  from wf_exp_eq_zero_sub.IH have ex: "\<And>r s. related_env g r s \<Longrightarrow> \<exists>r'. eval_sub t r r'"
    by (meson eval_sub_at)
  show ?case
    by (rule semantic_expression_rewrite[OF semantic_zero])
      (auto simp: eval_constructor_simps dest!: ex)
next
  case (wf_exp_eq_succ_sub g h t m)
  from semantic_expression_substitution[OF wf_exp_eq_succ_sub.IH(1)[THEN conjunct2, THEN conjunct2]
      semantic_succ[OF wf_exp_eq_succ_sub.IH(2)]]
  show ?case
  proof (rule semantic_expression_rewrite)
    fix r s y assume "related_env g r s" and ev: "eval_exp (a_sub (a_succ m) t) s y"
    from ev obtain r' x where t: "eval_sub t s r'" and m: "eval_exp m r' x" and y: "y = d_succ x"
      by (auto simp: eval_constructor_simps)
    from eval_exp_succ[OF eval_exp_sub[OF t m]] y show "eval_exp (a_succ (a_sub m t)) s y" by simp
  qed (assumption | simp add: eval_constructor_simps)+
next
  case wf_exp_eq_succ_cong
  show ?case by (rule semantic_succ[OF wf_exp_eq_succ_cong.IH])
next
  case wf_exp_eq_natrec_cong
  then show ?case by (meson semantic_natrec_expression)
next
  case wf_exp_eq_natrec_sub
  show ?case by (rule semantic_natrec_substitution[OF _ wf_exp_eq_natrec_sub.IH(2,3,4,5)])
    (use wf_exp_eq_natrec_sub.IH(1) in blast)
next
  case wf_exp_eq_nat_beta_zero
  from semantic_natrec_expression[OF wf_exp_eq_nat_beta_zero.IH semantic_zero] show ?case
    by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_nat_beta_succ
  from semantic_natrec_expression[OF wf_exp_eq_nat_beta_succ.IH(1,2,3)
    semantic_succ[OF wf_exp_eq_nat_beta_succ.IH(4)]] show ?case
    by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_pi_sub
  then show ?case by (meson semantic_binder_substitution(1))
next
  case wf_exp_eq_pi_cong
  then show ?case by (meson semantic_pi)
next
  case wf_exp_eq_fn_cong
  then show ?case by (meson semantic_fn)
next
  case wf_exp_eq_fn_sub
  then show ?case by (meson semantic_fn_substitution)
next
  case wf_exp_eq_app_cong
  show ?case by (rule semantic_app[OF wf_exp_eq_app_cong.IH])
next
  case wf_exp_eq_app_sub
  note sub = wf_exp_eq_app_sub.IH(1)[THEN conjunct2, THEN conjunct2]
  from semantic_expression_substitution[OF sub semantic_app[OF wf_exp_eq_app_sub.IH(2,3,4,5)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_pi_beta
  from semantic_app[OF wf_exp_eq_pi_beta.IH(1,2) semantic_fn[OF wf_exp_eq_pi_beta.IH(1,3)]
      wf_exp_eq_pi_beta.IH(4)]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_pi_beta)
next
  case wf_exp_eq_pi_eta
  then show ?case by (meson semantic_pi_eta)
next
  case wf_exp_eq_sigma_sub
  then show ?case by (meson semantic_binder_substitution(2))
next
  case wf_exp_eq_sigma_cong
  then show ?case by (meson semantic_sigma)
next
  case wf_exp_eq_pair_cong
  from semantic_expression_refl[OF wf_exp_eq_pair_cong.IH(3)] wf_exp_eq_pair_cong.IH(1,4,5)
  show ?case by (meson semantic_pair)
next
  case wf_exp_eq_pair_sub
  note sub = wf_exp_eq_pair_sub.IH(1)[THEN conjunct2, THEN conjunct2]
  from semantic_expression_substitution[OF sub semantic_pair[OF wf_exp_eq_pair_sub.IH(2,3,4,5)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_fst_cong
  then show ?case by (meson semantic_fst)
next
  case wf_exp_eq_fst_sub
  note sub = wf_exp_eq_fst_sub.IH(1)[THEN conjunct2, THEN conjunct2]
  from semantic_expression_substitution[OF sub semantic_fst[OF wf_exp_eq_fst_sub.IH(2,4)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_snd_cong
  show ?case by (rule semantic_snd[OF wf_exp_eq_snd_cong.IH])
next
  case wf_exp_eq_snd_sub
  note sub = wf_exp_eq_snd_sub.IH(1)[THEN conjunct2, THEN conjunct2]
  from semantic_expression_substitution[OF sub semantic_snd[OF wf_exp_eq_snd_sub.IH(2,3,4)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_fst_beta
  from semantic_fst[OF wf_exp_eq_fst_beta.IH(1) semantic_pair[OF wf_exp_eq_fst_beta.IH]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_sigma_beta_fst)
next
  case (wf_exp_eq_snd_beta g i a b m n)
  show ?case
  proof (rule semantic_expression_rewrite[OF wf_exp_eq_snd_beta.IH(4)])
    fix r s x assume rs: "related_env g r s" and ev: "eval_exp n r x"
    from semantic_expression_exists[OF wf_exp_eq_snd_beta.IH(3) rs] ev
    show "eval_exp (a_snd (a_pair m a n b)) r x" by (simp add: eval_sigma_beta_snd)
  qed (assumption+)
next
  case wf_exp_eq_sigma_eta
  then show ?case by (meson semantic_sigma_eta)
next
  case wf_exp_eq_eq_sub
  note sub = wf_exp_eq_eq_sub.IH(1)[THEN conjunct2, THEN conjunct2]
  from semantic_universe_substitution[OF sub semantic_eq[OF wf_exp_eq_eq_sub.IH(2,3,4)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_refl_sub
  note sub = wf_exp_eq_refl_sub.IH(1)[THEN conjunct2, THEN conjunct2]
  from semantic_expression_substitution[OF sub semantic_refl[OF wf_exp_eq_refl_sub.IH(2,3)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_eqrec_sub
  then show ?case by (meson semantic_eqrec_substitution)
next
  case wf_exp_eq_eq_cong
  show ?case by (rule semantic_eq[OF wf_exp_eq_eq_cong.IH])
next
  case wf_exp_eq_refl_cong
  from semantic_expression_refl[OF wf_exp_eq_refl_cong.IH(1)] wf_exp_eq_refl_cong.IH(2)
  show ?case by (meson semantic_refl)
next
  case wf_exp_eq_eqrec_cong
  then show ?case by (meson semantic_eqrec_expression)
next
  case wf_exp_eq_eqrec_beta
  from semantic_eqrec_expression[OF wf_exp_eq_eqrec_beta.IH(1,2,2,3,4)
    semantic_refl[OF wf_exp_eq_eqrec_beta.IH(1,2)]]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_var
  then show ?case by (meson semantic_variable)
next
  case wf_exp_eq_var_0_sub
  then show ?case by (meson semantic_var_zero_substitution)
next
  case wf_exp_eq_var_S_sub
  then show ?case by (meson semantic_var_succ_substitution)
next
  case wf_exp_eq_var_weaken
  then show ?case by (meson semantic_var_weaken)
next
  case wf_exp_eq_sub_cong
  then show ?case by (meson semantic_expression_substitution)
next
  case wf_exp_eq_sub_id
  show ?case by (rule semantic_expression_rewrite[OF wf_exp_eq_sub_id.IH]; simp add: eval_constructor_simps)
next
  case wf_exp_eq_sub_compose
  note subs = wf_exp_eq_sub_compose.IH(1,2)[THEN conjunct2, THEN conjunct2]
  from semantic_expression_substitution[OF semantic_substitution_compose[OF subs] wf_exp_eq_sub_compose.IH(3)]
  show ?case by (rule semantic_expression_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_exp_eq_subtyp
  then show ?case by (meson semantic_expression_subtype)
next
  case wf_exp_eq_sym
  show ?case by (rule semantic_expression_sym[OF wf_exp_eq_sym.IH])
next
  case wf_exp_eq_trans
  show ?case by (rule semantic_expression_trans[OF wf_exp_eq_trans.IH])
next
  case wf_sub_eq_id
  show ?case by (rule semantic_substitution_id)
next
  case wf_sub_eq_weaken
  show ?case by (rule semantic_substitution_weaken)
next
  case wf_sub_eq_compose_cong
  show ?case by (rule semantic_substitution_compose[OF wf_sub_eq_compose_cong.IH])
next
  case wf_sub_eq_extend_cong
  then show ?case by (meson semantic_substitution_extend)
next
  case wf_sub_eq_id_compose_right
  from wf_sub_eq_id_compose_right.IH[THEN conjunct2, THEN conjunct2]
  show ?case by (rule semantic_substitution_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_sub_eq_id_compose_left
  from wf_sub_eq_id_compose_left.IH[THEN conjunct2, THEN conjunct2]
  show ?case by (rule semantic_substitution_rewrite; auto simp: eval_constructor_simps; blast)
next
  case wf_sub_eq_compose_assoc
  then show ?case by (meson semantic_substitution_associativity)
next
  case wf_sub_eq_extend_compose
  then show ?case by (meson semantic_substitution_extend_compose)
next
  case wf_sub_eq_p_extend
  then show ?case by (meson semantic_substitution_projection)
next
  case wf_sub_eq_extend
  then show ?case by (meson semantic_substitution_eta)
next
  case wf_sub_eq_sym
  show ?case by (rule semantic_substitution_sym[OF wf_sub_eq_sym.IH])
next
  case wf_sub_eq_trans
  show ?case by (rule semantic_substitution_trans[OF wf_sub_eq_trans.IH])
next
  case wf_sub_eq_subtyp
  then show ?case unfolding semantic_substitution_def by blast
next
  case wf_subtyp_refl
  then show ?case by (meson semantic_subtyping_refl)
next
  case wf_subtyp_trans
  show ?case by (rule semantic_subtyping_trans[OF wf_subtyp_trans.IH])
next
  case wf_subtyp_univ
  then show ?case by (meson less_imp_le semantic_subtyping_univ)
next
  case wf_subtyp_pi
  then show ?case by (meson semantic_dependent_subtyping)
next
  case wf_subtyp_sigma
  then show ?case by (meson semantic_dependent_subtyping)
qed

lemmas declarative_context_semantics =
  declarative_semantics[THEN conjunct1, rule_format]

lemmas declarative_exp_semantics =
  declarative_semantics[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

lemmas declarative_exp_eq_semantics =
  declarative_semantics[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

lemma declarative_term_normalizes:
  assumes "wf_exp g a m"
  shows "\<exists>n. nbe g m a n"
proof -
  from wf_contexts[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF assms]
  have ctx: "semantic_context g" by (rule declarative_context_semantics)
  from semantic_expression_total[OF ctx declarative_exp_semantics[OF assms]]
  show ?thesis by blast
qed

lemma declarative_equal_terms_normalize:
  assumes "wf_exp_eq g a m n"
  shows "\<exists>v. nbe g m a v \<and> nbe g n a v"
proof -
  from wf_contexts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF assms]
  have ctx: "semantic_context g" by (rule declarative_context_semantics)
  show ?thesis by (rule semantic_expression_total[OF ctx declarative_exp_eq_semantics[OF assms]])
qed

lemma declarative_equal_types_same_normal_form:
  assumes "wf_exp_eq g (a_typ i) a b" "nbe_ty g a x" "nbe_ty g b y"
  shows "x = y"
proof -
  from declarative_equal_terms_normalize[OF assms(1)] obtain v where
    ev: "nbe g a (a_typ i) v" "nbe g b (a_typ i) v" by blast
  note ty = nbe_ty_as_nbe[THEN iffD2, OF ev(1)] nbe_ty_as_nbe[THEN iffD2, OF ev(2)]
  from nbe_ty_unique[OF assms(2) ty(1)] nbe_ty_unique[OF assms(3) ty(2)]
  show ?thesis by simp
qed


definition valid_type_code where
  "valid_type_code i a \<longleftrightarrow> (\<exists>R. type_relation i a a R)"

inductive type_child :: "nat \<Rightarrow> domain \<Rightarrow> domain \<Rightarrow> bool" for i where
  pi_domain: "valid_type_code i (d_pi a r b) \<Longrightarrow> type_child i a (d_pi a r b)"
| pi_codomain: "valid_type_code i (d_pi a r b) \<Longrightarrow> type_relation i a a R \<Longrightarrow>
    R x x \<Longrightarrow> eval_exp b (extend_env r x) d \<Longrightarrow> type_child i d (d_pi a r b)"
| sigma_domain: "valid_type_code i (d_sigma a r b) \<Longrightarrow> type_child i a (d_sigma a r b)"
| sigma_codomain: "valid_type_code i (d_sigma a r b) \<Longrightarrow> type_relation i a a R \<Longrightarrow>
    R x x \<Longrightarrow> eval_exp b (extend_env r x) d \<Longrightarrow> type_child i d (d_sigma a r b)"
| eq_domain: "valid_type_code i (d_eq a x y) \<Longrightarrow> type_child i a (d_eq a x y)"

inductive_simps type_child_simps:
  "type_child i d (d_univ j)"
  "type_child i d d_nat"
  "type_child i d (d_pi a r b)"
  "type_child i d (d_sigma a r b)"
  "type_child i d (d_eq a x y)"
  "type_child i d (d_neut a m)"

lemma semantic_type_children_accessible:
  assumes "type_relation i a b R"
  shows "Wellfounded.accp (type_child i) a"
  using assms
proof (induction rule: semantic_type.induct)
  case sem_universe
  show ?case by (rule accpI) (simp add: type_child_simps)
next
  case sem_nat
  show ?case by (rule accpI) (simp add: type_child_simps)
next
  case (sem_pi a a' R b r b' r' S)
  show ?case
  proof (rule accpI)
    fix c assume "type_child i c (d_pi a r b)"
    then consider "c = a" | U x where "type_relation i a a U" "U x x" "eval_exp b (extend_env r x) c"
      by (auto simp: type_child_simps)
    then show "Wellfounded.accp (type_child i) c"
    proof cases
      case 1
      with sem_pi.IH(1) show ?thesis by simp
    next
      case (2 U x)
      from 2(2) type_relation_unique[OF sem_pi.hyps(1) 2(1)] have "R x x" by simp
      from sem_pi.IH(2)[OF this] obtain c' where
        "eval_exp b (extend_env r x) c'" "Wellfounded.accp (type_child i) c'" by blast
      with eval_unique(1)[OF 2(3) this(1)] show ?thesis by simp
    qed
  qed
next
  case (sem_sigma a a' R b r b' r' S)
  show ?case
  proof (rule accpI)
    fix c assume "type_child i c (d_sigma a r b)"
    then consider "c = a" | U x where "type_relation i a a U" "U x x" "eval_exp b (extend_env r x) c"
      by (auto simp: type_child_simps)
    then show "Wellfounded.accp (type_child i) c"
    proof cases
      case 1
      with sem_sigma.IH(1) show ?thesis by simp
    next
      case (2 U x)
      from 2(2) type_relation_unique[OF sem_sigma.hyps(1) 2(1)] have "R x x" by simp
      from sem_sigma.IH(2)[OF this] obtain c' where
        "eval_exp b (extend_env r x) c'" "Wellfounded.accp (type_child i) c'" by blast
      with eval_unique(1)[OF 2(3) this(1)] show ?thesis by simp
    qed
  qed
next
  case sem_eq
  show ?case by (rule accpI) (auto simp: type_child_simps intro: sem_eq.IH)
next
  case sem_neutral
  show ?case by (rule accpI) (simp add: type_child_simps)
qed

lemma type_child_accessible:
  "Wellfounded.accp (type_child i) a"
proof (cases "valid_type_code i a")
  case True
  then show ?thesis unfolding valid_type_code_def by (blast intro: semantic_type_children_accessible)
next
  case False
  show ?thesis
  proof (rule accpI)
    fix c assume "type_child i c a"
    then have "valid_type_code i a" by (cases rule: type_child.cases) auto
    with False show "Wellfounded.accp (type_child i) c" by contradiction
  qed
qed

definition type_dependency where
  "type_dependency u v \<longleftrightarrow> fst u < fst v \<or>
     (fst u = fst v \<and> type_child (fst v) (snd u) (snd v))"

lemma type_dependency_well_founded: "wfP type_dependency"
proof (rule wfp_iff_accp[THEN iffD2], rule allI)
  fix p :: "nat \<times> domain"
  have "Wellfounded.accp type_dependency (i,a)" for i a
  proof (induction i arbitrary: a rule: less_induct)
    case (less i)
    from type_child_accessible[of i a] show ?case
    proof (induction rule: Wellfounded.accp.induct)
      case (accI a)
      show ?case
      proof (rule accpI)
        fix q assume lt: "type_dependency q (i,a)"
        obtain j b where q: "q = (j,b)" by (cases q) auto
        from lt q have "j < i \<or> j = i \<and> type_child i b a" by (simp add: type_dependency_def)
        with less.IH[of j b] accI.IH[of b] q show "Wellfounded.accp type_dependency q" by blast
      qed
    qed
  qed
  then show "Wellfounded.accp type_dependency p" by (cases p) auto
qed

inductive context_weakening :: "exp list \<Rightarrow> exp list \<Rightarrow> sub \<Rightarrow> bool" where
  weakening_id: "wf_ctx g \<Longrightarrow> context_weakening g g a_id"
| weakening_step: "wf_ctx (b # g) \<Longrightarrow> context_weakening g (b # g) a_weaken"
| weakening_compose: "context_weakening g h s \<Longrightarrow> context_weakening h k t
    \<Longrightarrow> context_weakening g k (a_compose s t)"

lemma context_weakening_sub:
  "context_weakening g h s \<Longrightarrow> wf_sub h g s"
  by (induction rule: context_weakening.induct) (auto intro: wf_sub_id wf_sub_weaken wf_sub_compose)

lemma context_weakening_length:
  "context_weakening g h s \<Longrightarrow> length g \<le> length h"
  by (induction rule: context_weakening.induct) auto

lemma wf_exp_eq_cumulative:
  assumes "wf_ctx g" "wf_exp_eq g (a_typ i) a b" "i \<le> j"
  shows "wf_exp_eq g (a_typ j) a b"
  using assms by (cases "i = j") (auto simp: le_less intro: wf_exp_eq_subtyp wf_subtyp_univ wf_typ)

lemma context_weakening_var:
  assumes "context_weakening g h s" "ctx_lookup n a g"
  shows "\<exists>b i. ctx_lookup (length h - length g + n) b h \<and>
    wf_exp h (a_typ i) b \<and> wf_exp_eq h (a_typ i) (a_sub a s) b \<and>
    wf_exp_eq h (a_sub a s) (a_sub (a_var n) s) (a_var (length h - length g + n))"
  using assms
proof (induction arbitrary: n a rule: context_weakening.induct)
  case (weakening_id g)
  from ctx_lookup_wellformed[OF weakening_id.prems weakening_id.hyps] obtain i where a: "wf_exp g (a_typ i) a"
    by blast
  have var: "wf_exp g a (a_var n)" by (rule wf_vlookup[OF weakening_id.hyps weakening_id.prems])
  have aa: "wf_exp g (a_typ i) (a_sub a a_id)"
    by (rule wf_exp_sub_universe[OF weakening_id.hyps wf_sub_id[OF weakening_id.hyps] a])
  from convert_wf_exp_eq[OF wf_exp_eq_sub_id[OF var] aa wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a]]]
    weakening_id.prems a wf_exp_eq_sub_id[OF a]
  show ?case by auto
next
  case (weakening_step b g)
  have w: "wf_sub (b # g) g a_weaken" by (rule wf_sub_weaken[OF weakening_step.hyps])
  from ctx_lookup_wellformed[OF weakening_step.prems] wf_sub_contexts w
  obtain i where a: "wf_exp g (a_typ i) a" by blast
  have aa: "wf_exp (b # g) (a_typ i) (a_sub a a_weaken)"
    by (rule wf_exp_sub_universe[OF weakening_step.hyps w a])
  from ctx_lookup.there[OF weakening_step.prems] aa wf_exp_eq_refl[OF aa]
    wf_exp_eq_var_weaken[OF weakening_step.hyps weakening_step.prems]
  show ?case by auto
next
  case (weakening_compose g h s k t)
  let ?n = "length h - length g + n"
  let ?m = "length k - length h + ?n"
  from weakening_compose.IH(1)[OF weakening_compose.prems] obtain b i where
    b: "ctx_lookup ?n b h" "wf_exp h (a_typ i) b"
    and eq1: "wf_exp_eq h (a_typ i) (a_sub a s) b"
    and e1: "wf_exp_eq h (a_sub a s) (a_sub (a_var n) s) (a_var ?n)" by blast
  from weakening_compose.IH(2)[OF b(1)] obtain c j where
    c: "ctx_lookup ?m c k" "wf_exp k (a_typ j) c"
    and eq2: "wf_exp_eq k (a_typ j) (a_sub b t) c"
    and e2: "wf_exp_eq k (a_sub b t) (a_sub (a_var ?n) t) (a_var ?m)" by blast
  from context_weakening_sub[OF weakening_compose.hyps(1)] context_weakening_sub[OF weakening_compose.hyps(2)]
  have sub: "wf_sub h g s" "wf_sub k h t" by blast+
  from wf_sub_contexts sub have ctx: "wf_ctx g" "wf_ctx h" "wf_ctx k" by blast+
  from ctx_lookup_wellformed[OF weakening_compose.prems ctx(1)] obtain l where a: "wf_exp g (a_typ l) a"
    by blast
  let ?a = "a_sub a (a_compose s t)"
  let ?aa = "a_sub (a_sub a s) t"
  have wf: "wf_exp k (a_typ l) ?a" "wf_exp k (a_typ l) ?aa"
    by (meson wf_exp_sub_universe wf_sub_compose sub ctx a)+
  from wf_exp_eq_compose_universe[OF sub(2) sub(1) a] have aa: "wf_exp_eq k (a_typ l) ?a ?aa" .
  from wf_exp_eq_sub_universe[OF sub(2) wf_sub_eq_refl[OF sub(2)] eq1] have ab: "wf_exp_eq k (a_typ i) ?aa (a_sub b t)" .
  have iii: "l \<le> max l (max i j)" "i \<le> max l (max i j)" "j \<le> max l (max i j)" by simp_all
  from wf_exp_eq_cumulative[OF ctx(3) aa iii(1)] wf_exp_eq_cumulative[OF ctx(3) ab iii(2)]
    wf_exp_eq_cumulative[OF ctx(3) eq2 iii(3)] have ac: "wf_exp_eq k (a_typ (max l (max i j))) ?a c"
    by (meson wf_exp_eq_trans)
  have ba: "wf_exp_eq k (a_typ (max l i)) (a_sub b t) ?a"
    using wf_exp_eq_cumulative[OF ctx(3) aa, of "max l i"] wf_exp_eq_cumulative[OF ctx(3) ab, of "max l i"]
    by (meson max.cobounded1 max.cobounded2 wf_exp_eq_sym wf_exp_eq_trans)
  from wf_exp_cumulative[OF ctx(3) wf(1) max.cobounded1]
  have ca: "wf_exp k (a_typ (max l i)) ?a" .
  from wf_exp_eq_sub_cong[OF e1 wf_sub_eq_refl[OF sub(2)]]
  have e: "wf_exp_eq k ?aa (a_sub (a_sub (a_var n) s) t) (a_sub (a_var ?n) t)" .
  from wf_exp_eq_sub_compose[OF sub(2) sub(1) wf_vlookup[OF ctx(1) weakening_compose.prems]]
    convert_wf_exp_eq[OF e wf(1) wf_exp_eq_sym[OF aa]] convert_wf_exp_eq[OF e2 ca ba]
  have term_eq: "wf_exp_eq k ?a (a_sub (a_var n) (a_compose s t)) (a_var ?m)"
    by (meson wf_exp_eq_trans)
  from context_weakening_length[OF weakening_compose.hyps(1)]
    context_weakening_length[OF weakening_compose.hyps(2)]
  have "?m = length k - length g + n" by simp
  from c ac term_eq wf_exp_cumulative[OF ctx(3) c(2) iii(3)] this show ?case by metis
qed

definition represents where
  "represents read quote g a m \<longleftrightarrow> wf_exp g a m \<and>
    (\<forall>h s n. context_weakening g h s \<longrightarrow> read (length h) n \<longrightarrow>
      wf_exp h (a_sub a s) (quote n) \<and> wf_exp_eq h (a_sub a s) (a_sub m s) (quote n))"

abbreviation neutral_represents where
  "neutral_represents g a m u \<equiv> represents (\<lambda>k. read_ne k u) ne_to_exp g a m"

abbreviation value_represents where
  "value_represents g a m d u \<equiv> represents (\<lambda>k. read_nf k (d_dom d u)) nf_to_exp g a m"

abbreviation type_represents where
  "type_represents i g a d \<equiv> represents (\<lambda>k. read_typ k d) nf_to_exp g (a_typ i) a"

lemma neutral_represents_var:
  assumes lookup: "ctx_lookup x a g" and ctx: "wf_ctx g"
  shows "neutral_represents g a (a_var x) (d_var (length g - Suc x))"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g a (a_var x)" by (rule wf_vlookup[OF ctx lookup])
next
  fix h s n
  assume w: "context_weakening g h s" and rn: "read_ne (length h) (d_var (length g - Suc x)) n"
  let ?x = "length h - length g + x"
  have x: "x < length g" using lookup by induction auto
  from context_weakening_length[OF w] x have "length h - (length g - Suc x) - 1 = ?x" by simp
  from read_unique(2)[OF rn read_ne_var] this have n: "n = ne_var ?x" by simp
  from context_weakening_var[OF w lookup] obtain b i where
    b: "ctx_lookup ?x b h" "wf_exp h (a_typ i) b"
    and eq: "wf_exp_eq h (a_typ i) (a_sub a s) b"
    and eqv: "wf_exp_eq h (a_sub a s) (a_sub (a_var x) s) (a_var ?x)" by blast
  from wf_sub_contexts[OF context_weakening_sub[OF w]] have h: "wf_ctx h" by blast
  from ctx_lookup_wellformed[OF lookup ctx] obtain j where a: "wf_exp g (a_typ j) a" by blast
  from wf_vlookup[OF h b(1)] wf_exp_sub_universe[OF h context_weakening_sub[OF w] a]
    wf_exp_cumulative[OF h b(2), of "max i j"] wf_exp_eq_cumulative[OF h eq, of "max i j"] h
  have "wf_exp h (a_sub a s) (a_var ?x)"
    by (meson max.cobounded1 max.cobounded2 wf_exp_cumulative wf_exp_eq_sym convert_wf_exp)
  with eqv n show "wf_exp h (a_sub a s) (ne_to_exp n) \<and>
    wf_exp_eq h (a_sub a s) (a_sub (a_var x) s) (ne_to_exp n)" by simp
qed

lemma represents_readback:
  assumes witness: "represents read quote g a m" and n: "read (length g) v"
  shows "wf_exp g a (quote v) \<and> wf_exp_eq g a m (quote v)"
proof -
  from witness have m: "wf_exp g a m" unfolding represents_def by blast
  have g: "wf_ctx g" by (rule wf_exp_context[OF m])
  from wf_exp_type_formed[OF m] obtain i where a: "wf_exp g (a_typ i) a" by blast
  from witness context_weakening.weakening_id[OF g] n
  have "wf_exp g (a_sub a a_id) (quote v)" "wf_exp_eq g (a_sub a a_id) (a_sub m a_id) (quote v)"
    unfolding represents_def by blast+
  from convert_wf_exp[OF this(1) a wf_exp_eq_sub_id[OF a]] convert_wf_exp_eq[OF this(2) a wf_exp_eq_sub_id[OF a]]
    wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF m]]
  show ?thesis by (meson wf_exp_eq_trans)
qed

lemma represents_weaken:
  assumes witness: "represents read quote g a m" and gh: "context_weakening g h s"
  shows "represents read quote h (a_sub a s) (a_sub m s)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from witness have m: "wf_exp g a m" unfolding represents_def by blast
  have s: "wf_sub h g s" by (rule context_weakening_sub[OF gh])
  show "wf_exp h (a_sub a s) (a_sub m s)" by (rule wf_exp_sub[OF s m])
next
  fix k t n
  assume hk: "context_weakening h k t" and rn: "read (length k) n"
  have s: "wf_sub h g s" by (rule context_weakening_sub[OF gh])
  have t: "wf_sub k h t" by (rule context_weakening_sub[OF hk])
  from witness have m: "wf_exp g a m" unfolding represents_def by blast
  from wf_exp_type_formed[OF m] obtain i where a: "wf_exp g (a_typ i) a" by blast
  from witness context_weakening.weakening_compose[OF gh hk] rn
  have n: "wf_exp k (a_sub a (a_compose s t)) (quote n)"
    "wf_exp_eq k (a_sub a (a_compose s t)) (a_sub m (a_compose s t)) (quote n)"
    unfolding represents_def by blast+
  from wf_sub_contexts s t have h: "wf_ctx h" and k: "wf_ctx k" by blast+
  have nn: "wf_exp k (a_typ i) (a_sub (a_sub a s) t)"
    by (rule wf_exp_sub_universe[OF k t wf_exp_sub_universe[OF h s a]])
  note ty = wf_exp_eq_compose_universe[OF t s a]
  from wf_exp_eq_sub_compose[OF t s m] n(2) have
    "wf_exp_eq k (a_sub a (a_compose s t)) (a_sub (a_sub m s) t) (quote n)"
    by (meson wf_exp_eq_sym wf_exp_eq_trans)
  from convert_wf_exp_eq[OF this nn ty] convert_wf_exp[OF n(1) nn ty]
  show "wf_exp k (a_sub (a_sub a s) t) (quote n) \<and>
    wf_exp_eq k (a_sub (a_sub a s) t) (a_sub (a_sub m s) t) (quote n)" by blast
qed

lemma represents_subtype:
  assumes witness: "represents read quote g a m"
    and sub: "wf_subtyp g a b" and b: "wf_exp g (a_typ i) b"
  shows "represents read quote g b m"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from witness show "wf_exp g b m" unfolding represents_def
    by (meson wf_exp_subtyp[OF _ b sub])
next
  fix h s n
  assume gh: "context_weakening g h s" and rd: "read (length h) n"
  from witness gh rd have n: "wf_exp h (a_sub a s) (quote n)"
    "wf_exp_eq h (a_sub a s) (a_sub m s) (quote n)"
    unfolding represents_def by blast+
  have s: "wf_sub h g s" by (rule context_weakening_sub[OF gh])
  from wf_sub_contexts s have h: "wf_ctx h" by blast
  have ty: "wf_exp h (a_typ i) (a_sub b s)" by (rule wf_exp_sub_universe[OF h s b])
  note inc = wf_subtyp_substitution[OF sub s]
  from wf_exp_subtyp[OF n(1) ty inc] wf_exp_eq_subtyp[OF n(2) ty inc]
  show "wf_exp h (a_sub b s) (quote n) \<and>
    wf_exp_eq h (a_sub b s) (a_sub m s) (quote n)" by blast
qed

lemma represents_equal_term:
  assumes witness: "represents read quote g a m" and n: "wf_exp g a n" and eq: "wf_exp_eq g a m n"
  shows "represents read quote g a n"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g a n" by (rule n)
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read (length h) w"
  note sg = context_weakening_sub[OF gh]
  from witness gh rd have w: "wf_exp h (a_sub a s) (quote w)"
    "wf_exp_eq h (a_sub a s) (a_sub m s) (quote w)"
    unfolding represents_def by blast+
  from wf_exp_eq_sub_cong[OF eq wf_sub_eq_refl[OF sg]] w
  show "wf_exp h (a_sub a s) (quote w) \<and>
    wf_exp_eq h (a_sub a s) (a_sub n s) (quote w)" by (meson wf_exp_eq_sym wf_exp_eq_trans)
qed

lemma represents_convert:
  assumes "represents read quote g a m" "wf_exp g (a_typ i) b" "wf_exp_eq g (a_typ i) a b"
  shows "represents read quote g b m"
  by (rule represents_subtype[OF assms(1) wf_subtyp_refl[OF assms(2,3)] assms(2)])

lemma represents_type_weaken:
  assumes "type_represents i g a d" "context_weakening g h s"
  shows "type_represents i h (a_sub a s) d"
proof -
  note sub = context_weakening_sub[OF assms(2)]
  from wf_sub_contexts[OF sub] have "wf_ctx h" by blast
  from represents_weaken[OF assms] wf_typ[OF this] wf_exp_eq_typ_sub[OF sub]
  show ?thesis by (rule represents_convert)
qed

lemma represents_type_value:
  "type_represents i g a d \<longleftrightarrow> value_represents g (a_typ i) a (d_univ i) d"
  by (simp add: represents_def read_constructor_simps)

lemma represents_neutral_nat:
  assumes "neutral_represents g a_nat m u"
  shows "value_represents g a_nat m d_nat (d_neut d u)"
  using assms by (auto simp: represents_def read_constructor_simps)

lemma represents_neutral_eq:
  assumes "neutral_represents g a m u"
  shows "value_represents g a m (d_eq d x y) (d_neut e u)"
  using assms by (auto simp: represents_def read_constructor_simps)

lemma represents_universe_literal:
  assumes "wf_ctx g"
  shows "type_represents (Suc i) g (a_typ i) (d_univ i)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g (a_typ (Suc i)) (a_typ i)" by (rule wf_typ[OF assms])
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read_typ (length h) (d_univ i) w"
  note sub = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  have typ_wf: "wf_exp h (a_typ (Suc (Suc i))) (a_sub (a_typ (Suc i)) s)"
    by (rule wf_exp_sub_universe[OF h sub wf_typ[OF assms]])
  from wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF sub, of "Suc i"]]
  have eq: "wf_exp_eq h (a_typ (Suc (Suc i))) (a_typ (Suc i)) (a_sub (a_typ (Suc i)) s)" .
  from convert_wf_exp[OF wf_typ[OF h, of i] typ_wf eq]
    convert_wf_exp_eq[OF wf_exp_eq_typ_sub[OF sub, of i] typ_wf eq] rd
  show "wf_exp h (a_sub (a_typ (Suc i)) s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub (a_typ (Suc i)) s) (a_sub (a_typ i) s) (nf_to_exp w)"
    by (simp add: read_constructor_simps)
qed

lemma represents_nat_literal:
  assumes "wf_ctx g"
  shows "type_represents 0 g a_nat d_nat"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g (a_typ 0) a_nat" by (rule wf_nat[OF assms])
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read_typ (length h) d_nat w"
  note sub = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  have typ_wf: "wf_exp h (a_typ (Suc 0)) (a_sub (a_typ 0) s)"
    by (rule wf_exp_sub_universe[OF h sub wf_typ[OF assms]])
  note eq = wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF sub, of 0]]
  from convert_wf_exp[OF wf_nat[OF h] typ_wf eq] convert_wf_exp_eq[OF wf_exp_eq_nat_sub[OF sub] typ_wf eq] rd
  show "wf_exp h (a_sub (a_typ 0) s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub (a_typ 0) s) (a_sub a_nat s) (nf_to_exp w)"
    by (simp add: read_constructor_simps)
qed

lemma represents_zero:
  assumes "wf_ctx g"
  shows "value_represents g a_nat a_zero d_nat d_zero"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g a_nat a_zero" by (rule wf_zero[OF assms])
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read_nf (length h) (d_dom d_nat d_zero) w"
  note sub = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  have typ_wf: "wf_exp h (a_typ 0) (a_sub a_nat s)" by (rule wf_exp_sub_universe[OF h sub wf_nat[OF assms]])
  note eq = wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF sub]]
  from convert_wf_exp[OF wf_zero[OF h] typ_wf eq] convert_wf_exp_eq[OF wf_exp_eq_zero_sub[OF sub] typ_wf eq] rd
  show "wf_exp h (a_sub a_nat s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub a_nat s) (a_sub a_zero s) (nf_to_exp w)"
    by (simp add: read_constructor_simps)
qed

lemma represents_succ:
  assumes pre: "value_represents g a_nat m d_nat u"
  shows "value_represents g a_nat (a_succ m) d_nat (d_succ u)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from pre show "wf_exp g a_nat (a_succ m)" unfolding represents_def by (meson wf_succ)
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read_nf (length h) (d_dom d_nat (d_succ u)) w"
  from rd obtain v where w: "w = nf_succ v" and v: "read_nf (length h) (d_dom d_nat u) v"
    by (auto simp: read_constructor_simps)
  from pre gh v have bv: "wf_exp h (a_sub a_nat s) (nf_to_exp v)"
    "wf_exp_eq h (a_sub a_nat s) (a_sub m s) (nf_to_exp v)"
    unfolding represents_def by blast+
  note sub = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF sub] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  have typ_wf: "wf_exp h (a_typ 0) (a_sub a_nat s)" by (rule wf_exp_sub_universe[OF h sub wf_nat[OF g]])
  note eq = wf_exp_eq_nat_sub[OF sub]
  note cast = wf_exp_eq_sym[OF eq]
  from wf_succ[OF convert_wf_exp[OF bv(1) wf_nat[OF h] eq]]
  have suc: "wf_exp h a_nat (nf_to_exp w)" using w by simp
  from pre have "wf_exp g a_nat m" unfolding represents_def by blast
  from wf_exp_eq_succ_sub[OF sub this] wf_exp_eq_succ_cong[OF convert_wf_exp_eq[OF bv(2) wf_nat[OF h] eq]]
    w have eqnw: "wf_exp_eq h a_nat (a_sub (a_succ m) s) (nf_to_exp w)"
    by (simp only: nf_to_exp.simps) (blast intro: wf_exp_eq_trans)
  from convert_wf_exp[OF suc typ_wf cast] convert_wf_exp_eq[OF eqnw typ_wf cast]
  show "wf_exp h (a_sub a_nat s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub a_nat s) (a_sub (a_succ m) s) (nf_to_exp w)" by blast
qed

lemma represents_pi:
  assumes dom: "type_represents i g a d"
    and cod: "wf_exp (a # g) (a_typ i) b"
    and family: "\<And>h s e. context_weakening g h s
      \<Longrightarrow> eval_exp c (extend_env r (d_neut d (d_var (length h)))) e
      \<Longrightarrow> type_represents i (a_sub a s # h) (a_sub b (q s)) e"
  shows "type_represents i g (a_pi a b) (d_pi d r c)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  show "wf_exp g (a_typ i) (a_pi a b)" by (rule wf_pi[OF a cod])
next
  fix h s w
  assume w: "context_weakening g h s" and rd: "read_typ (length h) (d_pi d r c) w"
  from rd obtain n p e where nf: "w = nf_pi n p" "read_typ (length h) d n"
    "eval_exp c (extend_env r (d_neut d (d_var (length h)))) e" "read_typ (Suc (length h)) e p"
    by (auto simp: read_constructor_simps)
  from dom w nf(2) have a': "wf_exp h (a_sub (a_typ i) s) (nf_to_exp n)"
    "wf_exp_eq h (a_sub (a_typ i) s) (a_sub a s) (nf_to_exp n)" unfolding represents_def by blast+
  note sub = context_weakening_sub[OF w]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  note univ = wf_exp_eq_typ_sub[OF sub, of i]
  from convert_wf_exp[OF a'(1) wf_typ[OF h] univ]
    convert_wf_exp_eq[OF a'(2) wf_typ[OF h] univ]
  have n: "wf_exp h (a_typ i) (nf_to_exp n)" "wf_exp_eq h (a_typ i) (a_sub a s) (nf_to_exp n)" by blast+
  from family[OF w nf(3)] represents_readback[of "\<lambda>k. read_typ k e" nf_to_exp
    "a_sub a s # h" "a_typ i" "a_sub b (q s)" p] nf(4)
  have p: "wf_exp (a_sub a s # h) (a_typ i) (nf_to_exp p)"
    "wf_exp_eq (a_sub a s # h) (a_typ i) (a_sub b (q s)) (nf_to_exp p)" by simp_all
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  have sa: "wf_exp h (a_typ i) (a_sub a s)" by (rule wf_exp_sub_universe[OF h sub a])
  have np: "wf_exp h (a_typ i) (a_pi (nf_to_exp n) (nf_to_exp p))"
    by (rule wf_pi[OF n(1) wf_exp_change_domain[OF sa n p(1)]])
  have eq: "wf_exp_eq h (a_typ i) (a_sub (a_pi a b) s) (a_pi (nf_to_exp n) (nf_to_exp p))"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_pi_sub[OF sub a cod] wf_exp_eq_pi_cong[OF sa n(2) p(2)]])
  have t: "wf_exp h (a_typ (Suc i)) (a_sub (a_typ i) s)"
    by (rule wf_exp_sub_universe[OF h sub wf_typ[OF wf_exp_context[OF a]]])
  from convert_wf_exp[OF np t wf_exp_eq_sym[OF univ]]
    convert_wf_exp_eq[OF eq t wf_exp_eq_sym[OF univ]] nf(1)
  show "wf_exp h (a_sub (a_typ i) s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub (a_typ i) s) (a_sub (a_pi a b) s) (nf_to_exp w)" by simp
qed

lemma represents_sigma:
  assumes dom: "type_represents i g a d"
    and cod: "wf_exp (a # g) (a_typ i) b"
    and family: "\<And>h s e. context_weakening g h s
      \<Longrightarrow> eval_exp c (extend_env r (d_neut d (d_var (length h)))) e
      \<Longrightarrow> type_represents i (a_sub a s # h) (a_sub b (q s)) e"
  shows "type_represents i g (a_sigma a b) (d_sigma d r c)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  show "wf_exp g (a_typ i) (a_sigma a b)" by (rule wf_sigma[OF a cod])
next
  fix h s w
  assume w: "context_weakening g h s" and rd: "read_typ (length h) (d_sigma d r c) w"
  from rd obtain n p e where nf: "w = nf_sigma n p" "read_typ (length h) d n"
    "eval_exp c (extend_env r (d_neut d (d_var (length h)))) e" "read_typ (Suc (length h)) e p"
    by (auto simp: read_constructor_simps)
  from dom w nf(2) have a': "wf_exp h (a_sub (a_typ i) s) (nf_to_exp n)"
    "wf_exp_eq h (a_sub (a_typ i) s) (a_sub a s) (nf_to_exp n)" unfolding represents_def by blast+
  note sub = context_weakening_sub[OF w]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  note univ = wf_exp_eq_typ_sub[OF sub, of i]
  from convert_wf_exp[OF a'(1) wf_typ[OF h] univ]
    convert_wf_exp_eq[OF a'(2) wf_typ[OF h] univ]
  have n: "wf_exp h (a_typ i) (nf_to_exp n)" "wf_exp_eq h (a_typ i) (a_sub a s) (nf_to_exp n)" by blast+
  from family[OF w nf(3)] represents_readback[of "\<lambda>k. read_typ k e" nf_to_exp
    "a_sub a s # h" "a_typ i" "a_sub b (q s)" p] nf(4)
  have p: "wf_exp (a_sub a s # h) (a_typ i) (nf_to_exp p)"
    "wf_exp_eq (a_sub a s # h) (a_typ i) (a_sub b (q s)) (nf_to_exp p)" by simp_all
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  have sa: "wf_exp h (a_typ i) (a_sub a s)" by (rule wf_exp_sub_universe[OF h sub a])
  have np: "wf_exp h (a_typ i) (a_sigma (nf_to_exp n) (nf_to_exp p))"
    by (rule wf_sigma[OF n(1) wf_exp_change_domain[OF sa n p(1)]])
  have eq: "wf_exp_eq h (a_typ i) (a_sub (a_sigma a b) s) (a_sigma (nf_to_exp n) (nf_to_exp p))"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sigma_sub[OF sub a cod] wf_exp_eq_sigma_cong[OF sa n(2) p(2)]])
  have t: "wf_exp h (a_typ (Suc i)) (a_sub (a_typ i) s)"
    by (rule wf_exp_sub_universe[OF h sub wf_typ[OF wf_exp_context[OF a]]])
  from convert_wf_exp[OF np t wf_exp_eq_sym[OF univ]]
    convert_wf_exp_eq[OF eq t wf_exp_eq_sym[OF univ]] nf(1)
  show "wf_exp h (a_sub (a_typ i) s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub (a_typ i) s) (a_sub (a_sigma a b) s) (nf_to_exp w)" by simp
qed

lemma represents_eq:
  assumes dom: "type_represents i g a d"
    and left: "value_represents g a m d x"
    and right: "value_represents g a n d y"
  shows "type_represents i g (a_eq a m n) (d_eq d x y)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from dom left right show "wf_exp g (a_typ i) (a_eq a m n)"
    unfolding represents_def by (meson wf_eq)
next
  fix h s w
  assume gh: "context_weakening g h s" and rd: "read_typ (length h) (d_eq d x y) w"
  from rd obtain t u v where w: "w = nf_eq t u v"
    and t: "read_typ (length h) d t"
    and uv: "read_nf (length h) (d_dom d x) u" "read_nf (length h) (d_dom d y) v"
    by (auto simp: read_constructor_simps)
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  from dom left right have src: "wf_exp g (a_typ i) a" "wf_exp g a m" "wf_exp g a n"
    unfolding represents_def by blast+
  have as: "wf_exp h (a_typ i) (a_sub a s)" by (rule wf_exp_sub_universe[OF h s src(1)])
  from dom gh t have ts: "wf_exp h (a_sub (a_typ i) s) (nf_to_exp t)"
    "wf_exp_eq h (a_sub (a_typ i) s) (a_sub a s) (nf_to_exp t)"
    unfolding represents_def by blast+
  note ty = wf_typ[OF h, of i]
  note to_univ = wf_exp_eq_typ_sub[OF s, of i]
  from convert_wf_exp[OF ts(1) ty to_univ] convert_wf_exp_eq[OF ts(2) ty to_univ]
  have teq: "wf_exp h (a_typ i) (nf_to_exp t)" "wf_exp_eq h (a_typ i) (a_sub a s) (nf_to_exp t)"
    by blast+
  from left gh uv(1) have u: "wf_exp h (a_sub a s) (nf_to_exp u)"
    "wf_exp_eq h (a_sub a s) (a_sub m s) (nf_to_exp u)" unfolding represents_def by blast+
  from right gh uv(2) have v: "wf_exp h (a_sub a s) (nf_to_exp v)"
    "wf_exp_eq h (a_sub a s) (a_sub n s) (nf_to_exp v)" unfolding represents_def by blast+
  have eq_ty: "wf_exp h (a_typ i) (a_eq (nf_to_exp t) (nf_to_exp u) (nf_to_exp v))"
    by (rule wf_eq[OF teq(1) convert_wf_exp[OF u(1) teq] convert_wf_exp[OF v(1) teq]])
  have eq: "wf_exp_eq h (a_typ i) (a_sub (a_eq a m n) s) (a_eq (nf_to_exp t) (nf_to_exp u) (nf_to_exp v))"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_eq_sub[OF s src] wf_exp_eq_eq_cong[OF teq(2) u(2) v(2)]])
  from wf_exp_sub_universe[OF h s wf_typ[OF wf_exp_context[OF src(1)], of i]]
  have typed_univ: "wf_exp h (a_typ (Suc i)) (a_sub (a_typ i) s)" .
  from convert_wf_exp[OF eq_ty typed_univ wf_exp_eq_sym[OF to_univ]]
    convert_wf_exp_eq[OF eq typed_univ wf_exp_eq_sym[OF to_univ]] w
  show "wf_exp h (a_sub (a_typ i) s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub (a_typ i) s) (a_sub (a_eq a m n) s) (nf_to_exp w)" by simp
qed

lemma represents_refl:
  assumes dom: "type_represents i g a d" and val: "value_represents g a m d x"
  shows "value_represents g (a_eq a m m) (a_refl a m) (d_eq d x x) (d_refl x)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from dom val show "wf_exp g (a_eq a m m) (a_refl a m)"
    unfolding represents_def by (meson wf_refl)
next
  fix h s w
  assume gh: "context_weakening g h s"
    and rd: "read_nf (length h) (d_dom (d_eq d x x) (d_refl x)) w"
  from rd obtain t v where w: "w = nf_refl t v"
    and t: "read_typ (length h) d t" and v: "read_nf (length h) (d_dom d x) v"
    by (auto simp: read_constructor_simps)
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  from dom val have src: "wf_exp g (a_typ i) a" "wf_exp g a m" unfolding represents_def by blast+
  from dom gh t have t: "wf_exp h (a_sub (a_typ i) s) (nf_to_exp t)"
    "wf_exp_eq h (a_sub (a_typ i) s) (a_sub a s) (nf_to_exp t)" unfolding represents_def by blast+
  note to_univ = wf_exp_eq_typ_sub[OF s, of i]
  note teq = convert_wf_exp[OF t(1) wf_typ[OF h] to_univ]
    convert_wf_exp_eq[OF t(2) wf_typ[OF h] to_univ]
  from val gh v have v: "wf_exp h (a_sub a s) (nf_to_exp v)"
    "wf_exp_eq h (a_sub a s) (a_sub m s) (nf_to_exp v)" unfolding represents_def by blast+
  from wf_exp_sub_universe[OF h s src(1)] have as: "wf_exp h (a_typ i) (a_sub a s)" .
  let ?orig = "a_eq (a_sub a s) (a_sub m s) (a_sub m s)"
  let ?nf = "a_eq (nf_to_exp t) (nf_to_exp v) (nf_to_exp v)"
  have cast: "wf_exp_eq h (a_typ i) ?nf ?orig"
    by (rule wf_exp_eq_sym[OF wf_exp_eq_eq_cong[OF teq(2) v(2) v(2)]])
  from wf_exp_sub[OF s src(2)] have ms: "wf_exp h (a_sub a s) (a_sub m s)" .
  from wf_refl[OF teq(1) convert_wf_exp[OF v(1) teq]]
  have vv: "wf_exp h ?nf (nf_to_exp w)" using w by simp
  have orig: "wf_exp h (a_typ i) ?orig" by (rule wf_eq[OF as ms ms])
  have tgt: "wf_exp h (a_typ i) (a_sub (a_eq a m m) s)"
    by (rule wf_exp_sub_universe[OF h s wf_eq[OF src(1) src(2) src(2)]])
  note cast_orig = wf_exp_eq_sym[OF wf_exp_eq_eq_sub[OF s src(1) src(2) src(2)]]
  from convert_wf_exp[OF vv orig cast]
  have "wf_exp h (a_sub (a_eq a m m) s) (nf_to_exp w)"
    by (rule convert_wf_exp[OF _ tgt cast_orig])
  moreover
  from wf_exp_eq_refl_cong[OF teq(2) v(2)] w
  have ee: "wf_exp_eq h ?orig (a_refl (a_sub a s) (a_sub m s)) (nf_to_exp w)" by simp
  from wf_exp_eq_refl_sub[OF s src] convert_wf_exp_eq[OF ee tgt cast_orig]
  have "wf_exp_eq h (a_sub (a_eq a m m) s) (a_sub (a_refl a m) s) (nf_to_exp w)"
    by (rule wf_exp_eq_trans)
  ultimately show "wf_exp h (a_sub (a_eq a m m) s) (nf_to_exp w) \<and>
    wf_exp_eq h (a_sub (a_eq a m m) s) (a_sub (a_refl a m) s) (nf_to_exp w)" by blast
qed

lemma wf_sub_eq_lift_instantiate:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a" and n: "wf_exp h (a_sub a s) n"
  shows "wf_sub_eq h (a # g) (a_compose (q s) (a_extend a_id n)) (a_extend s n)"
proof -
  let ?a = "a_sub a s"
  let ?k = "?a # h"
  let ?e = "a_extend a_id n"
  let ?w = "a_compose s a_weaken"
  let ?v = "a_compose ?w ?e"
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have ah: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  have k: "wf_ctx ?k" by (rule wf_ctx_extend[OF h ah])
  have w: "wf_sub ?k h a_weaken" by (rule wf_sub_weaken[OF k])
  have w': "wf_sub ?k g ?w" by (rule wf_sub_compose[OF w s])
  have e: "wf_sub h ?k ?e" by (rule wf_sub_instantiate[OF ah n])
  have vid: "wf_exp h (a_sub ?a a_id) n"
    by (rule convert_wf_exp[OF n wf_exp_sub_universe[OF h wf_sub_id[OF h] ah]
          wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF ah]]])
  have p: "wf_sub_eq h h (a_compose a_weaken ?e) a_id"
    by (rule wf_sub_eq_p_extend[OF wf_sub_id[OF h] ah vid])
  have veq: "wf_sub_eq h g ?v s"
    by (rule wf_sub_eq_trans[OF wf_sub_eq_compose_assoc[OF s w e]
          wf_sub_eq_trans[OF wf_sub_eq_compose_cong[OF p wf_sub_eq_refl[OF s]] wf_sub_eq_id_compose_left[OF s]]])
  have we: "wf_exp ?k (a_typ i) (a_sub a ?w)" by (rule wf_exp_sub_universe[OF k w' a])
  have wvar: "wf_exp ?k (a_sub a ?w) (a_var 0)"
    by (rule convert_wf_exp[OF wf_vlookup[OF k ctx_lookup.here] we
          wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]])
  have v': "wf_sub h g ?v" by (rule wf_sub_compose[OF e w'])
  have av: "wf_exp h (a_typ i) (a_sub a ?v)" by (rule wf_exp_sub_universe[OF h v' a])
  have aeq: "wf_exp_eq h (a_typ i) (a_sub ?a a_id) (a_sub a ?v)"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_id[OF ah]
          wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF v' veq wf_exp_eq_refl[OF a]]]])
  have vareq: "wf_exp_eq h (a_sub a ?v) (a_sub (a_var 0) ?e) n"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF wf_sub_id[OF h] ah vid] av aeq])
  from wf_sub_eq_extend_compose[OF w' a wvar e] wf_sub_eq_extend_cong[OF veq a vareq]
  show ?thesis unfolding q_def by (rule wf_sub_eq_trans)
qed

lemma wf_exp_eq_instantiate_weaken:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a"
    and b: "wf_exp (a # g) (a_typ j) b" and n: "wf_exp g a n"
  shows "wf_exp_eq h (a_typ j) (a_sub (a_sub b (a_extend a_id n)) s)
    (a_sub (a_sub b (q s)) (a_extend a_id (a_sub n s)))"
proof -
  let ?d = "a_extend a_id n"
  let ?n = "a_sub n s"
  let ?e = "a_extend a_id ?n"
  let ?a = "a_sub a s"
  let ?t = "a_extend s ?n"
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  have ns: "wf_exp h ?a ?n" by (rule wf_exp_sub[OF s n])
  have aa: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  have d: "wf_sub g (a # g) ?d" by (rule wf_sub_instantiate[OF a n])
  have e: "wf_sub h (?a # h) ?e" by (rule wf_sub_instantiate[OF aa ns])
  have q: "wf_sub (?a # h) (a # g) (q s)" by (rule wf_sub_lift[OF s a])
  have a_id: "wf_exp g (a_typ i) (a_sub a a_id)"
    by (rule wf_exp_sub_universe[OF g wf_sub_id[OF g] a])
  have n_id: "wf_exp g (a_sub a a_id) n"
    by (rule convert_wf_exp[OF n a_id wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a]]])
  have inid: "wf_exp h (a_sub a (a_compose a_id s)) ?n"
    by (rule convert_wf_exp[OF ns wf_exp_sub_universe[OF h wf_sub_compose[OF s wf_sub_id[OF g]] a]
          wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF wf_sub_compose[OF s wf_sub_id[OF g]]
            wf_sub_eq_id_compose_right[OF s] wf_exp_eq_refl[OF a]]]])
  have eqd: "wf_sub_eq h (a # g) (a_compose ?d s) ?t"
    by (rule wf_sub_eq_trans[OF wf_sub_eq_extend_compose[OF wf_sub_id[OF g] a n_id s]
          wf_sub_eq_extend_cong[OF wf_sub_eq_id_compose_right[OF s] a wf_exp_eq_refl[OF inid]]])
  have eq: "wf_sub_eq h (a # g) (a_compose ?d s) (a_compose (q s) ?e)"
    by (rule wf_sub_eq_trans[OF eqd wf_sub_eq_sym[OF wf_sub_eq_lift_instantiate[OF s a ns]]])
  from wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF s d b]]
    wf_exp_eq_sub_universe[OF wf_sub_compose[OF s d] eq wf_exp_eq_refl[OF b]]
    wf_exp_eq_compose_universe[OF e q b]
  show ?thesis by (meson wf_exp_eq_trans)
qed

lemma wf_exp_eq_instantiate_argument:
  assumes a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ j) b"
    and m: "wf_exp g a m" and eq: "wf_exp_eq g a m n"
  shows "wf_exp_eq g (a_typ j) (a_sub b (a_extend a_id m)) (a_sub b (a_extend a_id n))"
proof -
  have g: "wf_ctx g" by (rule wf_exp_context[OF a])
  note id = wf_sub_id[OF g]
  have aid: "wf_exp g (a_typ i) (a_sub a a_id)" by (rule wf_exp_sub_universe[OF g id a])
  from convert_wf_exp_eq[OF eq aid wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a]]]
  have "wf_sub_eq g (a # g) (a_extend a_id m) (a_extend a_id n)"
    by (rule wf_sub_eq_extend_cong[OF wf_sub_eq_refl[OF id] a])
  then show ?thesis
    by (rule wf_exp_eq_sub_universe[OF wf_sub_instantiate[OF a m] _ wf_exp_eq_refl[OF b]])
qed

lemma wf_exp_eq_instantiate_substitute:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a"
    and b: "wf_exp (a # g) (a_typ j) b" and n: "wf_exp g a n"
  shows "wf_exp_eq h (a_typ j) (a_sub b (a_extend s (a_sub n s))) (a_sub (a_sub b (a_extend a_id n)) s)"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have aa: "wf_exp h (a_typ i) (a_sub a s)" by (rule wf_exp_sub_universe[OF h s a])
  have ns: "wf_exp h (a_sub a s) (a_sub n s)" by (rule wf_exp_sub[OF s n])
  note e = wf_sub_instantiate[OF aa ns]
  note q = wf_sub_lift[OF s a]
  note cast = wf_exp_eq_sub_universe[OF wf_sub_compose[OF e q] wf_sub_eq_lift_instantiate[OF s a ns]
      wf_exp_eq_refl[OF b]]
  from wf_exp_eq_sym[OF cast] wf_exp_eq_compose_universe[OF e q b]
    wf_exp_eq_sym[OF wf_exp_eq_instantiate_weaken[OF s a b n]]
  show ?thesis by (meson wf_exp_eq_trans)
qed

lemma represents_neutral_application:
  assumes a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b"
    and f: "neutral_represents g (a_pi a b) m u"
    and x: "value_represents g a n d v"
  shows "neutral_represents g (a_sub b (a_extend a_id n)) (a_app m n) (d_app u (d_dom d v))"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from f x a b show "wf_exp g (a_sub b (a_extend a_id n)) (a_app m n)"
    unfolding represents_def by (meson wf_app)
next
  fix h s w
  assume gh: "context_weakening g h s" and rd: "read_ne (length h) (d_app u (d_dom d v)) w"
  from rd obtain w1 w2 where wf: "w = ne_app w1 w2"
    and w1: "read_ne (length h) u w1" and w2: "read_nf (length h) (d_dom d v) w2"
    by (auto simp: read_constructor_simps)
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?ty = "a_sub (a_sub b (a_extend a_id n)) s"
  let ?ret = "a_sub ?b (a_extend a_id (a_sub n s))"
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have as: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  from wf_ctx_extend[OF h as] wf_sub_lift[OF s a] b have bs: "wf_exp (?a # h) (a_typ i) ?b"
    by (rule wf_exp_sub_universe)
  from f gh w1 have f1:
    "wf_exp h (a_sub (a_pi a b) s) (ne_to_exp w1)"
    "wf_exp_eq h (a_sub (a_pi a b) s) (a_sub m s) (ne_to_exp w1)"
    unfolding represents_def by blast+
  from x gh w2 have x2:
    "wf_exp h ?a (nf_to_exp w2)" "wf_exp_eq h ?a (a_sub n s) (nf_to_exp w2)"
    unfolding represents_def by blast+
  note feq = wf_exp_eq_pi_sub[OF s a b]
  from convert_wf_exp[OF f1(1) wf_pi[OF as bs] feq] convert_wf_exp_eq[OF f1(2) wf_pi[OF as bs] feq]
  have fs: "wf_exp h (a_pi ?a ?b) (ne_to_exp w1)"
    "wf_exp_eq h (a_pi ?a ?b) (a_sub m s) (ne_to_exp w1)" by blast+
  from f x have src: "wf_exp g (a_pi a b) m" "wf_exp g a n" unfolding represents_def by blast+
  have ns: "wf_exp h ?a (a_sub n s)" by (rule wf_exp_sub[OF s src(2)])
  have expected: "wf_exp h (a_typ i) ?ty"
    by (rule wf_exp_sub_universe[OF h s wf_exp_instantiate[OF a b src(2)]])
  note cast = wf_exp_eq_sym[OF wf_exp_eq_instantiate_weaken[OF s a b src(2)]]
  note neq = wf_exp_eq_sym[OF wf_exp_eq_instantiate_argument[OF as bs ns x2(2)]]
  from convert_wf_exp[OF wf_app[OF as bs fs(1) x2(1)] wf_exp_instantiate[OF as bs ns] neq]
  have "wf_exp h ?ty (ne_to_exp w)" using expected cast wf
    by (auto intro: convert_wf_exp)
  moreover
  from convert_wf_exp_eq[OF wf_exp_eq_app_sub[OF s a b src] expected wf_exp_eq_instantiate_substitute[OF s a b src(2)]]
    convert_wf_exp_eq[OF wf_exp_eq_app_cong[OF as bs fs(2) x2(2)] expected cast] wf
  have "wf_exp_eq h ?ty (a_sub (a_app m n) s) (ne_to_exp w)"
    by (simp only: ne_to_exp.simps) (blast intro: wf_exp_eq_trans)
  ultimately show "wf_exp h ?ty (ne_to_exp w) \<and> wf_exp_eq h ?ty (a_sub (a_app m n) s) (ne_to_exp w)"
    by blast
qed

lemma represents_neutral_fst:
  assumes a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b"
    and pair: "neutral_represents g (a_sigma a b) m u"
  shows "neutral_represents g a (a_fst m) (d_fst u)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from pair a b show "wf_exp g a (a_fst m)" unfolding represents_def by (meson wf_fst)
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read_ne (length h) (d_fst u) w"
  from rd obtain w1 where wf: "w = ne_fst w1" and w1: "read_ne (length h) u w1"
    by (auto simp: read_constructor_simps)
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have as: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  from wf_ctx_extend[OF h as] wf_sub_lift[OF s a] b have bs: "wf_exp (?a # h) (a_typ i) ?b"
    by (rule wf_exp_sub_universe)
  from pair gh w1 have p: "wf_exp h (a_sub (a_sigma a b) s) (ne_to_exp w1)"
    "wf_exp_eq h (a_sub (a_sigma a b) s) (a_sub m s) (ne_to_exp w1)" unfolding represents_def by blast+
  from pair have m: "wf_exp g (a_sigma a b) m" unfolding represents_def by blast
  note seq = wf_exp_eq_sigma_sub[OF s a b]
  from wf_fst[OF as bs convert_wf_exp[OF p(1) wf_sigma[OF as bs] seq]]
    wf_exp_eq_trans[OF wf_exp_eq_fst_sub[OF s a b m]
      wf_exp_eq_fst_cong[OF as bs convert_wf_exp_eq[OF p(2) wf_sigma[OF as bs] seq]]] wf
  show "wf_exp h ?a (ne_to_exp w) \<and> wf_exp_eq h ?a (a_sub (a_fst m) s) (ne_to_exp w)" by simp
qed

lemma represents_fn:
  assumes dom: "type_represents i g a d"
    and cod: "wf_exp (a # g) (a_typ i) b"
    and m: "wf_exp g (a_pi a b) m"
    and body: "\<And>h s e u. context_weakening g h s
      \<Longrightarrow> eval_exp c (extend_env r (d_neut d (d_var (length h)))) e
      \<Longrightarrow> eval_app v (d_neut d (d_var (length h))) u
      \<Longrightarrow> value_represents (a_sub a s # h) (a_sub b (q s))
        (a_app (a_sub (a_sub m s) a_weaken) (a_var 0)) e u"
  shows "value_represents g (a_pi a b) m (d_pi d r c) v"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g (a_pi a b) m" by (rule m)
next
  fix h s w
  assume gh: "context_weakening g h s" and rd: "read_nf (length h) (d_dom (d_pi d r c) v) w"
  let ?x = "d_neut d (d_var (length h))"
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?m = "a_sub m s"
  let ?ty = "a_sub (a_pi a b) s"
  let ?body = "a_app (a_sub ?m a_weaken) (a_var 0)"
  from rd obtain t w1 e u where w: "w = nf_fn t w1" and t: "read_typ (length h) d t"
    and ev: "eval_exp c (extend_env r ?x) e" "eval_app v ?x u"
    and w1: "read_nf (Suc (length h)) (d_dom e u) w1" by (auto simp: read_constructor_simps)
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have as: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  from wf_ctx_extend[OF h as] wf_sub_lift[OF s a] cod have bs: "wf_exp (?a # h) (a_typ i) ?b"
    by (rule wf_exp_sub_universe)
  from dom gh t have tu: "wf_exp h (a_sub (a_typ i) s) (nf_to_exp t)"
    "wf_exp_eq h (a_sub (a_typ i) s) ?a (nf_to_exp t)" unfolding represents_def by blast+
  note type_eq = wf_exp_eq_typ_sub[OF s, of i]
  from convert_wf_exp[OF tu(1) wf_typ[OF h] type_eq] convert_wf_exp_eq[OF tu(2) wf_typ[OF h] type_eq]
  have t: "wf_exp h (a_typ i) (nf_to_exp t)" "wf_exp_eq h (a_typ i) ?a (nf_to_exp t)" by blast+
  from represents_readback[OF body[OF gh ev]] w1 have norm: "wf_exp (?a # h) ?b (nf_to_exp w1)"
    "wf_exp_eq (?a # h) ?b ?body (nf_to_exp w1)" by simp_all
  have ctx: "ctx_equiv (nf_to_exp t # h) (?a # h)"
    using ctx_equiv.cons[OF ctx_equiv_refl[OF h] as as t(1) wf_exp_eq_sym[OF t(2)]] .
  from ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF norm(1) ctx]
  have "wf_exp (nf_to_exp t # h) ?b (nf_to_exp w1)" .
  from wf_fn[OF t(1) this] w have lam: "wf_exp h (a_pi (nf_to_exp t) ?b) (nf_to_exp w)" by simp
  note conv = wf_exp_eq_pi_sub[OF s a cod]
  have ty: "wf_exp h (a_typ i) ?ty"
    by (rule wf_exp_sub_universe[OF h s wf_pi[OF a cod]])
  have near: "wf_exp h (a_typ i) (a_pi ?a ?b)" by (rule wf_pi[OF as bs])
  have ms: "wf_exp h ?ty ?m" by (rule wf_exp_sub[OF s m])
  have mid: "wf_exp h (a_pi ?a ?b) ?m" by (rule convert_wf_exp[OF ms near conv])
  note eta = wf_exp_eq_pi_eta[OF as bs mid]
  note congr = wf_exp_eq_fn_cong[OF as t(2) norm(2)]
  from wf_exp_eq_trans[OF eta congr] w have eq: "wf_exp_eq h (a_pi ?a ?b) ?m (nf_to_exp w)" by simp
  note cast = wf_exp_eq_pi_cong[OF as t(2) wf_exp_eq_refl[OF bs]]
  from convert_wf_exp[OF convert_wf_exp[OF lam near wf_exp_eq_sym[OF cast]] ty wf_exp_eq_sym[OF conv]]
    convert_wf_exp_eq[OF eq ty wf_exp_eq_sym[OF conv]]
  show "wf_exp h ?ty (nf_to_exp w) \<and> wf_exp_eq h ?ty ?m (nf_to_exp w)" by blast
qed

lemma represents_pair:
  assumes dom: "type_represents i g a d"
    and cod: "wf_exp (a # g) (a_typ i) b"
    and m: "wf_exp g (a_sigma a b) m"
    and family: "\<And>h s e. context_weakening g h s
      \<Longrightarrow> eval_exp c (extend_env r (d_neut d (d_var (length h)))) e
      \<Longrightarrow> type_represents i (a_sub a s # h) (a_sub b (q s)) e"
    and components: "\<And>h s u z e. context_weakening g h s
      \<Longrightarrow> eval_fst v u \<Longrightarrow> eval_snd v z \<Longrightarrow> eval_exp c (extend_env r u) e
      \<Longrightarrow> value_represents h (a_sub a s) (a_fst (a_sub m s)) d u \<and>
        value_represents h (a_sub (a_sub b (q s)) (a_extend a_id (a_fst (a_sub m s))))
          (a_snd (a_sub m s)) e z"
  shows "value_represents g (a_sigma a b) m (d_sigma d r c) v"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g (a_sigma a b) m" by (rule m)
next
  fix h s w
  assume gh: "context_weakening g h s" and rd: "read_nf (length h) (d_dom (d_sigma d r c) v) w"
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?m = "a_sub m s"
  let ?ty = "a_sub (a_sigma a b) s"
  let ?x = "a_fst ?m"
  let ?y = "a_snd ?m"
  from rd obtain t q x y v1 v2 e0 e where w: "w = nf_pair x t y q"
    and t: "read_typ (length h) d t"
    and q: "eval_exp c (extend_env r (d_neut d (d_var (length h)))) e0" "read_typ (Suc (length h)) e0 q"
    and ev: "eval_fst v v1" "eval_snd v v2" "eval_exp c (extend_env r v1) e"
    and xy: "read_nf (length h) (d_dom d v1) x" "read_nf (length h) (d_dom e v2) y"
    by (auto simp: read_constructor_simps)
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have as: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  from wf_ctx_extend[OF h as] wf_sub_lift[OF s a] cod have bs: "wf_exp (?a # h) (a_typ i) ?b"
    by (rule wf_exp_sub_universe)
  from represents_readback[OF represents_type_weaken[OF dom gh] t]
  have t: "wf_exp h (a_typ i) (nf_to_exp t)" "wf_exp_eq h (a_typ i) ?a (nf_to_exp t)" by blast+
  from represents_readback[OF family[OF gh q(1)]] q(2)
  have q: "wf_exp (?a # h) (a_typ i) (nf_to_exp q)"
    "wf_exp_eq (?a # h) (a_typ i) ?b (nf_to_exp q)" by simp_all
  from components[OF gh ev] have comp:
      "value_represents h ?a ?x d v1"
      "value_represents h (a_sub ?b (a_extend a_id ?x)) ?y e v2" by blast+
  from represents_readback[OF comp(1) xy(1)] have x: "wf_exp h ?a (nf_to_exp x)"
    "wf_exp_eq h ?a ?x (nf_to_exp x)" by blast+
  from represents_readback[OF comp(2) xy(2)] have y: "wf_exp h (a_sub ?b (a_extend a_id ?x)) (nf_to_exp y)"
    "wf_exp_eq h (a_sub ?b (a_extend a_id ?x)) ?y (nf_to_exp y)" by blast+
  from comp(1) have fst: "wf_exp h ?a ?x" unfolding represents_def by blast
  note sx = wf_sub_instantiate[OF as x(1)]
  have sy: "wf_exp_eq h (a_typ i) (a_sub ?b (a_extend a_id ?x)) (a_sub (nf_to_exp q) (a_extend a_id (nf_to_exp x)))"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_instantiate_argument[OF as bs fst x(2)]
          wf_exp_eq_sub_universe[OF sx wf_sub_eq_refl[OF sx] q(2)]])
  have qn: "wf_exp (nf_to_exp t # h) (a_typ i) (nf_to_exp q)"
    by (rule wf_exp_change_domain[OF as t q(1)])
  note xn = convert_wf_exp[OF x(1) t]
  note yn = convert_wf_exp[OF y(1) wf_exp_instantiate[OF t(1) qn xn] sy]
  from wf_pair[OF t(1) qn xn yn] w
  have norm: "wf_exp h (a_sigma (nf_to_exp t) (nf_to_exp q)) (nf_to_exp w)" by simp
  note cast = wf_exp_eq_sigma_sub[OF s a cod]
  have src: "wf_exp h (a_typ i) ?ty" by (rule wf_exp_sub_universe[OF h s wf_sigma[OF a cod]])
  have mid: "wf_exp h (a_typ i) (a_sigma ?a ?b)" by (rule wf_sigma[OF as bs])
  have ms: "wf_exp h (a_sigma ?a ?b) ?m" by (rule convert_wf_exp[OF wf_exp_sub[OF s m] mid cast])
  note eta = wf_exp_eq_sigma_eta[OF as bs ms]
  note congr = wf_exp_eq_pair_cong[OF as t(2) q(2) x(2) y(2)]
  from wf_exp_eq_trans[OF eta congr] w have eq: "wf_exp_eq h (a_sigma ?a ?b) ?m (nf_to_exp w)" by simp
  note sig = wf_exp_eq_sigma_cong[OF as t(2) q(2)]
  from convert_wf_exp[OF convert_wf_exp[OF norm mid wf_exp_eq_sym[OF sig]] src wf_exp_eq_sym[OF cast]]
    convert_wf_exp_eq[OF eq src wf_exp_eq_sym[OF cast]]
  show "wf_exp h ?ty (nf_to_exp w) \<and> wf_exp_eq h ?ty ?m (nf_to_exp w)" by blast
qed

inductive natural_representation :: "exp list \<Rightarrow> exp \<Rightarrow> domain \<Rightarrow> bool" where
  represent_zero: "wf_exp g a_nat m \<Longrightarrow> wf_exp_eq g a_nat m a_zero
    \<Longrightarrow> natural_representation g m d_zero"
| represent_succ: "natural_representation g n u \<Longrightarrow> wf_exp g a_nat m
    \<Longrightarrow> wf_exp_eq g a_nat m (a_succ n) \<Longrightarrow> natural_representation g m (d_succ u)"
| represent_neutral: "neutral_represents g a_nat m u \<Longrightarrow> natural_representation g m (d_neut d u)"

lemma natural_representation_readback:
  assumes "natural_representation g m u"
  shows "value_represents g a_nat m d_nat u"
  using assms
proof induction
  case (represent_zero g m)
  from represents_zero[OF wf_exp_context[OF represent_zero.hyps(1)]]
    represent_zero.hyps(1) wf_exp_eq_sym[OF represent_zero.hyps(2)] show ?case
    by (rule represents_equal_term)
next
  case (represent_succ g n u m)
  from represents_succ[OF represent_succ.IH] represent_succ.hyps(2) wf_exp_eq_sym[OF represent_succ.hyps(3)]
  show ?case by (rule represents_equal_term)
next
  case represent_neutral
  then show ?case by (rule represents_neutral_nat)
qed

definition code_values where
  "code_values i d = (SOME R. type_relation i d d R)"

lemma code_values_related:
  assumes "valid_type_code i d"
  shows "type_relation i d d (code_values i d)"
  unfolding code_values_def using someI_ex[OF assms[unfolded valid_type_code_def]] .

lemma related_code_values:
  assumes "type_relation j d e R" "valid_type_code i d"
  shows "code_values i d = R"
  by (rule type_relation_unique[OF code_values_related[OF assms(2)] assms(1)])

lemma valid_code_left:
  assumes "type_relation i d e R"
  shows "valid_type_code i d"
  unfolding valid_type_code_def using type_relation_trans[OF assms type_relation_sym[OF assms]] by blast

lemma valid_code_right:
  "type_relation i d e R \<Longrightarrow> valid_type_code i e"
  by (meson type_relation_sym valid_code_left)

type_synonym type_certificate = "exp list \<Rightarrow> exp \<Rightarrow> bool"
type_synonym value_certificate = "exp list \<Rightarrow> exp \<Rightarrow> exp \<Rightarrow> domain \<Rightarrow> bool"
type_synonym code_certificate = "type_certificate \<times> value_certificate"

definition certificate_components where
  "certificate_components i d typ_ok val_ok =
    ((\<lambda>g a. (\<exists>j. type_represents j g a d) \<and> typ_ok g a),
     (\<lambda>g a m u. (\<exists>j. type_represents j g a d) \<and> typ_ok g a \<and>
        value_represents g a m d u \<and> code_values i d u u \<and>
        (\<exists>n. wf_exp g a n \<and> wf_exp_eq g a m n \<and> val_ok g a n u)))"

definition binder_certificate where
  "binder_certificate make sub i d r b g ab a c \<longleftrightarrow>
    (\<exists>j. wf_exp g (a_typ j) a \<and> wf_exp (a # g) (a_typ j) c \<and>
       wf_exp_eq g (a_typ j) ab (make a c)) \<and> fst (sub (i,d)) g a \<and>
    (\<forall>h s n x. context_weakening g h s \<longrightarrow> snd (sub (i,d)) h (a_sub a s) n x
      \<longrightarrow> (\<exists>e. eval_exp b (extend_env r x) e \<and>
        fst (sub (i,e)) h (a_sub c (a_extend s n))))"

definition function_certificate where
  "function_certificate sub i d r b g ab m v \<longleftrightarrow>
    (\<exists>a c. binder_certificate a_pi sub i d r b g ab a c \<and>
     (\<forall>h s n x. context_weakening g h s \<longrightarrow> snd (sub (i,d)) h (a_sub a s) n x
        \<longrightarrow> (\<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app v x u \<and>
           snd (sub (i,e)) h (a_sub c (a_extend s n)) (a_app (a_sub m s) n) u)))"

definition product_certificate where
  "product_certificate sub i d r b g ab m v \<longleftrightarrow>
    (\<exists>a c. binder_certificate a_sigma sub i d r b g ab a c \<and>
     (\<forall>h s. context_weakening g h s \<longrightarrow>
        (\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
          snd (sub (i,d)) h (a_sub a s) (a_fst (a_sub m s)) x \<and>
          snd (sub (i,e)) h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y)))"

definition equation_certificate where
  "equation_certificate sub i d x y g ab a m n \<longleftrightarrow>
    (\<exists>j. wf_exp g (a_typ j) a \<and> wf_exp_eq g (a_typ j) ab (a_eq a m n)) \<and>
    fst (sub (i,d)) g a \<and> snd (sub (i,d)) g a m x \<and> snd (sub (i,d)) g a n y"

definition equality_certificate where
  "equality_certificate sub i d x y g ab m v \<longleftrightarrow>
    ((\<exists>a l r n u. equation_certificate sub i d x y g ab a l r \<and>
      v = d_refl u \<and> snd (sub (i,d)) g a n u \<and> wf_exp_eq g ab m (a_refl a n)) \<or>
     (\<exists>e qv. v = d_neut e qv \<and> neutral_represents g ab m qv))"

definition empty_certificate :: code_certificate where
  "empty_certificate = ((\<lambda>_ _. False), (\<lambda>_ _ _ _. False))"

definition certificate_step ::
  "((nat \<times> domain) \<Rightarrow> code_certificate) \<Rightarrow> (nat \<times> domain) \<Rightarrow> code_certificate" where
  "certificate_step sub kd =
    (let i = fst kd; d = snd kd; mk = certificate_components i d in
      if \<not> valid_type_code i d then empty_certificate else
      case d of
        d_univ j \<Rightarrow> mk
          (\<lambda>g a. \<exists>l. wf_exp_eq g (a_typ l) a (a_typ j))
          (\<lambda>g a m x. fst (sub (j,x)) g m)
      | d_nat \<Rightarrow> mk
          (\<lambda>g a. \<exists>l. wf_exp_eq g (a_typ l) a a_nat)
          (\<lambda>g a m x. natural_representation g m x)
      | d_pi a r b \<Rightarrow> mk (\<lambda>g ab. \<exists>m n. binder_certificate a_pi sub i a r b g ab m n)
          (function_certificate sub i a r b)
      | d_sigma a r b \<Rightarrow> mk (\<lambda>g ab. \<exists>m n. binder_certificate a_sigma sub i a r b g ab m n)
          (product_certificate sub i a r b)
      | d_eq a x y \<Rightarrow> mk (\<lambda>g ab. \<exists>t m n. equation_certificate sub i a x y g ab t m n)
          (equality_certificate sub i a x y)
      | d_neut a p \<Rightarrow> mk
          (\<lambda>g ab. \<exists>l. neutral_represents g (a_typ l) ab p)
          (\<lambda>g ab m v. \<exists>e qv. v = d_neut e qv \<and> neutral_represents g ab m qv)
      | _ \<Rightarrow> empty_certificate)"

definition code_certificates :: "(nat \<times> domain) \<Rightarrow> code_certificate" where
  "code_certificates = wfrec {(p,q). type_dependency p q}
    (\<lambda>sub q. certificate_step (\<lambda>p. if type_dependency p q then sub p else empty_certificate) q)"

lemma code_certificates_unfold:
  "code_certificates key = certificate_step
    (\<lambda>p. if type_dependency p key then code_certificates p else empty_certificate) key"
proof -
  from type_dependency_well_founded have wf: "wf {(p,k). type_dependency p k}"
    by (simp add: wfp_def)
  let ?F = "\<lambda>sub k. certificate_step (\<lambda>p. if type_dependency p k then sub p else empty_certificate) k"
  have eq: "(\<lambda>p. if type_dependency p key then cut code_certificates {(p,k). type_dependency p k} key p else empty_certificate) =
    (\<lambda>p. if type_dependency p key then code_certificates p else empty_certificate)"
    by (rule ext) (auto simp: cut_apply)
  from wfrec[OF wf, of ?F key] eq show ?thesis unfolding code_certificates_def by simp
qed

abbreviation certified_type where
  "certified_type i d g a \<equiv> fst (code_certificates (i,d)) g a"

abbreviation certified_value where
  "certified_value i d g a m u \<equiv> snd (code_certificates (i,d)) g a m u"

lemma certified_type_representation:
  assumes "certified_type i d g a"
  obtains j where "type_represents j g a d"
  using assms unfolding code_certificates_unfold[of "(i,d)"]
  by (cases d; auto simp: certificate_step_def Let_def
    certificate_components_def empty_certificate_def split: if_splits)

lemma certified_value_properties:
  assumes "certified_value i d g a m u"
  shows "certified_type i d g a" "valid_type_code i d"
    "value_represents g a m d u" "code_values i d u u"
  using assms unfolding code_certificates_unfold[of "(i,d)"]
  by (cases d; auto simp: certificate_step_def Let_def
    certificate_components_def empty_certificate_def split: if_splits)+

lemma certified_value_readback:
  "certified_value i d g a m u \<Longrightarrow> read_nf (length g) (d_dom d u) n
    \<Longrightarrow> wf_exp g a (nf_to_exp n) \<and> wf_exp_eq g a m (nf_to_exp n)"
  by (intro represents_readback[OF certified_value_properties(3)]) assumption+

lemma certified_type_formed:
  "certified_type i d g a \<Longrightarrow> \<exists>j. wf_exp g (a_typ j) a"
  by (erule certified_type_representation) (auto simp: represents_def)

lemma certified_type_valid:
  "certified_type i d g a \<Longrightarrow> valid_type_code i d"
  unfolding code_certificates_unfold[of "(i,d)"]
  by (cases d; auto simp: certificate_step_def Let_def
    certificate_components_def empty_certificate_def split: if_splits)

lemma represents_change_reader:
  assumes "represents read quote g a m" "\<And>k n. other k n \<Longrightarrow> read k n"
  shows "represents other quote g a m"
  using assms unfolding represents_def by blast

lemma neutral_agreement_read:
  assumes "neutral_agree u v" "read_ne k v n"
  shows "read_ne k u n"
proof -
  from assms(1) obtain n' where "read_ne k u n'" "read_ne k v n'"
    unfolding neutral_agree_def by blast
  from this(1) read_unique(2)[OF this(2) assms(2)] show ?thesis by simp
qed

lemma type_agreement_read:
  assumes "type_agree d e" "read_typ k e n"
  shows "read_typ k d n"
proof -
  from assms(1) obtain n' where "read_typ k d n'" "read_typ k e n'"
    unfolding type_agree_def by blast
  from this(1) read_unique(3)[OF this(2) assms(2)] show ?thesis by simp
qed

lemma value_agreement_read:
  assumes "value_agree d e u v" "read_nf k (d_dom e v) n"
  shows "read_nf k (d_dom d u) n"
proof -
  from assms(1) obtain n' where "read_nf k (d_dom d u) n'" "read_nf k (d_dom e v) n'"
    unfolding value_agree_def by blast
  from this(1) read_unique(1)[OF this(2) assms(2)] show ?thesis by simp
qed

lemma type_representations_equal:
  assumes a: "type_represents i g a d" and b: "type_represents j g b e"
    and "type_agree d e"
  shows "wf_exp_eq g (a_typ (max i j)) a b"
proof -
  from assms(3) obtain n where "read_typ (length g) d n" "read_typ (length g) e n"
    unfolding type_agree_def by blast
  from represents_readback[OF a this(1)] represents_readback[OF b this(2)]
  have na: "wf_exp_eq g (a_typ i) a (nf_to_exp n)"
    and nb: "wf_exp_eq g (a_typ j) b (nf_to_exp n)" by blast+
  from a have "wf_ctx g" unfolding represents_def by (meson wf_exp_context)
  from wf_exp_eq_cumulative[OF this na max.cobounded1] wf_exp_eq_cumulative[OF this nb max.cobounded2]
  show ?thesis by (meson wf_exp_eq_trans wf_exp_eq_sym)
qed

lemma value_representations_equal:
  assumes "value_represents g a m d u" "value_represents g a n e v" "value_agree d e u v"
  shows "wf_exp_eq g a m n"
proof -
  from assms(3) obtain w where "read_nf (length g) (d_dom d u) w" "read_nf (length g) (d_dom e v) w"
    unfolding value_agree_def by blast
  from represents_readback[OF assms(1) this(1)] represents_readback[OF assms(2) this(2)]
  show ?thesis by (meson wf_exp_eq_sym wf_exp_eq_trans)
qed

lemma natural_representation_stable:
  assumes "nat_value u v" "natural_representation g m u"
  shows "natural_representation g m v"
  using assms
proof (induction arbitrary: m rule: nat_value.induct)
  case nat_zero
  then show ?case .
next
  case (nat_succ u v)
  from nat_succ.prems obtain n where "natural_representation g n u" "wf_exp g a_nat m"
    "wf_exp_eq g a_nat m (a_succ n)" by cases auto
  from nat_succ.IH[OF this(1)] this(2,3) show ?case by (rule natural_representation.represent_succ)
next
  case (nat_neutral u v d e)
  from nat_neutral.prems have "neutral_represents g a_nat m u" by cases auto
  from represents_change_reader[OF this neutral_agreement_read[OF nat_neutral.hyps]]
  show ?case by (rule natural_representation.represent_neutral)
qed

abbreviation child_certificates where
  "child_certificates key \<equiv> (\<lambda>p. if type_dependency p key then code_certificates p else empty_certificate)"

lemma child_certificate_observation:
  assumes v: "certified_value i d h a m x"
    and cod: "\<And>e. code_values i d x x \<Longrightarrow> eval_exp b (extend_env r x) e
      \<Longrightarrow> type_dependency (i,e) key"
  shows "(\<exists>e. eval_exp b (extend_env r x) e \<and> P e (child_certificates key (i,e))) =
         (\<exists>e. eval_exp b (extend_env r x) e \<and> P e (code_certificates (i,e)))"
  by (rule ex_cong) (simp add: cod[OF certified_value_properties(4)[OF v]])

lemma binder_certificate_children:
  assumes dom: "type_dependency (i,d) key"
    and cod: "\<And>x e. code_values i d x x \<Longrightarrow> eval_exp b (extend_env r x) e
      \<Longrightarrow> type_dependency (i,e) key"
  shows "binder_certificate make (child_certificates key) i d r b =
    binder_certificate make code_certificates i d r b"
proof -
  have agree: "(\<exists>e. eval_exp b (extend_env r x) e \<and>
    fst (child_certificates key (i,e)) h (a_sub c (a_extend s n))) =
    (\<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e h (a_sub c (a_extend s n)))"
    if "certified_value i d h (a_sub a s) n x" for h a s n x c
    by (rule child_certificate_observation[OF that cod])
  show ?thesis by (intro ext) (simp add: binder_certificate_def dom agree)
qed

lemma function_certificate_children:
  assumes dom: "type_dependency (i,d) key"
    and cod: "\<And>x e. code_values i d x x \<Longrightarrow> eval_exp b (extend_env r x) e
      \<Longrightarrow> type_dependency (i,e) key"
  shows "function_certificate (child_certificates key) i d r b = function_certificate code_certificates i d r b"
proof -
  have agree: "(certified_value i d h (a_sub a s) n x \<longrightarrow>
    (\<exists>e. eval_exp b (extend_env r x) e \<and> (\<exists>u. eval_app v x u \<and>
      snd (child_certificates key (i,e)) h (a_sub c (a_extend s n)) (a_app (a_sub m s) n) u))) =
    (certified_value i d h (a_sub a s) n x \<longrightarrow>
    (\<exists>e. eval_exp b (extend_env r x) e \<and> (\<exists>u. eval_app v x u \<and>
      certified_value i e h (a_sub c (a_extend s n)) (a_app (a_sub m s) n) u)))"
    for h a s n x c m v
    by (rule imp_cong[OF refl], rule child_certificate_observation[where b=b and r=r and x=x, OF _ cod[of x]]) assumption
  show ?thesis
    by (intro ext) (simp only: function_certificate_def dom if_True binder_certificate_children[OF dom cod] ex_simps(2) agree)

qed

lemma product_certificate_children:
  assumes dom: "type_dependency (i,d) key"
    and cod: "\<And>x e. code_values i d x x \<Longrightarrow> eval_exp b (extend_env r x) e
      \<Longrightarrow> type_dependency (i,e) key"
  shows "product_certificate (child_certificates key) i d r b = product_certificate code_certificates i d r b"
proof -
  have agree: "(\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      snd (child_certificates key (i,e)) h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y) =
    (\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      certified_value i e h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y)"
    for h a c s m v
  proof (intro iffI)
    assume "\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      snd (child_certificates key (i,e)) h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y"
    then obtain x y e where ev: "eval_fst v x" "eval_snd v y" "eval_exp b (extend_env r x) e"
      and L: "certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x"
      and R: "snd (child_certificates key (i,e)) h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y" by blast
    have dep: "type_dependency (i,e) key" by (rule cod[OF certified_value_properties(4)[OF L] ev(3)])
    from ev L R[unfolded if_P[OF dep]]
    show "\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      certified_value i e h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y" by blast
  next
    assume "\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      certified_value i e h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y"
    then obtain x y e where ev: "eval_fst v x" "eval_snd v y" "eval_exp b (extend_env r x) e"
      and L: "certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x"
      and R: "certified_value i e h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y" by blast
    have dep: "type_dependency (i,e) key" by (rule cod[OF certified_value_properties(4)[OF L] ev(3)])
    from ev L have "snd (child_certificates key (i,e)) h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y"
      using R by (simp only: if_P[OF dep])
    from ev L this
    show "\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      snd (child_certificates key (i,e)) h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y" by blast
  qed
  show ?thesis
    by (intro ext) (simp only: product_certificate_def binder_certificate_children[OF dom cod] dom if_True agree)
qed

lemma valid_pi_code_domain:
  "valid_type_code i (d_pi a r b) \<Longrightarrow> valid_type_code i a"
  using semantic_pi_leftE valid_code_left unfolding valid_type_code_def by metis

lemma valid_sigma_code_domain:
  "valid_type_code i (d_sigma a r b) \<Longrightarrow> valid_type_code i a"
  using semantic_sigma_leftE valid_code_left unfolding valid_type_code_def by metis

lemma valid_eq_code_domain:
  "valid_type_code i (d_eq a x y) \<Longrightarrow> valid_type_code i a"
  using semantic_eq_leftE valid_code_left unfolding valid_type_code_def by metis

lemma valid_univ_code_level:
  "valid_type_code i (d_univ j) \<Longrightarrow> j < i"
  unfolding valid_type_code_def by (auto elim: semantic_type.cases)

lemma code_certificates_universe:
  assumes "valid_type_code i (d_univ j)"
  shows "code_certificates (i,d_univ j) = certificate_components i (d_univ j)
    (\<lambda>g a. \<exists>l. wf_exp_eq g (a_typ l) a (a_typ j))
    (\<lambda>g a m x. certified_type j x g m)"
  unfolding code_certificates_unfold[of "(i,d_univ j)"]
  by (simp add: certificate_step_def Let_def assms type_dependency_def valid_univ_code_level[OF assms])

lemma code_certificates_nat:
  "code_certificates (i,d_nat) = certificate_components i d_nat
    (\<lambda>g a. \<exists>l. wf_exp_eq g (a_typ l) a a_nat)
    (\<lambda>g a m x. natural_representation g m x)"
proof -
  have "valid_type_code i d_nat" unfolding valid_type_code_def
    using semantic_type.sem_nat[of "universe_chain i" i] by blast
  then show ?thesis unfolding code_certificates_unfold[of "(i,d_nat)"]
    by (simp add: certificate_step_def Let_def)
qed

lemma code_certificates_neutral:
  assumes "valid_type_code i (d_neut a p)"
  shows "code_certificates (i,d_neut a p) = certificate_components i (d_neut a p)
    (\<lambda>g ab. \<exists>l. neutral_represents g (a_typ l) ab p)
    (\<lambda>g ab m v. \<exists>e qv. v = d_neut e qv \<and> neutral_represents g ab m qv)"
  unfolding code_certificates_unfold[of "(i,d_neut a p)"]
  by (simp add: certificate_step_def Let_def assms)

lemma code_certificates_pi:
  assumes "valid_type_code i (d_pi d r b)"
  shows "code_certificates (i,d_pi d r b) =
    certificate_components i (d_pi d r b) (\<lambda>g ab. \<exists>a c. binder_certificate a_pi code_certificates i d r b g ab a c)
      (function_certificate code_certificates i d r b)"
proof -
  let ?key = "(i,d_pi d r b)"
  have dom: "type_dependency (i,d) ?key"
    using type_child.pi_domain[OF assms] by (simp add: type_dependency_def)
  have cod: "type_dependency (i,e) ?key" if "code_values i d x x" "eval_exp b (extend_env r x) e" for x e
    using type_child.pi_codomain[OF assms code_values_related[OF valid_pi_code_domain[OF assms]] that]
    by (simp add: type_dependency_def)
  show ?thesis unfolding code_certificates_unfold[of ?key]
    by (simp add: certificate_step_def Let_def assms binder_certificate_children[OF dom cod]
        function_certificate_children[OF dom cod])
qed

lemma code_certificates_sigma:
  assumes "valid_type_code i (d_sigma d r b)"
  shows "code_certificates (i,d_sigma d r b) =
    certificate_components i (d_sigma d r b) (\<lambda>g ab. \<exists>a c. binder_certificate a_sigma code_certificates i d r b g ab a c)
      (product_certificate code_certificates i d r b)"
proof -
  let ?key = "(i,d_sigma d r b)"
  have dom: "type_dependency (i,d) ?key"
    using type_child.sigma_domain[OF assms] by (simp add: type_dependency_def)
  have cod: "type_dependency (i,e) ?key" if "code_values i d x x" "eval_exp b (extend_env r x) e" for x e
    using type_child.sigma_codomain[OF assms code_values_related[OF valid_sigma_code_domain[OF assms]] that]
    by (simp add: type_dependency_def)
  show ?thesis unfolding code_certificates_unfold[of ?key]
    by (simp add: certificate_step_def Let_def assms binder_certificate_children[OF dom cod]
        product_certificate_children[OF dom cod])
qed

lemma code_certificates_equation:
  assumes "valid_type_code i (d_eq d x y)"
  shows "code_certificates (i,d_eq d x y) =
    certificate_components i (d_eq d x y)
      (\<lambda>g ab. \<exists>a m n. equation_certificate code_certificates i d x y g ab a m n)
      (equality_certificate code_certificates i d x y)"
proof -
  have dep: "type_dependency (i,d) (i,d_eq d x y)"
    using type_child.eq_domain[OF assms] by (simp add: type_dependency_def)
  have eq: "equality_certificate (child_certificates (i,d_eq d x y)) i d x y =
    equality_certificate code_certificates i d x y"
    by (intro ext) (simp add: equality_certificate_def equation_certificate_def dep)
  have eq': "equation_certificate (child_certificates (i,d_eq d x y)) i d x y =
    equation_certificate code_certificates i d x y"
    by (intro ext) (simp add: equation_certificate_def dep)
  show ?thesis
    unfolding code_certificates_unfold[of "(i,d_eq d x y)"]
    by (simp add: certificate_step_def Let_def assms eq eq')
qed
lemma wf_exp_eq_type_chain:
  assumes g: "wf_ctx g" and ab: "wf_exp_eq g (a_typ i) a b" and bc: "wf_exp_eq g (a_typ j) b c"
  shows "wf_exp_eq g (a_typ (max i j)) a c"
  by (rule wf_exp_eq_trans[OF wf_exp_eq_cumulative[OF g ab max.cobounded1]
        wf_exp_eq_cumulative[OF g bc max.cobounded2]])

lemma represents_type_equal:
  assumes r: "represents read quote g (a_typ i) a" and b: "wf_exp g (a_typ j) b"
    and eq: "wf_exp_eq g (a_typ j) a b"
  shows "represents read quote g (a_typ (max i j)) b"
proof -
  have g: "wf_ctx g" by (rule wf_exp_context[OF b])
  have "wf_subtyp g (a_typ i) (a_typ (max i j))"
    using g by (cases "i < max i j")
      (auto intro: wf_subtyp_univ wf_subtyp_refl wf_exp_eq_refl wf_typ)
  from represents_subtype[OF r this wf_typ[OF g]] wf_exp_cumulative[OF g b max.cobounded2]
    wf_exp_eq_cumulative[OF g eq max.cobounded2] show ?thesis by (rule represents_equal_term)
qed

lemma binder_certificate_convert:
  assumes p: "binder_certificate make sub i d r b g ab a c"
    and t: "wf_exp g (a_typ j) ab'" and eq: "wf_exp_eq g (a_typ j) ab ab'"
  shows "binder_certificate make sub i d r b g ab' a c"
proof -
  from p obtain l where a: "wf_exp g (a_typ l) a" "wf_exp (a # g) (a_typ l) c"
    and ab: "wf_exp_eq g (a_typ l) ab (make a c)" unfolding binder_certificate_def by blast
  have gh: "wf_ctx g" by (rule wf_exp_context[OF t])
  have ga: "wf_ctx (a # g)" by (rule wf_exp_context[OF a(2)])
  from wf_exp_eq_type_chain[OF gh wf_exp_eq_sym[OF eq] ab]
    wf_exp_cumulative[OF gh a(1) max.cobounded2] wf_exp_cumulative[OF ga a(2) max.cobounded2] p
  show ?thesis unfolding binder_certificate_def by blast
qed

lemma equation_certificate_convert:
  assumes p: "equation_certificate sub i d x y g ab a m n"
    and t: "wf_exp g (a_typ j) ab'" and eq: "wf_exp_eq g (a_typ j) ab ab'"
  shows "equation_certificate sub i d x y g ab' a m n"
proof -
  from p obtain l where a: "wf_exp g (a_typ l) a" "wf_exp_eq g (a_typ l) ab (a_eq a m n)"
    unfolding equation_certificate_def by blast
  have g: "wf_ctx g" by (rule wf_exp_context[OF t])
  from p wf_exp_eq_type_chain[OF g wf_exp_eq_sym[OF eq] a(2)] wf_exp_cumulative[OF g a(1) max.cobounded2]
  show ?thesis unfolding equation_certificate_def by blast
qed

lemma certificate_components_convert:
  assumes t: "\<And>g a b j. P g a \<Longrightarrow> wf_exp g (a_typ j) b
    \<Longrightarrow> wf_exp_eq g (a_typ j) a b \<Longrightarrow> P g b"
    and v: "\<And>g a b m x j. Q g a m x \<Longrightarrow> wf_exp g (a_typ j) b
    \<Longrightarrow> wf_exp_eq g (a_typ j) a b \<Longrightarrow> Q g b m x"
    and b: "wf_exp g (a_typ j) b" and eq: "wf_exp_eq g (a_typ j) a b"
  shows "fst (certificate_components i d P Q) g a \<Longrightarrow> fst (certificate_components i d P Q) g b"
    and "snd (certificate_components i d P Q) g a m x \<Longrightarrow> snd (certificate_components i d P Q) g b m x"
  using assms unfolding certificate_components_def
  by (auto intro: represents_type_equal represents_convert convert_wf_exp convert_wf_exp_eq; blast)+

lemma certificate_constructor_conversion:
  assumes eq0: "\<exists>l. wf_exp_eq g (a_typ l) a c"
    and b: "wf_exp g (a_typ j) b" and eq: "wf_exp_eq g (a_typ j) a b"
  shows "\<exists>l. wf_exp_eq g (a_typ l) b c"
proof -
  from eq0 obtain l where "wf_exp_eq g (a_typ l) a c" by blast
  from wf_exp_eq_type_chain[OF wf_exp_context[OF b] wf_exp_eq_sym[OF eq] this]
  show ?thesis by blast
qed

lemma function_certificate_convert:
  "function_certificate sub i d r c g a m u \<Longrightarrow> wf_exp g (a_typ j) b \<Longrightarrow>
    wf_exp_eq g (a_typ j) a b \<Longrightarrow> function_certificate sub i d r c g b m u"
  unfolding function_certificate_def by (blast intro: binder_certificate_convert)

lemma product_certificate_convert:
  "product_certificate sub i d r c g a m u \<Longrightarrow> wf_exp g (a_typ j) b \<Longrightarrow>
    wf_exp_eq g (a_typ j) a b \<Longrightarrow> product_certificate sub i d r c g b m u"
  unfolding product_certificate_def by (blast intro: binder_certificate_convert)

lemma equality_certificate_convert:
  "equality_certificate sub i d x y g a m u \<Longrightarrow> wf_exp g (a_typ j) b \<Longrightarrow>
    wf_exp_eq g (a_typ j) a b \<Longrightarrow> equality_certificate sub i d x y g b m u"
  unfolding equality_certificate_def by (blast intro: equation_certificate_convert convert_wf_exp_eq represents_convert)

definition certificates_allow_conversion where
  "certificates_allow_conversion C \<longleftrightarrow>
    (\<forall>g a b j. wf_exp g (a_typ j) b \<longrightarrow> wf_exp_eq g (a_typ j) a b \<longrightarrow>
       (fst C g a \<longrightarrow> fst C g b) \<and> (\<forall>m u. snd C g a m u \<longrightarrow> snd C g b m u))"

lemma certificate_components_allow_conversion:
  assumes ty: "\<And>g a b j. P g a \<Longrightarrow> wf_exp g (a_typ j) b
    \<Longrightarrow> wf_exp_eq g (a_typ j) a b \<Longrightarrow> P g b"
    and va: "\<And>g a b m x j. Q g a m x \<Longrightarrow> wf_exp g (a_typ j) b
    \<Longrightarrow> wf_exp_eq g (a_typ j) a b \<Longrightarrow> Q g b m x"
  shows "certificates_allow_conversion (certificate_components i d P Q)"
  unfolding certificates_allow_conversion_def
proof (intro allI impI conjI)
  fix g a b j
  assume b: "wf_exp g (a_typ j) b" and eq: "wf_exp_eq g (a_typ j) a b"
    and x: "fst (certificate_components i d P Q) g a"
  show "fst (certificate_components i d P Q) g b"
    by (rule certificate_components_convert(1)[where P=P and Q=Q, OF _ _ b eq x])
      (rule ty, assumption+, rule va, assumption+)
next
  fix g a b j m u
  assume b: "wf_exp g (a_typ j) b" and eq: "wf_exp_eq g (a_typ j) a b"
    and x: "snd (certificate_components i d P Q) g a m u"
  show "snd (certificate_components i d P Q) g b m u"
    by (rule certificate_components_convert(2)[where P=P and Q=Q, OF _ _ b eq x])
      (rule ty, assumption+, rule va, assumption+)
qed

lemma code_certificates_allow_conversion:
  "certificates_allow_conversion (code_certificates (i,d))"
proof (cases "valid_type_code i d")
  case False
  then show ?thesis unfolding code_certificates_unfold[of "(i,d)"]
    by (simp add: certificate_step_def Let_def empty_certificate_def certificates_allow_conversion_def)
next
  case True
  note valid = this
  show ?thesis
  proof (cases d)
    case d_univ
    show ?thesis unfolding d_univ code_certificates_universe[OF valid[unfolded d_univ]]
      by (rule certificate_components_allow_conversion) (auto intro: certificate_constructor_conversion)
  next
    case d_nat
    show ?thesis unfolding d_nat code_certificates_nat
      by (rule certificate_components_allow_conversion) (auto intro: certificate_constructor_conversion)
  next
    case d_pi
    show ?thesis unfolding d_pi code_certificates_pi[OF valid[unfolded d_pi]]
      by (rule certificate_components_allow_conversion)
        (blast intro: binder_certificate_convert, rule function_certificate_convert)
  next
    case d_sigma
    show ?thesis unfolding d_sigma code_certificates_sigma[OF valid[unfolded d_sigma]]
      by (rule certificate_components_allow_conversion)
        (blast intro: binder_certificate_convert, rule product_certificate_convert)
  next
    case d_eq
    show ?thesis unfolding d_eq code_certificates_equation[OF valid[unfolded d_eq]]
      by (rule certificate_components_allow_conversion)
        (blast intro: equation_certificate_convert, rule equality_certificate_convert)
  next
    case d_neut
    show ?thesis unfolding d_neut code_certificates_neutral[OF valid[unfolded d_neut]]
      by (rule certificate_components_allow_conversion)
        (blast intro: represents_type_equal, blast intro: represents_convert)
  qed (use valid in \<open>auto simp: valid_type_code_def elim: semantic_type.cases\<close>)
qed

lemma certified_type_convert:
  "certified_type i d g a \<Longrightarrow> wf_exp g (a_typ j) b
    \<Longrightarrow> wf_exp_eq g (a_typ j) a b \<Longrightarrow> certified_type i d g b"
  using code_certificates_allow_conversion unfolding certificates_allow_conversion_def by blast

lemma certified_value_convert:
  "certified_value i d g a m u \<Longrightarrow> wf_exp g (a_typ j) b
    \<Longrightarrow> wf_exp_eq g (a_typ j) a b \<Longrightarrow> certified_value i d g b m u"
  using code_certificates_allow_conversion unfolding certificates_allow_conversion_def by blast

lemma certificate_components_equal_term:
  assumes "snd (certificate_components i d P Q) g a m u" "wf_exp g a n" "wf_exp_eq g a m n"
  shows "snd (certificate_components i d P Q) g a n u"
  using assms unfolding certificate_components_def
  by (auto intro: represents_equal_term; meson wf_exp_eq_sym wf_exp_eq_trans)

lemma certified_value_equal_term:
  assumes "certified_value i d g a m u" "wf_exp g a n" "wf_exp_eq g a m n"
  shows "certified_value i d g a n u"
  using assms unfolding code_certificates_unfold[of "(i,d)"]
  by (cases d; simp add: certificate_step_def Let_def empty_certificate_def split: if_splits;
      meson certificate_components_equal_term)

definition certificates_match where
  "certificates_match C D R \<longleftrightarrow> fst C = fst D \<and>
    (\<forall>g a m x y. R x y \<longrightarrow> (snd C g a m x \<longleftrightarrow> snd D g a m y))"

lemma matching_types:
  assumes "certificates_match C D R"
  shows "fst C = fst D"
  using assms unfolding certificates_match_def by blast

lemma matching_values:
  assumes "certificates_match C D R" "R x y"
  shows "(snd C g a m x \<longleftrightarrow> snd D g a m y)"
  using assms unfolding certificates_match_def by blast

lemma type_representation_agreement:
  assumes "type_agree d e"
  shows "type_represents j g a d \<longleftrightarrow> type_represents j g a e"
proof
  assume "type_represents j g a d"
  from represents_change_reader[OF this type_agreement_read[OF assms]]
  show "type_represents j g a e" .
next
  assume "type_represents j g a e"
  have "type_agree e d" using assms unfolding type_agree_def by blast
  from represents_change_reader[OF \<open>type_represents j g a e\<close> type_agreement_read[OF this]]
  show "type_represents j g a d" .
qed

lemma value_representation_agreement:
  assumes "value_agree d e x y"
  shows "value_represents g a m d x \<longleftrightarrow> value_represents g a m e y"
proof
  assume "value_represents g a m d x"
  from represents_change_reader[OF this value_agreement_read[OF assms]]
  show "value_represents g a m e y" .
next
  assume "value_represents g a m e y"
  have "value_agree e d y x" using assms unfolding value_agree_def by blast
  from represents_change_reader[OF \<open>value_represents g a m e y\<close> value_agreement_read[OF this]]
  show "value_represents g a m d x" .
qed

lemma neutral_representation_agreement:
  assumes "neutral_agree u v"
  shows "neutral_represents g a m u \<longleftrightarrow> neutral_represents g a m v"
proof
  assume "neutral_represents g a m u"
  from represents_change_reader[OF this neutral_agreement_read[OF assms]]
  show "neutral_represents g a m v" .
next
  assume "neutral_represents g a m v"
  have "neutral_agree v u" using assms unfolding neutral_agree_def by blast
  from represents_change_reader[OF \<open>neutral_represents g a m v\<close> neutral_agreement_read[OF this]]
  show "neutral_represents g a m u" .
qed

lemma certificate_components_match:
  assumes sem: "type_relation k d e R" and d: "valid_type_code i d" and e: "valid_type_code j e"
    and ty: "P = Q" and va: "\<And>g a m x y. R x y \<Longrightarrow> U g a m x = V g a m y"
  shows "certificates_match (certificate_components i d P U) (certificate_components j e Q V) R"
proof -
  note read = universe_readback[OF sem]
  have rel: "code_values i d = R" "code_values j e = R"
    by (rule related_code_values[OF sem d],
        rule related_code_values[OF type_relation_sym[OF sem] e])
  have rd: "type_represents l g a d = type_represents l g a e" for l g a
    by (rule type_representation_agreement[OF readback_domain[OF read]])
  have rv: "value_represents g a m d x = value_represents g a m e y" if "R x y" for g a m x y
    by (rule value_representation_agreement[OF readback_value[OF read that]])
  have rr: "R x x" "R y y" if "R x y" for x y
    using partial_equiv_refl[OF type_relation_per[OF sem] that] by blast+
  show ?thesis
    unfolding certificates_match_def certificate_components_def
    by (simp add: fun_eq_iff rel ty rd rv va rr)
qed

lemma same_child_value_certificates:
  assumes match: "certificates_match (code_certificates (i,d)) (code_certificates (j,e)) R"
    and d: "code_values i d = R"
  shows "certified_value i d g a m x \<Longrightarrow> certified_value j e g a m x"
  using matching_values[OF match] certified_value_properties(4)[where i=i and d=d] d by blast

lemma same_child_value_certificates_back:
  assumes match: "certificates_match (code_certificates (i,d)) (code_certificates (j,e)) R"
    and e: "code_values j e = R"
  shows "certified_value j e g a m x \<Longrightarrow> certified_value i d g a m x"
  using matching_values[OF match] certified_value_properties(4)[where i=j and d=e] e by blast

lemma related_pi_code_children:
  assumes valid: "valid_type_code i (d_pi d r b)"
    and xy: "code_values i d x y"
  obtains e e' where "eval_exp b (extend_env r x) e" "eval_exp b (extend_env r y) e'" "valid_type_code i e"
proof -
  obtain a R S where domain: "type_relation i d a R"
    and family: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
      eval_exp b (extend_env r y) c' \<and> type_relation i c c' (S x y)"
  proof (rule semantic_pi_leftE[OF code_values_related[OF valid]])
    fix a r' b' R S
    assume "d_pi d r b = d_pi a r' b'" "code_values i (d_pi d r b) = function_value R S" "type_relation i d a R"
      "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
        eval_exp b' (extend_env r' y) c' \<and> type_relation i c c' (S x y)"
    then show thesis by (intro that[where R=R and S=S]) auto
  qed
  from xy related_code_values[OF domain valid_pi_code_domain[OF valid]] have "R x y" by simp
  from family[OF this] obtain e e' where "eval_exp b (extend_env r x) e" "eval_exp b (extend_env r y) e'"
    "type_relation i e e' (S x y)" by blast
  from this(1,2) valid_code_left[OF this(3)] show thesis by (rule that)
qed

lemma related_sigma_code_children:
  assumes valid: "valid_type_code i (d_sigma d r b)"
    and xy: "code_values i d x y"
  obtains e e' where "eval_exp b (extend_env r x) e" "eval_exp b (extend_env r y) e'" "valid_type_code i e"
proof -
  obtain a R S where domain: "type_relation i d a R"
    and family: "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
      eval_exp b (extend_env r y) c' \<and> type_relation i c c' (S x y)"
  proof (rule semantic_sigma_leftE[OF code_values_related[OF valid]])
    fix a r' b' R S
    assume "d_sigma d r b = d_sigma a r' b'" "code_values i (d_sigma d r b) = pair_value R S" "type_relation i d a R"
      "\<And>x y. R x y \<Longrightarrow> \<exists>c c'. eval_exp b (extend_env r x) c \<and>
        eval_exp b' (extend_env r' y) c' \<and> type_relation i c c' (S x y)"
    then show thesis by (intro that[where R=R and S=S]) auto
  qed
  from xy related_code_values[OF domain valid_sigma_code_domain[OF valid]] have "R x y" by simp
  from family[OF this] obtain e e' where "eval_exp b (extend_env r x) e" "eval_exp b (extend_env r y) e'"
    "type_relation i e e' (S x y)" by blast
  from this(1,2) valid_code_left[OF this(3)] show thesis by (rule that)
qed

definition matching_families where
  "matching_families i j b r b' r' R S \<longleftrightarrow> (\<forall>x y. R x y \<longrightarrow>
    (\<exists>e e'. eval_exp b (extend_env r x) e \<and> eval_exp b' (extend_env r' y) e' \<and>
      certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x y)))"

lemma matching_familiesE:
  assumes "matching_families i j b r b' r' R S" "R x y"
  obtains e e' where "eval_exp b (extend_env r x) e" "eval_exp b' (extend_env r' y) e'"
    "certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x y)"
  using assms unfolding matching_families_def by blast

lemma eval_exp_witness:
  "eval_exp m r x \<Longrightarrow> (\<exists>y. eval_exp m r y \<and> P y) = P x"
  by (metis eval_unique(1))

lemma eval_app_witness:
  "eval_app m a x \<Longrightarrow> (\<exists>y. eval_app m a y \<and> P y) = P x"
  by (metis eval_unique(3))

lemma eval_fst_witness:
  "eval_fst m x \<Longrightarrow> (\<exists>y. eval_fst m y \<and> P y) = P x"
  by (metis eval_fst_unique)

lemma eval_snd_witness:
  "eval_snd m x \<Longrightarrow> (\<exists>y. eval_snd m y \<and> P y) = P x"
  by (metis eval_unique(4))

lemma matching_same_domain_cert:
  assumes match: "certificates_match (code_certificates (i,d)) (code_certificates (j,d')) R"
    and R: "code_values i d = R" "code_values j d' = R"
  shows "certified_value i d g a m x = certified_value j d' g a m x"
  using same_child_value_certificates[OF match R(1)] same_child_value_certificates_back[OF match R(2)] by blast

lemma binder_certificate_match:
  assumes cf: "matching_families i j b r b' r' R S"
    and D: "certificates_match (code_certificates (i,d)) (code_certificates (j,d')) R"
    and R: "code_values i d = R" "code_values j d' = R"
  shows "binder_certificate make code_certificates i d r b = binder_certificate make code_certificates j d' r' b'"
proof -
  have family: "(certified_value j d' h t n x \<longrightarrow> (\<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e h a)) =
    (certified_value j d' h t n x \<longrightarrow> (\<exists>e'. eval_exp b' (extend_env r' x) e' \<and> certified_type j e' h a))"
    for h a t n x
  proof (rule imp_cong[OF refl])
    assume that: "certified_value j d' h t n x"
    from certified_value_properties(4)[OF that] R(2) have "R x x" by simp
    obtain e e' where ev: "eval_exp b (extend_env r x) e" "eval_exp b' (extend_env r' x) e'"
      and match: "certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x x)"
      by (rule matching_familiesE[OF cf \<open>R x x\<close>]) (auto intro: that)
    from matching_types[OF match] show "(\<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e h a) =
      (\<exists>e'. eval_exp b' (extend_env r' x) e' \<and> certified_type j e' h a)"
      by (simp add: eval_exp_witness[OF ev(1)] eval_exp_witness[OF ev(2)])
  qed
  show ?thesis
    by (intro ext) (simp add: binder_certificate_def matching_types[OF D] matching_same_domain_cert[OF D R] family)
qed

lemma function_certificate_match:
  assumes cf: "matching_families i j b r b' r' R S"
    and D: "certificates_match (code_certificates (i,d)) (code_certificates (j,d')) R"
    and R: "code_values i d = R" "code_values j d' = R"
    and fg: "function_value R S f g"
  shows "function_certificate code_certificates i d r b h ab m f =
    function_certificate code_certificates j d' r' b' h ab m g"
proof -
  have family: "(certified_value j d' k t n x \<longrightarrow>
    (\<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app f x u \<and> certified_value i e k a l u)) =
    (certified_value j d' k t n x \<longrightarrow>
    (\<exists>e' v. eval_exp b' (extend_env r' x) e' \<and> eval_app g x v \<and> certified_value j e' k a l v))"
    for k a t n x l
  proof (rule imp_cong[OF refl])
    assume that: "certified_value j d' k t n x"
    from certified_value_properties(4)[OF that] R(2) have xx: "R x x" by simp
    from fg xx obtain u v where uv: "eval_app f x u" "eval_app g x v" "S x x u v"
      unfolding function_value_def by blast
    obtain e e' where ev: "eval_exp b (extend_env r x) e" "eval_exp b' (extend_env r' x) e'"
      and match: "certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x x)"
      by (rule matching_familiesE[OF cf xx]) (auto intro: that)
    from matching_values[OF match uv(3), of k a l]
    show "(\<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app f x u \<and> certified_value i e k a l u) =
      (\<exists>e' v. eval_exp b' (extend_env r' x) e' \<and> eval_app g x v \<and> certified_value j e' k a l v)"
      by (simp add: ex_simps(2) eval_exp_witness[OF ev(1)] eval_exp_witness[OF ev(2)] eval_app_witness[OF uv(1)] eval_app_witness[OF uv(2)])
  qed
  show ?thesis by (simp only: function_certificate_def binder_certificate_match[OF cf D R]
    matching_same_domain_cert[OF D R] family)
qed

lemma product_certificate_match:
  assumes cf: "matching_families i j b r b' r' R S"
    and D: "certificates_match (code_certificates (i,d)) (code_certificates (j,d')) R"
    and R: "code_values i d = R" "code_values j d' = R"
    and fg: "pair_value R S f g"
  shows "product_certificate code_certificates i d r b h ab m f =
    product_certificate code_certificates j d' r' b' h ab m g"
proof -
  from fg obtain x y u v where xy: "eval_fst f x" "eval_fst g y" "R x y"
    and uv: "eval_snd f u" "eval_snd g v" "S x y u v" unfolding pair_value_def by blast
  obtain e e' where ev: "eval_exp b (extend_env r x) e" "eval_exp b' (extend_env r' y) e'"
    and match: "certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x y)"
    by (rule matching_familiesE[OF cf xy(3)]) (auto intro: that)
  have observations: "(\<exists>x y e. eval_fst f x \<and> eval_snd f y \<and> eval_exp b (extend_env r x) e \<and>
    certified_value i d k a n x \<and> certified_value i e k c l y) =
    (\<exists>x y e. eval_fst g x \<and> eval_snd g y \<and> eval_exp b' (extend_env r' x) e \<and>
    certified_value j d' k a n x \<and> certified_value j e k c l y)" for k a n c l
    by (simp add: ex_simps(2) eval_fst_witness[OF xy(1)] eval_fst_witness[OF xy(2)]
      eval_snd_witness[OF uv(1)] eval_snd_witness[OF uv(2)] eval_exp_witness[OF ev(1)] eval_exp_witness[OF ev(2)]
      matching_values[OF D xy(3)] matching_values[OF match uv(3)])
  show ?thesis
    by (simp only: product_certificate_def binder_certificate_match[OF cf D R] observations)
qed

lemma equation_certificate_match:
  assumes "certificates_match (code_certificates (i,d)) (code_certificates (j,d')) R" "R x x'" "R y y'"
  shows "equation_certificate code_certificates i d x y =
    equation_certificate code_certificates j d' x' y'"
  by (intro ext) (simp add: equation_certificate_def matching_types[OF assms(1)]
      matching_values[OF assms(1,2)] matching_values[OF assms(1,3)])

lemma equality_certificate_match:
  assumes D: "certificates_match (code_certificates (i,d)) (code_certificates (j,d')) R"
    and xy: "R x x'" "R y y'" and uv: "equality_value R x y u v"
  shows "equality_certificate code_certificates i d x y g ab m u =
    equality_certificate code_certificates j d' x' y' g ab m v"
  using uv
proof cases
  case (eq_reflexive p qv)
  then have pq: "R p qv" by blast
  from eq_reflexive show ?thesis
    by (simp add: equality_certificate_def equation_certificate_match[OF D xy] matching_values[OF D pq])
next
  case eq_neutral
  then show ?thesis by (simp add: equality_certificate_def neutral_representation_agreement)
qed

definition child_certificates_coherent where
  "child_certificates_coherent key \<longleftrightarrow>
     (\<forall>p j e k R. type_dependency p key \<longrightarrow> type_relation k (snd p) e R
     \<longrightarrow> valid_type_code (fst p) (snd p) \<longrightarrow> valid_type_code j e
     \<longrightarrow> certificates_match (code_certificates p) (code_certificates (j,e)) R)"

lemma child_certificates_coherentD:
  assumes "child_certificates_coherent key" "type_dependency (i,d) key"
    "type_relation k d e R" "valid_type_code i d" "valid_type_code j e"
  shows "certificates_match (code_certificates (i,d)) (code_certificates (j,e)) R"
  using assms unfolding child_certificates_coherent_def by force

lemma certificates_match_pi:
  assumes dom: "type_relation k d d' R"
    and cod: "\<And>x y. R x y \<Longrightarrow> \<exists>e e'. eval_exp b (extend_env r x) e \<and>
      eval_exp b' (extend_env r' y) e' \<and> type_relation k e e' (S x y)"
    and valid: "valid_type_code i (d_pi d r b)" "valid_type_code j (d_pi d' r' b')"
    and IH: "child_certificates_coherent (i,d_pi d r b)"
  shows "certificates_match (code_certificates (i,d_pi d r b)) (code_certificates (j,d_pi d' r' b')) (function_value R S)"
proof -
  note d = valid_pi_code_domain[OF valid(1)]
  note d' = valid_pi_code_domain[OF valid(2)]
  have R: "code_values i d = R" "code_values j d' = R"
    by (rule related_code_values[OF dom d], rule related_code_values[OF type_relation_sym[OF dom] d'])
  have dep: "type_dependency (i,d) (i,d_pi d r b)"
    using type_child.pi_domain[OF valid(1)] by (simp add: type_dependency_def)
  note D = child_certificates_coherentD[OF IH dep dom d d']
  have family: "matching_families i j b r b' r' R S"
    unfolding matching_families_def
  proof (intro allI impI)
    fix x y assume xy: "R x y"
    from partial_equiv_refl[OF type_relation_per[OF dom] xy] R
    have self: "code_values i d x x" "code_values j d' y y" by simp_all
    obtain e e' where ee: "eval_exp b (extend_env r x) e" "eval_exp b' (extend_env r' y) e'"
      and T: "type_relation k e e' (S x y)" using cod[OF xy] by blast
    obtain e0 e1 where "eval_exp b (extend_env r x) e0" "eval_exp b (extend_env r x) e1" "valid_type_code i e0"
      by (rule related_pi_code_children[OF valid(1) self(1)]) (auto intro: that)
    with eval_unique(1)[OF ee(1) this(1)] have ve: "valid_type_code i e" by simp
    obtain e0 e1 where "eval_exp b' (extend_env r' y) e0" "eval_exp b' (extend_env r' y) e1" "valid_type_code j e0"
      by (rule related_pi_code_children[OF valid(2) self(2)]) (auto intro: that)
    with eval_unique(1)[OF ee(2) this(1)] have ve': "valid_type_code j e'" by simp
    have dec: "type_dependency (i,e) (i,d_pi d r b)"
      using type_child.pi_codomain[OF valid(1) code_values_related[OF d] self(1) ee(1)]
      by (simp add: type_dependency_def)
    from child_certificates_coherentD[OF IH dec T ve ve'] ee
    show "\<exists>e e'. eval_exp b (extend_env r x) e \<and> eval_exp b' (extend_env r' y) e' \<and>
        certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x y)" by blast
  qed
  show ?thesis unfolding code_certificates_pi[OF valid(1)] code_certificates_pi[OF valid(2)]
    by (rule certificate_components_match[OF semantic_type.sem_pi[OF dom cod] valid])
      (simp_all add: binder_certificate_match[OF family D R] function_certificate_match[OF family D R])
qed

lemma certificates_match_sigma:
  assumes dom: "type_relation k d d' R"
    and cod: "\<And>x y. R x y \<Longrightarrow> \<exists>e e'. eval_exp b (extend_env r x) e \<and>
      eval_exp b' (extend_env r' y) e' \<and> type_relation k e e' (S x y)"
    and valid: "valid_type_code i (d_sigma d r b)" "valid_type_code j (d_sigma d' r' b')"
    and IH: "child_certificates_coherent (i,d_sigma d r b)"
  shows "certificates_match (code_certificates (i,d_sigma d r b)) (code_certificates (j,d_sigma d' r' b')) (pair_value R S)"
proof -
  note d = valid_sigma_code_domain[OF valid(1)]
  note d' = valid_sigma_code_domain[OF valid(2)]
  have R: "code_values i d = R" "code_values j d' = R"
    by (rule related_code_values[OF dom d], rule related_code_values[OF type_relation_sym[OF dom] d'])
  have dep: "type_dependency (i,d) (i,d_sigma d r b)"
    using type_child.sigma_domain[OF valid(1)] by (simp add: type_dependency_def)
  note D = child_certificates_coherentD[OF IH dep dom d d']
  have family: "matching_families i j b r b' r' R S"
    unfolding matching_families_def
  proof (intro allI impI)
    fix x y assume xy: "R x y"
    from partial_equiv_refl[OF type_relation_per[OF dom] xy] R
    have self: "code_values i d x x" "code_values j d' y y" by simp_all
    obtain e e' where ee: "eval_exp b (extend_env r x) e" "eval_exp b' (extend_env r' y) e'"
      and T: "type_relation k e e' (S x y)" using cod[OF xy] by blast
    obtain e0 e1 where "eval_exp b (extend_env r x) e0" "eval_exp b (extend_env r x) e1" "valid_type_code i e0"
      by (rule related_sigma_code_children[OF valid(1) self(1)]) (auto intro: that)
    with eval_unique(1)[OF ee(1) this(1)] have ve: "valid_type_code i e" by simp
    obtain e0 e1 where "eval_exp b' (extend_env r' y) e0" "eval_exp b' (extend_env r' y) e1" "valid_type_code j e0"
      by (rule related_sigma_code_children[OF valid(2) self(2)]) (auto intro: that)
    with eval_unique(1)[OF ee(2) this(1)] have ve': "valid_type_code j e'" by simp
    have dec: "type_dependency (i,e) (i,d_sigma d r b)"
      using type_child.sigma_codomain[OF valid(1) code_values_related[OF d] self(1) ee(1)]
      by (simp add: type_dependency_def)
    from child_certificates_coherentD[OF IH dec T ve ve'] ee
    show "\<exists>e e'. eval_exp b (extend_env r x) e \<and> eval_exp b' (extend_env r' y) e' \<and>
        certificates_match (code_certificates (i,e)) (code_certificates (j,e')) (S x y)" by blast
  qed
  show ?thesis unfolding code_certificates_sigma[OF valid(1)] code_certificates_sigma[OF valid(2)]
    by (rule certificate_components_match[OF semantic_type.sem_sigma[OF dom cod] valid])
      (simp_all add: binder_certificate_match[OF family D R] product_certificate_match[OF family D R])
qed


lemma certificates_match_universe:
  assumes sem: "type_relation k (d_univ l) (d_univ l) R"
    and valid: "valid_type_code i (d_univ l)" "valid_type_code j (d_univ l)"
    and IH: "child_certificates_coherent (i,d_univ l)"
  shows "certificates_match (code_certificates (i,d_univ l)) (code_certificates (j,d_univ l)) R"
proof -
  from sem have k: "l < k" and R: "R = universe_chain k l"
    by (cases rule: semantic_type.cases; simp)+
  show ?thesis unfolding code_certificates_universe[OF valid(1)] code_certificates_universe[OF valid(2)]
  proof (rule certificate_components_match[OF sem valid refl])
    fix g a m x y assume "R x y"
    from this obtain S where T: "type_relation l x y S"
      unfolding R universe_chain_below[OF k] by blast
    have dep: "type_dependency (l,x) (i,d_univ l)"
      using valid_univ_code_level[OF valid(1)] by (simp add: type_dependency_def)
    from matching_types[OF child_certificates_coherentD[OF IH dep T valid_code_left[OF T] valid_code_right[OF T]]]
    show "certified_type l x g m = certified_type l y g m" by simp
  qed
qed

lemma certificates_match_nat:
  assumes sem: "type_relation k d_nat d_nat R"
    and valid: "valid_type_code i d_nat" "valid_type_code j d_nat"
  shows "certificates_match (code_certificates (i,d_nat)) (code_certificates (j,d_nat)) R"
proof -
  from sem have R: "R = nat_value" by (cases rule: semantic_type.cases) auto
  show ?thesis unfolding code_certificates_nat
    by (rule certificate_components_match[OF sem valid refl])
      (metis nat_value_sym natural_representation_stable R)
qed

lemma certificates_match_equations:
  assumes dom: "type_relation k d d' R" and xy: "R x x'" "R y y'"
    and valid: "valid_type_code i (d_eq d x y)" "valid_type_code j (d_eq d' x' y')"
    and IH: "child_certificates_coherent (i,d_eq d x y)"
  shows "certificates_match (code_certificates (i,d_eq d x y))
    (code_certificates (j,d_eq d' x' y')) (equality_value R x y)"
proof -
  from type_child.eq_domain[OF valid(1)] have dep: "type_dependency (i,d) (i,d_eq d x y)"
    by (simp add: type_dependency_def)
  note D = child_certificates_coherentD[OF IH dep dom valid_eq_code_domain[OF valid(1)] valid_eq_code_domain[OF valid(2)]]
  show ?thesis unfolding code_certificates_equation[OF valid(1)] code_certificates_equation[OF valid(2)]
    by (rule certificate_components_match[OF semantic_type.sem_eq[OF dom xy] valid])
      (simp_all add: equation_certificate_match[OF D xy] equality_certificate_match[OF D xy])
qed

lemma certificates_match_neutral:
  assumes "neutral_agree p qv"
    and valid: "valid_type_code i (d_neut a p)" "valid_type_code j (d_neut b qv)"
  shows "certificates_match (code_certificates (i,d_neut a p)) (code_certificates (j,d_neut b qv))
    (\<lambda>x y. \<exists>c d u v. x = d_neut c u \<and> y = d_neut d v \<and> neutral_agree u v)"
  unfolding code_certificates_neutral[OF valid(1)] code_certificates_neutral[OF valid(2)]
  by (rule certificate_components_match[OF semantic_type.sem_neutral[OF assms(1)] valid])
    (auto simp: neutral_representation_agreement[OF assms(1)] neutral_representation_agreement)

lemma code_certificates_coherent:
  assumes "type_relation k (snd key) e R" "valid_type_code (fst key) (snd key)" "valid_type_code j e"
  shows "certificates_match (code_certificates key) (code_certificates (j,e)) R"
proof -
  have all: "child_certificates_coherent key \<longrightarrow>
    (\<forall>j e k R. type_relation k (snd key) e R \<longrightarrow> valid_type_code (fst key) (snd key)
      \<longrightarrow> valid_type_code j e \<longrightarrow> certificates_match (code_certificates key) (code_certificates (j,e)) R)"
    for key
  proof (intro impI allI)
    fix j e k R
    assume child: "child_certificates_coherent key"
    assume data: "type_relation k (snd key) e R" "valid_type_code (fst key) (snd key)" "valid_type_code j e"
    obtain i d where key: "key = (i,d)" by (cases key) auto
    from data(1)[unfolded key, simplified]
    show "certificates_match (code_certificates key) (code_certificates (j,e)) R"
    proof (cases rule: semantic_type.cases)
      case (sem_universe l)
      from data(2,3) child sem_universe have valid: "valid_type_code i (d_univ l)" "valid_type_code j (d_univ l)"
        "child_certificates_coherent (i,d_univ l)" by (simp_all add: key)
      from certificates_match_universe[OF semantic_type.sem_universe[OF sem_universe(4)] valid] sem_universe
      show ?thesis by (simp add: key)
    next
      case sem_nat
      from data(2,3) sem_nat have valid: "valid_type_code i d_nat" "valid_type_code j d_nat" by (simp_all add: key)
      from certificates_match_nat[OF semantic_type.sem_nat valid] sem_nat
      show ?thesis by (simp add: key)
    next
      case sem_pi
      with data[unfolded key, simplified] child[unfolded key] show ?thesis unfolding key
        by (auto intro: certificates_match_pi)
    next
      case sem_sigma
      with data[unfolded key, simplified] child[unfolded key] show ?thesis unfolding key
        by (auto intro: certificates_match_sigma)
    next
      case sem_eq
      with data[unfolded key, simplified] child[unfolded key] show ?thesis unfolding key
        by (auto intro: certificates_match_equations)
    next
      case (sem_neutral p qv a b)
      from data(2,3) sem_neutral have valid: "valid_type_code i (d_neut a p)" "valid_type_code j (d_neut b qv)"
        by (simp_all add: key)
      from certificates_match_neutral[OF sem_neutral(4) valid] sem_neutral
      show ?thesis by (simp add: key)
    qed
  qed
  have "child_certificates_coherent key" for key
  proof (rule wfp_induct[OF type_dependency_well_founded])
    fix key
    assume IH: "\<forall>p. type_dependency p key \<longrightarrow> child_certificates_coherent p"
    show "child_certificates_coherent key"
      unfolding child_certificates_coherent_def
    proof (intro allI impI)
      fix p j e k R
      assume dep: "type_dependency p key" and sem: "type_relation k (snd p) e R"
        and vals: "valid_type_code (fst p) (snd p)" "valid_type_code j e"
      from IH dep have "child_certificates_coherent p" by blast
      with all[of p] sem vals show "certificates_match (code_certificates p) (code_certificates (j,e)) R" by blast
    qed
  qed
  with all assms show ?thesis by blast
qed

lemma certified_type_code_change:
  assumes ty: "certified_type i d g a" and sem: "type_relation k d e R"
    and e: "valid_type_code j e"
  shows "certified_type j e g a"
  using matching_types[OF code_certificates_coherent[where key="(i,d)", simplified, OF sem certified_type_valid[OF ty] e]] ty
  by simp

lemma certified_value_code_change:
  assumes v: "certified_value i d g a m x" and sem: "type_relation k d e R"
    and e: "valid_type_code j e" and xy: "R x y"
  shows "certified_value j e g a m y"
  using matching_values[OF code_certificates_coherent[where key="(i,d)", simplified, OF sem certified_value_properties(2)[OF v] e] xy]
    v by blast

lemma wf_sub_eq_lift_extend:
  assumes s: "wf_sub h g s" and t: "wf_sub k h t" and a: "wf_exp g (a_typ i) a"
    and n: "wf_exp k (a_sub (a_sub a s) t) n"
  shows "wf_sub_eq k (a # g) (a_compose (q s) (a_extend t n)) (a_extend (a_compose s t) n)"
proof -
  let ?a = "a_sub a s"
  let ?h = "?a # h"
  let ?e = "a_extend t n"
  let ?w = "a_compose s a_weaken"
  let ?v = "a_compose ?w ?e"
  let ?st = "a_compose s t"
  from wf_sub_contexts[OF s] wf_sub_contexts[OF t] have h: "wf_ctx h" and k: "wf_ctx k" by blast+
  have ah: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  have h': "wf_ctx ?h" by (rule wf_ctx_extend[OF h ah])
  have w: "wf_sub ?h h a_weaken" by (rule wf_sub_weaken[OF h'])
  have w': "wf_sub ?h g ?w" by (rule wf_sub_compose[OF w s])
  have e: "wf_sub k ?h ?e" by (rule wf_sub_extend[OF t ah n])
  have p: "wf_sub_eq k h (a_compose a_weaken ?e) t"
    by (rule wf_sub_eq_p_extend[OF t ah n])
  have veq: "wf_sub_eq k g ?v ?st"
    by (rule wf_sub_eq_trans[OF wf_sub_eq_compose_assoc[OF s w e]
          wf_sub_eq_compose_cong[OF p wf_sub_eq_refl[OF s]]])
  have we: "wf_exp ?h (a_typ i) (a_sub a ?w)" by (rule wf_exp_sub_universe[OF h' w' a])
  have wvar: "wf_exp ?h (a_sub a ?w) (a_var 0)"
    by (rule convert_wf_exp[OF wf_vlookup[OF h' ctx_lookup.here] we
          wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]])
  have v': "wf_sub k g ?v" by (rule wf_sub_compose[OF e w'])
  have av: "wf_exp k (a_typ i) (a_sub a ?v)" by (rule wf_exp_sub_universe[OF k v' a])
  have aeq: "wf_exp_eq k (a_typ i) (a_sub ?a t) (a_sub a ?v)"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t s a]]
          wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF v' veq wf_exp_eq_refl[OF a]]]])
  have vareq: "wf_exp_eq k (a_sub a ?v) (a_sub (a_var 0) ?e) n"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF t ah n] av aeq])
  from wf_sub_eq_extend_compose[OF w' a wvar e] wf_sub_eq_extend_cong[OF veq a vareq]
  show ?thesis unfolding q_def by (rule wf_sub_eq_trans)
qed

lemma wf_exp_eq_lift_extend:
  assumes s: "wf_sub h g s" and t: "wf_sub k h t" and a: "wf_exp g (a_typ i) a"
    and n: "wf_exp k (a_sub (a_sub a s) t) n" and b: "wf_exp (a # g) (a_typ j) b"
  shows "wf_exp_eq k (a_typ j) (a_sub (a_sub b (q s)) (a_extend t n))
    (a_sub b (a_extend (a_compose s t) n))"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have e: "wf_sub k (a_sub a s # h) (a_extend t n)"
    by (rule wf_sub_extend[OF t wf_exp_sub_universe[OF h s a] n])
  note q = wf_sub_lift[OF s a]
  from wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF e q b]]
    wf_exp_eq_sub_universe[OF wf_sub_compose[OF e q] wf_sub_eq_lift_extend[OF s t a n] wf_exp_eq_refl[OF b]]
  show ?thesis by (rule wf_exp_eq_trans)
qed

lemma weakening_type_cast:
  assumes s: "context_weakening g h s" and a: "wf_exp g (a_typ i) a"
    and eq: "wf_exp_eq g (a_typ i) c a"
  shows "wf_exp h (a_typ i) (a_sub a s)" "wf_exp_eq h (a_typ i) (a_sub c s) (a_sub a s)"
proof -
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  show "wf_exp h (a_typ i) (a_sub a s)" by (rule wf_exp_sub_universe[OF h sub a])
  show "wf_exp_eq h (a_typ i) (a_sub c s) (a_sub a s)" by (rule wf_exp_eq_sub_universe[OF sub wf_sub_eq_refl[OF sub] eq])
qed

lemma natural_representation_equal:
  assumes "natural_representation g m u" "wf_exp g a_nat n" "wf_exp_eq g a_nat m n"
  shows "natural_representation g n u"
  using assms(1)
proof cases
  case represent_zero
  with assms(2,3) show ?thesis by (metis natural_representation.represent_zero wf_exp_eq_sym wf_exp_eq_trans)
next
  case represent_succ
  with assms(2,3) show ?thesis by (metis natural_representation.represent_succ wf_exp_eq_sym wf_exp_eq_trans)
next
  case represent_neutral
  with assms(2,3) show ?thesis by (metis natural_representation.represent_neutral represents_equal_term)
qed

lemma natural_representation_weaken:
  assumes "natural_representation g m u" "context_weakening g h s"
  shows "natural_representation h (a_sub m s) u"
  using assms
proof (induction arbitrary: h s rule: natural_representation.induct)
  case (represent_zero g m)
  note s = context_weakening_sub[OF represent_zero.prems]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  note nat_eq = wf_exp_eq_nat_sub[OF s]
  from wf_exp_sub[OF s represent_zero.hyps(1)] have m: "wf_exp h (a_sub a_nat s) (a_sub m s)" .
  from wf_exp_eq_sub_cong[OF represent_zero.hyps(2) wf_sub_eq_refl[OF s]]
  have mz: "wf_exp_eq h (a_sub a_nat s) (a_sub m s) (a_sub a_zero s)" .
  show ?case
    by (rule natural_representation.represent_zero[OF convert_wf_exp[OF m wf_nat[OF h] nat_eq]
          wf_exp_eq_trans[OF convert_wf_exp_eq[OF mz wf_nat[OF h] nat_eq] wf_exp_eq_zero_sub[OF s]]])
next
  case (represent_succ g n u m)
  note s = context_weakening_sub[OF represent_succ.prems]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  note nat_eq = wf_exp_eq_nat_sub[OF s]
  from wf_exp_sub[OF s represent_succ.hyps(2)] have m: "wf_exp h (a_sub a_nat s) (a_sub m s)" .
  from wf_exp_eq_sub_cong[OF represent_succ.hyps(3) wf_sub_eq_refl[OF s]]
  have mn: "wf_exp_eq h (a_sub a_nat s) (a_sub m s) (a_sub (a_succ n) s)" .
  from natural_representation_readback[OF represent_succ.hyps(1)] have n: "wf_exp g a_nat n"
    unfolding represents_def by blast
  show ?case
    by (rule natural_representation.represent_succ[OF represent_succ.IH[OF represent_succ.prems]
          convert_wf_exp[OF m wf_nat[OF h] nat_eq]
          wf_exp_eq_trans[OF convert_wf_exp_eq[OF mn wf_nat[OF h] nat_eq] wf_exp_eq_succ_sub[OF s n]]])
next
  case represent_neutral
  note s = context_weakening_sub[OF represent_neutral.prems]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  from represents_convert[OF represents_weaken[OF represent_neutral.hyps represent_neutral.prems]
    wf_nat[OF h] wf_exp_eq_nat_sub[OF s]]
  show ?case by (rule natural_representation.represent_neutral)
qed

lemma wf_exp_eq_lift_instance:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a"
    and b: "wf_exp (a # g) (a_typ j) b" and n: "wf_exp h (a_sub a s) n"
  shows "wf_exp_eq h (a_typ j) (a_sub (a_sub b (q s)) (a_extend a_id n)) (a_sub b (a_extend s n))"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  note e = wf_sub_instantiate[OF wf_exp_sub_universe[OF h s a] n]
  note q = wf_sub_lift[OF s a]
  from wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF e q b]]
    wf_exp_eq_sub_universe[OF wf_sub_compose[OF e q] wf_sub_eq_lift_instantiate[OF s a n] wf_exp_eq_refl[OF b]]
  show ?thesis by (rule wf_exp_eq_trans)
qed

lemma wf_exp_eq_extend_argument:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ j) b"
    and n: "wf_exp h (a_sub a s) n" and e: "wf_exp_eq h (a_sub a s) n m"
  shows "wf_exp_eq h (a_typ j) (a_sub b (a_extend s n)) (a_sub b (a_extend s m))"
  by (rule wf_exp_eq_sub_universe[OF wf_sub_extend[OF s a n]
        wf_sub_eq_extend_cong[OF wf_sub_eq_refl[OF s] a e] wf_exp_eq_refl[OF b]])

lemma wf_exp_eq_nested_application:
  assumes s: "wf_sub h g s" and t: "wf_sub k h t" and a: "wf_exp g (a_typ i) a"
    and b: "wf_exp (a # g) (a_typ i) b" and m: "wf_exp g (a_pi a b) m"
    and n: "wf_exp k (a_sub a (a_compose s t)) n"
  shows "wf_exp k (a_sub b (a_extend (a_compose s t) n)) (a_app (a_sub (a_sub m s) t) n)"
    and "wf_exp_eq k (a_sub b (a_extend (a_compose s t) n))
      (a_app (a_sub m (a_compose s t)) n) (a_app (a_sub (a_sub m s) t) n)"
proof -
  let ?st = "a_compose s t"
  let ?a = "a_sub a ?st"
  let ?b = "a_sub b (q ?st)"
  let ?p = "a_pi ?a ?b"
  let ?l = "a_sub m ?st"
  let ?r = "a_sub (a_sub m s) t"
  let ?ty = "a_sub b (a_extend ?st n)"
  note st = wf_sub_compose[OF t s]
  from wf_sub_contexts[OF st] have k: "wf_ctx k" by blast
  note ta = wf_exp_sub_universe[OF k st a]
  note tb = wf_exp_sub_universe[OF wf_ctx_extend[OF k ta] wf_sub_lift[OF st a] b]
  note tp = wf_pi[OF ta tb]
  note pt = wf_exp_eq_pi_sub[OF st a b]
  note c = wf_exp_eq_compose_universe[OF t s wf_pi[OF a b]]
  have rt: "wf_exp k ?p ?r"
    by (rule convert_wf_exp[OF wf_exp_sub[OF t wf_exp_sub[OF s m]] tp wf_exp_eq_trans[OF wf_exp_eq_sym[OF c] pt]])
  have eq: "wf_exp_eq k ?p ?l ?r"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF t s m] tp pt])
  note dst = wf_exp_sub_universe[OF k wf_sub_extend[OF st a n] b]
  note cast = wf_exp_eq_lift_instance[OF st a b n]
  show "wf_exp k ?ty (a_app ?r n)" by (rule convert_wf_exp[OF wf_app[OF ta tb rt n] dst cast])
  show "wf_exp_eq k ?ty (a_app ?l n) (a_app ?r n)"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_app_cong[OF ta tb eq wf_exp_eq_refl[OF n]] dst cast])
qed

lemma wf_exp_eq_nested_projections:
  assumes s: "wf_sub h g s" and t: "wf_sub k h t" and a: "wf_exp g (a_typ i) a"
    and b: "wf_exp (a # g) (a_typ i) b" and m: "wf_exp g (a_sigma a b) m"
  shows "wf_exp k (a_sub a (a_compose s t)) (a_fst (a_sub (a_sub m s) t))"
    and "wf_exp_eq k (a_sub a (a_compose s t)) (a_fst (a_sub m (a_compose s t))) (a_fst (a_sub (a_sub m s) t))"
    and "wf_exp k (a_sub b (a_extend (a_compose s t) (a_fst (a_sub (a_sub m s) t)))) (a_snd (a_sub (a_sub m s) t))"
    and "wf_exp_eq k (a_sub b (a_extend (a_compose s t) (a_fst (a_sub m (a_compose s t)))))
      (a_snd (a_sub m (a_compose s t))) (a_snd (a_sub (a_sub m s) t))"
proof -
  let ?st = "a_compose s t"
  let ?a = "a_sub a ?st"
  let ?b = "a_sub b (q ?st)"
  let ?p = "a_sigma ?a ?b"
  let ?l = "a_sub m ?st"
  let ?r = "a_sub (a_sub m s) t"
  note st = wf_sub_compose[OF t s]
  from wf_sub_contexts[OF st] have k: "wf_ctx k" by blast
  note ta = wf_exp_sub_universe[OF k st a]
  note tb = wf_exp_sub_universe[OF wf_ctx_extend[OF k ta] wf_sub_lift[OF st a] b]
  note tp = wf_sigma[OF ta tb]
  note pt = wf_exp_eq_sigma_sub[OF st a b]
  note c = wf_exp_eq_compose_universe[OF t s wf_sigma[OF a b]]
  have rt: "wf_exp k ?p ?r"
    by (rule convert_wf_exp[OF wf_exp_sub[OF t wf_exp_sub[OF s m]] tp wf_exp_eq_trans[OF wf_exp_eq_sym[OF c] pt]])
  have lt: "wf_exp k ?p ?l" by (rule convert_wf_exp[OF wf_exp_sub[OF st m] tp pt])
  have eq: "wf_exp_eq k ?p ?l ?r"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF t s m] tp pt])
  have x: "wf_exp k ?a (a_fst ?l)" by (rule wf_fst[OF ta tb lt])
  have y: "wf_exp k ?a (a_fst ?r)" by (rule wf_fst[OF ta tb rt])
  show "wf_exp k ?a (a_fst ?r)" by (rule y)
  show "wf_exp_eq k ?a (a_fst ?l) (a_fst ?r)" by (rule wf_exp_eq_fst_cong[OF ta tb eq])
  show "wf_exp k (a_sub b (a_extend ?st (a_fst ?r))) (a_snd ?r)"
    by (rule convert_wf_exp[OF wf_snd[OF ta tb rt]
      wf_exp_sub_universe[OF k wf_sub_extend[OF st a y] b] wf_exp_eq_lift_instance[OF st a b y]])
  show "wf_exp_eq k (a_sub b (a_extend ?st (a_fst ?l))) (a_snd ?l) (a_snd ?r)"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_snd_cong[OF ta tb eq]
      wf_exp_sub_universe[OF k wf_sub_extend[OF st a x] b] wf_exp_eq_lift_instance[OF st a b x]])
qed

lemma certificate_components_weaken:
  assumes ty: "\<And>g h s a. context_weakening g h s \<Longrightarrow> P g a \<Longrightarrow> P h (a_sub a s)"
    and va: "\<And>g h s a m u. context_weakening g h s \<Longrightarrow> wf_exp g a m
        \<Longrightarrow> Q g a m u \<Longrightarrow> Q h (a_sub a s) (a_sub m s) u"
    and s: "context_weakening g h s"
  shows "fst (certificate_components i d P Q) g a \<Longrightarrow> fst (certificate_components i d P Q) h (a_sub a s)"
    and "snd (certificate_components i d P Q) g a m u \<Longrightarrow> snd (certificate_components i d P Q) h (a_sub a s) (a_sub m s) u"
proof -
  show "fst (certificate_components i d P Q) g a \<Longrightarrow> fst (certificate_components i d P Q) h (a_sub a s)"
    unfolding certificate_components_def using represents_type_weaken[OF _ s] ty[OF s] by auto
  note sub = context_weakening_sub[OF s]
  assume x: "snd (certificate_components i d P Q) g a m u"
  then obtain n where n: "wf_exp g a n" "wf_exp_eq g a m n" "Q g a n u"
    unfolding certificate_components_def by auto
  from x wf_exp_sub[OF sub n(1)] wf_exp_eq_sub_cong[OF n(2) wf_sub_eq_refl[OF sub]] va[OF s n(1,3)]
    represents_type_weaken[OF _ s] ty[OF s] represents_weaken[OF _ s]
  show "snd (certificate_components i d P Q) h (a_sub a s) (a_sub m s) u"
    unfolding certificate_components_def by auto
qed

lemma binder_certificate_weaken:
  assumes weaken: "\<And>g h s a. context_weakening g h s \<Longrightarrow>
      certified_type i d g a \<Longrightarrow> certified_type i d h (a_sub a s)"
    and law: "\<And>h g s j a c. wf_sub h g s \<Longrightarrow> wf_exp g (a_typ j) a
      \<Longrightarrow> wf_exp (a # g) (a_typ j) c
      \<Longrightarrow> wf_exp_eq h (a_typ j) (a_sub (make a c) s) (make (a_sub a s) (a_sub c (q s)))"
    and s: "context_weakening g h s"
    and src: "binder_certificate make code_certificates i d r b g ab a c"
  shows "binder_certificate make code_certificates i d r b h (a_sub ab s) (a_sub a s) (a_sub c (q s))"
proof -
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  from src obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (make a c)" and da: "certified_type i d g a"
    and family: "\<And>k t n x. context_weakening g k t \<Longrightarrow> certified_value i d k (a_sub a t) n x
      \<Longrightarrow> \<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e k (a_sub c (a_extend t n))"
    unfolding binder_certificate_def by blast
  let ?a = "a_sub a s"
  let ?c = "a_sub c (q s)"
  have as: "wf_exp h (a_typ j) ?a" by (rule wf_exp_sub_universe[OF h sub ac(1)])
  have cs: "wf_exp (?a # h) (a_typ j) ?c"
    by (rule wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)])
  have eqs: "wf_exp_eq h (a_typ j) (a_sub ab s) (make ?a ?c)"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF sub wf_sub_eq_refl[OF sub] eq] law[OF sub ac]])
  from as cs eqs have left: "\<exists>j. wf_exp h (a_typ j) ?a \<and> wf_exp (?a # h) (a_typ j) ?c \<and>
    wf_exp_eq h (a_typ j) (a_sub ab s) (make ?a ?c)" by blast
  have fam: "\<exists>e. eval_exp b (extend_env r x) e \<and>
    certified_type i e k (a_sub ?c (a_extend t n))"
    if t: "context_weakening h k t" and x: "certified_value i d k (a_sub ?a t) n x" for k t n x
  proof -
    note sub' = context_weakening_sub[OF t]
    note comp = wf_sub_compose[OF sub' sub]
    from wf_sub_contexts[OF sub'] have k: "wf_ctx k" by blast
    note cast = wf_exp_eq_compose_universe[OF sub' sub ac(1)]
    have arg: "certified_value i d k (a_sub a (a_compose s t)) n x"
      by (rule certified_value_convert[OF x wf_exp_sub_universe[OF k comp ac(1)] wf_exp_eq_sym[OF cast]])
    from family[OF context_weakening.weakening_compose[OF s t] arg]
    obtain e where ev: "eval_exp b (extend_env r x) e" and ce: "certified_type i e k (a_sub c (a_extend (a_compose s t) n))"
      by blast
    from certified_value_properties(3)[OF x] have n: "wf_exp k (a_sub ?a t) n" unfolding represents_def by blast
    have wc: "wf_exp k (a_typ j) (a_sub ?c (a_extend t n))"
      by (rule wf_exp_sub_universe[OF k wf_sub_extend[OF sub' as n] cs])
    from ev certified_type_convert[OF ce wc wf_exp_eq_sym[OF wf_exp_eq_lift_extend[OF sub sub' ac(1) n ac(2)]]]
    show ?thesis by blast
  qed
  from left weaken[OF s da] fam show ?thesis unfolding binder_certificate_def by blast
qed

lemma equation_certificate_weaken:
  assumes s: "context_weakening g h s"
    and ty: "\<And>a. certified_type i d g a \<Longrightarrow> certified_type i d h (a_sub a s)"
    and va: "\<And>a m v. certified_value i d g a m v \<Longrightarrow> certified_value i d h (a_sub a s) (a_sub m s) v"
    and eq: "equation_certificate code_certificates i d x y g ab a m n"
  shows "equation_certificate code_certificates i d x y h (a_sub ab s) (a_sub a s) (a_sub m s) (a_sub n s)"
proof -
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  from eq obtain j where a: "wf_exp g (a_typ j) a"
    and eq': "wf_exp_eq g (a_typ j) ab (a_eq a m n)"
    and ct: "certified_type i d g a" and cv: "certified_value i d g a m x" "certified_value i d g a n y"
    unfolding equation_certificate_def by blast
  from certified_value_properties(3)[OF cv(1)] certified_value_properties(3)[OF cv(2)]
  have mn: "wf_exp g a m" "wf_exp g a n" unfolding represents_def by blast+
  from wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF sub wf_sub_eq_refl[OF sub] eq']
    wf_exp_eq_eq_sub[OF sub a mn]] wf_exp_sub_universe[OF h sub a] ty[OF ct] va[OF cv(1)] va[OF cv(2)]
  show ?thesis unfolding equation_certificate_def by blast
qed

lemma function_certificate_weaken:
  assumes weaken: "\<And>g h s a. context_weakening g h s \<Longrightarrow>
      certified_type i d g a \<Longrightarrow> certified_type i d h (a_sub a s)"
    and s: "context_weakening g h s" and m: "wf_exp g ab m"
    and src: "function_certificate code_certificates i d r b g ab m v"
  shows "function_certificate code_certificates i d r b h (a_sub ab s) (a_sub m s) v"
proof -
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  from src obtain a c where bind: "binder_certificate a_pi code_certificates i d r b g ab a c"
    and act: "\<And>k t n x. context_weakening g k t \<Longrightarrow> certified_value i d k (a_sub a t) n x
       \<Longrightarrow> \<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app v x u \<and>
         certified_value i e k (a_sub c (a_extend t n)) (a_app (a_sub m t) n) u"
    unfolding function_certificate_def by blast
  from bind obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (a_pi a c)" unfolding binder_certificate_def by blast
  have shifted: "binder_certificate a_pi code_certificates i d r b h (a_sub ab s) (a_sub a s) (a_sub c (q s))"
    by (rule binder_certificate_weaken) (rule weaken, assumption+, rule wf_exp_eq_pi_sub, assumption+, rule s, rule bind)
  let ?a = "a_sub a s"
  let ?c = "a_sub c (q s)"
  have as: "wf_exp h (a_typ j) ?a" by (rule wf_exp_sub_universe[OF h sub ac(1)])
  have cs: "wf_exp (?a # h) (a_typ j) ?c"
    by (rule wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)])
  note fm = convert_wf_exp[OF m wf_pi[OF ac] eq]
  have step: "\<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app v x u \<and>
    certified_value i e k (a_sub ?c (a_extend t n)) (a_app (a_sub (a_sub m s) t) n) u"
    if t: "context_weakening h k t" and x: "certified_value i d k (a_sub ?a t) n x" for k t n x
  proof -
    note sub' = context_weakening_sub[OF t]
    note st = wf_sub_compose[OF sub' sub]
    from wf_sub_contexts[OF sub'] have k: "wf_ctx k" by blast
    note cast = wf_exp_eq_compose_universe[OF sub' sub ac(1)]
    have arg: "certified_value i d k (a_sub a (a_compose s t)) n x"
      by (rule certified_value_convert[OF x wf_exp_sub_universe[OF k st ac(1)] wf_exp_eq_sym[OF cast]])
    from act[OF context_weakening.weakening_compose[OF s t] arg]
    obtain e u where ev: "eval_exp b (extend_env r x) e" "eval_app v x u"
      and ce: "certified_value i e k (a_sub c (a_extend (a_compose s t) n)) (a_app (a_sub m (a_compose s t)) n) u"
      by blast
    from certified_value_properties(3)[OF arg] certified_value_properties(3)[OF x]
    have n: "wf_exp k (a_sub a (a_compose s t)) n" "wf_exp k (a_sub ?a t) n"
      unfolding represents_def by blast+
    note terms = wf_exp_eq_nested_application[OF sub sub' ac fm n(1)]
    have wc: "wf_exp k (a_typ j) (a_sub ?c (a_extend t n))"
      by (rule wf_exp_sub_universe[OF k wf_sub_extend[OF sub' as n(2)] cs])
    from ev certified_value_convert[OF certified_value_equal_term[OF ce terms] wc
      wf_exp_eq_sym[OF wf_exp_eq_lift_extend[OF sub sub' ac(1) n(2) ac(2)]]]
    show ?thesis by blast
  qed
  from shifted step show ?thesis unfolding function_certificate_def by blast
qed

lemma product_certificate_weaken:
  assumes weaken: "\<And>g h s a. context_weakening g h s \<Longrightarrow>
      certified_type i d g a \<Longrightarrow> certified_type i d h (a_sub a s)"
    and s: "context_weakening g h s" and m: "wf_exp g ab m"
    and src: "product_certificate code_certificates i d r b g ab m v"
  shows "product_certificate code_certificates i d r b h (a_sub ab s) (a_sub m s) v"
proof -
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  from src obtain a c where bind: "binder_certificate a_sigma code_certificates i d r b g ab a c"
    and act: "\<And>k t. context_weakening g k t \<Longrightarrow>
       \<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
         certified_value i d k (a_sub a t) (a_fst (a_sub m t)) x \<and>
         certified_value i e k (a_sub c (a_extend t (a_fst (a_sub m t)))) (a_snd (a_sub m t)) y"
    unfolding product_certificate_def by blast
  from bind obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (a_sigma a c)" unfolding binder_certificate_def by blast
  have shifted: "binder_certificate a_sigma code_certificates i d r b h (a_sub ab s) (a_sub a s) (a_sub c (q s))"
    by (rule binder_certificate_weaken) (rule weaken, assumption+, rule wf_exp_eq_sigma_sub, assumption+, rule s, rule bind)
  let ?a = "a_sub a s"
  let ?c = "a_sub c (q s)"
  have as: "wf_exp h (a_typ j) ?a" by (rule wf_exp_sub_universe[OF h sub ac(1)])
  have cs: "wf_exp (?a # h) (a_typ j) ?c"
    by (rule wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)])
  note pm = convert_wf_exp[OF m wf_sigma[OF ac] eq]
  have step: "\<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
    certified_value i d k (a_sub ?a t) (a_fst (a_sub (a_sub m s) t)) x \<and>
    certified_value i e k (a_sub ?c (a_extend t (a_fst (a_sub (a_sub m s) t)))) (a_snd (a_sub (a_sub m s) t)) y"
    if t: "context_weakening h k t" for k t
  proof -
    let ?st = "a_compose s t"
    let ?m = "a_sub m ?st"
    let ?m' = "a_sub (a_sub m s) t"
    note sub' = context_weakening_sub[OF t]
    note st = wf_sub_compose[OF sub' sub]
    from wf_sub_contexts[OF sub'] have k: "wf_ctx k" by blast
    from act[OF context_weakening.weakening_compose[OF s t]] obtain x y e where ev:
      "eval_fst v x" "eval_snd v y" "eval_exp b (extend_env r x) e"
      and x: "certified_value i d k (a_sub a ?st) (a_fst ?m) x"
      and y: "certified_value i e k (a_sub c (a_extend ?st (a_fst ?m))) (a_snd ?m) y" by blast
    note terms = wf_exp_eq_nested_projections[OF sub sub' ac pm]
    note cast = wf_exp_eq_compose_universe[OF sub' sub ac(1)]
    have ax: "wf_exp k (a_typ j) (a_sub ?a t)" by (rule wf_exp_sub_universe[OF k sub' as])
    have x': "certified_value i d k (a_sub ?a t) (a_fst ?m') x"
      by (rule certified_value_convert[OF certified_value_equal_term[OF x terms(1,2)] ax cast])
    from certified_value_properties(3)[OF x] have x0: "wf_exp k (a_sub a ?st) (a_fst ?m)" unfolding represents_def by blast
    have ty0: "wf_exp k (a_typ j) (a_sub c (a_extend ?st (a_fst ?m)))"
      by (rule wf_exp_sub_universe[OF k wf_sub_extend[OF st ac(1) x0] ac(2)])
    note eq0 = wf_exp_eq_extend_argument[OF st ac x0 terms(2)]
    note yterm = convert_wf_exp[OF terms(3) ty0 wf_exp_eq_sym[OF eq0]]
    from certified_value_properties(3)[OF x'] have x'wf: "wf_exp k (a_sub ?a t) (a_fst ?m')"
      unfolding represents_def by blast
    have ywf: "wf_exp k (a_typ j) (a_sub ?c (a_extend t (a_fst ?m')))"
      by (rule wf_exp_sub_universe[OF k wf_sub_extend[OF sub' as x'wf] cs])
    note fty = wf_exp_eq_lift_extend[OF sub sub' ac(1) x'wf ac(2)]
    have y': "certified_value i e k (a_sub ?c (a_extend t (a_fst ?m'))) (a_snd ?m') y"
      by (rule certified_value_convert[OF certified_value_equal_term[OF y yterm terms(4)] ywf
          wf_exp_eq_trans[OF eq0 wf_exp_eq_sym[OF fty]]])
    from ev x' y' show ?thesis by blast
  qed
  from shifted step show ?thesis unfolding product_certificate_def by blast
qed

lemma equation_code_values:
  assumes "valid_type_code i (d_eq d x y)"
  shows "code_values i (d_eq d x y) = equality_value (code_values i d) x y"
proof -
  from semantic_eq_leftE[OF code_values_related[OF assms]]
  obtain R where "type_relation i d d R" and
    "code_values i (d_eq d x y) = equality_value R x y" by auto
  from related_code_values[OF this(1) valid_eq_code_domain[OF assms]] this(2) show ?thesis by simp
qed

lemma equality_certificate_weaken:
  assumes s: "context_weakening g h s"
    and ty: "\<And>a. certified_type i d g a \<Longrightarrow> certified_type i d h (a_sub a s)"
    and va: "\<And>a m v. certified_value i d g a m v \<Longrightarrow> certified_value i d h (a_sub a s) (a_sub m s) v"
    and valid: "valid_type_code i (d_eq d x y)" and member: "code_values i (d_eq d x y) u u"
    and m: "wf_exp g ab m" and q: "equality_certificate code_certificates i d x y g ab m u"
  shows "equality_certificate code_certificates i d x y h (a_sub ab s) (a_sub m s) u"
proof -
  note sub = context_weakening_sub[OF s]
  from q show ?thesis unfolding equality_certificate_def
  proof (elim disjE)
    assume "\<exists>a l r n v. equation_certificate code_certificates i d x y g ab a l r \<and>
      u = d_refl v \<and> certified_value i d g a n v \<and> wf_exp_eq g ab m (a_refl a n)"
    then obtain a l r n v where eqc: "equation_certificate code_certificates i d x y g ab a l r"
      and u: "u = d_refl v" and cv: "certified_value i d g a n v"
      and eqm: "wf_exp_eq g ab m (a_refl a n)" by blast
    from eqc obtain j where a: "wf_exp g (a_typ j) a" and ab: "wf_exp_eq g (a_typ j) ab (a_eq a l r)"
      and lr: "certified_value i d g a l x" "certified_value i d g a r y" unfolding equation_certificate_def by blast
    have n: "wf_exp g a n" using certified_value_properties(3)[OF cv] unfolding represents_def by blast
    have vals: "code_values i d x v" "code_values i d y v"
      using member unfolding equation_code_values[OF valid] u by (simp_all add: equality_value_simps)
    note tr = code_values_related[OF valid_eq_code_domain[OF valid]]
    have eqs: "wf_exp_eq g a l n" "wf_exp_eq g a r n"
      using value_representations_equal[OF certified_value_properties(3)[OF lr(1)]
        certified_value_properties(3)[OF cv] readback_value[OF universe_readback[OF tr] vals(1)]]
        value_representations_equal[OF certified_value_properties(3)[OF lr(2)]
        certified_value_properties(3)[OF cv] readback_value[OF universe_readback[OF tr] vals(2)]]
        by blast+
    have raw: "wf_exp_eq g (a_typ j) ab (a_eq a n n)"
      by (rule wf_exp_eq_trans[OF ab wf_exp_eq_eq_cong[OF wf_exp_eq_refl[OF a] eqs]])
    from wf_exp_type_formed[OF m] obtain l where abty: "wf_exp g (a_typ l) ab" by blast
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    have eqty: "wf_exp_eq h (a_typ (max j l)) (a_sub (a_eq a n n) s) (a_sub ab s)"
      by (rule wf_exp_eq_cumulative[OF h wf_exp_eq_sub_universe[OF sub wf_sub_eq_refl[OF sub] wf_exp_eq_sym[OF raw]] max.cobounded1])
    have dst: "wf_exp h (a_typ (max j l)) (a_sub ab s)"
      by (rule wf_exp_cumulative[OF h wf_exp_sub_universe[OF h sub abty] max.cobounded2])
    have norm: "wf_exp_eq h (a_sub ab s) (a_sub (a_refl a n) s) (a_refl (a_sub a s) (a_sub n s))"
      by (rule convert_wf_exp_eq[OF wf_exp_eq_refl_sub[OF sub a n] dst eqty])
    have eqnorm: "wf_exp_eq h (a_sub ab s) (a_sub m s) (a_refl (a_sub a s) (a_sub n s))"
      by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_cong[OF eqm wf_sub_eq_refl[OF sub]] norm])
    from u equation_certificate_weaken[OF s ty va eqc] va[OF cv] eqnorm
    show "(\<exists>a l r n v. equation_certificate code_certificates i d x y h (a_sub ab s) a l r \<and>
      u = d_refl v \<and> certified_value i d h a n v \<and> wf_exp_eq h (a_sub ab s) (a_sub m s) (a_refl a n)) \<or>
      (\<exists>e qv. u = d_neut e qv \<and> neutral_represents h (a_sub ab s) (a_sub m s) qv)" by blast
  next
    assume "\<exists>e qv. u = d_neut e qv \<and> neutral_represents g ab m qv"
    then obtain e qv where "u = d_neut e qv" "neutral_represents g ab m qv" by blast
    from this(1) represents_weaken[OF this(2) s]
    show "(\<exists>a l r n v. equation_certificate code_certificates i d x y h (a_sub ab s) a l r \<and>
      u = d_refl v \<and> certified_value i d h a n v \<and> wf_exp_eq h (a_sub ab s) (a_sub m s) (a_refl a n)) \<or>
      (\<exists>e qv. u = d_neut e qv \<and> neutral_represents h (a_sub ab s) (a_sub m s) qv)" by blast
  qed
qed


definition certificates_preserved_by_weakening where
  "certificates_preserved_by_weakening C \<longleftrightarrow>
   (\<forall>g h s a. context_weakening g h s \<longrightarrow> (fst C g a \<longrightarrow> fst C h (a_sub a s)) \<and>
     (\<forall>m u. snd C g a m u \<longrightarrow> snd C h (a_sub a s) (a_sub m s) u))"

lemma certificates_preserved_by_weakeningI:
  assumes "\<And>g h s a. context_weakening g h s \<Longrightarrow> fst C g a \<Longrightarrow> fst C h (a_sub a s)"
    "\<And>g h s a m u. context_weakening g h s \<Longrightarrow> snd C g a m u \<Longrightarrow> snd C h (a_sub a s) (a_sub m s) u"
  shows "certificates_preserved_by_weakening C"
  using assms unfolding certificates_preserved_by_weakening_def by blast

lemma certificates_type_weakenD:
  assumes "certificates_preserved_by_weakening C" "context_weakening g h s" "fst C g a"
  shows "fst C h (a_sub a s)"
  using assms unfolding certificates_preserved_by_weakening_def by blast

lemma certificates_value_weakenD:
  assumes "certificates_preserved_by_weakening C" "context_weakening g h s" "snd C g a m u"
  shows "snd C h (a_sub a s) (a_sub m s) u"
  using assms unfolding certificates_preserved_by_weakening_def by blast

lemma certificate_components_weakening:
  assumes ty: "\<And>g h s a. context_weakening g h s \<Longrightarrow> P g a \<Longrightarrow> P h (a_sub a s)"
    and va: "\<And>g h s a m u. context_weakening g h s \<Longrightarrow> wf_exp g a m
        \<Longrightarrow> code_values i d u u \<Longrightarrow> Q g a m u \<Longrightarrow> Q h (a_sub a s) (a_sub m s) u"
  shows "certificates_preserved_by_weakening (certificate_components i d P Q)"
proof (rule certificates_preserved_by_weakeningI)
  fix g h s a assume "context_weakening g h s" "fst (certificate_components i d P Q) g a"
  with ty represents_type_weaken show "fst (certificate_components i d P Q) h (a_sub a s)"
    unfolding certificate_components_def by fastforce
next
  fix g h s a m u
  assume gh: "context_weakening g h s" and x: "snd (certificate_components i d P Q) g a m u"
  note sub = context_weakening_sub[OF gh]
  from x obtain n where n: "wf_exp g a n" "wf_exp_eq g a m n" "Q g a n u"
    and u: "code_values i d u u" unfolding certificate_components_def by auto
  from x wf_exp_sub[OF sub n(1)] wf_exp_eq_sub_cong[OF n(2) wf_sub_eq_refl[OF sub]] va[OF gh n(1) u n(3)]
    represents_type_weaken[OF _ gh] ty[OF gh] represents_weaken[OF _ gh]
  show "snd (certificate_components i d P Q) h (a_sub a s) (a_sub m s) u"
    unfolding certificate_components_def by (simp only: snd_conv) blast
qed

lemma weakening_equivalent_constant:
  assumes s: "context_weakening g h s" and eq: "wf_exp_eq g (a_typ i) a c"
    and c: "\<And>h g s. wf_sub h g s \<Longrightarrow> \<exists>j. wf_exp_eq h (a_typ j) (a_sub c s) c"
  shows "\<exists>j. wf_exp_eq h (a_typ j) (a_sub a s) c"
proof -
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  from c[OF sub] obtain j where cj: "wf_exp_eq h (a_typ j) (a_sub c s) c" by blast
  from wf_exp_eq_type_chain[OF h wf_exp_eq_sub_universe[OF sub wf_sub_eq_refl[OF sub] eq] cj]
  show ?thesis by blast
qed

lemma neutral_represents_universe_weaken:
  assumes "neutral_represents g (a_typ j) a p" "context_weakening g h s"
  shows "neutral_represents h (a_typ j) (a_sub a s) p"
proof -
  note sub = context_weakening_sub[OF assms(2)]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  show ?thesis by (rule represents_convert[OF represents_weaken[OF assms] wf_typ[OF h] wf_exp_eq_typ_sub[OF sub]])
qed

lemma code_certificates_weakening:
  "certificates_preserved_by_weakening (code_certificates key)"
proof (rule wfp_induct[OF type_dependency_well_founded])
  fix key
  assume IH: "\<forall>p. type_dependency p key \<longrightarrow> certificates_preserved_by_weakening (code_certificates p)"
  obtain i d where key: "key = (i,d)" by (cases key) auto
  show "certificates_preserved_by_weakening (code_certificates key)"
  proof (cases "valid_type_code i d")
    case False
    then show ?thesis unfolding key code_certificates_unfold[of "(i,d)"]
      by (simp add: certificate_step_def Let_def certificates_preserved_by_weakening_def empty_certificate_def)
  next
    case True
    note valid = this
    show ?thesis
    proof (cases d)
      case (d_univ j)
      have dep: "type_dependency (j,x) key" for x
        using valid_univ_code_level[OF valid[unfolded d_univ]] by (simp add: key d_univ type_dependency_def)
      from IH dep have ih: "certificates_preserved_by_weakening (code_certificates (j,x))" for x by blast
      show ?thesis unfolding key d_univ code_certificates_universe[OF valid[unfolded d_univ]]
      proof (rule certificate_components_weakening)
        fix g h s a assume "context_weakening g h s" "\<exists>l. wf_exp_eq g (a_typ l) a (a_typ j)"
        then show "\<exists>l. wf_exp_eq h (a_typ l) (a_sub a s) (a_typ j)"
          by (meson wf_exp_eq_typ_sub weakening_equivalent_constant)
      next
        fix g h s a m x assume "context_weakening g h s" "wf_exp g a m"
          "code_values i (d_univ j) x x" "certified_type j x g m"
        then show "certified_type j x h (a_sub m s)"
          by (meson certificates_type_weakenD[OF ih])
      qed
    next
      case d_nat
      show ?thesis unfolding key d_nat code_certificates_nat
      proof (rule certificate_components_weakening)
        fix g h s a assume "context_weakening g h s" "\<exists>l. wf_exp_eq g (a_typ l) a a_nat"
        then show "\<exists>l. wf_exp_eq h (a_typ l) (a_sub a s) a_nat"
          by (meson wf_exp_eq_nat_sub weakening_equivalent_constant)
      next
        fix g h s a m x assume "context_weakening g h s" "wf_exp g a m"
          "code_values i d_nat x x" "natural_representation g m x"
        then show "natural_representation h (a_sub m s) x" by (meson natural_representation_weaken)
      qed
    next
      case (d_pi a r b)
      from type_child.pi_domain[OF valid[unfolded d_pi]] have dep: "type_dependency (i,a) key"
        by (simp add: type_dependency_def key d_pi)
      from IH dep have ih: "certificates_preserved_by_weakening (code_certificates (i,a))" by blast
      note ty = certificates_type_weakenD[OF ih]
      show ?thesis unfolding key d_pi code_certificates_pi[OF valid[unfolded d_pi]]
      proof (rule certificate_components_weakening)
        fix g h s aa assume w: "context_weakening g h s"
          and "\<exists>c v. binder_certificate a_pi code_certificates i a r b g aa c v"
        then obtain c v where bind: "binder_certificate a_pi code_certificates i a r b g aa c v" by blast
        have shifted: "binder_certificate a_pi code_certificates i a r b h (a_sub aa s) (a_sub c s) (a_sub v (q s))"
          by (rule binder_certificate_weaken) (rule ty, assumption+, rule wf_exp_eq_pi_sub, assumption+, rule w, rule bind)
        then show "\<exists>c v. binder_certificate a_pi code_certificates i a r b h (a_sub aa s) c v" by blast
      next
        fix g h s aa m u assume w: "context_weakening g h s" and m: "wf_exp g aa m"
          and "code_values i (d_pi a r b) u u" and z: "function_certificate code_certificates i a r b g aa m u"
        show "function_certificate code_certificates i a r b h (a_sub aa s) (a_sub m s) u"
          by (rule function_certificate_weaken) (rule ty, assumption+, rule w, rule m, rule z)
      qed
    next
      case (d_sigma a r b)
      from type_child.sigma_domain[OF valid[unfolded d_sigma]] have dep: "type_dependency (i,a) key"
        by (simp add: type_dependency_def key d_sigma)
      from IH dep have ih: "certificates_preserved_by_weakening (code_certificates (i,a))" by blast
      note ty = certificates_type_weakenD[OF ih]
      show ?thesis unfolding key d_sigma code_certificates_sigma[OF valid[unfolded d_sigma]]
      proof (rule certificate_components_weakening)
        fix g h s aa assume w: "context_weakening g h s"
          and "\<exists>c v. binder_certificate a_sigma code_certificates i a r b g aa c v"
        then obtain c v where bind: "binder_certificate a_sigma code_certificates i a r b g aa c v" by blast
        have shifted: "binder_certificate a_sigma code_certificates i a r b h (a_sub aa s) (a_sub c s) (a_sub v (q s))"
          by (rule binder_certificate_weaken) (rule ty, assumption+, rule wf_exp_eq_sigma_sub, assumption+, rule w, rule bind)
        then show "\<exists>c v. binder_certificate a_sigma code_certificates i a r b h (a_sub aa s) c v" by blast
      next
        fix g h s aa m u assume w: "context_weakening g h s" and m: "wf_exp g aa m"
          and "code_values i (d_sigma a r b) u u" and z: "product_certificate code_certificates i a r b g aa m u"
        show "product_certificate code_certificates i a r b h (a_sub aa s) (a_sub m s) u"
          by (rule product_certificate_weaken) (rule ty, assumption+, rule w, rule m, rule z)
      qed
    next
      case (d_eq a x y)
      from type_child.eq_domain[OF valid[unfolded d_eq]] have dep: "type_dependency (i,a) key"
        by (simp add: type_dependency_def key d_eq)
      from IH dep have ih: "certificates_preserved_by_weakening (code_certificates (i,a))" by blast
      note ty = certificates_type_weakenD[OF ih]
      note va = certificates_value_weakenD[OF ih]
      show ?thesis unfolding key d_eq code_certificates_equation[OF valid[unfolded d_eq]]
        by (rule certificate_components_weakening)
          (meson equation_certificate_weaken[OF _ ty va],
           meson equality_certificate_weaken[OF _ ty va valid[unfolded d_eq]])
    next
      case (d_neut a p)
      show ?thesis unfolding key d_neut code_certificates_neutral[OF valid[unfolded d_neut]]
      proof (rule certificate_components_weakening)
        fix g h s a1 assume w: "context_weakening g h s" and "\<exists>l. neutral_represents g (a_typ l) a1 p"
        then obtain l where n: "neutral_represents g (a_typ l) a1 p" by blast
        from neutral_represents_universe_weaken[OF n w]
        show "\<exists>l. neutral_represents h (a_typ l) (a_sub a1 s) p" by blast
      next
        fix g h s aa m u
        assume w: "context_weakening g h s" and "wf_exp g aa m" "code_values i (d_neut a p) u u"
          and "\<exists>e qv. u = d_neut e qv \<and> neutral_represents g aa m qv"
        then obtain e qv where u: "u = d_neut e qv" and n: "neutral_represents g aa m qv" by blast
        from u represents_weaken[OF n w]
        show "\<exists>e qv. u = d_neut e qv \<and> neutral_represents h (a_sub aa s) (a_sub m s) qv" by blast
      qed
    qed (use valid in \<open>auto simp: valid_type_code_def elim: semantic_type.cases\<close>)
  qed
qed

lemma certified_type_weaken:
  "context_weakening g h s \<Longrightarrow> certified_type i d g a
    \<Longrightarrow> certified_type i d h (a_sub a s)"
  by (rule certificates_type_weakenD[OF code_certificates_weakening])

lemma certified_value_weaken:
  "context_weakening g h s \<Longrightarrow> certified_value i d g a m u
    \<Longrightarrow> certified_value i d h (a_sub a s) (a_sub m s) u"
  by (rule certificates_value_weakenD[OF code_certificates_weakening])


lemma represents_neutral_snd:
  assumes a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b"
    and pair: "neutral_represents g (a_sigma a b) m u"
  shows "neutral_represents g (a_sub b (a_extend a_id (a_fst m))) (a_snd m) (d_snd u)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  from pair a b show "wf_exp g (a_sub b (a_extend a_id (a_fst m))) (a_snd m)"
    unfolding represents_def by (meson wf_snd)
next
  fix h s w assume gh: "context_weakening g h s" and rd: "read_ne (length h) (d_snd u) w"
  from rd obtain w1 where wf: "w = ne_snd w1" and w1: "read_ne (length h) u w1"
    by (auto simp: read_constructor_simps)
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?ty = "a_sub (a_sub b (a_extend a_id (a_fst m))) s"
  let ?p = "a_sub m s"
  let ?l = "a_fst ?p"
  let ?r = "a_fst (ne_to_exp w1)"
  let ?k = "a_sub (a_fst m) s"
  note sub = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  have as: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h sub a])
  from wf_ctx_extend[OF h as] wf_sub_lift[OF sub a] b have bs: "wf_exp (?a # h) (a_typ i) ?b"
    by (rule wf_exp_sub_universe)
  from pair gh w1 have p: "wf_exp h (a_sub (a_sigma a b) s) (ne_to_exp w1)"
    "wf_exp_eq h (a_sub (a_sigma a b) s) ?p (ne_to_exp w1)" unfolding represents_def by blast+
  from pair have m: "wf_exp g (a_sigma a b) m" unfolding represents_def by blast
  note seq = wf_exp_eq_sigma_sub[OF sub a b]
  note c = wf_sigma[OF as bs]
  note peq = convert_wf_exp_eq[OF p(2) c seq]
  note p1 = convert_wf_exp[OF wf_exp_sub[OF sub m] c seq]
  note p2 = convert_wf_exp[OF p(1) c seq]
  note l = wf_fst[OF as bs p1]
  note orig = wf_fst[OF a b m]
  note xeq = wf_exp_eq_fst_cong[OF as bs peq]
  note rt = wf_exp_instantiate[OF as bs l]
  note ty = wf_exp_sub_universe[OF h sub wf_exp_instantiate[OF a b orig]]
  note inst_eq = wf_exp_eq_instantiate_argument[OF as bs l xeq]
  have argcast: "wf_exp_eq h (a_typ i) (a_sub b (a_extend s (a_fst (a_sub m s)))) ?ty"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_extend_argument[OF sub a b l wf_exp_eq_sym[OF wf_exp_eq_fst_sub[OF sub a b m]]]
          wf_exp_eq_instantiate_substitute[OF sub a b orig]])
  have rcast: "wf_exp_eq h (a_typ i) (a_sub ?b (a_extend a_id ?l)) ?ty"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_lift_instance[OF sub a b l] argcast])
  from convert_wf_exp[OF convert_wf_exp[OF wf_snd[OF as bs p2] rt wf_exp_eq_sym[OF inst_eq]] ty rcast] wf
  have wtyped: "wf_exp h ?ty (ne_to_exp w)" by simp
  have left: "wf_exp_eq h ?ty (a_sub (a_snd m) s) (a_snd ?p)"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_snd_sub[OF sub a b m] ty argcast])
  from wtyped wf wf_exp_eq_trans[OF left convert_wf_exp_eq[OF wf_exp_eq_snd_cong[OF as bs peq] ty rcast]]
  show "wf_exp h ?ty (ne_to_exp w) \<and> wf_exp_eq h ?ty (a_sub (a_snd m) s) (ne_to_exp w)" by simp
qed

lemma certified_type_intro:
  assumes "code_certificates (i,d) = certificate_components i d P Q"
    "type_represents j g a d" "P g a"
  shows "certified_type i d g a"
  using assms unfolding certificate_components_def by auto

lemma certified_value_intro:
  assumes eq: "code_certificates (i,d) = certificate_components i d P Q"
    and ty: "certified_type i d g a" and val: "value_represents g a m d u"
    and mem: "code_values i d u u" and own: "Q g a m u"
  shows "certified_value i d g a m u"
proof -
  from val have "wf_exp g a m" unfolding represents_def by blast
  from ty val mem own this wf_exp_eq_refl[OF this]
  show ?thesis unfolding eq certificate_components_def by auto
qed

lemma represents_convert_formed:
  assumes rep: "represents read norm g a m" and b: "\<exists>j. wf_exp g (a_typ j) b"
    and eq: "wf_exp_eq g (a_typ i) a b"
  shows "represents read norm g b m"
proof -
  from b obtain j where b: "wf_exp g (a_typ j) b" by blast
  from wf_exp_context[OF b] have g: "wf_ctx g" .
  from represents_convert[OF rep wf_exp_cumulative[OF g b max.cobounded2]
      wf_exp_eq_cumulative[OF g eq max.cobounded1]]
  show ?thesis .
qed

lemma universe_represents_cumulative:
  assumes rep: "represents read norm g (a_typ i) m" and le: "i \<le> j"
  shows "represents read norm g (a_typ j) m"
proof (cases "i = j")
  case True
  with rep show ?thesis by simp
next
  case False
  with le have "i < j" by simp
  moreover from rep have g: "wf_ctx g" unfolding represents_def by (meson wf_exp_context)
  ultimately show ?thesis by (meson wf_subtyp_univ wf_typ represents_subtype rep)
qed

lemma neutral_type_representation:
  "neutral_represents g (a_typ i) m p \<Longrightarrow> type_represents i g m (d_neut d p)"
  by (auto simp: represents_def read_constructor_simps)

lemma neutral_value_representation:
  "neutral_represents g a m p \<Longrightarrow> value_represents g a m (d_neut d qv) (d_neut e p)"
  by (auto simp: represents_def read_constructor_simps)

lemma neutral_code_value:
  "valid_type_code i d \<Longrightarrow> neutral_agree p p \<Longrightarrow>
    code_values i d (d_neut d p) (d_neut d p)"
  by (rule readback_reflect[OF universe_readback[OF code_values_related]])

definition certifies_neutrals where
  "certifies_neutrals kd \<longleftrightarrow>
    (\<forall>g a m p. fst (code_certificates kd) g a \<longrightarrow> neutral_represents g a m p \<longrightarrow>
      neutral_agree p p \<longrightarrow> snd (code_certificates kd) g a m (d_neut (snd kd) p))"

lemma certifies_neutralsD:
  assumes "certifies_neutrals (i,d)" "certified_type i d g a" "neutral_represents g a m p" "neutral_agree p p"
  shows "certified_value i d g a m (d_neut d p)"
  using assms unfolding certifies_neutrals_def by simp

lemma certified_fresh_argument:
  assumes ty: "certified_type i d g a" and s: "context_weakening g h s"
    and reflect: "certifies_neutrals (i,d)"
  shows "certified_value i d (a_sub a s # h) (a_sub a (a_compose s a_weaken)) (a_var 0)
    (d_neut d (d_var (length h)))"
proof -
  let ?h = "a_sub a s # h"
  note sub = context_weakening_sub[OF s]
  from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
  from certified_type_formed[OF ty] obtain j where a: "wf_exp g (a_typ j) a" by blast
  have hh: "wf_ctx ?h" by (rule wf_ctx_extend[OF h wf_exp_sub_universe[OF h sub a]])
  note w = context_weakening.weakening_step[OF hh]
  have nr: "neutral_represents ?h (a_sub (a_sub a s) a_weaken) (a_var 0) (d_var (length h))"
    using neutral_represents_var[OF ctx_lookup.here hh] by simp
  note sw = context_weakening.weakening_compose[OF s w]
  have t: "wf_exp ?h (a_typ j) (a_sub a (a_compose s a_weaken))"
    by (rule wf_exp_sub_universe[OF hh context_weakening_sub[OF sw] a])
  note eq = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF wf_sub_weaken[OF hh] sub a]]
  show ?thesis
    by (rule certifies_neutralsD[OF reflect certified_type_weaken[OF sw ty] represents_convert[OF nr t eq] neutral_agree_var])
qed

lemma certified_child_type_in_binder:
  assumes reflect: "certifies_neutrals (i,d)"
    and bind: "binder_certificate make code_certificates i d r b g ab a c"
    and s: "context_weakening g h s"
    and ev: "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e"
  shows "certified_type i e (a_sub a s # h) (a_sub c (q s))"
proof -
  from bind obtain j where a: "wf_exp g (a_typ j) a" and da: "certified_type i d g a"
    and cod: "\<And>h s n x. context_weakening g h s \<Longrightarrow> certified_value i d h (a_sub a s) n x
      \<Longrightarrow> \<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e h (a_sub c (a_extend s n))"
    unfolding binder_certificate_def by blast
  from wf_sub_contexts[OF context_weakening_sub[OF s]] have h: "wf_ctx h" by blast
  note wt = wf_exp_sub_universe[OF h context_weakening_sub[OF s] a]
  note ext = context_weakening.weakening_step[OF wf_ctx_extend[OF h wt]]
  from cod[OF context_weakening.weakening_compose[OF s ext] certified_fresh_argument[OF da s reflect]]
  obtain e' where "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e'"
    "certified_type i e' (a_sub a s # h) (a_sub c (a_extend (a_compose s a_weaken) (a_var 0)))" by blast
  from this(2) eval_unique(1)[OF ev this(1)] show ?thesis by (simp add: q_def)
qed

lemma certified_neutral_function:
  assumes ty: "certified_type i (d_pi d r b) g ab"
    and nr: "neutral_represents g ab m p" and pa: "neutral_agree p p"
    and child: "\<And>key. type_dependency key (i,d_pi d r b) \<Longrightarrow> certifies_neutrals key"
  shows "certified_value i (d_pi d r b) g ab m (d_neut (d_pi d r b) p)"
proof -
  let ?parent = "d_pi d r b"
  let ?v = "d_neut ?parent p"
  note valid = certified_type_valid[OF ty]
  note unfold = code_certificates_pi[OF valid]
  from ty obtain a c where bind: "binder_certificate a_pi code_certificates i d r b g ab a c"
    unfolding unfold certificate_components_def by auto
  from bind obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (a_pi a c)" and A: "certified_type i d g a"
    and f: "\<And>h s n x. context_weakening g h s \<Longrightarrow> certified_value i d h (a_sub a s) n x
      \<Longrightarrow> \<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e h (a_sub c (a_extend s n))"
    unfolding binder_certificate_def by blast
  note rep = represents_convert[OF nr wf_pi[OF ac] eq]
  have m: "wf_exp g (a_pi a c) m" using rep unfolding represents_def by blast
  have obs: "\<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app ?v x u \<and>
      certified_value i e h (a_sub c (a_extend s n)) (a_app (a_sub m s) n) u"
    if s: "context_weakening g h s" and x: "certified_value i d h (a_sub a s) n x" for h s n x
  proof -
    from f[OF s x] obtain e where e: "eval_exp b (extend_env r x) e"
      and ce: "certified_type i e h (a_sub c (a_extend s n))" by blast
    note sub = context_weakening_sub[OF s]
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    note as = wf_exp_sub_universe[OF h sub ac(1)]
    note bs = wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)]
    have we: "neutral_represents h (a_pi (a_sub a s) (a_sub c (q s))) (a_sub m s) p"
      by (rule represents_convert[OF represents_weaken[OF rep s] wf_pi[OF as bs] wf_exp_eq_pi_sub[OF sub ac]])
    note ar = certified_value_properties(3)[OF x]
    from ar have n: "wf_exp h (a_sub a s) n" unfolding represents_def by blast
    let ?p = "d_app p (d_dom d x)"
    let ?c = "a_sub c (a_extend s n)"
    have nr': "neutral_represents h ?c (a_app (a_sub m s) n) ?p"
      by (rule represents_convert[OF represents_neutral_application[OF as bs we ar]
          wf_exp_sub_universe[OF h wf_sub_extend[OF sub ac(1) n] ac(2)] wf_exp_eq_lift_instance[OF sub ac n]])
    note dx = certified_value_properties(4)[OF x]
    note dd = code_values_related[OF valid_pi_code_domain[OF valid]]
    have total: "neutral_agree ?p ?p" by (rule neutral_agree_app[OF pa readback_value[OF universe_readback[OF dd] dx]])
    have dep: "type_dependency (i,e) (i,?parent)"
      using type_child.pi_codomain[OF valid dd dx e] by (simp add: type_dependency_def)
    from certifies_neutralsD[OF child[OF dep] ce nr' total] eval_app_neut[OF e] e show ?thesis by blast
  qed
  from certified_type_representation[OF A] obtain l where dom: "type_represents l g a d" .
  from wf_exp_context[OF ac(2)] have g': "wf_ctx (a # g)" .
  have body: "value_represents (a_sub a s # h) (a_sub c (q s))
      (a_app (a_sub (a_sub m s) a_weaken) (a_var 0)) e u"
    if s: "context_weakening g h s" and ev: "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e"
      "eval_app ?v (d_neut d (d_var (length h))) u" for h s e u
  proof -
    let ?a = "a_sub a s"
    let ?h = "?a # h"
    let ?st = "a_compose s a_weaken"
    note sub = context_weakening_sub[OF s]
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    note as = wf_exp_sub_universe[OF h sub ac(1)]
    note hw = wf_ctx_extend[OF h as]
    note w = context_weakening.weakening_step[OF hw]
    have dep: "type_dependency (i,d) (i,?parent)" using type_child.pi_domain[OF valid] by (simp add: type_dependency_def)
    from certified_fresh_argument[OF A s child[OF dep]]
    have x: "certified_value i d ?h (a_sub a ?st) (a_var 0) (d_neut d (d_var (length h)))" .
    from obs[OF context_weakening.weakening_compose[OF s w] x]
    obtain e' u' where ev': "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e'"
      "eval_app ?v (d_neut d (d_var (length h))) u'"
      and res: "certified_value i e' ?h (a_sub c (q s)) (a_app (a_sub m ?st) (a_var 0)) u'"
      by (auto simp: q_def)
    from certified_value_properties(3)[OF x] have var: "wf_exp ?h (a_sub a ?st) (a_var 0)" unfolding represents_def by blast
    note eqterms = wf_exp_eq_nested_application[OF sub context_weakening_sub[OF w] ac m var]
    from certified_value_properties(3)[OF certified_value_equal_term[OF res eqterms[folded q_def]]]
      eval_unique(1)[OF ev(1) ev'(1)] eval_unique(3)[OF ev(2) ev'(2)] show ?thesis by simp
  qed
  have "value_represents g (a_pi a c) m ?parent ?v"
    by (rule represents_fn[OF universe_represents_cumulative[OF dom max.cobounded1]
      wf_exp_cumulative[OF g' ac(2) max.cobounded2] m body])
  from represents_convert_formed[OF this certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]]
  have vr: "value_represents g ab m ?parent ?v" .
  have funrep: "function_certificate code_certificates i d r b g ab m ?v"
    using bind obs unfolding function_certificate_def by blast
  show ?thesis by (rule certified_value_intro[OF unfold ty vr neutral_code_value[OF valid pa] funrep])
qed

lemma represents_pair_general:
  assumes dom: "type_represents i g a d"
    and cod: "wf_exp (a # g) (a_typ i) b"
    and m: "wf_exp g (a_sigma a b) m"
    and family: "\<And>h s e. context_weakening g h s
      \<Longrightarrow> eval_exp c (extend_env r (d_neut d (d_var (length h)))) e
      \<Longrightarrow> \<exists>j. type_represents j (a_sub a s # h) (a_sub b (q s)) e"
    and components: "\<And>h s u z e. context_weakening g h s
      \<Longrightarrow> eval_fst v u \<Longrightarrow> eval_snd v z \<Longrightarrow> eval_exp c (extend_env r u) e
      \<Longrightarrow> value_represents h (a_sub a s) (a_fst (a_sub m s)) d u \<and>
        value_represents h (a_sub (a_sub b (q s)) (a_extend a_id (a_fst (a_sub m s))))
          (a_snd (a_sub m s)) e z"
  shows "value_represents g (a_sigma a b) m (d_sigma d r c) v"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  show "wf_exp g (a_sigma a b) m" by (rule m)
next
  fix h s w
  assume gh: "context_weakening g h s" and rd: "read_nf (length h) (d_dom (d_sigma d r c) v) w"
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?m = "a_sub m s"
  let ?ty = "a_sub (a_sigma a b) s"
  let ?x = "a_fst ?m"
  let ?y = "a_snd ?m"
  from rd obtain t q x y v1 v2 e0 e where w: "w = nf_pair x t y q"
    and t: "read_typ (length h) d t"
    and q: "eval_exp c (extend_env r (d_neut d (d_var (length h)))) e0" "read_typ (Suc (length h)) e0 q"
    and ev: "eval_fst v v1" "eval_snd v v2" "eval_exp c (extend_env r v1) e"
    and xy: "read_nf (length h) (d_dom d v1) x" "read_nf (length h) (d_dom e v2) y"
    by (auto simp: read_constructor_simps)
  from dom have a: "wf_exp g (a_typ i) a" unfolding represents_def by blast
  note s = context_weakening_sub[OF gh]
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  have as_i: "wf_exp h (a_typ i) ?a" by (rule wf_exp_sub_universe[OF h s a])
  from wf_ctx_extend[OF h as_i] wf_sub_lift[OF s a] cod have bs_i: "wf_exp (?a # h) (a_typ i) ?b"
    by (rule wf_exp_sub_universe)
  from family[OF gh q(1)] obtain j where body: "type_represents j (?a # h) ?b e0" by blast
  let ?k = "max i j"
  from wf_exp_cumulative[OF h as_i max.cobounded1]
  have as: "wf_exp h (a_typ ?k) ?a" .
  from wf_exp_cumulative[OF wf_ctx_extend[OF h as_i] bs_i max.cobounded1]
  have bs: "wf_exp (?a # h) (a_typ ?k) ?b" .
  from represents_readback[OF represents_type_weaken[OF universe_represents_cumulative[OF dom max.cobounded1] gh] t]
  have t: "wf_exp h (a_typ ?k) (nf_to_exp t)" "wf_exp_eq h (a_typ ?k) ?a (nf_to_exp t)" by blast+
  from represents_readback[OF universe_represents_cumulative[OF body max.cobounded2]] q(2)
  have q: "wf_exp (?a # h) (a_typ ?k) (nf_to_exp q)"
    "wf_exp_eq (?a # h) (a_typ ?k) ?b (nf_to_exp q)" by simp_all
  from components[OF gh ev] have comp:
      "value_represents h ?a ?x d v1"
      "value_represents h (a_sub ?b (a_extend a_id ?x)) ?y e v2" by blast+
  from represents_readback[OF comp(1) xy(1)] have x: "wf_exp h ?a (nf_to_exp x)"
    "wf_exp_eq h ?a ?x (nf_to_exp x)" by blast+
  from represents_readback[OF comp(2) xy(2)] have y: "wf_exp h (a_sub ?b (a_extend a_id ?x)) (nf_to_exp y)"
    "wf_exp_eq h (a_sub ?b (a_extend a_id ?x)) ?y (nf_to_exp y)" by blast+
  from comp(1) have fst: "wf_exp h ?a ?x" unfolding represents_def by blast
  note sx = wf_sub_instantiate[OF as x(1)]
  have sy: "wf_exp_eq h (a_typ ?k) (a_sub ?b (a_extend a_id ?x)) (a_sub (nf_to_exp q) (a_extend a_id (nf_to_exp x)))"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_instantiate_argument[OF as bs fst x(2)]
          wf_exp_eq_sub_universe[OF sx wf_sub_eq_refl[OF sx] q(2)]])
  have qn: "wf_exp (nf_to_exp t # h) (a_typ ?k) (nf_to_exp q)"
    by (rule wf_exp_change_domain[OF as t q(1)])
  note xn = convert_wf_exp[OF x(1) t]
  note yn = convert_wf_exp[OF y(1) wf_exp_instantiate[OF t(1) qn xn] sy]
  from wf_pair[OF t(1) qn xn yn] w
  have norm: "wf_exp h (a_sigma (nf_to_exp t) (nf_to_exp q)) (nf_to_exp w)" by simp
  note cast = wf_exp_eq_sigma_sub[OF s a cod]
  have src: "wf_exp h (a_typ i) ?ty" by (rule wf_exp_sub_universe[OF h s wf_sigma[OF a cod]])
  have mid: "wf_exp h (a_typ ?k) (a_sigma ?a ?b)" by (rule wf_sigma[OF as bs])
  have ms: "wf_exp h (a_sigma ?a ?b) ?m" by (rule convert_wf_exp[OF wf_exp_sub[OF s m] mid wf_exp_eq_cumulative[OF h cast max.cobounded1]])
  note eta = wf_exp_eq_sigma_eta[OF as bs ms]
  note congr = wf_exp_eq_pair_cong[OF as t(2) q(2) x(2) y(2)]
  from wf_exp_eq_trans[OF eta congr] w have eq: "wf_exp_eq h (a_sigma ?a ?b) ?m (nf_to_exp w)" by simp
  note sig = wf_exp_eq_sigma_cong[OF as t(2) q(2)]
  from convert_wf_exp[OF convert_wf_exp[OF norm mid wf_exp_eq_sym[OF sig]] src wf_exp_eq_sym[OF cast]]
    convert_wf_exp_eq[OF eq src wf_exp_eq_sym[OF cast]]
  show "wf_exp h ?ty (nf_to_exp w) \<and> wf_exp_eq h ?ty ?m (nf_to_exp w)" by blast
qed

lemma certified_neutral_universe:
  assumes ty: "certified_type i (d_univ j) g a" and nr: "neutral_represents g a m p" and pa: "neutral_agree p p"
  shows "certified_value i (d_univ j) g a m (d_neut (d_univ j) p)"
proof -
  note valid = certified_type_valid[OF ty]
  note univ = code_certificates_universe[OF valid]
  let ?u = "d_neut (d_univ j) p"
  from ty obtain l where eq: "wf_exp_eq g (a_typ l) a (a_typ j)" unfolding univ certificate_components_def by auto
  from nr have g: "wf_ctx g" unfolding represents_def by (meson wf_exp_context)
  have n: "neutral_represents g (a_typ j) m p"
    by (rule represents_convert_formed[OF nr _ eq]) (meson wf_typ[OF g])
  have tr: "type_represents j g m ?u" by (rule neutral_type_representation[OF n])
  have "valid_type_code j ?u" unfolding valid_type_code_def using semantic_type.sem_neutral[OF pa] by blast
  note code = code_certificates_neutral[OF this]
  have t: "certified_type j ?u g m" by (rule certified_type_intro[OF code tr]) (use n in blast)
  have vr: "value_represents g a m (d_univ j) ?u"
    by (rule represents_convert_formed[OF represents_type_value[THEN iffD1, OF tr]
          certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]])
  show ?thesis by (rule certified_value_intro[OF univ ty vr neutral_code_value[OF valid pa] t])
qed

lemma certified_neutral_natural:
  assumes ty: "certified_type i d_nat g a" and nr: "neutral_represents g a m p" and pa: "neutral_agree p p"
  shows "certified_value i d_nat g a m (d_neut d_nat p)"
proof -
  note valid = certified_type_valid[OF ty]
  from ty obtain l where eq: "wf_exp_eq g (a_typ l) a a_nat"
    unfolding code_certificates_nat certificate_components_def by auto
  from nr have g: "wf_ctx g" unfolding represents_def by (meson wf_exp_context)
  have nr': "neutral_represents g a_nat m p"
    by (rule represents_convert_formed[OF nr _ eq]) (meson wf_nat[OF g])
  note val = natural_representation.represent_neutral[OF nr', of d_nat]
  note vr = represents_convert_formed[OF natural_representation_readback[OF val]
    certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]]
  show ?thesis by (rule certified_value_intro[OF code_certificates_nat ty vr neutral_code_value[OF valid pa] val])
qed

lemma certified_neutral_equality:
  assumes ty: "certified_type i (d_eq d x y) g a" and nr: "neutral_represents g a m p" and pa: "neutral_agree p p"
  shows "certified_value i (d_eq d x y) g a m (d_neut (d_eq d x y) p)"
proof -
  note valid = certified_type_valid[OF ty]
  from nr have obs: "equality_certificate code_certificates i d x y g a m (d_neut (d_eq d x y) p)"
    unfolding equality_certificate_def by blast
  show ?thesis by (rule certified_value_intro[OF code_certificates_equation[OF valid] ty
    represents_neutral_eq[OF nr] neutral_code_value[OF valid pa] obs])
qed

lemma certified_neutral_base:
  assumes ty: "certified_type i (d_neut d u) g a" and nr: "neutral_represents g a m p" and pa: "neutral_agree p p"
  shows "certified_value i (d_neut d u) g a m (d_neut (d_neut d u) p)"
proof -
  note valid = certified_type_valid[OF ty]
  from nr have obs: "\<exists>e qv. d_neut (d_neut d u) p = d_neut e qv \<and> neutral_represents g a m qv" by blast
  show ?thesis by (rule certified_value_intro[OF code_certificates_neutral[OF valid] ty
    neutral_value_representation[OF nr] neutral_code_value[OF valid pa] obs])
qed


lemma certified_neutral_product:
  assumes ty: "certified_type i (d_sigma d r b) g ab"
    and nr: "neutral_represents g ab m p" and pa: "neutral_agree p p"
    and child: "\<And>key. type_dependency key (i,d_sigma d r b) \<Longrightarrow> certifies_neutrals key"
  shows "certified_value i (d_sigma d r b) g ab m (d_neut (d_sigma d r b) p)"
proof -
  let ?parent = "d_sigma d r b"
  let ?v = "d_neut ?parent p"
  note valid = certified_type_valid[OF ty]
  note unfold = code_certificates_sigma[OF valid]
  from ty obtain a c where bind: "binder_certificate a_sigma code_certificates i d r b g ab a c"
    unfolding unfold certificate_components_def by auto
  from bind obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (a_sigma a c)" and A: "certified_type i d g a"
    and f: "\<And>h s n x. context_weakening g h s \<Longrightarrow> certified_value i d h (a_sub a s) n x
      \<Longrightarrow> \<exists>e. eval_exp b (extend_env r x) e \<and> certified_type i e h (a_sub c (a_extend s n))"
    unfolding binder_certificate_def by blast
  note rep = represents_convert[OF nr wf_sigma[OF ac] eq]
  have m: "wf_exp g (a_sigma a c) m" using rep unfolding represents_def by blast
  have dep: "type_dependency (i,d) (i,?parent)" using type_child.sigma_domain[OF valid] by (simp add: type_dependency_def)
  have obs: "\<exists>x y e. eval_fst ?v x \<and> eval_snd ?v y \<and> eval_exp b (extend_env r x) e \<and>
      certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
      certified_value i e h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y"
    if s: "context_weakening g h s" for h s
  proof -
    note sub = context_weakening_sub[OF s]
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    note as = wf_exp_sub_universe[OF h sub ac(1)]
    note bs = wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)]
    have we: "neutral_represents h (a_sigma (a_sub a s) (a_sub c (q s))) (a_sub m s) p"
      by (rule represents_convert[OF represents_weaken[OF rep s] wf_sigma[OF as bs] wf_exp_eq_sigma_sub[OF sub ac]])
    let ?p = "d_fst p"
    let ?x = "d_neut d ?p"
    let ?n = "a_fst (a_sub m s)"
    note dom = certified_type_weaken[OF s A]
    have x: "certified_value i d h (a_sub a s) ?n ?x"
      by (rule certifies_neutralsD[OF child[OF dep] dom represents_neutral_fst[OF as bs we] neutral_agree_projections(1)[OF pa]])
    from f[OF s x] obtain e where e: "eval_exp b (extend_env r ?x) e"
      and ce: "certified_type i e h (a_sub c (a_extend s ?n))" by blast
    let ?p' = "d_snd p"
    let ?c = "a_sub c (a_extend s ?n)"
    from certified_value_properties(3)[OF x] have n: "wf_exp h (a_sub a s) ?n" unfolding represents_def by blast
    have nr': "neutral_represents h ?c (a_snd (a_sub m s)) ?p'"
      by (rule represents_convert[OF represents_neutral_snd[OF as bs we]
          wf_exp_sub_universe[OF h wf_sub_extend[OF sub ac(1) n] ac(2)] wf_exp_eq_lift_instance[OF sub ac n]])
    note dx = certified_value_properties(4)[OF x]
    note dd = code_values_related[OF valid_sigma_code_domain[OF valid]]
    have dep': "type_dependency (i,e) (i,?parent)"
      using type_child.sigma_codomain[OF valid dd dx e] by (simp add: type_dependency_def)
    from certifies_neutralsD[OF child[OF dep'] ce nr' neutral_agree_projections(2)[OF pa]]
      eval_fst_neut[of d r b p] eval_snd_neut[OF e] e x
    show ?thesis by blast
  qed
  from certified_type_representation[OF A] obtain l where dom: "type_represents l g a d" .
  from wf_exp_context[OF ac(2)] have g': "wf_ctx (a # g)" .
  have family: "\<exists>j. type_represents j (a_sub a s # h) (a_sub c (q s)) e"
    if s: "context_weakening g h s" and ev: "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e" for h s e
  proof -
    obtain j where "type_represents j (a_sub a s # h) (a_sub c (q s)) e"
      by (rule certified_type_representation[OF certified_child_type_in_binder[OF child[OF dep] bind s ev]]) blast
    then show ?thesis by blast
  qed
  have observations: "value_represents h (a_sub a s) (a_fst (a_sub m s)) d x \<and>
    value_represents h (a_sub (a_sub c (q s)) (a_extend a_id (a_fst (a_sub m s)))) (a_snd (a_sub m s)) e y"
    if s: "context_weakening g h s" and ev: "eval_fst ?v x" "eval_snd ?v y" "eval_exp b (extend_env r x) e" for h s x y e
  proof -
    from obs[OF s] obtain x' y' e' where ev': "eval_fst ?v x'" "eval_snd ?v y'" "eval_exp b (extend_env r x') e'"
      and projection: "certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x'"
        "certified_value i e' h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y'" by blast
    from eval_fst_unique[OF ev(1) ev'(1)] eval_unique(4)[OF ev(2) ev'(2)]
    have ev_eq: "x' = x" "y' = y" by simp_all
    from ev_eq(1) ev(3) ev'(3) have "e' = e" by (metis eval_unique(1))
    from certified_value_properties(3)[OF projection(1)] certified_value_properties(3)[OF projection(2)] this ev_eq
    have vr: "value_represents h (a_sub a s) (a_fst (a_sub m s)) d x"
      "value_represents h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) e y" by simp_all
    from vr(1) have x: "wf_exp h (a_sub a s) (a_fst (a_sub m s))" unfolding represents_def by blast
    note sub = context_weakening_sub[OF s]
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    note as = wf_exp_sub_universe[OF h sub ac(1)]
    note bs = wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)]
    from vr(1) represents_convert[OF vr(2) wf_exp_instantiate[OF as bs x]
      wf_exp_eq_sym[OF wf_exp_eq_lift_instance[OF sub ac x]]]
    show ?thesis by blast
  qed
  have "value_represents g (a_sigma a c) m ?parent ?v"
    by (rule represents_pair_general[OF universe_represents_cumulative[OF dom max.cobounded1]
      wf_exp_cumulative[OF g' ac(2) max.cobounded2] m family observations])
  from represents_convert_formed[OF this certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]]
  have vr: "value_represents g ab m ?parent ?v" .
  have pr: "product_certificate code_certificates i d r b g ab m ?v"
    using bind obs unfolding product_certificate_def by blast
  show ?thesis by (rule certified_value_intro[OF unfold ty vr neutral_code_value[OF valid pa] pr])
qed

lemma all_certificates_reflect_neutrals:
  "certifies_neutrals key"
proof (rule wfp_induct[OF type_dependency_well_founded])
  fix key
  assume IH: "\<forall>key'. type_dependency key' key \<longrightarrow> certifies_neutrals key'"
  obtain i d where key: "key = (i,d)" by (cases key) auto
  show "certifies_neutrals key"
    unfolding key certifies_neutrals_def snd_conv fst_conv
  proof (intro allI impI)
    fix g a m p
    assume ty: "certified_type i d g a" and nr: "neutral_represents g a m p" and ag: "neutral_agree p p"
    from certified_type_valid[OF ty] have valid: "valid_type_code i d" .
    from IH have child: "\<And>key'. type_dependency key' (i,d) \<Longrightarrow> certifies_neutrals key'"
      unfolding key by blast
    show "certified_value i d g a m (d_neut d p)"
      using ty nr ag child valid
      by (cases d) (auto intro: certified_neutral_universe certified_neutral_natural certified_neutral_function
          certified_neutral_product certified_neutral_equality certified_neutral_base simp: valid_type_code_def
          elim: semantic_type.cases)
  qed
qed

lemma certified_neutral_value:
  "certified_type i d g a \<Longrightarrow> neutral_represents g a m p \<Longrightarrow> neutral_agree p p
    \<Longrightarrow> certified_value i d g a m (d_neut d p)"
  by (rule certifies_neutralsD[OF all_certificates_reflect_neutrals])


inductive certified_environment ::
  "exp list \<Rightarrow> exp list \<Rightarrow> sub \<Rightarrow> env \<Rightarrow> bool"
  for g where
  cert_env_nil: "wf_sub g [] s \<Longrightarrow> certified_environment g [] s r"
| cert_env_cons: "certified_environment g h s r \<Longrightarrow> wf_exp h (a_typ i) a
    \<Longrightarrow> eval_exp a r d \<Longrightarrow> certified_value j d g (a_sub a s) m v
    \<Longrightarrow> wf_sub g (a # h) t \<Longrightarrow> wf_sub_eq g (a # h) t (a_extend s m)
    \<Longrightarrow> certified_environment g (a # h) t (extend_env r v)"

lemma certified_environment_sub:
  "certified_environment g h s r \<Longrightarrow> wf_sub g h s"
  by (cases rule: certified_environment.cases) auto

lemma certified_environment_related:
  "certified_environment g h s r \<Longrightarrow> related_env h r r"
proof (induction rule: certified_environment.induct)
  case cert_env_nil
  show ?case by (rule related_env.related_empty)
next
  case (cert_env_cons h s r i a d j m v t)
  note sem = code_values_related[OF certified_value_properties(2)[OF cert_env_cons.hyps(4)]]
  note member = certified_value_properties(4)[OF cert_env_cons.hyps(4)]
  show ?case by (rule related_env.related_extend[OF cert_env_cons.IH cert_env_cons.hyps(3,3) sem member])
qed

lemma certified_environment_extend:
  assumes env: "certified_environment g h s r" and a: "wf_exp h (a_typ i) a"
    and d: "eval_exp a r d" and v: "certified_value j d g (a_sub a s) m v"
  shows "certified_environment g (a # h) (a_extend s m) (extend_env r v)"
proof -
  from certified_value_properties(3)[OF v] have "wf_exp g (a_sub a s) m" unfolding represents_def by blast
  from wf_sub_extend[OF certified_environment_sub[OF env] a this]
  show ?thesis by (meson certified_environment.cert_env_cons env a d v wf_sub_eq_refl)
qed

lemma certified_environment_convert:
  assumes "certified_environment g h s r" "wf_sub g h t" "wf_sub_eq g h t s"
  shows "certified_environment g h t r"
  using assms(1)
proof (cases rule: certified_environment.cases)
  case cert_env_nil
  from assms(2) cert_env_nil show ?thesis by (auto intro: certified_environment.cert_env_nil)
next
  case cert_env_cons
  note e = assms(2,3)[unfolded cert_env_cons(1,2,3)]
  from e cert_env_cons show ?thesis by (meson certified_environment.cert_env_cons wf_sub_eq_trans)
qed

lemma certified_environment_consE:
  assumes "certified_environment g (a # h) t env"
  obtains s r d m v i j where "env = extend_env r v" "certified_environment g h s r"
    "wf_exp h (a_typ i) a" "eval_exp a r d" "certified_value j d g (a_sub a s) m v"
    "wf_sub g (a # h) t" "wf_sub_eq g (a # h) t (a_extend s m)"
  using assms by (cases rule: certified_environment.cases) (auto intro!: that)

lemma certified_environment_drop:
  assumes env: "certified_environment g (a # h) t env"
  shows "certified_environment g h (a_compose a_weaken t) (drop_env env)"
proof -
  obtain s r d m v i j where env': "env = extend_env r v" and tail: "certified_environment g h s r"
    and a: "wf_exp h (a_typ i) a" and member: "certified_value j d g (a_sub a s) m v"
    and t: "wf_sub g (a # h) t" and eq: "wf_sub_eq g (a # h) t (a_extend s m)"
    by (rule certified_environment_consE[OF env]) (auto intro!: that)
  from wf_sub_contexts[OF t] have h: "wf_ctx (a # h)" by blast
  note w = wf_sub_weaken[OF h]
  have m: "wf_exp g (a_sub a s) m" using certified_value_properties(3)[OF member] unfolding represents_def by blast
  from certified_environment_convert[OF tail wf_sub_compose[OF t w]
    wf_sub_eq_trans[OF wf_sub_eq_compose_cong[OF eq wf_sub_eq_refl[OF w]]
      wf_sub_eq_p_extend[OF certified_environment_sub[OF tail] a m]]] env'
  show ?thesis by simp
qed

lemma certified_environment_weaken:
  assumes env: "certified_environment g h s r" and w: "context_weakening g k t"
  shows "certified_environment k h (a_compose s t) r"
  using env
proof induction
  case (cert_env_nil s r)
  from wf_sub_compose[OF context_weakening_sub[OF w] cert_env_nil.hyps]
  show ?case by (rule certified_environment.cert_env_nil)
next
  case (cert_env_cons h s r i a d j m v u)
  note t = context_weakening_sub[OF w]
  from wf_sub_contexts[OF t] have k: "wf_ctx k" by blast
  note s = certified_environment_sub[OF cert_env_cons.hyps(1)]
  note a = cert_env_cons.hyps(2)
  note ac = wf_exp_sub_universe[OF k wf_sub_compose[OF t s] a]
  note eq = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t s a]]
  from certified_value_convert[OF certified_value_weaken[OF w cert_env_cons.hyps(4)] ac eq]
  have cv: "certified_value j d k (a_sub a (a_compose s t)) (a_sub m t) v" .
  note tail = certified_environment_extend[OF cert_env_cons.IH a cert_env_cons.hyps(3) cv]
  have m: "wf_exp g (a_sub a s) m" using certified_value_properties(3)[OF cert_env_cons.hyps(4)]
    unfolding represents_def by blast
  from wf_sub_eq_compose_cong[OF wf_sub_eq_refl[OF t] cert_env_cons.hyps(6)]
    wf_sub_eq_extend_compose[OF s a m t] have
    "wf_sub_eq k (a # h) (a_compose u t) (a_extend (a_compose s t) (a_sub m t))"
    by (rule wf_sub_eq_trans)
  from certified_environment_convert[OF tail wf_sub_compose[OF t cert_env_cons.hyps(5)] this]
  show ?case .
qed

lemma certified_environment_variable:
  assumes "ctx_lookup x a h" "certified_environment g h s r"
  shows "\<exists>j d. eval_exp a r d \<and> certified_value j d g (a_sub a s) (a_sub (a_var x) s) (r x)"
  using assms
proof (induction arbitrary: s r)
  case (here a h)
  obtain t tail d m v i j where r: "r = extend_env tail v"
    and env: "certified_environment g h t tail" and a: "wf_exp h (a_typ i) a"
    and ev: "eval_exp a tail d" and member: "certified_value j d g (a_sub a t) m v"
    and s: "wf_sub g (a # h) s" and seq: "wf_sub_eq g (a # h) s (a_extend t m)"
    by (rule certified_environment_consE[OF here.prems]) (auto intro!: that)
  note t = certified_environment_sub[OF env]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h': "wf_ctx (a # h)" by blast+
  have aw: "wf_exp (a # h) (a_typ i) (a_sub a a_weaken)"
    by (rule wf_exp_sub_universe[OF h' wf_sub_weaken[OF h'] a])
  from certified_value_properties(3)[OF member] have m: "wf_exp g (a_sub a t) m" unfolding represents_def by blast
  let ?a = "a_sub (a_sub a a_weaken) s"
  have at: "wf_exp g (a_typ i) ?a" by (rule wf_exp_sub_universe[OF g s aw])
  have cast: "wf_exp_eq g (a_typ i) ?a (a_sub a t)"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF s seq wf_exp_eq_refl[OF aw]]
          wf_exp_eq_weaken_extend[OF t a m a]])
  have v0: "wf_exp_eq g ?a (a_sub (a_var 0) s) (a_sub (a_var 0) (a_extend t m))"
    by (rule wf_exp_eq_sub_cong[OF wf_exp_eq_var[OF h' ctx_lookup.here] seq])
  have v1: "wf_exp_eq g ?a (a_sub (a_var 0) (a_extend t m)) m"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF t a m] at wf_exp_eq_sym[OF cast]])
  from certified_value_equal_term[OF certified_value_convert[OF member at wf_exp_eq_sym[OF cast]]
    wf_exp_sub[OF s wf_vlookup[OF h' ctx_lookup.here]] wf_exp_eq_sym[OF wf_exp_eq_trans[OF v0 v1]]]
    ev r show ?case by (auto simp: eval_constructor_simps)
next
  case (there x a h b)
  note env = there.prems
  from certified_environment_drop[OF env] there.IH
  obtain j d where d: "eval_exp a (drop_env r) d" and cv: "certified_value j d g
    (a_sub a (a_compose a_weaken s)) (a_sub (a_var x) (a_compose a_weaken s)) (drop_env r x)" by blast
  note s = certified_environment_sub[OF env]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and bh: "wf_ctx (b # h)" by blast+
  from wf_ctx_consE[OF bh] have h: "wf_ctx h" by blast
  from ctx_lookup_wellformed[OF there.hyps h] obtain i where a: "wf_exp h (a_typ i) a" by blast
  note w = wf_sub_weaken[OF bh]
  note aw = wf_exp_sub_universe[OF bh w a]
  have dst: "wf_exp g (a_typ i) (a_sub (a_sub a a_weaken) s)" by (rule wf_exp_sub_universe[OF g s aw])
  note cast = wf_exp_eq_compose_universe[OF s w a]
  from wf_exp_eq_sub_compose[OF s w wf_vlookup[OF h there.hyps]]
  have xeq: "wf_exp_eq g (a_sub a (a_compose a_weaken s)) (a_sub (a_var x) (a_compose a_weaken s))
    (a_sub (a_sub (a_var x) a_weaken) s)" .
  note weq = wf_exp_eq_sub_cong[OF wf_exp_eq_var_weaken[OF bh there.hyps] wf_sub_eq_refl[OF s]]
  note eq = wf_exp_eq_trans[OF convert_wf_exp_eq[OF xeq dst cast] weq]
  note typed = wf_exp_sub[OF s wf_vlookup[OF bh ctx_lookup.there[OF there.hyps]]]
  from certified_value_equal_term[OF certified_value_convert[OF cv dst cast] typed eq] d
  show ?case by (auto simp: eval_constructor_simps drop_env_def)
qed


lemma universe_code_values:
  assumes "valid_type_code i (d_univ j)"
  shows "code_values i (d_univ j) = universe_chain i j"
  by (rule related_code_values[OF semantic_type.sem_universe[OF valid_univ_code_level[OF assms]] assms])

lemma certified_type_universe:
  assumes g: "wf_ctx g" and ji: "j < i"
  shows "certified_type i (d_univ j) g (a_typ j)"
proof -
  have valid: "valid_type_code i (d_univ j)" using valid_code_left[OF semantic_type.sem_universe[OF ji, where lower="universe_chain i"]] .
  show ?thesis
    by (rule certified_type_intro[OF code_certificates_universe[OF valid] represents_universe_literal[OF g]])
       (meson wf_exp_eq_refl[OF wf_typ[OF g]])
qed

lemma certified_type_natural:
  "wf_ctx g \<Longrightarrow> certified_type i d_nat g a_nat"
  by (rule certified_type_intro[OF code_certificates_nat represents_nat_literal]) (assumption, rule exI[where x=0], erule wf_exp_eq_refl[OF wf_nat])

lemma certified_universe_type:
  assumes cv: "certified_value i (d_univ j) g a m d"
  shows "certified_type j d g m" and "type_represents j g m d"
proof -
  note valid = certified_value_properties(2)[OF cv]
  from cv obtain l n where au: "wf_exp_eq g (a_typ l) a (a_typ j)"
    and n: "wf_exp g a n" and mn: "wf_exp_eq g a m n"
    and tr: "certified_type j d g n"
    unfolding code_certificates_universe[OF valid] certificate_components_def by auto
  from n have g: "wf_ctx g" by (rule wf_exp_context)
  from certified_value_properties(3)[OF cv] have m: "wf_exp g a m" unfolding represents_def by blast
  note eq = wf_exp_eq_cumulative[OF g au, of "max l (Suc j)"]
  have eq': "wf_exp_eq g (a_typ (max l (Suc j))) a (a_typ j)" by (rule eq) simp
  have u': "wf_exp g (a_typ (max l (Suc j))) (a_typ j)" by (rule wf_exp_cumulative[OF g wf_typ[OF g]]) simp
  show "certified_type j d g m"
    by (rule certified_type_convert[OF tr convert_wf_exp[OF m u' eq']
          wf_exp_eq_sym[OF convert_wf_exp_eq[OF mn u' eq']]])
  from represents_convert[OF certified_value_properties(3)[OF cv] u' eq']
  show "type_represents j g m d" by (rule represents_type_value[THEN iffD2])
qed

lemma certified_universe_intro:
  assumes ty: "certified_type i (d_univ j) g a"
    and tr: "certified_type j d g m" and rep: "type_represents j g m d"
  shows "certified_value i (d_univ j) g a m d"
proof -
  note valid = certified_type_valid[OF ty]
  note univ = code_certificates_universe[OF valid]
  from ty obtain l where eq: "wf_exp_eq g (a_typ l) a (a_typ j)" unfolding univ certificate_components_def by auto
  have v: "value_represents g a m (d_univ j) d"
    by (rule represents_convert_formed[OF represents_type_value[THEN iffD1, OF rep]
      certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]])
  from certified_type_valid[OF tr] have "code_values i (d_univ j) d d"
    unfolding universe_code_values[OF valid] universe_chain_below[OF valid_univ_code_level[OF valid]]
      valid_type_code_def .
  then show ?thesis by (rule certified_value_intro[OF univ ty v _ tr])
qed


lemma wf_sub_eq_weaken_variable:
  assumes a: "wf_exp g (a_typ i) a"
  shows "wf_sub_eq (a # g) (a # g) a_id (a_extend a_weaken (a_var 0))"
proof -
  let ?h = "a # g"
  from wf_exp_context[OF a] have g: "wf_ctx g" .
  have h: "wf_ctx ?h" by (rule wf_ctx_extend[OF g a])
  note id = wf_sub_id[OF h]
  note w = wf_sub_weaken[OF h]
  note wi = wf_sub_compose[OF id w]
  note eq = wf_sub_eq_id_compose_left[OF w]
  have v: "wf_exp ?h (a_sub a a_weaken) (a_var 0)" by (rule wf_vlookup[OF h ctx_lookup.here])
  have veq: "wf_exp_eq ?h (a_sub a (a_compose a_weaken a_id)) (a_sub (a_var 0) a_id) (a_var 0)"
    by (rule convert_wf_exp_eq[OF wf_exp_eq_sub_id[OF v] wf_exp_sub_universe[OF h wi a]
          wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF wi eq wf_exp_eq_refl[OF a]]]])
  show ?thesis by (rule wf_sub_eq_trans[OF wf_sub_eq_extend[OF id] wf_sub_eq_extend_cong[OF eq a veq]])
qed

lemma certified_initial_environment:
  assumes "wf_ctx g"
    and types: "\<And>h i a r. wf_exp h (a_typ i) a \<Longrightarrow> certified_environment h h a_id r
          \<Longrightarrow> \<exists>d. eval_exp a r d \<and> certified_type i d h (a_sub a a_id)"
  shows "\<exists>r. initial_env g r \<and> certified_environment g g a_id r"
  using assms(1)
proof (induction g rule: list.induct)
  case Nil
  from initial_env_nil certified_environment.cert_env_nil[OF wf_sub_id[OF Task.wf_ctx_empty]]
  show ?case by blast
next
  case (Cons a g)
  note h = Cons.prems
  obtain i where g: "wf_ctx g" and a: "wf_exp g (a_typ i) a" by (rule wf_ctx_consE[OF h])
  from Cons.IH[OF g] obtain r where rho: "initial_env g r"
    and cp: "certified_environment g g a_id r" by blast
  note w = context_weakening.weakening_step[OF h]
  note sub = context_weakening_sub[OF w]
  from types[OF a cp] obtain d where d: "eval_exp a r d"
    and T: "certified_type i d g (a_sub a a_id)" by blast
  note ty = certified_type_weaken[OF w certified_type_convert[OF T a wf_exp_eq_sub_id[OF a]]]
  have nr: "neutral_represents (a # g) (a_sub a a_weaken) (a_var 0) (d_var (length g))"
    using neutral_represents_var[OF ctx_lookup.here h] by simp
  note v = certified_neutral_value[OF ty nr neutral_agree_var]
  have wp: "certified_environment (a # g) g a_weaken r"
    by (rule certified_environment_convert[OF certified_environment_weaken[OF cp w] sub
      wf_sub_eq_sym[OF wf_sub_eq_id_compose_right[OF sub]]])
  note ext = certified_environment_extend[OF wp a d v]
  from initial_env_cons[OF rho d] certified_environment_convert[OF ext wf_sub_id[OF h] wf_sub_eq_weaken_variable[OF a]]
  show ?case by blast
qed

lemma certified_evaluation_readback:
  assumes certified: "\<And>g h a m s r. wf_exp h a m \<Longrightarrow> certified_environment g h s r
    \<Longrightarrow> \<exists>i d u. eval_exp a r d \<and> eval_exp m r u \<and>
      certified_value i d g (a_sub a s) (a_sub m s) u"
    and m: "wf_exp g a m" and n: "nbe g m a n"
  shows "wf_exp g a (nf_to_exp n) \<and> wf_exp_eq g a m (nf_to_exp n)"
proof -
  have types: "\<exists>d. eval_exp a r d \<and> certified_type i d h (a_sub a a_id)"
    if a: "wf_exp h (a_typ i) a" and env: "certified_environment h h a_id r" for h i a r
  proof -
    from certified[OF a env] obtain k d u where ev: "eval_exp (a_typ i) r d" "eval_exp a r u"
      and cv: "certified_value k d h (a_sub (a_typ i) a_id) (a_sub a a_id) u" by blast
    from ev(1) have "d = d_univ i" by (simp add: eval_constructor_simps)
    from certified_universe_type(1)[OF cv[unfolded this]] ev(2) show ?thesis by blast
  qed
  from certified_initial_environment[OF wf_exp_context[OF m] types] obtain r where
    init: "initial_env g r" and env: "certified_environment g g a_id r" by blast
  from certified[OF m env] obtain k d u where ev: "eval_exp a r d" "eval_exp m r u"
    and cv: "certified_value k d g (a_sub a a_id) (a_sub m a_id) u" by blast
  from n obtain r' d' u' where nbe: "initial_env g r'" "eval_exp a r' d'" "eval_exp m r' u'"
    "read_nf (length g) (d_dom d' u') n" by (cases rule: nbe.cases) auto
  from initial_env_unique[OF init nbe(1)] ev nbe(2,3) have member: "d = d'" "u = u'" by (metis eval_unique(1))+
  from certified_value_readback[OF cv] nbe(4) member have out: "wf_exp g (a_sub a a_id) (nf_to_exp n)"
    "wf_exp_eq g (a_sub a a_id) (a_sub m a_id) (nf_to_exp n)" by simp_all
  from wf_exp_type_formed[OF m] obtain i where a: "wf_exp g (a_typ i) a" by blast
  note cast = wf_exp_eq_sub_id[OF a]
  from convert_wf_exp[OF out(1) a cast] convert_wf_exp_eq[OF out(2) a cast]
    wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF m]]
  show ?thesis by (meson wf_exp_eq_trans)
qed


lemma certified_value_retype:
  assumes cv: "certified_value i d g a m u" and ty: "certified_type j e g b"
    and sem: "type_relation k d e R"
  shows "certified_value j e g b m u"
proof -
  note ta = certified_value_properties(1)[OF cv]
  from certified_type_representation[OF ta] obtain l where ra: "type_represents l g a d" .
  from certified_type_representation[OF ty] obtain l' where rb: "type_represents l' g b e" .
  note eq = type_representations_equal[OF ra rb readback_domain[OF universe_readback[OF sem]]]
  from rb have b: "wf_exp g (a_typ l') b" unfolding represents_def by blast
  have b': "wf_exp g (a_typ (max l l')) b" by (rule wf_exp_cumulative[OF wf_exp_context[OF b] b max.cobounded2])
  from related_code_values[OF sem certified_value_properties(2)[OF cv]] certified_value_properties(4)[OF cv]
  have uu: "R u u" by simp
  show ?thesis
    by (rule certified_value_convert[OF certified_value_code_change[OF cv sem certified_type_valid[OF ty] uu] b' eq])
qed

lemma certified_function_application:
  assumes fn: "certified_value i (d_pi d r b) g ab m f"
    and arg: "certified_value j d g a n x"
  obtains c u t where "eval_exp b (extend_env r x) c" "eval_app f x u"
    "certified_value i c g t (a_app m n) u"
proof -
  note valid = certified_value_properties(2)[OF fn]
  from fn obtain m' where mf: "wf_exp g ab m'" "wf_exp_eq g ab m m'"
    and funrep: "function_certificate code_certificates i d r b g ab m' f"
    unfolding code_certificates_pi[OF valid] certificate_components_def by auto
  from funrep obtain a' c' where bind: "binder_certificate a_pi code_certificates i d r b g ab a' c'"
    and act: "\<And>h s n x. context_weakening g h s \<Longrightarrow> certified_value i d h (a_sub a' s) n x
      \<Longrightarrow> \<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app f x u \<and>
        certified_value i e h (a_sub c' (a_extend s n)) (a_app (a_sub m' s) n) u"
    unfolding function_certificate_def by blast
  from bind obtain l where ac: "wf_exp g (a_typ l) a'" "wf_exp (a' # g) (a_typ l) c'"
    and eq: "wf_exp_eq g (a_typ l) ab (a_pi a' c')" and T: "certified_type i d g a'"
    unfolding binder_certificate_def by blast
  have g: "wf_ctx g" by (rule wf_exp_context[OF ac(1)])
  note id = wf_sub_id[OF g]
  note cval = certified_value_retype[OF arg T code_values_related[OF certified_type_valid[OF T]]]
  have arg': "certified_value i d g (a_sub a' a_id) n x"
    by (rule certified_value_convert[OF cval wf_exp_sub_universe[OF g id ac(1)] wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF ac(1)]]])
  from act[OF context_weakening.weakening_id[OF g] arg']
  obtain e u where ev: "eval_exp b (extend_env r x) e" "eval_app f x u"
    and res: "certified_value i e g (a_sub c' (a_extend a_id n)) (a_app (a_sub m' a_id) n) u" by blast
  from certified_value_properties(3)[OF fn] have m: "wf_exp g ab m" unfolding represents_def by blast
  from certified_value_properties(3)[OF cval] have n: "wf_exp g a' n" unfolding represents_def by blast
  note pi = wf_pi[OF ac]
  note ms = convert_wf_exp[OF m pi eq]
  note m' = convert_wf_exp[OF mf(1) pi eq]
  have eqm: "wf_exp_eq g (a_pi a' c') (a_sub m' a_id) m"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_id[OF m'] wf_exp_eq_sym[OF convert_wf_exp_eq[OF mf(2) pi eq]]])
  from ev certified_value_equal_term[OF res wf_app[OF ac ms n] wf_exp_eq_app_cong[OF ac eqm wf_exp_eq_refl[OF n]]]
  show thesis by (rule that)
qed

lemma certified_product_projections:
  assumes pair: "certified_value i (d_sigma d r b) g ab m f"
  obtains x y e t u where "eval_fst f x" "eval_snd f y" "eval_exp b (extend_env r x) e"
    "certified_value i d g t (a_fst m) x" "certified_value i e g u (a_snd m) y"
proof -
  note valid = certified_value_properties(2)[OF pair]
  from pair obtain m' where mf: "wf_exp g ab m'" "wf_exp_eq g ab m m'"
    and pr: "product_certificate code_certificates i d r b g ab m' f"
    unfolding code_certificates_sigma[OF valid] certificate_components_def by auto
  from pr obtain a' c' where bind: "binder_certificate a_sigma code_certificates i d r b g ab a' c'"
    and act: "\<And>h s. context_weakening g h s \<Longrightarrow>
      \<exists>x y e. eval_fst f x \<and> eval_snd f y \<and> eval_exp b (extend_env r x) e \<and>
        certified_value i d h (a_sub a' s) (a_fst (a_sub m' s)) x \<and>
        certified_value i e h (a_sub c' (a_extend s (a_fst (a_sub m' s)))) (a_snd (a_sub m' s)) y"
    unfolding product_certificate_def by blast
  from bind obtain l where ac: "wf_exp g (a_typ l) a'" "wf_exp (a' # g) (a_typ l) c'"
    and eq: "wf_exp_eq g (a_typ l) ab (a_sigma a' c')" unfolding binder_certificate_def by blast
  have g: "wf_ctx g" by (rule wf_exp_context[OF ac(1)])
  from act[OF context_weakening.weakening_id[OF g]]
  obtain x y e where ev: "eval_fst f x" "eval_snd f y" "eval_exp b (extend_env r x) e"
    and fx: "certified_value i d g (a_sub a' a_id) (a_fst (a_sub m' a_id)) x"
    and fy: "certified_value i e g (a_sub c' (a_extend a_id (a_fst (a_sub m' a_id)))) (a_snd (a_sub m' a_id)) y"
    by blast
  from certified_value_properties(3)[OF pair] have m: "wf_exp g ab m" unfolding represents_def by blast
  note sig = wf_sigma[OF ac]
  note ms = convert_wf_exp[OF m sig eq]
  note m' = convert_wf_exp[OF mf(1) sig eq]
  have eqm: "wf_exp_eq g (a_sigma a' c') (a_sub m' a_id) m"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_id[OF m'] wf_exp_eq_sym[OF convert_wf_exp_eq[OF mf(2) sig eq]]])
  note fst = wf_fst[OF ac ms]
  note xeq = wf_exp_eq_fst_cong[OF ac eqm]
  have cvx: "certified_value i d g a' (a_fst m) x"
    by (rule certified_value_equal_term[OF certified_value_convert[OF fx ac(1) wf_exp_eq_sub_id[OF ac(1)]] fst xeq])
  note first = wf_fst[OF ac convert_wf_exp[OF wf_exp_sub[OF wf_sub_id[OF g] m'] sig wf_exp_eq_sub_id[OF sig]]]
  note move = wf_exp_eq_instantiate_argument[OF ac first xeq]
  note snd = wf_snd[OF ac ms]
  from convert_wf_exp[OF snd wf_exp_instantiate[OF ac first] wf_exp_eq_sym[OF move]]
  have sy: "wf_exp g (a_sub c' (a_extend a_id (a_fst (a_sub m' a_id)))) (a_snd m)" .
  from certified_value_equal_term[OF fy sy wf_exp_eq_snd_cong[OF ac eqm]]
  show thesis by (rule that[OF ev cvx])
qed


lemma natural_code_values: "code_values i d_nat = nat_value"
proof -
  have rel: "type_relation i d_nat d_nat nat_value" by (rule semantic_type.sem_nat)
  show ?thesis using related_code_values[OF rel valid_code_left[OF rel]] .
qed

lemma certified_natural_elim:
  assumes cert: "certified_value i d_nat g a_nat m u"
  shows "natural_representation g m u"
proof -
  from cert obtain n where eq: "wf_exp_eq g a_nat m n" and n: "natural_representation g n u"
    unfolding code_certificates_nat certificate_components_def by auto
  from certified_value_properties(3)[OF cert] have m: "wf_exp g a_nat m"
    unfolding represents_def by blast
  show ?thesis by (rule natural_representation_equal[OF n m wf_exp_eq_sym[OF eq]])
qed

lemma certified_natural_intro:
  assumes r: "natural_representation g m u" and uv: "nat_value u u"
  shows "certified_value i d_nat g a_nat m u"
proof -
  note rep = natural_representation_readback[OF r]
  from rep have "wf_ctx g" unfolding represents_def by (meson wf_exp_context)
  from uv have "code_values i d_nat u u" by (simp only: natural_code_values)
  then show ?thesis
    by (rule certified_value_intro[OF code_certificates_nat certified_type_natural[OF `wf_ctx g`] rep _ r])
qed

lemma certified_environment_exp_values:
  assumes e: "certified_environment g h s r" and m: "wf_exp h a m"
  obtains i d u where "eval_exp a r d" "eval_exp m r u" "valid_type_code i d" "code_values i d u u"
proof -
  obtain i where lookup: "\<And>x y. related_env h x y \<Longrightarrow>
    \<exists>d f u v R. eval_exp a x d \<and> eval_exp a y f \<and> type_relation i d f R \<and>
      eval_exp m x u \<and> eval_exp m y v \<and> R u v"
    by (rule semantic_expressionE[OF declarative_exp_semantics[OF m]]) (rule that)
  from lookup[OF certified_environment_related[OF e]]
  obtain d d' u u' R where ev: "eval_exp a r d" "eval_exp a r d'" "eval_exp m r u" "eval_exp m r u'"
    and sem: "type_relation i d d' R" "R u u'" by blast
  from eval_unique(1)[OF ev(1,2)] eval_unique(1)[OF ev(3,4)] sem
  have rel: "type_relation i d d R" "R u u" by simp_all
  from related_code_values[OF rel(1) valid_code_left[OF rel(1)]] rel(2)
  have cv: "code_values i d u u" by simp
  show thesis by (rule that[OF ev(1,3) valid_code_left[OF rel(1)] cv])
qed

lemma certified_environment_extend_weaken:
  assumes e: "certified_environment g h s r" and a: "wf_exp h (a_typ j) a" and ev: "eval_exp a r d"
    and w: "context_weakening g k t" and n: "certified_value i d k (a_sub (a_sub a s) t) m x"
  shows "certified_environment k (a # h) (a_extend (a_compose s t) m) (extend_env r x)"
proof -
  note s = certified_environment_sub[OF e]
  note t = context_weakening_sub[OF w]
  from wf_sub_contexts[OF t] have k: "wf_ctx k" by blast
  have dst: "wf_exp k (a_typ j) (a_sub a (a_compose s t))"
    by (rule wf_exp_sub_universe[OF k wf_sub_compose[OF t s] a])
  note cast = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t s a]]
  show ?thesis
    by (rule certified_environment_extend[OF certified_environment_weaken[OF e w] a ev
      certified_value_convert[OF n dst cast]])
qed

lemma certified_environment_lift_weaken:
  assumes e: "certified_environment g h s r" and a: "wf_exp h (a_typ j) a" and ev: "eval_exp a r d"
    and as: "certified_type i d g (a_sub a s)" and w: "context_weakening g k t"
  shows "certified_environment (a_sub (a_sub a s) t # k) (a # h) (a_compose (q s) (q t))
    (extend_env r (d_neut d (d_var (length k))))"
proof -
  note s = certified_environment_sub[OF e]
  note t = context_weakening_sub[OF w]
  from wf_sub_contexts[OF t] have g: "wf_ctx g" and k: "wf_ctx k" by blast+
  note aw = wf_exp_sub_universe[OF k t wf_exp_sub_universe[OF g s a]]
  let ?l = "a_sub (a_sub a s) t # k"
  have l: "wf_ctx ?l" by (rule wf_ctx_extend[OF k aw])
  note ww = context_weakening.weakening_compose[OF w context_weakening.weakening_step[OF l]]
  note ww_sub = context_weakening_sub[OF ww]
  have reflect: "certifies_neutrals (i,d)" by (rule all_certificates_reflect_neutrals)
  note v = certified_fresh_argument[OF as w reflect]
  note cv = certified_environment_extend_weaken[OF e a ev ww v]
  from certified_value_properties(3)[OF v] have v0: "wf_exp ?l (a_sub (a_sub a s) (a_compose t a_weaken)) (a_var 0)"
    unfolding represents_def by blast
  note eq = wf_sub_eq_lift_extend[OF s ww_sub a v0]
  note subst = wf_sub_compose[OF wf_sub_lift[OF t wf_exp_sub_universe[OF g s a]] wf_sub_lift[OF s a]]
  show ?thesis by (rule certified_environment_convert[OF cv subst eq[folded q_def]])
qed

lemma certified_type_same_rank:
  assumes a: "certified_type j d g a" and v: "valid_type_code i d"
  shows "certified_type i d g a"
  by (rule certified_type_code_change[OF a code_values_related[OF v] v])

lemma certified_value_same_rank:
  assumes cv: "certified_value j d g a m x" and v: "valid_type_code i d"
  shows "certified_value i d g a m x"
proof -
  from certified_value_properties(4)[OF cv]
  have "code_values i d x x"
    by (simp only: related_code_values[OF code_values_related[OF certified_value_properties(2)[OF cv]] v])
  from certified_value_code_change[OF cv code_values_related[OF v] v this] show ?thesis .
qed

definition evaluates_with_certificate where
  "evaluates_with_certificate h a m \<longleftrightarrow>
    (\<forall>g s r. certified_environment g h s r \<longrightarrow>
      (\<exists>i d u. eval_exp a r d \<and> eval_exp m r u \<and>
        certified_value i d g (a_sub a s) (a_sub m s) u))"

lemma evaluates_with_certificateD:
  assumes "evaluates_with_certificate h a m" "certified_environment g h s r"
  obtains i d u where "eval_exp a r d" "eval_exp m r u" "certified_value i d g (a_sub a s) (a_sub m s) u"
  using assms unfolding evaluates_with_certificate_def by blast

lemma certified_typing_universe:
  "evaluates_with_certificate h (a_typ (Suc i)) (a_typ i)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  have up: "certified_type (Suc (Suc i)) (d_univ (Suc i)) g (a_typ (Suc i))"
    by (rule certified_type_universe[OF g]) simp
  have lo: "certified_type (Suc i) (d_univ i) g (a_typ i)"
    by (rule certified_type_universe[OF g]) simp
  note cv = certified_universe_intro[OF up lo represents_universe_literal[OF g]]
  note cast = wf_exp_eq_typ_sub[OF s]
  note univ = wf_exp_sub_universe[OF g s wf_typ[OF h, of "Suc i"]]
  from certified_value_convert[OF cv univ wf_exp_eq_sym[OF cast]]
  have v: "certified_value (Suc (Suc i)) (d_univ (Suc i)) g (a_sub (a_typ (Suc i)) s) (a_typ i) (d_univ i)" .
  have m: "wf_exp g (a_sub (a_typ (Suc i)) s) (a_sub (a_typ i) s)" by (rule wf_exp_sub[OF s wf_typ[OF h]])
  from certified_value_equal_term[OF v m convert_wf_exp_eq[OF wf_exp_eq_sym[OF cast] univ wf_exp_eq_sym[OF cast]]]
    eval_exp_typ show "\<exists>j d u. eval_exp (a_typ (Suc i)) r d \<and> eval_exp (a_typ i) r u
      \<and> certified_value j d g (a_sub (a_typ (Suc i)) s) (a_sub (a_typ i) s) u" by blast
qed

lemma certified_typing_nat:
  "evaluates_with_certificate h (a_typ 0) a_nat"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  have cu: "certified_type (Suc 0) (d_univ 0) g (a_typ 0)" by (rule certified_type_universe[OF g]) simp
  note cv = certified_universe_intro[OF cu certified_type_natural[OF g] represents_nat_literal[OF g]]
  note univ = wf_exp_sub_universe[OF g s wf_typ[OF h, of 0]]
  note cast = wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF s, of 0]]
  from certified_value_equal_term[OF certified_value_convert[OF cv univ cast]
    wf_exp_sub[OF s wf_nat[OF h]] convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]] univ cast]]
    eval_exp_nat eval_exp_typ show "\<exists>i d u. eval_exp (a_typ 0) r d \<and> eval_exp a_nat r u
      \<and> certified_value i d g (a_sub (a_typ 0) s) (a_sub a_nat s) u" by blast
qed

lemma certified_typing_zero:
  "evaluates_with_certificate h a_nat a_zero"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from natural_representation.represent_zero[OF wf_zero[OF g] wf_exp_eq_refl[OF wf_zero[OF g]]]
  have r0: "natural_representation g a_zero d_zero" .
  from certified_natural_intro[OF r0 nat_value.nat_zero]
  have cv: "certified_value 0 d_nat g a_nat a_zero d_zero" .
  note dst = wf_exp_sub_universe[OF g s wf_nat[OF h]]
  note cast = wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]
  from certified_value_equal_term[OF certified_value_convert[OF cv dst cast]
    wf_exp_sub[OF s wf_zero[OF h]] convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_zero_sub[OF s]] dst cast]]
    eval_exp_nat eval_exp_zero show "\<exists>i d u. eval_exp a_nat r d \<and> eval_exp a_zero r u
      \<and> certified_value i d g (a_sub a_nat s) (a_sub a_zero s) u" by blast
qed

lemma certified_typing_succ:
  assumes m: "wf_exp h a_nat m" and ih: "evaluates_with_certificate h a_nat m"
  shows "evaluates_with_certificate h a_nat (a_succ m)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from evaluates_with_certificateD[OF ih e] obtain i d u where ev: "eval_exp a_nat r d" "eval_exp m r u"
    and cv: "certified_value i d g (a_sub a_nat s) (a_sub m s) u" .
  from ev(1) cv have cv: "certified_value i d_nat g (a_sub a_nat s) (a_sub m s) u"
    by (simp add: eval_constructor_simps)
  note cast = wf_exp_eq_nat_sub[OF s]
  note tp = wf_nat[OF g]
  note tt = wf_exp_sub_universe[OF g s wf_nat[OF h]]
  have a: "wf_exp g a_nat (a_succ (a_sub m s))"
    by (rule wf_succ[OF convert_wf_exp[OF wf_exp_sub[OF s m] tp cast]])
  from certified_natural_elim[OF certified_value_convert[OF cv tp cast]] a wf_exp_eq_refl[OF a]
  have p: "natural_representation g (a_succ (a_sub m s)) (d_succ u)"
    by (rule natural_representation.represent_succ)
  from certified_value_properties(4)[OF cv, unfolded natural_code_values] have nat: "nat_value u u" .
  note dst = certified_value_convert[OF certified_natural_intro[OF p nat_value.nat_succ[OF nat]]
    tt wf_exp_eq_sym[OF cast], where i=i]
  note eq = convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_succ_sub[OF s m]] tt wf_exp_eq_sym[OF cast]]
  from certified_value_equal_term[OF dst wf_exp_sub[OF s wf_succ[OF m]] eq]
    eval_exp_nat eval_exp_succ[OF ev(2)]
  show "\<exists>i d u. eval_exp a_nat r d \<and> eval_exp (a_succ m) r u
      \<and> certified_value i d g (a_sub a_nat s) (a_sub (a_succ m) s) u" by blast
qed

lemma certified_typing_variable:
  "ctx_lookup x a h \<Longrightarrow> evaluates_with_certificate h a (a_var x)"
  unfolding evaluates_with_certificate_def using certified_environment_variable eval_exp_var by blast

lemma evaluation_of_declared_type:
  assumes adequacy: "evaluates_with_certificate h (a_typ j) a" and e: "certified_environment g h s r"
  obtains d where "eval_exp a r d" "certified_type j d g (a_sub a s)" "type_represents j g (a_sub a s) d"
proof -
  from evaluates_with_certificateD[OF adequacy e] obtain i t d where ev: "eval_exp (a_typ j) r t" "eval_exp a r d"
    and cert: "certified_value i t g (a_sub (a_typ j) s) (a_sub a s) d" .
  from ev(1) cert have cv: "certified_value i (d_univ j) g (a_sub (a_typ j) s) (a_sub a s) d"
    by (simp add: eval_constructor_simps)
  show thesis by (rule that[OF ev(2) certified_universe_type[OF cv]])
qed

lemma certified_binder_type:
  assumes e: "certified_environment g h s r" and a: "wf_exp h (a_typ j) a"
    and b: "wf_exp (a # h) (a_typ j) b" and ev: "eval_exp a r d"
    and dom: "type_represents j g (a_sub a s) d" and A: "certified_type i d g (a_sub a s)"
    and family: "\<And>k t x. certified_environment k (a # h) t (extend_env r x) \<Longrightarrow>
      code_values i d x x \<Longrightarrow>
      \<exists>f. eval_exp b (extend_env r x) f \<and> certified_type i f k (a_sub b t) \<and> type_represents j k (a_sub b t) f"
    and ctor: "(K = a_pi \<and> D = d_pi) \<or> (K = a_sigma \<and> D = d_sigma)"
    and valid: "valid_type_code i (D d r b)"
  shows "certified_type i (D d r b) g (a_sub (K a b) s)
    \<and> type_represents j g (a_sub (K a b) s) (D d r b)
    \<and> binder_certificate K code_certificates i d r b g (a_sub (K a b) s) (a_sub a s) (a_sub b (q s))"
proof -
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note as = wf_exp_sub_universe[OF g s a]
  have bs: "wf_exp (a_sub a s # g) (a_typ j) (a_sub b (q s))"
    by (rule wf_exp_sub_universe[OF wf_ctx_extend[OF g as] wf_sub_lift[OF s a] b])
  have orig: "wf_exp h (a_typ j) (K a b)" using ctor a b by (auto intro: wf_pi wf_sigma)
  have cast: "wf_exp_eq g (a_typ j) (a_sub (K a b) s) (K (a_sub a s) (a_sub b (q s)))"
    using ctor wf_exp_eq_pi_sub[OF s a b] wf_exp_eq_sigma_sub[OF s a b] by auto
  have cod: "type_represents j (a_sub (a_sub a s) t # k) (a_sub (a_sub b (q s)) (q t)) f"
    if t: "context_weakening g k t" and f: "eval_exp b (extend_env r (d_neut d (d_var (length k)))) f"
    for k t f
  proof -
    note fresh = certified_fresh_argument[OF A t all_certificates_reflect_neutrals]
    from family[OF certified_environment_lift_weaken[OF e a ev A t] certified_value_properties(4)[OF fresh]]
    obtain f' where f': "eval_exp b (extend_env r (d_neut d (d_var (length k)))) f'"
      and tr: "type_represents j (a_sub (a_sub a s) t # k) (a_sub b (a_compose (q s) (q t))) f'" by blast
    from context_weakening_sub[OF t] have sub: "wf_sub k g t" .
    from wf_sub_contexts[OF sub] have k: "wf_ctx k" by blast
    let ?l = "a_sub (a_sub a s) t # k"
    have l: "wf_ctx ?l" by (rule wf_ctx_extend[OF k wf_exp_sub_universe[OF k sub as]])
    note q = wf_sub_lift[OF sub as]
    note wf = wf_exp_sub_universe[OF l q bs]
    note eq = wf_exp_eq_compose_universe[OF q wf_sub_lift[OF s a] b]
    from represents_type_equal[OF tr wf eq] eval_unique(1)[OF f' f]
    show ?thesis by simp
  qed
  have bind: "binder_certificate K code_certificates i d r b g (a_sub (K a b) s) (a_sub a s) (a_sub b (q s))"
    unfolding binder_certificate_def
  proof (intro conjI allI impI)
    show "\<exists>l. wf_exp g (a_typ l) (a_sub a s) \<and> wf_exp (a_sub a s # g) (a_typ l) (a_sub b (q s))
       \<and> wf_exp_eq g (a_typ l) (a_sub (K a b) s) (K (a_sub a s) (a_sub b (q s)))" using as bs cast by blast
    show "certified_type i d g (a_sub a s)" by (rule A)
  next
    fix k t m x
    assume t: "context_weakening g k t" and m: "certified_value i d k (a_sub (a_sub a s) t) m x"
    from family[OF certified_environment_extend_weaken[OF e a ev t m] certified_value_properties(4)[OF m]]
    obtain f where f: "eval_exp b (extend_env r x) f"
      and tr: "certified_type i f k (a_sub b (a_extend (a_compose s t) m))" by blast
    from certified_value_properties(3)[OF m] have mm: "wf_exp k (a_sub (a_sub a s) t) m"
      unfolding represents_def by blast
    note t = context_weakening_sub[OF t]
    from wf_sub_contexts[OF t] have k: "wf_ctx k" by blast
    note dst = wf_exp_sub_universe[OF k wf_sub_extend[OF t as mm] bs]
    note eq = wf_exp_eq_lift_extend[OF s t a mm b]
    from f certified_type_convert[OF tr dst wf_exp_eq_sym[OF eq]]
    show "\<exists>f. eval_exp b (extend_env r x) f \<and>
      certified_type i f k (a_sub (a_sub b (q s)) (a_extend t m))" by blast
  qed
  have tr: "type_represents j g (K (a_sub a s) (a_sub b (q s))) (D d r b)"
    using ctor represents_pi[OF dom bs cod] represents_sigma[OF dom bs cod] by auto
  have tr': "type_represents j g (a_sub (K a b) s) (D d r b)"
    using represents_type_equal[OF tr wf_exp_sub_universe[OF g s orig] wf_exp_eq_sym[OF cast]] by simp
  have ct: "certified_type i (D d r b) g (a_sub (K a b) s)"
  proof -
    from ctor show ?thesis
    proof (elim disjE conjE)
      assume K: "K = a_pi" and D: "D = d_pi"
      show ?thesis unfolding K D
      proof (rule certified_type_intro[OF code_certificates_pi[OF valid[unfolded D]] tr'[unfolded K D]])
        from bind[unfolded K] show "\<exists>a' c'. binder_certificate a_pi code_certificates i d r b g (a_sub (a_pi a b) s) a' c'"
          by blast
      qed
    next
      assume K: "K = a_sigma" and D: "D = d_sigma"
      show ?thesis unfolding K D
      proof (rule certified_type_intro[OF code_certificates_sigma[OF valid[unfolded D]] tr'[unfolded K D]])
        from bind[unfolded K] show "\<exists>a' c'. binder_certificate a_sigma code_certificates i d r b g (a_sub (a_sigma a b) s) a' c'"
          by blast
      qed
    qed
  qed
  from ct tr' bind show ?thesis by blast
qed

lemma certified_typing_binder:
  assumes a: "wf_exp h (a_typ j) a" and b: "wf_exp (a # h) (a_typ j) b"
    and A: "evaluates_with_certificate h (a_typ j) a" and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and ctor: "(K = a_pi \<and> D = d_pi) \<or> (K = a_sigma \<and> D = d_sigma)"
  shows "evaluates_with_certificate h (a_typ j) (K a b)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from evaluation_of_declared_type[OF A e]
  obtain d where d: "eval_exp a r d" and C: "certified_type j d g (a_sub a s)" "type_represents j g (a_sub a s) d"
    .
  have wf: "wf_exp h (a_typ j) (K a b)" using ctor a b by (auto intro: wf_pi wf_sigma)
  have eval: "eval_exp (K a b) r (D d r b)" using ctor d by (auto intro: eval_exp_pi eval_exp_sigma)
  from declarative_exp_semantics[OF wf, unfolded semantic_expression_universe] certified_environment_related[OF e]
  obtain p qv R where p: "eval_exp (K a b) r p" and sem: "type_relation j p qv R" by blast
  from eval_unique(1)[OF p eval] valid_code_left[OF sem] have valid: "valid_type_code j (D d r b)" by simp
  have fam: "\<exists>f. eval_exp b (extend_env r x) f \<and> certified_type j f k (a_sub b t) \<and> type_represents j k (a_sub b t) f"
    if x: "certified_environment k (a # h) t (extend_env r x)" "code_values j d x x" for k t x
  proof -
    from evaluates_with_certificateD[OF B x(1)] obtain i g' u where ev: "eval_exp (a_typ j) (extend_env r x) g'"
      "eval_exp b (extend_env r x) u" and b': "certified_value i g' k (a_sub (a_typ j) t) (a_sub b t) u" .
    from ev(1) b' have cv: "certified_value i (d_univ j) k (a_sub (a_typ j) t) (a_sub b t) u"
      by (simp add: eval_constructor_simps)
    from ev(2) certified_universe_type[OF cv] show ?thesis by blast
  qed
  note res = certified_binder_type[OF e a b d C(2,1) fam ctor valid]
  have u: "certified_type (Suc j) (d_univ j) g (a_typ j)"
    by (rule certified_type_universe[OF g]) simp
  note ty = certified_universe_intro[OF u res[THEN conjunct1] res[THEN conjunct2, THEN conjunct1]]
  from certified_value_convert[OF ty wf_exp_sub_universe[OF g s wf_typ[OF h]]
    wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF s]]] eval eval_exp_typ
  show "\<exists>i d u. eval_exp (a_typ j) r d \<and> eval_exp (K a b) r u
      \<and> certified_value i d g (a_sub (a_typ j) s) (a_sub (K a b) s) u" by blast
qed

lemma certified_function_intro:
  assumes ty: "certified_type i (d_pi d r b) g ab"
    and m: "wf_exp g ab m" and mem: "code_values i (d_pi d r b) v v"
    and obs: "function_certificate code_certificates i d r b g ab m v"
  shows "certified_value i (d_pi d r b) g ab m v"
proof -
  from obs obtain a c where bind: "binder_certificate a_pi code_certificates i d r b g ab a c"
    and app: "\<And>h s n x. context_weakening g h s \<Longrightarrow> certified_value i d h (a_sub a s) n x
        \<Longrightarrow> \<exists>e u. eval_exp b (extend_env r x) e \<and> eval_app v x u \<and>
           certified_value i e h (a_sub c (a_extend s n)) (a_app (a_sub m s) n) u"
    unfolding function_certificate_def by blast
  from bind obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (a_pi a c)" and A: "certified_type i d g a"
    unfolding binder_certificate_def by blast
  note wfm = convert_wf_exp[OF m wf_pi[OF ac] eq]
  from certified_type_representation[OF A] obtain l where dom: "type_represents l g a d" .
  from wf_exp_context[OF ac(2)] have g': "wf_ctx (a # g)" .
  have body: "value_represents (a_sub a s # h) (a_sub c (q s))
      (a_app (a_sub (a_sub m s) a_weaken) (a_var 0)) e u"
    if s: "context_weakening g h s" and ev: "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e"
      "eval_app v (d_neut d (d_var (length h))) u" for h s e u
  proof -
    let ?a = "a_sub a s"
    let ?h = "?a # h"
    let ?st = "a_compose s a_weaken"
    note sub = context_weakening_sub[OF s]
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    note as = wf_exp_sub_universe[OF h sub ac(1)]
    note hw = wf_ctx_extend[OF h as]
    note w = context_weakening.weakening_step[OF hw]
    note x = certified_fresh_argument[OF A s all_certificates_reflect_neutrals]
    from app[OF context_weakening.weakening_compose[OF s w] x]
    obtain e' u' where ev': "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e'"
      "eval_app v (d_neut d (d_var (length h))) u'"
      and res: "certified_value i e' ?h (a_sub c (q s)) (a_app (a_sub m ?st) (a_var 0)) u'"
      by (auto simp: q_def)
    from certified_value_properties(3)[OF x] have var: "wf_exp ?h (a_sub a ?st) (a_var 0)" unfolding represents_def by blast
    note eqterms = wf_exp_eq_nested_application[OF sub context_weakening_sub[OF w] ac wfm var]
    from certified_value_properties(3)[OF certified_value_equal_term[OF res eqterms[folded q_def]]]
      eval_unique(1)[OF ev(1) ev'(1)] eval_unique(3)[OF ev(2) ev'(2)] show ?thesis by simp
  qed
  have "value_represents g (a_pi a c) m (d_pi d r b) v"
    by (rule represents_fn[OF universe_represents_cumulative[OF dom max.cobounded1]
      wf_exp_cumulative[OF g' ac(2) max.cobounded2] wfm body])
  from represents_convert_formed[OF this certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]]
  have vr: "value_represents g ab m (d_pi d r b) v" .
  show ?thesis by (rule certified_value_intro[OF code_certificates_pi[OF certified_type_valid[OF ty]] ty vr mem obs])
qed

lemma certified_product_intro:
  assumes ty: "certified_type i (d_sigma d r b) g ab"
    and tm: "wf_exp g ab m" and mem: "code_values i (d_sigma d r b) v v"
    and product: "product_certificate code_certificates i d r b g ab m v"
  shows "certified_value i (d_sigma d r b) g ab m v"
proof -
  let ?parent = "d_sigma d r b"
  let ?v = "v"
  note valid = certified_type_valid[OF ty]
  note unfold = code_certificates_sigma[OF valid]
  from product obtain a c where bind: "binder_certificate a_sigma code_certificates i d r b g ab a c"
    and obs: "\<And>h s. context_weakening g h s \<Longrightarrow>
      \<exists>x y e. eval_fst v x \<and> eval_snd v y \<and> eval_exp b (extend_env r x) e \<and>
        certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x \<and>
        certified_value i e h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y"
    unfolding product_certificate_def by blast
  from bind obtain j where ac: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ j) c"
    and eq: "wf_exp_eq g (a_typ j) ab (a_sigma a c)" and A: "certified_type i d g a"
    unfolding binder_certificate_def by blast
  note m = convert_wf_exp[OF tm wf_sigma[OF ac] eq]
  from certified_type_representation[OF A] obtain l where dom: "type_represents l g a d" .
  from wf_exp_context[OF ac(2)] have g': "wf_ctx (a # g)" .
  have family: "\<exists>j. type_represents j (a_sub a s # h) (a_sub c (q s)) e"
    if s: "context_weakening g h s" and ev: "eval_exp b (extend_env r (d_neut d (d_var (length h)))) e" for h s e
  proof -
    obtain j where "type_represents j (a_sub a s # h) (a_sub c (q s)) e"
      by (rule certified_type_representation[OF certified_child_type_in_binder[OF all_certificates_reflect_neutrals bind s ev]]) blast
    then show ?thesis by blast
  qed
  have observations: "value_represents h (a_sub a s) (a_fst (a_sub m s)) d x \<and>
    value_represents h (a_sub (a_sub c (q s)) (a_extend a_id (a_fst (a_sub m s)))) (a_snd (a_sub m s)) e y"
    if s: "context_weakening g h s" and ev: "eval_fst ?v x" "eval_snd ?v y" "eval_exp b (extend_env r x) e" for h s x y e
  proof -
    from obs[OF s] obtain x' y' e' where ev': "eval_fst ?v x'" "eval_snd ?v y'" "eval_exp b (extend_env r x') e'"
      and projection: "certified_value i d h (a_sub a s) (a_fst (a_sub m s)) x'"
        "certified_value i e' h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) y'" by blast
    from eval_fst_unique[OF ev(1) ev'(1)] eval_unique(4)[OF ev(2) ev'(2)]
    have ev_eq: "x' = x" "y' = y" by simp_all
    from ev_eq(1) ev(3) ev'(3) have "e' = e" by (metis eval_unique(1))
    from certified_value_properties(3)[OF projection(1)] certified_value_properties(3)[OF projection(2)] this ev_eq
    have vr: "value_represents h (a_sub a s) (a_fst (a_sub m s)) d x"
      "value_represents h (a_sub c (a_extend s (a_fst (a_sub m s)))) (a_snd (a_sub m s)) e y" by simp_all
    from vr(1) have x: "wf_exp h (a_sub a s) (a_fst (a_sub m s))" unfolding represents_def by blast
    note sub = context_weakening_sub[OF s]
    from wf_sub_contexts[OF sub] have h: "wf_ctx h" by blast
    note as = wf_exp_sub_universe[OF h sub ac(1)]
    note bs = wf_exp_sub_universe[OF wf_ctx_extend[OF h as] wf_sub_lift[OF sub ac(1)] ac(2)]
    from vr(1) represents_convert[OF vr(2) wf_exp_instantiate[OF as bs x]
      wf_exp_eq_sym[OF wf_exp_eq_lift_instance[OF sub ac x]]]
    show ?thesis by blast
  qed
  have "value_represents g (a_sigma a c) m ?parent ?v"
    by (rule represents_pair_general[OF universe_represents_cumulative[OF dom max.cobounded1]
      wf_exp_cumulative[OF g' ac(2) max.cobounded2] m family observations])
  from represents_convert_formed[OF this certified_type_formed[OF ty] wf_exp_eq_sym[OF eq]]
  have vr: "value_represents g ab m ?parent ?v" .
  show ?thesis by (rule certified_value_intro[OF unfold ty vr mem product])
qed

lemma wf_exp_eq_application_fn_substitutions:
  assumes s: "wf_sub g h s" and t: "wf_sub k g t"
    and a: "wf_exp h (a_typ j) a" and b: "wf_exp (a # h) (a_typ j) b"
    and m: "wf_exp (a # h) b m" and n: "wf_exp k (a_sub (a_sub a s) t) n"
  shows "wf_exp_eq k (a_sub (a_sub b (q s)) (a_extend t n))
    (a_app (a_sub (a_sub (a_fn a m) s) t) n) (a_sub m (a_extend (a_compose s t) n))"
proof -
  note st = wf_sub_compose[OF t s]
  from wf_sub_contexts[OF st] have k: "wf_ctx k" by blast
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note ast = wf_exp_sub_universe[OF k st a]
  note n' = convert_wf_exp[OF n ast wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t s a]]]
  note bs = wf_exp_sub_universe[OF wf_ctx_extend[OF g wf_exp_sub_universe[OF g s a]] wf_sub_lift[OF s a] b]
  have bst: "wf_exp (a_sub a (a_compose s t) # k) (a_typ j) (a_sub b (q (a_compose s t)))"
    by (rule wf_exp_sub_universe[OF wf_ctx_extend[OF k ast] wf_sub_lift[OF st a] b])
  note stm = wf_exp_sub[OF wf_sub_lift[OF st a] m]
  note norm = wf_pi[OF ast bst]
  note eqtyp = wf_exp_eq_pi_sub[OF st a b]
  note u0 = wf_exp_eq_sym[OF wf_exp_eq_sub_compose[OF t s wf_fn[OF a m]]]
  note u1 = wf_exp_eq_fn_sub[OF st a m]
  note source = convert_wf_exp_eq[OF wf_exp_eq_trans[OF u0 u1] norm eqtyp]
  note congr = wf_exp_eq_app_cong[OF ast bst source wf_exp_eq_refl[OF n']]
  note beta = wf_exp_eq_pi_beta[OF ast bst stm n']
  note e = wf_sub_instantiate[OF ast n']
  note q = wf_sub_lift[OF st a]
  have dst: "wf_exp k (a_typ j) (a_sub (a_sub b (q s)) (a_extend t n))"
    by (rule wf_exp_sub_universe[OF k wf_sub_extend[OF t wf_exp_sub_universe[OF g s a] n] bs])
  note d0 = wf_exp_eq_lift_instance[OF st a b n']
  note d1 = wf_exp_eq_lift_extend[OF s t a n b]
  note eqty = wf_exp_eq_trans[OF d0 wf_exp_eq_sym[OF d1]]
  note meq = wf_exp_eq_sym[OF wf_exp_eq_sub_compose[OF e q m]]
  note seq = wf_sub_eq_lift_instantiate[OF st a n']
  have meq': "wf_exp_eq k (a_sub b (a_compose (q (a_compose s t)) (a_extend a_id n)))
    (a_sub m (a_compose (q (a_compose s t)) (a_extend a_id n))) (a_sub m (a_extend (a_compose s t) n))"
    by (rule wf_exp_eq_sub_cong[OF wf_exp_eq_refl[OF m] seq])
  note tycom = wf_exp_eq_compose_universe[OF e q b]
  note bty = wf_exp_instantiate[OF ast bst n']
  note mid = convert_wf_exp_eq[OF meq bty tycom]
  note rhs = convert_wf_exp_eq[OF meq' bty tycom]
  from convert_wf_exp_eq[OF wf_exp_eq_trans[OF wf_exp_eq_trans[OF congr beta] wf_exp_eq_trans[OF mid rhs]] dst eqty]
  show ?thesis .
qed

lemma evaluation_of_wellformed_code:
  assumes a: "wf_exp h (a_typ j) a" and env: "certified_environment g h s r" and ev: "eval_exp a r d"
  shows "valid_type_code j d"
proof -
  note relation = declarative_exp_semantics[OF a, unfolded semantic_expression_universe]
  from spec[OF spec[OF relation, of r], of r, THEN mp, OF certified_environment_related[OF env]]
  obtain e f R where "eval_exp a r e" "type_relation j e f R" by blast
  from valid_code_left[OF this(2)] eval_unique(1)[OF this(1) ev] show ?thesis by simp
qed

lemma certified_typing_lambda:
  assumes wf: "wf_exp h (a_typ j) a" "wf_exp (a # h) (a_typ j) b" "wf_exp (a # h) b m"
    and A: "evaluates_with_certificate h (a_typ j) a"
    and B: "\<And>k t x. certified_environment k (a # h) t x \<Longrightarrow>
      \<exists>l c. eval_exp b x c \<and> certified_type l c k (a_sub b t) \<and> type_represents j k (a_sub b t) c"
    and M: "evaluates_with_certificate (a # h) b m"
  shows "evaluates_with_certificate h (a_pi a b) (a_fn a m)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note fn = wf_fn[OF wf(1,3)]
  from evaluation_of_declared_type[OF A e]
  obtain d where d: "eval_exp a r d" and C: "certified_type j d g (a_sub a s)" "type_represents j g (a_sub a s) d"
    .
  let ?pi = "d_pi d r b"
  let ?fn = "d_fn r m"
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?m = "a_sub (a_fn a m) s"
  let ?ab = "a_sub (a_pi a b) s"
  note pi = eval_exp_pi[OF d, of b]
  note ef = eval_exp_fn[of a m r]
  obtain i c u where raw: "eval_exp (a_pi a b) r c" "eval_exp (a_fn a m) r u"
    "valid_type_code i c" "code_values i c u u"
    by (rule certified_environment_exp_values[OF e fn]) (rule that)
  from eval_unique(1)[OF raw(1) pi] eval_unique(1)[OF raw(2) ef] raw(3,4)
  have valid: "valid_type_code i ?pi" and member: "code_values i ?pi ?fn ?fn" by simp_all
  note DA = certified_type_same_rank[OF C(1) valid_pi_code_domain[OF valid]]
  have fam: "\<exists>f. eval_exp b (extend_env r x) f \<and> certified_type i f k (a_sub b t) \<and> type_represents j k (a_sub b t) f"
    if x: "certified_environment k (a # h) t (extend_env r x)" "code_values i d x x" for k t x
  proof -
    from B[OF x(1)] obtain rank c where c: "eval_exp b (extend_env r x) c"
      and ct: "certified_type rank c k (a_sub b t)" and tr: "type_represents j k (a_sub b t) c" by blast
    from related_pi_code_children[OF valid x(2)]
    obtain c' c'' where c': "eval_exp b (extend_env r x) c'" "valid_type_code i c'" .
    from eval_unique(1)[OF c c'(1)] c'(2) have valid': "valid_type_code i c" by simp
    from c tr certified_type_same_rank[OF ct valid'] show ?thesis by blast
  qed
  have ctor: "(a_pi = a_pi \<and> d_pi = d_pi) \<or> (a_pi = a_sigma \<and> d_pi = d_sigma)" by simp
  note typed = certified_binder_type[OF e wf(1,2) d C(2) DA fam ctor valid]
  have T: "certified_type i ?pi g ?ab" using typed by blast
  show "\<exists>i d u. eval_exp (a_pi a b) r d \<and> eval_exp (a_fn a m) r u
      \<and> certified_value i d g ?ab ?m u"
  proof -
    note fB = typed[THEN conjunct2, THEN conjunct2]
    have app: "\<exists>c u. eval_exp b (extend_env r x) c \<and> eval_app ?fn x u \<and>
      certified_value i c k (a_sub ?b (a_extend t n)) (a_app (a_sub ?m t) n) u"
      if t: "context_weakening g k t" and n: "certified_value i d k (a_sub ?a t) n x" for k t n x
    proof -
      note sub = context_weakening_sub[OF t]
      from wf_sub_contexts[OF sub] have k: "wf_ctx k" by blast
      from evaluates_with_certificateD[OF M certified_environment_extend_weaken[OF e wf(1) d t n]]
      obtain l c u where ev: "eval_exp b (extend_env r x) c" "eval_exp m (extend_env r x) u"
        and cv: "certified_value l c k (a_sub b (a_extend (a_compose s t) n)) (a_sub m (a_extend (a_compose s t) n)) u" .
      from related_pi_code_children[OF valid certified_value_properties(4)[OF n]]
      obtain c' c'' where c': "eval_exp b (extend_env r x) c'" "valid_type_code i c'" .
      from eval_unique(1)[OF ev(1) c'(1)] c'(2) have valid': "valid_type_code i c" by simp
      from certified_value_properties(3)[OF n] have nn: "wf_exp k (a_sub ?a t) n" unfolding represents_def by blast
      note ast = wf_exp_sub_universe[OF g s wf(1)]
      note bst = wf_exp_sub_universe[OF wf_ctx_extend[OF g ast] wf_sub_lift[OF s wf(1)] wf(2)]
      note dst = wf_exp_sub_universe[OF k wf_sub_extend[OF sub ast nn] bst]
      note cast = wf_exp_eq_sym[OF wf_exp_eq_lift_extend[OF s sub wf(1) nn wf(2)]]
      note rw = wf_exp_eq_sym[OF wf_exp_eq_application_fn_substitutions[OF s sub wf nn]]
      note app_a = wf_exp_sub_universe[OF k sub ast]
      note app_b = wf_exp_sub_universe[OF wf_ctx_extend[OF k app_a] wf_sub_lift[OF sub ast] bst]
      note lam = convert_wf_exp[OF wf_exp_sub[OF s fn] wf_pi[OF ast bst] wf_exp_eq_pi_sub[OF s wf(1,2)]]
      note weakened = convert_wf_exp[OF wf_exp_sub[OF sub lam] wf_pi[OF app_a app_b] wf_exp_eq_pi_sub[OF sub ast bst]]
      note res = convert_wf_exp[OF wf_app[OF app_a app_b weakened nn] dst wf_exp_eq_lift_instance[OF sub ast bst nn]]
      from certified_value_equal_term[OF certified_value_convert[OF certified_value_same_rank[OF cv valid'] dst cast] res rw]
        ev(1) eval_app_fn[OF ev(2)] show ?thesis by blast
    qed
    have obs: "function_certificate code_certificates i d r b g ?ab ?m ?fn"
      using fB app unfolding function_certificate_def by blast
    from pi ef certified_function_intro[OF T wf_exp_sub[OF s fn] member obs] show ?thesis by blast
  qed
qed

definition evaluates_certified_substitution where
  "evaluates_certified_substitution h k t \<longleftrightarrow>
    (\<forall>g s r. certified_environment g h s r \<longrightarrow>
      (\<exists>r'. eval_sub t r r' \<and> certified_environment g k (a_compose t s) r'))"

lemma evaluates_certified_substitutionD:
  assumes "evaluates_certified_substitution h k t" "certified_environment g h s r"
  obtains r' where "eval_sub t r r'" "certified_environment g k (a_compose t s) r'"
  using assms unfolding evaluates_certified_substitution_def by blast

lemma certified_typing_substitution:
  assumes t: "wf_sub h k t" and m: "wf_exp k a m"
    and it: "evaluates_certified_substitution h k t" and im: "evaluates_with_certificate k a m"
  shows "evaluates_with_certificate h (a_sub a t) (a_sub m t)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  from evaluates_certified_substitutionD[OF it e] obtain r' where t': "eval_sub t r r'"
    and c: "certified_environment g k (a_compose t s) r'" .
  from evaluates_with_certificateD[OF im c] obtain i d u where ev: "eval_exp a r' d" "eval_exp m r' u"
    and v: "certified_value i d g (a_sub a (a_compose t s)) (a_sub m (a_compose t s)) u" .
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from wf_exp_type_formed[OF m] obtain j where a: "wf_exp k (a_typ j) a" by blast
  have dst: "wf_exp g (a_typ j) (a_sub (a_sub a t) s)"
    by (rule wf_exp_sub_universe[OF g s wf_exp_sub_universe[OF h t a]])
  note eq = wf_exp_eq_compose_universe[OF s t a]
  note m' = wf_exp_sub[OF s wf_exp_sub[OF t m]]
  note rewrite = convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF s t m] dst eq]
  from certified_value_equal_term[OF certified_value_convert[OF v dst eq] m' rewrite] eval_exp_sub[OF t' ev(1)] eval_exp_sub[OF t' ev(2)]
  show "\<exists>i d u. eval_exp (a_sub a t) r d \<and> eval_exp (a_sub m t) r u
      \<and> certified_value i d g (a_sub (a_sub a t) s) (a_sub (a_sub m t) s) u" by blast
qed

lemma certified_substitution_id:
  "evaluates_certified_substitution h h a_id"
  unfolding evaluates_certified_substitution_def
  by (meson certified_environment_convert certified_environment_sub eval_sub_id wf_sub_compose wf_sub_contexts
    wf_sub_eq_id_compose_right wf_sub_id)

lemma certified_substitution_weaken:
  "evaluates_certified_substitution (a # h) h a_weaken"
  unfolding evaluates_certified_substitution_def
  by (meson certified_environment_drop eval_sub_weaken)

lemma certified_substitution_compose:
  assumes s: "wf_sub h k s" and t: "wf_sub k l t"
    and cs: "evaluates_certified_substitution h k s" and ct: "evaluates_certified_substitution k l t"
  shows "evaluates_certified_substitution h l (a_compose t s)"
  unfolding evaluates_certified_substitution_def
proof (intro allI impI)
  fix g x r
  assume e: "certified_environment g h x r"
  from evaluates_certified_substitutionD[OF cs e] obtain r' where s': "eval_sub s r r'"
    and r': "certified_environment g k (a_compose s x) r'" .
  from evaluates_certified_substitutionD[OF ct r'] obtain r'' where t': "eval_sub t r' r''"
    and r'': "certified_environment g l (a_compose t (a_compose s x)) r''" .
  note x = certified_environment_sub[OF e]
  note st = wf_sub_compose[OF s t]
  note eq = wf_sub_eq_compose_assoc[OF t s x]
  from certified_environment_convert[OF r'' wf_sub_compose[OF x st] eq]
    eval_sub_compose[OF s' t']
  show "\<exists>r'. eval_sub (a_compose t s) r r' \<and> certified_environment g l (a_compose (a_compose t s) x) r'" by blast
qed

lemma certified_substitution_extend:
  assumes s: "wf_sub h k s" and a: "wf_exp k (a_typ j) a" and m: "wf_exp h (a_sub a s) m"
    and cs: "evaluates_certified_substitution h k s" and cm: "evaluates_with_certificate h (a_sub a s) m"
  shows "evaluates_certified_substitution h (a # k) (a_extend s m)"
  unfolding evaluates_certified_substitution_def
proof (intro allI impI)
  fix g x r
  assume e: "certified_environment g h x r"
  from evaluates_certified_substitutionD[OF cs e] obtain r' where s': "eval_sub s r r'"
    and r': "certified_environment g k (a_compose s x) r'" .
  from evaluates_with_certificateD[OF cm e] obtain i d u where ev: "eval_exp (a_sub a s) r d" "eval_exp m r u"
    and cv: "certified_value i d g (a_sub (a_sub a s) x) (a_sub m x) u" .
  from ev(1) obtain r'' where evs: "eval_sub s r r''" "eval_exp a r'' d" by (auto simp: eval_constructor_simps)
  note unique = eval_unique_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
    THEN conjunct2, rule_format]
  from evs(2) unique[OF evs(1) s'] have d: "eval_exp a r' d" by simp
  note x = certified_environment_sub[OF e]
  from wf_sub_contexts[OF x] have g: "wf_ctx g" by blast
  note dst = wf_exp_sub_universe[OF g wf_sub_compose[OF x s] a]
  note eq = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF x s a]]
  note ext = certified_environment_extend[OF r' a d certified_value_convert[OF cv dst eq]]
  from certified_environment_convert[OF ext wf_sub_compose[OF x wf_sub_extend[OF s a m]]
    wf_sub_eq_extend_compose[OF s a m x]] eval_sub_extend[OF s' ev(2)]
  show "\<exists>r'. eval_sub (a_extend s m) r r' \<and> certified_environment g (a # k) (a_compose (a_extend s m) x) r'" by blast
qed

lemma certified_equation_intro:
  assumes a: "type_represents j g a d" and A: "certified_type i d g a"
    and M: "certified_value i d g a m x" and N: "certified_value i d g a n y"
    and valid: "valid_type_code i (d_eq d x y)"
  shows "certified_type i (d_eq d x y) g (a_eq a m n)"
proof -
  note rep = represents_eq[OF a certified_value_properties(3)[OF M] certified_value_properties(3)[OF N]]
  from rep a have typed: "wf_exp g (a_typ j) (a_eq a m n)" "wf_exp g (a_typ j) a"
    unfolding represents_def by blast+
  have eq: "equation_certificate code_certificates i d x y g (a_eq a m n) a m n"
    unfolding equation_certificate_def using typed(2) wf_exp_eq_refl[OF typed(1)] A M N by blast
  show ?thesis by (rule certified_type_intro[OF code_certificates_equation[OF valid] rep]) (use eq in blast)
qed

lemma certified_reflexivity_intro:
  assumes a: "type_represents j g a d" and A: "certified_type i d g a"
    and M: "certified_value i d g a m x" and valid: "valid_type_code i (d_eq d x x)"
  shows "certified_value i (d_eq d x x) g (a_eq a m m) (a_refl a m) (d_refl x)"
proof -
  note typed = certified_equation_intro[OF a A M M valid]
  note rep = represents_refl[OF a certified_value_properties(3)[OF M]]
  from rep a have wf: "wf_exp g (a_eq a m m) (a_refl a m)" "wf_exp g (a_typ j) a"
    unfolding represents_def by blast+
  from certified_value_properties(3)[OF M] have mt: "wf_exp g a m" unfolding represents_def by blast
  have eq: "equation_certificate code_certificates i d x x g (a_eq a m m) a m m"
    unfolding equation_certificate_def
    using wf(2) wf_exp_eq_refl[OF wf_eq[OF wf(2) mt mt]] A M by blast
  have obs: "equality_certificate code_certificates i d x x g (a_eq a m m) (a_refl a m) (d_refl x)"
    unfolding equality_certificate_def using eq M wf_exp_eq_refl[OF wf(1)] by blast
  have mem: "code_values i (d_eq d x x) (d_refl x) (d_refl x)"
    unfolding equation_code_values[OF valid]
    by (rule equality_value.eq_reflexive) (rule certified_value_properties(4)[OF M])+
  show ?thesis
    by (rule certified_value_intro[OF code_certificates_equation[OF valid] typed rep mem obs])
qed

lemma certified_typing_equation:
  assumes wf: "wf_exp h (a_typ j) a" "wf_exp h a m" "wf_exp h a n"
    and A: "evaluates_with_certificate h (a_typ j) a"
    and M: "evaluates_with_certificate h a m" and N: "evaluates_with_certificate h a n"
  shows "evaluates_with_certificate h (a_typ j) (a_eq a m n)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from evaluation_of_declared_type[OF A e]
  obtain d where d: "eval_exp a r d" and C: "certified_type j d g (a_sub a s)"
    "type_represents j g (a_sub a s) d" .
  from evaluates_with_certificateD[OF M e] obtain i d' x where mev: "eval_exp a r d'" "eval_exp m r x"
    and left: "certified_value i d' g (a_sub a s) (a_sub m s) x" .
  from evaluates_with_certificateD[OF N e] obtain k d'' y where nev: "eval_exp a r d''" "eval_exp n r y"
    and right: "certified_value k d'' g (a_sub a s) (a_sub n s) y" .
  from eval_unique(1)[OF d mev(1)] eval_unique(1)[OF d nev(1)] left right
  have obs: "certified_value i d g (a_sub a s) (a_sub m s) x" "certified_value k d g (a_sub a s) (a_sub n s) y"
    by simp_all
  note v = certified_type_valid[OF C(1)]
  note obs = certified_value_same_rank[OF obs(1) v] certified_value_same_rank[OF obs(2) v]
  note eval = eval_exp_eq[OF d mev(2) nev(2)]
  note valid = evaluation_of_wellformed_code[OF wf_eq[OF wf] e eval]
  note cast = wf_exp_eq_eq_sub[OF s wf]
  note dest = wf_exp_sub_universe[OF g s wf_eq[OF wf]]
  note ct = certified_type_convert[OF certified_equation_intro[OF C(2,1) obs valid] dest wf_exp_eq_sym[OF cast]]
  note tr = represents_type_equal[OF represents_eq[OF C(2) certified_value_properties(3)[OF obs(1)]
    certified_value_properties(3)[OF obs(2)]] dest wf_exp_eq_sym[OF cast], simplified]
  have u: "certified_type (Suc j) (d_univ j) g (a_typ j)"
    by (rule certified_type_universe[OF g]) simp
  note cv = certified_universe_intro[OF u ct tr]
  from certified_value_convert[OF cv wf_exp_sub_universe[OF g s wf_typ[OF h]]
    wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF s]]] eval eval_exp_typ
  show "\<exists>i d u. eval_exp (a_typ j) r d \<and> eval_exp (a_eq a m n) r u
      \<and> certified_value i d g (a_sub (a_typ j) s) (a_sub (a_eq a m n) s) u" by blast
qed

lemma certified_typing_reflexivity:
  assumes wf: "wf_exp h (a_typ j) a" "wf_exp h a m"
    and A: "evaluates_with_certificate h (a_typ j) a" and M: "evaluates_with_certificate h a m"
  shows "evaluates_with_certificate h (a_eq a m m) (a_refl a m)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  from evaluation_of_declared_type[OF A e] obtain d where d: "eval_exp a r d"
    and C: "certified_type j d g (a_sub a s)" "type_represents j g (a_sub a s) d" .
  from evaluates_with_certificateD[OF M e] obtain i d' x where ev: "eval_exp a r d'" "eval_exp m r x"
    and cx: "certified_value i d' g (a_sub a s) (a_sub m s) x" .
  from eval_unique(1)[OF ev(1) d] cx have cx: "certified_value i d g (a_sub a s) (a_sub m s) x" by simp
  note v = certified_value_same_rank[OF cx certified_type_valid[OF C(1)]]
  note eval = eval_exp_eq[OF d ev(2,2)]
  note eq = wf_eq[OF wf(1,2,2)]
  note valid = evaluation_of_wellformed_code[OF eq e eval]
  note cast = wf_exp_eq_sym[OF wf_exp_eq_eq_sub[OF s wf(1,2,2)]]
  note dst = wf_exp_sub_universe[OF g s eq]
  note cv = certified_value_convert[OF certified_reflexivity_intro[OF C(2,1) v valid] dst cast]
  note mv = wf_exp_sub[OF s wf_refl[OF wf]]
  from certified_value_equal_term[OF cv mv wf_exp_eq_sym[OF wf_exp_eq_refl_sub[OF s wf]]] eval eval_exp_refl[OF ev(2)]
  show "\<exists>i d u. eval_exp (a_eq a m m) r d \<and> eval_exp (a_refl a m) r u \<and>
    certified_value i d g (a_sub (a_eq a m m) s) (a_sub (a_refl a m) s) u" by blast
qed

lemma certified_typing_application:
  assumes wf: "wf_exp h (a_typ j) a" "wf_exp (a # h) (a_typ j) b"
    "wf_exp h (a_pi a b) m" "wf_exp h a n"
    and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and M: "evaluates_with_certificate h (a_pi a b) m" and N: "evaluates_with_certificate h a n"
  shows "evaluates_with_certificate h (a_sub b (a_extend a_id n)) (a_app m n)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from evaluates_with_certificateD[OF M e]
  obtain i c f where raw: "eval_exp (a_pi a b) r c" "eval_exp m r f"
    and cv: "certified_value i c g (a_sub (a_pi a b) s) (a_sub m s) f" .
  from raw(1) cv obtain d where dom: "eval_exp a r d"
    and cf: "certified_value i (d_pi d r b) g (a_sub (a_pi a b) s) (a_sub m s) f"
    by (auto simp: eval_constructor_simps)
  from evaluates_with_certificateD[OF N e]
  obtain k d' x where arg: "eval_exp a r d'" "eval_exp n r x"
    and cx: "certified_value k d' g (a_sub a s) (a_sub n s) x" .
  from eval_unique(1)[OF arg(1) dom] cx have cx: "certified_value k d g (a_sub a s) (a_sub n s) x" by simp
  from certified_function_application[OF cf cx]
  obtain c u t where app: "eval_exp b (extend_env r x) c" "eval_app f x u"
    and res: "certified_value i c g t (a_app (a_sub m s) (a_sub n s)) u" .
  note ext = certified_environment_extend[OF e wf(1) dom cx]
  from evaluation_of_declared_type[OF B ext]
  obtain c' where c': "eval_exp b (extend_env r x) c'"
    and ty: "certified_type j c' g (a_sub b (a_extend s (a_sub n s)))"
    by blast
  from eval_unique(1)[OF c' app(1)] ty have ty: "certified_type j c g (a_sub b (a_extend s (a_sub n s)))" by simp
  note eq = wf_exp_eq_instantiate_substitute[OF s wf(1,2,4)]
  note inst = wf_exp_instantiate[OF wf(1,2,4)]
  let ?t = "a_sub b (a_extend a_id n)"
  let ?m = "a_app m n"
  have dst: "wf_exp g (a_typ j) (a_sub ?t s)" by (rule wf_exp_sub_universe[OF g s inst])
  note r0 = certified_value_retype[OF res ty code_values_related[OF certified_type_valid[OF ty]]]
  note r1 = certified_value_convert[OF r0 dst eq]
  note r2 = certified_value_equal_term[OF r1 wf_exp_sub[OF s wf_app[OF wf]]
    convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_app_sub[OF s wf]] dst eq]]
  have xv: "eval_exp ?t r c" using app(1) eval_sub_extend[OF eval_sub_id arg(2)]
    by (rule eval_exp_sub[rotated])
  from r2 xv eval_exp_app[OF raw(2) arg(2) app(2)]
  show "\<exists>i d u. eval_exp ?t r d \<and> eval_exp ?m r u \<and> certified_value i d g (a_sub ?t s) (a_sub ?m s) u" by blast
qed

definition certified_subtype where
  "certified_subtype h a b \<longleftrightarrow>
    (\<forall>g s r i d m x. certified_environment g h s r \<longrightarrow> eval_exp a r d \<longrightarrow>
      certified_value i d g (a_sub a s) m x \<longrightarrow>
      (\<exists>j e. eval_exp b r e \<and> certified_value j e g (a_sub b s) m x))"

lemma certified_subtypeD:
  assumes "certified_subtype h a b" "certified_environment g h s r" "eval_exp a r d"
    "certified_value i d g (a_sub a s) m x"
  obtains j e where "eval_exp b r e" "certified_value j e g (a_sub b s) m x"
  using assms unfolding certified_subtype_def by blast

lemma certified_typing_subtype:
  assumes t: "evaluates_with_certificate h a m" and ab: "certified_subtype h a b"
  shows "evaluates_with_certificate h b m"
  unfolding evaluates_with_certificate_def
  by (meson evaluates_with_certificateD certified_subtypeD t ab)

lemma certified_subtype_trans:
  "certified_subtype h a b \<Longrightarrow> certified_subtype h b c \<Longrightarrow> certified_subtype h a c"
  unfolding certified_subtype_def by meson

lemma certified_subtype_refl:
  assumes eq: "wf_exp_eq h (a_typ k) a b" and B: "evaluates_with_certificate h (a_typ k) b"
  shows "certified_subtype h a b"
  unfolding certified_subtype_def
proof (intro allI impI)
  fix g s r i d m x
  assume e: "certified_environment g h s r" and d: "eval_exp a r d"
    and cv: "certified_value i d g (a_sub a s) m x"
  from evaluation_of_declared_type[OF B e] obtain b' where b': "eval_exp b r b'"
    and C: "certified_type k b' g (a_sub b s)" by blast
  note eq = declarative_exp_eq_semantics[OF eq, unfolded semantic_expression_universe]
  note related = certified_environment_related[OF e]
  from spec[OF spec[OF eq, of r], of r, THEN mp, OF related]
  obtain d' e' R where ev: "eval_exp a r d'" "eval_exp b r e'" and rel: "type_relation k d' e' R" by blast
  from eval_unique(1)[OF ev(1) d] eval_unique(1)[OF ev(2) b'] rel
  have rel: "type_relation k d b' R" by simp
  from b' certified_value_retype[OF cv C rel]
  show "\<exists>j e. eval_exp b r e \<and> certified_value j e g (a_sub b s) m x" by blast
qed

lemma certified_subtype_universe:
  assumes less: "i < j"
  shows "certified_subtype h (a_typ i) (a_typ j)"
  unfolding certified_subtype_def
proof (intro allI impI)
  fix g s r k d m x
  assume e: "certified_environment g h s r" and d: "eval_exp (a_typ i) r d"
    and cv: "certified_value k d g (a_sub (a_typ i) s) m x"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  from d cv have cv: "certified_value k (d_univ i) g (a_sub (a_typ i) s) m x"
    by (simp add: eval_constructor_simps)
  note T = certified_universe_type[OF cv]
  have "valid_type_code j x"
    using type_relation_cumulative[OF code_values_related[OF certified_type_valid[OF T(1)]] less_imp_le[OF less]]
    by (rule valid_code_left)
  note up = certified_type_same_rank[OF T(1) this]
  have univ: "certified_type (Suc j) (d_univ j) g (a_typ j)"
    by (rule certified_type_universe[OF g]) simp
  note tr = universe_represents_cumulative[OF T(2) less_imp_le[OF less]]
  note cv = certified_universe_intro[OF univ up tr]
  note sub = certified_value_convert[OF cv wf_exp_sub_universe[OF g s wf_typ[OF h]]
    wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF s]]]
  from sub eval_exp_typ
  show "\<exists>k d. eval_exp (a_typ j) r d \<and> certified_value k d g (a_sub (a_typ j) s) m x" by blast
qed

lemma certified_typing_cumulative:
  assumes "evaluates_with_certificate h (a_typ i) a" "i \<le> j"
  shows "evaluates_with_certificate h (a_typ j) a"
proof (cases "i = j")
  case True
  from assms(1) True show ?thesis by simp
next
  case False
  from assms(2) False have "i < j" by (rule le_neq_implies_less)
  then show ?thesis by (rule certified_typing_subtype[OF assms(1) certified_subtype_universe])
qed

lemma certified_typing_type_substitution:
  assumes "wf_sub h k t" "wf_exp k (a_typ j) a"
    "evaluates_certified_substitution h k t" "evaluates_with_certificate k (a_typ j) a"
  shows "evaluates_with_certificate h (a_typ j) (a_sub a t)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  from evaluates_with_certificateD[OF certified_typing_substitution[OF assms] e]
  obtain i d v where ev: "eval_exp (a_sub (a_typ j) t) r d" "eval_exp (a_sub a t) r v"
    and cv: "certified_value i d g (a_sub (a_sub (a_typ j) t) s) (a_sub (a_sub a t) s) v" .
  from ev(1) cv have cv: "certified_value i (d_univ j) g (a_sub (a_sub (a_typ j) t) s) (a_sub (a_sub a t) s) v"
    by (auto simp: eval_constructor_simps)
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note cast = wf_exp_eq_sub_universe[OF s wf_sub_eq_refl[OF s] wf_exp_eq_typ_sub[OF assms(1), of j]]
  from certified_value_convert[OF cv wf_exp_sub_universe[OF g s wf_typ[OF h]] cast]
    ev(2) eval_exp_typ
  show "\<exists>i d u. eval_exp (a_typ j) r d \<and> eval_exp (a_sub a t) r u \<and>
    certified_value i d g (a_sub (a_typ j) s) (a_sub (a_sub a t) s) u" by blast
qed

lemma certified_typing_instance:
  assumes wf: "wf_exp h (a_typ i) a" "wf_exp (a # h) (a_typ j) b" "wf_exp h a m"
    and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and M: "evaluates_with_certificate h a m"
  shows "evaluates_with_certificate h (a_typ j) (a_sub b (a_extend a_id m))"
proof -
  note h = wf_exp_context[OF wf(1)]
  note mid = convert_wf_exp[OF wf(3) wf_exp_sub_universe[OF h wf_sub_id[OF h] wf(1)]
    wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF wf(1)]]]
  have im: "evaluates_with_certificate h (a_sub a a_id) m"
    unfolding evaluates_with_certificate_def
  proof (intro allI impI)
    fix g s r
    assume e: "certified_environment g h s r"
    from evaluates_with_certificateD[OF M e] obtain rank d u where ev: "eval_exp a r d" "eval_exp m r u"
      and cv: "certified_value rank d g (a_sub a s) (a_sub m s) u" .
    note s = certified_environment_sub[OF e]
    from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
    have dst: "wf_exp g (a_typ i) (a_sub (a_sub a a_id) s)"
      by (rule wf_exp_sub_universe[OF g s wf_exp_sub_universe[OF h wf_sub_id[OF h] wf(1)]])
    note eq = wf_exp_eq_sub_universe[OF s wf_sub_eq_refl[OF s] wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF wf(1)]]]
    from eval_exp_sub[OF eval_sub_id ev(1)] ev(2) certified_value_convert[OF cv dst eq]
    show "\<exists>i d u. eval_exp (a_sub a a_id) r d \<and> eval_exp m r u \<and>
      certified_value i d g (a_sub (a_sub a a_id) s) (a_sub m s) u" by blast
  qed
  note inst = wf_sub_extend[OF wf_sub_id[OF h] wf(1) mid]
  note cert = certified_substitution_extend[OF wf_sub_id[OF h] wf(1) mid certified_substitution_id im]
  show ?thesis by (rule certified_typing_type_substitution[OF inst wf(2) cert B])
qed

definition certified_context_subtype where
  "certified_context_subtype h k \<longleftrightarrow>
    (\<forall>g s r. certified_environment g h s r \<longrightarrow> certified_environment g k s r)"

lemma certified_context_subtypeD:
  "certified_context_subtype h k \<Longrightarrow> certified_environment g h s r \<Longrightarrow> certified_environment g k s r"
  unfolding certified_context_subtype_def by blast

lemma certified_context_subtype_empty:
  "certified_context_subtype [] []"
  unfolding certified_context_subtype_def by simp

lemma certified_context_subtype_extend:
  assumes hk: "wf_ctx_sub h k" and ab: "wf_subtyp h a b"
    and a: "wf_exp h (a_typ j) a" and b: "wf_exp k (a_typ j) b"
    and C: "certified_context_subtype h k" and R: "certified_subtype h a b"
  shows "certified_context_subtype (a # h) (b # k)"
  unfolding certified_context_subtype_def
proof (intro allI impI)
  fix g s r
  assume env: "certified_environment g (a # h) s r"
  obtain t tail d m x l i where r: "r = extend_env tail x" and tail: "certified_environment g h t tail"
    and d: "eval_exp a tail d" and cv: "certified_value i d g (a_sub a t) m x"
    and ss: "wf_sub g (a # h) s" and eq: "wf_sub_eq g (a # h) s (a_extend t m)"
    by (rule certified_environment_consE[OF env]) (auto intro: that)
  from certified_subtypeD[OF R tail d cv] obtain rank qv where qv: "eval_exp b tail qv"
    and out: "certified_value rank qv g (a_sub b t) m x" .
  from wf_ctx_extend[OF wf_exp_context[OF b] b] have dst: "wf_ctx (b # k)" .
  note sub = wf_ctx_sub_extend[OF hk a b ab]
  note sb = wf_sub_subtyp[OF ss dst sub]
  note fixeq = wf_sub_eq_subtyp[OF eq dst sub]
  from certified_environment.cert_env_cons[OF certified_context_subtypeD[OF C tail] b qv out sb fixeq] r
  show "certified_environment g (b # k) s r" by simp
qed

lemma certified_substitution_context_subtype:
  assumes "evaluates_certified_substitution h k t" "certified_context_subtype k l"
  shows "evaluates_certified_substitution h l t"
  using assms unfolding evaluates_certified_substitution_def certified_context_subtype_def by blast

lemma certified_typing_first:
  assumes wf: "wf_exp h (a_typ j) a" "wf_exp (a # h) (a_typ j) b" "wf_exp h (a_sigma a b) m"
    and A: "evaluates_with_certificate h (a_typ j) a"
    and M: "evaluates_with_certificate h (a_sigma a b) m"
  shows "evaluates_with_certificate h a (a_fst m)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  obtain d f i where raw: "eval_exp a r d" "eval_exp m r f"
    and cf: "certified_value i (d_sigma d r b) g (a_sub (a_sigma a b) s) (a_sub m s) f"
  proof -
    from evaluates_with_certificateD[OF M e] obtain i c f where raw: "eval_exp (a_sigma a b) r c" "eval_exp m r f"
      and cv: "certified_value i c g (a_sub (a_sigma a b) s) (a_sub m s) f" .
    from raw(1) cv obtain d where "eval_exp a r d"
      "certified_value i (d_sigma d r b) g (a_sub (a_sigma a b) s) (a_sub m s) f" by (auto simp: eval_constructor_simps)
    from this(1) raw(2) this(2) show thesis by (rule that)
  qed
  from evaluation_of_declared_type[OF A e] obtain d' where ev: "eval_exp a r d'"
    and C: "certified_type j d' g (a_sub a s)" "type_represents j g (a_sub a s) d'" .
  from eval_unique(1)[OF raw(1) ev] C have ty: "certified_type j d g (a_sub a s)" by simp
  from certified_product_projections[OF cf] obtain x y c t u where x: "eval_fst f x" "eval_snd f y"
    "eval_exp b (extend_env r x) c" and cv: "certified_value i d g t (a_fst (a_sub m s)) x"
    "certified_value i c g u (a_snd (a_sub m s)) y" .
  note V = certified_value_retype[OF cv(1) ty code_values_related[OF certified_type_valid[OF ty]]]
  from raw(1) eval_exp_fst[OF raw(2) x(1)]
    certified_value_equal_term[OF V wf_exp_sub[OF s wf_fst[OF wf]] wf_exp_eq_sym[OF wf_exp_eq_fst_sub[OF s wf]]]
  show "\<exists>i d u. eval_exp a r d \<and> eval_exp (a_fst m) r u \<and>
     certified_value i d g (a_sub a s) (a_sub (a_fst m) s) u" by blast
qed

lemma certified_typing_second:
  assumes wf: "wf_exp h (a_typ j) a" "wf_exp (a # h) (a_typ j) b" "wf_exp h (a_sigma a b) m"
    and A: "evaluates_with_certificate h (a_typ j) a"
    and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and M: "evaluates_with_certificate h (a_sigma a b) m"
  shows "evaluates_with_certificate h (a_sub b (a_extend a_id (a_fst m))) (a_snd m)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  obtain d f i where raw: "eval_exp a r d" "eval_exp m r f"
    and cf: "certified_value i (d_sigma d r b) g (a_sub (a_sigma a b) s) (a_sub m s) f"
  proof -
    from evaluates_with_certificateD[OF M e] obtain i c f where raw: "eval_exp (a_sigma a b) r c" "eval_exp m r f"
      and cv: "certified_value i c g (a_sub (a_sigma a b) s) (a_sub m s) f" .
    from raw(1) cv obtain d where "eval_exp a r d"
      "certified_value i (d_sigma d r b) g (a_sub (a_sigma a b) s) (a_sub m s) f" by (auto simp: eval_constructor_simps)
    from this(1) raw(2) this(2) show thesis by (rule that)
  qed
  from certified_product_projections[OF cf] obtain x y c t u where ev: "eval_fst f x" "eval_snd f y"
    "eval_exp b (extend_env r x) c" and cv: "certified_value i d g t (a_fst (a_sub m s)) x"
    "certified_value i c g u (a_snd (a_sub m s)) y" .
  note fst = wf_fst[OF wf]
  note F = certified_typing_first[OF wf A M]
  note inst = certified_typing_instance[OF wf(1,2) fst B F]
  let ?a = "a_sub b (a_extend a_id (a_fst m))"
  let ?ty = "a_sub ?a s"
  let ?m = "a_snd m"
  have eval: "eval_exp ?a r c"
    by (rule eval_exp_sub[OF eval_sub_extend[OF eval_sub_id eval_exp_fst[OF raw(2) ev(1)]] ev(3)])
  from evaluation_of_declared_type[OF inst e] obtain c' where c': "eval_exp ?a r c'"
    and dst: "certified_type j c' g ?ty" "type_represents j g ?ty c'" .
  from eval_unique(1)[OF eval c'] dst(1) have ty: "certified_type j c g ?ty" by simp
  note V = certified_value_retype[OF cv(2) ty code_values_related[OF certified_type_valid[OF ty]]]
  note typed = wf_exp_sub_universe[OF g s wf_exp_instantiate[OF wf(1,2) fst]]
  note eq = wf_exp_eq_trans[OF wf_exp_eq_extend_argument[OF s wf(1,2) wf_exp_sub[OF s fst]
    wf_exp_eq_fst_sub[OF s wf], THEN wf_exp_eq_sym] wf_exp_eq_instantiate_substitute[OF s wf(1,2) fst]]
  note tm = convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_snd_sub[OF s wf]] typed eq]
  from eval eval_exp_snd[OF raw(2) ev(2)] certified_value_equal_term[OF V wf_exp_sub[OF s wf_snd[OF wf]] tm]
  show "\<exists>i d u. eval_exp ?a r d \<and> eval_exp ?m r u \<and>
    certified_value i d g ?ty (a_sub ?m s) u" by blast
qed

definition certified_context_lookup where
  "certified_context_lookup h \<longleftrightarrow>
    (\<forall>x a. ctx_lookup x a h \<longrightarrow> (\<exists>j. wf_exp h (a_typ j) a \<and> evaluates_with_certificate h (a_typ j) a))"

lemma certified_context_lookup_empty:
  "certified_context_lookup []"
  unfolding certified_context_lookup_def by (auto elim: ctx_lookup.cases)

lemma certified_context_lookup_extend:
  assumes A: "wf_exp h (a_typ j) a" "evaluates_with_certificate h (a_typ j) a"
    and H: "certified_context_lookup h"
  shows "certified_context_lookup (a # h)"
  unfolding certified_context_lookup_def
proof (intro allI impI)
  fix x b
  assume lookup: "ctx_lookup x b (a # h)"
  from A(1) have h: "wf_ctx h" by (rule wf_exp_context)
  note ext = wf_ctx_extend[OF h A(1)]
  note weak = wf_sub_weaken[OF ext]
  have types: "\<exists>j. wf_exp h (a_typ j) a' \<and> evaluates_with_certificate h (a_typ j) a'"
    if "ctx_lookup y a' h" for y a'
    using H that unfolding certified_context_lookup_def by blast
  have "\<exists>i c. b = a_sub c a_weaken \<and> wf_exp h (a_typ i) c \<and> evaluates_with_certificate h (a_typ i) c"
    using lookup A types by (cases rule: ctx_lookup.cases) blast+
  then obtain i c where b: "b = a_sub c a_weaken" and C: "wf_exp h (a_typ i) c"
    "evaluates_with_certificate h (a_typ i) c" by blast
  from wf_exp_sub_universe[OF ext weak C(1)]
    certified_typing_type_substitution[OF weak C(1) certified_substitution_weaken C(2)]
  show "\<exists>j. wf_exp (a # h) (a_typ j) b \<and> evaluates_with_certificate (a # h) (a_typ j) b"
    unfolding b by blast
qed

definition evaluates_with_formed_certificate where
  "evaluates_with_formed_certificate h a m \<longleftrightarrow>
    evaluates_with_certificate h a m \<and> (\<exists>j. wf_exp h (a_typ j) a \<and> evaluates_with_certificate h (a_typ j) a)"

lemma certified_formed_lambda:
  assumes a: "wf_exp h (a_typ i) a"
    and A: "evaluates_with_certificate h (a_typ i) a"
    and m: "wf_exp (a # h) b m"
    and M: "evaluates_with_formed_certificate (a # h) b m"
  shows "evaluates_with_formed_certificate h (a_pi a b) (a_fn a m)"
proof -
  from M obtain j where b: "wf_exp (a # h) (a_typ j) b"
    and B: "evaluates_with_certificate (a # h) (a_typ j) b" "evaluates_with_certificate (a # h) b m"
    unfolding evaluates_with_formed_certificate_def by blast
  let ?j = "max i j"
  note a' = wf_exp_cumulative[OF wf_exp_context[OF a] a max.cobounded1]
  note b' = wf_exp_cumulative[OF wf_exp_context[OF b] b max.cobounded2]
  note ca = certified_typing_cumulative[OF A max.cobounded1]
  note cb = certified_typing_cumulative[OF B(1) max.cobounded2]
  have fam: "\<exists>l c. eval_exp b r c \<and> certified_type l c k (a_sub b t) \<and> type_represents ?j k (a_sub b t) c"
    if r: "certified_environment k (a # h) t r" for k t r
    using evaluation_of_declared_type[OF cb r] by blast
  have ctor: "(a_pi = a_pi \<and> d_pi = d_pi) \<or> (a_pi = a_sigma \<and> d_pi = d_sigma)" by simp
  from certified_typing_lambda[OF a' b' m ca fam B(2)] wf_pi[OF a' b']
    certified_typing_binder[OF a' b' ca cb ctor]
  show ?thesis unfolding evaluates_with_formed_certificate_def by blast
qed

lemma certified_equal_codes:
  assumes e: "certified_environment g h s r" and eq: "wf_exp_eq h (a_typ j) a b"
    and ev: "eval_exp a r d" "eval_exp b r f"
  obtains R where "type_relation j d f R"
proof -
  note sem = declarative_exp_eq_semantics[OF eq, unfolded semantic_expression_universe]
  from spec[OF spec[OF sem, of r], of r, THEN mp, OF certified_environment_related[OF e]]
  obtain d' f' R where d: "eval_exp a r d'" "eval_exp b r f'" and rel: "type_relation j d' f' R" by blast
  from eval_unique(1)[OF ev(1) d(1)] eval_unique(1)[OF ev(2) d(2)] rel
  show thesis by (simp add: that)
qed

lemma certified_subtype_code_member:
  assumes e: "certified_environment g h s r" and sub: "wf_subtyp h a b"
    and ev: "eval_exp a r d" "eval_exp b r f"
    and valid: "valid_type_code i d" "valid_type_code j f"
    and m: "code_values i d x x"
  shows "code_values j f x x"
proof -
  note sem = declarative_semantics[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
    THEN conjunct2, THEN conjunct2, rule_format, OF sub]
  obtain k where sem: "\<forall>r s. related_env h r s \<longrightarrow>
    (\<exists>d d' e e' R S. eval_exp a r d \<and> eval_exp a s d' \<and>
       eval_exp b r e \<and> eval_exp b s e' \<and> type_relation k d d' R \<and>
       type_relation k e e' S \<and> (\<forall>x y. R x y \<longrightarrow> S x y))"
    using sem unfolding semantic_subtyping_def by blast
  from spec[OF spec[OF sem, of r], of r, THEN mp, OF certified_environment_related[OF e]]
  obtain d0 d1 f0 f1 R S where raw: "eval_exp a r d0" "eval_exp a r d1" "eval_exp b r f0" "eval_exp b r f1"
    and rel: "type_relation k d0 d1 R" "type_relation k f0 f1 S" and rs: "\<forall>x y. R x y \<longrightarrow> S x y"
    by blast
  from eval_unique(1)[OF ev(1) raw(1)] eval_unique(1)[OF ev(1) raw(2)]
    eval_unique(1)[OF ev(2) raw(3)] eval_unique(1)[OF ev(2) raw(4)] rel
  have r: "type_relation k d d R" "type_relation k f f S" by simp_all
  from rs m related_code_values[OF r(1) valid(1)] related_code_values[OF r(2) valid(2)]
  show ?thesis by blast
qed

lemma certified_dependent_target:
  assumes a: "wf_exp h (a_typ j) a" and b: "wf_exp (a # h) (a_typ j) b"
    and A: "evaluates_with_certificate h (a_typ j) a" and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and e: "certified_environment g h s r"
    and ctor: "(K = a_pi \<and> D = d_pi) \<or> (K = a_sigma \<and> D = d_sigma)"
  obtains d where "eval_exp a r d" "eval_exp (K a b) r (D d r b)"
    "certified_type j d g (a_sub a s)" "certified_type j (D d r b) g (a_sub (K a b) s)"
    "binder_certificate K code_certificates j d r b g (a_sub (K a b) s) (a_sub a s) (a_sub b (q s))"
proof -
  from evaluation_of_declared_type[OF A e] obtain d where ev: "eval_exp a r d"
    and C: "certified_type j d g (a_sub a s)" "type_represents j g (a_sub a s) d" .
  have exp: "eval_exp (K a b) r (D d r b)" using ev ctor by (auto intro: eval_exp_pi eval_exp_sigma)
  have wf: "wf_exp h (a_typ j) (K a b)" using a b ctor by (auto intro: wf_pi wf_sigma)
  note valid = evaluation_of_wellformed_code[OF wf e exp]
  have fam: "\<exists>f. eval_exp b (extend_env r x) f \<and> certified_type j f k (a_sub b t) \<and> type_represents j k (a_sub b t) f"
    if x: "certified_environment k (a # h) t (extend_env r x)" "code_values j d x x" for k t x
    using evaluation_of_declared_type[OF B x(1)] by blast
  note T = certified_binder_type[OF e a b ev C(2,1) fam ctor valid]
  from ev exp C(1) T[THEN conjunct1] T[THEN conjunct2, THEN conjunct2] show thesis by (rule that)
qed

lemma certified_covariant_fiber:
  assumes env: "certified_environment g h s r"
    and wf: "wf_exp h (a_typ j) a" "wf_exp h (a_typ j) a'"
      "wf_exp (a # h) (a_typ j) b" "wf_exp (a' # h) (a_typ j) b'"
    and ae: "eval_exp a r d" "eval_exp a' r d'"
    and ar: "type_relation j d' d R"
    and a: "certified_type j d g (a_sub a s)"
    and w: "context_weakening g k t"
    and n: "certified_value j d' k (a_sub (a_sub a' s) t) n x"
    and b: "evaluates_with_certificate (a # h) (a_typ j) b"
    and sub: "certified_subtype (a' # h) b b'"
    and ev: "eval_exp b (extend_env r x) c"
    and cv: "certified_value i c k t0 m y"
  obtains c' where "eval_exp b' (extend_env r x) c'"
    "certified_value j c' k (a_sub (a_sub b' (q s)) (a_extend t n)) m y"
proof -
  note as = certified_type_weaken[OF w a]
  note nn = certified_value_retype[OF n as ar]
  note ext = certified_environment_extend_weaken[OF env wf(1) ae(1) w nn]
  note ext' = certified_environment_extend_weaken[OF env wf(2) ae(2) w n]
  from evaluation_of_declared_type[OF b ext]
  obtain c0 where v: "eval_exp b (extend_env r x) c0" and C: "certified_type j c0 k
    (a_sub b (a_extend (a_compose s t) n))" by blast
  from eval_unique(1)[OF ev v] C have C: "certified_type j c k (a_sub b (a_extend (a_compose s t) n))" by simp
  note value0 = certified_value_retype[OF cv C code_values_related[OF certified_type_valid[OF C]]]
  from certified_subtypeD[OF sub ext' ev value0]
  obtain rank c' where result: "eval_exp b' (extend_env r x) c'"
    and cv': "certified_value rank c' k (a_sub b' (a_extend (a_compose s t) n)) m y" .
  note raw = evaluation_of_wellformed_code[OF wf(4) ext' result]
  note s = certified_environment_sub[OF env]
  note t = context_weakening_sub[OF w]
  from wf_sub_contexts[OF s] wf_sub_contexts[OF t] have g: "wf_ctx g" and k: "wf_ctx k" by blast+
  from certified_value_properties(3)[OF n] have n: "wf_exp k (a_sub (a_sub a' s) t) n"
    unfolding represents_def by blast
  note ast = wf_exp_sub_universe[OF g s wf(2)]
  note bst = wf_exp_sub_universe[OF wf_ctx_extend[OF g ast] wf_sub_lift[OF s wf(2)] wf(4)]
  note dst = wf_exp_sub_universe[OF k wf_sub_extend[OF t ast n] bst]
  note cast = wf_exp_eq_sym[OF wf_exp_eq_lift_extend[OF s t wf(2) n wf(4)]]
  from result certified_value_convert[OF certified_value_same_rank[OF cv' raw] dst cast]
  show thesis by (rule that)
qed

lemma certified_subtype_pi:
  assumes a: "wf_exp h (a_typ j) a" and a': "wf_exp h (a_typ j) a'"
    and eq: "wf_exp_eq h (a_typ j) a a'"
    and b: "wf_exp (a # h) (a_typ j) b" and b': "wf_exp (a' # h) (a_typ j) b'"
    and A: "evaluates_with_certificate h (a_typ j) a"
    and A': "evaluates_with_certificate h (a_typ j) a'"
    and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and B': "evaluates_with_certificate (a' # h) (a_typ j) b'"
    and br: "wf_subtyp (a' # h) b b'" and BC: "certified_subtype (a' # h) b b'"
  shows "certified_subtype h (a_pi a b) (a_pi a' b')"
  unfolding certified_subtype_def
proof (intro allI impI)
  fix g s r i c m v
  assume e: "certified_environment g h s r" and c: "eval_exp (a_pi a b) r c"
    and v: "certified_value i c g (a_sub (a_pi a b) s) m v"
  have ctor: "(a_pi = a_pi \<and> d_pi = d_pi) \<or> (a_pi = a_sigma \<and> d_pi = d_sigma)" by simp
  from evaluation_of_declared_type[OF A e] obtain d where d: "eval_exp a r d"
    and DA: "certified_type j d g (a_sub a s)" by blast
  from certified_dependent_target[OF a' b' A' B' e ctor] obtain d' where d': "eval_exp a' r d'"
    and eval: "eval_exp (a_pi a' b') r (d_pi d' r b')"
    and DA': "certified_type j d' g (a_sub a' s)" and out: "certified_type j (d_pi d' r b') g (a_sub (a_pi a' b') s)"
    and bind: "binder_certificate a_pi code_certificates j d' r b' g (a_sub (a_pi a' b') s) (a_sub a' s) (a_sub b' (q s))" .
  note d_pi = eval_exp_pi[OF d, of b]
  from eval_unique(1)[OF c d_pi] v
  have v: "certified_value i (d_pi d r b) g (a_sub (a_pi a b) s) m v" by simp
  from certified_equal_codes[OF e wf_exp_eq_sym[OF eq] d' d] obtain R where rel: "type_relation j d' d R" .
  let ?ab = "a_sub (a_pi a' b') s"
  let ?pi = "d_pi d' r b'"
  have obs: "\<exists>c u. eval_exp b' (extend_env r x) c \<and> eval_app v x u \<and>
      certified_value j c k (a_sub (a_sub b' (q s)) (a_extend t n)) (a_app (a_sub m t) n) u"
    if t: "context_weakening g k t" and n: "certified_value j d' k (a_sub (a_sub a' s) t) n x"
    for k t n x
  proof -
    note arg = certified_value_retype[OF n certified_type_weaken[OF t DA] rel]
    from certified_function_application[OF certified_value_weaken[OF t v] arg]
    obtain c u z where ev: "eval_exp b (extend_env r x) c" "eval_app v x u"
      and result: "certified_value i c k z (a_app (a_sub m t) n) u" .
    from certified_covariant_fiber[OF e a a' b b' d d' rel DA t n B BC ev(1) result]
    obtain c' where ev': "eval_exp b' (extend_env r x) c'"
      and good: "certified_value j c' k (a_sub (a_sub b' (q s)) (a_extend t n)) (a_app (a_sub m t) n) u" .
    from ev(2) ev' good show ?thesis by blast
  qed
  have f: "function_certificate code_certificates j d' r b' g ?ab m v"
    unfolding function_certificate_def using bind obs by blast
  note valid = certified_type_valid[OF out]
  note sub = wf_subtyp_pi[OF a a' eq b b' br]
  note member = certified_subtype_code_member[OF e sub d_pi eval certified_value_properties(2)[OF v] valid
    certified_value_properties(4)[OF v]]
  from certified_value_properties(3)[OF v] have wf: "wf_exp g (a_sub (a_pi a b) s) m" unfolding represents_def by blast
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  have wfm: "wf_exp g ?ab m"
    by (rule wf_exp_subtyp[OF wf wf_exp_sub_universe[OF g s wf_pi[OF a' b']] wf_subtyp_substitution[OF sub s]])
  from certified_function_intro[OF out wfm member f] eval
  show "\<exists>j e. eval_exp (a_pi a' b') r e \<and> certified_value j e g ?ab m v" by blast
qed

lemma certified_subtype_sigma:
  assumes a: "wf_exp h (a_typ j) a" and a': "wf_exp h (a_typ j) a'"
    and eq: "wf_exp_eq h (a_typ j) a a'"
    and b: "wf_exp (a # h) (a_typ j) b" and b': "wf_exp (a' # h) (a_typ j) b'"
    and A: "evaluates_with_certificate h (a_typ j) a"
    and A': "evaluates_with_certificate h (a_typ j) a'"
    and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and B': "evaluates_with_certificate (a' # h) (a_typ j) b'"
    and br: "wf_subtyp (a' # h) b b'" and BC: "certified_subtype (a' # h) b b'"
  shows "certified_subtype h (a_sigma a b) (a_sigma a' b')"
  unfolding certified_subtype_def
proof (intro allI impI)
  fix g s r i c m v
  assume e: "certified_environment g h s r" and c: "eval_exp (a_sigma a b) r c"
    and v: "certified_value i c g (a_sub (a_sigma a b) s) m v"
  have ctor: "(a_sigma = a_pi \<and> d_sigma = d_pi) \<or> (a_sigma = a_sigma \<and> d_sigma = d_sigma)" by simp
  from evaluation_of_declared_type[OF A e] obtain d where d: "eval_exp a r d"
    and DA: "certified_type j d g (a_sub a s)" by blast
  from certified_dependent_target[OF a' b' A' B' e ctor] obtain d' where d': "eval_exp a' r d'"
    and eval: "eval_exp (a_sigma a' b') r (d_sigma d' r b')"
    and DA': "certified_type j d' g (a_sub a' s)" and out: "certified_type j (d_sigma d' r b') g (a_sub (a_sigma a' b') s)"
    and bind: "binder_certificate a_sigma code_certificates j d' r b' g (a_sub (a_sigma a' b') s) (a_sub a' s) (a_sub b' (q s))" .
  note d_sigma = eval_exp_sigma[OF d, of b]
  from eval_unique(1)[OF c d_sigma] v
  have v: "certified_value i (d_sigma d r b) g (a_sub (a_sigma a b) s) m v" by simp
  from certified_equal_codes[OF e wf_exp_eq_sym[OF eq] d' d] obtain R where rel: "type_relation j d' d R" .
  let ?ab = "a_sub (a_sigma a' b') s"
  let ?sig = "d_sigma d' r b'"
  have obs: "\<exists>x y c. eval_fst v x \<and> eval_snd v y \<and> eval_exp b' (extend_env r x) c \<and>
      certified_value j d' k (a_sub (a_sub a' s) t) (a_fst (a_sub m t)) x \<and>
      certified_value j c k (a_sub (a_sub b' (q s)) (a_extend t (a_fst (a_sub m t)))) (a_snd (a_sub m t)) y"
    if t: "context_weakening g k t" for k t
  proof -
    from certified_product_projections[OF certified_value_weaken[OF t v]]
    obtain x y c l l' where ev: "eval_fst v x" "eval_snd v y" "eval_exp b (extend_env r x) c"
      and lx: "certified_value i d k l (a_fst (a_sub m t)) x"
      and ly: "certified_value i c k l' (a_snd (a_sub m t)) y" .
    note arg = certified_value_retype[OF lx certified_type_weaken[OF t DA'] type_relation_sym[OF rel]]
    from certified_covariant_fiber[OF e a a' b b' d d' rel DA t arg B BC ev(3) ly]
    obtain c' where ev': "eval_exp b' (extend_env r x) c'"
      and good: "certified_value j c' k (a_sub (a_sub b' (q s)) (a_extend t (a_fst (a_sub m t)))) (a_snd (a_sub m t)) y" .
    from ev(1,2) ev' arg good show ?thesis by blast
  qed
  have f: "product_certificate code_certificates j d' r b' g ?ab m v"
    unfolding product_certificate_def using bind obs by blast
  note valid = certified_type_valid[OF out]
  note subtype = wf_subtyp_sigma[OF a a' eq b b' br]
  note member = certified_subtype_code_member[OF e subtype d_sigma eval certified_value_properties(2)[OF v] valid
    certified_value_properties(4)[OF v]]
  from certified_value_properties(3)[OF v] have wf: "wf_exp g (a_sub (a_sigma a b) s) m" unfolding represents_def by blast
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  have wfm: "wf_exp g ?ab m"
    by (rule wf_exp_subtyp[OF wf wf_exp_sub_universe[OF g s wf_sigma[OF a' b']] wf_subtyp_substitution[OF subtype s]])
  from certified_product_intro[OF out wfm member f] eval
  show "\<exists>j e. eval_exp (a_sigma a' b') r e \<and> certified_value j e g ?ab m v" by blast
qed

lemma wf_sub_eq_weaken_lift:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a"
  shows "wf_sub_eq (a_sub a s # h) g (a_compose a_weaken (q s)) (a_compose s a_weaken)"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  note as = wf_exp_sub_universe[OF h s a]
  let ?h = "a_sub a s # h"
  have h': "wf_ctx ?h" by (rule wf_ctx_extend[OF h as])
  note w = wf_sub_weaken[OF h']
  note s' = wf_sub_compose[OF w s]
  have v: "wf_exp ?h (a_sub a (a_compose s a_weaken)) (a_var 0)"
    by (rule convert_wf_exp[OF wf_vlookup[OF h' ctx_lookup.here]
        wf_exp_sub_universe[OF h' s' a] wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]])
  from wf_sub_eq_p_extend[OF s' a v] show ?thesis by (simp only: q_def)
qed

lemma wf_exp_eq_variable_lift:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a"
  shows "wf_exp_eq (a_sub a s # h) (a_sub a (a_compose s a_weaken)) (a_sub (a_var 0) (q s)) (a_var 0)"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  note as = wf_exp_sub_universe[OF h s a]
  let ?h = "a_sub a s # h"
  have h': "wf_ctx ?h" by (rule wf_ctx_extend[OF h as])
  note w = wf_sub_weaken[OF h']
  note s' = wf_sub_compose[OF w s]
  have v: "wf_exp ?h (a_sub a (a_compose s a_weaken)) (a_var 0)"
    by (rule convert_wf_exp[OF wf_vlookup[OF h' ctx_lookup.here]
        wf_exp_sub_universe[OF h' s' a] wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]])
  from wf_exp_eq_var_0_sub[OF s' a v] show ?thesis by (simp only: q_def)
qed

lemma wf_nat_lift_context:
  assumes s: "wf_sub h g s"
  shows "ctx_equiv (a_nat # h) (a_sub a_nat s # h)"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note nat = wf_nat[OF h]
  note sub = wf_exp_sub_universe[OF h s wf_nat[OF g]]
  show ?thesis
    by (rule ctx_equiv.cons[OF ctx_equiv_refl[OF h] sub sub nat wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]])
qed

lemma certified_pair_value:
  assumes a: "wf_exp g (a_typ j) a" and b: "wf_exp (a # g) (a_typ j) b"
    and M: "certified_value i d g a m x"
    and N: "certified_value i e g (a_sub b (a_extend a_id m)) n y"
    and ev: "eval_exp f (extend_env r x) e"
    and ty: "certified_type i (d_sigma d r f) g (a_sigma a b)"
    and bind: "binder_certificate a_sigma code_certificates i d r f g (a_sigma a b) a b"
    and mem: "code_values i (d_sigma d r f) (d_pair x y) (d_pair x y)"
  shows "certified_value i (d_sigma d r f) g (a_sigma a b) (a_pair m a n b) (d_pair x y)"
proof -
  let ?m = "a_pair m a n b"
  from certified_value_properties(3)[OF M] certified_value_properties(3)[OF N]
  have w: "wf_exp g a m" "wf_exp g (a_sub b (a_extend a_id m)) n" unfolding represents_def by blast+
  note p = wf_pair[OF a b w]
  have obs: "\<exists>x' y' e'. eval_fst (d_pair x y) x' \<and> eval_snd (d_pair x y) y'
    \<and> eval_exp f (extend_env r x') e' \<and>
    certified_value i d h (a_sub a t) (a_fst (a_sub ?m t)) x' \<and>
    certified_value i e' h (a_sub b (a_extend t (a_fst (a_sub ?m t)))) (a_snd (a_sub ?m t)) y'"
    if t: "context_weakening g h t" for h t
  proof -
    note s = context_weakening_sub[OF t]
    from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
    note W = wf_sub_eq_refl[OF s]
    let ?p = "a_sub ?m t"
    let ?x = "a_fst ?p"
    let ?y = "a_snd ?p"
    note aa = wf_exp_sub_universe[OF h s a]
    note bb = wf_exp_sub_universe[OF wf_ctx_extend[OF h aa] wf_sub_lift[OF s a] b]
    note pp = convert_wf_exp[OF wf_exp_sub[OF s p] wf_sigma[OF aa bb] wf_exp_eq_sigma_sub[OF s a b]]
    note xx = wf_fst[OF aa bb pp]
    note yy = wf_snd[OF aa bb pp]
    note xf = wf_exp_eq_fst_sub[OF s a b p]
    note xb = wf_exp_eq_sub_cong[OF wf_exp_eq_fst_beta[OF a b w] W]
    note xx_eq = wf_exp_eq_trans[OF wf_exp_eq_sym[OF xb] xf]
    note first = certified_value_equal_term[OF certified_value_weaken[OF t M] xx xx_eq]
    note mtx = wf_exp_sub[OF s w(1)]
    note D = wf_exp_sub_universe[OF h wf_sub_extend[OF s a xx] b]
    note recast = wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_instantiate_substitute[OF s a b w(1)]]
      wf_exp_eq_extend_argument[OF s a b mtx xx_eq]]
    note yy0 = convert_wf_exp[OF yy D wf_exp_eq_lift_instance[OF s a b xx]]
    note sy = wf_exp_eq_snd_sub[OF s a b p]
    note yb = wf_exp_eq_sub_cong[OF wf_exp_eq_snd_beta[OF a b w] W]
    note yy_eq = wf_exp_eq_trans[OF convert_wf_exp_eq[OF wf_exp_eq_sym[OF yb] D recast] sy]
    note second = certified_value_equal_term[OF certified_value_convert[OF certified_value_weaken[OF t N] D recast] yy0 yy_eq]
    from ev eval_fst_pair[of x y] eval_snd_pair[of x y] first second show ?thesis by blast
  qed
  have C: "product_certificate code_certificates i d r f g (a_sigma a b) ?m (d_pair x y)"
    unfolding product_certificate_def using bind obs by blast
  show ?thesis by (rule certified_product_intro[OF ty p mem C])
qed

lemma certified_typing_pair:
  assumes w: "wf_exp h (a_typ j) a" "wf_exp (a # h) (a_typ j) b" "wf_exp h a m"
    "wf_exp h (a_sub b (a_extend a_id m)) n"
    and A: "evaluates_with_certificate h (a_typ j) a" and B: "evaluates_with_certificate (a # h) (a_typ j) b"
    and M: "evaluates_with_certificate h a m" and N: "evaluates_with_certificate h (a_sub b (a_extend a_id m)) n"
  shows "evaluates_with_certificate h (a_sigma a b) (a_pair m a n b)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume env: "certified_environment g h s r"
  note s = certified_environment_sub[OF env]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?m = "a_sub m s"
  let ?n = "a_sub n s"
  let ?ab = "a_sub (a_sigma a b) s"
  let ?t = "a_pair m a n b"
  have ctor: "(a_sigma = a_pi \<and> d_sigma = d_pi) \<or> (a_sigma = a_sigma \<and> d_sigma = d_sigma)" by simp
  from certified_dependent_target[OF w(1,2) A B env ctor] obtain d where d: "eval_exp a r d"
    and es: "eval_exp (a_sigma a b) r (d_sigma d r b)"
    and D: "certified_type j d g ?a" and P: "certified_type j (d_sigma d r b) g ?ab"
    and bind: "binder_certificate a_sigma code_certificates j d r b g ?ab ?a ?b" .
  from evaluates_with_certificateD[OF M env] obtain i d' x where em: "eval_exp a r d'" "eval_exp m r x"
    and cv: "certified_value i d' g ?a ?m x" .
  from eval_unique(1)[OF d em(1)] cv have cv: "certified_value i d g ?a ?m x" by simp
  note X = certified_value_same_rank[OF cv certified_type_valid[OF D]]
  from evaluates_with_certificateD[OF N env] obtain k c y where en: "eval_exp (a_sub b (a_extend a_id m)) r c"
    "eval_exp n r y" and cy: "certified_value k c g (a_sub (a_sub b (a_extend a_id m)) s) ?n y" .
  from en(1) obtain x' where e': "eval_exp m r x'" "eval_exp b (extend_env r x') c"
    by (auto simp: eval_constructor_simps)
  from eval_unique(1)[OF em(2) e'(1)] e'(2) have ec: "eval_exp b (extend_env r x) c" by simp
  note extend = certified_environment_extend[OF env w(1) d X]
  note valid = evaluation_of_wellformed_code[OF w(2) extend ec]
  note eqn = wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_instantiate_substitute[OF s w(1,2,3)]]
    wf_exp_eq_sym[OF wf_exp_eq_lift_instance[OF s w(1,2) wf_exp_sub[OF s w(3)]]]]
  note aa = wf_exp_sub_universe[OF g s w(1)]
  note bb = wf_exp_sub_universe[OF wf_ctx_extend[OF g aa] wf_sub_lift[OF s w(1)] w(2)]
  note dst = wf_exp_instantiate[OF aa bb wf_exp_sub[OF s w(3)]]
  note Y = certified_value_convert[OF certified_value_same_rank[OF cy valid] dst eqn]
  note eq = wf_exp_eq_sigma_sub[OF s w(1,2)]
  note wfs = wf_sigma[OF aa bb]
  note wft = wf_exp_sub_universe[OF g s wf_sigma[OF w(1,2)]]
  note B' = binder_certificate_convert[OF bind wfs eq]
  note P' = certified_type_convert[OF P wfs eq]
  note eval = eval_exp_pair[OF em(2) en(2), of a b]
  obtain rank c' v where rv: "eval_exp (a_sigma a b) r c'" "eval_exp ?t r v" "valid_type_code rank c'"
    "code_values rank c' v v" by (rule certified_environment_exp_values[OF env wf_pair[OF w]]) (rule that)
  from eval_unique(1)[OF es rv(1)] eval_unique(1)[OF eval rv(2)] rv(3,4)
  have raw: "valid_type_code rank (d_sigma d r b)" "code_values rank (d_sigma d r b) (d_pair x y) (d_pair x y)" by simp_all
  have member: "code_values j (d_sigma d r b) (d_pair x y) (d_pair x y)"
    using raw(2) by (simp only: related_code_values[OF code_values_related[OF raw(1)] certified_type_valid[OF P]])
  note result = certified_pair_value[OF aa bb X Y ec P' B' member]
  note cv = certified_value_convert[OF result wft wf_exp_eq_sym[OF eq]]
  from certified_value_equal_term[OF cv wf_exp_sub[OF s wf_pair[OF w]] wf_exp_eq_sym[OF wf_exp_eq_pair_sub[OF s w]]]
    es eval show "\<exists>i d u. eval_exp (a_sigma a b) r d \<and> eval_exp ?t r u \<and>
      certified_value i d g ?ab (a_sub ?t s) u" by blast
qed

lemma wf_sub_eq_lift_twice_extend:
  assumes s: "wf_sub h g s" and a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ j) b"
  shows "wf_sub_eq (a_sub b (q s) # a_sub a s # h) (b # a # g) (q (q s))
    (a_extend (a_extend (a_compose s (a_compose a_weaken a_weaken)) (a_var 1)) (a_var 0))"
    and "wf_sub_eq (a_sub b (q s) # a_sub a s # h) (a # g) (a_compose (q s) a_weaken)
      (a_extend (a_compose s (a_compose a_weaken a_weaken)) (a_var 1))"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q s)"
  let ?h = "?a # h"
  let ?k = "?b # ?h"
  note as = wf_exp_sub_universe[OF h s a]
  note hs = wf_ctx_extend[OF h as]
  note q = wf_sub_lift[OF s a]
  note bs = wf_exp_sub_universe[OF hs q b]
  note ks = wf_ctx_extend[OF hs bs]
  note w = wf_sub_weaken[OF hs]
  note w' = wf_sub_weaken[OF ks]
  note s1 = wf_sub_compose[OF w s]
  note s2 = wf_sub_compose[OF w' s1]
  note eq1 = wf_sub_eq_compose_assoc[OF s w w']
  note x = wf_vlookup[OF hs ctx_lookup.here]
  note x' = convert_wf_exp[OF x wf_exp_sub_universe[OF hs s1 a] wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]]
  note ec = wf_sub_eq_extend_compose[OF s1 a x' w']
  note eq2 = wf_exp_eq_compose_universe[OF w' s1 a]
  note eq3 = wf_exp_eq_compose_universe[OF w' w as]
  note vty = wf_exp_sub_universe[OF ks s2 a]
  note xe = wf_exp_eq_var_weaken[OF ks ctx_lookup.here]
  have xi: "wf_exp_eq ?k (a_sub a (a_compose (a_compose s a_weaken) a_weaken))
    (a_sub (a_var 0) a_weaken) (a_var 1)"
  proof -
    note xeq = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]
    note xeq' = wf_exp_eq_sub_universe[OF w' wf_sub_eq_refl[OF w'] xeq]
    from convert_wf_exp_eq[OF xe vty wf_exp_eq_trans[OF xeq' wf_exp_eq_sym[OF eq2]]]
    show ?thesis by (simp add: One_nat_def)
  qed
  note ee = wf_sub_eq_extend_cong[OF eq1 a xi]
  from wf_sub_eq_trans[OF ec ee] have te: "wf_sub_eq ?k (a # g) (a_compose (q s) a_weaken)
    (a_extend (a_compose s (a_compose a_weaken a_weaken)) (a_var 1))" by (simp only: q_def)
  from te show "wf_sub_eq ?k (a # g) (a_compose (q s) a_weaken)
    (a_extend (a_compose s (a_compose a_weaken a_weaken)) (a_var 1))" .
  from wf_sub_eq_extend_cong[OF te b wf_exp_eq_refl[OF convert_wf_exp[OF wf_vlookup[OF ks ctx_lookup.here]
      wf_exp_sub_universe[OF ks wf_sub_compose[OF w' q] b]
      wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w' q b]]]]]
  show "wf_sub_eq ?k (b # a # g) (q (q s))
    (a_extend (a_extend (a_compose s (a_compose a_weaken a_weaken)) (a_var 1)) (a_var 0))"
    by (simp only: q_def)
qed

lemma wf_nat_step_instance:
  assumes s: "wf_sub g h s" and a: "wf_exp (a_nat # h) (a_typ j) a"
    and m: "wf_exp g (a_sub a_nat s) m" and n: "wf_exp g (a_sub a (a_extend s m)) n"
  shows "wf_exp_eq g (a_typ j)
    (a_sub (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) (a_extend (a_extend s m) n))
    (a_sub a (a_extend s (a_succ m)))"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note nat = wf_nat[OF h]
  note nh = wf_ctx_extend[OF h nat]
  note ah = wf_ctx_extend[OF nh a]
  note w = wf_sub_weaken[OF nh]
  note w' = wf_sub_weaken[OF ah]
  note ww = wf_sub_compose[OF w' w]
  note e1 = wf_sub_extend[OF s nat m]
  note e = wf_sub_extend[OF e1 a n]
  note w'e = wf_sub_eq_p_extend[OF e1 a n]
  note we1 = wf_sub_eq_p_extend[OF s nat m]
  note w_we = wf_sub_eq_trans[OF wf_sub_eq_compose_assoc[OF w w' e]
    wf_sub_eq_trans[OF wf_sub_eq_compose_cong[OF w'e wf_sub_eq_refl[OF w]] we1]]
  have v: "wf_exp (a # a_nat # h) (a_sub a_nat (a_compose a_weaken a_weaken)) (a_var 1)"
  proof -
    note v' = wf_vlookup[OF ah ctx_lookup.there[OF ctx_lookup.here]]
    from convert_wf_exp[OF v' wf_exp_sub_universe[OF ah ww nat] wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w' w nat]]]
    show ?thesis by (simp add: One_nat_def)
  qed
  note vty = wf_exp_sub_universe[OF ah ww nat]
  note nv = wf_nat[OF ah]
  note vw = wf_exp_eq_nat_sub[OF ww]
  note vs = convert_wf_exp[OF v nv vw]
  note step = convert_wf_exp[OF wf_succ[OF vs] vty wf_exp_eq_sym[OF vw]]
  note es = wf_sub_extend[OF ww nat step]
  note ne = wf_exp_sub_universe[OF g s nat]
  note nat0 = wf_exp_sub_universe[OF g wf_sub_compose[OF e ww] nat]
  note nat_eq = wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF e ww nat]]
    wf_exp_eq_sub_universe[OF wf_sub_compose[OF e ww] w_we wf_exp_eq_refl[OF nat]]]
  have eqv: "wf_exp_eq g (a_sub a_nat s) (a_sub (a_var 1) (a_extend (a_extend s m) n)) m"
  proof -
    note ve = wf_exp_eq_var_weaken[OF ah ctx_lookup.here]
    note va = wf_exp_eq_sub_cong[OF wf_exp_eq_sym[OF ve] wf_sub_eq_refl[OF e]]
    note vt = wf_exp_eq_compose_universe[OF e w' wf_exp_sub_universe[OF nh w nat]]
    note yt = wf_exp_eq_trans[OF wf_exp_eq_sym[OF vt] wf_exp_eq_sub_universe[OF wf_sub_compose[OF e w'] w'e
      wf_exp_eq_refl[OF wf_exp_sub_universe[OF nh w nat]]]]
    note tt = wf_exp_eq_trans[OF yt wf_exp_eq_weaken_extend[OF s nat m nat]]
    note t1 = convert_wf_exp_eq[OF va ne tt]
    note src = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF wf_sub_compose[OF e w'] w'e
      wf_exp_eq_refl[OF wf_exp_sub_universe[OF nh w nat]]] wf_exp_eq_weaken_extend[OF s nat m nat]]
    note t2 = convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_sub_compose[OF e w' wf_vlookup[OF nh ctx_lookup.here]]] ne src]
    note t3 = convert_wf_exp_eq[OF wf_exp_eq_sub_cong[OF wf_exp_eq_refl[OF wf_vlookup[OF nh ctx_lookup.here]] w'e] ne src]
    from t1 t2 t3 wf_exp_eq_var_0_sub[OF s nat m]
    show ?thesis by (simp only: One_nat_def; meson wf_exp_eq_trans)
  qed
  note nv = wf_nat[OF g]
  note eq = wf_exp_eq_nat_sub[OF s]
  note arg = wf_exp_eq_succ_cong[OF convert_wf_exp_eq[OF eqv nv eq]]
  note mvs = wf_exp_eq_succ_sub[OF e vs]
  note q0 = convert_wf_exp_eq[OF wf_exp_eq_trans[OF mvs arg] nat0
    wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF wf_sub_compose[OF e ww]]]]
  note comp = wf_sub_eq_extend_compose[OF ww nat step e]
  note extend = wf_sub_eq_extend_cong[OF w_we nat q0]
  from wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF e es a]]
    wf_exp_eq_sub_universe[OF wf_sub_compose[OF e es] wf_sub_eq_trans[OF comp extend] wf_exp_eq_refl[OF a]]
  show ?thesis by (rule wf_exp_eq_trans)
qed

lemma wf_natrec_substitution_parts:
  assumes s: "wf_sub g h s" and a: "wf_exp (a_nat # h) (a_typ j) a"
    and z: "wf_exp h (a_sub a (a_extend a_id a_zero)) z"
    and l: "wf_exp (a # a_nat # h) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
  shows "wf_exp (a_nat # g) (a_typ j) (a_sub a (q s))"
    and "wf_exp g (a_sub (a_sub a (q s)) (a_extend a_id a_zero)) (a_sub z s)"
    and "wf_exp (a_sub a (q s) # a_nat # g)
      (a_sub (a_sub a (q s)) (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) (a_sub l (q (q s)))"
    and "wf_exp_eq g (a_typ j) (a_sub (a_sub a (a_extend a_id a_zero)) s) (a_sub (a_sub a (q s)) (a_extend a_id a_zero))"
    and "wf_exp_eq (a_sub a (q s) # a_nat # g) (a_typ j)
      (a_sub (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) (q (q s)))
      (a_sub (a_sub a (q s)) (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))))"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note nat = wf_nat[OF h]
  note Q = wf_sub_lift[OF s nat]
  note ctx = wf_nat_lift_context[OF s]
  note up = wf_ctx_extend[OF g wf_exp_sub_universe[OF g s nat]]
  note rep = wf_exp_sub_universe[OF up Q a]
  note preserve = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note peq = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2,
     THEN conjunct2, THEN conjunct1, rule_format]
  note ty = preserve[OF rep ctx]
  show "wf_exp (a_nat # g) (a_typ j) (a_sub a (q s))" by (rule ty)
  let ?a = "a_sub a (q s)"
  note Z = wf_zero[OF g]
  note nat_t = wf_exp_sub_universe[OF g s nat]
  note zs = convert_wf_exp[OF Z nat_t wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]]
  note z_eq = convert_wf_exp_eq[OF wf_exp_eq_zero_sub[OF s] nat_t wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]]
  note z_app = wf_exp_eq_instantiate_substitute[OF s nat a wf_zero[OF h]]
  note z_change = wf_exp_eq_extend_argument[OF s nat a wf_exp_sub[OF s wf_zero[OF h]] z_eq]
  note z_dst = wf_exp_instantiate[OF wf_nat[OF g] ty Z]
  note z_ty = wf_exp_eq_trans[OF wf_exp_eq_sym[OF z_app]
    wf_exp_eq_trans[OF z_change wf_exp_eq_sym[OF wf_exp_eq_lift_instance[OF s nat a zs]]]]
  show "wf_exp g (a_sub ?a (a_extend a_id a_zero)) (a_sub z s)"
    by (rule convert_wf_exp[OF wf_exp_sub[OF s z] z_dst z_ty])
  show "wf_exp_eq g (a_typ j) (a_sub (a_sub a (a_extend a_id a_zero)) s) (a_sub ?a (a_extend a_id a_zero))"
    by (rule z_ty)
  let ?k = "?a # a_nat # g"
  let ?k' = "?a # a_sub a_nat s # g"
  let ?ww = "a_compose a_weaken a_weaken"
  let ?sn = "a_succ (a_var 1)"
  note kctx = ctx_equiv_extend[OF ctx rep ty]
  note k = wf_exp_context[OF wf_natrec_step_type[OF ty]]
  note k' = wf_ctx_extend[OF up rep]
  note natg = wf_ctx_extend[OF g wf_nat[OF g]]
  note W = wf_sub_weaken[OF natg]
  note W' = wf_sub_weaken[OF k]
  note W2 = wf_sub_compose[OF W' W]
  note sW2 = wf_sub_compose[OF W2 s]
  note move = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2,
     THEN conjunct1, rule_format]
  note moveq = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2,
     THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note V0 = wf_vlookup[OF k ctx_lookup.here]
  note V1 = wf_vlookup[OF k ctx_lookup.there[OF ctx_lookup.here]]
  have N: "wf_exp ?k a_nat (a_var 1)"
  proof -
    note VV = wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF W' W wf_nat[OF g]]]
      wf_exp_eq_nat_sub[OF W2]]
    from convert_wf_exp[OF V1 wf_nat[OF k] VV] show ?thesis by (simp add: One_nat_def)
  qed
  note ns = convert_wf_exp[OF N wf_exp_sub_universe[OF k sW2 nat] wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF sW2]]]
  note tail = wf_sub_eq_lift_twice_extend(2)[OF s nat a]
  note tail' = moveq[OF tail kctx]
  note QA = move[OF Q ctx]
  note qq = wf_sub_lift[OF QA a]
  note WQ = wf_sub_compose[OF W' QA]
  note WQA = wf_exp_sub_universe[OF k WQ a]
  note first = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF W' QA a]]
  note shifted = wf_exp_eq_sub_universe[OF WQ tail' wf_exp_eq_refl[OF a]]
  note Bn = wf_exp_sub_universe[OF k wf_sub_extend[OF sW2 nat ns] a]
  note p = convert_wf_exp[OF V0 Bn wf_exp_eq_trans[OF first shifted]]
  note X = wf_sub_eq_lift_twice_extend(1)[OF s nat a]
  note X' = moveq[OF X kctx]
  note old = wf_natrec_step_type[OF a]
  note rel = wf_exp_eq_sub_universe[OF qq X' wf_exp_eq_refl[OF old]]
  note sc = wf_nat_step_instance[OF sW2 a ns p]
  note sp = wf_succ[OF N]
  note dos = wf_exp_sub_universe[OF k W2 nat_t]
  note sp' = convert_wf_exp[OF sp dos wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF W2]]
     wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF W2 wf_sub_eq_refl[OF W2] wf_exp_eq_nat_sub[OF s]]]]]
  note tgt = wf_natrec_step_type[OF ty]
  note lift = wf_exp_eq_lift_extend[OF s W2 nat sp' a]
  note same = wf_exp_eq_trans[OF rel wf_exp_eq_trans[OF sc wf_exp_eq_sym[OF lift]]]
  show "wf_exp ?k (a_sub ?a (a_extend ?ww ?sn)) (a_sub l (q (q s)))"
    by (rule convert_wf_exp[OF wf_exp_sub[OF qq l] tgt same])
  show "wf_exp_eq ?k (a_typ j) (a_sub (a_sub a (a_extend ?ww ?sn)) (q (q s)))
    (a_sub ?a (a_extend ?ww ?sn))" by (rule same)
qed

lemma certified_environment_lift_convert:
  assumes env: "certified_environment g h s r" and a: "wf_exp h (a_typ j) a"
    and ev: "eval_exp a r d"
    and dst: "wf_exp g (a_typ j) b" and eq: "wf_exp_eq g (a_typ j) b (a_sub a s)"
    and T: "certified_type i d g b"
  shows "certified_environment (b # g) (a # h) (q s)
    (extend_env r (d_neut d (d_var (length g))))"
proof -
  note s = certified_environment_sub[OF env]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  let ?l = "b # g"
  note l = wf_ctx_extend[OF g dst]
  note W = context_weakening.weakening_step[OF l]
  note w = context_weakening_sub[OF W]
  note sw = wf_sub_compose[OF w s]
  have nr: "neutral_represents ?l (a_sub b a_weaken) (a_var 0) (d_var (length g))"
    using neutral_represents_var[OF ctx_lookup.here l] by simp
  have cast: "wf_exp_eq ?l (a_typ j) (a_sub b a_weaken) (a_sub a (a_compose s a_weaken))"
    by (rule wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF w wf_sub_eq_refl[OF w] eq]
      wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w s a]]])
  note v = certified_neutral_value[OF certified_type_weaken[OF W T] nr neutral_agree_var]
  from certified_environment_extend[OF certified_environment_weaken[OF env W] a ev
      certified_value_convert[OF v wf_exp_sub_universe[OF l sw a] cast]]
  show ?thesis by (simp only: q_def)
qed

lemma certified_environment_nat_lift:
  assumes "certified_environment g h s r"
  shows "certified_environment (a_nat # g) (a_nat # h) (q s)
    (extend_env r (d_neut d_nat (d_var (length g))))"
proof -
  note s = certified_environment_sub[OF assms]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  show ?thesis
    by (rule certified_environment_lift_convert[OF assms wf_nat[OF h] eval_exp_nat wf_nat[OF g]
      wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]] certified_type_natural[OF g]])
qed

lemma certified_environment_nat_extend:
  assumes env: "certified_environment g h s r" and cv: "certified_value i d_nat g a_nat m v"
  shows "certified_environment g (a_nat # h) (a_extend s m) (extend_env r v)"
proof -
  note s = certified_environment_sub[OF env]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note a = wf_nat[OF h]
  note dst = wf_exp_sub_universe[OF g s a]
  show ?thesis by (rule certified_environment_extend[OF env a eval_exp_nat
    certified_value_convert[OF cv dst wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]]])
qed

lemma wf_sub_eq_lift_compose:
  assumes s: "wf_sub h g s" and t: "wf_sub k h t" and a: "wf_exp g (a_typ j) a"
  shows "wf_sub_eq (a_sub (a_sub a s) t # k) (a # g)
    (a_compose (q s) (q t)) (q (a_compose s t))"
proof -
  from wf_sub_contexts[OF t] have h: "wf_ctx h" and k: "wf_ctx k" by blast+
  note as = wf_exp_sub_universe[OF h s a]
  let ?l = "a_sub (a_sub a s) t # k"
  note l = wf_ctx_extend[OF k wf_exp_sub_universe[OF k t as]]
  note w = wf_sub_weaken[OF l]
  note v = wf_vlookup[OF l ctx_lookup.here]
  note tw = wf_sub_compose[OF w t]
  note stw = wf_sub_compose[OF tw s]
  note v' = convert_wf_exp[OF v wf_exp_sub_universe[OF l tw as] wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w t as]]]
  note v'' = convert_wf_exp[OF v' wf_exp_sub_universe[OF l stw a] wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF tw s a]]]
  note e = wf_sub_eq_lift_extend[OF s tw a v']
  note rev = wf_sub_eq_sym[OF wf_sub_eq_compose_assoc[OF s t w]]
  note ext = wf_sub_eq_extend_cong[OF rev a wf_exp_eq_refl[OF v'']]
  from wf_sub_eq_trans[OF e ext] show ?thesis by (simp only: q_def)
qed

lemma wf_sub_eq_lift_instantiate_twice:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
    and b: "wf_exp (a # h) (a_typ j) b"
    and m: "wf_exp g (a_sub a s) m"
    and n: "wf_exp g (a_sub (a_sub b (q s)) (a_extend a_id m)) n"
  shows "wf_sub_eq g (b # a # h) (a_compose (q (q s)) (a_extend (a_extend a_id m) n))
    (a_extend (a_extend s m) n)"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note sa = wf_exp_sub_universe[OF g s a]
  note q = wf_sub_lift[OF s a]
  note t = wf_sub_instantiate[OF sa m]
  note outer = wf_sub_eq_lift_extend[OF q t b n]
  note inner = wf_sub_eq_lift_instantiate[OF s a m]
  note q1 = wf_sub_compose[OF t q]
  note dest = wf_exp_sub_universe[OF g q1 b]
  note cast = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t q b]]
  note nt = convert_wf_exp[OF n dest cast]
  from outer wf_sub_eq_extend_cong[OF inner b wf_exp_eq_refl[OF nt]]
  show ?thesis by (rule wf_sub_eq_trans)
qed

lemma wf_nat_step_substitution:
  assumes "wf_exp (a_nat # g) (a_typ i) a"
  shows "wf_sub (a # a_nat # g) (a_nat # g) (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))"
proof -
  let ?h = "a # a_nat # g"
  note ah = wf_exp_context[OF wf_natrec_step_type[OF assms]]
  note nh = wf_exp_context[OF assms]
  from wf_ctx_consE[OF nh] have g: "wf_ctx g" by blast
  note ww = wf_sub_compose[OF wf_sub_weaken[OF ah] wf_sub_weaken[OF nh]]
  note lookup = wf_vlookup[OF ah ctx_lookup.there[OF ctx_lookup.here]]
  note nat = wf_nat[OF g]
  note a = wf_exp_sub_universe[OF ah ww nat]
  note c = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF wf_sub_weaken[OF ah] wf_sub_weaken[OF nh] nat]]
  have v: "wf_exp ?h (a_sub a_nat (a_compose a_weaken a_weaken)) (a_var 1)"
    using convert_wf_exp[OF lookup a c] by (simp add: One_nat_def)
  note w = wf_exp_eq_nat_sub[OF ww]
  note succ = wf_succ[OF convert_wf_exp[OF v wf_nat[OF ah] w]]
  show ?thesis by (rule wf_sub_extend[OF ww nat convert_wf_exp[OF succ a wf_exp_eq_sym[OF w]]])
qed

lemma wf_natrec_quote:
  assumes w: "wf_exp (a_nat # g) (a_typ i) a"
    "wf_exp g (a_sub a (a_extend a_id a_zero)) z"
    "wf_exp (a # a_nat # g) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    "wf_exp g a_nat m"
    and a: "wf_exp (a_nat # g) (a_typ i) a'"
    and z: "wf_exp g (a_sub a (a_extend a_id a_zero)) z'"
    and l: "wf_exp (a # a_nat # g) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l'"
    and m: "wf_exp g a_nat m'"
    and eq: "wf_exp_eq (a_nat # g) (a_typ i) a a'"
    "wf_exp_eq g (a_sub a (a_extend a_id a_zero)) z z'"
    "wf_exp_eq (a # a_nat # g) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l l'"
    "wf_exp_eq g a_nat m m'"
  shows "wf_exp g (a_sub a (a_extend a_id m)) (a_natrec a' z' l' m')"
    and "wf_exp_eq g (a_sub a (a_extend a_id m)) (a_natrec a z l m) (a_natrec a' z' l' m')"
proof -
  note g = wf_exp_context[OF w(4)]
  note nh = wf_exp_context[OF w(1)]
  note nat = wf_nat[OF g]
  note zero = wf_zero[OF g]
  note zi = wf_sub_instantiate[OF nat zero]
  note ze = wf_exp_eq_sub_universe[OF zi wf_sub_eq_refl[OF zi] eq(1)]
  note z' = convert_wf_exp[OF z wf_exp_instantiate[OF nat a zero] ze]
  note ctx = ctx_equiv.cons[OF ctx_equiv_refl[OF nh] w(1,1) a wf_exp_eq_sym[OF eq(1)]]
  note l0 = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF l ctx]
  note si = wf_nat_step_substitution[OF a]
  note se = wf_exp_eq_sub_universe[OF si wf_sub_eq_refl[OF si] eq(1)]
  note l' = convert_wf_exp[OF l0 wf_natrec_step_type[OF a] se]
  note re = wf_natrec[OF a z' l' m]
  note mi = wf_sub_instantiate[OF nat m]
  note er = wf_exp_eq_trans[OF wf_exp_eq_instantiate_argument[OF nat a m wf_exp_eq_sym[OF eq(4)]]
    wf_exp_eq_sub_universe[OF wf_sub_instantiate[OF nat w(4)] wf_sub_eq_refl[OF wf_sub_instantiate[OF nat w(4)]]
      wf_exp_eq_sym[OF eq(1)]]]
  show "wf_exp g (a_sub a (a_extend a_id m)) (a_natrec a' z' l' m')"
    by (rule convert_wf_exp[OF re wf_exp_instantiate[OF nat w(1,4)] er])
  show "wf_exp_eq g (a_sub a (a_extend a_id m)) (a_natrec a z l m) (a_natrec a' z' l' m')"
    by (rule wf_exp_eq_natrec_cong[OF w(1) eq])
qed

lemma wf_nat_lift_compose:
  assumes s: "wf_sub g h s" and t: "wf_sub k g t"
  shows "wf_sub_eq (a_nat # k) (a_nat # h) (a_compose (q s) (q t)) (q (a_compose s t))"
proof -
  from wf_sub_contexts[OF s] wf_sub_contexts[OF t] have h: "wf_ctx h" and g: "wf_ctx g" and k: "wf_ctx k"
    by blast+
  note na = wf_nat[OF h]
  note as = wf_exp_sub_universe[OF g s na]
  note ast = wf_exp_sub_universe[OF k t as]
  note eq = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF t wf_sub_eq_refl[OF t] wf_exp_eq_nat_sub[OF s]]
      wf_exp_eq_nat_sub[OF t]]
  note ctx = ctx_equiv.cons[OF ctx_equiv_refl[OF k] ast ast wf_nat[OF k] wf_exp_eq_sym[OF eq]]
  from ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
      THEN conjunct2, THEN conjunct1, rule_format, OF wf_sub_eq_lift_compose[OF s t na] ctx]
  show ?thesis .
qed

lemma certified_natrec_neutral:
  assumes w: "wf_exp (a_nat # h) (a_typ j) a"
    "wf_exp h (a_sub a (a_extend a_id a_zero)) z"
    "wf_exp (a # a_nat # h) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and A: "evaluates_with_certificate (a_nat # h) (a_typ j) a"
    and Z: "evaluates_with_certificate h (a_sub a (a_extend a_id a_zero)) z"
    and L: "evaluates_with_certificate (a # a_nat # h)
      (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and E: "certified_environment g h s r" and pn: "neutral_represents g a_nat n p"
    and ez: "eval_exp z r u"
  shows "neutral_represents g (a_sub (a_sub a (q s)) (a_extend a_id n))
    (a_natrec (a_sub a (q s)) (a_sub z s) (a_sub l (q (q s))) n) (d_natrec r a u l p)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  note s = certified_environment_sub[OF E]
  from pn have n: "wf_exp g a_nat n" unfolding represents_def by blast
  from wf_natrec[OF wf_natrec_substitution_parts(1,2,3)[OF s w] n]
  show "wf_exp g (a_sub (a_sub a (q s)) (a_extend a_id n))
    (a_natrec (a_sub a (q s)) (a_sub z s) (a_sub l (q (q s))) n)" .
next
  fix k t qn
  assume t: "context_weakening g k t"
    and rd: "read_ne (length k) (d_natrec r a u l p) qn"
  let ?a = "a_sub a (q s)"
  let ?z = "a_sub z s"
  let ?l = "a_sub l (q (q s))"
  let ?aa = "a_sub ?a (q t)"
  let ?zz = "a_sub ?z t"
  let ?ll = "a_sub ?l (q (q t))"
  let ?nt = "a_sub n t"
  let ?n = "d_neut d_nat (d_var (length k))"
  let ?step = "a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))"
  let ?T = "a_sub (a_sub ?a (a_extend a_id n)) t"
  let ?R = "a_sub (a_natrec ?a ?z ?l n) t"
  from rd obtain d d0 dS v anorm znf lnf pnf where
    rd': "qn = ne_natrec anorm znf lnf pnf" "eval_exp a (extend_env r ?n) d"
      "read_typ (Suc (length k)) d anorm" "eval_exp a (extend_env r d_zero) d0"
      "read_nf (length k) (d_dom d0 u) znf" "eval_exp a (extend_env r (d_succ ?n)) dS"
      "eval_exp l (extend_env (extend_env r ?n) (d_neut d (d_var (Suc (length k))))) v"
      "read_nf (Suc (Suc (length k))) (d_dom dS v) lnf" "read_ne (length k) p pnf"
    by (auto simp: read_constructor_simps)
  note sw = certified_environment_weaken[OF E t]
  note s = certified_environment_sub[OF E]
  note t' = context_weakening_sub[OF t]
  note st = certified_environment_sub[OF sw]
  from wf_sub_contexts[OF s] wf_sub_contexts[OF t'] have h: "wf_ctx h" and g: "wf_ctx g" and k: "wf_ctx k" by blast+
  note a = wf_natrec_substitution_parts(1,2,3,4,5)[OF s w]
  note aa = wf_natrec_substitution_parts(1,2,3,4,5)[OF t' a(1,2,3)]
  note En = certified_environment_nat_lift[OF sw]
  note Q = certified_environment_sub[OF certified_environment_nat_lift[OF E]]
  note Qt = wf_sub_lift[OF t' wf_nat[OF g]]
  note submove = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2,
    THEN conjunct1, rule_format]
  note Qk = submove[OF Qt wf_nat_lift_context[OF t']]
  note Qst = wf_sub_compose[OF Qk Q]
  note eqQ = wf_nat_lift_compose[OF s t']
  note E' = certified_environment_convert[OF En Qst eqQ]
  from evaluation_of_declared_type[OF A E'] obtain d' where d': "eval_exp a (extend_env r ?n) d'"
    and D: "certified_type j d' (a_nat # k) (a_sub a (a_compose (q s) (q t)))"
      "type_represents j (a_nat # k) (a_sub a (a_compose (q s) (q t))) d'" .
  note cast = wf_exp_eq_compose_universe[OF Qk Q w(1)]
  from certified_type_convert[OF D(1) aa(1) cast] eval_unique(1)[OF d' rd'(2)]
  have T: "certified_type j d (a_nat # k) ?aa" by simp
  from represents_type_equal[OF D(2) aa(1) cast] eval_unique(1)[OF d' rd'(2)]
  have rt: "type_represents j (a_nat # k) ?aa d" by simp
  have rdA: "read_typ (length (a_nat # k)) d anorm" using rd'(3) by simp
  from represents_readback[OF rt rdA] have aq: "wf_exp (a_nat # k) (a_typ j) (nf_to_exp anorm)"
    "wf_exp_eq (a_nat # k) (a_typ j) ?aa (nf_to_exp anorm)" by simp_all
  from evaluates_with_certificateD[OF Z sw]
  obtain iz dz uz where z: "eval_exp (a_sub a (a_extend a_id a_zero)) r dz" "eval_exp z r uz"
    and Cz: "certified_value iz dz k (a_sub (a_sub a (a_extend a_id a_zero)) (a_compose s t))
      (a_sub z (a_compose s t)) uz" .
  note orig0 = wf_exp_instantiate[OF wf_nat[OF h] w(1) wf_zero[OF h]]
  note zstep = wf_exp_eq_trans[OF wf_exp_eq_compose_universe[OF t' s orig0]
    wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF t' wf_sub_eq_refl[OF t'] a(4)] aa(4)]]
  note tz = wf_exp_instantiate[OF wf_nat[OF k] aa(1) wf_zero[OF k]]
  note mz = convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF t' s w(2)] tz zstep]
  note CZ = certified_value_equal_term[OF certified_value_convert[OF Cz tz zstep] aa(2) mz]
  have zd: "dz = d0"
    by (rule eval_unique(1)[OF z(1) eval_exp_sub[OF eval_sub_extend[OF eval_sub_id eval_exp_zero] rd'(4)]])
  from eval_unique(1)[OF z(2) ez] zd certified_value_readback[OF CZ] rd'(5)
  have zq: "wf_exp k (a_sub ?aa (a_extend a_id a_zero)) (nf_to_exp znf)"
    "wf_exp_eq k (a_sub ?aa (a_extend a_id a_zero)) ?zz (nf_to_exp znf)" by simp_all
  note LS = certified_environment_lift_convert[OF E' w(1) rd'(2) aa(1) wf_exp_eq_sym[OF cast] T]
  note QS = wf_sub_lift[OF Q w(1)]
  note QT = wf_sub_lift[OF Qk a(1)]
  note Sctx = wf_sub_compose[OF QT QS]
  note Seq = wf_sub_eq_lift_compose[OF Q Qk w(1)]
  note LS = certified_environment_convert[OF LS Sctx Seq]
  let ?head = "extend_env (extend_env r ?n) (d_neut d (d_var (Suc (length k))))"
  let ?lty = "a_sub ?aa ?step"
  from evaluates_with_certificateD[OF L LS[simplified]]
  obtain level ds vs where l': "eval_exp (a_sub a ?step) ?head ds" "eval_exp l ?head vs"
    and CL: "certified_value level ds (?aa # a_nat # k) (a_sub (a_sub a ?step) (a_compose (q (q s)) (q (q t))))
      (a_sub l (a_compose (q (q s)) (q (q t)))) vs" .
  note lty = wf_natrec_step_type[OF aa(1)]
  note eqL = wf_exp_eq_trans[OF wf_exp_eq_compose_universe[OF QT QS wf_natrec_step_type[OF w(1)]]
    wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF QT wf_sub_eq_refl[OF QT] a(5)] aa(5)]]
  note lterm = convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF QT QS w(3)] lty eqL]
  note CL = certified_value_equal_term[OF certified_value_convert[OF CL lty eqL] aa(3) lterm]
  have SE: "eval_sub ?step ?head (extend_env r (d_succ ?n))" by (simp add: eval_constructor_simps)
  have rdL: "read_nf (length (?aa # a_nat # k)) (d_dom dS v) lnf" using rd'(8) by simp
  from eval_unique(1)[OF l'(1) eval_exp_sub[OF SE rd'(6)]] eval_unique(1)[OF l'(2) rd'(7)] certified_value_readback[OF CL] rdL
  have lq: "wf_exp (?aa # a_nat # k) ?lty (nf_to_exp lnf)"
    "wf_exp_eq (?aa # a_nat # k) ?lty ?ll (nf_to_exp lnf)" by simp_all
  from represents_readback[OF represents_weaken[OF pn t] rd'(9)]
  have pn': "wf_exp k (a_sub a_nat t) (ne_to_exp pnf)"
    "wf_exp_eq k (a_sub a_nat t) ?nt (ne_to_exp pnf)" by blast+
  from pn have n: "wf_exp g a_nat n" unfolding represents_def by blast
  note nk = convert_wf_exp[OF wf_exp_sub[OF t' n] wf_nat[OF k] wf_exp_eq_nat_sub[OF t']]
  note u' = convert_wf_exp[OF pn'(1) wf_nat[OF k] wf_exp_eq_nat_sub[OF t']]
  note ueq = convert_wf_exp_eq[OF pn'(2) wf_nat[OF k] wf_exp_eq_nat_sub[OF t']]
  note quote = wf_natrec_quote[OF aa(1,2,3) nk aq(1) zq(1) lq(1) u' aq(2) zq(2) lq(2) ueq]
  note dst = wf_exp_sub_universe[OF k t' wf_exp_instantiate[OF wf_nat[OF g] a(1) n]]
  note leg = wf_exp_eq_instantiate_substitute[OF t' wf_nat[OF g] a(1) n]
  note ll = wf_exp_eq_lift_instance[OF t' wf_nat[OF g] a(1) wf_exp_sub[OF t' n]]
  note ntype = wf_exp_eq_trans[OF ll leg]
  from convert_wf_exp[OF quote(1) dst ntype]
    wf_exp_eq_trans[OF convert_wf_exp_eq[OF wf_exp_eq_natrec_sub[OF t' a(1,2,3) n] dst leg]
      convert_wf_exp_eq[OF quote(2) dst ntype]] rd'(1)
  show "wf_exp k ?T (ne_to_exp qn) \<and> wf_exp_eq k ?T ?R (ne_to_exp qn)" by simp
qed

lemma evaluable_natrec_neutral:
  assumes a: "wf_exp (a_nat # h) (a_typ j) a"
    and z: "wf_exp h (a_sub a (a_extend a_id a_zero)) z"
    and l: "wf_exp (a # a_nat # h)
      (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and rr: "related_env h r r" and ez: "eval_exp z r u" and p: "neutral_agree p p"
  shows "neutral_agree (d_natrec r a u l p) (d_natrec r a u l p)"
  unfolding neutral_agree_def
proof
  fix k
  note sem = declarative_exp_semantics[OF a, unfolded semantic_expression_universe]
  have motive: "\<exists>d e R. eval_exp a (extend_env r x) d \<and> eval_exp a (extend_env r x) e \<and> type_relation j d e R"
    if x: "nat_value x x" for x
  proof -
    have ctx: "related_env (a_nat # h) (extend_env r x) (extend_env r x)"
      by (rule related_env.related_extend[where R=nat_value and i=0,
        OF rr eval_exp_nat eval_exp_nat semantic_type.sem_nat x])
    from spec[OF spec[OF sem, of "extend_env r x"], of "extend_env r x", THEN mp, OF ctx] show ?thesis .
  qed
  let ?x = "d_neut d_nat (d_var k)"
  have x: "nat_value ?x ?x" by (rule nat_value.nat_neutral[OF neutral_agree_var])
  from motive[OF x] obtain a0 a1 R where e: "eval_exp a (extend_env r ?x) a0" "eval_exp a (extend_env r ?x) a1"
    and R: "type_relation j a0 a1 R" by blast
  from eval_unique(1)[OF e] R have R: "type_relation j a0 a0 R" by simp
  from readback_domain[OF universe_readback[OF R]] obtain na where ra: "read_typ (Suc k) a0 na"
    unfolding type_agree_def by blast
  let ?u = "d_neut a0 (d_var (Suc k))"
  have mem: "R ?u ?u" by (rule readback_reflect[OF universe_readback[OF R] neutral_agree_var])
  note env0 = related_env.related_extend[where i=0, OF rr eval_exp_nat eval_exp_nat semantic_type.sem_nat x]
  note env1 = related_env.related_extend[OF env0 e(1,1) R mem]
  from motive[OF nat_value.nat_succ[OF x]] obtain c d S where v: "eval_exp a (extend_env r (d_succ ?x)) c"
    "eval_exp a (extend_env r (d_succ ?x)) d" and S: "type_relation j c d S" by blast
  from eval_unique(1)[OF v] S have S: "type_relation j c c S" by simp
  let ?step = "a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))"
  let ?env = "extend_env (extend_env r ?x) ?u"
  have we: "eval_sub ?step ?env (extend_env r (d_succ ?x))" by (simp add: eval_constructor_simps)
  from semantic_related_values[OF declarative_exp_semantics[OF l] env1 eval_exp_sub[OF we v(1)] S]
  obtain l0 l1 where l': "eval_exp l ?env l0" "eval_exp l ?env l1" and LL: "S l0 l1" .
  from eval_unique(1)[OF l'] LL have inS: "S l0 l0" by simp
  from readback_value[OF universe_readback[OF S] inS] obtain nl where rl: "read_nf (Suc (Suc k)) (d_dom c l0) nl"
    unfolding value_agree_def by blast
  from motive[OF nat_value.nat_zero] obtain z0 z1 U where zw: "eval_exp a (extend_env r d_zero) z0"
    "eval_exp a (extend_env r d_zero) z1" and U: "type_relation j z0 z1 U" by blast
  from eval_unique(1)[OF zw] U have U: "type_relation j z0 z0 U" by simp
  note et = eval_exp_sub[OF eval_sub_extend[OF eval_sub_id eval_exp_zero] zw(1)]
  from semantic_related_values[OF declarative_exp_semantics[OF z] rr et U]
  obtain u0 u1 where vz: "eval_exp z r u0" "eval_exp z r u1" and memory: "U u0 u1" .
  from eval_unique(1)[OF ez vz(1)] eval_unique(1)[OF ez vz(2)] memory have inU: "U u u" by simp
  from readback_value[OF universe_readback[OF U] inU] obtain nz where rz: "read_nf k (d_dom z0 u) nz"
    unfolding value_agree_def by blast
  from p obtain np where rp: "read_ne k p np" unfolding neutral_agree_def by blast
  from read_ne_natrec[OF e(1) ra zw(1) rz v(1) l'(1) rl rp]
  show "\<exists>n. read_ne k (d_natrec r a u l p) n \<and> read_ne k (d_natrec r a u l p) n" by blast
qed

lemma certified_natrec_change_argument:
  assumes w: "wf_exp (a_nat # g) (a_typ j) a"
    "wf_exp g (a_sub a (a_extend a_id a_zero)) z"
    "wf_exp (a # a_nat # g) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and m: "wf_exp g a_nat m" and n: "wf_exp g a_nat n" and eq: "wf_exp_eq g a_nat m n"
    and C: "certified_value i d g (a_sub a (a_extend a_id n)) (a_natrec a z l n) u"
  shows "certified_value i d g (a_sub a (a_extend a_id m)) (a_natrec a z l m) u"
proof -
  note nt = wf_nat[OF wf_exp_context[OF m]]
  note dst = wf_exp_instantiate[OF nt w(1) m]
  note cast = wf_exp_eq_instantiate_argument[OF nt w(1) n wf_exp_eq_sym[OF eq]]
  note tr = wf_exp_eq_natrec_cong[OF w(1) wf_exp_eq_refl[OF w(1)] wf_exp_eq_refl[OF w(2)]
    wf_exp_eq_refl[OF w(3)] eq]
  show ?thesis
    by (rule certified_value_equal_term[OF certified_value_convert[OF C dst cast]
          wf_natrec[OF w m] wf_exp_eq_sym[OF tr]])
qed

lemma certified_natrec_evaluation:
  assumes w: "wf_exp (a_nat # h) (a_typ j) a"
    "wf_exp h (a_sub a (a_extend a_id a_zero)) z"
    "wf_exp (a # a_nat # h) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and A: "evaluates_with_certificate (a_nat # h) (a_typ j) a"
    and Z: "evaluates_with_certificate h (a_sub a (a_extend a_id a_zero)) z"
    and L: "evaluates_with_certificate (a # a_nat # h)
      (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and e: "certified_environment g h s r"
    and repr: "natural_representation g n x" and x: "nat_value x x"
  shows "\<exists>d u. eval_exp a (extend_env r x) d \<and> eval_natrec a z l x r u \<and>
    certified_value j d g (a_sub (a_sub a (q s)) (a_extend a_id n))
      (a_natrec (a_sub a (q s)) (a_sub z s) (a_sub l (q (q s))) n) u"
proof -
  let ?a = "a_sub a (q s)"
  let ?z = "a_sub z s"
  let ?l = "a_sub l (q (q s))"
  let ?T = "\<lambda>m. a_sub ?a (a_extend a_id m)"
  let ?R = "a_natrec ?a ?z ?l"
  let ?step = "a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note ng = wf_nat[OF g]
  note nh = wf_nat[OF h]
  note forms = wf_natrec_substitution_parts[OF s w]
  have dst: "wf_exp g (a_typ j) (?T m)" if "wf_exp g a_nat m" for m
    by (rule wf_exp_instantiate[OF ng forms(1) that])
  have cast: "wf_exp_eq g (a_typ j) (?T m) (a_sub a (a_extend s m))"
    if M: "wf_exp g a_nat m" for m
  proof -
    note m = convert_wf_exp[OF M wf_exp_sub_universe[OF g s nh] wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]]
    show ?thesis by (rule wf_exp_eq_lift_instance[OF s nh w(1) m])
  qed
  from evaluates_with_certificateD[OF Z e]
  obtain iz dz uz where ez: "eval_exp (a_sub a (a_extend a_id a_zero)) r dz" "eval_exp z r uz"
    and CZ: "certified_value iz dz g (a_sub (a_sub a (a_extend a_id a_zero)) s) ?z uz" .
  from ez(1) have Dz: "eval_exp a (extend_env r d_zero) dz" by (simp add: eval_constructor_simps)
  have aux: "\<exists>d u. eval_exp a (extend_env r x) d \<and> eval_natrec a z l x r u \<and>
    certified_value j d g (?T n) (?R n) u"
    if repr: "natural_representation k n x" and k: "k = g" and x: "nat_value x x" for k n x
    using repr k x
  proof (induction rule: natural_representation.induct)
    case (represent_zero k m)
    note m = represent_zero.hyps[unfolded represent_zero.prems(1)]
    note zero = wf_zero[OF g]
    have nz: "natural_representation g a_zero d_zero"
      by (rule natural_representation.represent_zero[OF zero wf_exp_eq_refl[OF zero]])
    note Env = certified_environment_nat_extend[OF e certified_natural_intro[OF nz nat_value.nat_zero]]
    note Vz = evaluation_of_wellformed_code[OF w(1) Env Dz]
    note beta = wf_exp_eq_nat_beta_zero[OF forms(1,2,3)]
    note out = certified_value_convert[OF certified_value_same_rank[OF CZ Vz] dst[OF zero] forms(4)]
    note out = certified_value_equal_term[OF out wf_natrec[OF forms(1,2,3) zero] wf_exp_eq_sym[OF beta]]
    note result = certified_natrec_change_argument[OF forms(1,2,3) m(1) zero m(2) out]
    from Dz eval_natrec_zero[OF ez(2), of a l] result show ?case by blast
  next
    case (represent_succ k n v m)
    note reps = represent_succ.hyps[unfolded represent_succ.prems(1)]
    from natural_representation_readback[OF reps(1)] have n: "wf_exp g a_nat n"
      unfolding represents_def by blast
    from represent_succ.prems(2) have vv: "nat_value v v" by cases auto
    from represent_succ.IH[OF represent_succ.prems(1) vv] obtain d u where raw: "eval_exp a (extend_env r v) d" "eval_natrec a z l v r u"
      and ih: "certified_value j d g (?T n) (?R n) u" by blast
    note rr = wf_natrec[OF forms(1,2,3) n]
    note n' = convert_wf_exp[OF n wf_exp_sub_universe[OF g s nh] wf_exp_eq_sym[OF wf_exp_eq_nat_sub[OF s]]]
    note Q = certified_environment_sub[OF certified_environment_nat_lift[OF e]]
    note QQ = wf_sub_lift[OF Q w(1)]
    note pred = certified_natural_intro[OF reps(1) vv]
    note EnvN = certified_environment_nat_extend[OF e pred]
    note ns = certified_environment_sub[OF EnvN]
    note dstN = wf_exp_sub_universe[OF g ns w(1)]
    note cr = certified_value_convert[OF ih dstN cast[OF n]]
    note EnvR = certified_environment_extend[OF EnvN w(1) raw(1) cr]
    let ?rho = "extend_env (extend_env r v) u"
    from evaluates_with_certificateD[OF L EnvR] obtain k f y where S: "eval_exp (a_sub a ?step) ?rho f" "eval_exp l ?rho y"
      and CS: "certified_value k f g (a_sub (a_sub a ?step) (a_extend (a_extend s n) (?R n)))
        (a_sub l (a_extend (a_extend s n) (?R n))) y" .
    have F: "eval_exp a (extend_env r (d_succ v)) f" using S(1) by (simp add: eval_constructor_simps)
    note su = wf_succ[OF n]
    note sn = natural_representation.represent_succ[OF reps(1) su wf_exp_eq_refl[OF su]]
    note EnvS = certified_environment_nat_extend[OF e certified_natural_intro[OF sn nat_value.nat_succ[OF vv]]]
    note VS = evaluation_of_wellformed_code[OF w(1) EnvS F]
    note gr = convert_wf_exp[OF rr dstN cast[OF n]]
    note s_eq = wf_exp_eq_trans[OF wf_nat_step_instance[OF s w(1) n' gr] wf_exp_eq_sym[OF cast[OF su]]]
    note vy = certified_value_convert[OF certified_value_same_rank[OF CS VS] dst[OF su] s_eq]
    let ?t = "a_extend (a_extend a_id n) (?R n)"
    note ins = wf_sub_extend[OF wf_sub_instantiate[OF ng n] forms(1) rr]
    note rawb = wf_exp_eq_nat_beta_succ[OF forms(1,2,3) n]
    note wr = wf_sub_eq_lift_instantiate_twice[OF s nh w(1) n' rr]
    note ca = wf_exp_eq_sub_universe[OF wf_sub_compose[OF ins QQ] wr wf_exp_eq_refl[OF wf_natrec_step_type[OF w(1)]]]
    note cb = wf_exp_eq_trans[OF ca s_eq]
    note bind = convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_sub_cong[OF wf_exp_eq_refl[OF w(3)] wr]]
      dst[OF su] cb]
    note comp = convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF ins QQ w(3)] dst[OF su] cb]
    note beta = wf_exp_eq_trans[OF wf_exp_eq_trans[OF bind comp] wf_exp_eq_sym[OF rawb]]
    note out = certified_value_equal_term[OF vy wf_natrec[OF forms(1,2,3) su] beta]
    note res = certified_natrec_change_argument[OF forms(1,2,3) reps(2) su reps(3) out]
    from F eval_natrec_succ[OF raw(2) S(2)] res show ?case by blast
  next
    case (represent_neutral k m p b)
    note rep = represent_neutral.hyps[unfolded represent_neutral.prems(1)]
    from represent_neutral.prems(2) have pa: "neutral_agree p p" by (cases rule: nat_value.cases) auto
    note CV = certified_natural_intro[OF natural_representation.represent_neutral[OF rep] represent_neutral.prems(2)]
    note EN = certified_environment_nat_extend[OF e CV]
    from evaluation_of_declared_type[OF A EN] obtain f where f: "eval_exp a (extend_env r (d_neut b p)) f"
      and C: "certified_type j f g (a_sub a (a_extend s m))" "type_represents j g (a_sub a (a_extend s m)) f" .
    from natural_representation_readback[OF natural_representation.represent_neutral[OF rep]]
    have m: "wf_exp g a_nat m" unfolding represents_def by blast
    note ty = certified_type_convert[OF C(1) dst[OF m] wf_exp_eq_sym[OF cast[OF m]]]
    note nr = certified_natrec_neutral[OF w A Z L e rep ez(2)]
    note agree = evaluable_natrec_neutral[OF w certified_environment_related[OF e] ez(2) pa]
    from f eval_natrec_neut[OF ez(2) f] certified_neutral_value[OF ty nr agree]
    show ?case by blast
  qed
  show ?thesis by (rule aux[OF repr refl x])
qed

lemma certified_typing_natrec:
  assumes w: "wf_exp (a_nat # h) (a_typ j) a"
    "wf_exp h (a_sub a (a_extend a_id a_zero)) z"
    "wf_exp (a # a_nat # h) (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    "wf_exp h a_nat m"
    and A: "evaluates_with_certificate (a_nat # h) (a_typ j) a"
    and Z: "evaluates_with_certificate h (a_sub a (a_extend a_id a_zero)) z"
    and L: "evaluates_with_certificate (a # a_nat # h)
      (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) l"
    and M: "evaluates_with_certificate h a_nat m"
  shows "evaluates_with_certificate h (a_sub a (a_extend a_id m)) (a_natrec a z l m)"
  unfolding evaluates_with_certificate_def
proof (intro allI impI)
  fix g s r
  assume e: "certified_environment g h s r"
  note s = certified_environment_sub[OF e]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  note cast = wf_exp_eq_nat_sub[OF s]
  from evaluates_with_certificateD[OF M e] obtain i d x where ev: "eval_exp a_nat r d" "eval_exp m r x"
    and C: "certified_value i d g (a_sub a_nat s) (a_sub m s) x" .
  from ev(1) C have CV: "certified_value i d_nat g (a_sub a_nat s) (a_sub m s) x"
    by (simp add: eval_constructor_simps)
  note nv = certified_value_properties(4)[OF CV, unfolded natural_code_values]
  note rep = certified_natural_elim[OF certified_value_convert[OF CV wf_nat[OF g] cast]]
  from certified_natrec_evaluation[OF w(1,2,3) A Z L e rep nv] obtain d u where raw:
    "eval_exp a (extend_env r x) d" "eval_natrec a z l x r u"
    and res: "certified_value j d g (a_sub (a_sub a (q s)) (a_extend a_id (a_sub m s)))
      (a_natrec (a_sub a (q s)) (a_sub z s) (a_sub l (q (q s))) (a_sub m s)) u" by blast
  let ?T = "a_sub a (a_extend a_id m)"
  let ?R = "a_natrec a z l m"
  note dst = wf_exp_sub_universe[OF g s wf_exp_instantiate[OF wf_nat[OF h] w(1,4)]]
  note ty1 = wf_exp_eq_instantiate_substitute[OF s wf_nat[OF h] w(1,4)]
  note ty2 = wf_exp_eq_lift_instance[OF s wf_nat[OF h] w(1) wf_exp_sub[OF s w(4)]]
  note C = certified_value_convert[OF res dst wf_exp_eq_trans[OF ty2 ty1]]
  note eq = convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_natrec_sub[OF s w]] dst ty1]
  note rtn = certified_value_equal_term[OF C wf_exp_sub[OF s wf_natrec[OF w]] eq]
  from rtn eval_exp_sub[OF eval_sub_extend[OF eval_sub_id ev(2)] raw(1)] eval_exp_natrec[OF ev(2) raw(2)]
  show "\<exists>i d u. eval_exp ?T r d \<and> eval_exp ?R r u \<and>
    certified_value i d g (a_sub ?T s) (a_sub ?R s) u" by blast
qed

lemma wf_eqrec_lifts:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
  shows "wf_sub (a_sub a s # g) (a # h) (q s)"
    and "wf_sub (eqrec_endpoints (a_sub a s) g) (eqrec_endpoints a h) (q (q s))"
    and "wf_sub (eqrec_equation (a_sub a s) # eqrec_endpoints (a_sub a s) g)
      (eqrec_equation a # eqrec_endpoints a h) (q (q (q s)))"
    and "wf_exp_eq (eqrec_endpoints (a_sub a s) g) (a_typ i)
      (a_sub (eqrec_equation a) (q (q s))) (eqrec_equation (a_sub a s))"
    and "wf_exp_eq (a_sub a s # g) (a_typ i)
      (a_sub (a_sub a a_weaken) (q s)) (a_sub (a_sub a s) a_weaken)"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  let ?a = "a_sub a s"
  let ?g = "?a # g"
  let ?h = "a # h"
  let ?a1 = "a_sub a a_weaken"
  let ?g1 = "eqrec_endpoints ?a g"
  let ?h1 = "eqrec_endpoints a h"
  let ?a2 = "a_sub ?a (a_compose a_weaken a_weaken)"
  let ?eq = "eqrec_equation ?a"
  note af = wf_exp_sub_universe[OF g s a]
  note q = wf_sub_lift[OF s a]
  show "wf_sub ?g ?h (q s)" by (rule q)
  note g0 = wf_ctx_extend[OF g af]
  note h0 = wf_ctx_extend[OF h a]
  note w0 = wf_sub_weaken[OF g0]
  note u0 = wf_sub_weaken[OF h0]
  note a1 = wf_exp_sub_universe[OF h0 u0 a]
  note A1 = wf_exp_sub_universe[OF g0 w0 af]
  note g1 = wf_ctx_extend[OF g0 A1]
  note w1 = wf_sub_weaken[OF g1]
  note cast = wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF q u0 a]]
    wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF wf_sub_compose[OF q u0] wf_sub_eq_weaken_lift[OF s a]
      wf_exp_eq_refl[OF a]] wf_exp_eq_compose_universe[OF w0 s a]]]
  show "wf_exp_eq ?g (a_typ i) (a_sub ?a1 (q s)) (a_sub ?a a_weaken)" by (rule cast)
  note A2 = wf_eqrec_equation_parts(1)[OF af]
  note wx = wf_sub_compose[OF w1 q]
  note ww = wf_sub_compose[OF w1 w0]
  note u = wf_exp_eq_trans[OF wf_exp_eq_compose_universe[OF w1 q a1]
    wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF w1 wf_sub_eq_refl[OF w1] cast]
      wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w1 w0 af]]]]
  note v0 = wf_exp_eq_variable_lift[OF s a]
  note eq0 = wf_exp_eq_sub_cong[OF v0 wf_sub_eq_refl[OF w1]]
  note x0 = wf_exp_eq_sub_compose[OF w1 q wf_vlookup[OF h0 ctx_lookup.here]]
  note t = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF w1 wf_sub_eq_refl[OF w1] wf_exp_eq_compose_universe[OF w0 s a]]
    wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w1 w0 af]]]
  note x1 = convert_wf_exp_eq[OF x0 A2 u]
  note x2 = convert_wf_exp_eq[OF eq0 A2 t]
  note x3 = convert_wf_exp_eq[OF wf_exp_eq_var_weaken[OF g1 ctx_lookup.here] A2
      wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF w1 w0 af]]]
  have xx: "wf_exp_eq ?g1 ?a2 (a_sub (a_var 0) (a_compose (q s) a_weaken)) (a_var 1)"
    using wf_exp_eq_trans[OF x1 wf_exp_eq_trans[OF x2 x3]] by (simp add: One_nat_def)
  from wf_eqrec_equation_substitution[OF a wx A2 u xx wf_eqrec_equation_parts(3)[OF af]]
  have qq: "wf_sub ?g1 ?h1 (q (q s))"
    and cast2: "wf_exp_eq ?g1 (a_typ i) (a_sub (eqrec_equation a) (q (q s))) ?eq"
    by (simp_all only: q_def)
  show "wf_sub ?g1 ?h1 (q (q s))" by (rule qq)
  show "wf_exp_eq ?g1 (a_typ i) (a_sub (eqrec_equation a) (q (q s))) ?eq" by (rule cast2)
  note E = wf_eqrec_equation[OF a]
  note E' = wf_eqrec_equation[OF af]
  note base = wf_exp_sub_universe[OF g1 qq E]
  note ctx = ctx_equiv.cons[OF ctx_equiv_refl[OF g1] base base E' wf_exp_eq_sym[OF cast2]]
  from ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format,
    OF wf_sub_lift[OF qq E] ctx]
  show "wf_sub (?eq # ?g1) (eqrec_equation a # ?h1) (q (q (q s)))" .
qed

lemma certified_eqrec_instance_environment:
  assumes E: "certified_environment g h s r" and a: "wf_exp h (a_typ i) a"
    and ev: "eval_exp a r d"
    and x: "certified_value i d g (a_sub a s) m x" and y: "certified_value i d g (a_sub a s) n y"
    and z: "certified_value j (d_eq d x y) g (a_eq (a_sub a s) m n) p z"
  shows "certified_environment g (eqrec_equation a # eqrec_endpoints a h)
    (a_extend (a_extend (a_extend s m) n) p) (eqrec_env r x y z)"
proof -
  note s = certified_environment_sub[OF E]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  let ?s1 = "a_extend s m"
  let ?s2 = "a_extend ?s1 n"
  let ?as = "a_sub a s"
  let ?g1 = "a # h"
  let ?a1 = "a_sub a a_weaken"
  note g1 = wf_ctx_extend[OF h a]
  note w = wf_sub_weaken[OF g1]
  note a1 = wf_exp_sub_universe[OF g1 w a]
  note as = wf_exp_sub_universe[OF g s a]
  from certified_value_properties(3)[OF x] certified_value_properties(3)[OF y]
  have n: "wf_exp g ?as m" "wf_exp g ?as n" unfolding represents_def by blast+
  note X = certified_environment_extend[OF E a ev x]
  note s1 = certified_environment_sub[OF X]
  note raw = wf_exp_sub_universe[OF g s1 a1]
  note te = wf_exp_eq_weaken_extend[OF s a n(1) a]
  note Y = certified_value_convert[OF y raw wf_exp_eq_sym[OF te]]
  have va: "eval_exp ?a1 (extend_env r x) d" using ev by (simp add: eval_constructor_simps)
  note Yenv = certified_environment_extend[OF X a1 va Y]
  note s2 = certified_environment_sub[OF Yenv]
  note wf = wf_eqrec_equation[OF a]
  note dst = wf_exp_sub_universe[OF g s2 wf]
  note eqs = wf_eqrec_equation_substitution(2)[OF a s1 as te wf_exp_eq_var_0_sub[OF s a n(1)] n(2)]
  have ep: "eval_exp (eqrec_equation a) (extend_env (extend_env r x) y) (d_eq d x y)"
    using ev by (simp add: eval_constructor_simps)
  show ?thesis
    by (rule certified_environment_extend[OF Yenv wf ep certified_value_convert[OF z dst wf_exp_eq_sym[OF eqs]]])
qed

lemma wf_sub_eq_eqrec_instance_compose:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
    and m: "wf_exp h a m" and n: "wf_exp h a n" and p: "wf_exp h (a_eq a m n) p"
  shows "wf_sub_eq g (eqrec_equation a # eqrec_endpoints a h)
    (a_compose (a_extend (a_extend (a_extend a_id m) n) p) s)
    (a_extend (a_extend (a_extend s (a_sub m s)) (a_sub n s)) (a_sub p s))"
proof -
  note h = wf_exp_context[OF a]
  note ah = wf_ctx_extend[OF h a]
  note aw = wf_exp_sub_universe[OF ah wf_sub_weaken[OF ah] a]
  let ?a = "a_sub a a_id"
  have g: "wf_ctx g" using wf_sub_contexts[OF s] by blast
  note idh = wf_sub_id[OF h]
  note mt = convert_wf_exp[OF m wf_exp_sub_universe[OF h idh a] wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a]]]
  note ms = wf_sub_extend[OF idh a mt]
  note eqT = wf_exp_eq_trans[OF wf_exp_eq_weaken_extend[OF idh a mt a] wf_exp_eq_sub_id[OF a]]
  note eqX = convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF idh a mt] a wf_exp_eq_sub_id[OF a]]
  note neq = wf_eqrec_equation_substitution[OF a ms a eqT eqX n]
  note nt = convert_wf_exp[OF n wf_exp_sub_universe[OF h ms aw] wf_exp_eq_sym[OF eqT]]
  note wfE = wf_eqrec_equation[OF a]
  note pt = convert_wf_exp[OF p wf_exp_sub_universe[OF h neq(1) wfE] wf_exp_eq_sym[OF neq(2)]]
  note e1 = wf_sub_eq_extend_compose[OF idh a mt s]
  note e2 = wf_sub_eq_extend_compose[OF ms aw nt s]
  note e3 = wf_sub_eq_extend_compose[OF neq(1) wfE pt s]
  note ms0 = wf_exp_sub[OF s m]
  note ns0 = wf_exp_sub[OF s nt]
  note ps0 = wf_exp_sub[OF s pt]
  note castm = wf_exp_eq_sub_universe[OF wf_sub_compose[OF s idh] wf_sub_eq_id_compose_right[OF s] wf_exp_eq_refl[OF a]]
  note wt = wf_exp_sub_universe[OF g wf_sub_compose[OF s idh] a]
  note tm = convert_wf_exp[OF ms0 wt wf_exp_eq_sym[OF castm]]
  note mark = wf_sub_eq_extend_cong[OF wf_sub_eq_id_compose_right[OF s] a wf_exp_eq_refl[OF tm]]
  note e1' = wf_sub_eq_trans[OF e1 mark]
  note n0 = convert_wf_exp[OF ns0 wf_exp_sub_universe[OF g wf_sub_compose[OF s ms] aw]
    wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF s ms aw]]]
  note e2' = wf_sub_eq_trans[OF e2 wf_sub_eq_extend_cong[OF e1' aw wf_exp_eq_refl[OF n0]]]
  note p0 = convert_wf_exp[OF ps0 wf_exp_sub_universe[OF g wf_sub_compose[OF s neq(1)] wfE]
    wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF s neq(1) wfE]]]
  from e3 wf_sub_eq_extend_cong[OF e2' wfE wf_exp_eq_refl[OF p0]]
  show ?thesis by (rule wf_sub_eq_trans)
qed

lemma wf_eqrec_instance_lift:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
    and m: "wf_exp g (a_sub a s) m" and n: "wf_exp g (a_sub a s) n" and p: "wf_exp g (a_eq (a_sub a s) m n) p"
  shows "wf_sub_eq g (eqrec_equation a # eqrec_endpoints a h)
    (a_compose (q (q (q s))) (a_extend (a_extend (a_extend a_id m) n) p))
    (a_extend (a_extend (a_extend s m) n) p)"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  let ?a = "a_sub a s"
  let ?a1 = "a_sub a a_weaken"
  let ?ec = "eqrec_equation a"
  let ?ec' = "eqrec_equation ?a"
  let ?t = "a_extend a_id m"
  let ?u = "a_extend ?t n"
  note a' = wf_exp_sub_universe[OF g s a]
  note h' = wf_ctx_extend[OF h a]
  note ah = wf_exp_sub_universe[OF h' wf_sub_weaken[OF h'] a]
  note wfE = wf_eqrec_equation[OF a]
  note t = wf_sub_instantiate[OF a' m]
  note id = wf_sub_id[OF g]
  note m' = convert_wf_exp[OF m wf_exp_sub_universe[OF g id a'] wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a']]]
  note at = wf_exp_sub_universe[OF wf_ctx_extend[OF g a'] wf_sub_weaken[OF wf_ctx_extend[OF g a']] a']
  note e0 = wf_exp_eq_trans[OF wf_exp_eq_weaken_extend[OF id a' m' a'] wf_exp_eq_sub_id[OF a']]
  note e1 = convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF id a' m'] a' wf_exp_eq_sub_id[OF a']]
  note eqI = wf_eqrec_equation_substitution[OF a' t a' e0 e1 n]
  note u = eqI(1)
  note Q = wf_eqrec_lifts(1,2,3,4,5)[OF s a]
  note dst = wf_exp_sub_universe[OF g t wf_exp_sub_universe[OF wf_ctx_extend[OF g a'] Q(1) ah]]
  note R = wf_exp_eq_sub_universe[OF t wf_sub_eq_refl[OF t] Q(5)]
  note nn = convert_wf_exp[OF n dst wf_exp_eq_sym[OF wf_exp_eq_trans[OF R e0]]]
  note a2 = wf_eqrec_equation[OF a']
  note g2 = wf_exp_context[OF a2]
  note R2 = wf_exp_eq_sub_universe[OF u wf_sub_eq_refl[OF u] Q(4)]
  note dst2 = wf_exp_sub_universe[OF g u wf_exp_sub_universe[OF g2 Q(2) wfE]]
  note pp = convert_wf_exp[OF p dst2 wf_exp_eq_sym[OF wf_exp_eq_trans[OF R2 eqI(2)]]]
  note outer = wf_sub_eq_lift_extend[OF Q(2) u wfE pp]
  note inner = wf_sub_eq_lift_instantiate_twice[OF s a ah m nn]
  note left = wf_exp_sub_universe[OF g wf_sub_compose[OF u Q(2)] wfE]
  note c = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF u Q(2) wfE]]
  note congr = wf_sub_eq_extend_cong[OF inner wfE wf_exp_eq_refl[OF convert_wf_exp[OF pp left c]]]
  from wf_sub_eq_trans[OF outer congr]
  show ?thesis .
qed

lemma wf_exp_eq_eqrec_result_instance:
  assumes s: "wf_sub g h s" and w: "wf_exp h (a_typ i) a"
    "wf_exp h a m" "wf_exp h a n" "wf_exp h (a_eq a m n) p"
    and b: "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
  shows "wf_exp_eq g (a_typ j)
    (a_sub (a_sub b (q (q (q s)))) (a_extend (a_extend (a_extend a_id (a_sub m s)) (a_sub n s)) (a_sub p s)))
    (a_sub (a_sub b (a_extend (a_extend (a_extend a_id m) n) p)) s)"
    and "wf_exp_eq g (a_typ j)
    (a_sub b (a_extend (a_extend (a_extend s (a_sub m s)) (a_sub n s)) (a_sub p s)))
    (a_sub (a_sub b (a_extend (a_extend (a_extend a_id m) n) p)) s)"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note u = wf_eqrec_result_substitution[OF w]
  note r = wf_sub_eq_eqrec_instance_compose[OF s w]
  note i = wf_sub_compose[OF s u]
  note same = wf_exp_eq_compose_universe[OF s u b]
  note result = wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF i r wf_exp_eq_refl[OF b]]] same]
  show "wf_exp_eq g (a_typ j)
    (a_sub b (a_extend (a_extend (a_extend s (a_sub m s)) (a_sub n s)) (a_sub p s)))
    (a_sub (a_sub b (a_extend (a_extend (a_extend a_id m) n) p)) s)" by (rule result)
  note a' = wf_exp_sub_universe[OF g s w(1)]
  note m' = wf_exp_sub[OF s w(2)]
  note n' = wf_exp_sub[OF s w(3)]
  note p' = convert_wf_exp[OF wf_exp_sub[OF s w(4)] wf_eq[OF a' m' n'] wf_exp_eq_eq_sub[OF s w(1,2,3)]]
  note u' = wf_eqrec_result_substitution[OF a' m' n' p']
  note q = wf_eqrec_lifts(3)[OF s w(1)]
  note e = wf_eqrec_instance_lift[OF s w(1) m' n' p']
  from wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF u' q b]]
      wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF wf_sub_compose[OF u' q] e wf_exp_eq_refl[OF b]] result]]
  show "wf_exp_eq g (a_typ j)
    (a_sub (a_sub b (q (q (q s)))) (a_extend (a_extend (a_extend a_id (a_sub m s)) (a_sub n s)) (a_sub p s)))
    (a_sub (a_sub b (a_extend (a_extend (a_extend a_id m) n) p)) s)" .
qed

abbreviation eqrec_branch_sub where
  "eqrec_branch_sub a \<equiv> a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0))"

lemma wf_sub_eq_eqrec_branch_lift:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
  shows "wf_sub_eq (a_sub a s # g) (eqrec_equation a # eqrec_endpoints a h)
    (a_compose (eqrec_branch_sub a) (q s)) (a_compose (q (q (q s))) (eqrec_branch_sub (a_sub a s)))"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
  let ?a = "a_sub a s"
  let ?a1 = "a_sub ?a a_weaken"
  let ?b1 = "a_sub a a_weaken"
  let ?g = "?a # g"
  let ?h = "a # h"
  let ?p = "a_refl ?a1 (a_var 0)"
  let ?P = "a_refl ?b1 (a_var 0)"
  let ?T = "a_eq ?a1 (a_var 0) (a_var 0)"
  let ?U = "a_extend (q s) (a_var 0)"
  let ?t = "a_extend a_id (a_var 0)"
  let ?E = "eqrec_equation a"
  note A = wf_exp_sub_universe[OF g s a]
  note G = wf_ctx_extend[OF g A]
  note H = wf_ctx_extend[OF h a]
  note I = wf_sub_id[OF G]
  note J = wf_sub_id[OF H]
  note a1 = wf_exp_sub_universe[OF G wf_sub_weaken[OF G] A]
  note b1 = wf_exp_sub_universe[OF H wf_sub_weaken[OF H] a]
  note x = wf_vlookup[OF G ctx_lookup.here]
  note y = wf_vlookup[OF H ctx_lookup.here]
  note Q = wf_eqrec_lifts(1,2,3,4,5)[OF s a]
  note xv0 = wf_exp_eq_variable_lift[OF s a]
  note xv = convert_wf_exp_eq[OF xv0 a1 wf_exp_eq_compose_universe[OF wf_sub_weaken[OF G] s a]]
  note wfE = wf_eqrec_equation[OF a]
  note wfT = wf_eq[OF a1 x x]
  note P = wf_refl[OF a1 x]
  note vt = wf_sub_instantiate[OF a1 x]
  note vt' = wf_sub_instantiate[OF b1 y]
  note U = wf_eqrec_equation_substitution[OF a Q(1) a1 Q(5) xv x]
  note ut = U(1)
  note et = wf_eqrec_equation_substitution[OF A I a1 wf_exp_eq_sub_id[OF a1] wf_exp_eq_sub_id[OF x] x]
  note eh = wf_eqrec_equation_substitution[OF a J b1 wf_exp_eq_sub_id[OF b1] wf_exp_eq_sub_id[OF y] y]
  note Qe = wf_exp_sub_universe[OF wf_exp_context[OF wf_eqrec_equation[OF A]] Q(2) wfE]
  note pt = wf_exp_sub_universe[OF G et(1) Qe]
  note ped = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF et(1) wf_sub_eq_refl[OF et(1)] Q(4)] et(2)]
  note p' = convert_wf_exp[OF P pt wf_exp_eq_sym[OF ped]]
  note r0 = wf_sub_eq_lift_extend[OF Q(2) et(1) wfE p']
  note vX = wf_exp_sub_universe[OF G I wf_exp_sub_universe[OF G Q(1) b1]]
  note vE = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF I wf_sub_eq_refl[OF I] Q(5)] wf_exp_eq_sub_id[OF a1]]
  note x' = convert_wf_exp[OF x vX wf_exp_eq_sym[OF vE]]
  note r1 = wf_sub_eq_lift_extend[OF Q(1) I b1 x']
  note tx = wf_exp_sub_universe[OF G wf_sub_compose[OF I Q(1)] b1]
  note vE' = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF I Q(1) b1]]
  note txv = convert_wf_exp[OF x' tx vE']
  note r2 = wf_sub_eq_extend_cong[OF wf_sub_eq_id_compose_left[OF Q(1)] b1 wf_exp_eq_refl[OF txv]]
  note re = wf_sub_eq_trans[OF r1 r2]
  note pp0 = convert_wf_exp[OF p' wf_exp_sub_universe[OF G wf_sub_compose[OF et(1) Q(2)] wfE]
    wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF et(1) Q(2) wfE]]]
  note right = wf_sub_eq_trans[OF r0 wf_sub_eq_extend_cong[OF re wfE wf_exp_eq_refl[OF pp0]]]
  note yi = convert_wf_exp[OF y wf_exp_sub_universe[OF H J b1] wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF b1]]]
  note pi = convert_wf_exp[OF wf_refl[OF b1 y] wf_exp_sub_universe[OF H eh(1) wfE] wf_exp_eq_sym[OF eh(2)]]
  note le0 = wf_sub_eq_extend_compose[OF eh(1) wfE pi Q(1)]
  note le1 = wf_sub_eq_extend_compose[OF J b1 yi Q(1)]
  note le2 = wf_sub_eq_extend_cong[OF wf_sub_eq_id_compose_right[OF Q(1)] b1
    convert_wf_exp_eq[OF xv wf_exp_sub_universe[OF G wf_sub_compose[OF Q(1) J] b1]
      wf_exp_eq_sym[OF wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF wf_sub_compose[OF Q(1) J]
        wf_sub_eq_id_compose_right[OF Q(1)] wf_exp_eq_refl[OF b1]] Q(5)]]]]
  note le = wf_sub_eq_trans[OF le1 le2]
  note type0 = wf_exp_sub_universe[OF G wf_sub_compose[OF Q(1) eh(1)] wfE]
  note conv0 = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF wf_sub_compose[OF Q(1) eh(1)] le wf_exp_eq_refl[OF wfE]] U(2)]
  note xa = wf_exp_eq_eq_cong[OF Q(5) convert_wf_exp_eq[OF xv wf_exp_sub_universe[OF G Q(1) b1] wf_exp_eq_sym[OF Q(5)]]
    convert_wf_exp_eq[OF xv wf_exp_sub_universe[OF G Q(1) b1] wf_exp_eq_sym[OF Q(5)]]]
  note xe = wf_exp_eq_eq_sub[OF Q(1) b1 y y]
  note pr0 = convert_wf_exp_eq[OF wf_exp_eq_refl_sub[OF Q(1) b1 y] wfT wf_exp_eq_trans[OF xe xa]]
  note pr1 = convert_wf_exp_eq[OF wf_exp_eq_refl_cong[OF Q(5)
    convert_wf_exp_eq[OF xv wf_exp_sub_universe[OF G Q(1) b1] wf_exp_eq_sym[OF Q(5)]]] wfT xa]
  note pr = convert_wf_exp_eq[OF wf_exp_eq_trans[OF pr0 pr1] type0 wf_exp_eq_sym[OF conv0]]
  note left = wf_sub_eq_trans[OF le0 wf_sub_eq_extend_cong[OF le wfE pr]]
  from wf_sub_eq_trans[OF left wf_sub_eq_sym[OF right]]
  show ?thesis .
qed

lemma wf_eqrec_branch_lift_type:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
    and b: "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
  shows "wf_exp_eq (a_sub a s # g) (a_typ j)
    (a_sub (a_sub b (eqrec_branch_sub a)) (q s))
    (a_sub (a_sub b (q (q (q s)))) (eqrec_branch_sub (a_sub a s)))"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note Q = wf_eqrec_lifts(1,3)[OF s a]
  note AH = wf_eqrec_branch_substitution[OF a]
  note AG = wf_eqrec_branch_substitution[OF wf_exp_sub_universe[OF g s a]]
  note left = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF Q(1) AH b]]
  note eq = wf_exp_eq_sub_universe[OF wf_sub_compose[OF Q(1) AH] wf_sub_eq_eqrec_branch_lift[OF s a] wf_exp_eq_refl[OF b]]
  from left eq wf_exp_eq_compose_universe[OF AG Q(2) b] show ?thesis by (meson wf_exp_eq_trans)
qed

lemma ctx_equiv_eqrec_domain:
  assumes wf: "wf_exp g (a_typ i) a" "wf_exp g (a_typ i) a'" and eq: "wf_exp_eq g (a_typ i) a' a"
  shows "ctx_equiv (a' # g) (a # g)"
    and "ctx_equiv (eqrec_endpoints a' g) (eqrec_endpoints a g)"
    and "ctx_equiv (eqrec_equation a' # eqrec_endpoints a' g) (eqrec_equation a # eqrec_endpoints a g)"
    and "wf_exp_eq (eqrec_endpoints a' g) (a_typ i) (eqrec_equation a') (eqrec_equation a)"
proof -
  note g = wf_exp_context[OF wf(1)]
  note old = wf_ctx_extend[OF g wf(1)]
  note new = wf_ctx_extend[OF g wf(2)]
  note case1 = ctx_equiv.cons[OF ctx_equiv_refl[OF g] wf(1,1,2) eq]
  show "ctx_equiv (a' # g) (a # g)" by (rule case1)
  note w = wf_sub_weaken[OF old]
  note w' = wf_sub_weaken[OF new]
  note s0 = wf_exp_sub_universe[OF old w wf(1)]
  note s1 = wf_exp_sub_universe[OF new w' wf(1)]
  note s2 = wf_exp_sub_universe[OF new w' wf(2)]
  note u = wf_exp_eq_sub_universe[OF w' wf_sub_eq_refl[OF w'] eq]
  note case2 = ctx_equiv.cons[OF case1 s0 s1 s2 u]
  show "ctx_equiv (eqrec_endpoints a' g) (eqrec_endpoints a g)" by (rule case2)
  note old2 = wf_ctx_extend[OF old s0]
  note new2 = wf_ctx_extend[OF new s2]
  note ww = wf_sub_compose[OF wf_sub_weaken[OF new2] w']
  note tt = wf_exp_eq_sub_universe[OF ww wf_sub_eq_refl[OF ww] eq]
  note dst = wf_exp_sub_universe[OF new2 ww wf(1)]
  note wp = wf_eqrec_equation_parts[OF wf(2)]
  note l = convert_wf_exp[OF wp(2) dst tt]
  note r = convert_wf_exp[OF wp(3) dst tt]
  have eqE: "wf_exp_eq (eqrec_endpoints a' g) (a_typ i) (eqrec_equation a') (eqrec_equation a)"
    by (rule wf_exp_eq_eq_cong[OF tt wf_exp_eq_refl[OF wp(2)] wf_exp_eq_refl[OF wp(3)]])
  show "ctx_equiv (eqrec_equation a' # eqrec_endpoints a' g) (eqrec_equation a # eqrec_endpoints a g)"
    by (rule ctx_equiv.cons[OF case2 wf_eqrec_equation[OF wf(1)] wf_eq[OF dst l r] wf_eqrec_equation[OF wf(2)] eqE])
  show "wf_exp_eq (eqrec_endpoints a' g) (a_typ i) (eqrec_equation a') (eqrec_equation a)" by (rule eqE)
qed

lemma wf_sub_eq_eqrec_instance_cong:
  assumes a: "wf_exp g (a_typ i) a" and m: "wf_exp g a m" and n: "wf_exp g a n"
    and p: "wf_exp g (a_eq a m n) p"
    and eq: "wf_exp_eq g a m m'" "wf_exp_eq g a n n'" "wf_exp_eq g (a_eq a m n) p p'"
  shows "wf_sub_eq g (eqrec_equation a # eqrec_endpoints a g)
    (a_extend (a_extend (a_extend a_id m) n) p) (a_extend (a_extend (a_extend a_id m') n') p')"
proof -
  note g = wf_exp_context[OF a]
  note id = wf_sub_id[OF g]
  note agh = wf_ctx_extend[OF g a]
  note a1 = wf_exp_sub_universe[OF agh wf_sub_weaken[OF agh] a]
  note aa = wf_exp_sub_universe[OF g id a]
  note ty = wf_exp_eq_sub_id[OF a]
  note m0 = convert_wf_exp[OF m aa wf_exp_eq_sym[OF ty]]
  note e = wf_sub_extend[OF id a m0]
  note e1 = wf_sub_eq_extend_cong[OF wf_sub_eq_refl[OF id] a convert_wf_exp_eq[OF eq(1) aa wf_exp_eq_sym[OF ty]]]
  note dst = wf_exp_sub_universe[OF g e a1]
  note ty1 = wf_exp_eq_trans[OF wf_exp_eq_weaken_extend[OF id a m0 a] ty]
  note e2 = wf_sub_eq_extend_cong[OF e1 a1 convert_wf_exp_eq[OF eq(2) dst wf_exp_eq_sym[OF ty1]]]
  note x = convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF id a m0] a ty]
  note u = wf_eqrec_equation_substitution[OF a e a ty1 x n]
  note q = wf_eqrec_equation[OF a]
  note ty2 = wf_exp_sub_universe[OF g u(1) q]
  show ?thesis
    by (rule wf_sub_eq_extend_cong[OF e2 q convert_wf_exp_eq[OF eq(3) ty2 wf_exp_eq_sym[OF u(2)]]])
qed

lemma wf_sub_eq_eqrec_branch_domain:
  assumes a: "wf_exp g (a_typ i) a" and a': "wf_exp g (a_typ i) a'"
    and eq: "wf_exp_eq g (a_typ i) a' a"
  shows "wf_sub_eq (a' # g) (eqrec_equation a # eqrec_endpoints a g) (eqrec_branch_sub a) (eqrec_branch_sub a')"
proof -
  note ctx = ctx_equiv_eqrec_domain(1)[OF a a' eq]
  note H = wf_ctx_extend[OF wf_exp_context[OF a'] a']
  note W = wf_sub_weaken[OF H]
  note t = wf_exp_sub_universe[OF H W a']
  note u = wf_exp_sub_universe[OF H W a]
  note tu = wf_exp_eq_sub_universe[OF W wf_sub_eq_refl[OF W] eq]
  note v = wf_vlookup[OF H ctx_lookup.here]
  note v' = convert_wf_exp[OF v u tu]
  note wf0 = wf_exp_context[OF a]
  note hh = wf_ctx_extend[OF wf0 a]
  note wf1 = wf_exp_sub_universe[OF hh wf_sub_weaken[OF hh] a]
  note id = wf_sub_id[OF H]
  note ib = wf_sub_subtyp[OF id hh ctx_equiv_contexts[OF ctx, THEN conjunct2, THEN conjunct2]]
  note v0 = convert_wf_exp_eq[OF wf_exp_eq_sub_id[OF v] u tu]
  note eq = wf_exp_eq_trans[OF wf_exp_eq_sub_id[OF u] wf_exp_eq_refl[OF u]]
  have cast: "wf_exp_eq (a' # g) (a_typ i) (a_sub (a_sub a a_weaken) a_id) (a_sub a a_weaken)"
    by (rule wf_exp_eq_sub_id[OF u])
  note inst = wf_eqrec_equation_substitution[OF a ib u cast v0 v']
  note pf0 = wf_exp_eq_refl_cong[OF wf_exp_eq_sym[OF tu] wf_exp_eq_refl[OF v']]
  note rt = wf_eq[OF u v' v']
  note pp = pf0
  note ty = wf_exp_sub_universe[OF H inst(1) wf_eqrec_equation[OF a]]
  show ?thesis
    by (rule wf_sub_eq_extend_cong[OF wf_sub_eq_refl[OF inst(1)] wf_eqrec_equation[OF a]
          convert_wf_exp_eq[OF pp ty wf_exp_eq_sym[OF inst(2)]]])
qed

lemma wf_eqrec_quote:
  assumes a: "wf_exp g (a_typ i) a" and m: "wf_exp g a m" and n: "wf_exp g a n"
    and b: "wf_exp (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b"
    and l: "wf_exp (a # g) (a_sub b (eqrec_branch_sub a)) l"
    and p: "wf_exp g (a_eq a m n) p"
    and a': "wf_exp g (a_typ i) a'" and m': "wf_exp g a m'" and n': "wf_exp g a n'"
    and b': "wf_exp (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b'"
    and l': "wf_exp (a # g) (a_sub b (eqrec_branch_sub a)) l'"
    and p': "wf_exp g (a_eq a m n) p'"
    and eq: "wf_exp_eq g (a_typ i) a a'" "wf_exp_eq g a m m'" "wf_exp_eq g a n n'"
      "wf_exp_eq (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b b'"
      "wf_exp_eq (a # g) (a_sub b (eqrec_branch_sub a)) l l'"
      "wf_exp_eq g (a_eq a m n) p p'"
  shows "wf_exp g (a_sub b (a_extend (a_extend (a_extend a_id m) n) p)) (a_eqrec a' b' l' m' n' p')"
    and "wf_exp_eq g (a_sub b (a_extend (a_extend (a_extend a_id m) n) p))
      (a_eqrec a b l m n p) (a_eqrec a' b' l' m' n' p')"
proof -
  let ?e = "a_extend (a_extend (a_extend a_id m) n) p"
  let ?e' = "a_extend (a_extend (a_extend a_id m') n') p'"
  note g = wf_exp_context[OF a]
  note ctx = ctx_equiv_eqrec_domain[OF a a' wf_exp_eq_sym[OF eq(1)]]
  note f = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note sub = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note H = wf_ctx_extend[OF g a']
  note M = convert_wf_exp[OF m' a' eq(1)]
  note N = convert_wf_exp[OF n' a' eq(1)]
  note p0 = convert_wf_exp[OF p' wf_eq[OF a m' n'] wf_exp_eq_eq_cong[OF wf_exp_eq_refl[OF a] eq(2,3)]]
  note P = convert_wf_exp[OF p0 wf_eq[OF a' M N] wf_exp_eq_eq_cong[OF eq(1) wf_exp_eq_refl[OF m'] wf_exp_eq_refl[OF n']]]
  note pp = wf_eqrec_result_substitution[OF a' M N P]
  note pp0 = wf_eqrec_result_substitution[OF a m' n' p0]
  note B = f[OF b' ctx(3)]
  note t = wf_eqrec_branch_substitution[OF a]
  note s = sub[OF t ctx(1)]
  note e = wf_sub_eq_eqrec_branch_domain[OF a a' wf_exp_eq_sym[OF eq(1)]]
  note tt = wf_exp_eq_sub_universe[OF s e eq(4)]
  note L = convert_wf_exp[OF f[OF l' ctx(1)] wf_eqrec_branch_type[OF a' B] tt]
  note out = wf_eqrec[OF a' M N B L P]
  note ret = wf_eqrec_result_type[OF a m n p b]
  note zz = wf_sub_eq_eqrec_instance_cong[OF a m n p eq(2,3,6)]
  note z0 = wf_eqrec_result_substitution[OF a m n p]
  note z1 = wf_exp_eq_sub_universe[OF z0 zz eq(4)]
  show "wf_exp g (a_sub b ?e) (a_eqrec a' b' l' m' n' p')"
    by (rule convert_wf_exp[OF out ret wf_exp_eq_sym[OF z1]])
  show "wf_exp_eq g (a_sub b ?e) (a_eqrec a b l m n p) (a_eqrec a' b' l' m' n' p')"
    by (rule wf_exp_eq_eqrec_cong[OF a m n eq])
qed

lemma wf_sub_eq_lift_cong:
  assumes s: "wf_sub h g s" and eq: "wf_sub_eq h g s t" and a: "wf_exp g (a_typ i) a"
  shows "wf_sub_eq (a_sub a s # h) (a # g) (q s) (q t)"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  let ?h = "a_sub a s # h"
  note hh = wf_ctx_extend[OF h wf_exp_sub_universe[OF h s a]]
  note wk = wf_sub_weaken[OF hh]
  note seq = wf_sub_eq_compose_cong[OF wf_sub_eq_refl[OF wk] eq]
  note x = wf_vlookup[OF hh ctx_lookup.here]
  note d = wf_exp_sub_universe[OF hh wf_sub_compose[OF wk s] a]
  note c = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF wk s a]]
  from wf_sub_eq_extend_cong[OF seq a convert_wf_exp_eq[OF wf_exp_eq_refl[OF x] d c]]
  show ?thesis by (simp only: q_def)
qed

lemma wf_sub_eq_lift_compose_related:
  assumes s: "wf_sub h g s" and t: "wf_sub k h t" and a: "wf_exp g (a_typ j) a"
    and b: "wf_exp h (a_typ j) b" and be: "wf_exp_eq h (a_typ j) b (a_sub a s)"
    and c: "wf_exp k (a_typ j) c" and ce: "wf_exp_eq k (a_typ j) c (a_sub b t)"
  shows "wf_sub_eq (c # k) (a # g) (a_compose (q s) (q t)) (q (a_compose s t))"
    and "wf_exp_eq k (a_typ j) c (a_sub a (a_compose s t))"
proof -
  from wf_sub_contexts[OF t] have h: "wf_ctx h" and k: "wf_ctx k" by blast+
  note bs = wf_exp_sub_universe[OF h s a]
  note cs = wf_exp_sub_universe[OF k t bs]
  note cast = wf_exp_eq_trans[OF ce wf_exp_eq_sub_universe[OF t wf_sub_eq_refl[OF t] be]]
  note ctx = ctx_equiv.cons[OF ctx_equiv_refl[OF k] cs cs c cast]
  from ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
    THEN conjunct2, THEN conjunct1, rule_format, OF wf_sub_eq_lift_compose[OF s t a] ctx]
  show "wf_sub_eq (c # k) (a # g) (a_compose (q s) (q t)) (q (a_compose s t))" .
  show "wf_exp_eq k (a_typ j) c (a_sub a (a_compose s t))"
    by (rule wf_exp_eq_trans[OF cast wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t s a]]])
qed

lemma wf_sub_eq_lift_cong_related:
  assumes s: "wf_sub h g s" and eq: "wf_sub_eq h g s t" and a: "wf_exp g (a_typ i) a"
    and b: "wf_exp h (a_typ i) b" and be: "wf_exp_eq h (a_typ i) b (a_sub a s)"
  shows "wf_sub_eq (b # h) (a # g) (q s) (q t)"
proof -
  from wf_sub_contexts[OF s] have h: "wf_ctx h" by blast
  note as = wf_exp_sub_universe[OF h s a]
  note ctx = ctx_equiv.cons[OF ctx_equiv_refl[OF h] as as b be]
  from ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
    THEN conjunct2, THEN conjunct1, rule_format, OF wf_sub_eq_lift_cong[OF s eq a] ctx]
  show ?thesis .
qed

lemma wf_eqrec_lifts_compose:
  assumes s: "wf_sub g h s" and t: "wf_sub k g t" and a: "wf_exp h (a_typ i) a"
  shows "wf_sub_eq (a_sub (a_sub a s) t # k) (a # h) (a_compose (q s) (q t)) (q (a_compose s t))"
    and "wf_sub_eq (eqrec_endpoints (a_sub (a_sub a s) t) k) (eqrec_endpoints a h)
      (a_compose (q (q s)) (q (q t))) (q (q (a_compose s t)))"
    and "wf_sub_eq (eqrec_equation (a_sub (a_sub a s) t) # eqrec_endpoints (a_sub (a_sub a s) t) k)
      (eqrec_equation a # eqrec_endpoints a h)
      (a_compose (q (q (q s))) (q (q (q t)))) (q (q (q (a_compose s t))))"
proof -
  from wf_sub_contexts[OF t] wf_sub_contexts[OF s] have h: "wf_ctx h" and g: "wf_ctx g" and k: "wf_ctx k" by blast+
  let ?b = "a_sub a s"
  let ?c = "a_sub ?b t"
  let ?b1 = "a_sub ?b a_weaken"
  let ?c1 = "a_sub ?c a_weaken"
  note b = wf_exp_sub_universe[OF g s a]
  note c = wf_exp_sub_universe[OF k t b]
  note as = wf_exp_sub_universe[OF wf_ctx_extend[OF h a] wf_sub_weaken[OF wf_ctx_extend[OF h a]] a]
  note bs = wf_exp_sub_universe[OF wf_ctx_extend[OF g b] wf_sub_weaken[OF wf_ctx_extend[OF g b]] b]
  note cs = wf_exp_sub_universe[OF wf_ctx_extend[OF k c] wf_sub_weaken[OF wf_ctx_extend[OF k c]] c]
  note Q = wf_eqrec_lifts[OF s a]
  note T = wf_eqrec_lifts[OF t b]
  note rule0 = wf_sub_eq_lift_compose[OF s t a]
  show "wf_sub_eq (?c # k) (a # h) (a_compose (q s) (q t)) (q (a_compose s t))" by (rule rule0)
  note rule1 = wf_sub_eq_lift_compose_related[OF Q(1) T(1) as bs wf_exp_eq_sym[OF Q(5)] cs wf_exp_eq_sym[OF T(5)]]
  note eq1 = wf_sub_eq_trans[OF rule1(1)
    wf_sub_eq_lift_cong_related[OF wf_sub_compose[OF T(1) Q(1)] rule0 as cs rule1(2)]]
  show "wf_sub_eq (eqrec_endpoints ?c k) (eqrec_endpoints a h)
    (a_compose (q (q s)) (q (q t))) (q (q (a_compose s t)))" by (rule eq1)
  note ea = wf_eqrec_equation[OF a]
  note eb = wf_eqrec_equation[OF b]
  note ec = wf_eqrec_equation[OF c]
  note rule2 = wf_sub_eq_lift_compose_related[OF Q(2) T(2) ea eb wf_exp_eq_sym[OF Q(4)] ec wf_exp_eq_sym[OF T(4)]]
  show "wf_sub_eq (eqrec_equation ?c # eqrec_endpoints ?c k) (eqrec_equation a # eqrec_endpoints a h)
    (a_compose (q (q (q s))) (q (q (q t)))) (q (q (q (a_compose s t))))"
    by (rule wf_sub_eq_trans[OF rule2(1) wf_sub_eq_lift_cong_related[OF wf_sub_compose[OF T(2) Q(2)] eq1 ea ec rule2(2)]])
qed

lemma certified_eqrec_lift_environment:
  assumes e: "certified_environment g h s r" and a: "wf_exp h (a_typ i) a"
    and ev: "eval_exp a r d" and b: "wf_exp g (a_typ i) b"
    and eq: "wf_exp_eq g (a_typ i) b (a_sub a s)"
    and BA: "certified_type i d g b" and BR: "type_represents i g b d"
  shows "certified_environment (b # g) (a # h) (q s) (extend_env r (d_neut d (d_var (length g))))"
    and "certified_environment (eqrec_equation b # eqrec_endpoints b g)
      (eqrec_equation a # eqrec_endpoints a h) (q (q (q s)))
      (eqrec_env r (d_neut d (d_var (length g))) (d_neut d (d_var (Suc (length g))))
        (d_neut (d_eq d (d_neut d (d_var (length g))) (d_neut d (d_var (Suc (length g))))) (d_var (Suc (Suc (length g))))))"
proof -
  let ?x = "d_neut d (d_var (length g))"
  let ?y = "d_neut d (d_var (Suc (length g)))"
  let ?eq = "d_eq d ?x ?y"
  let ?ctx = "eqrec_endpoints b g"
  note s = certified_environment_sub[OF e]
  note g = wf_exp_context[OF b]
  note as = wf_exp_sub_universe[OF g s a]
  note ctx = ctx_equiv_eqrec_domain[OF as b eq]
  note Q = wf_eqrec_lifts[OF s a]
  note f = ctx_equiv_preserves[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
    THEN conjunct1, rule_format]
  note e1 = certified_environment_lift_convert[OF e a ev b eq BA]
  show "certified_environment (b # g) (a # h) (q s) (extend_env r ?x)" by (rule e1)
  note ag = wf_ctx_extend[OF g b]
  note W = context_weakening.weakening_step[OF ag]
  note w = context_weakening_sub[OF W]
  note b1 = wf_exp_sub_universe[OF ag w b]
  note cast1 = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF w wf_sub_eq_refl[OF w] eq] wf_exp_eq_sym[OF f[OF Q(5) ctx(1)]]]
  have a1: "wf_exp (a # h) (a_typ i) (a_sub a a_weaken)"
    by (rule wf_exp_sub_universe[OF wf_ctx_extend[OF wf_exp_context[OF a] a]
      wf_sub_weaken[OF wf_ctx_extend[OF wf_exp_context[OF a] a]] a])
  have a1ev: "eval_exp (a_sub a a_weaken) (extend_env r ?x) d"
    using ev by (simp add: eval_constructor_simps)
  note e2 = certified_environment_lift_convert[OF e1 a1 a1ev b1 cast1 certified_type_weaken[OF W BA], simplified]
  note cc = wf_exp_context[OF wf_eqrec_equation[OF b]]
  note W2 = context_weakening.weakening_compose[OF W context_weakening.weakening_step[OF cc]]
  note ww = context_weakening_sub[OF W2]
  note D = certified_type_weaken[OF W2 BA]
  note b2 = wf_eqrec_equation_parts(1)[OF b]
  note bc = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF wf_sub_weaken[OF cc] w b]]
  have x1: "neutral_represents ?ctx (a_sub (a_sub b a_weaken) a_weaken) (a_var 1) (d_var (length g))"
    using neutral_represents_var[OF ctx_lookup.there[OF ctx_lookup.here] cc] by (simp add: One_nat_def)
  have y0: "neutral_represents ?ctx (a_sub (a_sub b a_weaken) a_weaken) (a_var 0) (d_var (Suc (length g)))"
    using neutral_represents_var[OF ctx_lookup.here cc] by simp
  note X = certified_neutral_value[OF D represents_convert[OF x1 b2 bc] neutral_agree_var]
  note Y = certified_neutral_value[OF D represents_convert[OF y0 b2 bc] neutral_agree_var]
  note dt = code_values_related[OF certified_type_valid[OF BA]]
  note x = certified_value_properties(4)[OF X]
  note y = certified_value_properties(4)[OF Y]
  note raw = valid_code_left[OF semantic_type.sem_eq[OF dt x y]]
  note e3 = certified_equation_intro[OF represents_type_weaken[OF BR W2] D X Y raw]
  note B = wf_eqrec_equation[OF b]
  note cast = wf_exp_eq_trans[OF ctx(4) wf_exp_eq_sym[OF f[OF Q(4) ctx(2)]]]
  have eqev: "eval_exp (eqrec_equation a) (extend_env (extend_env r ?x) ?y) ?eq"
    using ev by (simp add: eval_constructor_simps)
  from certified_environment_lift_convert[OF e2 wf_eqrec_equation[OF a] eqev B cast e3]
  show "certified_environment (eqrec_equation b # eqrec_endpoints b g)
    (eqrec_equation a # eqrec_endpoints a h) (q (q (q s)))
    (eqrec_env r ?x ?y (d_neut ?eq (d_var (Suc (Suc (length g))))))" by simp
qed

lemma certified_eqrec_lifts_weaken:
  assumes e: "certified_environment g h s r" and a: "wf_exp h (a_typ i) a"
    and ev: "eval_exp a r d" and w: "context_weakening g k t"
    and BA: "certified_type i d g (a_sub a s)" and BR: "type_represents i g (a_sub a s) d"
  shows "certified_environment (a_sub (a_sub a s) t # k) (a # h) (a_compose (q s) (q t))
    (extend_env r (d_neut d (d_var (length k))))"
    and "certified_environment (eqrec_equation (a_sub (a_sub a s) t) # eqrec_endpoints (a_sub (a_sub a s) t) k)
      (eqrec_equation a # eqrec_endpoints a h) (a_compose (q (q (q s))) (q (q (q t))))
      (eqrec_env r (d_neut d (d_var (length k))) (d_neut d (d_var (Suc (length k))))
        (d_neut (d_eq d (d_neut d (d_var (length k))) (d_neut d (d_var (Suc (length k))))) (d_var (Suc (Suc (length k))))))"
proof -
  note s = certified_environment_sub[OF e]
  note t = context_weakening_sub[OF w]
  from wf_sub_contexts[OF t] have g: "wf_ctx g" and k: "wf_ctx k" by blast+
  note b = wf_exp_sub_universe[OF g s a]
  note c = wf_exp_sub_universe[OF k t b]
  note eq = wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF t s a]]
  note E = certified_environment_weaken[OF e w]
  note cenv = certified_eqrec_lift_environment[OF E a ev c eq
      certified_type_weaken[OF w BA] represents_type_weaken[OF BR w]]
  note qs = wf_eqrec_lifts[OF s a]
  note qt = wf_eqrec_lifts[OF t b]
  note cast = wf_eqrec_lifts_compose[OF s t a]
  note e1 = certified_environment_convert[OF cenv(1) wf_sub_compose[OF qt(1) qs(1)] cast(1)]
  note e2 = certified_environment_convert[OF cenv(2) wf_sub_compose[OF qt(3) qs(3)] cast(3)]
  show "certified_environment (a_sub (a_sub a s) t # k) (a # h) (a_compose (q s) (q t))
      (extend_env r (d_neut d (d_var (length k))))" by (rule e1)
  show "certified_environment (eqrec_equation (a_sub (a_sub a s) t) # eqrec_endpoints (a_sub (a_sub a s) t) k)
      (eqrec_equation a # eqrec_endpoints a h) (a_compose (q (q (q s))) (q (q (q t))))
      (eqrec_env r (d_neut d (d_var (length k))) (d_neut d (d_var (Suc (length k))))
        (d_neut (d_eq d (d_neut d (d_var (length k))) (d_neut d (d_var (Suc (length k))))) (d_var (Suc (Suc (length k))))))"
    by (rule e2)
qed

lemma wf_eqrec_substitution_parts:
  assumes s: "wf_sub g h s" and a: "wf_exp h (a_typ i) a"
    and b: "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    and l: "wf_exp (a # h) (a_sub b (eqrec_branch_sub a)) l"
  shows "wf_exp g (a_typ i) (a_sub a s)"
    and "wf_exp (eqrec_equation (a_sub a s) # eqrec_endpoints (a_sub a s) g) (a_typ j) (a_sub b (q (q (q s))))"
    and "wf_exp (a_sub a s # g) (a_sub (a_sub b (q (q (q s)))) (eqrec_branch_sub (a_sub a s))) (a_sub l (q s))"
proof -
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  note A = wf_exp_sub_universe[OF g s a]
  note Q = wf_eqrec_lifts[OF s a]
  note B = wf_exp_sub_universe[OF wf_eqrec_context[OF A] Q(3) b]
  show "wf_exp g (a_typ i) (a_sub a s)" by (rule A)
  show "wf_exp (eqrec_equation (a_sub a s) # eqrec_endpoints (a_sub a s) g) (a_typ j) (a_sub b (q (q (q s))))"
    by (rule B)
  show "wf_exp (a_sub a s # g) (a_sub (a_sub b (q (q (q s)))) (eqrec_branch_sub (a_sub a s))) (a_sub l (q s))"
    by (rule convert_wf_exp[OF wf_exp_sub[OF Q(1) l] wf_eqrec_branch_type[OF A B] wf_eqrec_branch_lift_type[OF s a b]])
qed

lemma certified_eqrec_neutral:
  assumes w: "wf_exp h (a_typ i) a" "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    "wf_exp (a # h) (a_sub b (eqrec_branch_sub a)) l"
    and B: "evaluates_with_certificate (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    and L: "evaluates_with_certificate (a # h) (a_sub b (eqrec_branch_sub a)) l"
    and E: "certified_environment g h s r" and da: "eval_exp a r d"
    and A: "certified_type i d g (a_sub a s)" "type_represents i g (a_sub a s) d"
    and M: "certified_value i d g (a_sub a s) m x" and N: "certified_value i d g (a_sub a s) n y"
    and P: "neutral_represents g (a_eq (a_sub a s) m n) p qv"
  shows "neutral_represents g
    (a_sub (a_sub b (q (q (q s)))) (a_extend (a_extend (a_extend a_id m) n) p))
    (a_eqrec (a_sub a s) (a_sub b (q (q (q s)))) (a_sub l (q s)) m n p)
    (d_eqrec r d b l x y qv)"
proof (unfold represents_def, rule conjI; (intro allI impI)?)
  note s = certified_environment_sub[OF E]
  note parts = wf_eqrec_substitution_parts[OF s w]
  from certified_value_properties(3)[OF M] certified_value_properties(3)[OF N] P
  have raw: "wf_exp g (a_sub a s) m" "wf_exp g (a_sub a s) n" "wf_exp g (a_eq (a_sub a s) m n) p"
    unfolding represents_def by blast+
  from wf_eqrec[OF parts(1) raw(1,2) parts(2,3) raw(3)]
  show "wf_exp g (a_sub (a_sub b (q (q (q s)))) (a_extend (a_extend (a_extend a_id m) n) p))
    (a_eqrec (a_sub a s) (a_sub b (q (q (q s)))) (a_sub l (q s)) m n p)" .
next
  fix k t nf
  assume t: "context_weakening g k t" and rd: "read_ne (length k) (d_eqrec r d b l x y qv) nf"
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q (q (q s)))"
  let ?l = "a_sub l (q s)"
  let ?aa = "a_sub ?a t"
  let ?bb = "a_sub ?b (q (q (q t)))"
  let ?ll = "a_sub ?l (q t)"
  let ?m = "a_sub m t"
  let ?n = "a_sub n t"
  let ?p = "a_sub p t"
  let ?x = "d_neut d (d_var (length k))"
  let ?y = "d_neut d (d_var (Suc (length k)))"
  let ?phi = "eqrec_equation ?aa # eqrec_endpoints ?aa k"
  let ?eq = "d_eq d ?x ?y"
  let ?u = "extend_env r ?x"
  from rd obtain an xn yn bn ln pn dB dL v where r:
    "nf = ne_eqrec an bn ln xn yn pn" "read_typ (length k) d an"
    "read_nf (length k) (d_dom d x) xn" "read_nf (length k) (d_dom d y) yn"
    "eval_exp b (eqrec_env r ?x ?y (d_neut ?eq (d_var (Suc (Suc (length k)))))) dB"
    "read_typ (length ?phi) dB bn"
    "eval_exp b (eqrec_env r ?x ?x (d_refl ?x)) dL"
    "eval_exp l ?u v" "read_nf (length (?aa # k)) (d_dom dL v) ln" "read_ne (length k) qv pn"
    by (auto simp: read_constructor_simps)
  note ss = certified_environment_sub[OF E]
  note tt = context_weakening_sub[OF t]
  from wf_sub_contexts[OF tt] have g: "wf_ctx g" and k: "wf_ctx k" by blast+
  note s0 = wf_eqrec_substitution_parts[OF ss w]
  note s1 = wf_eqrec_substitution_parts[OF tt s0]
  note a = s1(1)
  note b = s1(2)
  note A' = represents_type_weaken[OF A(2) t]
  from represents_readback[OF A' r(2)] have dn: "wf_exp k (a_typ i) (nf_to_exp an)" "wf_exp_eq k (a_typ i) ?aa (nf_to_exp an)"
    by blast+
  from certified_value_readback[OF certified_value_weaken[OF t M] r(3)]
  have mv: "wf_exp k ?aa (nf_to_exp xn)" "wf_exp_eq k ?aa ?m (nf_to_exp xn)" by blast+
  from certified_value_readback[OF certified_value_weaken[OF t N] r(4)]
  have nv: "wf_exp k ?aa (nf_to_exp yn)" "wf_exp_eq k ?aa ?n (nf_to_exp yn)" by blast+
  from certified_value_properties(3)[OF M] certified_value_properties(3)[OF N] P
  have pr: "wf_exp g ?a m" "wf_exp g ?a n" "wf_exp g (a_eq ?a m n) p"
    unfolding represents_def by blast+
  note mt = wf_exp_sub[OF tt pr(1)]
  note nt = wf_exp_sub[OF tt pr(2)]
  note eq = wf_exp_eq_eq_sub[OF tt s0(1) pr(1,2)]
  note wfE = wf_eq[OF a mt nt]
  note pt = convert_wf_exp[OF wf_exp_sub[OF tt pr(3)] wfE eq]
  from represents_readback[OF represents_convert[OF represents_weaken[OF P t] wfE eq] r(10)]
  have pq: "wf_exp k (a_eq ?aa ?m ?n) (ne_to_exp pn)" "wf_exp_eq k (a_eq ?aa ?m ?n) ?p (ne_to_exp pn)"
    by blast+
  note EL = certified_eqrec_lifts_weaken[OF E w(1) da t A]
  note Qs = wf_eqrec_lifts[OF ss w(1)]
  note Qt = wf_eqrec_lifts[OF tt s0(1)]
  from evaluation_of_declared_type[OF B EL(2)] obtain d0 where e0:
    "eval_exp b (eqrec_env r ?x ?y (d_neut ?eq (d_var (Suc (Suc (length k)))))) d0"
    and rt0: "certified_type j d0 ?phi (a_sub b (a_compose (q (q (q s))) (q (q (q t)))))"
    "type_represents j ?phi (a_sub b (a_compose (q (q (q s))) (q (q (q t))))) d0" .
  note bc = wf_exp_eq_compose_universe[OF Qt(3) Qs(3) w(2)]
  from represents_type_equal[OF rt0(2) b bc] eval_unique(1)[OF e0 r(5)]
  have rt: "type_represents j ?phi ?bb dB" by simp
  from represents_readback[OF rt r(6)]
  have rn: "wf_exp ?phi (a_typ j) (nf_to_exp bn)" "wf_exp_eq ?phi (a_typ j) ?bb (nf_to_exp bn)" by blast+
  from evaluates_with_certificateD[OF L EL(1)]
  obtain il d1 v1 where r1: "eval_exp (a_sub b (eqrec_branch_sub a)) ?u d1" "eval_exp l ?u v1"
    and CL: "certified_value il d1 (?aa # k) (a_sub (a_sub b (eqrec_branch_sub a)) (a_compose (q s) (q t)))
     (a_sub l (a_compose (q s) (q t))) v1" .
  note branch = wf_eqrec_branch_type[OF w(1,2)]
  note lt = wf_eqrec_branch_type[OF a b]
  note eL = wf_exp_eq_trans[OF wf_exp_eq_compose_universe[OF Qt(1) Qs(1) branch]
    wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF Qt(1) wf_sub_eq_refl[OF Qt(1)]
      wf_eqrec_branch_lift_type[OF ss w(1,2)]] wf_eqrec_branch_lift_type[OF tt s0(1,2)]]]
  note lq = convert_wf_exp_eq[OF wf_exp_eq_sub_compose[OF Qt(1) Qs(1) w(3)] lt eL]
  note CL = certified_value_equal_term[OF certified_value_convert[OF CL lt eL] s1(3) lq]
  have evalB: "eval_sub (eqrec_branch_sub a) ?u (eqrec_env r ?x ?x (d_refl ?x))"
    by (simp add: eval_constructor_simps)
  from certified_value_readback[OF CL] eval_unique(1)[OF r1(1) eval_exp_sub[OF evalB r(7)]]
    eval_unique(1)[OF r1(2) r(8)] r(9)
  have lp: "wf_exp (?aa # k) (a_sub ?bb (eqrec_branch_sub ?aa)) (nf_to_exp ln)"
    "wf_exp_eq (?aa # k) (a_sub ?bb (eqrec_branch_sub ?aa)) ?ll (nf_to_exp ln)" by simp_all
  note nr = wf_eqrec_quote[OF a mt nt b s1(3) pt dn(1) mv(1) nv(1) rn(1) lp(1) pq(1)
      dn(2) mv(2) nv(2) rn(2) lp(2) pq(2)]
  let ?dst = "a_sub (a_sub ?b (a_extend (a_extend (a_extend a_id m) n) p)) t"
  note wf_dst = wf_exp_sub_universe[OF k tt wf_eqrec_result_type[OF s0(1) pr s0(2)]]
  note ft = wf_exp_eq_eqrec_result_instance[OF tt s0(1) pr s0(2)]
  note eqsub = convert_wf_exp_eq[OF wf_exp_eq_eqrec_sub[OF tt s0(1) pr(1,2) s0(2,3) pr(3)] wf_dst ft(2)]
  from convert_wf_exp[OF nr(1) wf_dst ft(1)]
    wf_exp_eq_trans[OF eqsub convert_wf_exp_eq[OF nr(2) wf_dst ft(1)]] r(1)
  show "wf_exp k ?dst (ne_to_exp nf) \<and>
    wf_exp_eq k ?dst (a_sub (a_eqrec ?a ?b ?l m n p) t) (ne_to_exp nf)" by simp
qed

lemma evaluable_eqrec_neutral:
  assumes a: "eval_exp a r d" and R: "type_relation i d d R" and rr: "related_env h r r"
    and B: "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    and L: "wf_exp (a # h) (a_sub b (eqrec_branch_sub a)) l"
    and xy: "R x x" "R y y" and p: "neutral_agree p p"
  shows "neutral_agree (d_eqrec r d b l x y p) (d_eqrec r d b l x y p)"
  unfolding neutral_agree_def
proof
  fix k
  let ?x = "d_neut d (d_var k)"
  let ?y = "d_neut d (d_var (Suc k))"
  let ?p = "d_neut (d_eq d ?x ?y) (d_var (Suc (Suc k)))"
  note rb = universe_readback[OF R]
  have xx: "R ?x ?x" by (rule readback_reflect[OF rb neutral_agree_var])
  have yy: "R ?y ?y" by (rule readback_reflect[OF rb neutral_agree_var])
  have pp: "equality_value R ?x ?y ?p ?p" by (rule equality_value.eq_neutral[OF neutral_agree_var])
  note ctx = related_eqrec_env[OF rr a a R xx yy pp]
  let ?rs = "eqrec_env r ?x ?y ?p"
  note sem = declarative_exp_semantics[OF B, unfolded semantic_expression_universe]
  from spec[OF spec[OF sem, of ?rs], of ?rs, THEN mp, OF ctx]
  obtain c c' S where c: "eval_exp b ?rs c" "eval_exp b ?rs c'" and res: "type_relation j c c' S" by blast
  from readback_domain[OF universe_readback[OF res]] obtain bn where bn: "read_typ (Suc (Suc (Suc k))) c bn"
    unfolding type_agree_def by blast
  note mem = equality_value.eq_reflexive[where R=R, OF xx xx xx]
  let ?r' = "eqrec_env r ?x ?x (d_refl ?x)"
  note ctx' = related_eqrec_env[OF rr a a R xx xx mem]
  from spec[OF spec[OF sem, of ?r'], of ?r', THEN mp, OF ctx']
  obtain f f' T where f: "eval_exp b ?r' f" "eval_exp b ?r' f'" and TT: "type_relation j f f' T" by blast
  from eval_unique(1)[OF f] TT have tf: "type_relation j f f T" by simp
  let ?r = "extend_env r ?x"
  have ev: "eval_sub (eqrec_branch_sub a) ?r ?r'"
    by (simp add: eval_constructor_simps)
  note ctx0 = related_env.related_extend[OF rr a a R xx]
  from semantic_related_values[OF declarative_exp_semantics[OF L] ctx0 eval_exp_sub[OF ev f(1)] tf]
  obtain u u' where u: "eval_exp l ?r u" "eval_exp l ?r u'" and uu: "T u u'" .
  from eval_unique(1)[OF u] uu have uv: "T u u" by simp
  from readback_value[OF universe_readback[OF tf] uv] obtain ln where ln: "read_nf (Suc k) (d_dom f u) ln"
    unfolding value_agree_def by blast
  from readback_domain[OF rb] obtain an where an: "read_typ k d an" unfolding type_agree_def by blast
  from readback_value[OF rb xy(1)] obtain xn where xn: "read_nf k (d_dom d x) xn" unfolding value_agree_def by blast
  from readback_value[OF rb xy(2)] obtain yn where yn: "read_nf k (d_dom d y) yn" unfolding value_agree_def by blast
  from p obtain pn where pn: "read_ne k p pn" unfolding neutral_agree_def by blast
  from read_ne_eqrec[OF an xn yn c(1) bn f(1) u(1) ln pn]
  show "\<exists>n. read_ne k (d_eqrec r d b l x y p) n \<and> read_ne k (d_eqrec r d b l x y p) n" by blast
qed

lemma wf_eqrec_beta_substitution:
  assumes a: "wf_exp g (a_typ i) a" and x: "wf_exp g a x"
  shows "wf_sub_eq g (eqrec_equation a # eqrec_endpoints a g)
    (a_compose (eqrec_branch_sub a) (a_extend a_id x))
    (a_extend (a_extend (a_extend a_id x) x) (a_refl a x))"
proof -
  note g = wf_exp_context[OF a]
  note ah = wf_ctx_extend[OF g a]
  note w = wf_sub_weaken[OF ah]
  note a1 = wf_exp_sub_universe[OF ah w a]
  note e = wf_sub_instantiate[OF a x]
  note id = wf_sub_id[OF g]
  note aid = wf_exp_sub_universe[OF g id a]
  note x' = convert_wf_exp[OF x aid wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a]]]
  note ax = wf_exp_sub_universe[OF g e a1]
  note cast = wf_exp_eq_trans[OF wf_exp_eq_weaken_extend[OF id a x' a] wf_exp_eq_sub_id[OF a]]
  note var = convert_wf_exp_eq[OF wf_exp_eq_var_0_sub[OF id a x'] a wf_exp_eq_sub_id[OF a]]
  note es = wf_eqrec_equation_substitution[OF a e a cast var x]
  note y = wf_vlookup[OF ah ctx_lookup.here]
  note id1 = wf_sub_id[OF ah]
  note y' = convert_wf_exp[OF y wf_exp_sub_universe[OF ah id1 a1] wf_exp_eq_sym[OF wf_exp_eq_sub_id[OF a1]]]
  note ys = wf_eqrec_equation_substitution[OF a id1 a1 wf_exp_eq_sub_id[OF a1] wf_exp_eq_sub_id[OF y] y]
  note bs = ys(1)
  note raw = wf_eqrec_equation[OF a]
  note refl_y = convert_wf_exp[OF wf_refl[OF a1 y] wf_exp_sub_universe[OF ah bs raw] wf_exp_eq_sym[OF ys(2)]]
  note es1 = wf_sub_eq_extend_compose[OF bs raw refl_y e]
  note es2 = wf_sub_eq_extend_compose[OF id1 a1 y' e]
  note e1 = wf_sub_compose[OF e id1]
  note ty0 = wf_exp_eq_sub_universe[OF e1 wf_sub_eq_id_compose_right[OF e] wf_exp_eq_refl[OF a1]]
  note es3 = wf_sub_eq_extend_cong[OF wf_sub_eq_id_compose_right[OF e] a1
    convert_wf_exp_eq[OF var wf_exp_sub_universe[OF g e1 a1] wf_exp_eq_sym[OF wf_exp_eq_trans[OF ty0 cast]]]]
  note eqs = wf_sub_eq_trans[OF es2 es3]
  note ss = wf_sub_compose[OF e bs]
  note p = wf_exp_sub_universe[OF g ss raw]
  note p0 = wf_exp_eq_trans[OF wf_exp_eq_sub_universe[OF ss eqs wf_exp_eq_refl[OF raw]] es(2)]
  note sub = wf_exp_eq_eq_sub[OF e a1 y y]
  note cong = wf_exp_eq_eq_cong[OF cast convert_wf_exp_eq[OF var ax wf_exp_eq_sym[OF cast]]
    convert_wf_exp_eq[OF var ax wf_exp_eq_sym[OF cast]]]
  note refl0 = convert_wf_exp_eq[OF wf_exp_eq_refl_sub[OF e a1 y] wf_eq[OF a x x] wf_exp_eq_trans[OF sub cong]]
  note cong0 = wf_exp_eq_refl_cong[OF cast convert_wf_exp_eq[OF var ax wf_exp_eq_sym[OF cast]]]
  note refl1 = convert_wf_exp_eq[OF cong0 wf_eq[OF a x x] cong]
  note E = convert_wf_exp_eq[OF wf_exp_eq_trans[OF refl0 refl1] p wf_exp_eq_sym[OF p0]]
  show ?thesis by (rule wf_sub_eq_trans[OF es1 wf_sub_eq_extend_cong[OF eqs raw E]])
qed

lemma wf_exp_eq_eqrec_beta_type:
  assumes a: "wf_exp g (a_typ i) a" and x: "wf_exp g a x"
    and b: "wf_exp (eqrec_equation a # eqrec_endpoints a g) (a_typ j) b"
  shows "wf_exp_eq g (a_typ j)
    (a_sub (a_sub b (eqrec_branch_sub a)) (a_extend a_id x))
    (a_sub b (a_extend (a_extend (a_extend a_id x) x) (a_refl a x)))"
proof -
  note B = wf_eqrec_branch_substitution[OF a]
  note E = wf_sub_instantiate[OF a x]
  note A = wf_sub_compose[OF E B]
  show ?thesis by (rule wf_exp_eq_trans[OF wf_exp_eq_sym[OF wf_exp_eq_compose_universe[OF E B b]]
    wf_exp_eq_sub_universe[OF A wf_eqrec_beta_substitution[OF a x] wf_exp_eq_refl[OF b]]])
qed

lemma certified_reflexivity_witness:
  assumes A: "type_represents i g a d" "certified_type i d g a"
    and m: "certified_value i d g a m x" and n: "certified_value i d g a n y"
    and p: "certified_value j (d_eq d x y) g (a_eq a m n) p (d_refl u)"
  obtains t where "certified_value i d g a t u"
    "wf_exp_eq g a m t" "wf_exp_eq g a n t" "wf_exp_eq g (a_eq a m n) p (a_refl a t)"
    "code_values i d x u" "code_values i d y u"
proof -
  note valid = certified_value_properties(2)[OF p]
  from p obtain p' where ep: "wf_exp_eq g (a_eq a m n) p p'"
    and pc: "equality_certificate code_certificates j d x y g (a_eq a m n) p' (d_refl u)"
    unfolding code_certificates_equation[OF valid] certificate_components_def by auto
  from pc obtain a' l r t where D: "equation_certificate code_certificates j d x y g (a_eq a m n) a' l r"
    and U: "certified_value j d g a' t u"
    and up: "wf_exp_eq g (a_eq a m n) p' (a_refl a' t)"
    unfolding equality_certificate_def by auto
  note q = code_values_related[OF certified_type_valid[OF A(2)]]
  note V = certified_value_retype[OF U A(2) q]
  note rule = represents_def
  from certified_value_properties(3)[OF m] certified_value_properties(3)[OF n]
    certified_value_properties(3)[OF U] certified_value_properties(3)[OF V] A(1)
  have wf: "wf_exp g a m" "wf_exp g a n" "wf_exp g a' t" "wf_exp g a t" "wf_exp g (a_typ i) a"
    unfolding rule by blast+
  from certified_value_properties(4)[OF p, unfolded equation_code_values[OF valid]]
    related_code_values[OF q valid_eq_code_domain[OF valid]]
  have mem: "equality_value (code_values i d) x y (d_refl u) (d_refl u)" by simp
  from mem have raw: "code_values i d x u" "code_values i d y u" by (auto elim: equality_value.cases)+
  note repr = certified_value_properties(3)
  note eqm = value_representations_equal[OF repr[OF m] repr[OF V] readback_value[OF universe_readback[OF q] raw(1)]]
  note eqn = value_representations_equal[OF repr[OF n] repr[OF V] readback_value[OF universe_readback[OF q] raw(2)]]
  from certified_type_representation[OF certified_value_properties(1)[OF U]]
  obtain k where Ar: "type_represents k g a' d" .
  note aeq = type_representations_equal[OF A(1) Ar readback_domain[OF universe_readback[OF q]]]
  note type_eq = wf_exp_eq_eq_cong[OF aeq eqm eqn]
  note refl = wf_exp_eq_refl_cong[OF wf_exp_eq_sym[OF aeq] wf_exp_eq_refl[OF wf(3)]]
  note g = wf_exp_context[OF wf(1)]
  note dst = wf_eq[OF wf_exp_cumulative[OF g wf(5) max.cobounded1] wf(1,2)]
  note E = wf_exp_eq_trans[OF ep wf_exp_eq_trans[OF up convert_wf_exp_eq[OF refl dst wf_exp_eq_sym[OF type_eq]]]]
  show thesis by (rule that[OF V eqm eqn E raw])
qed

lemma certified_eqrec_reflexive_result:
  assumes w: "wf_exp h (a_typ i) a"
    "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    "wf_exp (a # h) (a_sub b (eqrec_branch_sub a)) l"
    and L: "evaluates_with_certificate (a # h) (a_sub b (eqrec_branch_sub a)) l"
    and E: "certified_environment g h s r" and da: "eval_exp a r d"
    and A: "type_represents i g (a_sub a s) d" "certified_type i d g (a_sub a s)"
    and M: "certified_value i d g (a_sub a s) m x" and N: "certified_value i d g (a_sub a s) n y"
    and P: "certified_value ip (d_eq d x y) g (a_eq (a_sub a s) m n) p (d_refl v)"
    and code: "eval_exp b (eqrec_env r x y (d_refl v)) c" "valid_type_code j c"
  shows "\<exists>u. eval_eqrec d b l x y (d_refl v) r u \<and> certified_value j c g
    (a_sub (a_sub b (q (q (q s)))) (a_extend (a_extend (a_extend a_id m) n) p))
    (a_eqrec (a_sub a s) (a_sub b (q (q (q s)))) (a_sub l (q s)) m n p) u"
proof -
  note s = certified_environment_sub[OF E]
  from wf_sub_contexts[OF s] have g: "wf_ctx g" by blast
  let ?a = "a_sub a s"
  let ?b = "a_sub b (q (q (q s)))"
  let ?l = "a_sub l (q s)"
  let ?bp = "a_sub b (eqrec_branch_sub a)"
  let ?T = "a_sub ?b (a_extend (a_extend (a_extend a_id m) n) p)"
  let ?R = "a_eqrec ?a ?b ?l m n p"
  note forms = wf_eqrec_substitution_parts[OF s w]
  from certified_reflexivity_witness[OF A M N P] obtain t where t:
    "certified_value i d g ?a t v" "wf_exp_eq g ?a m t" "wf_exp_eq g ?a n t"
    "wf_exp_eq g (a_eq ?a m n) p (a_refl ?a t)" "code_values i d x v" "code_values i d y v" .
  from certified_value_properties(3)[OF M] certified_value_properties(3)[OF N]
    certified_value_properties(3)[OF P] certified_value_properties(3)[OF t(1)]
  have wf: "wf_exp g ?a m" "wf_exp g ?a n" "wf_exp g (a_eq ?a m n) p" "wf_exp g ?a t"
    unfolding represents_def by blast+
  note ex = certified_environment_extend[OF E w(1) da t(1)]
  from evaluates_with_certificateD[OF L ex] obtain rank f u where U:
    "eval_exp ?bp (extend_env r v) f" "eval_exp l (extend_env r v) u"
    and V: "certified_value rank f g (a_sub ?bp (a_extend s t)) (a_sub l (a_extend s t)) u" .
  have E0: "eval_sub (eqrec_branch_sub a) (extend_env r v) (eqrec_env r v v (d_refl v))"
    by (simp add: eval_constructor_simps)
  from U(1) E0 have E1: "eval_exp b (eqrec_env r v v (d_refl v)) f"
    by (auto simp: eval_constructor_simps)
  note R = code_values_related[OF certified_type_valid[OF A(2)]]
  note vv = certified_value_properties(4)[OF t(1)]
  note p = equality_value.eq_reflexive[where R="code_values i d", OF t(5,6) vv]
  note rel = related_eqrec_env[OF certified_environment_related[OF E] da da R t(5,6) p]
  note sem = declarative_exp_semantics[OF w(2), unfolded semantic_expression_universe]
  from spec[OF spec[OF sem], THEN mp, OF rel]
  obtain c' f' S where codes: "eval_exp b (eqrec_env r x y (d_refl v)) c'" "eval_exp b (eqrec_env r v v (d_refl v)) f'"
    and R': "type_relation j c' f' S" by blast
  from eval_unique(1)[OF code(1) codes(1)] eval_unique(1)[OF E1 codes(2)] R'
  have rel': "type_relation j c f S" by simp
  note relf = type_relation_sym[OF rel']
  from related_code_values[OF relf certified_value_properties(2)[OF V]] certified_value_properties(4)[OF V]
  have uu: "S u u" by simp
  note W = certified_value_code_change[OF V relf code(2) uu]
  note Q = wf_eqrec_lifts(1)[OF s w(1)]
  note es = wf_sub_instantiate[OF forms(1) wf(4)]
  let ?e = "a_extend a_id t"
  note r0 = wf_sub_eq_lift_instantiate[OF s w(1) wf(4)]
  note et = wf_sub_compose[OF es Q]
  note branch = wf_eqrec_branch_type[OF w(1,2)]
  note A0 = wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF et r0 wf_exp_eq_refl[OF branch]]]
  note A1 = wf_exp_eq_compose_universe[OF es Q branch]
  note A2 = wf_exp_eq_sub_universe[OF es wf_sub_eq_refl[OF es] wf_eqrec_branch_lift_type[OF s w(1,2)]]
  note A3 = wf_exp_eq_eqrec_beta_type[OF forms(1) wf(4) forms(2)]
  note A4 = wf_exp_eq_sym[OF wf_exp_eq_sub_universe[OF wf_eqrec_result_substitution[OF forms(1) wf(1,2,3)]
    wf_sub_eq_eqrec_instance_cong[OF forms(1) wf(1,2,3) t(2,3,4)] wf_exp_eq_refl[OF forms(2)]]]
  note casts = wf_exp_eq_trans[OF A0 wf_exp_eq_trans[OF A1 wf_exp_eq_trans[OF A2 wf_exp_eq_trans[OF A3 A4]]]]
  note dst = wf_eqrec_result_type[OF forms(1) wf(1,2,3) forms(2)]
  note wc = wf_eqrec[OF forms(1) wf(1,2) forms(2,3) wf(3)]
  note t0 = wf_exp_eq_sym[OF wf_exp_eq_sub_cong[OF wf_exp_eq_refl[OF w(3)] r0]]
  note t1 = wf_exp_eq_sub_compose[OF es Q w(3)]
  note X = convert_wf_exp_eq[OF wf_exp_eq_trans[OF t0 t1] dst wf_exp_eq_trans[OF A1 wf_exp_eq_trans[OF A2 wf_exp_eq_trans[OF A3 A4]]]]
  note YY = wf_exp_eq_sym[OF wf_exp_eq_eqrec_beta[OF forms(1) wf(4) forms(2,3)]]
  note Z = wf_exp_eq_sym[OF wf_exp_eq_eqrec_cong[OF forms(1) wf(1,2)
    wf_exp_eq_refl[OF forms(1)] t(2,3) wf_exp_eq_refl[OF forms(2)] wf_exp_eq_refl[OF forms(3)] t(4)]]
  note derived = certified_value_equal_term[OF certified_value_convert[OF W dst casts] wc
    wf_exp_eq_trans[OF X wf_exp_eq_trans[OF convert_wf_exp_eq[OF YY dst A4] Z]]]
  from eval_eqrec_refl[OF U(2), of d b x y] derived
  show ?thesis by blast
qed

lemma certified_equality_neutral:
  assumes p: "certified_value i (d_eq d x y) g a m (d_neut e qv)"
  shows "neutral_represents g a m qv"
proof -
  note valid = certified_value_properties(2)[OF p]
  from p obtain n where n: "wf_exp_eq g a m n"
    and obs: "equality_certificate code_certificates i d x y g a n (d_neut e qv)"
    unfolding code_certificates_equation[OF valid] certificate_components_def by auto
  from obs have rp: "neutral_represents g a n qv" unfolding equality_certificate_def by auto
  from certified_value_properties(3)[OF p] have m: "wf_exp g a m" unfolding represents_def by blast
  show ?thesis by (rule represents_equal_term[OF rp m wf_exp_eq_sym[OF n]])
qed

lemma certified_typing_eqrec:
  assumes w: "wf_exp h (a_typ i) a" "wf_exp h a m" "wf_exp h a n"
    "wf_exp (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    "wf_exp (a # h) (a_sub b (eqrec_branch_sub a)) l"
    "wf_exp h (a_eq a m n) p"
    and A: "evaluates_with_certificate h (a_typ i) a"
    and M: "evaluates_with_certificate h a m" and N: "evaluates_with_certificate h a n"
    and B: "evaluates_with_certificate (eqrec_equation a # eqrec_endpoints a h) (a_typ j) b"
    and L: "evaluates_with_certificate (a # h) (a_sub b (eqrec_branch_sub a)) l"
    and P: "evaluates_with_certificate h (a_eq a m n) p"
  shows "evaluates_with_formed_certificate h
    (a_sub b (a_extend (a_extend (a_extend a_id m) n) p)) (a_eqrec a b l m n p)"
proof -
  let ?B = "a_sub b (a_extend (a_extend (a_extend a_id m) n) p)"
  let ?R = "a_eqrec a b l m n p"
  note wfB = wf_eqrec_result_type[OF w(1,2,3,6,4)]
  have both: "(\<exists>i c u. eval_exp ?B r c \<and> eval_exp ?R r u \<and>
        certified_value i c g (a_sub ?B s) (a_sub ?R s) u)
    \<and> (\<exists>i d c. eval_exp (a_typ j) r d \<and> eval_exp ?B r c \<and>
        certified_value i d g (a_sub (a_typ j) s) (a_sub ?B s) c)"
    if E: "certified_environment g h s r" for g s r
  proof -
    note s = certified_environment_sub[OF E]
    from wf_sub_contexts[OF s] have g: "wf_ctx g" and h: "wf_ctx h" by blast+
    let ?a = "a_sub a s"
    let ?b = "a_sub b (q (q (q s)))"
    let ?l = "a_sub l (q s)"
    let ?m = "a_sub m s"
    let ?n = "a_sub n s"
    let ?p = "a_sub p s"
    from evaluation_of_declared_type[OF A E] obtain d where d: "eval_exp a r d"
      and AD: "certified_type i d g ?a" "type_represents i g ?a d" .
    note valid = certified_type_valid[OF AD(1)]
    from evaluates_with_certificateD[OF M E] obtain im dm x where mx: "eval_exp a r dm" "eval_exp m r x"
      and V: "certified_value im dm g ?a ?m x" .
    from eval_unique(1)[OF mx(1) d] V have V: "certified_value im d g ?a ?m x" by simp
    note CX = certified_value_same_rank[OF V valid]
    from evaluates_with_certificateD[OF N E] obtain k dn y where ny: "eval_exp a r dn" "eval_exp n r y"
      and W: "certified_value k dn g ?a ?n y" .
    from eval_unique(1)[OF ny(1) d] W have W: "certified_value k d g ?a ?n y" by simp
    note CY = certified_value_same_rank[OF W valid]
    from evaluates_with_certificateD[OF P E] obtain ip dp z where pz: "eval_exp (a_eq a m n) r dp" "eval_exp p r z"
      and Vp: "certified_value ip dp g (a_sub (a_eq a m n) s) ?p z" .
    from eval_unique(1)[OF pz(1) eval_exp_eq[OF d mx(2) ny(2)]] Vp
    have Vp: "certified_value ip (d_eq d x y) g (a_sub (a_eq a m n) s) ?p z" by simp
    note af = wf_exp_sub_universe[OF g s w(1)]
    note mf = wf_exp_sub[OF s w(2)]
    note nf = wf_exp_sub[OF s w(3)]
    note eq = wf_exp_eq_eq_sub[OF s w(1,2,3)]
    note q = wf_eq[OF af mf nf]
    note Q = certified_value_convert[OF Vp q eq]
    note EQ = certified_eqrec_instance_environment[OF E w(1) d CX CY Q]
    from evaluation_of_declared_type[OF B EQ] obtain c where c: "eval_exp b (eqrec_env r x y z) c"
      and B': "certified_type j c g (a_sub b (a_extend (a_extend (a_extend s ?m) ?n) ?p))"
      "type_represents j g (a_sub b (a_extend (a_extend (a_extend s ?m) ?n) ?p)) c" .
    note dst = wf_exp_sub_universe[OF g s wfB]
    note ty = wf_exp_eq_eqrec_result_instance[OF s w(1,2,3,6,4)]
    note beta = eval_exp_sub[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_extend[OF eval_sub_id mx(2)] ny(2)] pz(2)] c]
    note CB = certified_type_convert[OF B'(1) dst ty(2)]
    have RB: "type_represents j g (a_sub ?B s) c"
      using represents_type_equal[OF B'(2) dst ty(2)] by simp
    have univ: "certified_type (Suc j) (d_univ j) g (a_typ j)" by (rule certified_type_universe[OF g]) simp
    note cb = certified_value_convert[OF certified_universe_intro[OF univ CB RB]
      wf_exp_sub_universe[OF g s wf_typ[OF h]] wf_exp_eq_sym[OF wf_exp_eq_typ_sub[OF s]]]
    have right: "\<exists>i d c. eval_exp (a_typ j) r d \<and> eval_exp ?B r c \<and>
        certified_value i d g (a_sub (a_typ j) s) (a_sub ?B s) c"
      using beta cb eval_exp_typ[of j r] by blast
    note wfR = wf_eqrec[OF w]
    let ?T = "a_sub ?b (a_extend (a_extend (a_extend a_id ?m) ?n) ?p)"
    let ?body = "a_eqrec ?a ?b ?l ?m ?n ?p"
    have left0: "\<exists>u. eval_eqrec d b l x y z r u \<and> certified_value j c g ?T ?body u"
    proof (cases z)
      case (d_neut c0 p0)
      note Vp0 = Q[unfolded d_neut]
      note NR = certified_eqrec_neutral[OF w(1,4,5) B L E d AD CX CY certified_equality_neutral[OF Vp0]]
      note parts = wf_eqrec_substitution_parts[OF s w(1,4,5)]
      note wp = convert_wf_exp[OF wf_exp_sub[OF s w(6)] q eq]
      note R = wf_eqrec_result_type[OF parts(1) mf nf wp parts(2)]
      note c' = c[unfolded d_neut]
      let ?p0 = "d_eqrec r d b l x y p0"
      let ?v = "d_neut c ?p0"
      have eval: "eval_eqrec d b l x y (d_neut c0 p0) r ?v" by (rule eval_eqrec_neut[OF c'])
      note domain_relation = code_values_related[OF valid]
      from certified_value_properties(4)[OF Vp0, unfolded equation_code_values[OF certified_value_properties(2)[OF Vp0]]]
      have pn: "neutral_agree p0 p0" by (auto elim: equality_value.cases)
      note agree = evaluable_eqrec_neutral[OF d domain_relation certified_environment_related[OF E] w(4,5)
        certified_value_properties(4)[OF CX] certified_value_properties(4)[OF CY] pn]
      note CT = certified_type_convert[OF CB R wf_exp_eq_sym[OF ty(1)]]
      from certified_neutral_value[OF CT NR agree] eval d_neut show ?thesis by blast
    next
      case (d_refl v)
      from certified_eqrec_reflexive_result[OF w(1,4,5) L E d AD(2,1) CX CY Q[unfolded d_refl]
          c[unfolded d_refl] certified_type_valid[OF CB]] d_refl
      show ?thesis by simp
    qed (use certified_value_properties(4)[OF Q, unfolded equation_code_values[OF certified_value_properties(2)[OF Q]]]
       in \<open>auto elim: equality_value.cases\<close>)
    from left0 obtain u where u: "eval_eqrec d b l x y z r u" and vu: "certified_value j c g ?T ?body u" by blast
    note vu' = certified_value_convert[OF vu dst ty(1)]
    note eqR = convert_wf_exp_eq[OF wf_exp_eq_sym[OF wf_exp_eq_eqrec_sub[OF s w]] dst ty(2)]
    note ans = certified_value_equal_term[OF vu' wf_exp_sub[OF s wfR] eqR]
    from beta eval_exp_eqrec[OF d mx(2) ny(2) pz(2) u] ans right
    show ?thesis by blast
  qed
  from both wfB show ?thesis unfolding evaluates_with_formed_certificate_def evaluates_with_certificate_def by blast
qed

lemma certified_evaluation_fundamental:
  "(wf_ctx g \<longrightarrow> certified_context_lookup g) \<and>
    (wf_ctx_sub g h \<longrightarrow> certified_context_subtype g h) \<and>
    (wf_exp g a m \<longrightarrow> evaluates_with_formed_certificate g a m) \<and>
    (wf_sub g h s \<longrightarrow> evaluates_certified_substitution g h s) \<and>
    (wf_exp_eq g a m n \<longrightarrow> True) \<and>
    (wf_sub_eq g h s t \<longrightarrow> True) \<and>
    (wf_subtyp g a b \<longrightarrow> certified_subtype g a b)"
proof (induction rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
  case wf_ctx_empty
  show ?case by (rule certified_context_lookup_empty)
next
  case wf_ctx_extend
  from wf_ctx_extend.IH(1) wf_ctx_extend.IH(2)[unfolded evaluates_with_formed_certificate_def] wf_ctx_extend.hyps(2)
  show ?case by (meson certified_context_lookup_extend)
next
  case wf_ctx_sub_empty
  show ?case by (rule certified_context_subtype_empty)
next
  case wf_ctx_sub_extend
  show ?case by (rule certified_context_subtype_extend[OF wf_ctx_sub_extend.hyps(1,4,2,3) wf_ctx_sub_extend.IH(1,4)])
next
  case (wf_typ h i)
  from certified_typing_universe[of h i] certified_typing_universe[of h "Suc i"]
    Task.wf_typ[OF wf_typ.hyps, of "Suc i"]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case (wf_nat h)
  from certified_typing_nat[of h] certified_typing_universe[of h 0] Task.wf_typ[OF wf_nat.hyps, of 0]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_zero
  from certified_typing_zero certified_typing_nat Task.wf_nat[OF wf_zero.hyps]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_succ
  from wf_succ.IH[unfolded evaluates_with_formed_certificate_def] certified_typing_succ[OF wf_succ.hyps]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case (wf_natrec h i a z l m)
  note ih = wf_natrec.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  note w = wf_natrec.hyps
  have N: "wf_exp h (a_typ 0) a_nat" using wf_exp_context[OF w(4)] by (rule Task.wf_nat)
  from certified_typing_natrec[OF w ih] wf_exp_instantiate[OF N w(1,4)] certified_typing_instance[OF N w(1,4) ih(1,4)]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case (wf_pi h i a b)
  note ih = wf_pi.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  have ctor: "(a_pi = a_pi \<and> d_pi = d_pi) \<or> (a_pi = a_sigma \<and> d_pi = d_sigma)" by simp
  from certified_typing_binder[OF wf_pi.hyps ih ctor] certified_typing_universe[of h i]
    Task.wf_typ[OF wf_exp_context[OF wf_pi.hyps(1)], of i]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_fn
  show ?case by (rule certified_formed_lambda[OF wf_fn.hyps(1) wf_fn.IH(1)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
    wf_fn.hyps(2) wf_fn.IH(2)])
next
  case wf_app
  note w = wf_app.hyps
  note ih = wf_app.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  from certified_typing_application[OF w ih(2,3,4)] wf_exp_instantiate[OF w(1,2,4)]
    certified_typing_instance[OF w(1,2,4) ih(2,4)]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case (wf_sigma h i a b)
  note ih = wf_sigma.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  have ctor: "(a_sigma = a_pi \<and> d_sigma = d_pi) \<or> (a_sigma = a_sigma \<and> d_sigma = d_sigma)" by simp
  from certified_typing_binder[OF wf_sigma.hyps ih ctor] certified_typing_universe[of h i]
    Task.wf_typ[OF wf_exp_context[OF wf_sigma.hyps(1)], of i]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_pair
  note w = wf_pair.hyps
  note ih = wf_pair.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  have ctor: "(a_sigma = a_pi \<and> d_sigma = d_pi) \<or> (a_sigma = a_sigma \<and> d_sigma = d_sigma)" by simp
  from certified_typing_pair[OF w ih] Task.wf_sigma[OF w(1,2)] certified_typing_binder[OF w(1,2) ih(1,2) ctor]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_fst
  note w = wf_fst.hyps
  note ih = wf_fst.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  from certified_typing_first[OF w ih(1,3)] w(1) ih(1)
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_snd
  note w = wf_snd.hyps
  note ih = wf_snd.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  note fst = Task.wf_fst[OF w]
  from certified_typing_second[OF w ih] wf_exp_instantiate[OF w(1,2) fst]
    certified_typing_instance[OF w(1,2) fst ih(2) certified_typing_first[OF w ih(1,3)]]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_vlookup
  from wf_vlookup.IH wf_vlookup.hyps(2) certified_typing_variable[OF wf_vlookup.hyps(2)]
  show ?case unfolding certified_context_lookup_def evaluates_with_formed_certificate_def by blast
next
  case (wf_eq h i a m n)
  note ih = wf_eq.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  from certified_typing_equation[OF wf_eq.hyps ih] Task.wf_typ[OF wf_exp_context[OF wf_eq.hyps(1)], of i]
    certified_typing_universe[of h i]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_refl
  note ih = wf_refl.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  note w = wf_refl.hyps
  from certified_typing_reflexivity[OF w ih] certified_typing_equation[OF w(1,2,2) ih(1,2,2)] Task.wf_eq[OF w(1,2,2)]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_eqrec
  show ?case by (rule certified_typing_eqrec[OF wf_eqrec.hyps wf_eqrec.IH[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]])
next
  case (wf_exp_sub h k t a m)
  note sub = wf_exp_sub.hyps(1)
  from wf_sub_contexts[OF sub] have H: "wf_ctx h" by blast
  from wf_exp_sub.IH(2)[unfolded evaluates_with_formed_certificate_def]
  obtain j where a: "wf_exp k (a_typ j) a" and A: "evaluates_with_certificate k (a_typ j) a" by blast
  from certified_typing_substitution[OF wf_exp_sub.hyps wf_exp_sub.IH(1)
      wf_exp_sub.IH(2)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]]
    wf_exp_sub_universe[OF H sub a] certified_typing_type_substitution[OF sub a wf_exp_sub.IH(1) A]
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_exp_subtyp
  note ih = wf_exp_subtyp.IH(1,2)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  from certified_typing_subtype[OF ih(1) wf_exp_subtyp.IH(3)] ih(2) wf_exp_subtyp.hyps(2)
  show ?case unfolding evaluates_with_formed_certificate_def by blast
next
  case wf_sub_id
  show ?case by (rule certified_substitution_id)
next
  case wf_sub_weaken
  show ?case by (rule certified_substitution_weaken)
next
  case wf_sub_compose
  show ?case by (rule certified_substitution_compose[OF wf_sub_compose.hyps wf_sub_compose.IH])
next
  case wf_sub_extend
  note ih = wf_sub_extend.IH(2,3)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  show ?case by (rule certified_substitution_extend[OF wf_sub_extend.hyps wf_sub_extend.IH(1) ih(2)])
next
  case wf_sub_subtyp
  show ?case by (rule certified_substitution_context_subtype[OF wf_sub_subtyp.IH(1,3)])
next
  case wf_subtyp_refl
  show ?case by (rule certified_subtype_refl[OF wf_subtyp_refl.hyps(2)
    wf_subtyp_refl.IH(1)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]])
next
  case wf_subtyp_trans
  show ?case by (rule certified_subtype_trans[OF wf_subtyp_trans.IH])
next
  case wf_subtyp_univ
  show ?case by (rule certified_subtype_universe[OF wf_subtyp_univ.hyps(2)])
next
  case wf_subtyp_pi
  note ih = wf_subtyp_pi.IH(1,2,4,5)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  show ?case by (rule certified_subtype_pi[OF wf_subtyp_pi.hyps(1,2,3,4,5) ih wf_subtyp_pi.hyps(6) wf_subtyp_pi.IH(6)])
next
  case wf_subtyp_sigma
  note ih = wf_subtyp_sigma.IH(1,2,4,5)[unfolded evaluates_with_formed_certificate_def, THEN conjunct1]
  show ?case by (rule certified_subtype_sigma[OF wf_subtyp_sigma.hyps(1,2,3,4,5) ih wf_subtyp_sigma.hyps(6) wf_subtyp_sigma.IH(6)])
qed simp_all

lemma declarative_evaluation_readback:
  assumes "wf_exp g a m" "nbe g m a n"
  shows "wf_exp g a (nf_to_exp n) \<and> wf_exp_eq g a m (nf_to_exp n)"
proof (rule certified_evaluation_readback[OF _ assms])
  fix g h a m s r
  assume m: "wf_exp h a m" and env: "certified_environment g h s r"
  note adequate = certified_evaluation_fundamental[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  from adequate[OF m] have "evaluates_with_certificate h a m"
    unfolding evaluates_with_formed_certificate_def by blast
  from evaluates_with_certificateD[OF this env]
  show "\<exists>i d u. eval_exp a r d \<and> eval_exp m r u \<and> certified_value i d g (a_sub a s) (a_sub m s) u" by blast
qed

theorem alg_type_check_sound: "alg_type_check g a m \<Longrightarrow> wf_ctx g \<Longrightarrow> wf_exp g (a_typ i) a \<Longrightarrow> wf_exp g a m"
  using alg_typing_sound_from_readback[OF declarative_evaluation_readback, THEN conjunct1]
  by blast
lemma nbe_ty_binder:
  "nbe_ty g (a_pi a b) n \<longleftrightarrow>
    (\<exists>x y. n = nf_pi x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y)"
  "nbe_ty g (a_sigma a b) n \<longleftrightarrow>
    (\<exists>x y. n = nf_sigma x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y)"
proof -
  have align: "s = extend_env r (d_neut d (d_var (length g)))"
    if "initial_env g r" "eval_exp a r d" "initial_env (a # g) s" for g r a d s
  proof -
    from that(3) obtain t e where
      "initial_env g t" "eval_exp a t e"
      "s = extend_env t (d_neut e (d_var (length g)))"
      by (auto simp: initial_env_simps)
    then show ?thesis using that(1,2) by (metis initial_env_unique eval_unique(1))
  qed
  show "nbe_ty g (a_pi a b) n \<longleftrightarrow>
    (\<exists>x y. n = nf_pi x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y)"
  proof
    assume "nbe_ty g (a_pi a b) n"
    then show "\<exists>x y. n = nf_pi x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y"
      by (cases rule: nbe_ty.cases)
         (auto simp: eval_constructor_simps read_constructor_simps; metis nbe_ty_run initial_env_cons length_Cons)
  next
    assume "\<exists>x y. n = nf_pi x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y"
    then obtain x y where norm: "n = nf_pi x y" "nbe_ty g a x" "nbe_ty (a # g) b y" by blast
    from norm(2) obtain r d where left: "initial_env g r" "eval_exp a r d" "read_typ (length g) d x"
      by (cases rule: nbe_ty.cases)
    from norm(3) obtain s e where right: "initial_env (a # g) s" "eval_exp b s e"
      "read_typ (Suc (length g)) e y" by (cases rule: nbe_ty.cases) auto
    from align[OF left(1,2) right(1)] right(2,3) left(3)
    have "read_typ (length g) (d_pi d r b) (nf_pi x y)" by (meson read_typ_pi)
    with norm(1) left(1,2) show "nbe_ty g (a_pi a b) n" by (meson nbe_ty_run eval_exp_pi)
  qed
  show "nbe_ty g (a_sigma a b) n \<longleftrightarrow>
    (\<exists>x y. n = nf_sigma x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y)"
  proof
    assume "nbe_ty g (a_sigma a b) n"
    then show "\<exists>x y. n = nf_sigma x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y"
      by (cases rule: nbe_ty.cases)
         (auto simp: eval_constructor_simps read_constructor_simps; metis nbe_ty_run initial_env_cons length_Cons)
  next
    assume "\<exists>x y. n = nf_sigma x y \<and> nbe_ty g a x \<and> nbe_ty (a # g) b y"
    then show "nbe_ty g (a_sigma a b) n" by (meson nbe_ty_sigma_intro)
  qed
qed

lemma nbe_ty_equality_intro:
  assumes "nbe_ty g a x" "nbe g m a y"
  shows "nbe_ty g (a_eq a m m) (nf_eq x y y)"
proof -
  from assms(1) obtain r d where left: "initial_env g r" "eval_exp a r d" "read_typ (length g) d x"
    by (cases rule: nbe_ty.cases)
  from assms(2) obtain s e v where right: "initial_env g s" "eval_exp a s e" "eval_exp m s v"
    "read_nf (length g) (d_dom e v) y" by (cases rule: nbe.cases)
  have "r = s" using left(1) right(1) by (rule initial_env_unique)
  with left(2) right(2) have "d = e" by (metis eval_unique(1))
  with left(3) right(4) have "read_typ (length g) (d_eq d v v) (nf_eq x y y)" by (meson read_typ_eq)
  moreover have "eval_exp (a_eq a m m) r (d_eq d v v)"
    using left(2) right(3) \<open>r = s\<close> by (meson eval_exp_eq)
  ultimately show ?thesis using left(1) by (meson nbe_ty_run)
qed

lemma alg_subtyping_nf_antisym:
  "alg_subtyping_nf a b \<Longrightarrow> alg_subtyping_nf b a \<Longrightarrow> a = b"
  by (induction rule: alg_subtyping_nf.induct)
     (auto elim: alg_subtyping_nf.cases simp: not_univ_pi_sigma_def intro: antisym)

inductive_simps alg_subtyping_nf_right:
  "alg_subtyping_nf n (nf_typ i)"
  "alg_subtyping_nf n (nf_pi a b)"
  "alg_subtyping_nf n (nf_sigma a b)"

abbreviation has_principal_type where
  "has_principal_type g a m \<equiv>
    (\<exists>t n. wf_exp g t m \<and> wf_subtyp g t a \<and> nbe_ty g t n \<and> alg_type_infer g n m)"

lemma principal_same_type:
  "wf_exp g a m \<Longrightarrow> nbe_ty g a n \<Longrightarrow> alg_type_infer g n m
    \<Longrightarrow> has_principal_type g a m"
  by (meson wf_exp_type_formed wf_exp_eq_refl wf_subtyp_refl)

lemma principal_subsumption:
  assumes "has_principal_type g a m" and "wf_subtyp g a b"
  shows "has_principal_type g b m"
proof -
  from assms(1) obtain s n where pr:
    "wf_exp g s m" "wf_subtyp g s a" "nbe_ty g s n" "alg_type_infer g n m" by blast
  from wf_subtyp_trans[OF pr(2) assms(2)] pr(1,3,4) show ?thesis by blast
qed

locale normalization_for_checking =
  assumes readback_type:
    "\<And>g a i n. wf_exp g (a_typ i) a \<Longrightarrow> nbe_ty g a n \<Longrightarrow>
      wf_exp g (a_typ i) (nf_to_exp n) \<and> wf_exp_eq g (a_typ i) a (nf_to_exp n)"
    and normalize_term: "\<And>g a m. wf_exp g a m \<Longrightarrow> \<exists>n. nbe g m a n"
    and compare_types:
      "\<And>g a b x y. wf_subtyp g a b \<Longrightarrow> nbe_ty g a x \<Longrightarrow> nbe_ty g b y
        \<Longrightarrow> alg_subtyping_nf x y"
begin

lemma normalize_type:
  "wf_exp g (a_typ i) a \<Longrightarrow> \<exists>n. nbe_ty g a n"
  by (meson normalize_term nbe_ty_as_nbe)

lemma readback_subtypes:
  assumes a: "wf_exp g (a_typ i) a" and nf: "nbe_ty g a n"
  shows "wf_subtyp g a (nf_to_exp n)" and "wf_subtyp g (nf_to_exp n) a"
  using readback_type[OF a nf] a
  by (meson wf_subtyp_refl wf_exp_eq_sym)+

lemma normalize_type_readback:
  assumes a: "wf_exp g (a_typ i) a" and nf: "nbe_ty g a n"
  shows "nbe_ty g (nf_to_exp n) n"
proof -
  from readback_type[OF a nf] normalize_type obtain k where k: "nbe_ty g (nf_to_exp n) k" by blast
  have "alg_subtyping_nf n k" "alg_subtyping_nf k n"
    using compare_types[OF readback_subtypes(1)[OF a nf] nf k]
      compare_types[OF readback_subtypes(2)[OF a nf] k nf] by blast+
  then have "k = n" by (meson alg_subtyping_nf_antisym)
  with k show ?thesis by simp
qed

lemma checking_from_principal:
  assumes pr: "has_principal_type g a m" and a: "wf_exp g (a_typ i) a"
  shows "alg_type_check g a m"
proof -
  from pr obtain t n where p:
    "wf_exp g t m" "wf_subtyp g t a" "nbe_ty g t n" "alg_type_infer g n m" by blast
  from wf_exp_type_formed[OF p(1)] obtain j where t: "wf_exp g (a_typ j) t" by blast
  from normalize_type[OF a] obtain k where nf: "nbe_ty g a k" by blast
  from compare_types[OF p(2,3) nf] normalize_type_readback[OF t p(3)] nf
  have "alg_subtyping g (nf_to_exp n) a" by (meson alg_subtyp_run)
  with p(4) show ?thesis by (meson atc_ati)
qed

lemma nbe_ty_universe:
  "initial_env g r \<Longrightarrow> nbe_ty g (a_typ i) (nf_typ i)"
  by (meson nbe_ty_run eval_exp_typ read_typ_univ)

lemma principal_universe:
  assumes "has_principal_type g (a_typ i) a"
  shows "\<exists>j\<le>i. alg_type_infer g (nf_typ j) a"
proof -
  from assms obtain t n where p:
    "wf_subtyp g t (a_typ i)" "nbe_ty g t n" "alg_type_infer g n a" by blast
  from p(2) obtain r where r: "initial_env g r" by (meson nbe_ty.cases)
  from compare_types[OF p(1,2) nbe_ty_universe[OF r]] p(3)
  show ?thesis by (auto simp: alg_subtyping_nf_right not_univ_pi_sigma_def)
qed

lemma principal_binder:
  assumes pr: "has_principal_type g t m"
    and kind: "t = a_pi a b \<or> t = a_sigma a b"
    and a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b"
  shows "\<exists>u v w j.
    (t = a_pi a b \<and> alg_type_infer g (nf_pi u v) m \<and>
      wf_exp g (a_pi (nf_to_exp u) (nf_to_exp v)) m \<or>
     t = a_sigma a b \<and> alg_type_infer g (nf_sigma u v) m \<and>
      wf_exp g (a_sigma (nf_to_exp u) (nf_to_exp v)) m) \<and>
    nbe_ty g a u \<and> nbe_ty (a # g) b w \<and>
    wf_exp g (a_typ j) (nf_to_exp u) \<and>
    wf_exp (nf_to_exp u # g) (a_typ j) (nf_to_exp v) \<and>
    wf_subtyp (nf_to_exp u # g) (nf_to_exp v) (nf_to_exp w)"
proof -
  from pr obtain s n where p:
    "wf_exp g s m" "wf_subtyp g s t" "nbe_ty g s n" "alg_type_infer g n m" by blast
  from normalize_type[OF a] normalize_type[OF b] obtain u w where
    nf: "nbe_ty g a u" "nbe_ty (a # g) b w" by blast
  from wf_exp_type_formed[OF p(1)] obtain l where s: "wf_exp g (a_typ l) s" by blast
  from readback_type[OF s p(3)] have nf_wf: "wf_exp g (a_typ l) (nf_to_exp n)"
    and nf_eq: "wf_exp_eq g (a_typ l) s (nf_to_exp n)" by blast+
  from p(1) nf_wf nf_eq have m: "wf_exp g (nf_to_exp n) m" by (rule convert_wf_exp)
  have pi: "nbe_ty g (a_pi a b) (nf_pi u w)"
    using nf by (auto simp: nbe_ty_binder(1))
  have sigma: "nbe_ty g (a_sigma a b) (nf_sigma u w)" using nf by (rule nbe_ty_sigma_intro)
  have rel:
    "t = a_pi a b \<and> alg_subtyping_nf n (nf_pi u w) \<or>
     t = a_sigma a b \<and> alg_subtyping_nf n (nf_sigma u w)"
  proof (cases "t = a_pi a b")
    case True
    with pi have "nbe_ty g t (nf_pi u w)" by simp
    from True compare_types[OF p(2,3) this] show ?thesis by blast
  next
    case False
    with kind have "t = a_sigma a b" by blast
    with sigma have "nbe_ty g t (nf_sigma u w)" by simp
    from \<open>t = a_sigma a b\<close> compare_types[OF p(2,3) this] show ?thesis by blast
  qed
  then obtain v where v:
    "t = a_pi a b \<and> n = nf_pi u v \<or> t = a_sigma a b \<and> n = nf_sigma u v"
    "alg_subtyping_nf v w" by (auto simp: alg_subtyping_nf_right not_univ_pi_sigma_def)
  from v(1) have shape: "nf_to_exp n = a_pi (nf_to_exp u) (nf_to_exp v) \<or>
      nf_to_exp n = a_sigma (nf_to_exp u) (nf_to_exp v)" by auto
  from wf_dependent_type_components[OF nf_wf shape] obtain j where
    a0: "wf_exp g (a_typ j) (nf_to_exp u)" and b0: "wf_exp (nf_to_exp u # g) (a_typ j) (nf_to_exp v)"
    by blast
  from readback_type[OF a nf(1)] readback_type[OF b nf(2)] have
    u: "wf_exp g (a_typ i) (nf_to_exp u)" and eq: "wf_exp_eq g (a_typ i) a (nf_to_exp u)"
    and w: "wf_exp (a # g) (a_typ i) (nf_to_exp w)" by blast+
  have w0: "wf_exp (nf_to_exp u # g) (a_typ i) (nf_to_exp w)"
    using a u eq w by (rule wf_exp_change_domain)
  have "wf_ctx (nf_to_exp u # g)" using b0 by (rule wf_exp_context)
  from v(2) this b0 w0 have sub: "wf_subtyp (nf_to_exp u # g) (nf_to_exp v) (nf_to_exp w)"
    by (rule alg_subtyping_nf_sound)
  have pshape: "t = a_pi a b \<and> alg_type_infer g (nf_pi u v) m \<and>
      wf_exp g (a_pi (nf_to_exp u) (nf_to_exp v)) m \<or>
     t = a_sigma a b \<and> alg_type_infer g (nf_sigma u v) m \<and>
      wf_exp g (a_sigma (nf_to_exp u) (nf_to_exp v)) m"
    using p(4) m v(1) by auto
  show ?thesis using pshape nf a0 b0 sub by blast
qed

lemma principal_instantiation_subtype:
  assumes a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b"
    and an: "nbe_ty g a u" and bn: "nbe_ty (a # g) b w"
    and sub: "wf_subtyp (nf_to_exp u # g) (nf_to_exp v) (nf_to_exp w)"
    and m: "wf_exp g a m"
  shows "wf_subtyp g (a_sub (nf_to_exp v) (a_extend a_id m)) (a_sub b (a_extend a_id m))"
proof -
  from readback_type[OF a an] have u: "wf_exp g (a_typ i) (nf_to_exp u)"
    and nu: "wf_exp_eq g (a_typ i) a (nf_to_exp u)" by blast+
  from m u nu have mn: "wf_exp g (nf_to_exp u) m" by (rule convert_wf_exp)
  from wf_sub_instantiate[OF u mn] sub
  have left: "wf_subtyp g (a_sub (nf_to_exp v) (a_extend a_id m))
    (a_sub (nf_to_exp w) (a_extend a_id m))"
    by (meson wf_subtyp_substitution)
  from readback_type[OF b bn] have "wf_exp_eq (a # g) (a_typ i) (nf_to_exp w) b"
    by (meson wf_exp_eq_sym)
  from wf_exp_eq_sub_universe[OF wf_sub_instantiate[OF a m] wf_sub_eq_refl[OF wf_sub_instantiate[OF a m]] this]
    wf_exp_instantiate[OF a b m]
  have "wf_subtyp g (a_sub (nf_to_exp w) (a_extend a_id m)) (a_sub b (a_extend a_id m))"
    by (meson wf_subtyp_refl)
  with left show ?thesis by (meson wf_subtyp_trans)
qed

lemma principal_universe_literal:
  assumes m: "wf_exp g (a_typ i) m" and inf: "alg_type_infer g (nf_typ i) m"
  shows "has_principal_type g (a_typ i) m"
proof -
  from wf_exp_type_formed[OF m] obtain j where "wf_exp g (a_typ j) (a_typ i)" by blast
  from normalize_type[OF this] obtain r where "initial_env g r" by (meson nbe_ty.cases)
  from m nbe_ty_universe[OF this] inf show ?thesis by (rule principal_same_type)
qed

lemma principal_nat_literal:
  assumes m: "wf_exp g a_nat m" and inf: "alg_type_infer g nf_nat m"
  shows "has_principal_type g a_nat m"
proof -
  from wf_exp_type_formed[OF m] obtain j where "wf_exp g (a_typ j) a_nat" by blast
  from normalize_type[OF this] obtain r where "initial_env g r" by (meson nbe_ty.cases)
  then have "nbe_ty g a_nat nf_nat" by (meson nbe_ty_run eval_exp_nat read_typ_nat)
  with m inf show ?thesis by (meson principal_same_type)
qed

lemma principal_universe_below:
  assumes m: "wf_exp g (a_typ j) m" and alg: "alg_type_infer g (nf_typ j) m" and ji: "j \<le> i"
  shows "has_principal_type g (a_typ i) m"
proof -
  from m have "wf_ctx g" by (rule wf_exp_context)
  with ji have "wf_subtyp g (a_typ j) (a_typ i)"
    by (cases "j = i") (auto simp: le_less intro: wf_subtyp_univ wf_subtyp_refl wf_exp_eq_refl wf_typ)
  with principal_universe_literal[OF m alg] show ?thesis by (meson wf_subtyp_trans)
qed

lemma principal_universe_typed:
  assumes "has_principal_type g (a_typ i) a"
  shows "\<exists>j\<le>i. alg_type_infer g (nf_typ j) a \<and> wf_exp g (a_typ j) a"
proof -
  from assms obtain t n where p:
    "wf_exp g t a" "wf_subtyp g t (a_typ i)" "nbe_ty g t n" "alg_type_infer g n a" by blast
  from p(3) obtain r where "initial_env g r" by (meson nbe_ty.cases)
  from compare_types[OF p(2,3) nbe_ty_universe[OF this]] obtain j where j: "n = nf_typ j" "j \<le> i"
    by (auto simp: alg_subtyping_nf_right not_univ_pi_sigma_def)
  from wf_exp_type_formed[OF p(1)] obtain k where "wf_exp g (a_typ k) t" by blast
  from readback_type[OF this p(3)] p(1) j(1) have "wf_exp g (a_typ j) a"
    by (simp, meson convert_wf_exp)
  with p(4) j show ?thesis by blast
qed

lemma subtype_pi_same_domain:
  assumes "wf_exp g (a_typ i) a" "wf_exp (a # g) (a_typ j) b" "wf_exp (a # g) (a_typ k) c"
    "wf_subtyp (a # g) b c"
  shows "wf_subtyp g (a_pi a b) (a_pi a c)"
proof -
  let ?l = "max i (max j k)"
  have "wf_exp g (a_typ ?l) a"
    using wf_exp_cumulative[OF wf_exp_context[OF assms(1)] assms(1), of ?l] by simp
  moreover have "wf_exp (a # g) (a_typ ?l) b"
    using wf_exp_cumulative[OF wf_exp_context[OF assms(2)] assms(2), of ?l] by simp
  moreover have "wf_exp (a # g) (a_typ ?l) c"
    using wf_exp_cumulative[OF wf_exp_context[OF assms(3)] assms(3), of ?l] by simp
  ultimately show ?thesis using assms(4) by (meson wf_subtyp_pi wf_exp_eq_refl)
qed

inductive_simps user_exp_simps:
  "user_exp (a_succ m)"
  "user_exp (a_natrec a z s m)"
  "user_exp (a_pi a b)"
  "user_exp (a_fn a m)"
  "user_exp (a_app m n)"
  "user_exp (a_sigma a b)"
  "user_exp (a_pair m a n b)"
  "user_exp (a_fst m)"
  "user_exp (a_snd m)"
  "user_exp (a_eq a m n)"
  "user_exp (a_refl a m)"
  "user_exp (a_eqrec a b p m n k)"
  "user_exp (a_sub m s)"

lemma principal_type_complete:
  assumes "wf_exp g a m" "user_exp m"
  shows "has_principal_type g a m"
proof -
  have "(wf_ctx g \<longrightarrow> True) \<and>
    (wf_ctx_sub g d \<longrightarrow> True) \<and>
    (wf_exp g a m \<longrightarrow> user_exp m \<longrightarrow> has_principal_type g a m) \<and>
    (wf_sub g d s \<longrightarrow> True) \<and>
    (wf_exp_eq g a m n \<longrightarrow> True) \<and>
    (wf_sub_eq g d s t \<longrightarrow> True) \<and>
    (wf_subtyp g a b \<longrightarrow> True)"
  proof (induct rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
    case wf_typ
    then show ?case by (meson Task.wf_typ ati_typ principal_universe_literal)
  next
    case wf_nat
    then show ?case by (meson Task.wf_nat ati_nat principal_universe_literal)
  next
    case wf_zero
    then show ?case by (meson Task.wf_zero ati_zero principal_nat_literal)
  next
    case wf_succ
    then show ?case
      by (simp only: user_exp_simps; meson Task.wf_succ Task.wf_nat wf_exp_context checking_from_principal
         ati_succ principal_nat_literal)
  next
    case (wf_natrec g i a z s m)
    show ?case
    proof
      assume user: "user_exp (a_natrec a z s m)"
      have mot: "wf_exp (a_nat # g) (a_typ i) a" using wf_natrec.hyps by blast
      from principal_universe wf_natrec.hyps user obtain j where
        inf: "alg_type_infer (a_nat # g) (nf_typ j) a" by (simp_all only: user_exp_simps; blast)
      have zc: "alg_type_check g (a_sub a (a_extend a_id a_zero)) z"
        using user wf_natrec.hyps wf_exp_type_formed checking_from_principal
        by (simp_all only: user_exp_simps; blast)
      have sc: "alg_type_check (a # a_nat # g)
        (a_sub a (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) s"
        using user wf_natrec.hyps wf_exp_type_formed checking_from_principal
        by (simp_all only: user_exp_simps; blast)
      have mc: "alg_type_check g a_nat m"
        using user wf_natrec.hyps wf_exp_type_formed checking_from_principal
        by (simp_all only: user_exp_simps; blast)
      have decl: "wf_exp g (a_sub a (a_extend a_id m)) (a_natrec a z s m)"
        using wf_natrec.hyps by (meson Task.wf_natrec)
      from wf_exp_type_formed[OF decl] normalize_type obtain n where
        nf: "nbe_ty g (a_sub a (a_extend a_id m)) n" by blast
      from decl nf ati_natrec[OF inf zc sc mc nf]
      show "has_principal_type g (a_sub a (a_extend a_id m)) (a_natrec a z s m)"
        by (rule principal_same_type)
    qed
  next
    case (wf_pi g i a b)
    show ?case
    proof
      assume "user_exp (a_pi a b)"
      then have usr: "user_exp a \<and> user_exp b" by (simp only: user_exp_simps)
      have pa: "has_principal_type g (a_typ i) a" using usr wf_pi.hyps by blast
      have pb: "has_principal_type (a # g) (a_typ i) b" using usr wf_pi.hyps by blast
      from principal_universe_typed[OF pa] principal_universe_typed[OF pb] obtain j k where
        alg: "j \<le> i" "k \<le> i" "alg_type_infer g (nf_typ j) a" "alg_type_infer (a # g) (nf_typ k) b"
        and formed: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ k) b" by blast
      have decl: "wf_exp g (a_typ (max j k)) (a_pi a b)"
        using wf_dependent_types_mixed_levels[OF formed] by blast
      have "max j k \<le> i" using alg(1,2) by simp
      from decl ati_pi[OF alg(3,4)] this
      show "has_principal_type g (a_typ i) (a_pi a b)" by (rule principal_universe_below)
    qed
  next
    case (wf_fn g i a b m)
    show ?case
    proof
      assume "user_exp (a_fn a m)"
      then have usr: "user_exp a \<and> user_exp m" by (simp only: user_exp_simps)
      have pa: "has_principal_type g (a_typ i) a" using usr wf_fn.hyps by blast
      have pm: "has_principal_type (a # g) b m" using usr wf_fn.hyps by blast
      from principal_universe[OF pa] obtain j where "alg_type_infer g (nf_typ j) a" by blast
      have a: "wf_exp g (a_typ i) a" using wf_fn.hyps by blast
      from normalize_type[OF a] obtain c where norm: "nbe_ty g a c" by blast
      from pm obtain t n where p: "wf_exp (a # g) t m" "wf_subtyp (a # g) t b"
        "nbe_ty (a # g) t n" "alg_type_infer (a # g) n m" by blast
      from a p(1) have "wf_exp g (a_pi a t) (a_fn a m)" by (rule Task.wf_fn)
      moreover have "wf_subtyp g (a_pi a t) (a_pi a b)"
      proof -
        have b: "wf_exp (a # g) b m" using wf_fn.hyps by blast
        from wf_exp_type_formed[OF p(1)] obtain j where left: "wf_exp (a # g) (a_typ j) t" by blast
        from wf_exp_type_formed[OF b] obtain k where right: "wf_exp (a # g) (a_typ k) b" by blast
        from a left right p(2) show ?thesis by (rule subtype_pi_same_domain)
      qed
      moreover have "nbe_ty g (a_pi a t) (nf_pi c n)" using norm p(3) nbe_ty_binder(1) by blast
      moreover have "alg_type_infer g (nf_pi c n) (a_fn a m)"
        using \<open>alg_type_infer g (nf_typ j) a\<close> p(4) norm by (rule ati_fn)
      ultimately show "has_principal_type g (a_pi a b) (a_fn a m)" by blast
    qed
  next
    case (wf_app g i a b m n)
    show ?case
    proof
      assume "user_exp (a_app m n)"
      then have usr: "user_exp m \<and> user_exp n" by (simp only: user_exp_simps)
      have pm: "has_principal_type g (a_pi a b) m" using usr wf_app.hyps by blast
      have pn: "has_principal_type g a n" using usr wf_app.hyps by blast
      have a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b"
        and n: "wf_exp g a n" using wf_app.hyps by blast+
      have kind: "a_pi a b = a_pi a b \<or> a_pi a b = a_sigma a b" by simp
      from principal_binder[OF pm kind a b] obtain u v w j where
        main: "alg_type_infer g (nf_pi u v) m \<and> wf_exp g (a_pi (nf_to_exp u) (nf_to_exp v)) m"
        and rest: "nbe_ty g a u" "nbe_ty (a # g) b w"
        "wf_exp g (a_typ j) (nf_to_exp u)" "wf_exp (nf_to_exp u # g) (a_typ j) (nf_to_exp v)"
        "wf_subtyp (nf_to_exp u # g) (nf_to_exp v) (nf_to_exp w)" by auto
      note parts = main[THEN conjunct1] main[THEN conjunct2] rest
      from pn readback_subtypes(1)[OF a parts(3)] have "has_principal_type g (nf_to_exp u) n"
        by (rule principal_subsumption)
      from this parts(5) have check: "alg_type_check g (nf_to_exp u) n" by (rule checking_from_principal)
      from readback_type[OF a parts(3)] have dom_eq: "wf_exp_eq g (a_typ i) a (nf_to_exp u)"
        and dom_wf: "wf_exp g (a_typ i) (nf_to_exp u)" by blast+
      have arg: "wf_exp g (nf_to_exp u) n" using n dom_wf dom_eq by (rule convert_wf_exp)
      let ?t = "a_sub (nf_to_exp v) (a_extend a_id n)"
      from parts(5,6,2) arg have decl: "wf_exp g ?t (a_app m n)" by (rule Task.wf_app)
      from wf_exp_type_formed[OF decl] normalize_type obtain c where nf: "nbe_ty g ?t c" by blast
      from principal_instantiation_subtype[OF a b parts(3,4,7) n] decl nf ati_app[OF parts(1) check nf]
      show "has_principal_type g (a_sub b (a_extend a_id n)) (a_app m n)" by blast
    qed
  next
    case (wf_sigma g i a b)
    show ?case
    proof
      assume "user_exp (a_sigma a b)"
      then have usr: "user_exp a \<and> user_exp b" by (simp only: user_exp_simps)
      have pa: "has_principal_type g (a_typ i) a" using usr wf_sigma.hyps by blast
      have pb: "has_principal_type (a # g) (a_typ i) b" using usr wf_sigma.hyps by blast
      from principal_universe_typed[OF pa] principal_universe_typed[OF pb] obtain j k where
        alg: "j \<le> i" "k \<le> i" "alg_type_infer g (nf_typ j) a" "alg_type_infer (a # g) (nf_typ k) b"
        and formed: "wf_exp g (a_typ j) a" "wf_exp (a # g) (a_typ k) b" by blast
      have decl: "wf_exp g (a_typ (max j k)) (a_sigma a b)"
        using wf_dependent_types_mixed_levels[OF formed] by blast
      have "max j k \<le> i" using alg(1,2) by simp
      from decl ati_sigma[OF alg(3,4)] this
      show "has_principal_type g (a_typ i) (a_sigma a b)" by (rule principal_universe_below)
    qed
  next
    case (wf_pair g i a b m n)
    show ?case
    proof
      assume usr: "user_exp (a_pair m a n b)"
      have a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b" using wf_pair.hyps by blast+
      from usr have us: "user_exp m \<and> user_exp a \<and> user_exp n \<and> user_exp b"
        by (simp only: user_exp_simps)
      have pa: "has_principal_type g (a_typ i) a" using us wf_pair.hyps by blast
      have pb: "has_principal_type (a # g) (a_typ i) b" using us wf_pair.hyps by blast
      from principal_universe[OF pa] principal_universe[OF pb] obtain j k where
        args: "alg_type_infer g (nf_typ j) a" "alg_type_infer (a # g) (nf_typ k) b" by blast
      have pm: "has_principal_type g a m" using us wf_pair.hyps by blast
      have pn: "has_principal_type g (a_sub b (a_extend a_id m)) n" using us wf_pair.hyps by blast
      have m: "alg_type_check g a m" using pm a by (rule checking_from_principal)
      have mn: "wf_exp g (a_sub b (a_extend a_id m)) n" using wf_pair.hyps by blast
      from wf_exp_type_formed[OF mn] obtain l where t: "wf_exp g (a_typ l) (a_sub b (a_extend a_id m))" by blast
      have n: "alg_type_check g (a_sub b (a_extend a_id m)) n" using pn t by (rule checking_from_principal)
      from normalize_type[OF a] normalize_type[OF b] obtain x y where
        nf: "nbe_ty g a x" "nbe_ty (a # g) b y" by blast
      from wf_pair.hyps have decl: "wf_exp g (a_sigma a b) (a_pair m a n b)" by (meson Task.wf_pair)
      from decl nbe_ty_sigma_intro[OF nf] ati_pair[OF args m n nf]
      show "has_principal_type g (a_sigma a b) (a_pair m a n b)" by (rule principal_same_type)
    qed
  next
    case (wf_fst g i a b m)
    show ?case
    proof
      assume usr: "user_exp (a_fst m)"
      have a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b" using wf_fst.hyps by blast+
      from usr wf_fst.hyps have pm: "has_principal_type g (a_sigma a b) m"
        by (simp_all only: user_exp_simps; blast)
      have kind: "a_sigma a b = a_pi a b \<or> a_sigma a b = a_sigma a b" by simp
      from principal_binder[OF pm kind a b] obtain u v j where
        main: "alg_type_infer g (nf_sigma u v) m \<and> wf_exp g (a_sigma (nf_to_exp u) (nf_to_exp v)) m"
        and rest: "nbe_ty g a u" "wf_exp g (a_typ j) (nf_to_exp u)"
        "wf_exp (nf_to_exp u # g) (a_typ j) (nf_to_exp v)" by auto
      note p = main[THEN conjunct1] main[THEN conjunct2] rest
      from p(4,5,2) have "wf_exp g (nf_to_exp u) (a_fst m)" by (rule Task.wf_fst)
      with ati_fst[OF p(1)] readback_subtypes(2)[OF a p(3)] normalize_type_readback[OF a p(3)]
      show "has_principal_type g a (a_fst m)" by blast
    qed
  next
    case (wf_snd g i a b m)
    show ?case
    proof
      assume usr: "user_exp (a_snd m)"
      have a: "wf_exp g (a_typ i) a" and b: "wf_exp (a # g) (a_typ i) b" using wf_snd.hyps by blast+
      from usr wf_snd.hyps have pm: "has_principal_type g (a_sigma a b) m"
        by (simp_all only: user_exp_simps; blast)
      have kind: "a_sigma a b = a_pi a b \<or> a_sigma a b = a_sigma a b" by simp
      from principal_binder[OF pm kind a b] obtain u v w j where
        main: "alg_type_infer g (nf_sigma u v) m \<and> wf_exp g (a_sigma (nf_to_exp u) (nf_to_exp v)) m"
        and rest: "nbe_ty g a u" "nbe_ty (a # g) b w" "wf_exp g (a_typ j) (nf_to_exp u)"
        "wf_exp (nf_to_exp u # g) (a_typ j) (nf_to_exp v)"
        "wf_subtyp (nf_to_exp u # g) (nf_to_exp v) (nf_to_exp w)" by auto
      note p = main[THEN conjunct1] main[THEN conjunct2] rest
      have fst: "wf_exp g a (a_fst m)" using wf_snd.hyps by (meson Task.wf_fst)
      let ?t = "a_sub (nf_to_exp v) (a_extend a_id (a_fst m))"
      have decl: "wf_exp g ?t (a_snd m)" using p(5,6,2) by (rule Task.wf_snd)
      from wf_exp_type_formed[OF decl] normalize_type obtain c where nf: "nbe_ty g ?t c" by blast
      from principal_instantiation_subtype[OF a b p(3,4,7) fst] decl nf ati_snd[OF p(1) nf]
      show "has_principal_type g (a_sub b (a_extend a_id (a_fst m))) (a_snd m)" by blast
    qed
  next
    case (wf_vlookup g x a)
    have lookup: "ctx_lookup x a g" using wf_vlookup.hyps by blast
    have m: "wf_exp g a (a_var x)" using wf_vlookup.hyps by (meson Task.wf_vlookup)
    from wf_exp_type_formed[OF m] obtain i where "wf_exp g (a_typ i) a" by blast
    from normalize_type[OF this] obtain n where nf: "nbe_ty g a n" by blast
    from principal_same_type[OF m nf ati_vlookup[OF lookup nf]] show ?case by blast
  next
    case (wf_eq g i a m n)
    show ?case
    proof
      assume "user_exp (a_eq a m n)"
      then have usr: "user_exp a \<and> user_exp m \<and> user_exp n" by (simp only: user_exp_simps)
      have pa: "has_principal_type g (a_typ i) a" using usr wf_eq.hyps by blast
      have pm: "has_principal_type g a m" using usr wf_eq.hyps by blast
      have pn: "has_principal_type g a n" using usr wf_eq.hyps by blast
      from principal_universe_typed[OF pa] obtain j where j:
        "j \<le> i" "alg_type_infer g (nf_typ j) a" "wf_exp g (a_typ j) a" by blast
      have mc: "alg_type_check g a m" and nc: "alg_type_check g a n"
        using pm pn j(3) by (meson checking_from_principal)+
      from wf_eq.hyps j(3) have decl: "wf_exp g (a_typ j) (a_eq a m n)" by (meson Task.wf_eq)
      show "has_principal_type g (a_typ i) (a_eq a m n)"
        using decl ati_eq[OF j(2) mc nc] j(1) by (rule principal_universe_below)
    qed
  next
    case (wf_refl g i a m)
    show ?case
    proof
      assume usr: "user_exp (a_refl a m)"
      have a: "wf_exp g (a_typ i) a" and m: "wf_exp g a m" using wf_refl.hyps by blast+
      from usr wf_refl.hyps principal_universe obtain j where alg: "alg_type_infer g (nf_typ j) a"
        by (simp_all only: user_exp_simps; blast)
      from usr wf_refl.hyps a checking_from_principal have chk: "alg_type_check g a m"
        by (simp_all only: user_exp_simps; blast)
      from normalize_type[OF a] normalize_term[OF m] obtain x y where
        nf: "nbe_ty g a x" "nbe g m a y" by blast
      from a m have decl: "wf_exp g (a_eq a m m) (a_refl a m)" by (rule Task.wf_refl)
      from decl nbe_ty_equality_intro[OF nf] ati_refl[OF alg chk nf]
      show "has_principal_type g (a_eq a m m) (a_refl a m)" by (rule principal_same_type)
    qed
  next
    case (wf_eqrec g i a m n j b h p)
    show ?case
    proof
      assume usr: "user_exp (a_eqrec a b h m n p)"
      have ai: "\<exists>i. alg_type_infer g (nf_typ i) a" using usr wf_eqrec.hyps principal_universe
        by (simp_all only: user_exp_simps; blast)
      have bi: "\<exists>i. alg_type_infer (eqrec_equation a # eqrec_endpoints a g) (nf_typ i) b"
        using usr wf_eqrec.hyps principal_universe by (simp_all only: user_exp_simps; blast)
      have mc: "alg_type_check g a m"
        using usr wf_eqrec.hyps checking_from_principal by (simp_all only: user_exp_simps; blast)
      have nc: "alg_type_check g a n"
        using usr wf_eqrec.hyps checking_from_principal by (simp_all only: user_exp_simps; blast)
      have hc: "alg_type_check (a # g)
        (a_sub b (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub a a_weaken) (a_var 0)))) h"
        using usr wf_eqrec.hyps checking_from_principal wf_exp_type_formed
        by (simp_all only: user_exp_simps; blast)
      have pc: "alg_type_check g (a_eq a m n) p"
        using usr wf_eqrec.hyps checking_from_principal wf_exp_type_formed
        by (simp_all only: user_exp_simps; blast)
      let ?t = "a_sub b (a_extend (a_extend (a_extend a_id m) n) p)"
      have decl: "wf_exp g ?t (a_eqrec a b h m n p)" using wf_eqrec.hyps by (meson Task.wf_eqrec)
      from wf_exp_type_formed[OF decl] normalize_type obtain x where nf: "nbe_ty g ?t x" by blast
      from ai obtain i' where ai': "alg_type_infer g (nf_typ i') a" by blast
      from bi obtain j' where bi': "alg_type_infer (eqrec_equation a # eqrec_endpoints a g) (nf_typ j') b" by blast
      have "alg_type_infer g x (a_eqrec a b h m n p)" by (rule ati_eqrec[OF ai' mc nc bi' hc pc nf])
      with decl nf show "has_principal_type g ?t (a_eqrec a b h m n p)" by (meson principal_same_type)
    qed
  next
    case wf_exp_sub
    then show ?case by (simp add: user_exp_simps)
  next
    case wf_exp_subtyp
    then show ?case by (meson principal_subsumption)
  qed simp_all
  with assms show ?thesis by blast
qed

lemma checking_complete_from_normalization:
  assumes "user_exp m" "wf_exp g a m"
  shows "alg_type_check g a m"
proof -
  from wf_exp_type_formed[OF assms(2)] obtain i where "wf_exp g (a_typ i) a" by blast
  from principal_type_complete[OF assms(2,1)] this show ?thesis by (rule checking_from_principal)
qed

end

lemma wf_subtyp_target_formed:
  assumes "wf_subtyp g a b"
  shows "\<exists>i. wf_exp g (a_typ i) b"
proof -
  have "(wf_ctx g \<longrightarrow> True) \<and>
    (wf_ctx_sub g d \<longrightarrow> True) \<and>
    (wf_exp g a m \<longrightarrow> True) \<and>
    (wf_sub g d s \<longrightarrow> True) \<and>
    (wf_exp_eq g a m n \<longrightarrow> True) \<and>
    (wf_sub_eq g d s t \<longrightarrow> True) \<and>
    (wf_subtyp g a b \<longrightarrow> (\<exists>i. wf_exp g (a_typ i) b))"
  proof (induct rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
    case wf_subtyp_refl
    then show ?case by blast
  next
    case wf_subtyp_trans
    then show ?case by blast
  next
    case wf_subtyp_univ
    then show ?case by (meson wf_typ)
  next
    case wf_subtyp_pi
    then show ?case by (meson wf_pi)
  next
    case wf_subtyp_sigma
    then show ?case by (meson wf_sigma)
  qed simp_all
  with assms show ?thesis by blast
qed

lemma alg_subtyping_nf_from_normalization:
  assumes total: "\<And>g a i. wf_exp g (a_typ i) a \<Longrightarrow> \<exists>x. nbe_ty g a x"
    and equal: "\<And>g a b i x y. wf_exp_eq g (a_typ i) a b
      \<Longrightarrow> nbe_ty g a x \<Longrightarrow> nbe_ty g b y \<Longrightarrow> x = y"
    and "wf_subtyp g a b" "nbe_ty g a x" "nbe_ty g b y"
  shows "alg_subtyping_nf x y"
proof -
  have transport:
    "wf_exp h (a_typ i) a \<Longrightarrow> wf_exp h (a_typ i) a' \<Longrightarrow>
     wf_exp_eq h (a_typ i) a a' \<Longrightarrow> wf_exp (a # h) (a_typ i) b
     \<Longrightarrow> nbe_ty (a # h) b n \<Longrightarrow> nbe_ty h a u
     \<Longrightarrow> nbe_ty h a' u' \<Longrightarrow> nbe_ty (a' # h) b n"
     for h a a' b i n u u'
  proof -
    assume a: "wf_exp h (a_typ i) a" and a': "wf_exp h (a_typ i) a'"
      and eq: "wf_exp_eq h (a_typ i) a a'" and b: "wf_exp (a # h) (a_typ i) b"
      and nf: "nbe_ty (a # h) b n" "nbe_ty h a u" "nbe_ty h a' u'"
    have eq_pi: "wf_exp_eq h (a_typ i) (a_pi a b) (a_pi a' b)"
      using a eq wf_exp_eq_refl[OF b] by (rule wf_exp_eq_pi_cong)
    from total[OF wf_exp_change_domain[OF a a' eq b]] obtain n' where nf': "nbe_ty (a' # h) b n'" by blast
    have left: "nbe_ty h (a_pi a b) (nf_pi u n)" using nf(2,1) by (auto simp: nbe_ty_binder(1))
    have right: "nbe_ty h (a_pi a' b) (nf_pi u' n')" using nf(3) nf' by (auto simp: nbe_ty_binder(1))
    from equal[OF eq_pi left right] nf' show "nbe_ty (a' # h) b n" by simp
  qed
  have "(wf_ctx g \<longrightarrow> True) \<and>
    (wf_ctx_sub g d \<longrightarrow> True) \<and>
    (wf_exp g a m \<longrightarrow> True) \<and>
    (wf_sub g d s \<longrightarrow> True) \<and>
    (wf_exp_eq g a m n \<longrightarrow> True) \<and>
    (wf_sub_eq g d s t \<longrightarrow> True) \<and>
    (wf_subtyp g a b \<longrightarrow> (\<forall>x y. nbe_ty g a x \<longrightarrow> nbe_ty g b y \<longrightarrow> alg_subtyping_nf x y))"
  proof (induct rule: wf_ctx_wf_ctx_sub_wf_exp_wf_sub_wf_exp_eq_wf_sub_eq_wf_subtyp.induct)
    case (wf_subtyp_refl g i b a)
    show ?case
    proof (intro allI impI)
      fix x y
      assume "nbe_ty g a x" "nbe_ty g b y"
      from equal[OF wf_subtyp_refl.hyps(3) this] show "alg_subtyping_nf x y"
        by (simp add: alg_subtyping_nf_refl)
    qed
  next
    case (wf_subtyp_univ g i j)
    show ?case
    proof (intro allI impI)
      fix x y
      assume x: "nbe_ty g (a_typ i) x" and y: "nbe_ty g (a_typ j) y"
      from x obtain r where r: "initial_env g r" by (meson nbe_ty.cases)
      have ni: "nbe_ty g (a_typ i) (nf_typ i)" and nj: "nbe_ty g (a_typ j) (nf_typ j)"
        using r by (meson nbe_ty_run eval_exp_typ read_typ_univ)+
      have "x = nf_typ i" "y = nf_typ j"
        using nbe_ty_unique[OF x ni] nbe_ty_unique[OF y nj] by blast+
      with wf_subtyp_univ.hyps show "alg_subtyping_nf x y" by (auto intro: asnf_univ)
    qed
  next
    case (wf_subtyp_trans g a b c)
    from wf_subtyp_trans.hyps obtain i where "wf_exp g (a_typ i) b"
      by (meson wf_subtyp_target_formed)
    from total[OF this] obtain z where "nbe_ty g b z" by blast
    with wf_subtyp_trans show ?case by (meson alg_subtyping_nf_trans)
  next
    case (wf_subtyp_pi g i a a' b b')
    show ?case
    proof (intro allI impI)
      fix x y
      assume x: "nbe_ty g (a_pi a b) x" and y: "nbe_ty g (a_pi a' b') y"
      from x y obtain u v u' v' where p: "x = nf_pi u v" "y = nf_pi u' v'"
        "nbe_ty g a u" "nbe_ty g a' u'" "nbe_ty (a # g) b v" "nbe_ty (a' # g) b' v'"
        by (auto simp: nbe_ty_binder(1))
      have dom: "wf_exp g (a_typ i) a" "wf_exp g (a_typ i) a'" "wf_exp_eq g (a_typ i) a a'"
        and cod: "wf_exp (a # g) (a_typ i) b" using wf_subtyp_pi.hyps by blast+
      have d_eq: "u = u'" using equal[OF dom(3) p(3,4)] .
      have "nbe_ty (a' # g) b v" using transport[OF dom cod p(5,3,4)] .
      with wf_subtyp_pi.hyps p(6) have "alg_subtyping_nf v v'" by blast
      with p(1,2) d_eq show "alg_subtyping_nf x y" by (auto intro: asnf_pi)
    qed
  next
    case (wf_subtyp_sigma g i a a' b b')
    show ?case
    proof (intro allI impI)
      fix x y
      assume x: "nbe_ty g (a_sigma a b) x" and y: "nbe_ty g (a_sigma a' b') y"
      from x y obtain u v u' v' where p: "x = nf_sigma u v" "y = nf_sigma u' v'"
        "nbe_ty g a u" "nbe_ty g a' u'" "nbe_ty (a # g) b v" "nbe_ty (a' # g) b' v'"
        by (auto simp: nbe_ty_binder(2))
      have dom: "wf_exp g (a_typ i) a" "wf_exp g (a_typ i) a'" "wf_exp_eq g (a_typ i) a a'"
        and cod: "wf_exp (a # g) (a_typ i) b" using wf_subtyp_sigma.hyps by blast+
      have d_eq: "u = u'" using equal[OF dom(3) p(3,4)] .
      have "nbe_ty (a' # g) b v" using transport[OF dom cod p(5,3,4)] .
      with wf_subtyp_sigma.hyps p(6) have "alg_subtyping_nf v v'" by blast
      with p(1,2) d_eq show "alg_subtyping_nf x y" by (auto intro: asnf_sigma)
    qed
  qed simp_all
  with assms(3,4,5) show ?thesis by blast
qed

lemma checking_from_normalization:
  assumes sound: "\<And>g a m n. wf_exp g a m \<Longrightarrow> nbe g m a n \<Longrightarrow>
      wf_exp g a (nf_to_exp n) \<and> wf_exp_eq g a m (nf_to_exp n)"
  shows "alg_type_check g a m \<Longrightarrow> wf_ctx g \<Longrightarrow> wf_exp g (a_typ i) a \<Longrightarrow> wf_exp g a m"
    and "user_exp m \<Longrightarrow> wf_exp g a m \<Longrightarrow> alg_type_check g a m"
proof -
  note total = declarative_term_normalizes
  note equal = declarative_equal_types_same_normal_form
  have std: "wf_exp h (a_typ j) t \<Longrightarrow> \<exists>x. nbe_ty h t x" for h j t
  proof -
    assume "wf_exp h (a_typ j) t"
    from total[OF this] obtain x where "nbe h t (a_typ j) x" by blast
    then show "\<exists>x. nbe_ty h t x" using nbe_ty_as_nbe[of h t x j] by blast
  qed
  interpret checker: normalization_for_checking
  proof
    fix h t j x
    assume t: "wf_exp h (a_typ j) t" and x: "nbe_ty h t x"
    from x nbe_ty_as_nbe[of h t x j] have "nbe h t (a_typ j) x" by blast
    from sound[OF t this] show "wf_exp h (a_typ j) (nf_to_exp x) \<and> wf_exp_eq h (a_typ j) t (nf_to_exp x)" .
  next
    fix h t p
    assume "wf_exp h t p"
    then show "\<exists>x. nbe h p t x" by (rule total)
  next
    fix h t u x y
    assume sub: "wf_subtyp h t u" and nf: "nbe_ty h t x" "nbe_ty h u y"
    show "alg_subtyping_nf x y"
    proof (rule alg_subtyping_nf_from_normalization[OF _ _ sub nf])
      fix h t j
      assume "wf_exp h (a_typ j) t"
      then show "\<exists>n. nbe_ty h t n" by (rule std)
    next
      fix h t u j x y
      assume "wf_exp_eq h (a_typ j) t u" "nbe_ty h t x" "nbe_ty h u y"
      then show "x = y" by (rule equal)
    qed
  qed
  have typing_sound: "(alg_type_check g a m \<longrightarrow> wf_ctx g \<longrightarrow>
      (\<forall>j. wf_exp g (a_typ j) a \<longrightarrow> wf_exp g a m)) \<and>
    (alg_type_infer g n m \<longrightarrow> wf_ctx g \<longrightarrow> wf_exp g (nf_to_exp n) m)" for n
  proof (rule alg_typing_sound_from_readback)
    fix h t p x
    assume "wf_exp h t p" "nbe h p t x"
    then show "wf_exp h t (nf_to_exp x) \<and> wf_exp_eq h t p (nf_to_exp x)" by (rule sound)
  qed
  show "alg_type_check g a m \<Longrightarrow> wf_ctx g \<Longrightarrow> wf_exp g (a_typ i) a \<Longrightarrow> wf_exp g a m"
    using typing_sound by blast
  show "user_exp m \<Longrightarrow> wf_exp g a m \<Longrightarrow> alg_type_check g a m"
    by (rule checker.checking_complete_from_normalization)
qed

theorem alg_type_check_complete: "user_exp m \<Longrightarrow> wf_exp g a m \<Longrightarrow> alg_type_check g a m"
  by (rule checking_from_normalization(2)[OF declarative_evaluation_readback])

end
