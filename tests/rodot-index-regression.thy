theory Rodot_Index_Regression
  imports Rodot_Typing
begin

abbreviation mentions_argument where
  "mentions_argument <equiv>
    typ_rcd (dec_typ (typ_label_normal ''A'')
      (typ_sel (avar_b 1) (typ_label_refcap typ_refcap_mutability) (avar_b 0))
      typ_bot)"

lemma genuinely_independent: "typ_indep (avar_b 0) (typ_rcd (dec_typ (typ_label_normal ''A'') typ_top typ_bot))"
  by (rule typ_indep_typ_b) (auto intro: typ_indep_nulary typ_nulary.intros)

lemma argument_index_cannot_be_chosen:
  "<not> typ_indep (avar_b 0) mentions_argument"
proof
  assume "typ_indep (avar_b 0) mentions_argument"
  then have "typ_indep (avar_b 1)
       (typ_sel (avar_b 1) (typ_label_refcap typ_refcap_mutability) (avar_b 0))"
    by (cases rule: typ_indep.cases) (auto elim: typ_nulary.cases)
  then show False
    by (cases rule: typ_indep.cases) (auto elim: typ_nulary.cases)
qed

end
