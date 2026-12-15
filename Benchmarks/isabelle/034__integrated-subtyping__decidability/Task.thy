theory Task
  imports Main
begin

datatype 'l uity = TTop | TBot | TUni "'l uity" "'l uity" | TIsect "'l uity" "'l uity" | TLit 'l
type_synonym 'l relt = "'l uity \<Rightarrow> 'l uity \<Rightarrow> bool"
type_synonym ('l,'r) rules = "'l \<Rightarrow> 'l \<Rightarrow> 'r set"
type_synonym ('l,'r) rule_prems = "'l \<Rightarrow> 'l \<Rightarrow> 'r \<Rightarrow> 'l relt"

inductive dsuba :: "('l,'r) rules \<Rightarrow> ('l,'r) rule_prems \<Rightarrow> 'l relt \<Rightarrow> 'l relt" for dr dp assm where
  "dsuba dr dp assm t t"
| "dsuba dr dp assm l m \<Longrightarrow> dsuba dr dp assm m r \<Longrightarrow> dsuba dr dp assm l r"
| "assm l r \<Longrightarrow> dsuba dr dp assm l r"
| "k \<in> dr l r \<Longrightarrow> (\<forall>a b. dp l r k a b \<longrightarrow> dsuba dr dp assm a b) \<Longrightarrow> dsuba dr dp assm (TLit l) (TLit r)"
| "dsuba dr dp assm t TTop"
| "dsuba dr dp assm TBot t"
| "dsuba dr dp assm a t \<Longrightarrow> dsuba dr dp assm b t \<Longrightarrow> dsuba dr dp assm (TUni a b) t"
| "dsuba dr dp assm a (TUni a b)"
| "dsuba dr dp assm b (TUni a b)"
| "dsuba dr dp assm t a \<Longrightarrow> dsuba dr dp assm t b \<Longrightarrow> dsuba dr dp assm t (TIsect a b)"
| "dsuba dr dp assm (TIsect a b) a"
| "dsuba dr dp assm (TIsect a b) b"

inductive dsubda :: "('l,'r) rules \<Rightarrow> ('l,'r) rule_prems \<Rightarrow> 'l relt \<Rightarrow> 'l relt" for dr dp assm where
  "dsubda dr dp assm t t"
| "dsubda dr dp assm l m \<Longrightarrow> dsubda dr dp assm m r \<Longrightarrow> dsubda dr dp assm l r"
| "assm l r \<Longrightarrow> dsubda dr dp assm l r"
| "k \<in> dr l r \<Longrightarrow> (\<forall>a b. dp l r k a b \<longrightarrow> dsubda dr dp assm a b) \<Longrightarrow> dsubda dr dp assm (TLit l) (TLit r)"
| "dsubda dr dp assm t TTop"
| "dsubda dr dp assm TBot t"
| "dsubda dr dp assm a t \<Longrightarrow> dsubda dr dp assm b t \<Longrightarrow> dsubda dr dp assm (TUni a b) t"
| "dsubda dr dp assm a (TUni a b)"
| "dsubda dr dp assm b (TUni a b)"
| "dsubda dr dp assm t a \<Longrightarrow> dsubda dr dp assm t b \<Longrightarrow> dsubda dr dp assm t (TIsect a b)"
| "dsubda dr dp assm (TIsect a b) a"
| "dsubda dr dp assm (TIsect a b) b"
| "dsubda dr dp assm (TIsect a (TUni b c)) (TUni (TIsect a b) (TIsect a c))"

inductive uisub :: "('l \<Rightarrow> 'l \<Rightarrow> bool) \<Rightarrow> 'l relt" for lit where
  "lit l r \<Longrightarrow> uisub lit (TLit l) (TLit r)"
| "uisub lit t TTop"
| "uisub lit a t \<Longrightarrow> uisub lit (TIsect a b) t"
| "uisub lit b t \<Longrightarrow> uisub lit (TIsect a b) t"
| "uisub lit t a \<Longrightarrow> uisub lit t b \<Longrightarrow> uisub lit t (TIsect a b)"
| "uisub lit TBot t"
| "uisub lit t a \<Longrightarrow> uisub lit t (TUni a b)"
| "uisub lit t b \<Longrightarrow> uisub lit t (TUni a b)"
| "uisub lit a t \<Longrightarrow> uisub lit b t \<Longrightarrow> uisub lit (TUni a b) t"
inductive lsub :: "('l,'r) rules \<Rightarrow> ('l,'r) rule_prems \<Rightarrow> 'l relt \<Rightarrow> 'l \<Rightarrow> 'l \<Rightarrow> bool" for rr rp rel where
  "k \<in> rr l r \<Longrightarrow> (\<forall>a b. rp l r k a b \<longrightarrow> rel a b) \<Longrightarrow> lsub rr rp rel l r"
definition rsubf :: "('l,'r) rules \<Rightarrow> ('l,'r) rule_prems \<Rightarrow> 'l relt" where
  "rsubf rr rp = lfp (\<lambda>rel. uisub (lsub rr rp rel))"

inductive rsubam :: "('l,'r) rules \<Rightarrow> ('l,'r) rule_prems \<Rightarrow> 'l relt \<Rightarrow> 'l relt" for rr rp assm where
  "assm l r \<Longrightarrow> rsubam rr rp assm l r"
| "rsubf rr rp l a \<Longrightarrow> rsubam rr rp assm a b \<Longrightarrow> rsubf rr rp b r \<Longrightarrow> rsubam rr rp assm l r"
| "k \<in> rr l r \<Longrightarrow> (\<forall>a b. rp l r k a b \<longrightarrow> rsubam rr rp assm a b) \<Longrightarrow> rsubam rr rp assm (TLit l) (TLit r)"
| "rsubam rr rp assm t TTop"
| "rsubam rr rp assm a t \<Longrightarrow> rsubam rr rp assm (TIsect a b) t"
| "rsubam rr rp assm b t \<Longrightarrow> rsubam rr rp assm (TIsect a b) t"
| "rsubam rr rp assm t a \<Longrightarrow> rsubam rr rp assm t b \<Longrightarrow> rsubam rr rp assm t (TIsect a b)"
| "rsubam rr rp assm TBot t"
| "rsubam rr rp assm t a \<Longrightarrow> rsubam rr rp assm t (TUni a b)"
| "rsubam rr rp assm t b \<Longrightarrow> rsubam rr rp assm t (TUni a b)"
| "rsubam rr rp assm a t \<Longrightarrow> rsubam rr rp assm b t \<Longrightarrow> rsubam rr rp assm (TUni a b) t"

inductive subui :: "'l relt" where
  "subui l (TUni l r)" | "subui r (TUni l r)" | "subui l (TIsect l r)" | "subui r (TIsect l r)"
definition Intersect where "Intersect ls = foldr (\<lambda>l. TIsect (TLit l)) ls TTop"

primrec Integrate :: "('l list \<Rightarrow> 'l uity) \<Rightarrow> 'l uity \<Rightarrow> 'l uity" where
  "Integrate f TBot = (TBot)"
| "Integrate f TTop = (f [])"
| "Integrate f (TLit l) = (f [l])"
| "Integrate f (TUni a b) = (TUni (Integrate f a) (Integrate f b))"
| "Integrate f (TIsect a b) = (Integrate (\<lambda>ls. Integrate (\<lambda>rs. f (ls @ rs)) b) a)"

primrec Integrated_int :: "('l list \<Rightarrow> bool) \<Rightarrow> 'l uity \<Rightarrow> bool" where
  "Integrated_int f TBot = (False)"
| "Integrated_int f TTop = (f [])"
| "Integrated_int f (TLit l) = (f [l])"
| "Integrated_int f (TUni a b) = (False)"
| "Integrated_int f (TIsect a b) = (Integrated_int (\<lambda>ls. Integrated_int (\<lambda>rs. f (ls @ rs)) b) a)"

primrec Integrated :: "('l list \<Rightarrow> bool) \<Rightarrow> 'l uity \<Rightarrow> bool" where
  "Integrated f TBot = (True)"
| "Integrated f TTop = (f [])"
| "Integrated f (TLit l) = (f [l])"
| "Integrated f (TUni a b) = (Integrated f a \<and> Integrated f b)"
| "Integrated f (TIsect a b) = (Integrated_int f (TIsect a b))"

primrec Exists_Intersection :: "('l list \<Rightarrow> bool) \<Rightarrow> 'l uity \<Rightarrow> bool" where
  "Exists_Intersection f TBot = (False)"
| "Exists_Intersection f TTop = (f [])"
| "Exists_Intersection f (TLit l) = (f [l])"
| "Exists_Intersection f (TUni a b) = (Exists_Intersection f a \<or> Exists_Intersection f b)"
| "Exists_Intersection f (TIsect a b) = (Integrated_int f (TIsect a b))"

(* Implementation slots. Only the computational inputs of Traditional and
   Intersector are made available, not their correctness propositions.
   Fuel permits recursion justified only for lawful interface instances. *)
type_synonym ('l,'r,'m) test =
  "('l \<Rightarrow> 'l \<Rightarrow> 'r list) \<Rightarrow>
   ('l \<Rightarrow> 'l \<Rightarrow> 'r \<Rightarrow> ('l uity \<times> 'l uity) list) \<Rightarrow>
   ('l list \<Rightarrow> 'l uity) \<Rightarrow> ('l uity \<Rightarrow> 'l uity \<Rightarrow> 'm) \<Rightarrow>
   'l uity \<Rightarrow> 'l uity \<Rightarrow> nat \<Rightarrow> bool option"
definition integrated_test :: "('l,'r,'m) test" where
  "integrated_test rules prems meet size_of_pair a b fuel = None"
definition extended_test :: "('l,'r,'m) test" where
  "extended_test rules prems meet size_of_pair a b fuel = None"
definition decides :: "(nat \<Rightarrow> bool option) \<Rightarrow> bool \<Rightarrow> bool" where
  "decides run p = ((\<exists>k b. run k = Some b) \<and> (\<forall>k b. run k = Some b \<longrightarrow> (b \<longleftrightarrow> p)))"
export_code integrated_test extended_test checking SML

locale traditional =
  fixes dr :: "('l,'d) rules" and dp :: "('l,'d) rule_prems"
    and rr :: "('l,'r) rules" and rp :: "('l,'r) rule_prems"
    and all_rules :: "'l \<Rightarrow> 'l \<Rightarrow> 'r list" and all_prems :: "'l \<Rightarrow> 'l \<Rightarrow> 'r \<Rightarrow> ('l uity \<times> 'l uity) list"
    and mlt :: "'m \<Rightarrow> 'm \<Rightarrow> bool" and measure_t :: "'l uity \<Rightarrow> 'l uity \<Rightarrow> 'm"
  assumes rule_listing: "set (all_rules l r) = rr l r"
    and premise_listing: "k \<in> rr l r \<Longrightarrow> rp l r k a b \<longleftrightarrow> (a,b) \<in> set (all_prems l r k)"
    and measure_wf: "wfP mlt"
    and measure_left: "subui a b \<Longrightarrow> rtranclp mlt (measure_t a t) (measure_t b t)"
    and measure_right: "subui a b \<Longrightarrow> rtranclp mlt (measure_t t a) (measure_t t b)"
    and measure_lit: "k \<in> rr l r \<Longrightarrow> rp l r k a b \<Longrightarrow> mlt (measure_t a b) (measure_t (TLit l) (TLit r))"
    and literal_refl: "\<exists>k\<in>rr l l. \<forall>a b. rp l l k a b \<longrightarrow> a=b"
    and to_declarative: "k \<in> rr l r \<Longrightarrow> dsuba dr dp (rp l r k) (TLit l) (TLit r)"
    and to_reductive: "dk \<in> dr l r \<Longrightarrow> rsubam rr rp (dp l r dk) (TLit l) (TLit r)"
    and literal_trans: "i \<in> rr l m \<Longrightarrow> j \<in> rr m r \<Longrightarrow> \<exists>k\<in>rr l r. \<forall>a b. rp l r k a b \<longrightarrow>
      (\<exists>c. (rsubam rr rp (rp l m i) a c \<and> rsubam rr rp (rp m r j) c b) \<or>
           (rsubam rr rp (rp m r j) a c \<and> rsubam rr rp (rp l m i) c b))"

locale intersector = traditional +
  fixes extension :: "'l relt" and intersect :: "'l list \<Rightarrow> 'l uity" and intersected :: "'l list \<Rightarrow> bool"
  assumes complete_ext: "extension a b \<Longrightarrow> dsuba dr dp (\<lambda>_ _. False) (Integrate intersect a) b"
    and sound_int: "dsubda dr dp extension (Intersect ls) (intersect ls)"
    and measure_pres: "rtranclp mlt (measure_t (Integrate intersect a) b) (measure_t a b)"
    and dereliction: "rsubf rr rp (intersect ls) (Intersect ls)"
    and integrated_int: "Integrated intersected (intersect ls)"
    and promotion: "(\<forall>(l,r,k)\<in>set ks. k \<in> rr l r) \<Longrightarrow>
      (\<forall>r\<in>set ys. \<exists>(l,r',k)\<in>set ks. r'=r) \<Longrightarrow> set (map fst ks) \<subseteq> set xs \<Longrightarrow> intersected xs \<Longrightarrow>
      \<exists>js. (\<forall>(l,r,k)\<in>set js. k \<in> rr l r) \<and> Exists_Intersection
        (\<lambda>zs. zs = map (fst \<circ> snd) js \<and> set (map fst js) \<subseteq> set xs \<and>
          (\<forall>(l,r,k)\<in>set js. \<forall>a b. rp l r k a b \<longrightarrow>
             rsubam rr rp (\<lambda>u v. \<exists>(l',r',k')\<in>set ks. rp l' r' k' u v) a b)) (intersect ys)"
begin

inductive IPremise for l r k where
  "rp l r k a b \<Longrightarrow> IPremise l r k (Integrate intersect a) b"
definition isub' where "isub' = rsubf rr IPremise"
definition isub where "isub a b \<longleftrightarrow> isub' (Integrate intersect a) b"
abbreviation esub where "esub \<equiv> dsubda dr dp extension"

theorem IntegratedSoundness: "isub a b \<Longrightarrow> esub a b"
  sorry
theorem IntegratedDecidability: "decides (integrated_test all_rules all_prems intersect measure_t a b) (isub a b)"
  sorry
theorem IntegratedCompleteness: "esub a b \<Longrightarrow> isub a b"
  sorry
theorem DecidabilityOfExtendedSubtyping: "decides (extended_test all_rules all_prems intersect measure_t a b) (esub a b)"
  sorry

end

end
