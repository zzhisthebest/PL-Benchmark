theory Task
  imports Main
begin

datatype 'q tm =
  var_tm nat
| tAbs 'q "'q tm"
| tApp "'q tm" 'q "'q tm"
| tPi 'q "'q tm" "'q tm"
| tUniv nat
| tVoid
| tAbsurd "'q tm"
| tEq 'q "'q tm" "'q tm"
| tJ 'q "'q tm" "'q tm"
| tRefl
| tSig 'q "'q tm" "'q tm"
| tPack 'q "'q tm" "'q tm"
| tLet 'q 'q "'q tm" "'q tm"
| tZero
| tSuc "'q tm"
| tInd 'q "'q tm" "'q tm" "'q tm"
| tNat
| tTT
| tSeq 'q "'q tm" "'q tm"
| tUnit


fun scons where "scons x f 0 = x" | "scons x f (Suc n) = f n"
abbreviation upRen_tm_tm where "upRen_tm_tm f \<equiv> scons 0 (Suc \<circ> f)"

fun ren_tm where
  "ren_tm xitm (var_tm  s) = (var_tm ) (xitm s)"
| "ren_tm xitm (tAbs  s0 s1) = tAbs  s0 ((ren_tm (upRen_tm_tm xitm)) s1)"
| "ren_tm xitm (tApp  s0 s1 s2) = tApp  ((ren_tm xitm) s0) s1 ((ren_tm xitm) s2)"
| "ren_tm xitm (tPi  s0 s1 s2) = tPi  s0 ((ren_tm xitm) s1) ((ren_tm (upRen_tm_tm xitm)) s2)"
| "ren_tm xitm (tUniv  s0) = tUniv  s0"
| "ren_tm xitm (tVoid) = tVoid"
| "ren_tm xitm (tAbsurd  s0) = tAbsurd  ((ren_tm xitm) s0)"
| "ren_tm xitm (tEq  s0 s1 s2) = tEq  s0 ((ren_tm xitm) s1) ((ren_tm xitm) s2)"
| "ren_tm xitm (tJ  s0 s1 s2) = tJ  s0 ((ren_tm xitm) s1) ((ren_tm xitm) s2)"
| "ren_tm xitm (tRefl) = tRefl"
| "ren_tm xitm (tSig  s0 s1 s2) = tSig  s0 ((ren_tm xitm) s1) ((ren_tm (upRen_tm_tm xitm)) s2)"
| "ren_tm xitm (tPack  s0 s1 s2) = tPack  s0 ((ren_tm xitm) s1) ((ren_tm xitm) s2)"
| "ren_tm xitm (tLet  s0 s1 s2 s3) = tLet  s0 s1 ((ren_tm xitm) s2) ((ren_tm (upRen_tm_tm (upRen_tm_tm xitm))) s3)"
| "ren_tm xitm (tZero) = tZero"
| "ren_tm xitm (tSuc  s0) = tSuc  ((ren_tm xitm) s0)"
| "ren_tm xitm (tInd  s0 s1 s2 s3) = tInd  s0 ((ren_tm xitm) s1) ((ren_tm (upRen_tm_tm (upRen_tm_tm xitm))) s2) ((ren_tm xitm) s3)"
| "ren_tm xitm (tNat) = tNat"
| "ren_tm xitm (tTT) = tTT"
| "ren_tm xitm (tSeq  s0 s1 s2) = tSeq  s0 ((ren_tm xitm) s1) ((ren_tm xitm) s2)"
| "ren_tm xitm (tUnit) = tUnit"
abbreviation up_tm_tm where "up_tm_tm f \<equiv> scons (var_tm 0) (ren_tm Suc \<circ> f)"

fun subst_tm where
  "subst_tm sigmatm (var_tm  s) = sigmatm s"
| "subst_tm sigmatm (tAbs  s0 s1) = tAbs  s0 ((subst_tm (up_tm_tm sigmatm)) s1)"
| "subst_tm sigmatm (tApp  s0 s1 s2) = tApp  ((subst_tm sigmatm) s0) s1 ((subst_tm sigmatm) s2)"
| "subst_tm sigmatm (tPi  s0 s1 s2) = tPi  s0 ((subst_tm sigmatm) s1) ((subst_tm (up_tm_tm sigmatm)) s2)"
| "subst_tm sigmatm (tUniv  s0) = tUniv  s0"
| "subst_tm sigmatm (tVoid) = tVoid"
| "subst_tm sigmatm (tAbsurd  s0) = tAbsurd  ((subst_tm sigmatm) s0)"
| "subst_tm sigmatm (tEq  s0 s1 s2) = tEq  s0 ((subst_tm sigmatm) s1) ((subst_tm sigmatm) s2)"
| "subst_tm sigmatm (tJ  s0 s1 s2) = tJ  s0 ((subst_tm sigmatm) s1) ((subst_tm sigmatm) s2)"
| "subst_tm sigmatm (tRefl) = tRefl"
| "subst_tm sigmatm (tSig  s0 s1 s2) = tSig  s0 ((subst_tm sigmatm) s1) ((subst_tm (up_tm_tm sigmatm)) s2)"
| "subst_tm sigmatm (tPack  s0 s1 s2) = tPack  s0 ((subst_tm sigmatm) s1) ((subst_tm sigmatm) s2)"
| "subst_tm sigmatm (tLet  s0 s1 s2 s3) = tLet  s0 s1 ((subst_tm sigmatm) s2) ((subst_tm (up_tm_tm (up_tm_tm sigmatm))) s3)"
| "subst_tm sigmatm (tZero) = tZero"
| "subst_tm sigmatm (tSuc  s0) = tSuc  ((subst_tm sigmatm) s0)"
| "subst_tm sigmatm (tInd  s0 s1 s2 s3) = tInd  s0 ((subst_tm sigmatm) s1) ((subst_tm (up_tm_tm (up_tm_tm sigmatm))) s2) ((subst_tm sigmatm) s3)"
| "subst_tm sigmatm (tNat) = tNat"
| "subst_tm sigmatm (tTT) = tTT"
| "subst_tm sigmatm (tSeq  s0 s1 s2) = tSeq  s0 ((subst_tm sigmatm) s1) ((subst_tm sigmatm) s2)"
| "subst_tm sigmatm (tUnit) = tUnit"

type_synonym 'q econtext = "'q list"
type_synonym 'q dctx = "('q \<times> 'q tm) list"

locale calculus =
  fixes meet join :: "'q \<Rightarrow> 'q \<Rightarrow> 'q"
    and T_eqb :: "'q \<Rightarrow> 'q \<Rightarrow> bool"
  assumes meet_commutative: "meet a b = meet b a"
    and meet_associative: "meet (meet a b) c = meet a (meet b c)"
    and meet_absorptive: "meet a (join a b) = a"
    and meet_idempotent: "meet a a = a"
    and join_commutative: "join a b = join b a"
    and join_associative: "join (join a b) c = join a (join b c)"
    and join_absorptive: "join a (meet a b) = a"
    and join_idempotent: "join a a = a"
    and T_eqdec: "T_eqb a b \<longleftrightarrow> a = b"
begin

definition elookup where "elookup i xi l \<longleftrightarrow> i < length xi \<and> xi ! i = l"
definition c2e where "c2e g = map fst g"

inductive Par :: "'q tm \<Rightarrow> 'q tm \<Rightarrow> bool" where
  P_Var: "Par (var_tm i) (var_tm i)"
| P_Univ: "Par (tUniv n) (tUniv n)"
| P_Pi: "(Par A0 A1) \<Longrightarrow> (Par B0 B1) \<Longrightarrow> Par (tPi l0 A0 B0) (tPi l0 A1 B1)"
| P_Abs: "(Par a0 a1) \<Longrightarrow> Par (tAbs l0 a0) (tAbs l0 a1)"
| P_App: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> Par (tApp a0 l0 b0) (tApp a1 l0 b1)"
| P_AppAbs: "(Par a a0) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> Par (tApp (tAbs l0 a) l0 b0) (subst_tm (scons b1 var_tm) a0)"
| P_Void: "Par tVoid tVoid"
| P_Absurd: "(Par a b) \<Longrightarrow> Par (tAbsurd a) (tAbsurd b)"
| P_Refl: "Par tRefl tRefl"
| P_Eq: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> Par (tEq l0 a0 b0) (tEq l0 a1 b1)"
| P_J: "(Par t0 t1) \<Longrightarrow> (Par p0 p1) \<Longrightarrow> Par (tJ lp t0 p0) (tJ lp t1 p1)"
| P_JRefl: "(Par t0 t1) \<Longrightarrow> Par (tJ lp t0 tRefl) t1"
| P_Sig: "(Par A0 A1) \<Longrightarrow> (Par B0 B1) \<Longrightarrow> Par (tSig l A0 B0) (tSig l A1 B1)"
| P_Pack: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> Par (tPack l a0 b0) (tPack l a1 b1)"
| P_Let: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> Par (tLet l0 l1 a0 b0) (tLet l0 l1 a1 b1)"
| P_LetPack: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> (Par c0 c1) \<Longrightarrow> Par (tLet l0 l1 (tPack l0 a0 b0) c0) (subst_tm (scons b1 (scons a1 var_tm)) c1)"
| P_Zero: "Par tZero tZero"
| P_Suc: "(Par a b) \<Longrightarrow> Par (tSuc a) (tSuc b)"
| P_Ind: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> (Par c0 c1) \<Longrightarrow> Par (tInd l a0 b0 c0) (tInd l a1 b1 c1)"
| P_IndZero: "(Par a0 a1) \<Longrightarrow> Par (tInd l a0 b tZero) a1"
| P_IndSuc: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> (Par c0 c1) \<Longrightarrow> Par (tInd l a0 b0 (tSuc c0)) (subst_tm (scons (tInd l a1 b1 c1) (scons c1 var_tm)) b1)"
| P_Nat: "Par tNat tNat"
| P_TT: "Par tTT tTT"
| P_Seq: "(Par a0 a1) \<Longrightarrow> (Par b0 b1) \<Longrightarrow> Par (tSeq l a0 b0) (tSeq l a1 b1)"
| P_SeqTT: "(Par b0 b1) \<Longrightarrow> Par (tSeq l tTT b0) b1"
| P_Unit: "Par tUnit tUnit"


inductive IOk :: "'q econtext \<Rightarrow> 'q \<Rightarrow> 'q tm \<Rightarrow> bool" where
  IO_Var: "(elookup i xi l0) \<Longrightarrow> ((meet l0 l) = l0) \<Longrightarrow> IOk xi l (var_tm i)"
| IO_Univ: "IOk xi l (tUniv i)"
| IO_Pi: "(IOk xi l A) \<Longrightarrow> (IOk (l0 # xi) l B) \<Longrightarrow> IOk xi l (tPi l0 A B)"
| IO_Abs: "(IOk (l0 # xi) l a) \<Longrightarrow> IOk xi l (tAbs l0 a)"
| IO_App: "(IOk xi l a) \<Longrightarrow> (IOk xi l0 b) \<Longrightarrow> IOk xi l (tApp a l0 b)"
| IO_Void: "IOk xi l tVoid"
| IO_Absurd: "(IOk xi l0 a) \<Longrightarrow> IOk xi l (tAbsurd a)"
| IO_Refl: "IOk xi l tRefl"
| IO_Eq: "((meet l0 l) = l0) \<Longrightarrow> (IOk xi l0 a) \<Longrightarrow> (IOk xi l0 b) \<Longrightarrow> IOk xi l (tEq l0 a b)"
| IO_J: "((meet lp l) = lp) \<Longrightarrow> (IOk xi l t) \<Longrightarrow> (IOk xi lp p) \<Longrightarrow> IOk xi l (tJ lp t p)"
| IO_Sig: "(IOk xi l A) \<Longrightarrow> (IOk (l0 # xi) l B) \<Longrightarrow> IOk xi l (tSig l0 A B)"
| IO_Pack: "(IOk xi l0 a) \<Longrightarrow> (IOk xi l b) \<Longrightarrow> IOk xi l (tPack l0 a b)"
| IO_Let: "((meet l1 l) = l1) \<Longrightarrow> (IOk xi l1 a) \<Longrightarrow> (IOk (l1 # (l0 # xi)) l b) \<Longrightarrow> IOk xi l (tLet l0 l1 a b)"
| IO_Zero: "IOk xi l tZero"
| IO_Suc: "(IOk xi l a) \<Longrightarrow> IOk xi l (tSuc a)"
| IO_Ind: "((meet l0 l) = l0) \<Longrightarrow> (IOk xi l0 a) \<Longrightarrow> (IOk (l0 # (l0 # xi)) l0 b) \<Longrightarrow> (IOk xi l0 c) \<Longrightarrow> IOk xi l (tInd l0 a b c)"
| IO_Nat: "IOk xi l tNat"
| IO_Unit: "IOk xi l tUnit"
| IO_TT: "IOk xi l tTT"
| IO_Seq: "((meet l0 l) = l0) \<Longrightarrow> (IOk xi l0 a) \<Longrightarrow> (IOk xi l b) \<Longrightarrow> IOk xi l (tSeq l0 a b)"


inductive IEq :: "'q econtext \<Rightarrow> 'q \<Rightarrow> 'q tm \<Rightarrow> 'q tm \<Rightarrow> bool" and GIEq :: "'q econtext \<Rightarrow> 'q \<Rightarrow> 'q \<Rightarrow> 'q tm \<Rightarrow> 'q tm \<Rightarrow> bool" where
  I_Var: "(elookup i xi l0) \<Longrightarrow> ((meet l0 l) = l0) \<Longrightarrow> IEq xi l (var_tm i) (var_tm i)"
| I_Univ: "IEq xi l (tUniv i) (tUniv i)"
| I_Pi: "(IEq xi l A0 A1) \<Longrightarrow> (IEq (l0 # xi) l B0 B1) \<Longrightarrow> IEq xi l (tPi l0 A0 B0) (tPi l0 A1 B1)"
| I_Abs: "(IEq (l0 # xi) l a0 a1) \<Longrightarrow> IEq xi l (tAbs l0 a0) (tAbs l0 a1)"
| I_App: "(IEq xi l a0 a1) \<Longrightarrow> (GIEq xi l l0 b0 b1) \<Longrightarrow> IEq xi l (tApp a0 l0 b0) (tApp a1 l0 b1)"
| I_Void: "IEq xi l tVoid tVoid"
| I_Absurd: "IEq xi l (tAbsurd a) (tAbsurd b)"
| I_Refl: "IEq xi l tRefl tRefl"
| I_Eq: "((meet l0 l) = l0) \<Longrightarrow> (IEq xi l a0 a1) \<Longrightarrow> (IEq xi l b0 b1) \<Longrightarrow> IEq xi l (tEq l0 a0 b0) (tEq l0 a1 b1)"
| I_J: "((meet lp l) = lp) \<Longrightarrow> (IEq xi l t0 t1) \<Longrightarrow> (IEq xi l p0 p1) \<Longrightarrow> IEq xi l (tJ lp t0 p0) (tJ lp t1 p1)"
| I_Sig: "(IEq xi l A0 A1) \<Longrightarrow> (IEq (l0 # xi) l B0 B1) \<Longrightarrow> IEq xi l (tSig l0 A0 B0) (tSig l0 A1 B1)"
| I_Pack: "(GIEq xi l l0 a0 a1) \<Longrightarrow> (IEq xi l b0 b1) \<Longrightarrow> IEq xi l (tPack l0 a0 b0) (tPack l0 a1 b1)"
| I_Let: "((meet l1 l) = l1) \<Longrightarrow> (IEq xi l a0 a1) \<Longrightarrow> (IEq (l1 # (l0 # xi)) l b0 b1) \<Longrightarrow> IEq xi l (tLet l0 l1 a0 b0) (tLet l0 l1 a1 b1)"
| I_Zero: "IEq xi l tZero tZero"
| I_Suc: "(IEq xi l a0 a1) \<Longrightarrow> IEq xi l (tSuc a0) (tSuc a1)"
| I_Ind: "((meet l0 l) = l0) \<Longrightarrow> (IEq xi l a0 a1) \<Longrightarrow> (IEq (l0 # (l0 # xi)) l b0 b1) \<Longrightarrow> (IEq xi l c0 c1) \<Longrightarrow> IEq xi l (tInd l0 a0 b0 c0) (tInd l0 a1 b1 c1)"
| I_Nat: "IEq xi l tNat tNat"
| I_Unit: "IEq xi l tUnit tUnit"
| I_TT: "IEq xi l tTT tTT"
| I_Seq: "((meet l0 l) = l0) \<Longrightarrow> (IEq xi l a0 a1) \<Longrightarrow> (IEq xi l b0 b1) \<Longrightarrow> IEq xi l (tSeq l0 a0 b0) (tSeq l0 a1 b1)"
| GI_Dist: "((meet l0 l) = l0) \<Longrightarrow> (IEq xi l A B) \<Longrightarrow> GIEq xi l l0 A B"
| GI_InDist: "(\<not> ((meet l0 l) = l0)) \<Longrightarrow> GIEq xi l l0 A B"


inductive lookup :: "nat \<Rightarrow> 'q dctx \<Rightarrow> 'q \<Rightarrow> 'q tm \<Rightarrow> bool" where
  here: "lookup 0 ((l, A) # gam) l (ren_tm Suc A)"
| there: "(lookup n gam l A) \<Longrightarrow> lookup (Suc n) (B # gam) l (ren_tm Suc A)"


definition iok_ren_ok where
 "iok_ren_ok r xi d \<longleftrightarrow> (\<forall>i l. elookup i xi l \<longrightarrow> (\<exists>l0. elookup (r i) d l0 \<and> meet l0 l = l0))"
definition iok_subst_ok where
 "iok_subst_ok s xi d \<longleftrightarrow> (\<forall>i l. elookup i xi l \<longrightarrow> IOk d l (s i))"
definition lookup_good_renaming where
 "lookup_good_renaming r g d \<longleftrightarrow>
    (\<forall>i l A. lookup i g l A \<longrightarrow> (\<exists>l0. lookup (r i) d l0 (ren_tm r A) \<and> meet l0 l = l0))"
definition iconv where
 "iconv xi l a b \<longleftrightarrow> (\<exists>c0 c1. Par\<^sup>*\<^sup>* a c0 \<and> Par\<^sup>*\<^sup>* b c1 \<and> IEq xi l c0 c1)"
definition conv where "conv xi a b \<longleftrightarrow> (\<exists>l. iconv xi l a b)"

inductive Wt :: "'q dctx \<Rightarrow> 'q \<Rightarrow> 'q tm \<Rightarrow> 'q tm \<Rightarrow> bool" and Wff :: "'q dctx \<Rightarrow> bool" where
  T_Var: "(Wff gam) \<Longrightarrow> (lookup i gam l0 A) \<Longrightarrow> ((meet l0 l) = l0) \<Longrightarrow> Wt gam l (var_tm i) A"
| T_Pi: "(Wt gam l A (tUniv i)) \<Longrightarrow> (Wt ((l0, A) # gam) l B (tUniv j)) \<Longrightarrow> Wt gam l (tPi l0 A B) (tUniv (max i j))"
| T_Abs: "(Wt gam l1 (tPi l0 A B) (tUniv i)) \<Longrightarrow> (Wt ((l0, A) # gam) l a B) \<Longrightarrow> Wt gam l (tAbs l0 a) (tPi l0 A B)"
| T_App: "(Wt gam l a (tPi l0 A B)) \<Longrightarrow> (Wt gam l0 b A) \<Longrightarrow> Wt gam l (tApp a l0 b) (subst_tm (scons b var_tm) B)"
| T_Conv: "(Wt gam l a A) \<Longrightarrow> (Wt gam l0 B (tUniv i)) \<Longrightarrow> (conv (c2e gam) A B) \<Longrightarrow> Wt gam l a B"
| T_Zero: "(Wff gam) \<Longrightarrow> Wt gam l tZero tNat"
| T_Suc: "(Wt gam l a tNat) \<Longrightarrow> Wt gam l (tSuc a) tNat"
| T_Ind: "((meet l0 l) = l0) \<Longrightarrow> (Wt ((l0, tNat) # gam) lA A (tUniv i)) \<Longrightarrow> (Wt gam l0 a (subst_tm (scons tZero var_tm) A)) \<Longrightarrow> (Wt ((l0, A) # ((l0, tNat) # gam)) l0 b (ren_tm Suc (subst_tm (scons (tSuc (var_tm 0)) (comp var_tm Suc)) A))) \<Longrightarrow> (Wt gam l0 c tNat) \<Longrightarrow> Wt gam l (tInd l0 a b c) (subst_tm (scons c var_tm) A)"
| T_Nat: "(Wff gam) \<Longrightarrow> Wt gam l tNat (tUniv i)"
| T_Univ: "(Wff gam) \<Longrightarrow> Wt gam l (tUniv i) (tUniv (Suc i))"
| T_Void: "(Wff gam) \<Longrightarrow> Wt gam l tVoid (tUniv i)"
| T_Absurd: "(Wt gam l0 a tVoid) \<Longrightarrow> (Wt gam l1 A (tUniv i)) \<Longrightarrow> Wt gam l (tAbsurd a) A"
| T_Refl: "(Wt gam l0 a A) \<Longrightarrow> Wt gam l tRefl (tEq l0 a a)"
| T_Eq: "((meet l0 l) = l0) \<Longrightarrow> (Wt gam l0 a A) \<Longrightarrow> (Wt gam l0 b A) \<Longrightarrow> Wt gam l (tEq l0 a b) (tUniv i)"
| T_J: "((meet l1 l0) = l1) \<Longrightarrow> ((meet lp l) = lp) \<Longrightarrow> (Wt gam l1 a A) \<Longrightarrow> (Wt gam l1 b A) \<Longrightarrow> (Wt gam lT A (tUniv j)) \<Longrightarrow> (Wt gam lp p (tEq l0 a b)) \<Longrightarrow> (Wt ((lp, (tEq l0 (ren_tm Suc a) (var_tm 0))) # ((l1, A) # gam)) l0 C (tUniv i)) \<Longrightarrow> (Wt gam l t (subst_tm (scons tRefl (scons a var_tm)) C)) \<Longrightarrow> Wt gam l (tJ lp t p) (subst_tm (scons p (scons b var_tm)) C)"
| T_Sig: "(Wt gam l A (tUniv i)) \<Longrightarrow> (Wt ((l0, A) # gam) l B (tUniv j)) \<Longrightarrow> Wt gam l (tSig l0 A B) (tUniv (max i j))"
| T_Pack: "(Wt gam l0 a A) \<Longrightarrow> (Wt gam l b (subst_tm (scons a var_tm) B)) \<Longrightarrow> (Wt gam lT (tSig l0 A B) (tUniv i)) \<Longrightarrow> Wt gam l (tPack l0 a b) (tSig l0 A B)"
| T_Let: "((meet lp l) = lp) \<Longrightarrow> (Wt gam lT A (tUniv j)) \<Longrightarrow> (Wt ((l0, A) # gam) lT B (tUniv k)) \<Longrightarrow> (Wt gam lp a (tSig l0 A B)) \<Longrightarrow> (Wt ((lp, B) # ((l0, A) # gam)) l b (subst_tm (scons (tPack l0 (var_tm 1) (var_tm 0)) (comp var_tm (comp Suc Suc))) C)) \<Longrightarrow> (Wt ((lp, (tSig l0 A B)) # gam) lT C (tUniv i)) \<Longrightarrow> Wt gam l (tLet l0 lp a b) (subst_tm (scons a var_tm) C)"
| T_TT: "(Wff gam) \<Longrightarrow> Wt gam l tTT tUnit"
| T_Unit: "(Wff gam) \<Longrightarrow> Wt gam l tUnit (tUniv i)"
| T_Seq: "((meet l0 l) = l0) \<Longrightarrow> (Wt gam l0 a tUnit) \<Longrightarrow> (Wt gam l b (subst_tm (scons tTT var_tm) C)) \<Longrightarrow> (Wt ((l0, tUnit) # gam) lC C (tUniv i)) \<Longrightarrow> Wt gam l (tSeq l0 a b) (subst_tm (scons a var_tm) C)"
| Wff_nil: "Wff []"
| Wff_cons: "(Wff gam) \<Longrightarrow> (Wt gam l A (tUniv i)) \<Longrightarrow> Wff ((l0, A) # gam)"


theorem consistency:
  "\<not> Wt [] l a tVoid"
  sorry

end
end
