theory Task
  imports Main "HOL-Library.Finite_Map"
begin
datatype expr =
  EBVar nat
| EFVar string
| EGVar string
| EUnitT
| EBool bool
| EProd expr expr
| ESum bool expr expr
| EPi bool expr expr
| EUnitV
| ELit bool
| EAbs bool expr expr
| EApp expr expr
| ELet expr expr
| EIte bool expr expr expr
| EPair expr expr
| EProj bool expr
| EInj bool bool expr expr
| ECase bool expr expr expr
| EFold string expr
| EUnfold string expr
| ESec expr
| ETape expr
| EMux expr expr expr
| EBoxedLit bool
| EBoxedInj bool expr expr


type_synonym lexpr = "bool \<times> expr"

datatype gdef =
  DADT expr
| DFun lexpr expr
| DOADT expr expr


type_synonym gctx = "(string, gdef) fmap"
type_synonym tctx = "(string, lexpr) fmap"

fun open_rec where
  "open_rec k s (EBVar n) = (if k = n then s else EBVar n)"
| "open_rec k s (EProd t1 t2) = (EProd (open_rec k s t1) (open_rec k s t2))"
| "open_rec k s (ESum l t1 t2) = (ESum l (open_rec k s t1) (open_rec k s t2))"
| "open_rec k s (EPi l t1 t2) = (EPi l (open_rec k s t1) (open_rec (Suc k) s t2))"
| "open_rec k s (EAbs l t e0) = (EAbs l (open_rec k s t) (open_rec (Suc k) s e0))"
| "open_rec k s (EApp e1 e2) = (EApp (open_rec k s e1) (open_rec k s e2))"
| "open_rec k s (ELet e1 e2) = (ELet (open_rec k s e1) (open_rec (Suc k) s e2))"
| "open_rec k s (EIte l e0 e1 e2) = (EIte l (open_rec k s e0) (open_rec k s e1) (open_rec k s e2))"
| "open_rec k s (EPair e1 e2) = (EPair (open_rec k s e1) (open_rec k s e2))"
| "open_rec k s (EProj b e0) = (EProj b (open_rec k s e0))"
| "open_rec k s (EInj l b t e0) = (EInj l b (open_rec k s t) (open_rec k s e0))"
| "open_rec k s (ECase l e0 e1 e2) = (ECase l (open_rec k s e0) (open_rec (Suc k) s e1) (open_rec (Suc k) s e2))"
| "open_rec k s (EFold X e0) = (EFold X (open_rec k s e0))"
| "open_rec k s (EUnfold X e0) = (EUnfold X (open_rec k s e0))"
| "open_rec k s (ESec e0) = (ESec (open_rec k s e0))"
| "open_rec k s (ETape e0) = (ETape (open_rec k s e0))"
| "open_rec k s (EMux e0 e1 e2) = (EMux (open_rec k s e0) (open_rec k s e1) (open_rec k s e2))"
| "open_rec k s e = e"
abbreviation open_term where "open_term s e \<equiv> open_rec 0 s e"

inductive otval :: "expr \<Rightarrow> bool" where
  OVUnitT: "otval EUnitT"
| OVOBool: "otval (EBool True)"
| OVProd: "(otval w1) \<Longrightarrow> (otval w2) \<Longrightarrow> otval (EProd w1 w2)"
| OVOSum: "(otval w1) \<Longrightarrow> (otval w2) \<Longrightarrow> otval (ESum True w1 w2)"

inductive oval :: "expr \<Rightarrow> bool" where
  OVUnitV: "oval EUnitV"
| OVBoxedLit: "oval (EBoxedLit b)"
| OVPair: "(oval v1) \<Longrightarrow> (oval v2) \<Longrightarrow> oval (EPair v1 v2)"
| OVBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> oval (EBoxedInj b w v)"

inductive indistinguishable :: "expr \<Rightarrow> expr \<Rightarrow> bool" where
  IBVar: "indistinguishable (EBVar k) (EBVar k)"
| IFVar: "indistinguishable (EFVar x) (EFVar x)"
| IGVar: "indistinguishable (EGVar x) (EGVar x)"
| IPi: "(indistinguishable t1 t1') \<Longrightarrow> (indistinguishable t2 t2') \<Longrightarrow> indistinguishable (EPi l t1 t2) (EPi l t1' t2')"
| IAbs: "(indistinguishable t t') \<Longrightarrow> (indistinguishable e e') \<Longrightarrow> indistinguishable (EAbs l t e) (EAbs l t' e')"
| IApp: "(indistinguishable e1 e1') \<Longrightarrow> (indistinguishable e2 e2') \<Longrightarrow> indistinguishable (EApp e1 e2) (EApp e1' e2')"
| ILet: "(indistinguishable e1 e1') \<Longrightarrow> (indistinguishable e2 e2') \<Longrightarrow> indistinguishable (ELet e1 e2) (ELet e1' e2')"
| IUnitT: "indistinguishable EUnitT EUnitT"
| IUnitV: "indistinguishable EUnitV EUnitV"
| IBool: "indistinguishable (EBool l) (EBool l)"
| ILit: "indistinguishable (ELit b) (ELit b)"
| ISec: "(indistinguishable e e') \<Longrightarrow> indistinguishable (ESec e) (ESec e')"
| IIte: "(indistinguishable e0 e0') \<Longrightarrow> (indistinguishable e1 e1') \<Longrightarrow> (indistinguishable e2 e2') \<Longrightarrow> indistinguishable (EIte l e0 e1 e2) (EIte l e0' e1' e2')"
| IProd: "(indistinguishable t1 t1') \<Longrightarrow> (indistinguishable t2 t2') \<Longrightarrow> indistinguishable (EProd t1 t2) (EProd t1' t2')"
| IPair: "(indistinguishable e1 e1') \<Longrightarrow> (indistinguishable e2 e2') \<Longrightarrow> indistinguishable (EPair e1 e2) (EPair e1' e2')"
| IProj: "(indistinguishable e e') \<Longrightarrow> indistinguishable (EProj b e) (EProj b e')"
| ISum: "(indistinguishable t1 t1') \<Longrightarrow> (indistinguishable t2 t2') \<Longrightarrow> indistinguishable (ESum l t1 t2) (ESum l t1' t2')"
| IInj: "(indistinguishable t t') \<Longrightarrow> (indistinguishable e e') \<Longrightarrow> indistinguishable (EInj l b t e) (EInj l b t' e')"
| ICase: "(indistinguishable e0 e0') \<Longrightarrow> (indistinguishable e1 e1') \<Longrightarrow> (indistinguishable e2 e2') \<Longrightarrow> indistinguishable (ECase l e0 e1 e2) (ECase l e0' e1' e2')"
| IFold: "(indistinguishable e e') \<Longrightarrow> indistinguishable (EFold X e) (EFold X e')"
| IUnfold: "(indistinguishable e e') \<Longrightarrow> indistinguishable (EUnfold X e) (EUnfold X e')"
| ITape: "(indistinguishable e e') \<Longrightarrow> indistinguishable (ETape e) (ETape e')"
| IMux: "(indistinguishable e0 e0') \<Longrightarrow> (indistinguishable e1 e1') \<Longrightarrow> (indistinguishable e2 e2') \<Longrightarrow> indistinguishable (EMux e0 e1 e2) (EMux e0' e1' e2')"
| IBoxedLit: "indistinguishable (EBoxedLit b) (EBoxedLit b')"
| IBoxedInj: "indistinguishable (EBoxedInj b t e) (EBoxedInj b' t e')"

inductive lc :: "expr \<Rightarrow> bool" where
  LCFVar: "lc (EFVar x)"
| LCGVar: "lc (EGVar x)"
| LCPi: "(\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (lc (open_term (EFVar x) t2))) \<Longrightarrow> (lc t1) \<Longrightarrow> lc (EPi l t1 t2)"
| LCAbs: "(\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (lc (open_term (EFVar x) e))) \<Longrightarrow> (lc t) \<Longrightarrow> lc (EAbs l t e)"
| LCLet: "(\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (lc (open_term (EFVar x) e2))) \<Longrightarrow> (lc e1) \<Longrightarrow> lc (ELet e1 e2)"
| LCCase: "(\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (lc (open_term (EFVar x) e1))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (lc (open_term (EFVar x) e2))) \<Longrightarrow> (lc e0) \<Longrightarrow> lc (ECase l e0 e1 e2)"
| LCUnitT: "lc EUnitT"
| LCUnitV: "lc EUnitV"
| LCBool: "lc (EBool l)"
| LCApp: "(lc e1) \<Longrightarrow> (lc e2) \<Longrightarrow> lc (EApp e1 e2)"
| LCLit: "lc (ELit b)"
| LCSec: "(lc e) \<Longrightarrow> lc (ESec e)"
| LCIte: "(lc e0) \<Longrightarrow> (lc e1) \<Longrightarrow> (lc e2) \<Longrightarrow> lc (EIte l e0 e1 e2)"
| LCProd: "(lc t1) \<Longrightarrow> (lc t2) \<Longrightarrow> lc (EProd t1 t2)"
| LCPair: "(lc e1) \<Longrightarrow> (lc e2) \<Longrightarrow> lc (EPair e1 e2)"
| LCProj: "(lc e) \<Longrightarrow> lc (EProj b e)"
| LCSum: "(lc t1) \<Longrightarrow> (lc t2) \<Longrightarrow> lc (ESum l t1 t2)"
| LCInj: "(lc t) \<Longrightarrow> (lc e) \<Longrightarrow> lc (EInj l b t e)"
| LCFold: "(lc e) \<Longrightarrow> lc (EFold X e)"
| LCUnfold: "(lc e) \<Longrightarrow> lc (EUnfold X e)"
| LCTape: "(lc e) \<Longrightarrow> lc (ETape e)"
| LCMux: "(lc e0) \<Longrightarrow> (lc e1) \<Longrightarrow> (lc e2) \<Longrightarrow> lc (EMux e0 e1 e2)"
| LCBoxedLit: "lc (EBoxedLit b)"
| LCBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> lc (EBoxedInj b w v)"

inductive wval :: "expr \<Rightarrow> bool" where
  WUnitV: "wval EUnitV"
| WLit: "wval (ELit b)"
| WPair: "(wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> wval (EPair v1 v2)"
| WAbs: "wval (EAbs l t e)"
| WInj: "(wval v) \<Longrightarrow> wval (EInj False b t v)"
| WFold: "(wval v) \<Longrightarrow> wval (EFold X v)"
| WBoxedLit: "wval (EBoxedLit b)"
| WBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> wval (EBoxedInj b w v)"
| WIf: "(wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> wval (EIte True (EBoxedLit b) v1 v2)"

inductive woval :: "expr \<Rightarrow> bool" where
  OWUnitV: "woval EUnitV"
| OWBoxedLit: "woval (EBoxedLit b)"
| OWPair: "(woval v1) \<Longrightarrow> (woval v2) \<Longrightarrow> woval (EPair v1 v2)"
| OWBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> woval (EBoxedInj b w v)"
| OWIf: "(woval v1) \<Longrightarrow> (woval v2) \<Longrightarrow> woval (EIte True (EBoxedLit b) v1 v2)"

inductive ovalty :: "expr \<Rightarrow> expr \<Rightarrow> bool" where
  OTUnit: "ovalty EUnitV EUnitT"
| OTOBool: "ovalty (EBoxedLit b) (EBool True)"
| OTProd: "(ovalty v1 w1) \<Longrightarrow> (ovalty v2 w2) \<Longrightarrow> ovalty (EPair v1 v2) (EProd w1 w2)"
| OTOSum: "(ovalty v (if b then w1 else w2)) \<Longrightarrow> (otval (if b then w2 else w1)) \<Longrightarrow> ovalty (EBoxedInj b (ESum True w1 w2) v) (ESum True w1 w2)"

inductive ectx :: "(expr \<Rightarrow> expr) \<Rightarrow> bool" where
  CtxProd1: "ectx (\<lambda>t1. (EProd t1 t2))"
| CtxProd2: "(otval w1) \<Longrightarrow> ectx (\<lambda>t2. (EProd w1 t2))"
| CtxOSum1: "ectx (\<lambda>t1. (ESum True t1 t2))"
| CtxOSum2: "(otval w1) \<Longrightarrow> ectx (\<lambda>t2. (ESum True w1 t2))"
| CtxApp1: "(wval v2) \<Longrightarrow> ectx (\<lambda>e1. (EApp e1 v2))"
| CtxApp2: "ectx (\<lambda>e2. (EApp e1 e2))"
| CtxLet: "ectx (\<lambda>e1. (ELet e1 e2))"
| CtxSec: "ectx (\<lambda>e. (ESec e))"
| CtxIf: "ectx (\<lambda>e0. (EIte False e0 e1 e2))"
| CtxOIf1: "ectx (\<lambda>e0. (EIte True e0 e1 e2))"
| CtxOIf2: "(wval v0) \<Longrightarrow> ectx (\<lambda>e1. (EIte True v0 e1 e2))"
| CtxOIf3: "(wval v0) \<Longrightarrow> (wval v1) \<Longrightarrow> ectx (\<lambda>e2. (EIte True v0 v1 e2))"
| CtxPair1: "ectx (\<lambda>e1. (EPair e1 e2))"
| CtxPair2: "(wval v1) \<Longrightarrow> ectx (\<lambda>e2. (EPair v1 e2))"
| CtxProj: "ectx (\<lambda>e. (EProj b e))"
| CtxInj: "ectx (\<lambda>e. (EInj False b t e))"
| CtxOInj1: "ectx (\<lambda>t. (EInj True b t e))"
| CtxOInj2: "(otval w) \<Longrightarrow> ectx (\<lambda>e. (EInj True b w e))"
| CtxCase: "ectx (\<lambda>e0. (ECase False e0 e1 e2))"
| CtxOCase: "ectx (\<lambda>e0. (ECase True e0 e1 e2))"
| CtxFold: "ectx (\<lambda>e. (EFold X e))"
| CtxUnfold: "ectx (\<lambda>e. (EUnfold X e))"
| CtxTape: "ectx (\<lambda>e. (ETape e))"
| CtxMux1: "ectx (\<lambda>e0. (EMux e0 e1 e2))"
| CtxMux2: "(wval v0) \<Longrightarrow> ectx (\<lambda>e1. (EMux v0 e1 e2))"
| CtxMux3: "(wval v0) \<Longrightarrow> (wval v1) \<Longrightarrow> ectx (\<lambda>e2. (EMux v0 v1 e2))"

inductive lectx :: "(expr \<Rightarrow> expr) \<Rightarrow> bool" where
  LCtxApp: "(wval v2) \<Longrightarrow> lectx (\<lambda>e1. (EApp e1 v2))"
| LCtxSec: "lectx (\<lambda>e. (ESec e))"
| LCtxIf: "lectx (\<lambda>e0. (EIte False e0 e1 e2))"
| LCtxProj: "lectx (\<lambda>e. (EProj b e))"
| LCtxCase: "lectx (\<lambda>e0. (ECase False e0 e1 e2))"
| LCtxUnfold: "lectx (\<lambda>e. (EUnfold X e))"

inductive step :: "gctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  SApp: "(wval v) \<Longrightarrow> step sigm (EApp (EAbs l t e) v) (open_term v e)"
| SLet: "(wval v) \<Longrightarrow> step sigm (ELet v e) (open_term v e)"
| SIf: "step sigm (EIte False (ELit b) e1 e2) (if b then e1 else e2)"
| SCase: "(wval v) \<Longrightarrow> step sigm (ECase False (EInj False b t v) e1 e2) (if b then (open_term v e1) else (open_term v e2))"
| SProj: "(wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> step sigm (EProj b (EPair v1 v2)) (if b then v1 else v2)"
| SUnfold: "(wval v) \<Longrightarrow> step sigm (EUnfold X (EFold X' v)) v"
| SFun: "((fmlookup sigm x) = (Some (DFun T e))) \<Longrightarrow> step sigm (EGVar x) e"
| SOADT: "(wval v) \<Longrightarrow> ((fmlookup sigm X) = (Some (DOADT t' t))) \<Longrightarrow> step sigm (EApp (EGVar X) v) (open_term v t)"
| SSec: "step sigm (ESec (ELit b)) (EBoxedLit b)"
| SOInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> step sigm (EInj True b w v) (EBoxedInj b w v)"
| SMux: "(wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> step sigm (EMux (EBoxedLit b) v1 v2) (if b then v1 else v2)"
| SOCase: "(oval v) \<Longrightarrow> (ovalty v1 w1) \<Longrightarrow> (ovalty v2 w2) \<Longrightarrow> step sigm (ECase True (EBoxedInj b (ESum True w1 w2) v) e1 e2) (EIte True (EBoxedLit b) (if b then (open_term v e1) else (open_term v1 e1)) (if b then (open_term v2 e2) else (open_term v e2)))"
| STapeOIf: "(woval v1) \<Longrightarrow> (woval v2) \<Longrightarrow> step sigm (ETape (EIte True (EBoxedLit b) v1 v2)) (EMux (EBoxedLit b) (ETape v1) (ETape v2))"
| STapePair: "(woval v1) \<Longrightarrow> (woval v2) \<Longrightarrow> step sigm (ETape (EPair v1 v2)) (EPair (ETape v1) (ETape v2))"
| STapeUnitV: "step sigm (ETape EUnitV) EUnitV"
| STapeBoxedLit: "step sigm (ETape (EBoxedLit b)) (EBoxedLit b)"
| STapeBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> step sigm (ETape (EBoxedInj b w v)) (EBoxedInj b w v)"
| SOIf: "(lectx ct) \<Longrightarrow> (wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> step sigm (ct (EIte True (EBoxedLit b) v1 v2)) (EIte True (EBoxedLit b) (ct v1) (ct v2))"
| SCtx: "(ectx ct) \<Longrightarrow> (step sigm e e') \<Longrightarrow> step sigm (ct e) (ct e')"

datatype kind =
  KAny
| KPublic
| KObliv
| KMixed


fun kind_join where
  "kind_join KAny q = q"
| "kind_join q KAny = q"
| "kind_join KPublic KObliv = KMixed"
| "kind_join KObliv KPublic = KMixed"
| "kind_join KMixed q = KMixed"
| "kind_join q KMixed = KMixed"
| "kind_join p q = p"

definition kind_le where "kind_le p q \<longleftrightarrow> q = kind_join p q"

inductive pared :: "gctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  RApp: "(pared sigm e1 e1') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (pared sigm (open_term (EFVar x) e2) (open_term (EFVar x) e2'))) \<Longrightarrow> (lc t) \<Longrightarrow> pared sigm (EApp (EAbs l t e2) e1) (open_term e1' e2')"
| RFun: "((fmlookup sigm x) = (Some (DFun T e))) \<Longrightarrow> pared sigm (EGVar x) e"
| ROADT: "((fmlookup sigm X) = (Some (DOADT t' t))) \<Longrightarrow> (pared sigm e e') \<Longrightarrow> pared sigm (EApp (EGVar X) e) (open_term e' t)"
| RLet: "(pared sigm e1 e1') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (pared sigm (open_term (EFVar x) e2) (open_term (EFVar x) e2'))) \<Longrightarrow> pared sigm (ELet e1 e2) (open_term e1' e2')"
| RProj: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EProj b (EPair e1 e2)) (if b then e1' else e2')"
| RFold: "(pared sigm e e') \<Longrightarrow> pared sigm (EUnfold X (EFold X' e)) e'"
| RIf: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EIte False (ELit b) e1 e2) (if b then e1' else e2')"
| RCase: "(pared sigm e0 e0') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (pared sigm (open_term (EFVar x) e1) (open_term (EFVar x) e1'))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (pared sigm (open_term (EFVar x) e2) (open_term (EFVar x) e2'))) \<Longrightarrow> (lc t) \<Longrightarrow> pared sigm (ECase False (EInj False b t e0) e1 e2) (if b then (open_term e0' e1') else (open_term e0' e2'))"
| RMux: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EMux (EBoxedLit b) e1 e2) (if b then e1' else e2')"
| RSec: "pared sigm (ESec (ELit b)) (EBoxedLit b)"
| ROInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> pared sigm (EInj True b w v) (EBoxedInj b w v)"
| ROIf: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EIte True (EBoxedLit b) e1 e2) (if b then e1' else e2')"
| ROCase: "(oval v) \<Longrightarrow> (ovalty v1 w1) \<Longrightarrow> (ovalty v2 w2) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (pared sigm (open_term (EFVar x) e1) (open_term (EFVar x) e1'))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (pared sigm (open_term (EFVar x) e2) (open_term (EFVar x) e2'))) \<Longrightarrow> pared sigm (ECase True (EBoxedInj b (ESum True w1 w2) v) e1 e2) (EIte True (EBoxedLit b) (if b then (open_term v e1') else (open_term v1 e1')) (if b then (open_term v2 e2') else (open_term v e2')))"
| ROIfApp: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> (pared sigm e e') \<Longrightarrow> pared sigm (EApp (EIte True (EBoxedLit b) e1 e2) e) (EIte True (EBoxedLit b) (EApp e1' e') (EApp e2' e'))"
| ROIfSec: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (ESec (EIte True (EBoxedLit b) e1 e2)) (EIte True (EBoxedLit b) (ESec e1') (ESec e2'))"
| ROIfIf: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> (pared sigm e3 e3') \<Longrightarrow> (pared sigm e4 e4') \<Longrightarrow> pared sigm (EIte False (EIte True (EBoxedLit b) e1 e2) e3 e4) (EIte True (EBoxedLit b) (EIte False e1' e3' e4') (EIte False e2' e3' e4'))"
| ROIfProj: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EProj b' (EIte True (EBoxedLit b) e1 e2)) (EIte True (EBoxedLit b) (EProj b' e1') (EProj b' e2'))"
| ROIfCase: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (pared sigm (open_term (EFVar x) e3) (open_term (EFVar x) e3'))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (pared sigm (open_term (EFVar x) e4) (open_term (EFVar x) e4'))) \<Longrightarrow> pared sigm (ECase False (EIte True (EBoxedLit b) e1 e2) e3 e4) (EIte True (EBoxedLit b) (ECase False e1' e3' e4') (ECase False e2' e3' e4'))"
| ROIfUnfold: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EUnfold X (EIte True (EBoxedLit b) e1 e2)) (EIte True (EBoxedLit b) (EUnfold X e1') (EUnfold X e2'))"
| RTapeOIf: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (ETape (EIte True (EBoxedLit b) e1 e2)) (EMux (EBoxedLit b) (ETape e1') (ETape e2'))"
| RTapePair: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> (woval e1) \<Longrightarrow> (woval e2) \<Longrightarrow> pared sigm (ETape (EPair e1 e2)) (EPair (ETape e1') (ETape e2'))"
| RTapeUnitV: "pared sigm (ETape EUnitV) EUnitV"
| RTapeBoxedLit: "pared sigm (ETape (EBoxedLit b)) (EBoxedLit b)"
| RTapeBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> pared sigm (ETape (EBoxedInj b w v)) (EBoxedInj b w v)"
| RCgrPi: "(pared sigm t1 t1') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (pared sigm (open_term (EFVar x) t2) (open_term (EFVar x) t2'))) \<Longrightarrow> pared sigm (EPi l t1 t2) (EPi l t1' t2')"
| RCgrAbs: "(pared sigm t t') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (pared sigm (open_term (EFVar x) e) (open_term (EFVar x) e'))) \<Longrightarrow> pared sigm (EAbs l t e) (EAbs l t' e')"
| RCgrApp: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EApp e1 e2) (EApp e1' e2')"
| RCgrLet: "(pared sigm e1 e1') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (pared sigm (open_term (EFVar x) e2) (open_term (EFVar x) e2'))) \<Longrightarrow> pared sigm (ELet e1 e2) (ELet e1' e2')"
| RCgrSec: "(pared sigm e e') \<Longrightarrow> pared sigm (ESec e) (ESec e')"
| RCgrIf: "(pared sigm e0 e0') \<Longrightarrow> (pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EIte l e0 e1 e2) (EIte l e0' e1' e2')"
| RCgrProd: "(pared sigm t1 t1') \<Longrightarrow> (pared sigm t2 t2') \<Longrightarrow> pared sigm (EProd t1 t2) (EProd t1' t2')"
| RCgrPair: "(pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EPair e1 e2) (EPair e1' e2')"
| RCgrProj: "(pared sigm e e') \<Longrightarrow> pared sigm (EProj b e) (EProj b e')"
| RCgrSum: "(pared sigm t1 t1') \<Longrightarrow> (pared sigm t2 t2') \<Longrightarrow> pared sigm (ESum l t1 t2) (ESum l t1' t2')"
| RCgrInj: "(pared sigm e e') \<Longrightarrow> (pared sigm t t') \<Longrightarrow> pared sigm (EInj l b t e) (EInj l b t' e')"
| RCgrCase: "(pared sigm e0 e0') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (pared sigm (open_term (EFVar x) e1) (open_term (EFVar x) e1'))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (pared sigm (open_term (EFVar x) e2) (open_term (EFVar x) e2'))) \<Longrightarrow> pared sigm (ECase l e0 e1 e2) (ECase l e0' e1' e2')"
| RCgrFold: "(pared sigm e e') \<Longrightarrow> pared sigm (EFold X e) (EFold X e')"
| RCgrUnfold: "(pared sigm e e') \<Longrightarrow> pared sigm (EUnfold X e) (EUnfold X e')"
| RCgrMux: "(pared sigm e0 e0') \<Longrightarrow> (pared sigm e1 e1') \<Longrightarrow> (pared sigm e2 e2') \<Longrightarrow> pared sigm (EMux e0 e1 e2) (EMux e0' e1' e2')"
| RCgrTape: "(pared sigm e e') \<Longrightarrow> pared sigm (ETape e) (ETape e')"
| RRefl: "(lc e) \<Longrightarrow> pared sigm e e"

inductive pared_equiv :: "gctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  QRRefl: "pared_equiv sigm e e"
| QRRedL: "(pared sigm e1 e1') \<Longrightarrow> (pared_equiv sigm e1' e2) \<Longrightarrow> pared_equiv sigm e1 e2"
| QRRedR: "(pared sigm e2 e2') \<Longrightarrow> (pared_equiv sigm e1 e2') \<Longrightarrow> pared_equiv sigm e1 e2"

inductive typing :: "gctx \<Rightarrow> tctx \<Rightarrow> expr \<Rightarrow> bool \<Rightarrow> expr \<Rightarrow> bool" and kinding :: "gctx \<Rightarrow> tctx \<Rightarrow> expr \<Rightarrow> kind \<Rightarrow> bool" where
  TFVar: "((fmlookup gam x) = (Some (l, t))) \<Longrightarrow> (kinding sigm gam t k) \<Longrightarrow> typing sigm gam (EFVar x) l t"
| TUnit: "typing sigm gam EUnitV False EUnitT"
| TLit: "typing sigm gam (ELit b) False (EBool False)"
| TFun: "((fmlookup sigm x) = (Some (DFun (l, t) e))) \<Longrightarrow> typing sigm gam (EGVar x) l t"
| TAbs: "(\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (typing sigm (fmupd x (l2, t2) gam) (open_term (EFVar x) e) l1 (open_term (EFVar x) t1))) \<Longrightarrow> (kinding sigm gam t2 k) \<Longrightarrow> typing sigm gam (EAbs l2 t2 e) l1 (EPi l2 t2 t1)"
| TLet: "(typing sigm gam e1 l1 t1) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (typing sigm (fmupd x (l1, t1) gam) (open_term (EFVar x) e2) l2 (open_term (EFVar x) t2))) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> typing sigm gam (ELet e1 e2) l (open_term e1 t2)"
| TApp: "(typing sigm gam e1 l1 (EPi l2 t2 t1)) \<Longrightarrow> (typing sigm gam e2 l2 t2) \<Longrightarrow> typing sigm gam (EApp e1 e2) l1 (open_term e2 t1)"
| TPair: "(typing sigm gam e1 l1 t1) \<Longrightarrow> (typing sigm gam e2 l2 t2) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> typing sigm gam (EPair e1 e2) l (EProd t1 t2)"
| TProj: "(typing sigm gam e l (EProd t1 t2)) \<Longrightarrow> typing sigm gam (EProj b e) l (if b then t1 else t2)"
| TInj: "(typing sigm gam e l (if b then t1 else t2)) \<Longrightarrow> (kinding sigm gam (ESum False t1 t2) k) \<Longrightarrow> typing sigm gam (EInj False b (ESum False t1 t2) e) l (ESum False t1 t2)"
| TIf: "(typing sigm gam e0 False (EBool False)) \<Longrightarrow> (typing sigm gam e1 l1 (open_term (ELit True) t)) \<Longrightarrow> (typing sigm gam e2 l2 (open_term (ELit False) t)) \<Longrightarrow> (kinding sigm gam (open_term e0 t) k) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> typing sigm gam (EIte False e0 e1 e2) l (open_term e0 t)"
| TIfNoDep: "(typing sigm gam e0 l0 (EBool False)) \<Longrightarrow> (typing sigm gam e1 l1 t) \<Longrightarrow> (typing sigm gam e2 l2 t) \<Longrightarrow> (l = ((l0 \<or> l1) \<or> l2)) \<Longrightarrow> typing sigm gam (EIte False e0 e1 e2) l t"
| TCase: "(typing sigm gam e0 False (ESum False t1 t2)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (typing sigm (fmupd x (False, t1) gam) (open_term (EFVar x) e1) l1 (open_term (EInj False True (ESum False t1 t2) (EFVar x)) t))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (typing sigm (fmupd x (False, t2) gam) (open_term (EFVar x) e2) l2 (open_term (EInj False False (ESum False t1 t2) (EFVar x)) t))) \<Longrightarrow> (kinding sigm gam (open_term e0 t) k) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> typing sigm gam (ECase False e0 e1 e2) l (open_term e0 t)"
| TCaseNoDep: "(typing sigm gam e0 l0 (ESum False t1 t2)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (typing sigm (fmupd x (l0, t1) gam) (open_term (EFVar x) e1) l1 t)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (typing sigm (fmupd x (l0, t2) gam) (open_term (EFVar x) e2) l2 t)) \<Longrightarrow> (kinding sigm gam t k) \<Longrightarrow> (l = ((l0 \<or> l1) \<or> l2)) \<Longrightarrow> typing sigm gam (ECase False e0 e1 e2) l t"
| TFold: "((fmlookup sigm X) = (Some (DADT t))) \<Longrightarrow> (typing sigm gam e l t) \<Longrightarrow> typing sigm gam (EFold X e) l (EGVar X)"
| TUnfold: "((fmlookup sigm X) = (Some (DADT t))) \<Longrightarrow> (typing sigm gam e l (EGVar X)) \<Longrightarrow> typing sigm gam (EUnfold X e) l t"
| TSec: "(typing sigm gam e l (EBool False)) \<Longrightarrow> typing sigm gam (ESec e) l (EBool True)"
| TMux: "(typing sigm gam e0 False (EBool True)) \<Longrightarrow> (typing sigm gam e1 False t) \<Longrightarrow> (typing sigm gam e2 False t) \<Longrightarrow> (kinding sigm gam t KObliv) \<Longrightarrow> typing sigm gam (EMux e0 e1 e2) False t"
| TOInj: "(typing sigm gam e False (if b then t1 else t2)) \<Longrightarrow> (kinding sigm gam (ESum True t1 t2) KObliv) \<Longrightarrow> typing sigm gam (EInj True b (ESum True t1 t2) e) False (ESum True t1 t2)"
| TOIf: "(typing sigm gam e0 False (EBool True)) \<Longrightarrow> (typing sigm gam e1 l1 t) \<Longrightarrow> (typing sigm gam e2 l2 t) \<Longrightarrow> (kinding sigm gam t k) \<Longrightarrow> typing sigm gam (EIte True e0 e1 e2) True t"
| TOCase: "(typing sigm gam e0 False (ESum True t1 t2)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (typing sigm (fmupd x (False, t1) gam) (open_term (EFVar x) e1) l1 t)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (typing sigm (fmupd x (False, t2) gam) (open_term (EFVar x) e2) l2 t)) \<Longrightarrow> (kinding sigm gam t k) \<Longrightarrow> typing sigm gam (ECase True e0 e1 e2) True t"
| TTape: "(typing sigm gam e l t) \<Longrightarrow> (kinding sigm gam t KObliv) \<Longrightarrow> typing sigm gam (ETape e) False t"
| TBoxedLit: "typing sigm gam (EBoxedLit b) False (EBool True)"
| TBoxedInj: "(ovalty (EBoxedInj b w v) w) \<Longrightarrow> typing sigm gam (EBoxedInj b w v) False w"
| TConv: "(typing sigm gam e l' t') \<Longrightarrow> (pared_equiv sigm t' t) \<Longrightarrow> (kinding sigm gam t k) \<Longrightarrow> (l' \<longrightarrow> l) \<Longrightarrow> typing sigm gam e l t"
| KADT: "((fmlookup sigm X) = (Some (DADT t))) \<Longrightarrow> kinding sigm gam (EGVar X) KPublic"
| KUnit: "kinding sigm gam EUnitT KAny"
| KBool: "kinding sigm gam (EBool l) (if l then KObliv else KPublic)"
| KPi: "(\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (kinding sigm (fmupd x (l, t1) gam) (open_term (EFVar x) t2) k2)) \<Longrightarrow> (kinding sigm gam t1 k1) \<Longrightarrow> kinding sigm gam (EPi l t1 t2) KMixed"
| KProd: "(kinding sigm gam t1 k) \<Longrightarrow> (kinding sigm gam t2 k) \<Longrightarrow> kinding sigm gam (EProd t1 t2) k"
| KSum: "(kinding sigm gam t1 k) \<Longrightarrow> (kinding sigm gam t2 k) \<Longrightarrow> kinding sigm gam (ESum False t1 t2) (kind_join k KPublic)"
| KOSum: "(kinding sigm gam t1 KObliv) \<Longrightarrow> (kinding sigm gam t2 KObliv) \<Longrightarrow> kinding sigm gam (ESum True t1 t2) KObliv"
| KOADT: "((fmlookup sigm X) = (Some (DOADT t e'))) \<Longrightarrow> (typing sigm gam e False t) \<Longrightarrow> kinding sigm gam (EApp (EGVar X) e) KObliv"
| KIf: "(typing sigm gam e0 False (EBool False)) \<Longrightarrow> (kinding sigm gam t1 KObliv) \<Longrightarrow> (kinding sigm gam t2 KObliv) \<Longrightarrow> kinding sigm gam (EIte False e0 t1 t2) KObliv"
| KCase: "(typing sigm gam e0 False (ESum False t1' t2')) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (kinding sigm (fmupd x (False, t1') gam) (open_term (EFVar x) t1) KObliv)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (kinding sigm (fmupd x (False, t2') gam) (open_term (EFVar x) t2) KObliv)) \<Longrightarrow> kinding sigm gam (ECase False e0 t1 t2) KObliv"
| KLet: "(typing sigm gam e False t') \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (kinding sigm (fmupd x (False, t') gam) (open_term (EFVar x) t) KObliv)) \<Longrightarrow> kinding sigm gam (ELet e t) KObliv"
| KSub: "(kinding sigm gam t k') \<Longrightarrow> (kind_le k' k) \<Longrightarrow> kinding sigm gam t k"

inductive gdef_typing :: "gctx \<Rightarrow> gdef \<Rightarrow> bool" where
  DTADT: "(kinding sigm fmempty t KPublic) \<Longrightarrow> gdef_typing sigm (DADT t)"
| DTOADT: "(kinding sigm fmempty t KPublic) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (kinding sigm (fmupd x (False, t) fmempty) (open_term (EFVar x) e) KObliv)) \<Longrightarrow> gdef_typing sigm (DOADT t e)"
| DTFun: "(kinding sigm fmempty t k) \<Longrightarrow> (typing sigm fmempty e l t) \<Longrightarrow> gdef_typing sigm (DFun (l, t) e)"


definition gctx_typing where "gctx_typing g \<longleftrightarrow> (\<forall>x d. fmlookup g x = Some d \<longrightarrow> gdef_typing g d)"
definition program_typing where "program_typing g e t \<longleftrightarrow> gctx_typing g \<and> typing g fmempty e False t"

inductive nsteps :: "(expr \<Rightarrow> expr \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" for r where
  nsteps_O: "nsteps r 0 x x"
| nsteps_l: "r x y \<Longrightarrow> nsteps r n y z \<Longrightarrow> nsteps r (Suc n) x z"

definition trace_indistinguishable where
 "trace_indistinguishable g e1 e2 \<longleftrightarrow>
   (\<forall>n u. nsteps (step g) n e1 u \<longrightarrow>
     (\<exists>v. nsteps (step g) n e2 v) \<and>
     (\<forall>v. nsteps (step g) n e2 v \<longrightarrow> indistinguishable u v))"

section \<open>Local closure and the reduction rules\<close>

primrec scoped :: "expr \<Rightarrow> nat \<Rightarrow> bool" where
  "scoped (EBVar n) k = (n < k)"
| "scoped (EFVar x) k = (True)"
| "scoped (EGVar X) k = (True)"
| "scoped EUnitT k = (True)"
| "scoped (EBool l) k = (True)"
| "scoped (EProd a b) k = (scoped a k \<and> scoped b k)"
| "scoped (ESum l a b) k = (scoped a k \<and> scoped b k)"
| "scoped (EPi l a b) k = (scoped a k \<and> scoped b (Suc k))"
| "scoped EUnitV k = (True)"
| "scoped (ELit l) k = (True)"
| "scoped (EAbs l a b) k = (scoped a k \<and> scoped b (Suc k))"
| "scoped (EApp a b) k = (scoped a k \<and> scoped b k)"
| "scoped (ELet a b) k = (scoped a k \<and> scoped b (Suc k))"
| "scoped (EIte l a b c) k = (scoped a k \<and> scoped b k \<and> scoped c k)"
| "scoped (EPair a b) k = (scoped a k \<and> scoped b k)"
| "scoped (EProj l a) k = (scoped a k)"
| "scoped (EInj l q a b) k = (scoped a k \<and> scoped b k)"
| "scoped (ECase l a b c) k = (scoped a k \<and> scoped b (Suc k) \<and> scoped c (Suc k))"
| "scoped (EFold X a) k = (scoped a k)"
| "scoped (EUnfold X a) k = (scoped a k)"
| "scoped (ESec a) k = (scoped a k)"
| "scoped (ETape a) k = (scoped a k)"
| "scoped (EMux a b c) k = (scoped a k \<and> scoped b k \<and> scoped c k)"
| "scoped (EBoxedLit l) k = (True)"
| "scoped (EBoxedInj l a b) k = (otval a \<and> oval b)"

lemma otval_scoped: "otval a \<Longrightarrow> scoped a k"
  by (induction rule: otval.induct) auto

lemma oval_scoped: "oval a \<Longrightarrow> scoped a k"
  by (induction rule: oval.induct) auto

lemma ovalty_values: "ovalty a t \<Longrightarrow> oval a \<and> otval t"
  by (induction rule: ovalty.induct) (auto intro: oval.intros otval.intros split: if_splits)

lemma scoped_mono: "scoped a k \<Longrightarrow> k \<le> m \<Longrightarrow> scoped a m"
  by (induction a arbitrary:k m) auto

lemma scoped_suc: "scoped a k \<Longrightarrow> scoped a (Suc k)"
  by (auto intro: scoped_mono)

lemma scoped_open_name [simp]: "scoped (open_rec k (EFVar x) a) k = scoped a (Suc k)"
  by (induction a arbitrary:k) auto

lemma scope_open: "scoped a (Suc k) \<Longrightarrow> scoped v k \<Longrightarrow> scoped (open_rec k v a) k"
  by (induction a arbitrary:k) (auto intro: scoped_suc)

lemma scope_open_reverse: "scoped (open_rec k v a) k \<Longrightarrow> scoped a (Suc k)"
  by (induction a arbitrary:k) (auto split: if_splits)

lemma fresh_name: "finite S \<Longrightarrow> \<exists>x::string. x \<notin> S"
  by (metis finite_subset infinite_UNIV_listI subsetI)

lemma cofinite_right:
  "(\<forall>x::string. x \<notin> set L \<longrightarrow> P x \<and> Q) \<Longrightarrow> Q"
  using fresh_name[where S="set L",OF finite_set] by blast

lemma scoped_subject:
  "typing g gam e l t \<Longrightarrow> scoped e 0"
  "kinding g gam t k \<Longrightarrow> scoped t 0"
  by (induction rule: typing_kinding.inducts)
    (auto dest: cofinite_right ovalty_values elim: oval.cases)

lemma typed_global_function:
  "gctx_typing g \<Longrightarrow> fmlookup g X = Some (DFun (l,t) e) \<Longrightarrow>
    typing g fmempty e l t"
  unfolding gctx_typing_def by (blast elim: gdef_typing.cases)

lemma scope_global_function:
  "gctx_typing g \<Longrightarrow> fmlookup g X = Some (DFun (l,t) e) \<Longrightarrow> scoped t 0"
  unfolding gctx_typing_def by (blast elim: gdef_typing.cases dest: scoped_subject(2))

lemma scope_global_adt:
  "gctx_typing g \<Longrightarrow> fmlookup g X = Some (DADT t) \<Longrightarrow> scoped t 0"
  unfolding gctx_typing_def by (blast elim: gdef_typing.cases dest: scoped_subject(2))

lemma scope_global_oadt:
  assumes "gctx_typing g" "fmlookup g X = Some (DOADT s t)"
  shows "scoped t (Suc 0)"
proof -
  have "gdef_typing g (DOADT s t)" using assms unfolding gctx_typing_def by blast
  then obtain L where t: "\<forall>x. x \<notin> set L \<longrightarrow>
    kinding g (fmupd x (False,s) fmempty) (open_term (EFVar x) t) KObliv"
    by (cases rule: gdef_typing.cases) auto
  obtain x where "x \<notin> set L" using fresh_name[where S="set L",OF finite_set] by blast
  with t have "scoped (open_term (EFVar x) t) 0" using scoped_subject(2) by blast
  then show ?thesis by simp
qed

lemma cofinite_type_scope:
  assumes "(\<forall>x::string. x \<notin> set L \<longrightarrow> P x \<and>
       (gctx_typing g \<longrightarrow> scoped (open_term (EFVar x) t) 0))"
    and "gctx_typing g"
  shows "scoped t (Suc 0)"
  using assms fresh_name[where S="set L",OF finite_set] by auto

lemma typed_result_scope:
  "typing g gam e l t \<Longrightarrow> gctx_typing g \<Longrightarrow> scoped t 0"
  "kinding g gam t k \<Longrightarrow> True"
proof (induction rule: typing_kinding.inducts)
  case (TAbs L g l2 t2 gam e l1 t1 k)
  have h: "\<forall>x. x \<notin> set L \<longrightarrow> typing g (fmupd x (l2,t2) gam) (open_term (EFVar x) e) l1 (open_term (EFVar x) t1)
    \<and> (gctx_typing g \<longrightarrow> scoped (open_term (EFVar x) t1) 0)" using TAbs by blast
  from cofinite_type_scope[OF h TAbs.prems] TAbs.hyps
  show ?case by (auto dest: scoped_subject(2))
next
  case (TLet g gam e1 l1 t1 L e2 l2 t2 l)
  have h: "\<forall>x. x \<notin> set L \<longrightarrow> typing g (fmupd x (l1,t1) gam) (open_term (EFVar x) e2) l2 (open_term (EFVar x) t2)
    \<and> (gctx_typing g \<longrightarrow> scoped (open_term (EFVar x) t2) 0)" using TLet by blast
  from cofinite_type_scope[OF h TLet.prems] TLet.hyps
  show ?case by (auto intro: scope_open dest: scoped_subject(1))
qed (auto dest: scoped_subject(1) scoped_subject(2) scope_global_function scope_global_adt
            ovalty_values otval_scoped intro: scope_open split: if_splits)

lemma context_scope:
  "ectx ct \<Longrightarrow> scoped (ct e) k \<Longrightarrow> scoped e k"
  "ectx ct \<Longrightarrow> scoped (ct e) k \<Longrightarrow> scoped u k \<Longrightarrow> scoped (ct u) k"
  by (auto elim!: ectx.cases)

lemma lift_context_is_context: "lectx ct \<Longrightarrow> ectx ct"
  by (cases rule: lectx.cases) (auto intro: ectx.intros)

lemma runtime_scope:
  "step g a b \<Longrightarrow> scoped a 0 \<Longrightarrow> gctx_typing g \<Longrightarrow> scoped b 0"
proof (induction rule: step.induct)
  case SFun
  then show ?case by (metis prod.collapse typed_global_function scoped_subject(1))
next
  case (SOADT v g X t e)
  have body: "scoped e (Suc 0)" by (rule scope_global_oadt[OF SOADT.prems(2) SOADT.hyps(2)])
  have arg: "scoped v 0" using SOADT.prems(1) by simp
  show ?case by (rule scope_open[OF body arg])
next
  case (SCtx ct g a b)
  then show ?case by (meson context_scope)
next
  case (SOIf ct a b g q)
  have cx: "ectx ct" using SOIf.hyps(1) by (rule lift_context_is_context)
  have "scoped a 0" "scoped b 0" using context_scope(1)[OF cx SOIf.prems(1)] by simp_all
  with context_scope(2)[OF cx SOIf.prems(1)] show ?case by simp
qed (auto dest: ovalty_values intro: scope_open oval_scoped split: if_splits)

inductive exposed :: "gctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  SApp: "(wval v) \<Longrightarrow> exposed sigm (EApp (EAbs l t e) v) (open_term v e)"
| SLet: "(wval v) \<Longrightarrow> exposed sigm (ELet v e) (open_term v e)"
| SIf: "exposed sigm (EIte False (ELit b) e1 e2) (if b then e1 else e2)"
| SCase: "(wval v) \<Longrightarrow> exposed sigm (ECase False (EInj False b t v) e1 e2) (if b then (open_term v e1) else (open_term v e2))"
| SProj: "(wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> exposed sigm (EProj b (EPair v1 v2)) (if b then v1 else v2)"
| SUnfold: "(wval v) \<Longrightarrow> exposed sigm (EUnfold X (EFold X' v)) v"
| SFun: "((fmlookup sigm x) = (Some (DFun T e))) \<Longrightarrow> exposed sigm (EGVar x) e"
| SOADT: "(wval v) \<Longrightarrow> ((fmlookup sigm X) = (Some (DOADT t' t))) \<Longrightarrow> exposed sigm (EApp (EGVar X) v) (open_term v t)"
| SSec: "exposed sigm (ESec (ELit b)) (EBoxedLit b)"
| SOInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> exposed sigm (EInj True b w v) (EBoxedInj b w v)"
| SMux: "(wval v1) \<Longrightarrow> (wval v2) \<Longrightarrow> exposed sigm (EMux (EBoxedLit b) v1 v2) (if b then v1 else v2)"
| SOCase: "(oval v) \<Longrightarrow> (ovalty v1 w1) \<Longrightarrow> (ovalty v2 w2) \<Longrightarrow> exposed sigm (ECase True (EBoxedInj b (ESum True w1 w2) v) e1 e2) (EIte True (EBoxedLit b) (if b then (open_term v e1) else (open_term v1 e1)) (if b then (open_term v2 e2) else (open_term v e2)))"
| STapeOIf: "(woval v1) \<Longrightarrow> (woval v2) \<Longrightarrow> exposed sigm (ETape (EIte True (EBoxedLit b) v1 v2)) (EMux (EBoxedLit b) (ETape v1) (ETape v2))"
| STapePair: "(woval v1) \<Longrightarrow> (woval v2) \<Longrightarrow> exposed sigm (ETape (EPair v1 v2)) (EPair (ETape v1) (ETape v2))"
| STapeUnitV: "exposed sigm (ETape EUnitV) EUnitV"
| STapeBoxedLit: "exposed sigm (ETape (EBoxedLit b)) (EBoxedLit b)"
| STapeBoxedInj: "(otval w) \<Longrightarrow> (oval v) \<Longrightarrow> exposed sigm (ETape (EBoxedInj b w v)) (EBoxedInj b w v)"
| InProd1: "step g a a' \<Longrightarrow> exposed g (EProd a t2) (EProd a' t2)"
| InProd2: "(otval w1) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EProd w1 a) (EProd w1 a')"
| InOSum1: "step g a a' \<Longrightarrow> exposed g (ESum True a t2) (ESum True a' t2)"
| InOSum2: "(otval w1) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (ESum True w1 a) (ESum True w1 a')"
| InApp1: "(wval v2) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EApp a v2) (EApp a' v2)"
| InApp2: "step g a a' \<Longrightarrow> exposed g (EApp e1 a) (EApp e1 a')"
| InLet: "step g a a' \<Longrightarrow> exposed g (ELet a e2) (ELet a' e2)"
| InSec: "step g a a' \<Longrightarrow> exposed g (ESec a) (ESec a')"
| InIf: "step g a a' \<Longrightarrow> exposed g (EIte False a e1 e2) (EIte False a' e1 e2)"
| InOIf1: "step g a a' \<Longrightarrow> exposed g (EIte True a e1 e2) (EIte True a' e1 e2)"
| InOIf2: "(wval v0) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EIte True v0 a e2) (EIte True v0 a' e2)"
| InOIf3: "(wval v0) \<Longrightarrow> (wval v1) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EIte True v0 v1 a) (EIte True v0 v1 a')"
| InPair1: "step g a a' \<Longrightarrow> exposed g (EPair a e2) (EPair a' e2)"
| InPair2: "(wval v1) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EPair v1 a) (EPair v1 a')"
| InProj: "step g a a' \<Longrightarrow> exposed g (EProj b a) (EProj b a')"
| InInj: "step g a a' \<Longrightarrow> exposed g (EInj False b t a) (EInj False b t a')"
| InOInj1: "step g a a' \<Longrightarrow> exposed g (EInj True b a e) (EInj True b a' e)"
| InOInj2: "(otval w) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EInj True b w a) (EInj True b w a')"
| InCase: "step g a a' \<Longrightarrow> exposed g (ECase False a e1 e2) (ECase False a' e1 e2)"
| InOCase: "step g a a' \<Longrightarrow> exposed g (ECase True a e1 e2) (ECase True a' e1 e2)"
| InFold: "step g a a' \<Longrightarrow> exposed g (EFold X a) (EFold X a')"
| InUnfold: "step g a a' \<Longrightarrow> exposed g (EUnfold X a) (EUnfold X a')"
| InTape: "step g a a' \<Longrightarrow> exposed g (ETape a) (ETape a')"
| InMux1: "step g a a' \<Longrightarrow> exposed g (EMux a e1 e2) (EMux a' e1 e2)"
| InMux2: "(wval v0) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EMux v0 a e2) (EMux v0 a' e2)"
| InMux3: "(wval v0) \<Longrightarrow> (wval v1) \<Longrightarrow> step g a a' \<Longrightarrow> exposed g (EMux v0 v1 a) (EMux v0 v1 a')"
| LiftApp1: "(wval v2) \<Longrightarrow> wval t1 \<Longrightarrow> wval t2 \<Longrightarrow> exposed g (EApp (EIte True (EBoxedLit q) t1 t2) v2) (EIte True (EBoxedLit q) (EApp t1 v2) (EApp t2 v2))"
| LiftSec: "wval t1 \<Longrightarrow> wval t2 \<Longrightarrow> exposed g (ESec (EIte True (EBoxedLit q) t1 t2)) (EIte True (EBoxedLit q) (ESec t1) (ESec t2))"
| LiftIf: "wval t1 \<Longrightarrow> wval t2 \<Longrightarrow> exposed g (EIte False (EIte True (EBoxedLit q) t1 t2) e1 e2) (EIte True (EBoxedLit q) (EIte False t1 e1 e2) (EIte False t2 e1 e2))"
| LiftProj: "wval t1 \<Longrightarrow> wval t2 \<Longrightarrow> exposed g (EProj b (EIte True (EBoxedLit q) t1 t2)) (EIte True (EBoxedLit q) (EProj b t1) (EProj b t2))"
| LiftCase: "wval t1 \<Longrightarrow> wval t2 \<Longrightarrow> exposed g (ECase False (EIte True (EBoxedLit q) t1 t2) e1 e2) (EIte True (EBoxedLit q) (ECase False t1 e1 e2) (ECase False t2 e1 e2))"
| LiftUnfold: "wval t1 \<Longrightarrow> wval t2 \<Longrightarrow> exposed g (EUnfold X (EIte True (EBoxedLit q) t1 t2)) (EIte True (EBoxedLit q) (EUnfold X t1) (EUnfold X t2))"

lemma expose_step:
  "step g e v \<Longrightarrow> exposed g e v"
proof (induction rule: step.induct)
  case SOIf
  from SOIf.hyps show ?case by (cases rule: lectx.cases) (auto intro: exposed.intros)
next
  case SCtx
  from SCtx.hyps show ?case by (cases rule: ectx.cases) (auto intro: exposed.intros)
qed (blast intro: exposed.intros(1-17))+

lemma woval_weak: "woval e \<Longrightarrow> wval e"
  by (induction rule: woval.induct) (auto intro: wval.intros)

lemma oval_weak: "oval e \<Longrightarrow> wval e"
  by (induction rule: oval.induct) (auto intro: wval.intros)

inductive_cases invert_EProd: "exposed g (EProd x0 x1) u"
lemmas step_EProd = expose_step[THEN invert_EProd]
inductive_cases invert_ESum: "exposed g (ESum x0 x1 x2) u"
lemmas step_ESum [consumes 1, case_names InOSum1 InOSum2] = expose_step[THEN invert_ESum]
inductive_cases invert_EApp: "exposed g (EApp x0 x1) u"
lemmas step_EApp [consumes 1, case_names SApp SOADT InApp1 InApp2 LiftApp1] = expose_step[THEN invert_EApp]
inductive_cases invert_ELet: "exposed g (ELet x0 x1) u"
lemmas step_ELet [consumes 1, case_names SLet InLet] = expose_step[THEN invert_ELet]
inductive_cases invert_ESec: "exposed g (ESec x0) u"
lemmas step_ESec [consumes 1, case_names SSec InSec LiftSec] = expose_step[THEN invert_ESec]
inductive_cases invert_EIte: "exposed g (EIte x0 x1 x2 x3) u"
lemmas step_EIte [consumes 1, case_names SIf InIf InOIf1 InOIf2 InOIf3 LiftIf] = expose_step[THEN invert_EIte]
inductive_cases invert_EPair: "exposed g (EPair x0 x1) u"
lemmas step_EPair = expose_step[THEN invert_EPair]
inductive_cases invert_EProj: "exposed g (EProj x0 x1) u"
lemmas step_EProj [consumes 1, case_names SProj InProj LiftProj] = expose_step[THEN invert_EProj]
inductive_cases invert_EInj: "exposed g (EInj x0 x1 x2 x3) u"
lemmas step_EInj = expose_step[THEN invert_EInj]
inductive_cases invert_ECase: "exposed g (ECase x0 x1 x2 x3) u"
lemmas step_ECase [consumes 1, case_names SCase SOCase InCase InOCase LiftCase] = expose_step[THEN invert_ECase]
inductive_cases invert_EFold: "exposed g (EFold x0 x1) u"
lemmas step_EFold = expose_step[THEN invert_EFold]
inductive_cases invert_EUnfold: "exposed g (EUnfold x0 x1) u"
lemmas step_EUnfold [consumes 1, case_names SUnfold InUnfold LiftUnfold] = expose_step[THEN invert_EUnfold]
inductive_cases invert_ETape: "exposed g (ETape x0) u"
lemmas step_ETape = expose_step[THEN invert_ETape]
inductive_cases invert_EMux: "exposed g (EMux x0 x1 x2) u"
lemmas step_EMux = expose_step[THEN invert_EMux]
inductive_cases invert_EGVar: "exposed g (EGVar x0) u"
lemmas step_EGVar = expose_step[THEN invert_EGVar]
inductive_cases invert_EBoxedLit: "exposed g (EBoxedLit x0) u"
lemmas step_EBoxedLit = expose_step[THEN invert_EBoxedLit]
inductive_cases invert_EAbs: "exposed g (EAbs x0 x1 x2) u"
lemmas step_EAbs = expose_step[THEN invert_EAbs]
inductive_cases invert_ELit: "exposed g (ELit x0) u"
lemmas step_ELit = expose_step[THEN invert_ELit]
inductive_cases invert_EUnitV: "exposed g (EUnitV) u"
lemmas step_EUnitV = expose_step[THEN invert_EUnitV]
inductive_cases invert_EFVar: "exposed g (EFVar x0) u"
lemmas step_EFVar = expose_step[THEN invert_EFVar]
inductive_cases invert_EBoxedInj: "exposed g (EBoxedInj x0 x1 x2) u"
lemmas step_EBoxedInj = expose_step[THEN invert_EBoxedInj]
inductive_cases invert_EUnitT: "exposed g EUnitT u"
lemmas step_EUnitT = expose_step[THEN invert_EUnitT]
inductive_cases invert_EBool: "exposed g (EBool l) u"
lemmas step_EBool = expose_step[THEN invert_EBool]
inductive_cases invert_EPi: "exposed g (EPi l t u) v"
lemmas step_EPi = expose_step[THEN invert_EPi]

section \<open>A typing invariant for evaluation\<close>

inductive rtyping :: "gctx \<Rightarrow> (expr \<Rightarrow> expr \<Rightarrow> bool) \<Rightarrow> (expr \<Rightarrow> bool) \<Rightarrow>
    tctx \<Rightarrow> expr \<Rightarrow> bool \<Rightarrow> expr \<Rightarrow> bool"
and rkind :: "gctx \<Rightarrow> (expr \<Rightarrow> expr \<Rightarrow> bool) \<Rightarrow> (expr \<Rightarrow> bool) \<Rightarrow>
    tctx \<Rightarrow> expr \<Rightarrow> bool"
for sigm eq ob where
  RFVar: "((fmlookup gam x) = (Some (l, t))) \<Longrightarrow> (scoped t 0) \<Longrightarrow> rtyping sigm eq ob gam (EFVar x) l t"
| RUnit: "rtyping sigm eq ob gam EUnitV False EUnitT"
| RLit: "rtyping sigm eq ob gam (ELit b) False (EBool False)"
| RFun: "((fmlookup sigm x) = (Some (DFun (l, t) e))) \<Longrightarrow> scoped t 0 \<Longrightarrow> rtyping sigm eq ob gam (EGVar x) l t"
| RAbs: "(\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (l2, t2) gam) (open_term (EFVar x) e) l1 (open_term (EFVar x) t1))) \<Longrightarrow> (scoped t2 0) \<Longrightarrow> rtyping sigm eq ob gam (EAbs l2 t2 e) l1 (EPi l2 t2 t1)"
| RLet: "(rtyping sigm eq ob gam e1 l1 t1) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (l1, t1) gam) (open_term (EFVar x) e2) l2 (open_term (EFVar x) t2))) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> rtyping sigm eq ob gam (ELet e1 e2) l (open_term e1 t2)"
| RApp: "(rtyping sigm eq ob gam e1 l1 (EPi l2 t2 t1)) \<Longrightarrow> (rtyping sigm eq ob gam e2 l2 t2) \<Longrightarrow> rtyping sigm eq ob gam (EApp e1 e2) l1 (open_term e2 t1)"
| RPair: "(rtyping sigm eq ob gam e1 l1 t1) \<Longrightarrow> (rtyping sigm eq ob gam e2 l2 t2) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> rtyping sigm eq ob gam (EPair e1 e2) l (EProd t1 t2)"
| RProj: "(rtyping sigm eq ob gam e l (EProd t1 t2)) \<Longrightarrow> rtyping sigm eq ob gam (EProj b e) l (if b then t1 else t2)"
| RInj: "(rtyping sigm eq ob gam e l (if b then t1 else t2)) \<Longrightarrow> (scoped (ESum False t1 t2) 0) \<Longrightarrow> rtyping sigm eq ob gam (EInj False b (ESum False t1 t2) e) l (ESum False t1 t2)"
| RIf: "(rtyping sigm eq ob gam e0 False (EBool False)) \<Longrightarrow> (rtyping sigm eq ob gam e1 l1 (open_term (ELit True) t)) \<Longrightarrow> (rtyping sigm eq ob gam e2 l2 (open_term (ELit False) t)) \<Longrightarrow> (scoped t (Suc 0)) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> rtyping sigm eq ob gam (EIte False e0 e1 e2) l (open_term e0 t)"
| RIfNoDep: "(rtyping sigm eq ob gam e0 l0 (EBool False)) \<Longrightarrow> (rtyping sigm eq ob gam e1 l1 t) \<Longrightarrow> (rtyping sigm eq ob gam e2 l2 t) \<Longrightarrow> (l = ((l0 \<or> l1) \<or> l2)) \<Longrightarrow> rtyping sigm eq ob gam (EIte False e0 e1 e2) l t"
| RCase: "(rtyping sigm eq ob gam e0 False (ESum False t1 t2)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (False, t1) gam) (open_term (EFVar x) e1) l1 (open_term (EInj False True (ESum False t1 t2) (EFVar x)) t))) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (False, t2) gam) (open_term (EFVar x) e2) l2 (open_term (EInj False False (ESum False t1 t2) (EFVar x)) t))) \<Longrightarrow> (scoped t (Suc 0)) \<Longrightarrow> (l = (l1 \<or> l2)) \<Longrightarrow> rtyping sigm eq ob gam (ECase False e0 e1 e2) l (open_term e0 t)"
| RCaseNoDep: "(rtyping sigm eq ob gam e0 l0 (ESum False t1 t2)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (l0, t1) gam) (open_term (EFVar x) e1) l1 t)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (l0, t2) gam) (open_term (EFVar x) e2) l2 t)) \<Longrightarrow> (scoped t 0) \<Longrightarrow> (l = ((l0 \<or> l1) \<or> l2)) \<Longrightarrow> rtyping sigm eq ob gam (ECase False e0 e1 e2) l t"
| RFold: "((fmlookup sigm X) = (Some (DADT t))) \<Longrightarrow> (rtyping sigm eq ob gam e l t) \<Longrightarrow> rtyping sigm eq ob gam (EFold X e) l (EGVar X)"
| RUnfold: "((fmlookup sigm X) = (Some (DADT t))) \<Longrightarrow> (rtyping sigm eq ob gam e l (EGVar X)) \<Longrightarrow> scoped t 0 \<Longrightarrow> rtyping sigm eq ob gam (EUnfold X e) l t"
| RSec: "(rtyping sigm eq ob gam e l (EBool False)) \<Longrightarrow> rtyping sigm eq ob gam (ESec e) l (EBool True)"
| RMux: "(rtyping sigm eq ob gam e0 False (EBool True)) \<Longrightarrow> (rtyping sigm eq ob gam e1 False t) \<Longrightarrow> (rtyping sigm eq ob gam e2 False t) \<Longrightarrow> (ob t) \<Longrightarrow> rtyping sigm eq ob gam (EMux e0 e1 e2) False t"
| ROInj: "(rtyping sigm eq ob gam e False (if b then t1 else t2)) \<Longrightarrow> (ob (ESum True t1 t2)) \<Longrightarrow> scoped (ESum True t1 t2) 0 \<Longrightarrow> rkind sigm eq ob gam (ESum True t1 t2) \<Longrightarrow> rtyping sigm eq ob gam (EInj True b (ESum True t1 t2) e) False (ESum True t1 t2)"
| ROIf: "(rtyping sigm eq ob gam e0 False (EBool True)) \<Longrightarrow> (rtyping sigm eq ob gam e1 l1 t) \<Longrightarrow> (rtyping sigm eq ob gam e2 l2 t) \<Longrightarrow> (scoped t 0) \<Longrightarrow> rtyping sigm eq ob gam (EIte True e0 e1 e2) True t"
| ROCase: "(rtyping sigm eq ob gam e0 False (ESum True t1 t2)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L1)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (False, t1) gam) (open_term (EFVar x) e1) l1 t)) \<Longrightarrow> (\<forall>x. (\<not> (x \<in> set L2)) \<longrightarrow> (rtyping sigm eq ob (fmupd x (False, t2) gam) (open_term (EFVar x) e2) l2 t)) \<Longrightarrow> (scoped t 0) \<Longrightarrow> rtyping sigm eq ob gam (ECase True e0 e1 e2) True t"
| RTape: "(rtyping sigm eq ob gam e l t) \<Longrightarrow> (ob t) \<Longrightarrow> rtyping sigm eq ob gam (ETape e) False t"
| RBoxedLit: "rtyping sigm eq ob gam (EBoxedLit b) False (EBool True)"
| RBoxedInj: "(ovalty (EBoxedInj b w v) w) \<Longrightarrow> rtyping sigm eq ob gam (EBoxedInj b w v) False w"
| RConv: "(rtyping sigm eq ob gam e l' t') \<Longrightarrow> (eq t' t) \<Longrightarrow> (scoped t 0) \<Longrightarrow> (l' \<longrightarrow> l) \<Longrightarrow> rtyping sigm eq ob gam e l t"
| RKADT: "fmlookup sigm X = Some (DADT u) \<Longrightarrow> rkind sigm eq ob gam (EGVar X)"
| RKUnit: "rkind sigm eq ob gam EUnitT"
| RKBool: "rkind sigm eq ob gam (EBool b)"
| RKProd: "rkind sigm eq ob gam x \<Longrightarrow> rkind sigm eq ob gam y \<Longrightarrow> rkind sigm eq ob gam (EProd x y)"
| RKSum: "rkind sigm eq ob gam x \<Longrightarrow> rkind sigm eq ob gam y \<Longrightarrow> rkind sigm eq ob gam (ESum l x y)"
| RKPi: "scoped (EPi l t u) 0 \<Longrightarrow> rkind sigm eq ob gam (EPi l t u)"
| RKOADT: "fmlookup sigm X = Some (DOADT u b) \<Longrightarrow> rtyping sigm eq ob gam e False u \<Longrightarrow>
    rkind sigm eq ob gam (EApp (EGVar X) e)"
| RKIf: "rtyping sigm eq ob gam e False (EBool False) \<Longrightarrow>
    rkind sigm eq ob gam a \<Longrightarrow> rkind sigm eq ob gam b \<Longrightarrow> rkind sigm eq ob gam (EIte False e a b)"
| RKCase: "rtyping sigm eq ob gam e False (ESum False x y) \<Longrightarrow>
   (\<forall>z. z \<notin> set L1 \<longrightarrow> rkind sigm eq ob (fmupd z (False,x) gam) (open_term (EFVar z) a)) \<Longrightarrow>
   (\<forall>z. z \<notin> set L2 \<longrightarrow> rkind sigm eq ob (fmupd z (False,y) gam) (open_term (EFVar z) b)) \<Longrightarrow>
   rkind sigm eq ob gam (ECase False e a b)"
| RKLet: "rtyping sigm eq ob gam e False s \<Longrightarrow>
   (\<forall>z. z \<notin> set L \<longrightarrow> rkind sigm eq ob (fmupd z (False,s) gam) (open_term (EFVar z) t)) \<Longrightarrow>
   rkind sigm eq ob gam (ELet e t)"

lemma cofinite_subject_scope:
  assumes "\<forall>x::string. x \<notin> set L \<longrightarrow> P x \<and> scoped (open_term (EFVar x) a) 0"
  shows "scoped a (Suc 0)"
  using assms cofinite_right by simp

lemma relaxed_scoped:
  "rtyping g eq ob gam e l t \<Longrightarrow> scoped e 0 \<and> scoped t 0"
  "rkind g eq ob gam t \<Longrightarrow> scoped t 0"
proof (induction rule: rtyping_rkind.inducts)
  case (RAbs L l2 t2 gam e l1 t1)
  have h: "\<forall>x. x \<notin> set L \<longrightarrow>
      rtyping g eq ob (fmupd x (l2,t2) gam) (open_term (EFVar x) e) l1 (open_term (EFVar x) t1)
      \<and> scoped (open_term (EFVar x) e) 0 \<and> scoped (open_term (EFVar x) t1) 0"
    using RAbs by blast
  then have sc: "scoped e (Suc 0)" "scoped t1 (Suc 0)"
    using fresh_name[where S="set L",OF finite_set] by auto
  from RAbs.hyps sc show ?case by simp
next
  case (RLet gam e1 l1 t1 L e2 l2 t2 l)
  have h: "\<forall>x. x \<notin> set L \<longrightarrow>
      rtyping g eq ob (fmupd x (l1,t1) gam) (open_term (EFVar x) e2) l2 (open_term (EFVar x) t2)
      \<and> scoped (open_term (EFVar x) e2) 0 \<and> scoped (open_term (EFVar x) t2) 0"
    using RLet by blast
  then have sc: "scoped e2 (Suc 0)" "scoped t2 (Suc 0)"
    using fresh_name[where S="set L",OF finite_set] by auto
  from RLet sc show ?case by (auto intro: scope_open)
next
  case (RCase gam e0 t1 t2 L1 e1 l1 t L2 e2 l2 l)
  obtain x y where "x \<notin> set L1" "y \<notin> set L2"
    using fresh_name[where S="set L1",OF finite_set] fresh_name[where S="set L2",OF finite_set] by blast
  with RCase show ?case by (auto intro: scope_open)
next
  case (RCaseNoDep gam e0 l0 t1 t2 L1 e1 l1 t L2 e2 l2 l)
  obtain x y where "x \<notin> set L1" "y \<notin> set L2"
    using fresh_name[where S="set L1",OF finite_set] fresh_name[where S="set L2",OF finite_set] by blast
  with RCaseNoDep show ?case by auto
next
  case (ROCase gam e0 t1 t2 L1 e1 l1 t L2 e2 l2)
  obtain x y where "x \<notin> set L1" "y \<notin> set L2"
    using fresh_name[where S="set L1",OF finite_set] fresh_name[where S="set L2",OF finite_set] by blast
  with ROCase show ?case by auto
next
  case (RKCase gam e x y L1 a L2 b)
  obtain z w where "z \<notin> set L1" "w \<notin> set L2"
    using fresh_name[OF finite_set,of L1] fresh_name[OF finite_set,of L2] by blast
  with RKCase show ?case by auto
next
  case (RKLet gam e s L t)
  obtain z where "z \<notin> set L" using fresh_name[OF finite_set,of L] by blast
  with RKLet show ?case by auto
qed (auto intro: scope_open dest: ovalty_values otval_scoped elim: oval.cases split: if_splits)

lemmas relaxed_type_scope = relaxed_scoped(1)
lemmas relaxed_kind_scope = relaxed_scoped(2)

lemmas rtyping_only_induct [consumes 1, case_names RFVar RUnit RLit RFun RAbs RLet RApp RPair
 RProj RInj RIf RIfNoDep RCase RCaseNoDep RFold RUnfold RSec RMux ROInj ROIf ROCase RTape RBoxedLit RBoxedInj RConv] =
  rtyping_rkind.inducts(1)[where ?P2.0="\<lambda>_ _. True", simplified True_implies_equals implies_True_equals]

locale runtime_type_model =
  fixes g :: gctx and eq :: "expr \<Rightarrow> expr \<Rightarrow> bool" and ob :: "expr \<Rightarrow> bool"
  assumes global_ok: "gctx_typing g"
    and eq_refl: "eq t t"
    and eq_sym: "eq t u \<Longrightarrow> eq u t"
    and eq_trans: "eq t u \<Longrightarrow> eq u v \<Longrightarrow> eq t v"
    and prod_intro: "eq a a' \<Longrightarrow> eq b b' \<Longrightarrow> eq (EProd a b) (EProd a' b')"
    and inj_intro: "eq t t' \<Longrightarrow> eq a a' \<Longrightarrow> eq (EInj l tag t a) (EInj l tag t' a')"
    and prod_inv: "eq (EProd a b) (EProd a' b') \<Longrightarrow> eq a a' \<and> eq b b'"
    and sum_inv: "eq (ESum l a b) (ESum l a' b') \<Longrightarrow> eq a a' \<and> eq b b'"
    and pi_inv: "eq (EPi l a b) (EPi l' a' b') \<Longrightarrow> scoped b (Suc 0) \<Longrightarrow> scoped b' (Suc 0) \<Longrightarrow> scoped v 0
      \<Longrightarrow> l = l' \<and> eq a a' \<and> eq (open_term v b) (open_term v b')"
    and adt_inv: "eq (EGVar X) (EGVar Y) \<Longrightarrow> fmlookup g X = Some (DADT a) \<Longrightarrow>
      fmlookup g Y = Some (DADT b) \<Longrightarrow> X = Y"
    and open_intro: "eq a b \<Longrightarrow> scoped a 0 \<Longrightarrow> scoped b 0 \<Longrightarrow>
      scoped t (Suc 0) \<Longrightarrow> eq (open_term a t) (open_term b t)"
    and step_eq: "step g e u \<Longrightarrow> scoped e 0 \<Longrightarrow> eq e u"
    and canonical_unique: "otval a \<Longrightarrow> otval b \<Longrightarrow> eq a b \<Longrightarrow> a = b"
    and ob_eq: "eq a b \<Longrightarrow> ob a \<Longrightarrow> ob b"
    and ob_prod: "ob (EProd a b) \<Longrightarrow> ob a \<and> ob b"
    and ob_sum: "ob (ESum True a b) \<Longrightarrow> ob a \<and> ob b"
    and ob_not_public: "\<not> ob (EBool False)" "\<not> ob (EPi l a b)" "\<not> ob (ESum False a b)"
    and ob_not_adt: "fmlookup g X = Some (DADT t) \<Longrightarrow> \<not> ob (EGVar X)"
    and global_kbody: "fmlookup g X = Some (DOADT t u) \<Longrightarrow> \<exists>L. \<forall>x. x \<notin> set L \<longrightarrow>
      rkind g eq ob (fmupd x (False,t) gam) (open_term (EFVar x) u)"
    and instantiate_kind:
      "(\<forall>x. x \<notin> set L \<longrightarrow>
        rkind g eq ob (fmupd x (l,t) gam) (open_term (EFVar x) u)) \<Longrightarrow>
       rtyping g eq ob gam v l t \<Longrightarrow> rkind g eq ob gam (open_term v u)"
    and global_body: "fmlookup g X = Some (DFun (l,t) e) \<Longrightarrow> rtyping g eq ob gam e l t"
    and instantiate:
      "(\<forall>x. x \<notin> set L \<longrightarrow>
        rtyping g eq ob (fmupd x (l,t) gam) (open_term (EFVar x) e) q (open_term (EFVar x) u)) \<Longrightarrow>
       rtyping g eq ob gam v l t \<Longrightarrow> rtyping g eq ob gam (open_term v e) q (open_term v u)"
    and instantiate_case:
      "(\<forall>x. x \<notin> set L \<longrightarrow>
        rtyping g eq ob (fmupd x (l,t) gam) (open_term (EFVar x) e) q (open_term (EInj False tag w (EFVar x)) u)) \<Longrightarrow>
       rtyping g eq ob gam v l t \<Longrightarrow> rtyping g eq ob gam (open_term v e) q (open_term (EInj False tag w v) u)"
begin

abbreviation has_type where "has_type \<equiv> rtyping g eq ob"

lemma cast: "has_type gam e l t \<Longrightarrow> eq t u \<Longrightarrow> scoped u 0 \<Longrightarrow> has_type gam e l u"
  by (simp add: rtyping_rkind.RConv)

lemma raise_label: "has_type gam e l t \<Longrightarrow> (l \<longrightarrow> q) \<Longrightarrow> has_type gam e q t"
  by (blast intro: rtyping_rkind.RConv eq_refl dest: relaxed_scoped)

lemma open_already_scoped: "scoped u k \<Longrightarrow> open_rec k v u = u"
  by (induction u arbitrary: k) auto

lemma cofinite_simple:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow> has_type (fmupd x (l,t) gam) (open_term (EFVar x) e) q u"
    and a: "has_type gam v l t" and sc: "scoped u 0"
  shows "has_type gam (open_term v e) q u"
proof -
  have co': "\<forall>x. x \<notin> set L \<longrightarrow> has_type (fmupd x (l,t) gam) (open_term (EFVar x) e) q (open_term (EFVar x) u)"
    using co sc by (simp add: open_already_scoped)
  from instantiate[OF co' a] sc show ?thesis by (simp add: open_already_scoped)
qed

end

fun free_names :: "expr \<Rightarrow> string set" where
  "free_names (EFVar x) = {x}"
| "free_names (EProd t1 t2) = free_names t1 \<union> free_names t2"
| "free_names (ESum l t1 t2) = free_names t1 \<union> free_names t2"
| "free_names (EPi l t1 t2) = free_names t1 \<union> free_names t2"
| "free_names (EAbs l t e0) = free_names t \<union> free_names e0"
| "free_names (EApp e1 e2) = free_names e1 \<union> free_names e2"
| "free_names (ELet e1 e2) = free_names e1 \<union> free_names e2"
| "free_names (EIte l e0 e1 e2) = free_names e0 \<union> free_names e1 \<union> free_names e2"
| "free_names (EPair e1 e2) = free_names e1 \<union> free_names e2"
| "free_names (EProj b e0) = free_names e0"
| "free_names (EInj l b t e0) = free_names t \<union> free_names e0"
| "free_names (ECase l e0 e1 e2) = free_names e0 \<union> free_names e1 \<union> free_names e2"
| "free_names (EFold X e0) = free_names e0"
| "free_names (EUnfold X e0) = free_names e0"
| "free_names (ESec e0) = free_names e0"
| "free_names (ETape e0) = free_names e0"
| "free_names (EMux e0 e1 e2) = free_names e0 \<union> free_names e1 \<union> free_names e2"
| "free_names e = {}"

fun substitute :: "string \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr" where
  "substitute x v (EFVar y) = (if y = x then v else EFVar y)"
| "substitute x v (EProd t1 t2) = (EProd (substitute x v t1) (substitute x v t2))"
| "substitute x v (ESum l t1 t2) = (ESum l (substitute x v t1) (substitute x v t2))"
| "substitute x v (EPi l t1 t2) = (EPi l (substitute x v t1) (substitute x v t2))"
| "substitute x v (EAbs l t e0) = (EAbs l (substitute x v t) (substitute x v e0))"
| "substitute x v (EApp e1 e2) = (EApp (substitute x v e1) (substitute x v e2))"
| "substitute x v (ELet e1 e2) = (ELet (substitute x v e1) (substitute x v e2))"
| "substitute x v (EIte l e0 e1 e2) = (EIte l (substitute x v e0) (substitute x v e1) (substitute x v e2))"
| "substitute x v (EPair e1 e2) = (EPair (substitute x v e1) (substitute x v e2))"
| "substitute x v (EProj b e0) = (EProj b (substitute x v e0))"
| "substitute x v (EInj l b t e0) = (EInj l b (substitute x v t) (substitute x v e0))"
| "substitute x v (ECase l e0 e1 e2) = (ECase l (substitute x v e0) (substitute x v e1) (substitute x v e2))"
| "substitute x v (EFold X e0) = (EFold X (substitute x v e0))"
| "substitute x v (EUnfold X e0) = (EUnfold X (substitute x v e0))"
| "substitute x v (ESec e0) = (ESec (substitute x v e0))"
| "substitute x v (ETape e0) = (ETape (substitute x v e0))"
| "substitute x v (EMux e0 e1 e2) = (EMux (substitute x v e0) (substitute x v e1) (substitute x v e2))"
| "substitute x v e = e"

lemma names_finite [simp]: "finite (free_names e)"
  by (induction e) simp_all

lemma name_not_free [simp]:
  "x \<notin> free_names e \<Longrightarrow> substitute x v e = e"
  by (induction e) auto

lemma substitute_scoped:
  "scoped e k \<Longrightarrow> scoped v 0 \<Longrightarrow> scoped (substitute x v e) k"
  by (induction e arbitrary: k) (auto intro: scoped_mono split: if_splits)

lemma open_scope_identity:
  "scoped e k \<Longrightarrow> open_rec k v e = e"
  by (induction e arbitrary: k) auto

lemma open_zero_scope_identity:
  "scoped e 0 \<Longrightarrow> open_rec k v e = e"
  by (rule open_scope_identity) (auto intro: scoped_mono)

lemma substitute_open:
  "scoped v 0 \<Longrightarrow> substitute x v (open_rec k w e) =
    open_rec k (substitute x v w) (substitute x v e)"
  by (induction e arbitrary: k) (auto simp: open_zero_scope_identity split: if_splits)

lemma substitute_fresh_open:
  "x \<notin> free_names e \<Longrightarrow>
    substitute x v (open_rec k (EFVar x) e) = open_rec k v e"
  by (induction e arbitrary: k) (auto split: if_splits)

lemma otval_names [simp]: "otval w \<Longrightarrow> free_names w = {}"
  by (induction rule: otval.induct) auto

lemma oval_names [simp]: "oval v \<Longrightarrow> free_names v = {}"
  by (induction rule: oval.induct) auto

lemma names_open_contains_aux:
  "x \<in> free_names e \<Longrightarrow> x \<in> free_names (open_rec k w e)"
  by (induction e arbitrary: k) auto

lemma names_open_contains:
  "free_names e \<subseteq> free_names (open_rec k w e)"
  by (rule subsetI) (rule names_open_contains_aux)

lemma context_subset_fmdom:
  "x \<notin> fmdom' G \<Longrightarrow> fmlookup G x = None"
  by (rule fmdom'_notD)

lemma cofinite_names:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow>
    free_names (open_term (f x) e) \<subseteq> insert x X"
  shows "free_names e \<subseteq> X"
proof
  fix z assume z: "z \<in> free_names e"
  obtain x where x: "x \<notin> set L \<union> {z}"
    using fresh_name[where S="set L \<union> {z}"] by auto
  from co x have n: "free_names (open_term (f x) e) \<subseteq> insert x X" by blast
  from z x n names_open_contains[of e 0 "f x"] show "z \<in> X" by blast
qed

lemma original_names:
  "typing g G e l t \<Longrightarrow> free_names e \<subseteq> fmdom' G"
  "kinding g G t k \<Longrightarrow> free_names t \<subseteq> fmdom' G"
proof (induction rule: typing_kinding.inducts)
  case (TAbs L g l2 t2 gam e l1 t1 k)
  have sc_e: "free_names e \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L and f=EFVar]) (use TAbs in auto)
  with TAbs show ?case by auto
next
  case (TLet g gam e1 l1 t1 L e2 l2 t2 l)
  have sc_e2: "free_names e2 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L and f=EFVar]) (use TLet in auto)
  with TLet show ?case by auto
next
  case (TCase g gam e0 t1 t2 L1 e1 l1 t L2 e2 l2 k l)
  have sc_e1: "free_names e1 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L1 and f=EFVar]) (use TCase in auto)
  have sc_e2: "free_names e2 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L2 and f=EFVar]) (use TCase in auto)
  with TCase sc_e1 sc_e2 show ?case by auto
next
  case (TCaseNoDep g gam e0 l0 t1 t2 L1 e1 l1 t L2 e2 l2 k l)
  have sc_e1: "free_names e1 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L1 and f=EFVar]) (use TCaseNoDep in auto)
  have sc_e2: "free_names e2 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L2 and f=EFVar]) (use TCaseNoDep in auto)
  with TCaseNoDep sc_e1 sc_e2 show ?case by auto
next
  case (TOCase g gam e0 t1 t2 L1 e1 l1 t L2 e2 l2 k)
  have sc_e1: "free_names e1 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L1 and f=EFVar]) (use TOCase in auto)
  have sc_e2: "free_names e2 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L2 and f=EFVar]) (use TOCase in auto)
  with TOCase sc_e1 sc_e2 show ?case by auto
next
  case (KPi L g l t1 gam t2 k2 k1)
  have sc_t2: "free_names t2 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L and f=EFVar]) (use KPi in auto)
  with KPi show ?case by auto
next
  case (KCase g gam e0 t1' t2' L1 t1 L2 t2)
  have sc_t1: "free_names t1 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L1 and f=EFVar]) (use KCase in auto)
  have sc_t2: "free_names t2 \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L2 and f=EFVar]) (use KCase in auto)
  with KCase sc_t1 sc_t2 show ?case by auto
next
  case (KLet g gam e t' L t)
  have sc_t: "free_names t \<subseteq> fmdom' gam"
    by (rule cofinite_names[where L=L and f=EFVar]) (use KLet in auto)
  with KLet show ?case by auto
qed (auto intro: fmdom'I)

definition context_included where
  "context_included G H \<longleftrightarrow>
     (\<forall>x p. fmlookup G x = Some p \<longrightarrow> fmlookup H x = Some p)"

lemma context_included_update:
  "context_included G H \<Longrightarrow> context_included (fmupd x t G) (fmupd x t H)"
  by (auto simp: context_included_def)

lemma context_included_fresh:
  "fmlookup G x = None \<Longrightarrow> context_included G (fmupd x t G)"
  by (auto simp: context_included_def)

lemma context_included_empty [simp]: "context_included fmempty G"
  by (simp add: context_included_def)

lemma relaxed_weaken:
  "rtyping g eq ob G e l t \<Longrightarrow> context_included G H \<Longrightarrow> rtyping g eq ob H e l t"
  "rkind g eq ob G a \<Longrightarrow> context_included G K \<Longrightarrow> rkind g eq ob K a"
proof (induction arbitrary: H and K rule: rtyping_rkind.inducts)
  case RFVar
  then show ?case by (auto simp: context_included_def intro: rtyping_rkind.RFVar)
next
  case RAbs
  then show ?case by (blast intro: rtyping_rkind.RAbs context_included_update)
next
  case RLet
  then show ?case by (blast intro: rtyping_rkind.RLet context_included_update)
next
  case RCase
  then show ?case by (blast intro: rtyping_rkind.RCase context_included_update)
next
  case RCaseNoDep
  then show ?case by (blast intro: rtyping_rkind.RCaseNoDep context_included_update)
next
  case ROCase
  then show ?case by (blast intro: rtyping_rkind.ROCase context_included_update)
next
  case RKCase
  then show ?case by (blast intro: rtyping_rkind.RKCase context_included_update)
next
  case RKLet
  then show ?case by (blast intro: rtyping_rkind.RKLet context_included_update)
qed (blast intro: rtyping_rkind.intros)+

lemma lc_implies_scoped: "lc e \<Longrightarrow> scoped e 0"
  by (induction rule: lc.induct) (auto dest: cofinite_right oval_scoped)

lemma open_name_size [simp]: "size (open_rec k (EFVar x) b) = size b"
  by (induction b arbitrary: k) auto

lemma lc_open_case:
  "(\<And>x. lc (open_term (EFVar x) e1)) \<Longrightarrow>
   (\<And>x. lc (open_term (EFVar x) e2)) \<Longrightarrow> lc e0 \<Longrightarrow> lc (ECase l e0 e1 e2)"
  by (rule lc.LCCase) auto

lemma scoped_implies_lc:
  "scoped e 0 \<Longrightarrow> lc e"
proof (induction e rule: measure_induct_rule[of size])
  case (less e)
  show ?case
  proof (cases e)
    case (EBVar n)
    with less.prems show ?thesis by simp
  next
    case (EPi l t u)
    from EPi less.prems have t: "scoped t 0" and u: "scoped u 1" by simp_all
    have "lc t" using less.IH[of t] t EPi by simp
    moreover have "lc (open_term (EFVar x) u)" for x
      using less.IH[of "open_term (EFVar x) u"] u EPi by simp
    ultimately show ?thesis unfolding EPi by (intro lc.LCPi) auto
  next
    case (EAbs l t u)
    from EAbs less.prems have t: "scoped t 0" and u: "scoped u 1" by simp_all
    have "lc t" using less.IH[of t] t EAbs by simp
    moreover have "lc (open_term (EFVar x) u)" for x
      using less.IH[of "open_term (EFVar x) u"] u EAbs by simp
    ultimately show ?thesis unfolding EAbs by (intro lc.LCAbs) auto
  next
    case (ELet t u)
    from ELet less.prems have t: "scoped t 0" and u: "scoped u 1" by simp_all
    have "lc t" using less.IH[of t] t ELet by simp
    moreover have "lc (open_term (EFVar x) u)" for x
      using less.IH[of "open_term (EFVar x) u"] u ELet by simp
    ultimately show ?thesis unfolding ELet by (intro lc.LCLet) auto
  next
    case (ECase l t u v)
    from ECase less.prems have t: "scoped t 0" and u: "scoped u 1" and v: "scoped v 1" by simp_all
    have "lc t" using less.IH[of t] t ECase by simp
    moreover have "lc (open_term (EFVar x) u)" for x
      using less.IH[of "open_term (EFVar x) u"] u ECase by simp
    moreover have "lc (open_term (EFVar x) v)" for x
      using less.IH[of "open_term (EFVar x) v"] v ECase by simp
    ultimately show ?thesis unfolding ECase by (intro lc_open_case) auto
  qed (use less in \<open>auto intro!: lc.intros(1,2,7-24)\<close>)
qed

lemma pared_scope:
  "pared g e u \<Longrightarrow> gctx_typing g \<Longrightarrow> scoped e 0 \<and> scoped u 0"
proof (induction rule: pared.induct)
  case (RApp g e1 e1' L e2 e2' t l)
  have "scoped e2 (Suc 0)" "scoped e2' (Suc 0)"
    using RApp cofinite_right[where Q="scoped e2 (Suc 0) \<and> scoped e2' (Suc 0)"] by auto
  with RApp show ?case by (auto intro: scope_open dest: lc_implies_scoped)
next
  case RLet
  then show ?case by (auto intro: scope_open dest: cofinite_right)
next
  case RCase
  then show ?case by (auto intro: scope_open dest: cofinite_right lc_implies_scoped)
next
  case ROADT
  then show ?case by (auto intro: scope_open dest: scope_global_oadt)
next
  case (ROCase v v1 w1 v2 w2 L1 sigm e1 e1' L2 e2 e2' b)
  have h1: "scoped e1 1 \<and> scoped e1' 1" and h2: "scoped e2 1 \<and> scoped e2' 1"
    using ROCase cofinite_right[where L=L1 and Q="scoped e1 1 \<and> scoped e1' 1"]
                 cofinite_right[where L=L2 and Q="scoped e2 1 \<and> scoped e2' 1"]
    by simp_all
  from ovalty_values[OF ROCase.hyps(2)] ovalty_values[OF ROCase.hyps(3)] h1 h2 ROCase.hyps(1)
  show ?case by (auto intro: scope_open oval_scoped otval.OVOSum split: if_splits)
qed (auto intro: scope_open dest: cofinite_right lc_implies_scoped typed_global_function
    scoped_subject(1) ovalty_values oval_scoped otval_scoped split: if_splits)

lemma pared_refl_scoped:
  "scoped e 0 \<Longrightarrow> pared g e e"
  by (rule pared.RRefl[OF scoped_implies_lc])

lemma pared_open_reflexive:
  "scoped e 1 \<Longrightarrow> \<forall>x. x \<notin> set L \<longrightarrow> pared g (open_term (EFVar x) e) (open_term (EFVar x) e)"
  by (simp add: pared_refl_scoped)

lemma step_pared_scoped: "step g e u \<Longrightarrow> scoped e 0 \<Longrightarrow> pared g e u"
proof (induction rule: step.induct)
  case SApp
  show ?case
    by (rule pared.RApp) (use SApp in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SLet
  show ?case
    by (rule pared.RLet) (use SLet in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SIf
  show ?case
    by (rule pared.RIf) (use SIf in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SCase
  show ?case
    by (rule pared.RCase) (use SCase in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SProj
  show ?case
    by (rule pared.RProj) (use SProj in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SUnfold
  show ?case
    by (rule pared.RFold) (use SUnfold in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SFun
  show ?case
    by (rule pared.RFun) (use SFun in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SOADT
  show ?case
    by (rule pared.ROADT) (use SOADT in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SSec
  show ?case
    by (rule pared.RSec; use SSec in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SOInj
  show ?case
    by (rule pared.ROInj) (use SOInj in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SMux
  show ?case
    by (rule pared.RMux) (use SMux in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case SOCase
  show ?case
    by (rule pared.ROCase) (use SOCase in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case STapeOIf
  show ?case
    by (rule pared.RTapeOIf) (use STapeOIf in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case STapePair
  show ?case
    by (rule pared.RTapePair) (use STapePair in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case STapeUnitV
  show ?case
    by (rule pared.RTapeUnitV; use STapeUnitV in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case STapeBoxedLit
  show ?case
    by (rule pared.RTapeBoxedLit; use STapeBoxedLit in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case STapeBoxedInj
  show ?case
    by (rule pared.RTapeBoxedInj) (use STapeBoxedInj in \<open>auto intro: pared_refl_scoped pared_open_reflexive scoped_implies_lc\<close>)
next
  case (SOIf ct a b g q)
  from SOIf.hyps(1) show ?case
  proof (cases rule: lectx.cases)
    case LCtxApp
    show ?thesis unfolding LCtxApp
      by (rule pared.ROIfApp) (use SOIf.prems LCtxApp in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case LCtxSec
    show ?thesis unfolding LCtxSec
      by (rule pared.ROIfSec) (use SOIf.prems LCtxSec in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case LCtxIf
    show ?thesis unfolding LCtxIf
      by (rule pared.ROIfIf) (use SOIf.prems LCtxIf in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case LCtxProj
    show ?thesis unfolding LCtxProj
      by (rule pared.ROIfProj) (use SOIf.prems LCtxProj in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case LCtxCase
    show ?thesis unfolding LCtxCase
      by (rule pared.ROIfCase) (use SOIf.prems LCtxCase in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case LCtxUnfold
    show ?thesis unfolding LCtxUnfold
      by (rule pared.ROIfUnfold) (use SOIf.prems LCtxUnfold in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  qed
next
  case (SCtx ct g e u)
  from SCtx.hyps(1) show ?case
  proof (cases rule: ectx.cases)
    case CtxProd1
    show ?thesis unfolding CtxProd1
      by (rule pared.RCgrProd) (use SCtx.IH SCtx.prems CtxProd1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxProd2
    show ?thesis unfolding CtxProd2
      by (rule pared.RCgrProd) (use SCtx.IH SCtx.prems CtxProd2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOSum1
    show ?thesis unfolding CtxOSum1
      by (rule pared.RCgrSum) (use SCtx.IH SCtx.prems CtxOSum1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOSum2
    show ?thesis unfolding CtxOSum2
      by (rule pared.RCgrSum) (use SCtx.IH SCtx.prems CtxOSum2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxApp1
    show ?thesis unfolding CtxApp1
      by (rule pared.RCgrApp) (use SCtx.IH SCtx.prems CtxApp1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxApp2
    show ?thesis unfolding CtxApp2
      by (rule pared.RCgrApp) (use SCtx.IH SCtx.prems CtxApp2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxLet
    show ?thesis unfolding CtxLet
      by (rule pared.RCgrLet) (use SCtx.IH SCtx.prems CtxLet in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxSec
    show ?thesis unfolding CtxSec
      by (rule pared.RCgrSec) (use SCtx.IH SCtx.prems CtxSec in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxIf
    show ?thesis unfolding CtxIf
      by (rule pared.RCgrIf) (use SCtx.IH SCtx.prems CtxIf in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOIf1
    show ?thesis unfolding CtxOIf1
      by (rule pared.RCgrIf) (use SCtx.IH SCtx.prems CtxOIf1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOIf2
    show ?thesis unfolding CtxOIf2
      by (rule pared.RCgrIf) (use SCtx.IH SCtx.prems CtxOIf2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOIf3
    show ?thesis unfolding CtxOIf3
      by (rule pared.RCgrIf) (use SCtx.IH SCtx.prems CtxOIf3 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxPair1
    show ?thesis unfolding CtxPair1
      by (rule pared.RCgrPair) (use SCtx.IH SCtx.prems CtxPair1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxPair2
    show ?thesis unfolding CtxPair2
      by (rule pared.RCgrPair) (use SCtx.IH SCtx.prems CtxPair2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxProj
    show ?thesis unfolding CtxProj
      by (rule pared.RCgrProj) (use SCtx.IH SCtx.prems CtxProj in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxInj
    show ?thesis unfolding CtxInj
      by (rule pared.RCgrInj) (use SCtx.IH SCtx.prems CtxInj in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOInj1
    show ?thesis unfolding CtxOInj1
      by (rule pared.RCgrInj) (use SCtx.IH SCtx.prems CtxOInj1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOInj2
    show ?thesis unfolding CtxOInj2
      by (rule pared.RCgrInj) (use SCtx.IH SCtx.prems CtxOInj2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxCase
    show ?thesis unfolding CtxCase
      by (rule pared.RCgrCase) (use SCtx.IH SCtx.prems CtxCase in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxOCase
    show ?thesis unfolding CtxOCase
      by (rule pared.RCgrCase) (use SCtx.IH SCtx.prems CtxOCase in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxFold
    show ?thesis unfolding CtxFold
      by (rule pared.RCgrFold) (use SCtx.IH SCtx.prems CtxFold in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxUnfold
    show ?thesis unfolding CtxUnfold
      by (rule pared.RCgrUnfold) (use SCtx.IH SCtx.prems CtxUnfold in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxTape
    show ?thesis unfolding CtxTape
      by (rule pared.RCgrTape) (use SCtx.IH SCtx.prems CtxTape in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxMux1
    show ?thesis unfolding CtxMux1
      by (rule pared.RCgrMux) (use SCtx.IH SCtx.prems CtxMux1 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxMux2
    show ?thesis unfolding CtxMux2
      by (rule pared.RCgrMux) (use SCtx.IH SCtx.prems CtxMux2 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  next
    case CtxMux3
    show ?thesis unfolding CtxMux3
      by (rule pared.RCgrMux) (use SCtx.IH SCtx.prems CtxMux3 in \<open>auto intro: pared_refl_scoped pared_open_reflexive\<close>)
  qed
qed

lemma pared_equiv_scope:
  "pared_equiv g e u \<Longrightarrow> gctx_typing g \<Longrightarrow> scoped e 0 \<Longrightarrow> scoped u 0"
  by (induction rule: pared_equiv.induct) (auto dest: pared_scope)

context runtime_type_model
begin

fun principal where
  "principal gam (EAbs l ann e) p t =
    (\<exists>cod L. t = EPi l ann cod \<and> (\<forall>x. x \<notin> set L \<longrightarrow>
     has_type (fmupd x (l,ann) gam) (open_term (EFVar x) e) p (open_term (EFVar x) cod)))"
| "principal gam (EPair a b) p t =
    (\<exists>l m u v. t = EProd u v \<and> p = (l \<or> m) \<and>
      has_type gam a l u \<and> has_type gam b m v)"
| "principal gam (EFold X a) p t =
    (\<exists>u. t = EGVar X \<and> fmlookup g X = Some (DADT u) \<and> has_type gam a p u)"
| "principal gam (EInj False b ann a) p t =
    (\<exists>u v. t = ann \<and> ann = ESum False u v \<and> has_type gam a p (if b then u else v))"
| "principal gam (EIte True q a b) p t =
    (p \<and> has_type gam q False (EBool True) \<and> (\<exists>x y. has_type gam a x t \<and> has_type gam b y t))"
| "principal gam (EBoxedInj b w v) p t = (\<not> p \<and> t = w \<and> ovalty (EBoxedInj b w v) w)"
| "principal gam EUnitV p t = (\<not> p \<and> t = EUnitT)"
| "principal gam (EBoxedLit b) p t = (\<not> p \<and> t = EBool True)"
| "principal gam (EGVar X) p t = (\<exists>e. fmlookup g X = Some (DFun (p,t) e))"
| "principal gam e p t = True"

lemma principal_type:
  "has_type gam e l t \<Longrightarrow>
   \<exists>p u. principal gam e p u \<and> (p \<longrightarrow> l) \<and> eq u t"
proof (induction rule: rtyping_only_induct)
  case (RAbs L l2 t2 gam e l1 t1)
  have a: "principal gam (EAbs l2 t2 e) l1 (EPi l2 t2 t1)" using RAbs by (simp; blast)
  show ?case using a by (blast intro: eq_refl)
next
  case (RPair gam e1 l1 t1 e2 l2 t2 l)
  have a: "principal gam (EPair e1 e2) (l1 \<or> l2) (EProd t1 t2)" using RPair.hyps by (simp; blast)
  show ?case using a by (blast intro: eq_refl)
next
  case RConv
  then show ?case by (blast intro: eq_trans)
qed (auto intro: eq_refl)

lemma oif_type:
  assumes rt: "has_type gam (EIte True q a b) l t"
  shows "l \<and> has_type gam q False (EBool True) \<and> (\<exists>x y. has_type gam a x t \<and> has_type gam b y t)"
proof -
  have st: "scoped t 0" using relaxed_type_scope[OF rt] by simp
  from principal_type[OF rt] obtain u x y where q: "has_type gam q False (EBool True)"
    and t: "has_type gam a x u" "has_type gam b y u" and eq: "eq u t" and l: "l" by auto
  from q l cast[OF t(1) eq st] cast[OF t(2) eq st] show ?thesis by blast
qed

lemma inert_global_type:
  "has_type gam (EGVar X) l t \<Longrightarrow> fmlookup g X = Some (DOADT s b) \<Longrightarrow> False"
  by (drule principal_type) auto

lemma beta_typed:
  assumes fn: "has_type gam (EAbs l ann e) p (EPi k d cod)" and a: "has_type gam v k d"
  shows "has_type gam (open_term v e) p (open_term v cod)"
proof -
  from principal_type[OF fn]
  obtain q u L where eq: "eq (EPi l ann u) (EPi k d cod)"
    and lp: "q \<longrightarrow> p"
    and h: "\<forall>x. x \<notin> set L \<longrightarrow>
        has_type (fmupd x (l,ann) gam) (open_term (EFVar x) e) q (open_term (EFVar x) u)" by auto
  have vs: "scoped v 0" using relaxed_type_scope[OF a] by simp
  have ats: "scoped ann 0" and bs: "scoped cod (Suc 0)" using relaxed_type_scope[OF fn] by simp_all
  have su: "scoped u (Suc 0)"
  proof -
    obtain x where x: "x \<notin> set L" using fresh_name[OF finite_set,of L] by blast
    with h have "has_type (fmupd x (l,ann) gam) (open_term (EFVar x) e) q (open_term (EFVar x) u)" by blast
    from relaxed_type_scope[OF this] show ?thesis by simp
  qed
  from pi_inv[OF eq su bs vs] have labels: "l = k" and dom: "eq ann d"
    and cod: "eq (open_term v u) (open_term v cod)" by auto
  have a': "has_type gam v l ann" using cast[OF a eq_sym[OF dom] ats] labels by simp
  have red: "has_type gam (open_term v e) q (open_term v u)" by (rule instantiate[OF h a'])
  show ?thesis by (rule raise_label[OF cast[OF red cod scope_open[OF bs vs]] lp])
qed

lemma typed_pair_at_product:
  assumes t: "has_type gam (EPair a b) l (EProd x y)"
  shows "\<exists>p q. has_type gam a p x \<and> has_type gam b q y \<and> ((p \<or> q) \<longrightarrow> l)"
proof -
  obtain p q u v where eq: "eq (EProd u v) (EProd x y)" and label: "(p \<or> q) \<longrightarrow> l"
    and sub: "has_type gam a p u" "has_type gam b q v" using principal_type[OF t] by auto
  have sc: "scoped x 0" "scoped y 0" using relaxed_type_scope[OF t] by simp_all
  from prod_inv[OF eq] have "eq u x" "eq v y" by auto
  from cast[OF sub(1) this(1) sc(1)] cast[OF sub(2) this(2) sc(2)] label
  show ?thesis by blast
qed

lemma typed_pair_at_oblivious_type:
  assumes t: "has_type gam (EPair a b) l T" and ot: "ob T"
  shows "\<exists>p q u v. has_type gam a p u \<and> has_type gam b q v \<and> ob u \<and> ob v \<and> eq (EProd u v) T"
proof -
  obtain p q u v where eq: "eq (EProd u v) T"
    and sub: "has_type gam a p u" "has_type gam b q v" using principal_type[OF t] by auto
  have op: "ob (EProd u v)" by (rule ob_eq[OF eq_sym[OF eq] ot])
  from ob_prod[OF op] sub eq show ?thesis by blast
qed

lemma public_injection_argument:
  assumes s: "has_type gam (EInj False b ann v) l (ESum False x y)"
  shows "has_type gam v l (if b then x else y) \<and> eq ann (ESum False x y)"
proof -
  obtain p u w where tag: "ann = ESum False u w" and eq: "eq ann (ESum False x y)"
    and lab: "p \<longrightarrow> l" and v: "has_type gam v p (if b then u else w)"
    using principal_type[OF s] by auto
  have sc: "scoped (if b then x else y) 0" using relaxed_type_scope[OF s] by simp
  have eq': "eq (ESum False u w) (ESum False x y)" using tag eq by simp
  from sum_inv[OF eq'] have teq: "eq (if b then u else w) (if b then x else y)"
    by simp
  from raise_label[OF cast[OF v teq sc] lab] eq show ?thesis by blast
qed

lemma unfold_argument:
  assumes t: "has_type gam (EFold Y e) l (EGVar X)" and x: "fmlookup g X = Some (DADT u)"
  shows "has_type gam e l u"
proof -
  obtain p v where y: "fmlookup g Y = Some (DADT v)" and e: "has_type gam e p v"
    and le: "p \<longrightarrow> l" and eq: "eq (EGVar Y) (EGVar X)" using principal_type[OF t] by auto
  from adt_inv[OF eq y x] y x have "u = v" by simp
  with raise_label[OF e le] show ?thesis by simp
qed

lemma boxed_injection_type:
  "has_type gam (EBoxedInj b w v) l t \<Longrightarrow> ovalty (EBoxedInj b w v) w \<and> eq w t"
  by (drule principal_type) auto

lemma boxed_atoms_low:
  "has_type gam e l t \<Longrightarrow> (e = EUnitV \<or> (\<exists>b. e = EBoxedLit b) \<or> (\<exists>b w v. e = EBoxedInj b w v)) \<Longrightarrow>
   has_type gam e False t"
  by (induction rule: rtyping_only_induct)
    (auto intro: rtyping_rkind.RUnit rtyping_rkind.RBoxedLit rtyping_rkind.RBoxedInj cast)

inductive_cases not_weak:
  "wval (EFVar x)" "wval (EGVar x)" "wval (ELet a b)" "wval (EApp a b)" "wval (EProj q a)"
  "wval (EUnfold x a)" "wval (ESec a)" "wval (ECase q a b c)" "wval (ETape a)" "wval (EMux a b c)"
  "wval (EIte False a b c)" "wval (EInj True q a b)"
inductive_cases weak_pair: "wval (EPair a b)"
inductive_cases weak_if: "wval (EIte True q a b)"

lemma oval_woval: "oval v \<Longrightarrow> woval v"
  by (induction rule: oval.induct) (auto intro: woval.intros)

lemma weak_oblivious:
  "has_type gam e l t \<Longrightarrow> wval e \<Longrightarrow> ob t \<Longrightarrow>
     woval e \<and> (\<not> l \<longrightarrow> oval e)"
proof (induction rule: rtyping_only_induct)
  case RConv
  then show ?case by (meson eq_sym ob_eq)
qed (auto elim!: not_weak weak_pair weak_if intro: woval.intros oval.intros oval_woval
          dest: ob_prod ovalty_values ob_not_adt simp: ob_not_public)

inductive_cases oval_pair_inv: "oval (EPair a b)"
inductive_cases not_oval:
  "oval (EFVar x)" "oval (EGVar x)" "oval (ELit b)" "oval (EAbs l a b)"
  "oval (EApp a b)" "oval (ELet a b)" "oval (EProj l a)" "oval (EInj l b a c)"
  "oval (EIte l q a b)" "oval (ECase l q a b)" "oval (EFold x e)" "oval (EUnfold x e)"
  "oval (ESec e)" "oval (EMux q a b)" "oval (ETape e)"

lemma oval_type_convertible:
  "has_type gam e l t \<Longrightarrow> oval e \<Longrightarrow> \<exists>w. ovalty e w \<and> eq w t"
proof (induction rule: rtyping_only_induct)
  case RConv
  then show ?case by (meson eq_trans)
qed (auto elim!: oval_pair_inv not_oval intro: ovalty.intros eq_refl prod_intro)

lemma oval_at_normal_type:
  assumes typing_fact: "has_type gam e l t" and v: "oval e" and t: "otval t"
  shows "ovalty e t"
proof -
  obtain w where w: "ovalty e w" and eq: "eq w t" using oval_type_convertible[OF typing_fact v] by blast
  have wt: "otval w" using ovalty_values[OF w] by blast
  from canonical_unique[OF wt t eq] w show ?thesis by simp
qed

lemma weak_oblivious_representations:
  assumes ty: "has_type gam a False t" "has_type gam b False t"
    and w: "wval a" "wval b" and ot: "ob t"
  shows "\<exists>w. ovalty a w \<and> ovalty b w"
proof -
  have a: "oval a" "oval b" using weak_oblivious[OF ty(1) w(1) ot] weak_oblivious[OF ty(2) w(2) ot] by simp_all
  obtain u v where shape: "ovalty a u" "ovalty b v" and eq: "eq u t" "eq v t"
    using oval_type_convertible[OF ty(1) a(1)] oval_type_convertible[OF ty(2) a(2)] by blast
  have wu: "otval u" "otval v" using ovalty_values[OF shape(1)] ovalty_values[OF shape(2)] by blast+
  have "u = v" by (rule canonical_unique[OF wu(1) wu(2) eq_trans[OF eq(1) eq_sym[OF eq(2)]]])
  with shape show ?thesis by blast
qed

end

context runtime_type_model
begin

lemma preserve_result_type:
  assumes st: "step g a b" and sa: "scoped a 0" and su: "scoped u (Suc 0)"
    and t: "has_type gam e l (open_term b u)"
  shows "has_type gam e l (open_term a u)"
proof -
  have sb: "scoped b 0" by (rule runtime_scope[OF st sa global_ok])
  have ab: "eq (open_term a u) (open_term b u)" by (rule open_intro[OF step_eq[OF st sa] sa sb su])
  show ?thesis by (rule cast[OF t eq_sym[OF ab] scope_open[OF su sa]])
qed

lemma typed_lift:
  assumes q: "has_type gam (EIte True c a b) l t"
    and each: "\<And>e p. has_type gam e p t \<Longrightarrow> \<exists>m. has_type gam (C e) m u"
    and sc: "scoped u 0"
  shows "has_type gam (EIte True c (C a) (C b)) l u"
proof -
  from oif_type[OF q] obtain x y where l: "l" and c: "has_type gam c False (EBool True)"
    and a: "has_type gam a x t" and b: "has_type gam b y t" by blast
  from each[OF a] each[OF b] obtain xa xb where
    A: "has_type gam (C a) xa u" and B: "has_type gam (C b) xb u" by blast
  from rtyping_rkind.ROIf[OF c A B sc] l show ?thesis by simp
qed

lemma cofinite_result_scope:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow>
    has_type (fmupd x (l,t) gam) (open_term (EFVar x) a) p (open_term (EFVar x) b)"
  shows "scoped b (Suc 0)"
proof -
  obtain x where "x \<notin> set L" using fresh_name[where S="set L",OF finite_set] by blast
  with co have "has_type (fmupd x (l,t) gam) (open_term (EFVar x) a) p (open_term (EFVar x) b)" by blast
  from relaxed_type_scope[OF this] show ?thesis by simp
qed

lemma typed_dependent_case_arm:
  assumes inj: "has_type gam (EInj False b ann v) False (ESum False x y)"
    and co: "\<forall>z. z \<notin> set L \<longrightarrow>
       has_type (fmupd z (False, if b then x else y) gam) (open_term (EFVar z) e) l
       (open_term (EInj False b (ESum False x y) (EFVar z)) t)"
    and st: "scoped t (Suc 0)"
  shows "has_type gam (open_term v e) l (open_term (EInj False b ann v) t)"
proof -
  from public_injection_argument[OF inj] have v: "has_type gam v False (if b then x else y)"
    and a: "eq ann (ESum False x y)" by auto
  have e: "has_type gam (open_term v e) l (open_term (EInj False b (ESum False x y) v) t)"
    by (rule instantiate_case[OF co v])
  have i: "scoped (EInj False b ann v) 0" "scoped (EInj False b (ESum False x y) v) 0"
    using relaxed_type_scope[OF inj] by simp_all
  have j: "eq (EInj False b (ESum False x y) v) (EInj False b ann v)"
    by (rule inj_intro[OF eq_sym[OF a] eq_refl])
  show ?thesis by (rule cast[OF e open_intro[OF j i(2) i(1) st] scope_open[OF st i(1)]])
qed

lemma ovalty_has_type:
  "ovalty v w \<Longrightarrow> has_type gam v False w"
  by (induction rule: ovalty.induct)
    (auto intro: rtyping_rkind.RUnit rtyping_rkind.RBoxedLit rtyping_rkind.RPair rtyping_rkind.RBoxedInj ovalty.OTOSum)

inductive_cases boxed_payload_type: "ovalty (EBoxedInj b (ESum True x y) v) w"
inductive_cases otval_sum: "otval (ESum True x y)"

lemma typed_oblivious_case_args:
  assumes typing_fact: "has_type gam (EBoxedInj b (ESum True x y) v) False (ESum True t u)"
    and fake: "ovalty v1 x" "ovalty v2 y"
  shows "has_type gam (if b then v else v1) False t \<and> has_type gam (if b then v2 else v) False u"
proof -
  from boxed_injection_type[OF typing_fact] have oval_fact: "ovalty (EBoxedInj b (ESum True x y) v) (ESum True x y)"
    and eq: "eq (ESum True x y) (ESum True t u)" by auto
  have payload: "ovalty v (if b then x else y)" using oval_fact by (cases rule: boxed_payload_type) simp
  have sel: "ovalty (if b then v else v1) x" "ovalty (if b then v2 else v) y"
    using fake payload by auto
  have sc: "scoped t 0" "scoped u 0" using relaxed_type_scope[OF typing_fact] by simp_all
  from sum_inv[OF eq] have "eq x t" "eq y u" by auto
  from cast[OF ovalty_has_type[OF sel(1)] this(1) sc(1)]
       cast[OF ovalty_has_type[OF sel(2)] this(2) sc(2)]
  show ?thesis by blast
qed

lemma typed_oblivious_injection:
  assumes e: "has_type gam v False (if b then x else y)"
    and w: "otval (ESum True x y)" and v: "oval v"
  shows "has_type gam (EBoxedInj b (ESum True x y) v) False (ESum True x y)"
proof -
  have t: "otval (if b then x else y)" "otval (if b then y else x)" using w by (cases b; auto elim: otval_sum)+
  show ?thesis by (rule rtyping_rkind.RBoxedInj[OF ovalty.OTOSum[OF oval_at_normal_type[OF e v t(1)] t(2)]])
qed

lemma step_oblivious_annotation:
  assumes v: "has_type gam e False (if b then x else y)"
    and w: "scoped (ESum True x y) 0" and o: "ob (ESum True x y)"
    and s: "step g (ESum True x y) w'" and k: "rkind g eq ob gam w'"
  shows "has_type gam (EInj True b w' e) False (ESum True x y)"
proof -
  obtain u t where w': "w' = ESum True u t" using s by (cases rule: step_ESum) auto
  have sc: "scoped w' 0" by (rule runtime_scope[OF s w global_ok])
  have eq: "eq (ESum True x y) w'" by (rule step_eq[OF s w])
  have es: "eq (ESum True x y) (ESum True u t)" using eq w' by simp
  have ar: "eq (if b then x else y) (if b then u else t)" using sum_inv[OF es] by simp
  have nc: "scoped (if b then u else t) 0" using sc w' by simp
  have "has_type gam (EInj True b w' e) False w'"
    using w' cast[OF v ar nc] ob_eq[OF eq o] sc k by (simp add: rtyping_rkind.ROInj)
  then show ?thesis by (rule cast[OF _ eq_sym[OF eq] w])
qed

lemma tape_lift:
  assumes t: "has_type gam (EIte True (EBoxedLit b) a c) l u" and o: "ob u"
  shows "has_type gam (EMux (EBoxedLit b) (ETape a) (ETape c)) False u"
  using oif_type[OF t] o by (blast intro: rtyping_rkind.RMux rtyping_rkind.RTape)

lemma tape_pair:
  assumes t: "has_type gam (EPair a b) l u" and o: "ob u"
  shows "has_type gam (EPair (ETape a) (ETape b)) False u"
proof -
  obtain p q x y where t: "has_type gam a p x" "has_type gam b q y"
    and o: "ob x" "ob y" and eq: "eq (EProd x y) u" using typed_pair_at_oblivious_type[OF t o] by blast
  have sc: "scoped u 0" using assms relaxed_type_scope by blast
  have "has_type gam (EPair (ETape a) (ETape b)) False (EProd x y)"
    using rtyping_rkind.RTape[OF t(1) o(1)] rtyping_rkind.RTape[OF t(2) o(2)] by (simp add: rtyping_rkind.RPair)
  then show ?thesis by (rule cast[OF _ eq sc])
qed

lemma relaxed_preservation:
  "has_type gam e l t \<Longrightarrow> step g e u \<Longrightarrow> has_type gam u l t"
  "rkind g eq ob gam e \<Longrightarrow> step g e v \<Longrightarrow> rkind g eq ob gam v"
proof (induction arbitrary: u and v rule: rtyping_rkind.inducts)
  case RFun
  then show ?case by (auto elim!: step_EGVar intro: global_body)
next
  case (RApp gam e1 l1 l2 t2 t1 e2)
  have s: "scoped e2 0" "scoped t1 (Suc 0)" using RApp relaxed_type_scope by fastforce+
  have rs: "scoped (open_term e2 t1) 0" by (rule scope_open[OF s(2) s(1)])
  from RApp.prems show ?case
  proof (cases rule: step_EApp)
    case SApp
    with RApp show ?thesis by (auto intro: beta_typed)
  next
    case SOADT
    with RApp show ?thesis by (blast dest: inert_global_type)
  next
    case InApp1
    with RApp show ?thesis by (blast intro: rtyping_rkind.RApp)
  next
    case (InApp2 a')
    with RApp s show ?thesis by (blast intro: rtyping_rkind.RApp preserve_result_type)
  next
    case LiftApp1
    from LiftApp1 RApp rs show ?thesis
      by (auto intro!: typed_lift[where C="\<lambda>x. EApp x e2"] intro: rtyping_rkind.RApp)
  qed
next
  case (RLet gam e1 l1 t1 L e2 l2 t2 l)
  have s: "scoped e1 0" using RLet relaxed_type_scope by blast
  have co: "\<forall>x. x \<notin> set L \<longrightarrow>
    has_type (fmupd x (l1,t1) gam) (open_term (EFVar x) e2) l2 (open_term (EFVar x) t2)"
    using RLet by blast
  have st: "scoped t2 (Suc 0)" by (rule cofinite_result_scope[OF co])
  from RLet.prems show ?case
  proof (cases rule: step_ELet)
    case SLet
    with instantiate[OF co RLet.IH(1)] RLet show ?thesis by (auto intro: raise_label)
  next
    case InLet
    with RLet s st co show ?thesis by (blast intro: rtyping_rkind.RLet preserve_result_type)
  qed
next
  case (RProj gam e l t1 t2 b)
  from RProj.prems show ?case
  proof (cases rule: step_EProj)
    case SProj
    with RProj show ?thesis
      by (auto dest!: typed_pair_at_product intro: raise_label split: if_splits)
  next
    case InProj
    with RProj.IH show ?thesis by (blast intro: rtyping_rkind.RProj)
  next
    case (LiftProj a c q)
    have sc: "scoped (if b then t1 else t2) 0" using RProj relaxed_type_scope by fastforce
    from LiftProj RProj have source: "has_type gam (EIte True (EBoxedLit q) a c) l (EProd t1 t2)" by simp
    have each: "\<And>e p. has_type gam e p (EProd t1 t2) \<Longrightarrow>
        \<exists>m. has_type gam (EProj b e) m (if b then t1 else t2)"
      by (blast intro: rtyping_rkind.RProj)
    from typed_lift[where C="EProj b",OF source each sc] LiftProj show ?thesis by simp
  qed
next
  case (RIf gam e0 e1 l1 t e2 l2 l)
  have sc: "scoped e0 0" using RIf relaxed_type_scope by blast
  from RIf.prems show ?case
  proof (cases rule: step_EIte)
    case SIf
    with RIf show ?thesis by (auto intro: raise_label split: if_splits)
  next
    case InIf
    with RIf sc show ?thesis by (blast intro: rtyping_rkind.RIf preserve_result_type)
  next
    case LiftIf
    with RIf show ?thesis by (blast dest: oif_type)
  qed simp_all
next
  case (RIfNoDep gam e0 l0 e1 l1 t e2 l2 l)
  have sc: "scoped t 0" using RIfNoDep relaxed_type_scope by blast
  from RIfNoDep.prems show ?case
  proof (cases rule: step_EIte)
    case SIf
    with RIfNoDep show ?thesis by (auto intro: raise_label split: if_splits)
  next
    case InIf
    with RIfNoDep show ?thesis by (blast intro: rtyping_rkind.RIfNoDep)
  next
    case (LiftIf a c q)
    from RIfNoDep LiftIf have source: "has_type gam (EIte True (EBoxedLit q) a c) l0 (EBool False)" by simp
    have lab: "l0" "l" using oif_type[OF source] RIfNoDep by auto
    have each: "\<And>e p. has_type gam e p (EBool False) \<Longrightarrow>
       \<exists>m. has_type gam (EIte False e e1 e2) m t"
      by (rule exI, rule rtyping_rkind.RIfNoDep[OF _ RIfNoDep.IH(3,5) refl]) assumption
    from typed_lift[where C="\<lambda>x. EIte False x e1 e2", OF source each sc] LiftIf lab
    show ?thesis by simp
  qed simp_all
next
  case (RCase gam e0 t1 t2 L1 e1 l1 t L2 e2 l2 l)
  have sc: "scoped e0 0" using RCase relaxed_type_scope by blast
  have c1: "\<forall>x. x \<notin> set L1 \<longrightarrow>
    has_type (fmupd x (False,t1) gam) (open_term (EFVar x) e1) l1
      (open_term (EInj False True (ESum False t1 t2) (EFVar x)) t)"
    using RCase by blast
  have c2: "\<forall>x. x \<notin> set L2 \<longrightarrow>
    has_type (fmupd x (False,t2) gam) (open_term (EFVar x) e2) l2
      (open_term (EInj False False (ESum False t1 t2) (EFVar x)) t)"
    using RCase by blast
  from RCase.prems show ?case
  proof (cases rule: step_ECase)
    case (SCase v b ann)
    from RCase SCase have s: "has_type gam (EInj False b ann v) False (ESum False t1 t2)" by simp
    have s1: "b \<Longrightarrow> has_type gam (open_term v e1) l1 (open_term (EInj False b ann v) t)"
    proof -
      assume b
      then have s': "has_type gam (EInj False True ann v) False (ESum False t1 t2)" using s by simp
      have c': "\<forall>x. x \<notin> set L1 \<longrightarrow>
        has_type (fmupd x (False,if True then t1 else t2) gam) (open_term (EFVar x) e1) l1
        (open_term (EInj False True (ESum False t1 t2) (EFVar x)) t)" using c1 by simp
      from typed_dependent_case_arm[OF s' c' RCase.hyps(1)] \<open>b\<close> show ?thesis by simp
    qed
    have s2: "\<not>b \<Longrightarrow> has_type gam (open_term v e2) l2 (open_term (EInj False b ann v) t)"
    proof -
      assume "\<not>b"
      then have s': "has_type gam (EInj False False ann v) False (ESum False t1 t2)" using s by simp
      have c': "\<forall>x. x \<notin> set L2 \<longrightarrow>
        has_type (fmupd x (False,if False then t1 else t2) gam) (open_term (EFVar x) e2) l2
        (open_term (EInj False False (ESum False t1 t2) (EFVar x)) t)" using c2 by simp
      from typed_dependent_case_arm[OF s' c' RCase.hyps(1)] \<open>\<not>b\<close> show ?thesis by simp
    qed
    from SCase RCase s1 s2 show ?thesis by (cases b) (auto intro: raise_label)
  next
    case InCase
    with RCase sc c1 c2 show ?thesis
      by (blast intro: rtyping_rkind.RCase preserve_result_type)
  next
    case LiftCase
    with RCase show ?thesis by (blast dest: oif_type)
  qed simp_all
next
  case (RCaseNoDep gam e0 l0 t1 t2 L1 e1 l1 t L2 e2 l2 l)
  have c1: "\<forall>x. x \<notin> set L1 \<longrightarrow>
    has_type (fmupd x (l0,t1) gam) (open_term (EFVar x) e1) l1 t"
    using RCaseNoDep by blast
  have c2: "\<forall>x. x \<notin> set L2 \<longrightarrow>
    has_type (fmupd x (l0,t2) gam) (open_term (EFVar x) e2) l2 t"
    using RCaseNoDep by blast
  have sc: "scoped t 0" using RCaseNoDep by simp
  from RCaseNoDep.prems show ?case
  proof (cases rule: step_ECase)
    case (SCase v b ann)
    with RCaseNoDep have s: "has_type gam (EInj False b ann v) l0 (ESum False t1 t2)" by simp
    from public_injection_argument[OF s] have v: "has_type gam v l0 (if b then t1 else t2)" by simp
    then have p1: "b \<Longrightarrow> has_type gam v l0 t1" and p2: "\<not>b \<Longrightarrow> has_type gam v l0 t2" by simp_all
    from SCase RCaseNoDep cofinite_simple[OF c1 p1 sc] cofinite_simple[OF c2 p2 sc]
    show ?thesis by (cases b) (auto intro: raise_label)
  next
    case InCase
    with RCaseNoDep c1 c2 show ?thesis by (blast intro: rtyping_rkind.RCaseNoDep)
  next
    case (LiftCase a b q)
    from RCaseNoDep LiftCase have s: "has_type gam (EIte True (EBoxedLit q) a b) l0 (ESum False t1 t2)" by simp
    have lab: "l0" "l" using oif_type[OF s] RCaseNoDep by auto
    have arm: "\<And>e p. has_type gam e p (ESum False t1 t2) \<Longrightarrow>
      \<exists>m. has_type gam (ECase False e e1 e2) m t"
    proof -
      fix e p assume p: "has_type gam e p (ESum False t1 t2)"
      have e: "has_type gam e l0 (ESum False t1 t2)"
        by (rule raise_label[OF p]) (simp add: lab)
      from rtyping_rkind.RCaseNoDep[OF e c1 c2 sc refl] show
        "\<exists>m. has_type gam (ECase False e e1 e2) m t" by blast
    qed
    from typed_lift[where C="\<lambda>e. ECase False e e1 e2",OF s arm sc] LiftCase lab
    show ?thesis by simp
  qed simp_all
next
  case (RUnfold X t gam e l)
  from RUnfold.prems show ?case
  proof (cases rule: step_EUnfold)
    case SUnfold
    with RUnfold show ?thesis by (auto intro: unfold_argument)
  next
    case InUnfold
    with RUnfold show ?thesis by (blast intro: rtyping_rkind.RUnfold)
  next
    case (LiftUnfold a b q)
    from RUnfold LiftUnfold have s: "has_type gam (EIte True (EBoxedLit q) a b) l (EGVar X)" by simp
    have arm: "\<And>e p. has_type gam e p (EGVar X) \<Longrightarrow> \<exists>m. has_type gam (EUnfold X e) m t"
      by (blast intro: rtyping_rkind.RUnfold RUnfold)
    from LiftUnfold typed_lift[where C="EUnfold X",OF s arm RUnfold.hyps(1)] show ?thesis by simp
  qed
next
  case (RSec gam e l)
  from RSec.prems show ?case
  proof (cases rule: step_ESec)
    case SSec
    then show ?thesis by (auto intro: raise_label rtyping_rkind.RBoxedLit)
  next
    case InSec
    with RSec.IH show ?thesis by (blast intro: rtyping_rkind.RSec)
  next
    case (LiftSec a b q)
    from RSec LiftSec have s: "has_type gam (EIte True (EBoxedLit q) a b) l (EBool False)" by simp
    have arm: "\<And>e p. has_type gam e p (EBool False) \<Longrightarrow> \<exists>m. has_type gam (ESec e) m (EBool True)"
      by (blast intro: rtyping_rkind.RSec)
    from LiftSec typed_lift[where C=ESec,OF s arm] show ?thesis by simp
  qed
next
  case ROInj
  then show ?case
    by (auto elim!: step_EInj
      intro: typed_oblivious_injection step_oblivious_annotation rtyping_rkind.ROInj)
next
  case (ROCase gam e0 t1 t2 L1 e1 l1 t L2 e2 l2)
  have c1: "\<forall>x. x \<notin> set L1 \<longrightarrow>
    has_type (fmupd x (False,t1) gam) (open_term (EFVar x) e1) l1 t"
    using ROCase by blast
  have c2: "\<forall>x. x \<notin> set L2 \<longrightarrow>
    has_type (fmupd x (False,t2) gam) (open_term (EFVar x) e2) l2 t"
    using ROCase by blast
  have sc: "scoped t 0" using ROCase by simp
  from ROCase.prems show ?case
  proof (cases rule: step_ECase)
    case (SOCase v a x b y q)
    have s: "has_type gam (EBoxedInj q (ESum True x y) v) False (ESum True t1 t2)"
      using ROCase SOCase by simp
    from typed_oblivious_case_args[OF s SOCase(3,4)] have
      a: "has_type gam (if q then v else a) False t1" and
      b: "has_type gam (if q then b else v) False t2" by auto
    from rtyping_rkind.ROIf[OF rtyping_rkind.RBoxedLit[where b=q] cofinite_simple[OF c1 a sc] cofinite_simple[OF c2 b sc] sc]
      SOCase show ?thesis by (cases q) simp_all
  next
    case InOCase
    with ROCase.IH c1 c2 sc show ?thesis by (blast intro: rtyping_rkind.ROCase)
  qed simp_all
next
  case ROIf
  from ROIf.prems show ?case
  proof (cases rule: step_EIte)
    case InOIf1
    with ROIf.hyps ROIf.IH show ?thesis by (blast intro: rtyping_rkind.ROIf)
  next
    case InOIf2
    with ROIf.hyps ROIf.IH show ?thesis by (blast intro: rtyping_rkind.ROIf)
  next
    case InOIf3
    with ROIf.hyps ROIf.IH show ?thesis by (blast intro: rtyping_rkind.ROIf)
  qed simp_all
next
  case RTape
  then show ?case by (auto elim!: step_ETape intro: rtyping_rkind.RTape tape_pair tape_lift boxed_atoms_low)
next
  case RKADT
  then show ?case by (auto elim!: step_EGVar)
next
  case RKUnit
  then show ?case by (auto elim!: step_EUnitT)
next
  case RKBool
  then show ?case by (auto elim!: step_EBool)
next
  case RKPi
  then show ?case by (auto elim!: step_EPi)
next
  case RKProd
  then show ?case by (auto elim!: step_EProd intro: rtyping_rkind.RKProd)
next
  case RKSum
  then show ?case by (auto elim!: step_ESum intro: rtyping_rkind.RKSum)
next
  case (RKOADT X T b gam e)
  from RKOADT.prems show ?case
  proof (cases rule: step_EApp)
    case SApp
    then show ?thesis by simp
  next
    case SOADT
    with RKOADT have eq: "v = open_term e b" by simp
    from global_kbody[OF RKOADT.IH(1),where gam=gam] obtain L where
      "\<forall>x. x \<notin> set L \<longrightarrow> rkind g eq ob (fmupd x (False,T) gam) (open_term (EFVar x) b)" by blast
    from instantiate_kind[OF this RKOADT.IH(2)] eq show ?thesis by simp
  next
    case InApp1
    with RKOADT show ?thesis by (auto elim!: step_EGVar)
  next
    case InApp2
    with RKOADT RKOADT.IH show ?thesis by (blast intro: rtyping_rkind.RKOADT)
  next
    case LiftApp1
    then show ?thesis by simp
  qed
next
  case RKIf
  from RKIf.prems show ?case
  proof (cases rule: step_EIte)
    case SIf
    with RKIf show ?thesis by (auto split: if_splits)
  next
    case InIf
    with RKIf show ?thesis by (blast intro: rtyping_rkind.RKIf)
  next
    case LiftIf
    with RKIf show ?thesis by (blast dest: oif_type)
  qed simp_all
next
  case (RKCase gam e t u L1 a L2 b)
  have co1: "\<forall>x. x \<notin> set L1 \<longrightarrow> rkind g eq ob (fmupd x (False,t) gam) (open_term (EFVar x) a)"
    using RKCase by blast
  have co2: "\<forall>x. x \<notin> set L2 \<longrightarrow> rkind g eq ob (fmupd x (False,u) gam) (open_term (EFVar x) b)"
    using RKCase by blast
  from RKCase.prems show ?case
  proof (cases rule: step_ECase)
    case (SCase v tag ann)
    from SCase RKCase have s: "has_type gam (EInj False tag ann v) False (ESum False t u)" by simp
    from public_injection_argument[OF s] have v: "has_type gam v False (if tag then t else u)" by simp
    then have l: "tag \<Longrightarrow> has_type gam v False t" and r: "\<not>tag \<Longrightarrow> has_type gam v False u" by simp_all
    from SCase instantiate_kind[OF co1 l] instantiate_kind[OF co2 r] show ?thesis by (cases tag) simp_all
  next
    case InCase
    with RKCase co1 co2 show ?thesis by (blast intro: rtyping_rkind.RKCase)
  next
    case LiftCase
    with RKCase show ?thesis by (blast dest: oif_type)
  qed simp_all
next
  case (RKLet gam e s L t)
  have co: "\<forall>x. x \<notin> set L \<longrightarrow> rkind g eq ob (fmupd x (False,s) gam) (open_term (EFVar x) t)"
    using RKLet by blast
  from RKLet.prems show ?case
  proof (cases rule: step_ELet)
    case SLet
    with instantiate_kind[OF co RKLet.IH(1)] show ?thesis by simp
  next
    case InLet
    with RKLet.IH co show ?thesis by (blast intro: rtyping_rkind.RKLet)
  qed
qed (auto elim!: step_EFVar step_EUnitV step_ELit step_EAbs step_EPair step_EInj step_EFold
           step_EMux step_EIte step_EBoxedLit step_EBoxedInj intro: rtyping_rkind.intros split: if_splits)

end

fun guarded where
  "guarded (EMux q a b) =
    (guarded q \<and> guarded a \<and> guarded b \<and>
      ((wval a \<and> wval b) \<longrightarrow> (\<exists>w. ovalty a w \<and> ovalty b w)))"
| "guarded (EBoxedInj b w a) = ovalty (EBoxedInj b w a) w"
| "guarded (EApp f a) = (guarded f \<and> guarded a)"
| "guarded (ELet a b) = guarded a"
| "guarded (ESec a) = guarded a"
| "guarded (EIte l a b c) = (guarded a \<and> (l \<longrightarrow> guarded b \<and> guarded c))"
| "guarded (EPair a b) = (guarded a \<and> guarded b)"
| "guarded (EProj b a) = guarded a"
| "guarded (EInj l b w a) = (guarded a \<and> (l \<longrightarrow> guarded w))"
| "guarded (ECase l a b c) = guarded a"
| "guarded (EFold X a) = guarded a"
| "guarded (EUnfold X a) = guarded a"
| "guarded (ETape a) = guarded a"
| "guarded (EProd a b) = (guarded a \<and> guarded b)"
| "guarded (ESum l a b) = (l \<longrightarrow> guarded a \<and> guarded b)"
| "guarded a = True"

lemma guarded_context: "ectx ct \<Longrightarrow> guarded (ct e) \<Longrightarrow> guarded e"
  by (auto elim!: ectx.cases)

lemma guarded_pair_values:
  "ovalty a w \<Longrightarrow> ovalty b w \<Longrightarrow> indistinguishable a b"
proof (induction arbitrary: b rule: ovalty.induct)
  case OTUnit
  then show ?case by (cases rule: ovalty.cases) (auto intro: indistinguishable.intros)
next
  case OTOBool
  then show ?case by (cases rule: ovalty.cases) (auto intro: indistinguishable.intros)
next
  case OTProd
  from OTProd.prems show ?case
    by (cases rule: ovalty.cases) (auto intro: indistinguishable.IPair OTProd.IH)
next
  case OTOSum
  from OTOSum.prems show ?case by (cases rule: ovalty.cases) (auto intro: indistinguishable.intros)
qed

inductive_cases guard_boxed_payload_type: "ovalty (EBoxedInj b (ESum True x y) v) w"

lemma boxed_oval_payload:
  "ovalty (EBoxedInj b (ESum True t u) v) (ESum True t u) \<Longrightarrow> ovalty v (if b then t else u)"
  by (erule guard_boxed_payload_type) simp

lemma indist_sym:
  "indistinguishable a b \<Longrightarrow> indistinguishable b a"
  by (induction rule: indistinguishable.induct) (auto intro: indistinguishable.intros)

lemma indist_refl:
  "indistinguishable e e"
  by (induction e) (auto intro: indistinguishable.intros)

lemma indist_open:
  "indistinguishable e e' \<Longrightarrow> indistinguishable a a' \<Longrightarrow>
    indistinguishable (open_rec k a e) (open_rec k a' e')"
  by (induction arbitrary: k rule: indistinguishable.induct)
     (auto intro: indistinguishable.intros split: if_splits)

section \<open>Matching reductions and finite traces\<close>

inductive_cases dis_EBVar: "indistinguishable (EBVar x0) y"
inductive_cases dis_EFVar: "indistinguishable (EFVar x0) y"
inductive_cases dis_EGVar: "indistinguishable (EGVar x0) y"
inductive_cases dis_EUnitT: "indistinguishable EUnitT y"
inductive_cases dis_EBool: "indistinguishable (EBool x0) y"
inductive_cases dis_EProd: "indistinguishable (EProd x0 x1) y"
inductive_cases dis_ESum: "indistinguishable (ESum x0 x1 x2) y"
inductive_cases dis_EPi: "indistinguishable (EPi x0 x1 x2) y"
inductive_cases dis_EUnitV: "indistinguishable EUnitV y"
inductive_cases dis_ELit: "indistinguishable (ELit x0) y"
inductive_cases dis_EAbs: "indistinguishable (EAbs x0 x1 x2) y"
inductive_cases dis_EApp: "indistinguishable (EApp x0 x1) y"
inductive_cases dis_ELet: "indistinguishable (ELet x0 x1) y"
inductive_cases dis_EIte: "indistinguishable (EIte x0 x1 x2 x3) y"
inductive_cases dis_EPair: "indistinguishable (EPair x0 x1) y"
inductive_cases dis_EProj: "indistinguishable (EProj x0 x1) y"
inductive_cases dis_EInj: "indistinguishable (EInj x0 x1 x2 x3) y"
inductive_cases dis_ECase: "indistinguishable (ECase x0 x1 x2 x3) y"
inductive_cases dis_EFold: "indistinguishable (EFold x0 x1) y"
inductive_cases dis_EUnfold: "indistinguishable (EUnfold x0 x1) y"
inductive_cases dis_ESec: "indistinguishable (ESec x0) y"
inductive_cases dis_ETape: "indistinguishable (ETape x0) y"
inductive_cases dis_EMux: "indistinguishable (EMux x0 x1 x2) y"
inductive_cases dis_EBoxedLit: "indistinguishable (EBoxedLit x0) y"
inductive_cases dis_EBoxedInj: "indistinguishable (EBoxedInj x0 x1 x2) y"

lemma canonical_indist:
  "otval w \<Longrightarrow> indistinguishable w t \<Longrightarrow> w = t"
  by (induction arbitrary: t rule: otval.induct)
     (auto elim!: dis_EUnitT dis_EBool dis_EProd dis_ESum)

lemma wval_indist:
  "wval a \<Longrightarrow> indistinguishable a b \<Longrightarrow> scoped b 0 \<Longrightarrow> wval b"
  by (induction arbitrary: b rule: wval.induct)
     (auto elim!: dis_EUnitV dis_ELit dis_EPair dis_EAbs dis_EInj dis_EFold dis_EBoxedLit
      dis_EBoxedInj dis_EIte intro: wval.intros)

lemma woval_indist:
  "woval a \<Longrightarrow> indistinguishable a b \<Longrightarrow> scoped b 0 \<Longrightarrow> woval b"
  by (induction arbitrary: b rule: woval.induct)
     (auto elim!: dis_EUnitV dis_EPair dis_EBoxedLit dis_EBoxedInj dis_EIte intro: woval.intros)

lemma oval_indist:
  "oval a \<Longrightarrow> indistinguishable a b \<Longrightarrow> scoped b 0 \<Longrightarrow> oval b"
  by (induction arbitrary: b rule: oval.induct)
     (auto elim!: dis_EUnitV dis_EPair dis_EBoxedLit dis_EBoxedInj intro: oval.intros)

lemma weak_value_inert:
  "wval a \<Longrightarrow> step g a b \<Longrightarrow> False"
  by (induction arbitrary: b rule: wval.induct)
    (auto elim!: step_EUnitV step_ELit step_EAbs step_EPair step_EInj step_EFold step_EBoxedLit
        step_EBoxedInj step_EIte)

lemma canonical_type_inert:
  "otval a \<Longrightarrow> step g a b \<Longrightarrow> False"
  by (induction arbitrary: b rule: otval.induct)
    (auto elim!: step_EProd step_ESum step_EUnitT step_EBool)

inductive_cases trace_oval_pair: "oval (EPair a b)"

lemma product_distinct_oval:
  "oval (EPair a b) \<Longrightarrow> oval a \<and> oval b"
  by (erule trace_oval_pair) simp

lemma exposed_is_step: "exposed g e u \<Longrightarrow> step g e u"
proof (induction rule: exposed.induct)
  case SIf
  then show ?case by (rule step.SIf)
next
  case SCase
  then show ?case by (rule step.SCase)
next
  case SProj
  then show ?case by (rule step.SProj)
next
  case SMux
  then show ?case by (rule step.SMux)
next
  case SOCase
  then show ?case by (rule step.SOCase)
qed (auto intro!: step.intros(1-17) intro: step.SCtx step.SOIf ectx.intros lectx.intros)

lemma canonical_indist_otval:
  "otval w \<Longrightarrow> indistinguishable w t \<Longrightarrow> otval t"
  by (frule (1) canonical_indist) simp

lemma matching_step:
  "step g a a' \<Longrightarrow> indistinguishable a b \<Longrightarrow> scoped b 0 \<Longrightarrow> \<exists>b'. step g b b'"
proof (induction arbitrary: b rule: step.induct)
  case SApp
  then show ?case by (auto elim!: dis_EApp dis_EAbs; blast intro: step.SApp wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SLet
  then show ?case by (auto elim!: dis_ELet; blast intro: step.SLet wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SIf
  then show ?case by (auto elim!: dis_EIte dis_ELit; blast intro: step.SIf wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SCase
  then show ?case by (auto elim!: dis_ECase dis_EInj; blast intro: step.SCase wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SProj
  then show ?case by (auto elim!: dis_EProj dis_EPair; blast intro: step.SProj wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SUnfold
  then show ?case by (auto elim!: dis_EUnfold dis_EFold; blast intro: step.SUnfold wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SFun
  then show ?case by (auto elim!: dis_EGVar; blast intro: step.SFun wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SOADT
  then show ?case by (auto elim!: dis_EApp dis_EGVar; blast intro: step.SOADT wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SSec
  then show ?case by (auto elim!: dis_ESec dis_ELit; blast intro: step.SSec wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SOInj
  then show ?case by (auto elim!: dis_EInj; blast intro: step.SOInj wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SMux
  then show ?case by (auto elim!: dis_EMux dis_EBoxedLit; blast intro: step.SMux wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case SOCase
  then show ?case by (auto elim!: dis_ECase dis_EBoxedInj; blast intro: step.SOCase wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case STapeOIf
  then show ?case by (auto elim!: dis_ETape dis_EIte dis_EBoxedLit; blast intro: step.STapeOIf wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case STapePair
  then show ?case by (auto elim!: dis_ETape dis_EPair; blast intro: step.STapePair wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case STapeUnitV
  then show ?case by (auto elim!: dis_ETape dis_EUnitV; blast intro: step.STapeUnitV wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case STapeBoxedLit
  then show ?case by (auto elim!: dis_ETape dis_EBoxedLit; blast intro: step.STapeBoxedLit wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case STapeBoxedInj
  then show ?case by (auto elim!: dis_ETape dis_EBoxedInj; blast intro: step.STapeBoxedInj wval_indist canonical_indist_otval oval_indist woval_indist)
next
  case (SOIf ct v1 v2 g bit)
  from SOIf.hyps(1) show ?case
  proof (cases rule: lectx.cases)
    case LCtxApp
    with SOIf.hyps(2,3) SOIf.prems show ?thesis
      by (auto elim!: dis_EApp dis_EIte dis_EBoxedLit;
        blast intro: exposed_is_step exposed.LiftApp1 wval_indist)
  next
    case LCtxSec
    with SOIf.hyps(2,3) SOIf.prems show ?thesis
      by (auto elim!: dis_ESec dis_EIte dis_EBoxedLit;
        blast intro: exposed_is_step exposed.LiftSec wval_indist)
  next
    case LCtxIf
    with SOIf.hyps(2,3) SOIf.prems show ?thesis
      by (auto elim!: dis_EIte dis_EIte dis_EBoxedLit;
        blast intro: exposed_is_step exposed.LiftIf wval_indist)
  next
    case LCtxProj
    with SOIf.hyps(2,3) SOIf.prems show ?thesis
      by (auto elim!: dis_EProj dis_EIte dis_EBoxedLit;
        blast intro: exposed_is_step exposed.LiftProj wval_indist)
  next
    case LCtxCase
    with SOIf.hyps(2,3) SOIf.prems show ?thesis
      by (auto elim!: dis_ECase dis_EIte dis_EBoxedLit;
        blast intro: exposed_is_step exposed.LiftCase wval_indist)
  next
    case LCtxUnfold
    with SOIf.hyps(2,3) SOIf.prems show ?thesis
      by (auto elim!: dis_EUnfold dis_EIte dis_EBoxedLit;
        blast intro: exposed_is_step exposed.LiftUnfold wval_indist)
  qed
next
  case (SCtx ct g a a')
  from SCtx.hyps(1) show ?case
  proof (cases rule: ectx.cases)
    case CtxProd1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EProd;
        blast intro: exposed_is_step exposed.InProd1 wval_indist canonical_indist_otval)
  next
    case CtxProd2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EProd;
        blast intro: exposed_is_step exposed.InProd2 wval_indist canonical_indist_otval)
  next
    case CtxOSum1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ESum;
        blast intro: exposed_is_step exposed.InOSum1 wval_indist canonical_indist_otval)
  next
    case CtxOSum2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ESum;
        blast intro: exposed_is_step exposed.InOSum2 wval_indist canonical_indist_otval)
  next
    case CtxApp1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EApp;
        blast intro: exposed_is_step exposed.InApp1 wval_indist canonical_indist_otval)
  next
    case CtxApp2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EApp;
        blast intro: exposed_is_step exposed.InApp2 wval_indist canonical_indist_otval)
  next
    case CtxLet
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ELet;
        blast intro: exposed_is_step exposed.InLet wval_indist canonical_indist_otval)
  next
    case CtxSec
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ESec;
        blast intro: exposed_is_step exposed.InSec wval_indist canonical_indist_otval)
  next
    case CtxIf
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EIte;
        blast intro: exposed_is_step exposed.InIf wval_indist canonical_indist_otval)
  next
    case CtxOIf1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EIte;
        blast intro: exposed_is_step exposed.InOIf1 wval_indist canonical_indist_otval)
  next
    case CtxOIf2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EIte;
        blast intro: exposed_is_step exposed.InOIf2 wval_indist canonical_indist_otval)
  next
    case CtxOIf3
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EIte;
        blast intro: exposed_is_step exposed.InOIf3 wval_indist canonical_indist_otval)
  next
    case CtxPair1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EPair;
        blast intro: exposed_is_step exposed.InPair1 wval_indist canonical_indist_otval)
  next
    case CtxPair2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EPair;
        blast intro: exposed_is_step exposed.InPair2 wval_indist canonical_indist_otval)
  next
    case CtxProj
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EProj;
        blast intro: exposed_is_step exposed.InProj wval_indist canonical_indist_otval)
  next
    case CtxInj
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EInj;
        blast intro: exposed_is_step exposed.InInj wval_indist canonical_indist_otval)
  next
    case CtxOInj1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EInj;
        blast intro: exposed_is_step exposed.InOInj1 wval_indist canonical_indist_otval)
  next
    case CtxOInj2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EInj;
        blast intro: exposed_is_step exposed.InOInj2 wval_indist canonical_indist_otval)
  next
    case CtxCase
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ECase;
        blast intro: exposed_is_step exposed.InCase wval_indist canonical_indist_otval)
  next
    case CtxOCase
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ECase;
        blast intro: exposed_is_step exposed.InOCase wval_indist canonical_indist_otval)
  next
    case CtxFold
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EFold;
        blast intro: exposed_is_step exposed.InFold wval_indist canonical_indist_otval)
  next
    case CtxUnfold
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EUnfold;
        blast intro: exposed_is_step exposed.InUnfold wval_indist canonical_indist_otval)
  next
    case CtxTape
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_ETape;
        blast intro: exposed_is_step exposed.InTape wval_indist canonical_indist_otval)
  next
    case CtxMux1
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EMux;
        blast intro: exposed_is_step exposed.InMux1 wval_indist canonical_indist_otval)
  next
    case CtxMux2
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EMux;
        blast intro: exposed_is_step exposed.InMux2 wval_indist canonical_indist_otval)
  next
    case CtxMux3
    with SCtx.IH SCtx.prems show ?thesis
      by (auto elim!: dis_EMux;
        blast intro: exposed_is_step exposed.InMux3 wval_indist canonical_indist_otval)
  qed
qed

lemma weak_inert_exposed:
  "wval e \<Longrightarrow> exposed g e u \<Longrightarrow> False"
  by (meson exposed_is_step weak_value_inert)

lemma canonical_inert_exposed:
  "otval e \<Longrightarrow> exposed g e u \<Longrightarrow> False"
  by (meson exposed_is_step canonical_type_inert)

lemma weak_inert_reverse:
  "wval a \<Longrightarrow> indistinguishable b a \<Longrightarrow> scoped b 0 \<Longrightarrow> step g b v \<Longrightarrow> False"
  by (meson indist_sym weak_value_inert wval_indist)

lemma canonical_inert_reverse:
  assumes ts: "otval a" and d: "indistinguishable b a" and st: "step g b v"
  shows False
  using canonical_indist[OF ts indist_sym[OF d]] ts st canonical_type_inert by blast

lemma indiff_trans:
  "indistinguishable a b \<Longrightarrow> indistinguishable b c \<Longrightarrow> indistinguishable a c"
  by (induction arbitrary: c rule: indistinguishable.induct)
    (auto elim!: dis_EBVar dis_EFVar dis_EGVar dis_EPi dis_EAbs dis_EApp dis_ELet dis_EUnitT dis_EUnitV
      dis_EBool dis_ELit dis_ESec dis_EIte dis_EProd dis_EPair dis_EProj dis_ESum dis_EInj dis_ECase
      dis_EFold dis_EUnfold dis_ETape dis_EMux dis_EBoxedLit dis_EBoxedInj intro: indistinguishable.intros)

lemma mux_agreement:
  assumes a: "guarded (EMux g a1 a2)" and b: "guarded (EMux h b1 b2)"
    and w: "wval a1" "wval a2" "wval b1" "wval b2"
    and d: "indistinguishable a1 b1" "indistinguishable a2 b2"
  shows "indistinguishable (if i then a1 else a2) (if j then b1 else b2)"
proof -
  obtain t where at: "ovalty a1 t" "ovalty a2 t" using a w by auto
  obtain u where bt: "ovalty b1 u" "ovalty b2 u" using b w by auto
  have a12: "indistinguishable a1 a2" by (rule guarded_pair_values[OF at(1) at(2)])
  have b12: "indistinguishable b1 b2" by (rule guarded_pair_values[OF bt(1) bt(2)])
  from indiff_trans[OF d(1) b12] indiff_trans[OF indist_sym[OF a12] d(1)] d
  show ?thesis by (cases i; cases j) simp_all
qed

lemma guarded_case_payload:
  assumes q: "guarded (EBoxedInj b (ESum True t u) v)"
    and v1: "ovalty v1 t" and v2: "ovalty v2 u"
  shows "ovalty (if b then v else v1) t \<and> ovalty (if b then v2 else v) u"
  using q v1 v2 by (auto dest: boxed_oval_payload split: if_splits)

lemma guarded_case_agreement:
  assumes first: "guarded (EBoxedInj i (ESum True t u) x)"
    and second: "guarded (EBoxedInj j (ESum True t u) y)"
    and d1: "ovalty x1 t" "ovalty x2 u" and d2: "ovalty y1 t" "ovalty y2 u"
    and arms: "indistinguishable a a'" "indistinguishable b b'"
  shows "indistinguishable
    (EIte True (EBoxedLit i)
      (if i then open_term x a else open_term x1 a)
      (if i then open_term x2 b else open_term x b))
    (EIte True (EBoxedLit j)
      (if j then open_term y a' else open_term y1 a')
      (if j then open_term y2 b' else open_term y b'))"
proof -
  from guarded_case_payload[OF first d1] guarded_case_payload[OF second d2] have
    "indistinguishable (if i then x else x1) (if j then y else y1)"
    "indistinguishable (if i then x2 else x) (if j then y2 else y)"
    by (blast intro: guarded_pair_values)+
  from indist_open[OF arms(1) this(1),of 0] indist_open[OF arms(2) this(2),of 0]
  show ?thesis by (cases i; cases j) (simp_all add: indistinguishable.IIte indistinguishable.IBoxedLit)
qed

lemma symmetric_weak:
  "indistinguishable a b \<Longrightarrow> wval b \<Longrightarrow> scoped a 0 \<Longrightarrow> wval a"
  by (meson wval_indist indist_sym)

lemma symmetric_canonical:
  "indistinguishable a b \<Longrightarrow> otval b \<Longrightarrow> otval a"
  by (meson canonical_indist_otval indist_sym)

lemma incompatible_weak_left:
  "step g a u \<Longrightarrow> indistinguishable a b \<Longrightarrow> wval b \<Longrightarrow> scoped a 0 \<Longrightarrow> False"
  using symmetric_weak weak_value_inert by blast

lemma incompatible_weak_right:
  "step g b u \<Longrightarrow> indistinguishable a b \<Longrightarrow> wval a \<Longrightarrow> scoped b 0 \<Longrightarrow> False"
  using wval_indist weak_value_inert by blast

lemma incompatible_canonical_left:
  "step g a u \<Longrightarrow> indistinguishable a b \<Longrightarrow> otval b \<Longrightarrow> False"
  using symmetric_canonical canonical_type_inert by blast

lemma incompatible_canonical_right:
  "step g b u \<Longrightarrow> indistinguishable a b \<Longrightarrow> otval a \<Longrightarrow> False"
  using canonical_indist_otval canonical_type_inert by blast

lemma open_indist_same_body:
  "indistinguishable a b \<Longrightarrow> indistinguishable (open_rec k a e) (open_rec k b e)"
  by (rule indist_open[OF indist_refl])

lemma incompatible_oadt:
  assumes st: "step g a u" and i: "indistinguishable a (EGVar X)" and D: "fmlookup g X = Some (DOADT t d)"
  shows False
  using st indist_sym[OF i] D by (auto elim!: dis_EGVar step_EGVar)

lemma incompatible_lifting_left:
  "step g a u \<Longrightarrow> indistinguishable a (EIte True (EBoxedLit q) v w) \<Longrightarrow>
    wval v \<Longrightarrow> wval w \<Longrightarrow> scoped a 0 \<Longrightarrow> False"
  by (blast intro: incompatible_weak_left wval.WIf)

lemma incompatible_pair_left:
  "step g a u \<Longrightarrow> indistinguishable a (EPair v w) \<Longrightarrow>
    wval v \<Longrightarrow> wval w \<Longrightarrow> scoped a 0 \<Longrightarrow> False"
  by (blast intro: incompatible_weak_left wval.WPair)

lemma incompatible_fold_left:
  "step g a u \<Longrightarrow> indistinguishable a (EFold X v) \<Longrightarrow>
    wval v \<Longrightarrow> scoped a 0 \<Longrightarrow> False"
  by (blast intro: incompatible_weak_left wval.WFold)

lemma incompatible_inj_left:
  "step g a u \<Longrightarrow> indistinguishable a (EInj False q t v) \<Longrightarrow>
    wval v \<Longrightarrow> scoped a 0 \<Longrightarrow> False"
  by (blast intro: incompatible_weak_left wval.WInj)

lemma incompatible_boxed_left:
  "step g a u \<Longrightarrow> indistinguishable a (EBoxedInj b (ESum True w1 w2) v) \<Longrightarrow>
    oval v \<Longrightarrow> ovalty v1 w1 \<Longrightarrow> ovalty v2 w2 \<Longrightarrow> scoped a 0 \<Longrightarrow> False"
  by (blast intro: incompatible_weak_left wval.WBoxedInj otval.OVOSum dest: ovalty_values)

lemma exposed_tape_cases:
  assumes "exposed g (ETape e) u"
  obtains e' where "step g e e'" "u = ETape e'" | "wval e"
  using assms by (cases rule: invert_ETape) (auto intro: wval.intros woval_weak)

lemma agreement_exposed:
  "exposed g a a' \<Longrightarrow> indistinguishable a b \<Longrightarrow>
    scoped a 0 \<Longrightarrow> scoped b 0 \<Longrightarrow> guarded a \<Longrightarrow> guarded b \<Longrightarrow>
    exposed g b b' \<Longrightarrow> indistinguishable a' b'"
proof (induction a arbitrary: a' b b' rule: measure_induct_rule[of size])
  case (less a)
  have smaller: "\<And>x x' y y'. size x < size a \<Longrightarrow> step g x x' \<Longrightarrow>
    indistinguishable x y \<Longrightarrow> scoped x 0 \<Longrightarrow> scoped y 0 \<Longrightarrow>
    guarded x \<Longrightarrow> guarded y \<Longrightarrow> step g y y' \<Longrightarrow> indistinguishable x' y'"
    by (blast intro: less.IH expose_step)
  from less.prems(1) show ?case
  proof (cases rule: exposed.cases)
    case SApp
    from SApp less.prems(2-7) show ?thesis
      by (auto elim!: dis_EApp dis_EAbs invert_EApp
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SLet
    from SLet less.prems(2-7) show ?thesis
      by (auto elim!: dis_ELet invert_ELet
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SIf
    from SIf less.prems(2-7) show ?thesis
      by (auto elim!: dis_EIte dis_ELit invert_EIte
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SCase
    from SCase less.prems(2-7) show ?thesis
      by (auto elim!: dis_ECase dis_EInj invert_ECase
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EInj step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SProj
    from SProj less.prems(2-7) show ?thesis
      by (auto elim!: dis_EProj dis_EPair invert_EProj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EPair step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SUnfold
    from SUnfold less.prems(2-7) show ?thesis
      by (auto elim!: dis_EUnfold dis_EFold invert_EUnfold
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EFold step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SFun
    from SFun less.prems(2-7) show ?thesis
      by (auto elim!: dis_EGVar invert_EGVar
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SOADT
    from SOADT less.prems(2-7) show ?thesis
      by (auto elim!: dis_EApp dis_EGVar invert_EApp step_EGVar
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SSec
    from SSec less.prems(2-7) show ?thesis
      by (auto elim!: dis_ESec dis_ELit invert_ESec
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case SOInj
    from SOInj less.prems(2-7) show ?thesis
      by (auto elim!: dis_EInj invert_EInj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_ESum step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
              canonical_indist
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        metis wval_indist oval_weak weak_value_inert canonical_indist indistinguishable.IBoxedInj)
  next
    case SMux
    from SMux less.prems(2-7) show ?thesis
      by (auto elim!: dis_EMux dis_EBoxedLit invert_EMux
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        mux_agreement
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits; metis guarded_pair_values indiff_trans)
  next
    case SOCase
    from SOCase less.prems(2-7) show ?thesis
      by (auto elim!: dis_ECase dis_EBoxedInj invert_ECase
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        guarded_case_agreement[where i=True and j=True,simplified]
        guarded_case_agreement[where i=True and j=False,simplified]
        guarded_case_agreement[where i=False and j=True,simplified]
        guarded_case_agreement[where i=False and j=False,simplified]
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case STapeOIf
    from STapeOIf less.prems(2-7) show ?thesis
      by (auto elim!: dis_ETape dis_EIte dis_EBoxedLit invert_ETape
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: woval_weak oval_weak incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case STapePair
    from STapePair less.prems(2-7) show ?thesis
      by (auto elim!: dis_ETape dis_EPair invert_ETape
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EPair step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: woval_weak oval_weak incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case STapeUnitV
    from STapeUnitV less.prems(2-7) show ?thesis
      by (auto elim!: dis_ETape dis_EUnitV invert_ETape
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case STapeBoxedLit
    from STapeBoxedLit less.prems(2-7) show ?thesis
      by (auto elim!: dis_ETape dis_EBoxedLit invert_ETape
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case STapeBoxedInj
    from STapeBoxedInj less.prems(2-7) show ?thesis
      by (auto elim!: dis_ETape dis_EBoxedInj invert_ETape
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case (InProd1 x x' t2)
    have size: "size x < size a" and sub: "step g x x'" using InProd1 by simp_all
    have safe: "scoped x 0" "guarded x" using InProd1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InProd1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EProd invert_EProd
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IProd rec)
  next
    case (InProd2 w1 x x')
    have size: "size x < size a" and sub: "step g x x'" using InProd2 by simp_all
    have safe: "scoped x 0" "guarded x" using InProd2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InProd2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EProd invert_EProd
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IProd rec)
  next
    case (InOSum1 x x' t2)
    have size: "size x < size a" and sub: "step g x x'" using InOSum1 by simp_all
    have safe: "scoped x 0" "guarded x" using InOSum1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOSum1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_ESum invert_ESum
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.ISum rec)
  next
    case (InOSum2 w1 x x')
    have size: "size x < size a" and sub: "step g x x'" using InOSum2 by simp_all
    have safe: "scoped x 0" "guarded x" using InOSum2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOSum2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_ESum invert_ESum
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.ISum rec)
  next
    case (InApp1 v2 x x')
    have size: "size x < size a" and sub: "step g x x'" using InApp1 by simp_all
    have safe: "scoped x 0" "guarded x" using InApp1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InApp1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EApp invert_EApp
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IApp rec)
  next
    case (InApp2 x x' e1)
    have size: "size x < size a" and sub: "step g x x'" using InApp2 by simp_all
    have safe: "scoped x 0" "guarded x" using InApp2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InApp2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EApp invert_EApp
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IApp rec)
  next
    case (InLet x x' e2)
    have size: "size x < size a" and sub: "step g x x'" using InLet by simp_all
    have safe: "scoped x 0" "guarded x" using InLet less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InLet less.prems(2-7) show ?thesis
      by (auto elim!: dis_ELet invert_ELet
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.ILet rec)
  next
    case (InSec x x')
    have size: "size x < size a" and sub: "step g x x'" using InSec by simp_all
    have safe: "scoped x 0" "guarded x" using InSec less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InSec less.prems(2-7) show ?thesis
      by (auto elim!: dis_ESec invert_ESec
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.ISec rec)
  next
    case (InIf x x' e1 e2)
    have size: "size x < size a" and sub: "step g x x'" using InIf by simp_all
    have safe: "scoped x 0" "guarded x" using InIf less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InIf less.prems(2-7) show ?thesis
      by (auto elim!: dis_EIte invert_EIte
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IIte rec)
  next
    case (InOIf1 x x' e1 e2)
    have size: "size x < size a" and sub: "step g x x'" using InOIf1 by simp_all
    have safe: "scoped x 0" "guarded x" using InOIf1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOIf1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EIte invert_EIte
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IIte rec)
  next
    case (InOIf2 v0 x x' e2)
    have size: "size x < size a" and sub: "step g x x'" using InOIf2 by simp_all
    have safe: "scoped x 0" "guarded x" using InOIf2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOIf2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EIte invert_EIte
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IIte rec)
  next
    case (InOIf3 v0 v1 x x')
    have size: "size x < size a" and sub: "step g x x'" using InOIf3 by simp_all
    have safe: "scoped x 0" "guarded x" using InOIf3 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOIf3 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EIte invert_EIte
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IIte rec)
  next
    case (InPair1 x x' e2)
    have size: "size x < size a" and sub: "step g x x'" using InPair1 by simp_all
    have safe: "scoped x 0" "guarded x" using InPair1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InPair1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EPair invert_EPair
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IPair rec)
  next
    case (InPair2 v1 x x')
    have size: "size x < size a" and sub: "step g x x'" using InPair2 by simp_all
    have safe: "scoped x 0" "guarded x" using InPair2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InPair2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EPair invert_EPair
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IPair rec)
  next
    case (InProj x x' bit)
    have size: "size x < size a" and sub: "step g x x'" using InProj by simp_all
    have safe: "scoped x 0" "guarded x" using InProj less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InProj less.prems(2-7) show ?thesis
      by (auto elim!: dis_EProj invert_EProj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_pair_left incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IProj rec)
  next
    case (InInj x x' bit t)
    have size: "size x < size a" and sub: "step g x x'" using InInj by simp_all
    have safe: "scoped x 0" "guarded x" using InInj less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InInj less.prems(2-7) show ?thesis
      by (auto elim!: dis_EInj invert_EInj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IInj rec)
  next
    case (InOInj1 x x' bit e)
    have size: "size x < size a" and sub: "step g x x'" using InOInj1 by simp_all
    have safe: "scoped x 0" "guarded x" using InOInj1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOInj1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EInj invert_EInj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IInj rec)
  next
    case (InOInj2 w x x' bit)
    have size: "size x < size a" and sub: "step g x x'" using InOInj2 by simp_all
    have safe: "scoped x 0" "guarded x" using InOInj2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOInj2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EInj invert_EInj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: woval_weak oval_weak incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IInj rec)
  next
    case (InCase x x' e1 e2)
    have size: "size x < size a" and sub: "step g x x'" using InCase by simp_all
    have safe: "scoped x 0" "guarded x" using InCase less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InCase less.prems(2-7) show ?thesis
      by (auto elim!: dis_ECase invert_ECase
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_inj_left incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.ICase rec)
  next
    case (InOCase x x' e1 e2)
    have size: "size x < size a" and sub: "step g x x'" using InOCase by simp_all
    have safe: "scoped x 0" "guarded x" using InOCase less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InOCase less.prems(2-7) show ?thesis
      by (auto elim!: dis_ECase invert_ECase
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_boxed_left woval_weak oval_weak incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.ICase rec)
  next
    case (InFold x x' X)
    have size: "size x < size a" and sub: "step g x x'" using InFold by simp_all
    have safe: "scoped x 0" "guarded x" using InFold less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InFold less.prems(2-7) show ?thesis
      by (auto elim!: dis_EFold invert_EFold
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IFold rec)
  next
    case (InUnfold x x' X)
    have size: "size x < size a" and sub: "step g x x'" using InUnfold by simp_all
    have safe: "scoped x 0" "guarded x" using InUnfold less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InUnfold less.prems(2-7) show ?thesis
      by (auto elim!: dis_EUnfold invert_EUnfold
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_fold_left incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IUnfold rec)
  next
    case (InTape x x')
    have size: "size x < size a" and sub: "step g x x'" using InTape by simp_all
    have safe: "scoped x 0" "guarded x" using InTape less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InTape less.prems(2-7) show ?thesis
      by (auto elim!: dis_ETape exposed_tape_cases
          dest: incompatible_weak_left; blast intro: indistinguishable.ITape rec)
  next
    case (InMux1 x x' e1 e2)
    have size: "size x < size a" and sub: "step g x x'" using InMux1 by simp_all
    have safe: "scoped x 0" "guarded x" using InMux1 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InMux1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EMux invert_EMux
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IMux rec)
  next
    case (InMux2 v0 x x' e2)
    have size: "size x < size a" and sub: "step g x x'" using InMux2 by simp_all
    have safe: "scoped x 0" "guarded x" using InMux2 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InMux2 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EMux invert_EMux
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IMux rec)
  next
    case (InMux3 v0 v1 x x')
    have size: "size x < size a" and sub: "step g x x'" using InMux3 by simp_all
    have safe: "scoped x 0" "guarded x" using InMux3 less.prems(3,5) by simp_all
    have rec: "\<And>y y'. indistinguishable x y \<Longrightarrow> scoped y 0 \<Longrightarrow> guarded y \<Longrightarrow>
       step g y y' \<Longrightarrow> indistinguishable x' y'"
      by (intro smaller[OF size sub _ safe(1) _ safe(2)])
    from InMux3 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EMux invert_EMux
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV
        split: if_splits;
        blast intro: indistinguishable.IMux rec)
  next
    case LiftApp1
    from LiftApp1 less.prems(2-7) show ?thesis
      by (auto elim!: dis_EApp dis_EIte dis_EBoxedLit invert_EApp
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case LiftSec
    from LiftSec less.prems(2-7) show ?thesis
      by (auto elim!: dis_ESec dis_EIte dis_EBoxedLit invert_ESec
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case LiftIf
    from LiftIf less.prems(2-7) show ?thesis
      by (auto elim!: dis_EIte dis_EBoxedLit invert_EIte
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case LiftProj
    from LiftProj less.prems(2-7) show ?thesis
      by (auto elim!: dis_EProj dis_EIte dis_EBoxedLit invert_EProj
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case LiftCase
    from LiftCase less.prems(2-7) show ?thesis
      by (auto elim!: dis_ECase dis_EIte dis_EBoxedLit invert_ECase
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  next
    case LiftUnfold
    from LiftUnfold less.prems(2-7) show ?thesis
      by (auto elim!: dis_EUnfold dis_EIte dis_EBoxedLit invert_EUnfold
        intro: indistinguishable.intros indist_refl indist_open open_indist_same_body
        
        elim!: step_EIte step_EAbs step_ELit step_EUnitV step_EBoxedLit step_EBoxedInj
        dest: incompatible_oadt incompatible_lifting_left incompatible_weak_left incompatible_weak_right incompatible_canonical_left incompatible_canonical_right
        simp: wval.WAbs wval.WLit wval.WBoxedLit wval.WUnitV 
        split: if_splits)
  qed
qed

lemma guarded_agreement:
  "step g a a' \<Longrightarrow> indistinguishable a b \<Longrightarrow>
    scoped a 0 \<Longrightarrow> scoped b 0 \<Longrightarrow> guarded a \<Longrightarrow> guarded b \<Longrightarrow>
    step g b b' \<Longrightarrow> indistinguishable a' b'"
  by (meson expose_step agreement_exposed)

lemma guarded_traces:
  assumes keep: "\<And>e u. P e \<Longrightarrow> step g e u \<Longrightarrow> P u"
    and scope: "\<And>e. P e \<Longrightarrow> scoped e 0"
    and guard: "\<And>e. P e \<Longrightarrow> guarded e"
    and a: "P a" and b: "P b" and d: "indistinguishable a b"
  shows "trace_indistinguishable g a b"
proof -
  have cmp: "\<And>n u a b. nsteps (step g) n a u \<Longrightarrow> P a \<Longrightarrow> P b \<Longrightarrow>
      indistinguishable a b \<Longrightarrow> (\<exists>v. nsteps (step g) n b v) \<and>
      (\<forall>v. nsteps (step g) n b v \<longrightarrow> indistinguishable u v)"
  proof -
    fix n u a b assume "nsteps (step g) n a u" and "P a" "P b" "indistinguishable a b"
    then show "(\<exists>v. nsteps (step g) n b v) \<and>
        (\<forall>v. nsteps (step g) n b v \<longrightarrow> indistinguishable u v)"
    proof (induction arbitrary: b rule: nsteps.induct)
      case (nsteps_O x)
      then show ?case by (auto intro: nsteps.nsteps_O elim!: nsteps.cases)
    next
      case (nsteps_l x y n z)
      have st: "step g x y" using nsteps_l.hyps by simp
      have a': "P y" by (rule keep[OF nsteps_l.prems(1) st])
      have match: "\<And>b'. step g b b' \<Longrightarrow> indistinguishable y b'"
        by (intro guarded_agreement[OF st nsteps_l.prems(3) scope[OF nsteps_l.prems(1)] scope[OF nsteps_l.prems(2)]
             guard[OF nsteps_l.prems(1)] guard[OF nsteps_l.prems(2)]])
      obtain b' where b': "step g b b'" using matching_step[OF st nsteps_l.prems(3) scope[OF nsteps_l.prems(2)]] by blast
      have "\<exists>v. nsteps (step g) n b' v"
        using nsteps_l.IH[OF a' keep[OF nsteps_l.prems(2) b'] match[OF b']] by blast
      then have ex: "\<exists>v. nsteps (step g) (Suc n) b v" by (blast intro: nsteps.nsteps_l b')
      moreover have "indistinguishable z v" if "nsteps (step g) (Suc n) b v" for v
      proof -
        from that obtain b' where b': "step g b b'" and rest: "nsteps (step g) n b' v"
          by (cases rule: nsteps.cases) auto
        from nsteps_l.IH[OF a' keep[OF nsteps_l.prems(2) b'] match[OF b']] rest show ?thesis by blast
      qed
      ultimately show ?case by blast
    qed
  qed
  from cmp[OF _ a b d] show ?thesis by (auto simp: trace_indistinguishable_def)
qed

section \<open>Substitution in the typing invariant\<close>

definition substituted_context where
  "substituted_context x v G = fmmap (\<lambda>(l,t). (l,substitute x v t)) (fmdrop x G)"

lemma substituted_context_other:
  "x \<noteq> y \<Longrightarrow>
   substituted_context x v (fmupd y (l,t) G) =
     fmupd y (l,substitute x v t) (substituted_context x v G)"
  by (simp add: substituted_context_def fmdrop_fmupd fmmap_fmupd)

lemma substituted_context_lookup:
  "x \<noteq> y \<Longrightarrow> fmlookup G y = Some (l,t) \<Longrightarrow>
     fmlookup (substituted_context x v G) y = Some (l,substitute x v t)"
  by (simp add: substituted_context_def fmfilter_alt_defs)

definition context_names :: "tctx \<Rightarrow> string set" where
  "context_names G = (\<Union>y\<in>fmdom' G. case fmlookup G y of Some (_,t) \<Rightarrow> free_names t | None \<Rightarrow> {})"

lemma finite_context_names [simp]: "finite (context_names G)"
  by (auto simp: context_names_def split: option.splits prod.splits)

lemma substituted_context_fresh:
  assumes "x \<notin> fmdom' G \<union> context_names G"
  shows "substituted_context x v (fmupd x (l,t) G) = G"
proof -
  have "fmmap (\<lambda>(l,t). (l,substitute x v t)) G = G"
  proof (rule fmap_ext)
    fix y
    show "fmlookup (fmmap (\<lambda>(l,t). (l,substitute x v t)) G) y = fmlookup G y"
    proof (cases "fmlookup G y")
      case None
      then show ?thesis by simp
    next
      case (Some p)
      obtain k r where p: "p=(k,r)" by (cases p)
      have "free_names r \<subseteq> context_names G"
        using Some p by (auto simp: context_names_def intro: fmdom'I)
      then have "x \<notin> free_names r" using assms by blast
      with Some p show ?thesis by simp
    qed
  qed
  then show ?thesis using assms by (simp add: substituted_context_def fmdrop_fmupd_same fmdrop_idle')
qed

lemma global_annotations_closed:
  assumes "gctx_typing g"
  shows "fmlookup g X = Some (DADT t) \<Longrightarrow> free_names t = {}"
    and "fmlookup g X = Some (DFun (l,t) e) \<Longrightarrow> free_names t = {}"
    and "fmlookup g X = Some (DOADT t e) \<Longrightarrow> free_names t = {}"
proof -
  assume "fmlookup g X = Some (DADT t)"
  with assms have "gdef_typing g (DADT t)" by (simp add: gctx_typing_def)
  then show "free_names t = {}"
    by (cases rule: gdef_typing.cases) (auto dest: original_names(2))
next
  assume "fmlookup g X = Some (DFun (l,t) e)"
  with assms have "gdef_typing g (DFun (l,t) e)" by (simp add: gctx_typing_def)
  then show "free_names t = {}"
    by (cases rule: gdef_typing.cases) (auto dest: original_names(2))
next
  assume "fmlookup g X = Some (DOADT t e)"
  with assms have "gdef_typing g (DOADT t e)" by (simp add: gctx_typing_def)
  then show "free_names t = {}"
    by (cases rule: gdef_typing.cases) (auto dest: original_names(2))
qed

locale runtime_substitution =
  fixes g :: gctx and eq :: "expr \<Rightarrow> expr \<Rightarrow> bool" and ob :: "expr \<Rightarrow> bool"
  assumes global_ok: "gctx_typing g"
    and eq_substitute: "eq a b \<Longrightarrow> scoped a 0 \<Longrightarrow> scoped b 0 \<Longrightarrow> scoped v 0 \<Longrightarrow> eq (substitute x v a) (substitute x v b)"
    and ob_substitute: "ob a \<Longrightarrow> scoped a 0 \<Longrightarrow> scoped v 0 \<Longrightarrow> ob (substitute x v a)"
begin

abbreviation typed where "typed \<equiv> rtyping g eq ob"

lemma cofinite_substitute:
  assumes co: "\<forall>y. y \<notin> set L \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (l,t) G) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (l,t) G)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e)) q (substitute x v (F y)))"
    and lx: "fmlookup G x = Some (p,T)" and v: "typed H v p (substitute x v T)"
    and h: "context_included (substituted_context x v G) H"
    and sv: "scoped v 0"
  shows "\<exists>L'. \<forall>y. y \<notin> set L' \<longrightarrow>
    typed (fmupd y (l,substitute x v t) H) (open_term (EFVar y) (substitute x v e)) q (substitute x v (F y))"
proof -
  let ?A = "set L \<union> {x} \<union> fmdom' H"
  have "finite ?A" by simp
  then obtain L' where L': "set L' = ?A" using finite_list by metis
  have "\<forall>y. y \<notin> set L' \<longrightarrow>
    typed (fmupd y (l,substitute x v t) H) (open_term (EFVar y) (substitute x v e)) q (substitute x v (F y))"
  proof (intro allI impI)
    fix y assume y: "y \<notin> set L'"
    let ?H = "fmupd y (l,substitute x v t) H"
    have xy: "x \<noteq> y" and fresh: "fmlookup H y = None" using y L' by auto
    have lx': "fmlookup (fmupd y (l,t) G) x = Some (p,T)" using lx xy by simp
    have v': "typed ?H v p (substitute x v T)"
      by (rule relaxed_weaken(1)[OF v context_included_fresh[OF fresh]])
    have ctx: "context_included (substituted_context x v (fmupd y (l,t) G)) ?H"
      using context_included_update[OF h, of y "(l,substitute x v t)"]
      by (simp add: substituted_context_other[OF xy])
    from co y L' lx' v' ctx have "typed ?H (substitute x v (open_term (EFVar y) e)) q (substitute x v (F y))"
      by blast
    then show "typed ?H (open_term (EFVar y) (substitute x v e)) q (substitute x v (F y))"
      using xy sv by (auto simp: substitute_open)
  qed
  then show ?thesis by blast
qed

lemma cofinite_kind_substitute:
  assumes co: "\<forall>y. y \<notin> set L \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (l,t) G) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (l,t) G)) K \<longrightarrow>
      rkind g eq ob K (substitute x v (open_term (EFVar y) e)))"
    and lx: "fmlookup G x = Some (p,T)" and v: "typed H v p (substitute x v T)"
    and h: "context_included (substituted_context x v G) H"
    and sv: "scoped v 0"
  shows "\<exists>L'. \<forall>y. y \<notin> set L' \<longrightarrow>
    rkind g eq ob (fmupd y (l,substitute x v t) H) (open_term (EFVar y) (substitute x v e))"
proof -
  let ?A = "set L \<union> {x} \<union> fmdom' H"
  have "finite ?A" by simp
  then obtain L' where L': "set L' = ?A" using finite_list by metis
  have "\<forall>y. y \<notin> set L' \<longrightarrow>
    rkind g eq ob (fmupd y (l,substitute x v t) H) (open_term (EFVar y) (substitute x v e))"
  proof (intro allI impI)
    fix y assume y: "y \<notin> set L'"
    let ?H = "fmupd y (l,substitute x v t) H"
    have xy: "x \<noteq> y" and fresh: "fmlookup H y = None" using y L' by auto
    have lx': "fmlookup (fmupd y (l,t) G) x = Some (p,T)" using lx xy by simp
    have v': "typed ?H v p (substitute x v T)"
      by (rule relaxed_weaken(1)[OF v context_included_fresh[OF fresh]])
    have ctx: "context_included (substituted_context x v (fmupd y (l,t) G)) ?H"
      using context_included_update[OF h, of y "(l,substitute x v t)"]
      by (simp add: substituted_context_other[OF xy])
    from co y L' lx' v' ctx have "rkind g eq ob ?H (substitute x v (open_term (EFVar y) e))"
      by blast
    then show "rkind g eq ob ?H (open_term (EFVar y) (substitute x v e))"
      using xy sv by (auto simp: substitute_open)
  qed
  then show ?thesis by blast
qed

lemma relaxed_substitute:
  "typed G e l t \<Longrightarrow> fmlookup G x = Some (p,T) \<Longrightarrow>
    typed H v p (substitute x v T) \<Longrightarrow> context_included (substituted_context x v G) H \<Longrightarrow>
    typed H (substitute x v e) l (substitute x v t)"
  "rkind g eq ob G u \<Longrightarrow> fmlookup G x = Some (p,T) \<Longrightarrow>
    typed K v p (substitute x v T) \<Longrightarrow> context_included (substituted_context x v G) K \<Longrightarrow>
    rkind g eq ob K (substitute x v u)"
proof (induction arbitrary: H and K rule: rtyping_rkind.inducts)
  case (RFVar G y l t)
  then show ?case
  proof (cases "x = y")
    case True
    with RFVar show ?thesis by simp
  next
    case False
    from substituted_context_lookup[OF False RFVar.hyps(1)] RFVar.prems(3) have
      "fmlookup H y = Some (l,substitute x v t)" by (simp add: context_included_def)
    with False RFVar show ?thesis
      by (auto intro: rtyping_rkind.RFVar substitute_scoped dest: relaxed_type_scope)
  qed
next
  case RFun
  then show ?case
    using global_annotations_closed(2)[OF global_ok] by (auto intro: rtyping_rkind.RFun)
next
  case (RAbs L l2 t2 gam e l1 t1)
  have sv: "scoped v 0" using relaxed_type_scope[OF RAbs.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (l2,t2) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (l2,t2) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e)) l1 (substitute x v (open_term (EFVar y) t1)))"
    using RAbs by blast
  from cofinite_substitute[OF b1 RAbs.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    typed (fmupd y (l2,substitute x v t2) H) (open_term (EFVar y) (substitute x v e)) l1
      (substitute x v (open_term (EFVar y) t1))" by blast
  have d1: "\<forall>y. y \<notin> set (x # L1') \<longrightarrow>
    typed (fmupd y (l2,substitute x v t2) H) (open_term (EFVar y) (substitute x v e)) l1
      (open_term (EFVar y) (substitute x v t1))" using c1 sv by (auto simp: substitute_open)
  from rtyping_rkind.RAbs[OF d1 substitute_scoped[OF RAbs.hyps sv]]
  show ?case by simp
next
  case (RLet gam e1 l1 t1 L e2 l2 t2 l)
  have sv: "scoped v 0" using relaxed_type_scope[OF RLet.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (l1,t1) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (l1,t1) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e2)) l2 (substitute x v (open_term (EFVar y) t2)))"
    using RLet by blast
  from cofinite_substitute[OF b1 RLet.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    typed (fmupd y (l1,substitute x v t1) H) (open_term (EFVar y) (substitute x v e2)) l2
      (substitute x v (open_term (EFVar y) t2))" by blast
  have d1: "\<forall>y. y \<notin> set (x # L1') \<longrightarrow>
    typed (fmupd y (l1,substitute x v t1) H) (open_term (EFVar y) (substitute x v e2)) l2
      (open_term (EFVar y) (substitute x v t2))" using c1 sv by (auto simp: substitute_open)
  from rtyping_rkind.RLet[OF RLet.IH(2)[OF RLet.prems] d1 RLet.hyps(1)] sv
  show ?case by (simp add: substitute_open)
next
  case (RCase gam e0 t1 t2 L1 e1 l1 t L2 e2 l2 l)
  have sv: "scoped v 0" using relaxed_type_scope[OF RCase.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L1 \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (False,t1) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,t1) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e1)) l1 (substitute x v (open_term (EInj False True (ESum False t1 t2) (EFVar y)) t)))"
    using RCase by blast
  from cofinite_substitute[OF b1 RCase.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    typed (fmupd y (False,substitute x v t1) H) (open_term (EFVar y) (substitute x v e1)) l1
      (substitute x v (open_term (EInj False True (ESum False t1 t2) (EFVar y)) t))" by blast
  have b2: "\<forall>y. y \<notin> set L2 \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (False,t2) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,t2) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e2)) l2 (substitute x v (open_term (EInj False False (ESum False t1 t2) (EFVar y)) t)))"
    using RCase by blast
  from cofinite_substitute[OF b2 RCase.prems sv]
  obtain L2' where c2: "\<forall>y. y \<notin> set L2' \<longrightarrow>
    typed (fmupd y (False,substitute x v t2) H) (open_term (EFVar y) (substitute x v e2)) l2
      (substitute x v (open_term (EInj False False (ESum False t1 t2) (EFVar y)) t))" by blast
  have d1: "\<forall>y. y \<notin> set (x # L1') \<longrightarrow>
    typed (fmupd y (False,substitute x v t1) H) (open_term (EFVar y) (substitute x v e1)) l1
      (open_term (EInj False True (ESum False (substitute x v t1) (substitute x v t2)) (EFVar y)) (substitute x v t))" using c1 sv by (auto simp: substitute_open)
  have d2: "\<forall>y. y \<notin> set (x # L2') \<longrightarrow>
    typed (fmupd y (False,substitute x v t2) H) (open_term (EFVar y) (substitute x v e2)) l2
      (open_term (EInj False False (ESum False (substitute x v t1) (substitute x v t2)) (EFVar y)) (substitute x v t))" using c2 sv by (auto simp: substitute_open)
  from rtyping_rkind.RCase[OF RCase.IH(2)[OF RCase.prems,simplified substitute.simps] d1 d2 substitute_scoped[OF RCase.hyps(1) sv] RCase.hyps(2)] sv
  show ?case by (simp add: substitute_open)
next
  case (RCaseNoDep gam e0 l0 t1 t2 L1 e1 l1 t L2 e2 l2 l)
  have sv: "scoped v 0" using relaxed_type_scope[OF RCaseNoDep.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L1 \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (l0,t1) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (l0,t1) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e1)) l1 (substitute x v (t)))"
    using RCaseNoDep by blast
  from cofinite_substitute[OF b1 RCaseNoDep.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    typed (fmupd y (l0,substitute x v t1) H) (open_term (EFVar y) (substitute x v e1)) l1
      (substitute x v (t))" by blast
  have b2: "\<forall>y. y \<notin> set L2 \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (l0,t2) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (l0,t2) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e2)) l2 (substitute x v (t)))"
    using RCaseNoDep by blast
  from cofinite_substitute[OF b2 RCaseNoDep.prems sv]
  obtain L2' where c2: "\<forall>y. y \<notin> set L2' \<longrightarrow>
    typed (fmupd y (l0,substitute x v t2) H) (open_term (EFVar y) (substitute x v e2)) l2
      (substitute x v (t))" by blast
  from rtyping_rkind.RCaseNoDep[OF RCaseNoDep.IH(2)[OF RCaseNoDep.prems,simplified substitute.simps] c1 c2 substitute_scoped[OF RCaseNoDep.hyps(1) sv] RCaseNoDep.hyps(2)] sv
  show ?case by (simp add: substitute_open)
next
  case (ROCase gam e0 t1 t2 L1 e1 l1 t L2 e2 l2)
  have sv: "scoped v 0" using relaxed_type_scope[OF ROCase.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L1 \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (False,t1) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,t1) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e1)) l1 (substitute x v (t)))"
    using ROCase by blast
  from cofinite_substitute[OF b1 ROCase.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    typed (fmupd y (False,substitute x v t1) H) (open_term (EFVar y) (substitute x v e1)) l1
      (substitute x v (t))" by blast
  have b2: "\<forall>y. y \<notin> set L2 \<longrightarrow>
    (\<forall>K. fmlookup (fmupd y (False,t2) gam) x = Some (p,T) \<longrightarrow>
      typed K v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,t2) gam)) K \<longrightarrow>
      typed K (substitute x v (open_term (EFVar y) e2)) l2 (substitute x v (t)))"
    using ROCase by blast
  from cofinite_substitute[OF b2 ROCase.prems sv]
  obtain L2' where c2: "\<forall>y. y \<notin> set L2' \<longrightarrow>
    typed (fmupd y (False,substitute x v t2) H) (open_term (EFVar y) (substitute x v e2)) l2
      (substitute x v (t))" by blast
  from rtyping_rkind.ROCase[OF ROCase.IH(2)[OF ROCase.prems,simplified substitute.simps] c1 c2 substitute_scoped[OF ROCase.hyps(1) sv]] sv
  show ?case by (simp add: substitute_open)
next
  case RUnfold
  then show ?case using global_annotations_closed(1)[OF global_ok]
    by (auto intro: rtyping_rkind.RUnfold)
next
  case RFold
  then show ?case using global_annotations_closed(1)[OF global_ok]
    by (auto intro: rtyping_rkind.RFold)
next
  case (RBoxedInj b w a G)
  have "free_names w = {}" using ovalty_values[OF RBoxedInj.hyps] by simp
  with rtyping_rkind.RBoxedInj[OF RBoxedInj.hyps,of g eq ob H] show ?case by simp
next
  case (RApp gam e1 l1 l2 t2 t1 e2)
  have sv: "scoped v 0" using relaxed_type_scope[OF RApp.prems(2)] by simp
  from rtyping_rkind.RApp[OF RApp.IH(2)[OF RApp.prems,simplified substitute.simps substitute_open[OF sv]] RApp.IH(4)[OF RApp.prems,simplified substitute.simps substitute_open[OF sv]] ] sv
  show ?case by (simp add: substitute_open)
next
  case (RProj gam e l t1 t2 b)
  have sv: "scoped v 0" using relaxed_type_scope[OF RProj.prems(2)] by simp
  from RProj.IH(2)[OF RProj.prems]  show ?case
    by (cases b) (simp_all add: rtyping_rkind.RProj[where b=True,simplified] rtyping_rkind.RProj[where b=False,simplified])
next
  case (RInj gam e l b t1 t2)
  have sv: "scoped v 0" using relaxed_type_scope[OF RInj.prems(2)] by simp
  have ss: "scoped (substitute x v (ESum False t1 t2)) (0)" by (rule substitute_scoped[OF RInj.hyps(1) sv])
  from RInj.IH(2)[OF RInj.prems] ss show ?case
    by (cases b) (simp_all add: rtyping_rkind.RInj[where b=True,simplified] rtyping_rkind.RInj[where b=False,simplified])
next
  case (RIf gam e0 e1 l1 t e2 l2 l)
  have sv: "scoped v 0" using relaxed_type_scope[OF RIf.prems(2)] by simp
  have ss: "scoped (substitute x v (t)) (Suc 0)" by (rule substitute_scoped[OF RIf.hyps(1) sv])
  from rtyping_rkind.RIf[OF RIf.IH(2)[OF RIf.prems,simplified substitute.simps substitute_open[OF sv]] RIf.IH(4)[OF RIf.prems,simplified substitute.simps substitute_open[OF sv]] RIf.IH(6)[OF RIf.prems,simplified substitute.simps substitute_open[OF sv]] ss RIf.hyps(2)] sv
  show ?case by (simp add: substitute_open)
next
  case (RIfNoDep gam e0 l0 e1 l1 t e2 l2 l)
  have sv: "scoped v 0" using relaxed_type_scope[OF RIfNoDep.prems(2)] by simp
  from rtyping_rkind.RIfNoDep[OF RIfNoDep.IH(2)[OF RIfNoDep.prems,simplified substitute.simps] RIfNoDep.IH(4)[OF RIfNoDep.prems,simplified substitute.simps] RIfNoDep.IH(6)[OF RIfNoDep.prems,simplified substitute.simps] RIfNoDep.hyps(1)] sv
  show ?case by (simp add: substitute_open)
next
  case (RMux gam e0 e1 t e2)
  have original_ob: "ob (t)" using RMux by blast
  have sv: "scoped v 0" using relaxed_type_scope[OF RMux.prems(2)] by simp
  have o: "ob (substitute x v (t))" by (rule ob_substitute[OF original_ob _ sv]) (use RMux relaxed_type_scope in blast)
  from rtyping_rkind.RMux[OF RMux.IH(2)[OF RMux.prems,simplified substitute.simps] RMux.IH(4)[OF RMux.prems,simplified substitute.simps] RMux.IH(6)[OF RMux.prems,simplified substitute.simps] o] sv
  show ?case by (simp add: substitute_open)
next
  case (ROInj gam e b t1 t2)
  have original_ob: "ob (ESum True t1 t2)" using ROInj by blast
  have sv: "scoped v 0" using relaxed_type_scope[OF ROInj.prems(2)] by simp
  have sc: "scoped (ESum True t1 t2) 0" using ROInj by blast
  have ss: "scoped (substitute x v (ESum True t1 t2)) (0)" by (rule substitute_scoped[OF sc sv])
  have o: "ob (substitute x v (ESum True t1 t2))" by (rule ob_substitute[OF original_ob sc sv])
  have kt: "rkind g eq ob H (substitute x v (ESum True t1 t2))" using ROInj by blast
  from ROInj.IH(2)[OF ROInj.prems] kt o ss show ?case
    by (cases b) (simp_all add: rtyping_rkind.ROInj[where b=True,simplified] rtyping_rkind.ROInj[where b=False,simplified])
next
  case (RTape gam e l t)
  have original_ob: "ob (t)" using RTape by blast
  have sv: "scoped v 0" using relaxed_type_scope[OF RTape.prems(2)] by simp
  have o: "ob (substitute x v (t))" by (rule ob_substitute[OF original_ob _ sv]) (use RTape relaxed_type_scope in blast)
  from rtyping_rkind.RTape[OF RTape.IH(2)[OF RTape.prems,simplified substitute.simps] o] sv
  show ?case by (simp add: substitute_open)
next
  case (RConv gam e l' t' t l)
  have sv: "scoped v 0" using relaxed_type_scope[OF RConv.prems(2)] by simp
  have src: "eq t' t" and sc: "scoped t' 0" and tg: "scoped t 0" and lab: "l' \<longrightarrow> l"
    using RConv relaxed_type_scope by blast+
  have ss: "scoped (substitute x v t) 0" by (rule substitute_scoped[OF tg sv])
  have eqt: "eq (substitute x v t') (substitute x v t)" by (rule eq_substitute[OF src sc tg sv])
  from rtyping_rkind.RConv[OF RConv.IH(2)[OF RConv.prems,simplified substitute.simps] eqt ss lab] sv
  show ?case by (simp add: substitute_open)
next
  case ROIf
  have sv: "scoped v 0" using relaxed_type_scope[OF ROIf.prems(2)] by simp
  from rtyping_rkind.ROIf[OF ROIf.IH(2)[OF ROIf.prems,simplified substitute.simps]
    ROIf.IH(4)[OF ROIf.prems] ROIf.IH(6)[OF ROIf.prems] substitute_scoped[OF ROIf.hyps(1) sv]]
  show ?case by simp
next
  case RKOADT
  then show ?case using global_annotations_closed(3)[OF global_ok]
    by (auto intro: rtyping_rkind.RKOADT)
next
  case RKPi
  have sv: "scoped v 0" using relaxed_type_scope[OF RKPi.prems(2)] by simp
  from rtyping_rkind.RKPi[OF substitute_scoped[OF RKPi.hyps sv,simplified substitute.simps]]
  show ?case by simp
next
  case (RKCase gam e t u L1 a L2 b)
  have sv: "scoped v 0" using relaxed_type_scope[OF RKCase.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L1 \<longrightarrow>
    (\<forall>H. fmlookup (fmupd y (False,t) gam) x = Some (p,T) \<longrightarrow>
      typed H v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,t) gam)) H \<longrightarrow>
      rkind g eq ob H (substitute x v (open_term (EFVar y) a)))"
    using RKCase by blast
  from cofinite_kind_substitute[OF b1 RKCase.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    rkind g eq ob (fmupd y (False,substitute x v t) K) (open_term (EFVar y) (substitute x v a))" by blast
  have b2: "\<forall>y. y \<notin> set L2 \<longrightarrow>
    (\<forall>H. fmlookup (fmupd y (False,u) gam) x = Some (p,T) \<longrightarrow>
      typed H v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,u) gam)) H \<longrightarrow>
      rkind g eq ob H (substitute x v (open_term (EFVar y) b)))"
    using RKCase by blast
  from cofinite_kind_substitute[OF b2 RKCase.prems sv]
  obtain L2' where c2: "\<forall>y. y \<notin> set L2' \<longrightarrow>
    rkind g eq ob (fmupd y (False,substitute x v u) K) (open_term (EFVar y) (substitute x v b))" by blast
  from rtyping_rkind.RKCase[OF RKCase.IH(2)[OF RKCase.prems,simplified substitute.simps] c1 c2]
  show ?case by simp
next
  case (RKLet gam e t L b)
  have sv: "scoped v 0" using relaxed_type_scope[OF RKLet.prems(2)] by simp
  have b1: "\<forall>y. y \<notin> set L \<longrightarrow>
    (\<forall>H. fmlookup (fmupd y (False,t) gam) x = Some (p,T) \<longrightarrow>
      typed H v p (substitute x v T) \<longrightarrow>
      context_included (substituted_context x v (fmupd y (False,t) gam)) H \<longrightarrow>
      rkind g eq ob H (substitute x v (open_term (EFVar y) b)))"
    using RKLet by blast
  from cofinite_kind_substitute[OF b1 RKLet.prems sv]
  obtain L1' where c1: "\<forall>y. y \<notin> set L1' \<longrightarrow>
    rkind g eq ob (fmupd y (False,substitute x v t) K) (open_term (EFVar y) (substitute x v b))" by blast
  from rtyping_rkind.RKLet[OF RKLet.IH(2)[OF RKLet.prems,simplified substitute.simps] c1]
  show ?case by simp
qed (auto simp: substitute_open intro: rtyping_rkind.intros substitute_scoped eq_substitute ob_substitute
     dest: relaxed_type_scope split: if_splits)

lemma typed_cofinite_open:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow>
    typed (fmupd x (l,t) G) (open_term (EFVar x) e) q (open_term (EFVar x) u)"
    and v: "typed G v l t"
  shows "typed G (open_term v e) q (open_term v u)"
proof -
  let ?S = "set L \<union> fmdom' G \<union> context_names G \<union> free_names t \<union> free_names e \<union> free_names u"
  have fin: "finite ?S" by simp
  from fresh_name[OF fin] obtain x where x: "x \<notin> ?S" by blast
  with co have t: "typed (fmupd x (l,t) G) (open_term (EFVar x) e) q (open_term (EFVar x) u)" by blast
  have sx: "substitute x v t = t" using x by simp
  have ctx: "context_included (substituted_context x v (fmupd x (l,t) G)) G"
    using substituted_context_fresh[of x G v l t] x by (simp add: context_included_def)
  have v': "typed G v l (substitute x v t)" using v sx by simp
  from relaxed_substitute(1)[OF t _ v' ctx] x
  show ?thesis by (simp add: substitute_fresh_open)
qed

lemma typed_cofinite_case_open:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow>
    typed (fmupd x (l,t) G) (open_term (EFVar x) e) q (open_term (EInj False b w (EFVar x)) u)"
    and v: "typed G v l t"
  shows "typed G (open_term v e) q (open_term (EInj False b w v) u)"
proof -
  let ?S = "set L \<union> fmdom' G \<union> context_names G \<union> free_names t \<union> free_names e \<union> free_names u \<union> free_names w"
  have fin: "finite ?S" by simp
  from fresh_name[OF fin] obtain x where x: "x \<notin> ?S" by blast
  with co have t: "typed (fmupd x (l,t) G) (open_term (EFVar x) e) q
    (open_term (EInj False b w (EFVar x)) u)" by blast
  have sx: "substitute x v t = t" using x by simp
  have ctx: "context_included (substituted_context x v (fmupd x (l,t) G)) G"
    using substituted_context_fresh[of x G v l t] x by (simp add: context_included_def)
  have v': "typed G v l (substitute x v t)" using v sx by simp
  have sv: "scoped v 0" using relaxed_type_scope[OF v] by simp
  from relaxed_substitute(1)[OF t _ v' ctx] x sv
  show ?thesis by (simp add: substitute_fresh_open substitute_open)
qed

lemma kind_cofinite_open:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow>
    rkind g eq ob (fmupd x (l,t) G) (open_term (EFVar x) e)"
    and v: "typed G v l t"
  shows "rkind g eq ob G (open_term v e)"
proof -
  let ?S = "set L \<union> fmdom' G \<union> context_names G \<union> free_names t \<union> free_names e"
  have fin: "finite ?S" by simp
  from fresh_name[OF fin] obtain x where x: "x \<notin> ?S" by blast
  with co have t: "rkind g eq ob (fmupd x (l,t) G) (open_term (EFVar x) e)" by blast
  have sx: "substitute x v t = t" using x by simp
  have ctx: "context_included (substituted_context x v (fmupd x (l,t) G)) G"
    using substituted_context_fresh[of x G v l t] x by (simp add: context_included_def)
  have v': "typed G v l (substitute x v t)" using v sx by simp
  from relaxed_substitute(2)[OF t _ v' ctx] x
  show ?thesis by (simp add: substitute_fresh_open)
qed

end

locale original_typing_model =
  fixes g :: gctx and eq :: "expr \<Rightarrow> expr \<Rightarrow> bool" and ob :: "expr \<Rightarrow> bool"
  assumes g: "gctx_typing g"
    and convert: "pared_equiv g a b \<Longrightarrow> eq a b"
    and kind_oblivious: "kinding g gam t KObliv \<Longrightarrow> ob t"
begin

lemma original_into_relaxed:
  "typing g' gam e l t \<Longrightarrow> g' = g \<Longrightarrow> rtyping g eq ob gam e l t"
  "kinding g' gam t k \<Longrightarrow> g' = g \<Longrightarrow> rkind g eq ob gam t"
proof (induction rule: typing_kinding.inducts)
  case TFun
  then show ?case by (auto intro: rtyping_rkind.RFun scope_global_function[OF g])
next
  case TUnfold
  then show ?case by (auto intro: rtyping_rkind.RUnfold scope_global_adt[OF g])
next
  case TAbs
  then show ?case by (blast intro: rtyping_rkind.RAbs scoped_subject(2))
next
  case TLet
  then show ?case by (blast intro: rtyping_rkind.RLet)
next
  case TIf
  then show ?case by (blast intro: rtyping_rkind.RIf scope_open_reverse scoped_subject(2))
next
  case TCase
  then show ?case by (blast intro: rtyping_rkind.RCase scope_open_reverse scoped_subject(2))
next
  case TCaseNoDep
  then show ?case by (blast intro: rtyping_rkind.RCaseNoDep scoped_subject(2))
next
  case TOCase
  then show ?case by (blast intro: rtyping_rkind.ROCase scoped_subject(2))
next
  case KLet
  then show ?case by (blast intro: rtyping_rkind.RKLet)
next
  case KCase
  then show ?case by (blast intro: rtyping_rkind.RKCase)
next
  case (KPi L g' l t1 gam t2 k2 k1)
  have cod: "scoped t2 (Suc 0)"
  proof -
    obtain x where "x \<notin> set L" using fresh_name[OF finite_set,of L] by blast
    with KPi have "kinding g' (fmupd x (l,t1) gam) (open_term (EFVar x) t2) k2" by blast
    from scoped_subject(2)[OF this] show ?thesis by simp
  qed
  show ?case by (rule rtyping_rkind.RKPi) (use KPi cod in \<open>auto dest: scoped_subject(2)\<close>)
next
  case TProj
  show ?case by (rule rtyping_rkind.RProj) (use TProj in blast)
qed (auto intro: rtyping_rkind.intros kind_oblivious scoped_subject(2) convert)

lemmas original_relaxed_typing = original_into_relaxed(1)[OF _ refl]
lemmas original_relaxed_kinding = original_into_relaxed(2)[OF _ refl]

lemma relaxed_global_function:
  assumes l: "fmlookup g X = Some (DFun (l,t) e)"
  shows "rtyping g eq ob gam e l t"
  by (rule relaxed_weaken(1)[OF original_relaxed_typing[OF typed_global_function[OF g l]]]) simp

lemma relaxed_global_oadt:
  assumes io: "fmlookup g X = Some (DOADT t e)"
  shows "\<exists>L. \<forall>x. x \<notin> set L \<longrightarrow> rkind g eq ob (fmupd x (False,t) gam) (open_term (EFVar x) e)"
proof -
  have "gdef_typing g (DOADT t e)" using g io unfolding gctx_typing_def by blast
  then obtain L where k: "\<forall>x. x \<notin> set L \<longrightarrow>
       kinding g (fmupd x (False,t) fmempty) (open_term (EFVar x) e) KObliv"
    by (cases rule: gdef_typing.cases) auto
  have "\<forall>x. x \<notin> set L \<longrightarrow> rkind g eq ob (fmupd x (False,t) gam) (open_term (EFVar x) e)"
  proof (intro allI impI)
    fix x assume "x \<notin> set L"
    with k have "kinding g (fmupd x (False,t) fmempty) (open_term (EFVar x) e) KObliv" by blast
    from original_relaxed_kinding[OF this] show
      "rkind g eq ob (fmupd x (False,t) gam) (open_term (EFVar x) e)"
      by (rule relaxed_weaken(2)) (simp add: context_included_update)
  qed
  then show ?thesis by blast
qed

end

context runtime_type_model
begin

lemma relaxed_guarded:
  "rtyping g eq ob gam e l t \<Longrightarrow> guarded e"
  "rkind g eq ob gam t \<Longrightarrow> guarded t"
proof (induction rule: rtyping_rkind.inducts)
  case (RMux gam e0 e1 t e2)
  have t: "ob t" using RMux by blast
  then show ?case using weak_oblivious_representations[OF RMux.IH(3,5) _ _ t] RMux by auto
qed auto

end

section \<open>A confluent model of type conversion\<close>

datatype symbol =
    MUnitT | MBool bool | MProd | MSum bool | MPi bool
  | MUnit | MLit bool | MAbs bool | MApp | MLet | MIf | MPair | MProj bool
  | MInj bool bool | MCase bool | MFold string | MUnfold string | MSec | MMux | MSecret bool

datatype mterm = Bound nat | Global string | Bind mterm | Node symbol "mterm list"

fun lift_index where
  "lift_index r 0 = 0"
| "lift_index r (Suc k) = Suc (r k)"

primrec rename_model where
  "rename_model r (Bound i) = Bound (r i)"
| "rename_model r (Global X) = Global X"
| "rename_model r (Bind b) = Bind (rename_model (lift_index r) b)"
| "rename_model r (Node c es) = Node c (map (rename_model r) es)"

fun lift_subst where
  "lift_subst r 0 = Bound 0"
| "lift_subst r (Suc k) = rename_model Suc (r k)"

primrec subst_model where
  "subst_model r (Bound i) = r i"
| "subst_model r (Global X) = Global X"
| "subst_model r (Bind b) = Bind (subst_model (lift_subst r) b)"
| "subst_model r (Node c es) = Node c (map (subst_model r) es)"

fun model_arg where
  "model_arg v 0 = v"
| "model_arg v (Suc i) = Bound i"

definition model_open where "model_open v b = subst_model (model_arg v) b"

primrec model_scoped where
  "model_scoped (Bound i) d = (i < d)"
| "model_scoped (Global X) d = True"
| "model_scoped (Bind x) d = model_scoped x (Suc d)"
| "model_scoped (Node c ts) d = (list_all (\<lambda>r. r d) (map model_scoped ts))"

declare model_scoped.simps(4)[simp del]

lemma model_scope_Node [simp]:
  "model_scoped (Node c ts) d = (\<forall>t\<in>set ts. model_scoped t d)"
  by (simp add: model_scoped.simps(4) list_all_iff)

lemma lift_index_comp:
  "lift_index (r \<circ> s) = lift_index r \<circ> lift_index s"
  by (rule ext) (rename_tac n; case_tac n; simp)

lemma rename_model_id [simp]: "rename_model id t = t"
proof (induction t)
  case Bind
  have "lift_index id = id" by (rule ext) (rename_tac n; case_tac n; simp)
  from this[unfolded id_def] Bind show ?case by simp
qed (auto intro!: map_idI)

lemma rename_model_comp:
  "rename_model r (rename_model s t) = rename_model (r \<circ> s) t"
  by (induction t arbitrary: r s) (auto simp: lift_index_comp map_idI)

lemma rename_after_subst:
  "rename_model r (subst_model s t) = subst_model (rename_model r \<circ> s) t"
proof (induction t arbitrary: r s)
  case Bind
  have "rename_model (lift_index r) \<circ> lift_subst s = lift_subst (rename_model r \<circ> s)"
    by (rule ext) (rename_tac n; case_tac n; simp add: rename_model_comp o_def)
  with Bind show ?case by (simp add: o_def)
qed (auto intro!: map_idI)

lemma subst_after_rename:
  "subst_model r (rename_model s t) = subst_model (r \<circ> s) t"
proof (induction t arbitrary: r s)
  case Bind
  have "lift_subst r \<circ> lift_index s = lift_subst (r \<circ> s)"
    by (rule ext) (rename_tac n; case_tac n; simp)
  with Bind show ?case by (simp add: o_def)
qed (auto intro!: map_idI)

lemma substitution_identity [simp]: "subst_model Bound t = t"
proof (induction t)
  case Bind
  have "lift_subst Bound = Bound"
    by (rule ext) (rename_tac n; case_tac n; simp)
  with Bind show ?case by (simp add: o_def)
qed (auto intro!: map_idI)

lemma subst_model_composition:
  "subst_model r (subst_model s t) = subst_model (subst_model r \<circ> s) t"
proof (induction t arbitrary: r s)
  case Bind
  have "subst_model (lift_subst r) \<circ> lift_subst s = lift_subst (subst_model r \<circ> s)"
    by (rule ext) (rename_tac n; case_tac n; simp add: subst_after_rename rename_after_subst o_def)
  with Bind show ?case by (simp add: o_def)
qed (auto intro!: map_idI)

lemma subst_model_open:
  "subst_model r (model_open a e) =
   model_open (subst_model r a) (subst_model (lift_subst r) e)"
proof -
  have "subst_model r \<circ> model_arg a =
    subst_model (model_arg (subst_model r a)) \<circ> lift_subst r"
    by (rule ext) (rename_tac n; case_tac n;
      simp add: subst_after_rename o_def)
  then show ?thesis unfolding model_open_def by (simp add: subst_model_composition)
qed

lemma scoped_subst_identity:
  "model_scoped t d \<Longrightarrow> (\<forall>i<d. r i = Bound i) \<Longrightarrow> subst_model r t = t"
proof (induction t arbitrary: d r)
  case Bind
  have "\<forall>i<Suc d. lift_subst r i = Bound i" using Bind.prems(2)
    by (intro allI impI; rename_tac i; case_tac i; simp)
  with Bind show ?case by (simp add: o_def)
qed (auto intro!: map_idI)

lemma scoped_rename_identity:
  "model_scoped t d \<Longrightarrow> (\<forall>i<d. r i = i) \<Longrightarrow> rename_model r t = t"
proof (induction t arbitrary: d r)
  case Bind
  have "\<forall>i<Suc d. lift_index r i = i" using Bind.prems(2)
    by (intro allI impI; rename_tac i; case_tac i; simp)
  with Bind show ?case by (simp add: o_def)
qed (auto intro!: map_idI)

primrec embed where
  "embed (EBVar i) r d = Bound i"
| "embed (EFVar x) r d = Bound (d + r x)"
| "embed (EGVar X) r d = Global X"
| "embed EUnitT r d = Node MUnitT []"
| "embed (EBool x) r d = Node (MBool x) []"
| "embed (EProd a b) r d = Node MProd [embed a r d, embed b r d]"
| "embed (ESum l a b) r d = Node (MSum l) [embed a r d, embed b r d]"
| "embed (EPi l a b) r d = Node (MPi l) [embed a r d, Bind (embed b r (Suc d))]"
| "embed EUnitV r d = Node MUnit []"
| "embed (ELit b) r d = Node (MLit b) []"
| "embed (EAbs l a b) r d = Node (MAbs l) [embed a r d, Bind (embed b r (Suc d))]"
| "embed (EApp a b) r d = Node MApp [embed a r d, embed b r d]"
| "embed (ELet a b) r d = Node MLet [embed a r d, Bind (embed b r (Suc d))]"
| "embed (EIte l a b c) r d = Node (if l then MMux else MIf) [embed a r d, embed b r d, embed c r d]"
| "embed (EPair a b) r d = Node MPair [embed a r d, embed b r d]"
| "embed (EProj l a) r d = Node (MProj l) [embed a r d]"
| "embed (EInj l b a c) r d = Node (MInj l b) [embed a r d, embed c r d]"
| "embed (ECase l a b c) r d = Node (MCase l) [embed a r d, Bind (embed b r (Suc d)), Bind (embed c r (Suc d))]"
| "embed (EFold x a) r d = Node (MFold x) [embed a r d]"
| "embed (EUnfold x a) r d = Node (MUnfold x) [embed a r d]"
| "embed (ESec a) r d = Node MSec [embed a r d]"
| "embed (ETape a) r d = embed a r d"
| "embed (EMux a b c) r d = Node MMux [embed a r d, embed b r d, embed c r d]"
| "embed (EBoxedLit b) r d = Node (MSecret b) []"
| "embed (EBoxedInj b t v) r d = Node (MInj True b) [embed t r d, embed v r d]"

lemma embed_closed:
  "scoped e d \<Longrightarrow> free_names e = {} \<Longrightarrow> model_scoped (embed e r d) d"
  by (induction e arbitrary: d) (auto dest: oval_scoped otval_scoped)

lemma embed_names:
  "scoped e d \<Longrightarrow> (\<forall>x\<in>free_names e. r x = r' x) \<Longrightarrow> embed e r d = embed e r' d"
  by (induction e arbitrary: d) (auto dest: oval_scoped otval_scoped)

definition shift_from :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "shift_from d j i = (if i < d then i else j + i)"

lemma shift_from_Suc:
  "lift_index (shift_from d j) = shift_from (Suc d) j"
  unfolding shift_from_def by (rule ext) (rename_tac i; case_tac i; simp)

lemma shift_from_zero: "shift_from 0 j = (+) j"
  by (simp add: shift_from_def fun_eq_iff)

lemma embed_weakens:
  "scoped e d \<Longrightarrow> rename_model (shift_from d j) (embed e r d) = embed e r (j+d)"
  by (induction e arbitrary: d)
     (auto simp: shift_from_Suc shift_from_def intro: otval_scoped oval_scoped scoped_mono)

definition insert_model where
  "insert_model d v i =
    (if i < d then Bound i else if i = d then rename_model ((+) d) v else Bound (i-1))"

lemma rename_model_zero [simp]: "rename_model ((+) 0) v = v"
proof -
  have "(+) (0::nat) = id" by (simp add: fun_eq_iff)
  then show ?thesis by (simp add: rename_model_id)
qed

lemma insert_model_zero [simp]: "insert_model 0 v = model_arg v"
  unfolding insert_model_def by (rule ext) (rename_tac i; case_tac i; simp)

lemma insert_model_lift:
  "lift_subst (insert_model d v) = insert_model (Suc d) v"
proof -
  have r: "Suc \<circ> (+) d = (+) (Suc d)" by (rule ext) simp
  show ?thesis
    by (rule ext) (rename_tac i; case_tac i; auto simp: insert_model_def rename_model_comp r)
qed

lemma embed_otval_independent:
  "otval w \<Longrightarrow> embed w r d = embed w r' d'"
  by (induction rule: otval.induct) simp_all

lemma embed_oval_independent:
  "oval v \<Longrightarrow> embed v r d = embed v r' d'"
  by (induction rule: oval.induct) (simp_all add: embed_otval_independent)

lemma embed_boxed_independent:
  "scoped (EBoxedInj b t v) k \<Longrightarrow> embed (EBoxedInj b t v) r d = embed (EBoxedInj b t v) r' d'"
  by (simp add: embed_otval_independent embed_oval_independent)

lemma embed_insert_boxed:
  assumes "scoped (EBoxedInj b t v) k"
  shows "subst_model (insert_model d w) (embed (EBoxedInj b t v) r d) = embed (EBoxedInj b t v) r d"
proof (rule scoped_subst_identity[where d=d])
  show "model_scoped (embed (EBoxedInj b t v) r d) d"
    by (rule embed_closed) (use assms in auto)
  show "\<forall>i<d. insert_model d w i = Bound i" by (simp add: insert_model_def)
qed

lemma embed_replacement:
  assumes "scoped e (Suc d)" "scoped a 0"
  shows "embed (open_rec d a e) r d = subst_model (insert_model d (embed a r 0)) (embed e r (Suc d))"
  using assms
proof (induction e arbitrary: d)
  case (EBVar i)
  have shift: "rename_model ((+) d) (embed a r 0) = embed a r d"
    using embed_weakens[OF EBVar.prems(2),of d r] by (simp add: shift_from_zero)
  with EBVar show ?case by (auto simp: insert_model_def)
next
  case (EBoxedInj b t v)
  have q: "embed (EBoxedInj b t v) r (Suc d) = embed (EBoxedInj b t v) r d"
    by (rule embed_boxed_independent[OF EBoxedInj.prems(1)])
  have "subst_model (insert_model d (embed a r 0)) (embed (EBoxedInj b t v) r d) =
    embed (EBoxedInj b t v) r d" by (rule embed_insert_boxed[OF EBoxedInj.prems(1)])
  then show ?case by (simp only: open_rec.simps q)
qed (auto simp: insert_model_lift insert_model_def)

lemma embed_open:
  "scoped e (Suc 0) \<Longrightarrow> scoped a 0 \<Longrightarrow>
    embed (open_term a e) r 0 = model_open (embed a r 0) (embed e r (Suc 0))"
  by (simp add: embed_replacement model_open_def)

definition pack_names where
  "pack_names r x y = (if y = x then 0 else Suc (r y))"

lemma embed_fresh_open:
  "x \<notin> free_names e \<Longrightarrow> scoped e (Suc d) \<Longrightarrow>
   embed (open_rec d (EFVar x) e) (pack_names r x) d = embed e r (Suc d)"
proof (induction e arbitrary: d)
  case (EBoxedInj b t v)
  then show ?case
    by (simp only: open_rec.simps embed_boxed_independent[of b t v "Suc d" "pack_names r x" d r "Suc d"])
qed (auto simp: pack_names_def)

lemma embed_substitute:
  "scoped e d \<Longrightarrow> scoped v 0 \<Longrightarrow>
    embed (substitute x v e) r d =
    subst_model (insert_model d (embed v r 0)) (embed e (pack_names r x) d)"
proof (induction e arbitrary: d)
  case (EFVar y)
  have shift: "rename_model ((+) d) (embed v r 0) = embed v r d"
    using embed_weakens[OF EFVar.prems(2),of d r] by (simp add: shift_from_zero)
  then show ?case by (auto simp: pack_names_def insert_model_def)
next
  case (EBoxedInj b t a)
  then show ?case
    by (simp only: substitute.simps embed_insert_boxed embed_boxed_independent[of b t a d r d "pack_names r x" d])
qed (auto simp: insert_model_lift insert_model_def)

type_synonym model_globals = "string \<Rightarrow> (bool \<times> mterm) option"

inductive model_step :: "model_globals \<Rightarrow> mterm \<Rightarrow> mterm \<Rightarrow> bool" for g where
  Var: "model_step g (Bound i) (Bound i)"
| GlobalRefl: "model_step g (Global X) (Global X)"
| UnderBind: "model_step g a b \<Longrightarrow> model_step g (Bind a) (Bind b)"
| UnderNode: "list_all2 (model_step g) xs ys \<Longrightarrow> model_step g (Node c xs) (Node c ys)"
| Fun: "g X = Some (False,t) \<Longrightarrow> model_step g (Global X) t"
| OADT: "g X = Some (True,t) \<Longrightarrow> model_step g a a' \<Longrightarrow>
    model_step g (Node MApp [Global X,a]) (model_open a' t)"
| Beta: "model_step g x x' \<Longrightarrow> model_step g a a' \<Longrightarrow>
    model_step g (Node MApp [Node (MAbs l) [t,Bind x],a]) (model_open a' x')"
| Let: "model_step g x x' \<Longrightarrow> model_step g a a' \<Longrightarrow>
    model_step g (Node MLet [a,Bind x]) (model_open a' x')"
| If: "model_step g a a' \<Longrightarrow> model_step g b b' \<Longrightarrow>
    model_step g (Node MIf [Node (MLit q) [],a,b]) (if q then a' else b')"
| Proj: "model_step g a a' \<Longrightarrow> model_step g b b' \<Longrightarrow>
    model_step g (Node (MProj q) [Node MPair [a,b]]) (if q then a' else b')"
| Case: "model_step g a a' \<Longrightarrow> model_step g b b' \<Longrightarrow> model_step g x x' \<Longrightarrow>
    model_step g (Node (MCase k) [Node (MInj k q) [t,x],Bind a,Bind b]) (model_open x' (if q then a' else b'))"
| Unfold: "model_step g a a' \<Longrightarrow>
    model_step g (Node (MUnfold X) [Node (MFold Y) [a]]) a'"
| Sec: "model_step g (Node MSec [Node (MLit b) []]) (Node (MSecret b) [])"
| Mux: "model_step g a a' \<Longrightarrow> model_step g b b' \<Longrightarrow>
    model_step g (Node MMux [Node (MSecret q) [],a,b]) (if q then a' else b')"

lemma model_refl: "model_step g a a"
  by (induction a) (auto intro: model_step.Var model_step.GlobalRefl model_step.UnderBind
                                  model_step.UnderNode simp: list_all2_same)

definition model_globals_closed where
  "model_globals_closed g \<longleftrightarrow> (\<forall>X k a. g X = Some (k,a) \<longrightarrow> model_scoped a (if k then 1 else 0))"

lemma lookup_model_global_scope:
  "model_globals_closed g \<Longrightarrow> g X = Some (k,t) \<Longrightarrow> model_scoped t (if k then 1 else 0)"
  by (simp add: model_globals_closed_def)

lemma model_step_renaming:
  assumes "model_step g a b" and "model_globals_closed g"
  shows "model_step g (rename_model r a) (rename_model r b)"
  using assms
proof -
  have rename_as_subst: "\<And>r a. rename_model r a = subst_model (Bound \<circ> r) a"
  proof -
    fix r a
    show "rename_model r a = subst_model (Bound \<circ> r) a"
    proof (induction a arbitrary: r)
      case Bind
      have "Bound \<circ> lift_index r = lift_subst (Bound \<circ> r)"
        by (rule ext) (rename_tac k; case_tac k; simp)
      with Bind show ?case by (simp add: o_def)
    qed (auto intro!: map_idI)
  qed
  have lift: "\<And>r. Bound \<circ> lift_index r = lift_subst (Bound \<circ> r)"
    by (rule ext) (rename_tac k; case_tac k; simp)
  have open_r: "\<And>r a b. rename_model r (model_open a b) =
      model_open (rename_model r a) (rename_model (lift_index r) b)"
    by (simp add: rename_as_subst subst_model_open lift)
  from assms show ?thesis
  proof (induction arbitrary: r rule: model_step.induct)
    case (Fun X t)
    have st: "model_scoped t 0" using lookup_model_global_scope[OF Fun.prems Fun.hyps] by simp
    have "rename_model r t = t" by (rule scoped_rename_identity[OF st]) simp
    then show ?case using model_step.Fun[where g=g and X=X, OF Fun.hyps] by simp
  next
    case (OADT X t a a')
    have st: "model_scoped t 1" using lookup_model_global_scope[OF OADT.prems OADT.hyps(1)] by simp
    have "rename_model (lift_index r) t = t" by (rule scoped_rename_identity[OF st]) (simp add: less_Suc_eq)
    then show ?case using model_step.OADT[where g=g and X=X,OF OADT.hyps(1) OADT.IH[OF OADT.prems]]
      by (simp add: open_r)
  next
    case (If a a' b b' q)
    from model_step.If[where q=q,OF If.IH(1)[OF If.prems,of "r"] If.IH(2)[OF If.prems,of "r"]] show ?case by (cases q) (simp_all add: )
  next
    case (Proj a a' b b' q)
    from model_step.Proj[where q=q,OF Proj.IH(1)[OF Proj.prems,of "r"] Proj.IH(2)[OF Proj.prems,of "r"]] show ?case by (cases q) (simp_all add: )
  next
    case (Case a a' b b' x x' k q t)
    from model_step.Case[where q=q,OF Case.IH(1)[OF Case.prems,of "lift_index r"] Case.IH(2)[OF Case.prems,of "lift_index r"] Case.IH(3)[OF Case.prems,of "r"]] show ?case by (cases q) (simp_all add: open_r)
  next
    case (Mux a a' b b' q)
    from model_step.Mux[where q=q,OF Mux.IH(1)[OF Mux.prems,of "r"] Mux.IH(2)[OF Mux.prems,of "r"]] show ?case by (cases q) (simp_all add: )
  next
    case (UnderNode xs ys c)
    have rel: "list_all2 (\<lambda>a b. model_step g (rename_model r a) (rename_model r b)) xs ys"
      by (rule list_all2_mono[OF UnderNode.IH]) (use UnderNode.prems in blast)
    then show ?case by (simp add: list_all2_map1 list_all2_map2 model_step.UnderNode)
  qed (auto simp: open_r intro: model_step.intros)

qed

lemma model_step_lift:
  "(\<forall>n. model_step g (r n) (s n)) \<Longrightarrow> model_globals_closed g \<Longrightarrow>
    \<forall>i. model_step g (lift_subst r i) (lift_subst s i)"
  by (intro allI; rename_tac i; case_tac i)
     (auto intro: model_step.Var model_step_renaming)

lemma model_step_substitution:
  assumes "model_step g a b" and "model_globals_closed g"
    and "\<forall>i. model_step g (r i) (s i)"
  shows "model_step g (subst_model r a) (subst_model s b)"
  using assms
proof (induction arbitrary: r s rule: model_step.induct)
  case (Fun X t)
  have st: "model_scoped t 0" using lookup_model_global_scope[OF Fun.prems(1) Fun.hyps] by simp
  have "subst_model s t = t" by (rule scoped_subst_identity[OF st]) simp
  then show ?case using model_step.Fun[where g=g and X=X, OF Fun.hyps] by simp
next
  case (OADT X t a a')
  have st: "model_scoped t 1" using lookup_model_global_scope[OF OADT.prems(1) OADT.hyps(1)] by simp
  have "subst_model (lift_subst s) t = t" by (rule scoped_subst_identity[OF st]) (simp add: less_Suc_eq)
  then show ?case using model_step.OADT[where g=g and X=X,OF OADT.hyps(1) OADT.IH[OF OADT.prems]]
    by (simp add: subst_model_open)
next
  case (If a a' b b' q)
  from model_step.If[where q=q,OF If.IH(1)[OF If.prems(1) If.prems(2)] If.IH(2)[OF If.prems(1) If.prems(2)]] show ?case by (cases q) (simp_all add: subst_model_open)
next
  case (Proj a a' b b' q)
  from model_step.Proj[where q=q,OF Proj.IH(1)[OF Proj.prems(1) Proj.prems(2)] Proj.IH(2)[OF Proj.prems(1) Proj.prems(2)]] show ?case by (cases q) (simp_all add: subst_model_open)
next
  case (Case a a' b b' x x' k q t)
  from model_step.Case[where q=q,OF Case.IH(1)[OF Case.prems(1) model_step_lift[OF Case.prems(2,1)]] Case.IH(2)[OF Case.prems(1) model_step_lift[OF Case.prems(2,1)]] Case.IH(3)[OF Case.prems(1) Case.prems(2)]] show ?case by (cases q) (simp_all add: subst_model_open)
next
  case (Mux a a' b b' q)
  from model_step.Mux[where q=q,OF Mux.IH(1)[OF Mux.prems(1) Mux.prems(2)] Mux.IH(2)[OF Mux.prems(1) Mux.prems(2)]] show ?case by (cases q) (simp_all add: subst_model_open)
next
  case (UnderNode xs ys c)
  have rel: "list_all2 (\<lambda>a b. model_step g (subst_model r a) (subst_model s b)) xs ys"
    by (rule list_all2_mono[OF UnderNode.IH]) (use UnderNode.prems in blast)
  then show ?case by (simp add: list_all2_map1 list_all2_map2 model_step.UnderNode)
next
  case UnderBind
  from model_step.UnderBind[OF UnderBind.IH[OF UnderBind.prems(1) model_step_lift[OF UnderBind.prems(2,1)]]]
  show ?case by simp
next
  case Beta
  from model_step.Beta[OF Beta.IH(1)[OF Beta.prems(1) model_step_lift[OF Beta.prems(2,1)]]
    Beta.IH(2)[OF Beta.prems]]
  show ?case by (simp add: subst_model_open)
next
  case Let
  from model_step.Let[OF Let.IH(1)[OF Let.prems(1) model_step_lift[OF Let.prems(2,1)]]
    Let.IH(2)[OF Let.prems]]
  show ?case by (simp add: subst_model_open)
qed (auto simp: subst_model_open intro: model_step.intros model_step_lift)


lemma model_step_open:
  assumes a: "model_step g a a'" and b: "model_step g b b'" and g: "model_globals_closed g"
  shows "model_step g (model_open a b) (model_open a' b')"
  unfolding model_open_def
proof (rule model_step_substitution[OF b g])
  show "\<forall>i. model_step g (model_arg a i) (model_arg a' i)"
  proof
    fix i
    show "model_step g (model_arg a i) (model_arg a' i)"
      by (cases i) (simp_all add: a model_step.Var)
  qed
qed

lemma model_steps_subst:
  "rtranclp (model_step g) a b \<Longrightarrow> model_globals_closed g \<Longrightarrow>
    rtranclp (model_step g) (subst_model r a) (subst_model r b)"
  by (induction rule: rtranclp_induct)
     (auto intro: rtranclp.rtrancl_into_rtrancl model_step_substitution model_refl)

inductive_cases step_binding: "model_step g (Bind a) b"

lemma binding_steps:
  "rtranclp (model_step g) (Bind a) b \<Longrightarrow> \<exists>x. b = Bind x \<and> rtranclp (model_step g) a x"
  by (induction rule: rtranclp_induct) (auto elim!: step_binding intro: rtranclp.rtrancl_into_rtrancl)

lemma model_binder_steps:
  "rtranclp (model_step g) a b \<Longrightarrow> rtranclp (model_step g) (Bind a) (Bind b)"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl model_step.UnderBind)

lemma model_node_arg_steps:
  assumes "rtranclp (model_step g) a b"
  shows "rtranclp (model_step g) (Node c (xs @ a # ys)) (Node c (xs @ b # ys))"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step y z)
  have step_node: "model_step g (Node c (xs @ y # ys)) (Node c (xs @ z # ys))"
    by (rule model_step.UnderNode, rule list_all2_appendI)
      (simp_all add: list_all2_same model_refl step.hyps(2))
  show ?case by (rule rtranclp.rtrancl_into_rtrancl[OF step.IH step_node])
qed


lemma model_node_steps:
  "list_all2 (rtranclp (model_step g)) xs ys \<Longrightarrow>
    rtranclp (model_step g) (Node c (zs @ xs)) (Node c (zs @ ys))"
proof (induction arbitrary: zs rule: list_all2_induct)
  case (Cons a xs b ys)
  from model_node_arg_steps[OF Cons.hyps(1),of c zs xs] have
    "rtranclp (model_step g) (Node c (zs @ a # xs)) (Node c (zs @ b # xs))" .
  moreover from Cons.IH[of "zs @ [b]"] have
    "rtranclp (model_step g) (Node c (zs @ b # xs)) (Node c (zs @ b # ys))" by simp
  ultimately show ?case by (rule rtranclp_trans)
qed simp

fun model_body where
  "model_body (Bind a) = a"
| "model_body t = t"

fun model_children where
  "model_children (Node c ts) = ts"
| "model_children t = []"

fun contract_app where
  "contract_app g [Global X,a] ys =
    (case g X of Some (True,t) \<Rightarrow> model_open (ys!1) t | _ \<Rightarrow> Node MApp ys)"
| "contract_app g [Node (MAbs l) [t,Bind b],a] ys =
    model_open (ys!1) (model_body (model_children (ys!0)!1))"
| "contract_app g xs ys = Node MApp ys"

fun contract_let where
  "contract_let [a,Bind b] ys = model_open (ys!0) (model_body (ys!1))"
| "contract_let xs ys = Node MLet ys"

fun contract_if where
  "contract_if [Node (MLit q) [],a,b] ys = (if q then ys!1 else ys!2)"
| "contract_if xs ys = Node MIf ys"

fun contract_proj where
  "contract_proj q [Node MPair [a,b]] ys =
    (if q then model_children (ys!0)!0 else model_children (ys!0)!1)"
| "contract_proj q xs ys = Node (MProj q) ys"

fun contract_case where
  "contract_case k [Node (MInj l q) [t,x],Bind a,Bind b] ys =
    (if k = l then model_open (model_children (ys!0)!1) (model_body (if q then ys!1 else ys!2))
     else Node (MCase k) ys)"
| "contract_case k xs ys = Node (MCase k) ys"

fun contract_unfold where
  "contract_unfold X [Node (MFold Y) [a]] ys = model_children (ys!0)!0"
| "contract_unfold X xs ys = Node (MUnfold X) ys"

fun contract_sec where
  "contract_sec [Node (MLit b) []] ys = Node (MSecret b) []"
| "contract_sec xs ys = Node MSec ys"

fun contract_mux where
  "contract_mux [Node (MSecret q) [],a,b] ys = (if q then ys!1 else ys!2)"
| "contract_mux xs ys = Node MMux ys"

fun contract where
  "contract g MApp xs ys = contract_app g xs ys"
| "contract g MLet xs ys = contract_let xs ys"
| "contract g MIf xs ys = contract_if xs ys"
| "contract g (MProj q) xs ys = contract_proj q xs ys"
| "contract g (MCase k) xs ys = contract_case k xs ys"
| "contract g (MUnfold X) xs ys = contract_unfold X xs ys"
| "contract g MSec xs ys = contract_sec xs ys"
| "contract g MMux xs ys = contract_mux xs ys"
| "contract g c xs ys = Node c ys"

primrec develop where
  "develop g (Bound i) = Bound i"
| "develop g (Global X) = (case g X of Some (False,t) \<Rightarrow> t | _ \<Rightarrow> Global X)"
| "develop g (Bind a) = Bind (develop g a)"
| "develop g (Node c ts) = contract g c ts (map (develop g) ts)"

lemma develop_abs [simp]:
  "develop g (Node (MAbs l) [t,Bind a]) = Node (MAbs l) [develop g t, Bind (develop g a)]"
  by simp
lemma develop_pair [simp]:
  "develop g (Node MPair [a,b]) = Node MPair [develop g a,develop g b]"
  by simp
lemma develop_inj [simp]:
  "develop g (Node (MInj l q) [t,x]) = Node (MInj l q) [develop g t,develop g x]"
  by simp
lemma develop_fold [simp]:
  "develop g (Node (MFold X) [a]) = Node (MFold X) [develop g a]"
  by simp

inductive_cases step_global: "model_step g (Global X) a"
inductive_cases step_passive:
  "model_step g (Node (MAbs l) [t,Bind a]) b"
  "model_step g (Node (MLit l) []) b"
  "model_step g (Node MPair [a,b]) c"
  "model_step g (Node (MInj k l) [t,a]) b"
  "model_step g (Node (MFold X) [a]) b"
  "model_step g (Node (MSecret l) []) b"

lemma contract_congruent:
  assumes xs: "list_all2 (model_step g) xs ys"
    and ys: "list_all2 (model_step g) ys (map (develop g) xs)"
  shows "model_step g (Node c ys) (contract g c xs (map (develop g) xs))"
proof (cases c)
  case MApp
  then show ?thesis using xs ys
  proof (cases "(g,xs,map (develop g) xs)" rule: contract_app.cases)
    case (1 g X a targets)
    show ?thesis
    proof (cases "\<exists>t. g X = Some (True,t)")
      case True
      then obtain t where "g X = Some (True,t)" by blast
      with 1 MApp xs ys show ?thesis
        by (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_global intro: model_step.OADT)
    next
      case False
      with 1 MApp ys show ?thesis
        by (auto intro: model_step.UnderNode split: option.splits prod.splits bool.splits)
    qed
  next
    case 2
    with MApp xs ys show ?thesis
      by (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(1) step_binding intro: model_step.Beta)
  qed (auto intro: model_step.UnderNode)
next
  case MLet
  then show ?thesis using xs ys
    by (cases "(xs,map (develop g) xs)" rule: contract_let.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_binding
         intro: model_step.Let model_step.UnderNode)
next
  case MIf
  then show ?thesis using xs ys
    by (cases "(xs,map (develop g) xs)" rule: contract_if.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(2)
         intro: model_step.If[where q=True,simplified] model_step.If[where q=False,simplified] model_step.UnderNode)
next
  case (MProj q)
  then show ?thesis using xs ys
    by (cases "(q,xs,map (develop g) xs)" rule: contract_proj.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(3)
         intro: model_step.Proj[where q=True,simplified] model_step.Proj[where q=False,simplified] model_step.UnderNode)
next
  case (MCase k)
  then show ?thesis using xs ys
    by (cases "(k,xs,map (develop g) xs)" rule: contract_case.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(4) step_binding
         intro: model_step.Case[where q=True,simplified] model_step.Case[where q=False,simplified] model_step.UnderNode model_step.UnderBind)
next
  case (MUnfold X)
  then show ?thesis using xs ys
    by (cases "(X,xs,map (develop g) xs)" rule: contract_unfold.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(5)
         intro: model_step.Unfold model_step.UnderNode)
next
  case MSec
  then show ?thesis using xs ys
    by (cases "(xs,map (develop g) xs)" rule: contract_sec.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(2)
         intro: model_step.Sec model_step.UnderNode)
next
  case MMux
  then show ?thesis using xs ys
    by (cases "(xs,map (develop g) xs)" rule: contract_mux.cases)
      (auto simp: list_all2_Cons1 list_all2_Cons2 elim!: step_passive(6)
         intro: model_step.Mux[where q=True,simplified] model_step.Mux[where q=False,simplified] model_step.UnderNode)
qed (use ys in \<open>auto intro: model_step.UnderNode\<close>)

lemma development:
  "model_step g a b \<Longrightarrow> model_globals_closed g \<Longrightarrow> model_step g b (develop g a)"
proof (induction rule: model_step.induct)
  case (UnderNode xs ys c)
  have d: "list_all2 (\<lambda>a b. model_step g b (develop g a)) xs ys"
    by (rule list_all2_mono[OF UnderNode.IH]) (use UnderNode.prems in blast)
  have s: "list_all2 (model_step g) xs ys"
    by (rule list_all2_mono[OF UnderNode.IH]) simp
  from d have "list_all2 (\<lambda>b a. model_step g b (develop g a)) ys xs"
    by (induction rule: list_all2_induct) auto
  then have t: "list_all2 (model_step g) ys (map (develop g) xs)"
    by (simp add: list_all2_map2)
  from contract_congruent[OF s t,where c=c] show ?case by simp
next
  case (OADT X t a a')
  have "model_step g (model_open a' t) (model_open (develop g a) t)"
    by (rule model_step_open[OF OADT.IH[OF OADT.prems] model_refl OADT.prems])
  with OADT.hyps show ?case by simp
next
  case Beta
  then show ?case by (auto intro!: model_step_open)
next
  case Let
  then show ?case by (auto intro!: model_step_open)
next
  case (Case a a' b b' x x' k q t)
  then show ?case by (cases q) (simp_all add: model_step_open)
next
  case (If a a' b b' q)
  then show ?case by (cases q) simp_all
next
  case (Proj a a' b b' q)
  then show ?case by (cases q) simp_all
next
  case (Mux a a' b b' q)
  then show ?case by (cases q) simp_all
qed (auto intro: model_step.Var model_step.GlobalRefl model_step.UnderBind model_step.Fun model_refl
    split: option.splits prod.splits bool.splits)

lemma diamond_model:
  "model_globals_closed g \<Longrightarrow> model_step g a b \<Longrightarrow> model_step g a c \<Longrightarrow>
    \<exists>d. model_step g b d \<and> model_step g c d"
  by (blast intro: development)

lemma strip_model:
  assumes "rtranclp (model_step g) a c" "model_step g a b" "model_globals_closed g"
  shows "\<exists>d. rtranclp (model_step g) b d \<and> model_step g c d"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step y z)
  from step.IH[OF step.prems] obtain d where b: "rtranclp (model_step g) b d" and y: "model_step g y d" by blast
  from diamond_model[OF step.prems(2) y step.hyps(2)]
  obtain q where d: "model_step g d q" and z: "model_step g z q" by blast
  from rtranclp.rtrancl_into_rtrancl[OF b d] z show ?case by blast
qed

lemma confluence_model:
  assumes "rtranclp (model_step g) a b" "rtranclp (model_step g) a c" "model_globals_closed g"
  shows "\<exists>d. rtranclp (model_step g) b d \<and> rtranclp (model_step g) c d"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step y z)
  from step.IH[OF step.prems] obtain d where y: "rtranclp (model_step g) y d" and c: "rtranclp (model_step g) c d" by blast
  from strip_model[OF y step.hyps(2) step.prems(2)]
  obtain q where z: "rtranclp (model_step g) z q" and d: "model_step g d q" by blast
  from z rtranclp.rtrancl_into_rtrancl[OF c d] show ?case by blast
qed

definition model_env :: "gctx \<Rightarrow> model_globals" where
  "model_env g X =
    (case fmlookup g X of
       Some (DFun p a) \<Rightarrow> Some (False,embed a (\<lambda>_. 0) 0)
     | Some (DOADT t b) \<Rightarrow> Some (True,embed b (\<lambda>_. 0) (Suc 0))
     | _ \<Rightarrow> None)"

lemma oadt_global_kinding:
  assumes g: "gctx_typing g" and X: "fmlookup g X = Some (DOADT t e)"
  shows "\<exists>L. \<forall>x. x \<notin> set L \<longrightarrow>
      kinding g (fmupd x (False,t) fmempty) (open_term (EFVar x) e) KObliv"
proof -
  have "gdef_typing g (DOADT t e)" using g X unfolding gctx_typing_def by blast
  then show ?thesis by (cases rule: gdef_typing.cases) auto
qed

lemma oadt_global_free_names:
  assumes "gctx_typing g" "fmlookup g X = Some (DOADT t e)"
  shows "free_names e = {}"
proof -
  from oadt_global_kinding[OF assms] obtain L where
    k: "\<forall>x. x \<notin> set L \<longrightarrow> kinding g (fmupd x (False,t) fmempty) (open_term (EFVar x) e) KObliv"
    by blast
  have "\<forall>x. x \<notin> set L \<longrightarrow> free_names (open_term (EFVar x) e) \<subseteq> insert x {}"
    using k original_names(2) by force
  from cofinite_names[OF this] show ?thesis by simp
qed

lemma fun_global_free_names:
  assumes g: "gctx_typing g" and X: "fmlookup g X = Some (DFun (l,t) e)"
  shows "free_names e = {}"
  using original_names(1)[OF typed_global_function[OF g X]] by simp

lemma model_env_closed:
  assumes g: "gctx_typing g"
  shows "model_globals_closed (model_env g)"
  unfolding model_globals_closed_def
proof (intro allI impI)
  fix X k a assume m: "model_env g X = Some (k,a)"
  from m consider (Fun) l t e where "fmlookup g X = Some (DFun (l,t) e)" "\<not>k" "a = embed e (\<lambda>_. 0) 0"
    | (OADT) t b where "fmlookup g X = Some (DOADT t b)" "k" "a = embed b (\<lambda>_. 0) (Suc 0)"
    by (auto simp: model_env_def split: option.splits gdef.splits prod.splits)
  then show "model_scoped a (if k then 1 else 0)"
  proof cases
    case (Fun l t e)
    have "scoped e 0" by (rule scoped_subject(1)[OF typed_global_function[OF g Fun(1)]])
    from embed_closed[OF this fun_global_free_names[OF g Fun(1)],of "\<lambda>_. 0"] Fun
    show ?thesis by simp
  next
    case (OADT t b)
    have "scoped b (Suc 0)" using scope_global_oadt[OF g OADT(1)] by simp
    from embed_closed[OF this oadt_global_free_names[OF g OADT(1)],of "\<lambda>_. 0"] OADT
    show ?thesis by simp
  qed
qed

definition model_equiv where
  "model_equiv g a b \<longleftrightarrow>
    (\<exists>c. rtranclp (model_step g) a c \<and> rtranclp (model_step g) b c)"

lemma model_equiv_intro:
  "rtranclp (model_step g) a b \<Longrightarrow> model_equiv g a b"
  by (auto simp: model_equiv_def)

lemma model_equiv_step:
  "model_step g a b \<Longrightarrow> model_equiv g a b"
  by (simp add: model_equiv_intro r_into_rtranclp)

lemma model_equiv_refl [simp, intro]: "model_equiv g a a"
  by (simp add: model_equiv_intro)

lemma model_equiv_sym:
  "model_equiv g a b \<Longrightarrow> model_equiv g b a"
  by (auto simp: model_equiv_def)

lemma model_equiv_trans:
  assumes "model_equiv g a b" "model_equiv g b c" "model_globals_closed g"
  shows "model_equiv g a c"
  using assms unfolding model_equiv_def by (meson confluence_model rtranclp_trans)

lemma model_equiv_bind:
  "model_equiv g a b \<Longrightarrow> model_equiv g (Bind a) (Bind b)"
  unfolding model_equiv_def by (blast intro: model_binder_steps)

lemma model_equiv_subst:
  "model_equiv g a b \<Longrightarrow> model_globals_closed g \<Longrightarrow>
    model_equiv g (subst_model r a) (subst_model r b)"
  unfolding model_equiv_def by (blast intro: model_steps_subst)

lemma model_equiv_node:
  assumes "list_all2 (model_equiv g) xs ys"
  shows "model_equiv g (Node c xs) (Node c ys)"
proof -
  have "\<exists>zs. list_all2 (rtranclp (model_step g)) xs zs \<and> list_all2 (rtranclp (model_step g)) ys zs"
    using assms by (induction rule: list_all2_induct) (auto simp: model_equiv_def)
  then show ?thesis
    unfolding model_equiv_def using model_node_steps[where zs="[]",simplified] by blast
qed

lemma model_equiv_open:
  assumes a: "model_equiv g a a'" and b: "model_equiv g b b'" and g: "model_globals_closed g"
  shows "model_equiv g (model_open a b) (model_open a' b')"
proof -
  have l: "model_equiv g (model_open a b) (model_open a' b)"
  proof -
    have lift: "\<And>a a'. model_step g a a' \<Longrightarrow> model_step g (model_open a b) (model_open a' b)"
      by (simp add: model_step_open g model_refl)
    have lifts: "\<And>a a'. rtranclp (model_step g) a a' \<Longrightarrow> rtranclp (model_step g) (model_open a b) (model_open a' b)"
    proof -
      fix x y assume "rtranclp (model_step g) x y"
      then show "rtranclp (model_step g) (model_open x b) (model_open y b)"
        by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl lift)
    qed
    from a show ?thesis unfolding model_equiv_def by (blast intro: lifts)
  qed
  moreover have "model_equiv g (model_open a' b) (model_open a' b')"
    using model_equiv_subst[OF b g,of "model_arg a'"] by (simp add: model_open_def)
  ultimately show ?thesis using g by (rule model_equiv_trans)
qed

definition expr_equiv where
  "expr_equiv g a b \<longleftrightarrow> (\<forall>r. model_equiv (model_env g) (embed a r 0) (embed b r 0))"

lemma expr_equiv_refl: "expr_equiv g a a"
  by (simp add: expr_equiv_def)

lemma expr_equiv_sym: "expr_equiv g a b \<Longrightarrow> expr_equiv g b a"
  unfolding expr_equiv_def by (blast intro: model_equiv_sym)

lemma expr_equiv_trans: "expr_equiv g a b \<Longrightarrow> expr_equiv g b c \<Longrightarrow> gctx_typing g \<Longrightarrow> expr_equiv g a c"
  unfolding expr_equiv_def by (blast intro: model_equiv_trans model_env_closed)

lemma expr_equiv_substitute:
  assumes "expr_equiv g a b" "scoped a 0" "scoped b 0" "scoped v 0" "gctx_typing g"
  shows "expr_equiv g (substitute x v a) (substitute x v b)"
  unfolding expr_equiv_def
  using assms by (simp add: expr_equiv_def embed_substitute) (blast intro: model_equiv_subst model_env_closed)

lemma expr_equiv_open:
  assumes "expr_equiv g a b" "scoped a 0" "scoped b 0" "scoped t (Suc 0)" "gctx_typing g"
  shows "expr_equiv g (open_term a t) (open_term b t)"
  unfolding expr_equiv_def
  using assms by (simp add: expr_equiv_def embed_open) (blast intro: model_equiv_open model_env_closed)

lemma expr_equiv_open_cofinite:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow> expr_equiv g (open_term (EFVar x) a) (open_term (EFVar x) b)"
    and sc: "scoped a (Suc 0)" "scoped b (Suc 0)"
  shows "model_equiv (model_env g) (embed a r (Suc 0)) (embed b r (Suc 0))"
proof -
  let ?F = "set L \<union> free_names a \<union> free_names b"
  have fin: "finite ?F" by simp
  from fresh_name[OF fin] obtain x where x: "x \<notin> ?F" by blast
  have "expr_equiv g (open_term (EFVar x) a) (open_term (EFVar x) b)" using co x by simp
  then have "model_equiv (model_env g) (embed (open_term (EFVar x) a) (pack_names r x) 0)
    (embed (open_term (EFVar x) b) (pack_names r x) 0)"
    by (simp add: expr_equiv_def)
  then show ?thesis using sc x by (simp add: embed_fresh_open)
qed

lemma congruent_prod: "expr_equiv g a a' \<Longrightarrow> expr_equiv g b b' \<Longrightarrow> expr_equiv g (EProd a b) (EProd a' b')"
  by (auto simp: expr_equiv_def intro: model_equiv_node)

lemma congruent_inj: "expr_equiv g t t' \<Longrightarrow> expr_equiv g a a' \<Longrightarrow> expr_equiv g (EInj l q t a) (EInj l q t' a')"
  by (auto simp: expr_equiv_def intro: model_equiv_node)

context
  fixes g :: gctx
  assumes global: "gctx_typing g"
begin


abbreviation me where "me \<equiv> model_equiv (model_env g)"
abbreviation em where "em a r \<equiv> embed a r 0"

lemmas me_trans = model_equiv_trans[OF _ _ model_env_closed[OF global]]
lemmas me_open = model_equiv_open[OF _ _ model_env_closed[OF global]]
lemmas ee_trans = expr_equiv_trans[OF _ _ global]

lemma cofinite_pared_scoped:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow> pared g (open_term (EFVar x) a) (open_term (EFVar x) b)"
  shows "scoped a (Suc 0) \<and> scoped b (Suc 0)"
proof -
  obtain x where "x \<notin> set L" using fresh_name[OF finite_set, of L] by blast
  with co have p: "pared g (open_term (EFVar x) a) (open_term (EFVar x) b)" by blast
  from pared_scope[OF p global] show ?thesis by simp
qed

lemma cofinite_parallel_model:
  assumes co: "\<forall>x. x \<notin> set L \<longrightarrow>
      pared g (open_term (EFVar x) a) (open_term (EFVar x) b) \<and>
      expr_equiv g (open_term (EFVar x) a) (open_term (EFVar x) b)"
  shows "me (embed a r (Suc 0)) (embed b r (Suc 0))"
proof -
  have scope: "scoped a (Suc 0) \<and> scoped b (Suc 0)"
    by (rule cofinite_pared_scoped[where L=L]) (use co in blast)
  have eq: "\<forall>x. x \<notin> set L \<longrightarrow> expr_equiv g (open_term (EFVar x) a) (open_term (EFVar x) b)"
    using co by blast
  from scope expr_equiv_open_cofinite[OF eq,where r=r] show ?thesis by simp
qed

lemma root_branch_model:
  "me (Node MIf [Node (MLit q) [],a,b]) (if q then a else b)"
  "me (Node MMux [Node (MSecret q) [],a,b]) (if q then a else b)"
  "me (Node (MProj q) [Node MPair [a,b]]) (if q then a else b)"
  "me (Node (MUnfold X) [Node (MFold Y) [a]]) a"
  "me (Node MSec [Node (MLit q) []]) (Node (MSecret q) [])"
  "me (Node MApp [Node (MAbs l) [t,Bind x],a]) (model_open a x)"
  "me (Node MLet [a,Bind x]) (model_open a x)"
  "me (Node (MCase k) [Node (MInj k q) [t,x],Bind a,Bind b]) (model_open x (if q then a else b))"
  by (auto intro!: model_equiv_step
    intro: model_step.Unfold model_step.Sec model_step.Beta model_step.Let model_refl
      model_step.If[where q=True,simplified] model_step.If[where q=False,simplified]
      model_step.Mux[where q=True,simplified] model_step.Mux[where q=False,simplified]
      model_step.Proj[where q=True,simplified] model_step.Proj[where q=False,simplified]
      model_step.Case[where q=True,simplified] model_step.Case[where q=False,simplified])

lemma embed_fun_global:
  assumes "fmlookup g X = Some (DFun (l,t) e)"
  shows "embed e r 0 = embed e (\<lambda>_. 0) 0"
  by (rule embed_names) (use typed_global_function[OF global assms] scoped_subject(1)
    fun_global_free_names[OF global assms] in blast)+

lemma embed_oadt_global:
  assumes "fmlookup g X = Some (DOADT t e)"
  shows "embed e r (Suc 0) = embed e (\<lambda>_. 0) (Suc 0)"
  by (rule embed_names[OF scope_global_oadt[OF global assms]]) (simp add: oadt_global_free_names[OF global assms])

lemma model_case_open:
  assumes x: "scoped x 0" and a: "scoped a (Suc 0)" and b: "scoped b (Suc 0)"
  shows "model_open (em x r) (if q then embed a r (Suc 0) else embed b r (Suc 0)) =
    em (if q then open_term x a else open_term x b) r"
  using embed_open[OF a x, of r] embed_open[OF b x, of r] by (cases q) simp_all

lemma mux_context_equiv:
  assumes A: "me a a'" and B: "me b b'" and ca: "me (C a) (D a')" and cb: "me (C b) (D b')"
    and C: "\<And>x y. me x y \<Longrightarrow> me (C x) (C y)"
  shows "me (C (Node MMux [Node (MSecret q) [],a,b]))
             (Node MMux [Node (MSecret q) [],D a',D b'])"
proof -
  have "me (C (Node MMux [Node (MSecret q) [],a,b])) (C (if q then a else b))"
    by (rule C[OF root_branch_model(2)])
  moreover have "me (C (if q then a else b)) (if q then D a' else D b')" using ca cb by simp
  moreover have "me (if q then D a' else D b') (Node MMux [Node (MSecret q) [],D a',D b'])"
    by (rule model_equiv_sym[OF root_branch_model(2)])
  ultimately show ?thesis by (meson me_trans)
qed

lemma pared_model:
  "pared g' e u \<Longrightarrow> g'=g \<Longrightarrow> expr_equiv g e u"
proof (induction rule: pared.induct)
  case (RApp g' f f' L b b' t l)
  show ?case unfolding expr_equiv_def
  proof
    fix r
    have l: "me (em (EApp (EAbs l t b) f) r) (model_open (em f r) (embed b r (Suc 0)))"
      using root_branch_model(6) by simp
    have cod: "me (embed b r (Suc 0)) (embed b' r (Suc 0))"
      by (rule cofinite_parallel_model[where L=L]) (use RApp in blast)
    have a: "me (em f r) (em f' r)" using RApp by (simp add: expr_equiv_def)
    have subs: "\<forall>x. x \<notin> set L \<longrightarrow> pared g (open_term (EFVar x) b) (open_term (EFVar x) b')"
      using RApp by blast
    have sb: "scoped b' (Suc 0)" using cofinite_pared_scoped[OF subs] by simp
    have sa: "scoped f' 0" using RApp pared_scope[OF _ global] by blast
    have mid: "me (model_open (em f r) (embed b r (Suc 0))) (model_open (em f' r) (embed b' r (Suc 0)))"
      by (rule me_open[OF a cod])
    from me_trans[OF l mid] show "me (em (EApp (EAbs l t b) f) r) (em (open_term f' b') r)"
      by (simp add: embed_open[OF sb sa])
  qed
next
  case (RFun g' X T a)
  obtain l t where T: "T=(l,t)" by (cases T)
  have d: "fmlookup g X = Some (DFun (l,t) a)" using RFun T by simp
  have m: "model_step (model_env g) (Global X) (embed a (\<lambda>_. 0) 0)"
    by (rule model_step.Fun[where g="model_env g" and X=X]) (simp add: model_env_def d)
  show ?case unfolding expr_equiv_def
  proof
    fix r
    from model_equiv_step[OF m] show "me (em (EGVar X) r) (em a r)"
      by (simp only: embed.simps embed_fun_global[OF d,of r])
  qed
next
  case (ROADT g' X t b a a')
  have d: "fmlookup g X = Some (DOADT t b)" using ROADT by simp
  have sc: "scoped a' 0" using ROADT pared_scope[OF _ global] by blast
  have sb: "scoped b (Suc 0)" by (rule scope_global_oadt[OF global d])
  show ?case unfolding expr_equiv_def
  proof
    fix r
    have env: "model_env g X = Some (True,embed b r (Suc 0))"
      by (simp add: model_env_def d embed_oadt_global[OF d,of r])
    from model_step.OADT[where g="model_env g" and X=X,OF env model_refl,of "em a r"] have
      l: "me (em (EApp (EGVar X) a) r) (model_open (em a r) (embed b r (Suc 0)))"
      by (simp add: model_equiv_step)
    have aa: "me (em a r) (em a' r)" using ROADT by (simp add: expr_equiv_def)
    from me_trans[OF l me_open[OF aa model_equiv_refl]] show "me (em (EApp (EGVar X) a) r) (em (open_term a' b) r)"
      by (simp add: embed_open[OF sb sc])
  qed
next
  case (RLet g' a a' L b b')
  show ?case unfolding expr_equiv_def
  proof
    fix r
    have l: "me (em (ELet a b) r) (model_open (em a r) (embed b r (Suc 0)))" using root_branch_model(7) by simp
    have cod: "me (embed b r (Suc 0)) (embed b' r (Suc 0))"
      by (rule cofinite_parallel_model[where L=L]) (use RLet in blast)
    have ca: "me (em a r) (em a' r)" using RLet by (simp add: expr_equiv_def)
    have sb: "scoped b' (Suc 0)" using RLet cofinite_pared_scoped[where L=L and a=b and b=b'] by blast
    have sa: "scoped a' 0" using RLet pared_scope[OF _ global] by blast
    from me_trans[OF l me_open[OF ca cod]]
    show "me (em (ELet a b) r) (em (open_term a' b') r)" by (simp add: embed_open[OF sb sa])
  qed
next
  case RProj
  then show ?case by (auto simp: expr_equiv_def intro: me_trans[OF root_branch_model(3)] split: if_splits)
next
  case RFold
  then show ?case by (auto simp: expr_equiv_def intro: me_trans[OF root_branch_model(4)])
next
  case RIf
  then show ?case by (auto simp: expr_equiv_def intro: me_trans[OF root_branch_model(1)] split: if_splits)
next
  case (RCase g' a a' L1 x x' L2 y y' t q)
  show ?case unfolding expr_equiv_def
  proof
    fix r
    have a: "me (em a r) (em a' r)" using RCase by (simp add: expr_equiv_def)
    have x: "me (embed x r (Suc 0)) (embed x' r (Suc 0))"
      by (rule cofinite_parallel_model[where L=L1]) (use RCase in blast)
    have y: "me (embed y r (Suc 0)) (embed y' r (Suc 0))"
      by (rule cofinite_parallel_model[where L=L2]) (use RCase in blast)
    have sa: "scoped a' 0" using RCase pared_scope[OF _ global] by blast
    have sx: "scoped x' (Suc 0)" and sy: "scoped y' (Suc 0)"
      using RCase cofinite_pared_scoped[where L=L1 and a=x and b=x'] cofinite_pared_scoped[where L=L2 and a=y and b=y']
      by blast+
    have l: "me (em (ECase False (EInj False q t a) x y) r) (model_open (em a r) (if q then embed x r (Suc 0) else embed y r (Suc 0)))"
      using root_branch_model(8) by simp
    have mid: "me (if q then embed x r (Suc 0) else embed y r (Suc 0)) (if q then embed x' r (Suc 0) else embed y' r (Suc 0))" using x y by simp
    from me_trans[OF l me_open[OF a mid]] show
      "me (em (ECase False (EInj False q t a) x y) r) (em (if q then open_term a' x' else open_term a' y') r)"
      using model_case_open[OF sa sx sy, where q=q and r=r] by simp
  qed
next
  case RMux
  then show ?case by (auto simp: expr_equiv_def intro: me_trans[OF root_branch_model(2)] split: if_splits)
next
  case ROIf
  then show ?case by (auto simp: expr_equiv_def intro: me_trans[OF root_branch_model(2)] split: if_splits)
next
  case RSec
  then show ?case by (auto simp: expr_equiv_def intro: root_branch_model(5))
next
  case (ROCase v v1 w1 v2 w2 L1 g' e1 e1' L2 e2 e2' b)
  show ?case unfolding expr_equiv_def
  proof
    fix r
    have sa: "scoped v 0" using ROCase.hyps oval_scoped by blast
    have e1: "me (embed e1 r (Suc 0)) (embed e1' r (Suc 0))"
      by (rule cofinite_parallel_model[where L=L1]) (use ROCase in blast)
    have e2: "me (embed e2 r (Suc 0)) (embed e2' r (Suc 0))"
      by (rule cofinite_parallel_model[where L=L2]) (use ROCase in blast)
    have s1: "scoped e1' (Suc 0)" and s2: "scoped e2' (Suc 0)"
      using ROCase cofinite_pared_scoped[where L=L1 and a=e1 and b=e1'] cofinite_pared_scoped[where L=L2 and a=e2 and b=e2']
      by blast+
    let ?l = "em (ECase True (EBoxedInj b (ESum True w1 w2) v) e1 e2) r"
    let ?u = "em (EIte True (EBoxedLit b) (if b then open_term v e1' else open_term v1 e1')
                        (if b then open_term v2 e2' else open_term v e2')) r"
    have left: "me ?l (model_open (em v r) (if b then embed e1 r (Suc 0) else embed e2 r (Suc 0)))"
      using root_branch_model(8) by simp
    have mid: "me (if b then embed e1 r (Suc 0) else embed e2 r (Suc 0)) (if b then embed e1' r (Suc 0) else embed e2' r (Suc 0))"
      using e1 e2 by simp
    let ?x = "em (if b then open_term v e1' else open_term v1 e1') r"
    let ?y = "em (if b then open_term v2 e2' else open_term v e2') r"
    have rt: "me (Node MMux [Node (MSecret b) [],?x,?y]) (if b then ?x else ?y)"
      by (rule root_branch_model(2))
    have right: "me ?u (model_open (em v r) (if b then embed e1' r (Suc 0) else embed e2' r (Suc 0)))"
      using rt embed_open[OF s1 sa,of r] embed_open[OF s2 sa,of r] by (cases b) simp_all
    from me_trans[OF left me_trans[OF me_open[OF model_equiv_refl mid] model_equiv_sym[OF right]]]
    show "me ?l ?u" .
  qed
next
  case ROIfApp
  then show ?case
    unfolding expr_equiv_def by (simp; intro allI mux_context_equiv[where C="\<lambda>f. Node MApp [f,_]"];
      auto intro: model_equiv_node)
next
  case ROIfSec
  then show ?case
    unfolding expr_equiv_def by (simp; intro allI mux_context_equiv[where C="\<lambda>f. Node MSec [f]"];
      auto intro: model_equiv_node)
next
  case ROIfIf
  then show ?case
    unfolding expr_equiv_def by (simp; intro allI mux_context_equiv[where C="\<lambda>f. Node MIf [f,_,_]"];
      auto intro: model_equiv_node)
next
  case ROIfProj
  then show ?case
    unfolding expr_equiv_def by (simp; intro allI mux_context_equiv[where C="\<lambda>f. Node (MProj _) [f]"];
      auto intro: model_equiv_node)
next
  case (ROIfCase g' a a' b b' L1 x x' L2 y y' q)
  have x: "me (embed x r (Suc 0)) (embed x' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L1]) (use ROIfCase in blast)
  have y: "me (embed y r (Suc 0)) (embed y' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L2]) (use ROIfCase in blast)
  show ?case unfolding expr_equiv_def
  proof
    fix r
    let ?C = "\<lambda>v. Node (MCase False) [v,Bind (embed x r (Suc 0)),Bind (embed y r (Suc 0))]"
    let ?D = "\<lambda>v. Node (MCase False) [v,Bind (embed x' r (Suc 0)),Bind (embed y' r (Suc 0))]"
    have a: "me (em a r) (em a' r)" and b: "me (em b r) (em b' r)"
      using ROIfCase by (simp_all add: expr_equiv_def)
    have ca: "me (?C (em a r)) (?D (em a' r))" and cb: "me (?C (em b r)) (?D (em b' r))"
      using a b x[of r] y[of r] by (auto intro: model_equiv_node model_equiv_bind)
    have C: "\<And>u v. me u v \<Longrightarrow> me (?C u) (?C v)"
      by (auto intro: model_equiv_node)
    from mux_context_equiv[where C="?C" and D="?D" and q=q,OF a b ca cb C]
    show "me (em (ECase False (EIte True (EBoxedLit q) a b) x y) r)
             (em (EIte True (EBoxedLit q) (ECase False a' x' y') (ECase False b' x' y')) r)" by simp
  qed
next
  case ROIfUnfold
  then show ?case
    unfolding expr_equiv_def by (simp; intro allI mux_context_equiv[where C="\<lambda>f. Node (MUnfold _) [f]"];
      auto intro: model_equiv_node)
next
  case (RCgrPi g' a a' L b b' l)
  have cod: "me (embed b r (Suc 0)) (embed b' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L]) (use RCgrPi in blast)
  then show ?case using RCgrPi by (auto simp: expr_equiv_def intro: model_equiv_node model_equiv_bind)
next
  case (RCgrAbs g' a a' L b b' l)
  have cod: "me (embed b r (Suc 0)) (embed b' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L]) (use RCgrAbs in blast)
  then show ?case using RCgrAbs by (auto simp: expr_equiv_def intro: model_equiv_node model_equiv_bind)
next
  case (RCgrLet g' a a' L b b')
  have cod: "me (embed b r (Suc 0)) (embed b' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L]) (use RCgrLet in blast)
  then show ?case using RCgrLet by (auto simp: expr_equiv_def intro: model_equiv_node model_equiv_bind)
next
  case (RCgrCase g' a a' L1 x x' L2 y y' l)
  have x: "me (embed x r (Suc 0)) (embed x' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L1]) (use RCgrCase in blast)
  have y: "me (embed y r (Suc 0)) (embed y' r (Suc 0))" for r
    by (rule cofinite_parallel_model[where L=L2]) (use RCgrCase in blast)
  show ?case unfolding expr_equiv_def
  proof
    fix r
    have a: "me (em a r) (em a' r)" using RCgrCase by (simp add: expr_equiv_def)
    from a model_equiv_bind[OF x[of r]] model_equiv_bind[OF y[of r]]
    have "list_all2 me [em a r,Bind (embed x r (Suc 0)),Bind (embed y r (Suc 0))]
      [em a' r,Bind (embed x' r (Suc 0)),Bind (embed y' r (Suc 0))]" by simp
    from model_equiv_node[OF this,of "MCase l"]
    show "me (em (ECase l a x y) r) (em (ECase l a' x' y') r)" by simp
  qed
qed (auto simp: expr_equiv_def intro: model_equiv_node)

lemma pared_equiv_model:
  "pared_equiv g' a b \<Longrightarrow> g'=g \<Longrightarrow> expr_equiv g a b"
proof (induction rule: pared_equiv.induct)
  case QRRefl
  show ?case by (rule expr_equiv_refl)
next
  case (QRRedL sigm a a' b)
  have p: "expr_equiv g a a'" using QRRedL by (blast intro: pared_model)
  have tail: "expr_equiv g a' b" using QRRedL by blast
  show ?case by (rule ee_trans[OF p tail])
next
  case (QRRedR sigm b b' a)
  have p: "expr_equiv g b b'" using QRRedR by (blast intro: pared_model)
  have tail: "expr_equiv g a b'" using QRRedR by blast
  show ?case by (rule ee_trans[OF tail expr_equiv_sym[OF p]])
qed

lemma step_to_expr_equiv:
  "step g e u \<Longrightarrow> scoped e 0 \<Longrightarrow> expr_equiv g e u"
  using pared_model step_pared_scoped by blast

end

section \<open>Oblivious types in the conversion model\<close>

inductive model_oblivious :: "model_globals \<Rightarrow> mterm \<Rightarrow> bool" for g where
  OUnit: "model_oblivious g (Node MUnitT [])"
| OBool: "model_oblivious g (Node (MBool True) [])"
| OProduct: "model_oblivious g a \<Longrightarrow> model_oblivious g b \<Longrightarrow>
    model_oblivious g (Node MProd [a,b])"
| OSum: "model_oblivious g a \<Longrightarrow> model_oblivious g b \<Longrightarrow>
    model_oblivious g (Node (MSum True) [a,b])"
| OBind: "model_oblivious g a \<Longrightarrow> model_oblivious g (Bind a)"
| OLet: "model_oblivious g b \<Longrightarrow> model_oblivious g (Node MLet [a,b])"
| OIf: "model_oblivious g a \<Longrightarrow> model_oblivious g b \<Longrightarrow>
    model_oblivious g (Node MIf [q,a,b])"
| OCase: "model_oblivious g a \<Longrightarrow> model_oblivious g b \<Longrightarrow>
    model_oblivious g (Node (MCase False) [q,a,b])"
| OADT: "g X = Some (True,b) \<Longrightarrow> model_oblivious g (Node MApp [Global X,a])"

definition model_oblivious_globals where
  "model_oblivious_globals g \<longleftrightarrow> (\<forall>X b. g X = Some (True,b) \<longrightarrow> model_oblivious g b)"

lemma model_oblivious_subst:
  "model_oblivious g a \<Longrightarrow> model_oblivious g (subst_model s a)"
  by (induction arbitrary: s rule: model_oblivious.induct)
    (auto intro: model_oblivious.intros)

lemma model_oblivious_open:
  "model_oblivious g a \<Longrightarrow> model_oblivious g (model_open b a)"
  by (simp add: model_open_def model_oblivious_subst)

inductive_cases ob_binding: "model_oblivious g (Bind a)"
inductive_cases ob_product: "model_oblivious g (Node MProd [a,b])"
inductive_cases ob_sum: "model_oblivious g (Node (MSum True) [a,b])"
inductive_cases ob_no_head:
  "model_oblivious g (Node (MBool False) xs)"
  "model_oblivious g (Node (MPi l) xs)"
  "model_oblivious g (Node (MSum False) xs)"
  "model_oblivious g (Global X)"
  "model_oblivious g (Bound n)"
  "model_oblivious g (Node (MAbs l) xs)"
  "model_oblivious g (Node (MUnfold X) xs)"
  "model_oblivious g (Node (MProj b) xs)"
  "model_oblivious g (Node MSec xs)"
  "model_oblivious g (Node MMux xs)"

lemma oblivious_shape_step:
  "model_step g a b \<Longrightarrow> model_oblivious g a \<Longrightarrow> model_oblivious_globals g \<Longrightarrow>
    model_oblivious g b"
proof (induction rule: model_step.induct)
  case (UnderNode xs ys c)
  from UnderNode.prems(1) show ?case
  proof (cases rule: model_oblivious.cases)
    case (OADT X bb aa)
    have "ys = [Global X,a']" if "ys = [f',a']" for f' a'
      using OADT UnderNode.IH that by (auto elim!: step_global simp: list_all2_Cons1)
    with OADT UnderNode.IH show ?thesis
      by (auto simp: list_all2_Cons1 intro: model_oblivious.OADT)
  qed (use UnderNode in \<open>auto simp: list_all2_Cons1 intro: model_oblivious.intros\<close>)
next
  case (OADT X t a a')
  then have "model_oblivious g t" by (simp add: model_oblivious_globals_def)
  then show ?case by (rule model_oblivious_open)
next
  case (Case a a' b b' x x' k q t)
  from Case.prems(1) have "model_oblivious g (Bind a)" "model_oblivious g (Bind b)"
    by (cases rule: model_oblivious.cases; auto)+
  with Case show ?case by (auto elim!: ob_binding intro: model_oblivious_open)
qed (auto elim!: ob_no_head ob_binding
    intro: model_oblivious.intros model_oblivious_open elim: model_oblivious.cases split: if_splits)

lemma oblivious_shape_steps:
  "rtranclp (model_step g) a b \<Longrightarrow> model_oblivious g a \<Longrightarrow> model_oblivious_globals g \<Longrightarrow>
    model_oblivious g b"
  by (induction rule: rtranclp_induct) (auto intro: oblivious_shape_step)

lemmas kinding_only_induct [consumes 1, case_names TFVar TUnit TLit TFun TAbs TLet TApp TPair
  TProj TInj TIf TIfNoDep TCase TCaseNoDep TFold TUnfold TSec TMux TOInj TOIf TOCase TTape
  TBoxedLit TBoxedInj TConv KADT KUnit KBool KPi KProd KSum KOSum KOADT KIf KCase KLet KSub] =
  typing_kinding.inducts(2)[where ?P1.0="\<lambda>_ _ _ _ _. True", simplified True_implies_equals implies_True_equals]

lemma kind_oblivious_model:
  "kinding g G t k \<Longrightarrow> k \<in> {KAny,KObliv} \<Longrightarrow> model_oblivious (model_env g) (embed t r 0)"
proof (induction arbitrary: r rule: kinding_only_induct)
  case KOADT
  then show ?case by (auto simp: model_env_def intro: model_oblivious.OADT)
next
  case (KLet g G e t' L t)
  let ?S = "set L \<union> free_names t"
  have fin: "finite ?S" by simp
  from fresh_name[OF fin] obtain x where x: "x \<notin> ?S" by blast
  from KLet x have k: "kinding g (fmupd x (False,t') G) (open_term (EFVar x) t) KObliv"
    and o: "model_oblivious (model_env g) (embed (open_term (EFVar x) t) (pack_names r x) 0)" by auto
  have sc: "scoped t (Suc 0)" using scoped_subject(2)[OF k] by (auto intro: scoped_mono)
  have xf: "x \<notin> free_names t" using x by simp
  have "model_oblivious (model_env g) (embed t r (Suc 0))"
    using o embed_fresh_open[OF xf sc,of r] by simp
  from model_oblivious.OLet[OF model_oblivious.OBind[OF this],where a="embed e r 0"]
  show ?case by simp
next
  case (KCase g G e0 t1' t2' L1 a L2 b)
  let ?S = "set L1 \<union> set L2 \<union> free_names a \<union> free_names b"
  have fin: "finite ?S" by simp
  from fresh_name[OF fin] obtain x where x: "x \<notin> ?S" by blast
  from KCase x have k: "kinding g (fmupd x (False,t1') G) (open_term (EFVar x) a) KObliv"
    "kinding g (fmupd x (False,t2') G) (open_term (EFVar x) b) KObliv"
    and o: "model_oblivious (model_env g) (embed (open_term (EFVar x) a) (pack_names r x) 0)"
      "model_oblivious (model_env g) (embed (open_term (EFVar x) b) (pack_names r x) 0)" by auto
  have sc: "scoped a (Suc 0)" "scoped b (Suc 0)"
    using scoped_subject(2)[OF k(1)] scoped_subject(2)[OF k(2)] by (auto intro: scoped_mono)
  have xf: "x \<notin> free_names a" "x \<notin> free_names b" using x by simp_all
  have left: "model_oblivious (model_env g) (embed a r (Suc 0))"
    using o(1) embed_fresh_open[OF xf(1) sc(1),of r] by simp
  have right: "model_oblivious (model_env g) (embed b r (Suc 0))"
    using o(2) embed_fresh_open[OF xf(2) sc(2),of r] by simp
  from model_oblivious.OCase[OF model_oblivious.OBind[OF left] model_oblivious.OBind[OF right],
    where q="embed e0 r 0"] show ?case by simp
next
  case (KSub g G t k' k)
  then show ?case by (cases k; cases k') (simp_all add: kind_le_def)
next
  case (KSum g G t1 k t2)
  then show ?case by (cases k) simp_all
qed (auto intro: model_oblivious.intros split: if_splits)

lemma model_env_oblivious:
  assumes "gctx_typing g"
  shows "model_oblivious_globals (model_env g)"
  unfolding model_oblivious_globals_def
proof (intro allI impI)
  fix X a
  assume lookup: "model_env g X = Some (True,a)"
  then obtain t b where l: "fmlookup g X = Some (DOADT t b)" and a: "a = embed b (\<lambda>_. 0) (Suc 0)"
    by (auto simp: model_env_def split: option.splits gdef.splits)
  from oadt_global_kinding[OF assms l] obtain L where
    k: "\<forall>x. x \<notin> set L \<longrightarrow> kinding g (fmupd x (False,t) fmempty) (open_term (EFVar x) b) KObliv" by blast
  have sf: "scoped b (Suc 0)" by (rule scope_global_oadt[OF assms l])
  obtain x where x: "x \<notin> set L" using fresh_name[OF finite_set, of L] by blast
  with k have kx: "kinding g (fmupd x (False,t) fmempty) (open_term (EFVar x) b) KObliv" by blast
  have xf: "x \<notin> free_names b" using oadt_global_free_names[OF assms l] by simp
  have kind: "KObliv \<in> {KAny,KObliv}" by simp
  from a kind_oblivious_model[OF kx kind,of "pack_names (\<lambda>_. 0) x"]
    embed_fresh_open[OF xf sf,where r="\<lambda>_. 0"] show "model_oblivious (model_env g) a" by simp
qed

definition oblivious_type where
  "oblivious_type g t \<longleftrightarrow> (\<forall>r. \<exists>b. rtranclp (model_step (model_env g)) (embed t r 0) b
      \<and> model_oblivious (model_env g) b)"

lemma kind_oblivious_type:
  "kinding g G t KObliv \<Longrightarrow> oblivious_type g t"
  unfolding oblivious_type_def by (blast intro: kind_oblivious_model insertI1 insertI2 rtranclp.rtrancl_refl)

lemma oblivious_type_convert:
  assumes eq: "expr_equiv g t u" and t: "oblivious_type g t" and g: "gctx_typing g"
  shows "oblivious_type g u"
  unfolding oblivious_type_def
proof
  fix r
  let ?P = "model_step (model_env g)"
  from t obtain x where tx: "rtranclp ?P (embed t r 0) x" and x: "model_oblivious (model_env g) x"
    unfolding oblivious_type_def by blast
  from eq obtain y where ty: "rtranclp ?P (embed t r 0) y" and uy: "rtranclp ?P (embed u r 0) y"
    unfolding expr_equiv_def model_equiv_def by blast
  from confluence_model[OF tx ty model_env_closed[OF g]] obtain z where
    xz: "rtranclp ?P x z" and yz: "rtranclp ?P y z" by blast
  from rtranclp_trans[OF uy yz] oblivious_shape_steps[OF xz x model_env_oblivious[OF g]]
  show "\<exists>b. rtranclp ?P (embed u r 0) b \<and> model_oblivious (model_env g) b" by blast
qed

lemma oblivious_type_substitute:
  assumes t: "oblivious_type g t" and sc: "scoped t 0" "scoped v 0" and g: "gctx_typing g"
  shows "oblivious_type g (substitute x v t)"
  unfolding oblivious_type_def
proof
  fix r
  let ?R = "model_step (model_env g)"
  let ?s = "insert_model 0 (embed v r 0)"
  from t obtain b where
    tx: "rtranclp ?R (embed t (pack_names r x) 0) b" and b: "model_oblivious (model_env g) b"
    unfolding oblivious_type_def by blast
  from model_steps_subst[OF tx model_env_closed[OF g],of ?s] model_oblivious_subst[OF b,of ?s]
  show "\<exists>b. rtranclp ?R (embed (substitute x v t) r 0) b \<and> model_oblivious (model_env g) b"
    unfolding embed_substitute[OF sc] by blast
qed

definition inert_type_symbol where
  "inert_type_symbol c \<longleftrightarrow>
    (c = MUnitT \<or> c = MProd \<or> (\<exists>b. c = MBool b \<or> c = MSum b \<or> c = MPi b))"

inductive_cases type_node_step:
  "model_step g (Node MUnitT ts) u"
  "model_step g (Node MProd ts) u"
  "model_step g (Node (MBool l) ts) u"
  "model_step g (Node (MSum l) ts) u"
  "model_step g (Node (MPi l) ts) u"

lemma inert_type_step:
  "model_step g (Node c ts) u \<Longrightarrow> inert_type_symbol c \<Longrightarrow>
    \<exists>us. u = Node c us \<and> list_all2 (model_step g) ts us"
  unfolding inert_type_symbol_def by (auto elim: type_node_step)

lemma type_node_steps_inv:
  assumes "rtranclp (model_step g) (Node c ts) u" and "inert_type_symbol c"
  shows "\<exists>us. u = Node c us \<and> list_all2 (rtranclp (model_step g)) ts us"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (auto intro: list_all2_refl)
next
  case (step b d)
  then obtain bs where b: "b = Node c bs" and tr: "list_all2 (rtranclp (model_step g)) ts bs" by blast
  with step have md: "model_step g (Node c bs) d" by simp
  from inert_type_step[OF md step.prems] obtain ds where d: "d = Node c ds" and st: "list_all2 (model_step g) bs ds" by blast
  have "list_all2 (rtranclp (model_step g)) ts ds"
    by (rule list_all2_trans[OF rtranclp.rtrancl_into_rtrancl tr st])
  then show ?case using d by blast
qed

lemma inert_type_equiv:
  assumes eq: "model_equiv g (Node c ts) (Node d us)"
    and c: "inert_type_symbol c" and d: "inert_type_symbol d"
  shows "c = d \<and> list_all2 (model_equiv g) ts us"
proof -
  from eq obtain m where m: "rtranclp (model_step g) (Node c ts) m" "rtranclp (model_step g) (Node d us) m"
    unfolding model_equiv_def by blast
  from type_node_steps_inv[OF m(1) c] type_node_steps_inv[OF m(2) d] obtain vs where
    eq: "c = d" and st: "list_all2 (rtranclp (model_step g)) ts vs" "list_all2 (rtranclp (model_step g)) us vs" by blast
  from st have "list_all2 (model_equiv g) ts us"
    by (induction arbitrary: us rule: list_all2_induct)
      (auto simp: list_all2_Cons2 model_equiv_def)
  with eq show ?thesis by blast
qed

lemma source_product_eq:
  assumes eq: "expr_equiv g (EProd a b) (EProd c d)"
  shows "expr_equiv g a c \<and> expr_equiv g b d"
proof -
  have inert: "inert_type_symbol MProd" by (auto simp: inert_type_symbol_def)
  have rel: "list_all2 (model_equiv (model_env g)) [embed a r 0,embed b r 0] [embed c r 0,embed d r 0]" for r
  proof -
    from eq have "model_equiv (model_env g) (Node MProd [embed a r 0,embed b r 0])
        (Node MProd [embed c r 0,embed d r 0])" by (simp add: expr_equiv_def)
    from inert_type_equiv[OF this inert inert] show ?thesis by simp
  qed
  then show ?thesis by (simp add: expr_equiv_def)
qed

lemma source_sum_eq:
  assumes eq: "expr_equiv g (ESum k a b) (ESum k c d)"
  shows "expr_equiv g a c \<and> expr_equiv g b d"
proof -
  have inert: "inert_type_symbol (MSum k)" by (auto simp: inert_type_symbol_def)
  have rel: "list_all2 (model_equiv (model_env g)) [embed a r 0,embed b r 0] [embed c r 0,embed d r 0]" for r
  proof -
    from eq have "model_equiv (model_env g) (Node (MSum k) [embed a r 0,embed b r 0])
        (Node (MSum k) [embed c r 0,embed d r 0])" by (simp add: expr_equiv_def)
    from inert_type_equiv[OF this inert inert] show ?thesis by simp
  qed
  then show ?thesis by (simp add: expr_equiv_def)
qed

lemma source_pi_eq:
  assumes eq: "expr_equiv g (EPi l a b) (EPi l' a' b')" and sc: "scoped b (Suc 0)" "scoped b' (Suc 0)" "scoped v 0"
    and g: "gctx_typing g"
  shows "l = l' \<and> expr_equiv g a a' \<and> expr_equiv g (open_term v b) (open_term v b')"
proof -
  have tag: "inert_type_symbol (MPi l)" "inert_type_symbol (MPi l')"
    by (simp_all add: inert_type_symbol_def)
  have rel: "l = l' \<and> model_equiv (model_env g) (embed a r 0) (embed a' r 0) \<and>
    model_equiv (model_env g) (Bind (embed b r (Suc 0))) (Bind (embed b' r (Suc 0)))" for r
  proof -
    from eq have e: "model_equiv (model_env g) (Node (MPi l) [embed a r 0,Bind (embed b r (Suc 0))])
      (Node (MPi l') [embed a' r 0,Bind (embed b' r (Suc 0))])" by (simp add: expr_equiv_def)
    from inert_type_equiv[OF e tag] show ?thesis by simp
  qed
  have l: "l = l'" and dom: "\<And>r. model_equiv (model_env g) (embed a r 0) (embed a' r 0)"
    and cod: "\<And>r. model_equiv (model_env g) (Bind (embed b r (Suc 0))) (Bind (embed b' r (Suc 0)))"
    using rel by simp_all
  have body_eq: "model_equiv (model_env g) (embed b r (Suc 0)) (embed b' r (Suc 0))" for r
    using cod[of r] unfolding model_equiv_def
    by (blast dest: binding_steps)
  have "expr_equiv g (open_term v b) (open_term v b')"
    unfolding expr_equiv_def
    using model_equiv_open[OF model_equiv_refl body_eq model_env_closed[OF g]] sc by (simp add: embed_open)
  from this l dom show ?thesis by (simp add: expr_equiv_def)
qed

lemma stable_model_global:
  "model_step g (Global X) t \<Longrightarrow> g X = None \<Longrightarrow> t = Global X"
  by (auto elim!: step_global)

lemma stable_model_global_steps:
  "rtranclp (model_step g) (Global X) t \<Longrightarrow> g X = None \<Longrightarrow> t = Global X"
  by (induction rule: rtranclp_induct) (auto dest: stable_model_global)

lemma source_adt_eq:
  assumes E: "expr_equiv g (EGVar X) (EGVar Y)" and X: "fmlookup g X = Some (DADT a)" and Y: "fmlookup g Y = Some (DADT b)"
  shows "X = Y"
proof -
  from E have "model_equiv (model_env g) (Global X) (Global Y)" by (simp add: expr_equiv_def)
  then obtain t where xx: "rtranclp (model_step (model_env g)) (Global X) t"
    and yy: "rtranclp (model_step (model_env g)) (Global Y) t" unfolding model_equiv_def by blast
  have n: "model_env g X = None" "model_env g Y = None" using X Y by (simp_all add: model_env_def)
  from stable_model_global_steps[OF xx n(1)] stable_model_global_steps[OF yy n(2)]
  show ?thesis by simp
qed

lemma canonical_embed_inj:
  "otval w \<Longrightarrow> otval t \<Longrightarrow> embed w r 0 = embed t r 0 \<Longrightarrow> w=t"
proof (induction arbitrary: t rule: otval.induct)
  case OVUnitT
  from OVUnitT.prems(1) show ?case by (cases rule: otval.cases) (use OVUnitT.prems(2) in auto)
next
  case OVOBool
  from OVOBool.prems(1) show ?case by (cases rule: otval.cases) (use OVOBool.prems(2) in auto)
next
  case OVProd
  from OVProd.prems(1) show ?case by (cases rule: otval.cases) (use OVProd.prems(2) OVProd.IH in auto)
next
  case OVOSum
  from OVOSum.prems(1) show ?case by (cases rule: otval.cases) (use OVOSum.prems(2) OVOSum.IH in auto)
qed

lemma canonical_model_normal:
  "otval t \<Longrightarrow> model_step env (embed t r 0) u \<Longrightarrow> u = embed t r 0"
  by (induction arbitrary: u rule: otval.induct) (auto elim!: type_node_step simp: list_all2_Cons1)

lemma canonical_model_steps:
  "rtranclp (model_step env) (embed t r 0) u \<Longrightarrow> otval t \<Longrightarrow> u = embed t r 0"
  by (induction rule: rtranclp_induct) (auto dest: canonical_model_normal)

lemma canonical_eq_unique:
  assumes a: "otval a" and b: "otval b" and E: "expr_equiv g a b"
  shows "a=b"
proof -
  let ?r = "\<lambda>x::string. 0::nat"
  from E have "model_equiv (model_env g) (embed a ?r 0) (embed b ?r 0)" by (simp add: expr_equiv_def)
  then obtain u where u: "rtranclp (model_step (model_env g)) (embed a ?r 0) u"
    "rtranclp (model_step (model_env g)) (embed b ?r 0) u" unfolding model_equiv_def by blast
  from canonical_model_steps[OF u(1) a] canonical_model_steps[OF u(2) b]
  have "embed a ?r 0 = embed b ?r 0" by simp
  then show ?thesis by (rule canonical_embed_inj[OF a b])
qed

lemma parts_oblivious_prod:
  assumes E: "oblivious_type g (EProd a b)"
  shows "oblivious_type g a \<and> oblivious_type g b"
proof -
  let ?m = "model_env g"
  have facts: "\<exists>x y. rtranclp (model_step ?m) (embed a r 0) x \<and> model_oblivious ?m x \<and>
     rtranclp (model_step ?m) (embed b r 0) y \<and> model_oblivious ?m y" for r
  proof -
    from E obtain t where r: "rtranclp (model_step ?m) (Node MProd [embed a r 0,embed b r 0]) t"
      and t: "model_oblivious ?m t" unfolding oblivious_type_def by force
    have i: "inert_type_symbol MProd" by (auto simp: inert_type_symbol_def)
    from type_node_steps_inv[OF r i] obtain x y where eq: "t = Node MProd [x,y]"
      and s: "rtranclp (model_step ?m) (embed a r 0) x" "rtranclp (model_step ?m) (embed b r 0) y"
      by (auto simp: list_all2_Cons1)
    have m: "model_oblivious ?m (Node MProd [x,y])" using t eq by simp
    have mx: "model_oblivious ?m x" by (rule ob_product[OF m]) assumption
    have my: "model_oblivious ?m y" by (rule ob_product[OF m]) assumption
    from s mx my show ?thesis by blast
  qed
  then show ?thesis unfolding oblivious_type_def by blast
qed

lemma parts_oblivious_sum:
  assumes E: "oblivious_type g (ESum True a b)"
  shows "oblivious_type g a \<and> oblivious_type g b"
proof -
  let ?m = "model_env g"
  have facts: "\<exists>x y. rtranclp (model_step ?m) (embed a r 0) x \<and> model_oblivious ?m x \<and>
     rtranclp (model_step ?m) (embed b r 0) y \<and> model_oblivious ?m y" for r
  proof -
    from E obtain t where r: "rtranclp (model_step ?m) (Node (MSum True) [embed a r 0,embed b r 0]) t"
      and t: "model_oblivious ?m t" unfolding oblivious_type_def by force
    have i: "inert_type_symbol (MSum True)" by (auto simp: inert_type_symbol_def)
    from type_node_steps_inv[OF r i] obtain x y where eq: "t = Node (MSum True) [x,y]"
      and s: "rtranclp (model_step ?m) (embed a r 0) x" "rtranclp (model_step ?m) (embed b r 0) y"
      by (auto simp: list_all2_Cons1)
    have m: "model_oblivious ?m (Node (MSum True) [x,y])" using t eq by simp
    have mx: "model_oblivious ?m x" by (rule ob_sum[OF m]) assumption
    have my: "model_oblivious ?m y" by (rule ob_sum[OF m]) assumption
    from s mx my show ?thesis by blast
  qed
  then show ?thesis unfolding oblivious_type_def by blast
qed

lemma no_inert_oblivious:
  assumes st: "rtranclp (model_step g) (Node c as) t" and i: "inert_type_symbol c"
    and no: "\<And>bs. model_oblivious g (Node c bs) \<Longrightarrow> False"
    and b: "model_oblivious g t"
  shows False
  using type_node_steps_inv[OF st i] no b by blast

lemma public_types_inert:
  "\<not> oblivious_type g (EBool False)"
  "\<not> oblivious_type g (EPi l a b)"
  "\<not> oblivious_type g (ESum False a b)"
  "fmlookup g X = Some (DADT t) \<Longrightarrow> \<not> oblivious_type g (EGVar X)"
proof -
  show "\<not> oblivious_type g (EBool False)"
  proof
    assume "oblivious_type g (EBool False)"
    then obtain t where
      st: "rtranclp (model_step (model_env g)) (Node (MBool False) []) t"
      and t: "model_oblivious (model_env g) t" unfolding oblivious_type_def by force
    have i: "inert_type_symbol (MBool False)" by (auto simp: inert_type_symbol_def)
    from no_inert_oblivious[OF st i ob_no_head(1) t] show False .
  qed
  show "\<not> oblivious_type g (EPi l a b)"
  proof
    assume "oblivious_type g (EPi l a b)"
    then obtain t where
      st: "rtranclp (model_step (model_env g)) (Node (MPi l) [embed a (\<lambda>_. 0) 0,Bind (embed b (\<lambda>_. 0) (Suc 0))]) t"
      and t: "model_oblivious (model_env g) t" unfolding oblivious_type_def by force
    have i: "inert_type_symbol (MPi l)" by (auto simp: inert_type_symbol_def)
    from no_inert_oblivious[OF st i ob_no_head(2) t] show False .
  qed
  show "\<not> oblivious_type g (ESum False a b)"
  proof
    assume "oblivious_type g (ESum False a b)"
    then obtain t where
      st: "rtranclp (model_step (model_env g)) (Node (MSum False) [embed a (\<lambda>_. 0) 0,embed b (\<lambda>_. 0) 0]) t"
      and t: "model_oblivious (model_env g) t" unfolding oblivious_type_def by force
    have i: "inert_type_symbol (MSum False)" by (auto simp: inert_type_symbol_def)
    from no_inert_oblivious[OF st i ob_no_head(3) t] show False .
  qed
  show "\<not> oblivious_type g (EGVar X)" if "fmlookup g X = Some (DADT t)"
  proof
    assume "oblivious_type g (EGVar X)"
    then obtain t where st: "rtranclp (model_step (model_env g)) (Global X) t"
      and o: "model_oblivious (model_env g) t" unfolding oblivious_type_def by force
    have n: "model_env g X = None" using that by (simp add: model_env_def)
    from stable_model_global_steps[OF st n] o have "model_oblivious (model_env g) (Global X)" by simp
    then show False by (rule ob_no_head(4))
  qed
qed

section \<open>Trace obliviousness\<close>

theorem obliviousness:
 "program_typing g e1 t1 \<Longrightarrow> program_typing g e2 t2 \<Longrightarrow>
  indistinguishable e1 e2 \<Longrightarrow> trace_indistinguishable g e1 e2"
proof -
  assume p1: "program_typing g e1 t1" and p2: "program_typing g e2 t2"
    and ind: "indistinguishable e1 e2"
  from p1 p2 have g: "gctx_typing g" and ty: "typing g fmempty e1 False t1" "typing g fmempty e2 False t2"
    by (auto simp: program_typing_def)

  interpret initial: original_typing_model g "expr_equiv g" "oblivious_type g"
    by unfold_locales (auto intro: g kind_oblivious_type pared_equiv_model[OF g _ refl])
  interpret subst: runtime_substitution g "expr_equiv g" "oblivious_type g"
    by unfold_locales (auto intro: g expr_equiv_substitute oblivious_type_substitute)
  interpret model: runtime_type_model g "expr_equiv g" "oblivious_type g"
  proof unfold_locales
    show "gctx_typing g" by (rule g)
    show "expr_equiv g t t" for t by (rule expr_equiv_refl)
    show "expr_equiv g u t" if "expr_equiv g t u" for t u
      by (rule expr_equiv_sym[OF that])
    show "expr_equiv g t v" if "expr_equiv g t u" "expr_equiv g u v" for t u v
      by (rule expr_equiv_trans[OF that g])
    show "expr_equiv g (EProd a b) (EProd a' b')" if "expr_equiv g a a'" "expr_equiv g b b'" for a a' b b'
      by (rule congruent_prod[OF that])
    show "expr_equiv g (EInj l b t a) (EInj l b t' a')" if "expr_equiv g t t'" "expr_equiv g a a'"
      for l b t t' a a' by (rule congruent_inj[OF that])
    show "expr_equiv g a a' \<and> expr_equiv g b b'" if "expr_equiv g (EProd a b) (EProd a' b')" for a a' b b'
      by (rule source_product_eq[OF that])
    show "expr_equiv g a a' \<and> expr_equiv g b b'" if "expr_equiv g (ESum l a b) (ESum l a' b')" for l a a' b b'
      by (rule source_sum_eq[OF that])
    show "l = l' \<and> expr_equiv g a a' \<and> expr_equiv g (open_term v b) (open_term v b')"
      if "expr_equiv g (EPi l a b) (EPi l' a' b')" "scoped b (Suc 0)" "scoped b' (Suc 0)" "scoped v 0"
      for l l' a a' b b' v using source_pi_eq g that by (simp add: One_nat_def)
    show "X = Y" if "expr_equiv g (EGVar X) (EGVar Y)" "fmlookup g X = Some (DADT a)" "fmlookup g Y = Some (DADT b)"
      for X Y a b by (rule source_adt_eq[OF that])
    show "expr_equiv g (open_term a t) (open_term b t)"
      if "expr_equiv g a b" "scoped a 0" "scoped b 0" "scoped t (Suc 0)" for a b t
      by (rule expr_equiv_open[OF that g])
    show "expr_equiv g e u" if "step g e u" "scoped e 0" for e u by (rule step_to_expr_equiv[OF g that])
    show "a = b" if "otval a" "otval b" "expr_equiv g a b" for a b by (rule canonical_eq_unique[OF that])
    show "oblivious_type g b" if "expr_equiv g a b" "oblivious_type g a" for a b
      by (rule oblivious_type_convert[OF that g])
    show "oblivious_type g a \<and> oblivious_type g b" if "oblivious_type g (EProd a b)" for a b
      by (rule parts_oblivious_prod[OF that])
    show "oblivious_type g a \<and> oblivious_type g b" if "oblivious_type g (ESum True a b)" for a b
      by (rule parts_oblivious_sum[OF that])
    show "\<not> oblivious_type g (EBool False)" by (rule public_types_inert(1))
    show "\<not> oblivious_type g (EPi l a b)" for l a b by (rule public_types_inert(2))
    show "\<not> oblivious_type g (ESum False a b)" for a b by (rule public_types_inert(3))
    show "\<not> oblivious_type g (EGVar X)" if "fmlookup g X = Some (DADT t)" for X t
      by (rule public_types_inert(4)[OF that])

    show "\<exists>L. \<forall>x. x \<notin> set L \<longrightarrow>
      rkind g (expr_equiv g) (oblivious_type g) (fmupd x (False,t) gam) (open_term (EFVar x) u)"
      if "fmlookup g X = Some (DOADT t u)" for X t u gam
      by (rule initial.relaxed_global_oadt[OF that])
    show "rkind g (expr_equiv g) (oblivious_type g) gam (open_term v u)"
      if "\<forall>x. x \<notin> set L \<longrightarrow>
         rkind g (expr_equiv g) (oblivious_type g) (fmupd x (l,t) gam) (open_term (EFVar x) u)"
        "rtyping g (expr_equiv g) (oblivious_type g) gam v l t" for L l t gam u v
      by (rule subst.kind_cofinite_open[OF that])
    show "rtyping g (expr_equiv g) (oblivious_type g) gam e l t"
      if "fmlookup g X = Some (DFun (l,t) e)" for X l t e gam
      by (rule initial.relaxed_global_function[OF that])
    show "rtyping g (expr_equiv g) (oblivious_type g) gam (open_term v e) q (open_term v u)"
      if "\<forall>x. x \<notin> set L \<longrightarrow>
          rtyping g (expr_equiv g) (oblivious_type g) (fmupd x (l,t) gam) (open_term (EFVar x) e) q (open_term (EFVar x) u)"
        "rtyping g (expr_equiv g) (oblivious_type g) gam v l t" for L l t gam e q u v
      by (rule subst.typed_cofinite_open[OF that])
    show "rtyping g (expr_equiv g) (oblivious_type g) gam (open_term v e) q (open_term (EInj False b w v) u)"
      if "\<forall>x. x \<notin> set L \<longrightarrow>
          rtyping g (expr_equiv g) (oblivious_type g) (fmupd x (l,t) gam) (open_term (EFVar x) e) q
            (open_term (EInj False b w (EFVar x)) u)"
        "rtyping g (expr_equiv g) (oblivious_type g) gam v l t" for L l t gam e q b w u v
      by (rule subst.typed_cofinite_case_open[OF that])
  qed

  let ?P = "\<lambda>e. \<exists>l t. rtyping g (expr_equiv g) (oblivious_type g) fmempty e l t"
  have keep: "\<And>e u. ?P e \<Longrightarrow> step g e u \<Longrightarrow> ?P u"
    by (blast intro: model.relaxed_preservation(1))
  have sc: "\<And>e. ?P e \<Longrightarrow> scoped e 0" by (blast dest: relaxed_type_scope)
  have guard: "\<And>e. ?P e \<Longrightarrow> guarded e" by (blast dest: model.relaxed_guarded(1))
  from initial.original_relaxed_typing[OF ty(1)] initial.original_relaxed_typing[OF ty(2)]
  have "?P e1" "?P e2" by blast+
  from guarded_traces[OF keep sc guard this ind] show ?thesis .
qed

end
