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

lemma indistinguishable_refl: "indistinguishable e e"
  by (induction e) (auto intro: indistinguishable.intros)

lemma indistinguishable_sym:
  "indistinguishable e e' \<Longrightarrow> indistinguishable e' e"
  by (induction rule: indistinguishable.induct) (auto intro: indistinguishable.intros)

inductive_cases indistinguishableE:
  "indistinguishable (EBVar n) e"
  "indistinguishable (EFVar x) e"
  "indistinguishable (EGVar x) e"
  "indistinguishable EUnitT e"
  "indistinguishable (EBool l) e"
  "indistinguishable (EProd a b) e"
  "indistinguishable (ESum l a b) e"
  "indistinguishable (EPi l a b) e"
  "indistinguishable EUnitV e"
  "indistinguishable (ELit b) e"
  "indistinguishable (EAbs l t a) e"
  "indistinguishable (EApp a b) e"
  "indistinguishable (ELet a b) e"
  "indistinguishable (EIte l a b c) e"
  "indistinguishable (EPair a b) e"
  "indistinguishable (EProj l a) e"
  "indistinguishable (EInj l b t a) e"
  "indistinguishable (ECase l a b c) e"
  "indistinguishable (EFold x a) e"
  "indistinguishable (EUnfold x a) e"
  "indistinguishable (ESec a) e"
  "indistinguishable (ETape a) e"
  "indistinguishable (EMux a b c) e"
  "indistinguishable (EBoxedLit b) e"
  "indistinguishable (EBoxedInj b t a) e"

lemma indistinguishable_trans:
  "\<lbrakk>indistinguishable a b; indistinguishable b c\<rbrakk> \<Longrightarrow> indistinguishable a c"
  by (induction arbitrary: c rule: indistinguishable.induct)
    (auto elim!: indistinguishableE intro: indistinguishable.intros)

lemma indistinguishable_open:
  "\<lbrakk>indistinguishable e e'; indistinguishable s s'\<rbrakk> \<Longrightarrow>
    indistinguishable (open_rec k s e) (open_rec k s' e')"
  by (induction arbitrary: k rule: indistinguishable.induct)
    (auto intro: indistinguishable.intros)

lemma otval_indistinguishable:
  "\<lbrakk>otval w; indistinguishable w w'\<rbrakk> \<Longrightarrow> w = w'"
  by (induction arbitrary: w' rule: otval.induct) (auto elim!: indistinguishableE)

inductive_cases ovaltyE:
  "ovalty v EUnitT"
  "ovalty v (EBool b)"
  "ovalty v (EProd w1 w2)"
  "ovalty v (ESum b w1 w2)"
  "ovalty (EBoxedInj b w v) t"

lemma ovalty_values: "ovalty v w \<Longrightarrow> oval v \<and> otval w"
  by (induction rule: ovalty.induct)
    (auto intro: oval.intros otval.intros split: if_splits)

lemma ovalty_indistinguishable:
  "\<lbrakk>ovalty v w; ovalty v' w\<rbrakk> \<Longrightarrow> indistinguishable v v'"
  by (induction arbitrary: v' rule: ovalty.induct)
    (auto elim!: ovaltyE intro: indistinguishable.intros)

lemma otval_inhabited: "otval w \<Longrightarrow> \<exists>v. ovalty v w"
  by (induction rule: otval.induct) (auto intro: ovalty.intros)

theorem obliviousness:
 "program_typing g e1 t1 \<Longrightarrow> program_typing g e2 t2 \<Longrightarrow>
  indistinguishable e1 e2 \<Longrightarrow> trace_indistinguishable g e1 e2"
 sorry

end
