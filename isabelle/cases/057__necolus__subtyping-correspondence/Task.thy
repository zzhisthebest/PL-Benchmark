theory Task
  imports Main
begin

datatype co = CId | CTrans co co | CTop | CArr co co | CPair co co | CProj1 | CProj2 | CDistArr | CDistRcd nat | CRcd nat co | CTopArr | CTopRcd nat
datatype styp = TopT | TNat | Inter styp styp | Arr styp styp | Rcd nat styp
datatype st = STy styp | SLa nat

fun calAnd where
  "calAnd [] = CId"
| "calAnd (STy a # fs) = CTrans (CArr CId (calAnd fs)) CDistArr"
| "calAnd (SLa l # fs) = CTrans (CRcd l (calAnd fs)) (CDistRcd l)"
fun calTop where
  "calTop [] = CTop"
| "calTop (STy a # fs) = CTrans (CArr CId (calTop fs)) (CTrans (CArr CTop CTop) (CTrans CTopArr CTop))"
| "calTop (SLa l # fs) = CTrans (CRcd l (calTop fs)) (CTopRcd l)"

inductive sub :: "styp \<Rightarrow> styp \<Rightarrow> co \<Rightarrow> bool" where
S_refl: "sub A A CId"
| S_trans: "sub A2 A3 c1 \<Longrightarrow> sub A1 A2 c2 \<Longrightarrow> sub A1 A3 (CTrans c1 c2)"
| S_top: "sub A TopT CTop"
| S_topArr: "sub TopT (Arr TopT TopT) CTopArr"
| S_topRcd: "sub TopT (Rcd l TopT) (CTopRcd l)"
| S_arr: "sub B1 A1 c1 \<Longrightarrow> sub A2 B2 c2 \<Longrightarrow> sub (Arr A1 A2) (Arr B1 B2) (CArr c1 c2)"
| S_and: "sub A1 A2 c1 \<Longrightarrow> sub A1 A3 c2 \<Longrightarrow> sub A1 (Inter A2 A3) (CPair c1 c2)"
| S_andl: "sub (Inter A1 A2) A1 CProj1"
| S_andr: "sub (Inter A1 A2) A2 CProj2"
| S_distArr: "sub (Inter (Arr A1 A2) (Arr A1 A3) ) (Arr A1 (Inter A2 A3)) CDistArr"
| S_rcd: "sub A B c \<Longrightarrow> sub (Rcd l A) (Rcd l B) (CRcd l c)"
| S_distRcd: "sub (Inter (Rcd l A) (Rcd l B)) (Rcd l (Inter A B)) (CDistRcd l)"

inductive ASub :: "st list \<Rightarrow> styp \<Rightarrow> styp \<Rightarrow> co \<Rightarrow> bool" where
A_nat: "ASub [] TNat TNat CId"
| A_rcdNat: "ASub fs A TNat c \<Longrightarrow> ASub (Cons (SLa l ) fs ) (Rcd l A) TNat (CRcd l c)"
| A_rcd: "ASub ( fs @ (Cons (SLa l ) [])) A B c \<Longrightarrow> ASub fs A (Rcd l B) c"
| A_top: "ASub fs A TopT (CTrans (calTop fs ) CTop)"
| A_and: "ASub fs A B1 c1 \<Longrightarrow> ASub fs A B2 c2 \<Longrightarrow> ASub fs A (Inter B1 B2) (CTrans (calAnd fs ) (CPair c1 c2))"
| A_arr: "ASub ( fs @ (Cons (STy B1 ) [])) A B2 c \<Longrightarrow> ASub fs A (Arr B1 B2) c"
| A_andN1: "ASub fs A1 TNat c \<Longrightarrow> ASub fs (Inter A1 A2) TNat (CTrans c CProj1)"
| A_andN2: "ASub fs A2 TNat c \<Longrightarrow> ASub fs (Inter A1 A2) TNat (CTrans c CProj2)"
| A_arrNat: "ASub [] A A1 c1 \<Longrightarrow> ASub fs A2 TNat c2 \<Longrightarrow> ASub (Cons (STy A ) fs ) (Arr A1 A2) TNat (CArr c1 c2)"

fun applyfs where "applyfs [] a = a"
| "applyfs (STy b # fs) a = Arr b (applyfs fs a)"
| "applyfs (SLa l # fs) a = Rcd l (applyfs fs a)"

theorem ASub2sub: "ASub fs a b c \<Longrightarrow> sub a (applyfs fs b) c"
  sorry

theorem sub2ASub: "sub a b c \<Longrightarrow> \<exists>d. ASub [] a b d"
  sorry

end
