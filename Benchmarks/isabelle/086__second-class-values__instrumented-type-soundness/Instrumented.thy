theory Instrumented
  imports Main
begin

datatype cl = First | Second
fun subcl where "subcl Second First = False" | "subcl _ _ = True"
datatype ty = TBool | TFun ty cl ty cl
datatype var = V cl nat
datatype tm = TTrue | TFalse | TVar var | TApp tm tm | TAbs cl tm cl
datatype 'a environment = Def "'a list" "'a list" nat
datatype vl = VBool bool | VAbs "vl environment" cl tm cl

fun idx :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a option" where
  "idx i [] = None"
| "idx i (h#xs) = (if i = length xs then Some h else idx i xs)"
fun lookup where
  "lookup (V First i) (Def xs ys m) = idx i xs"
| "lookup (V Second i) (Def xs ys m) = (if m \<le> i then idx i ys else None)"
fun sanitize where
  "sanitize First (Def xs ys m) = Def xs ys (length ys)"
| "sanitize Second e = e"
fun extend where
  "extend (Def xs ys m) v First = Def (v#xs) ys m"
| "extend (Def xs ys m) v Second = Def xs (v#ys) m"
fun inv_idx where "inv_idx (Def xs ys i) = i"

fun teval :: "nat \<Rightarrow> vl environment \<Rightarrow> tm \<Rightarrow> cl \<Rightarrow> vl option option" where
  "teval 0 en t n = None"
| "teval (Suc k) en TTrue n = Some (Some (VBool True))"
| "teval (Suc k) en TFalse n = Some (Some (VBool False))"
| "teval (Suc k) en (TVar x) n = Some (lookup x (sanitize n en))"
| "teval (Suc k) en (TAbs m y r) n = Some (Some (VAbs (sanitize n en) m y r))"
| "teval (Suc k) en (TApp ef ex) n = (case teval k en ef Second of
    None \<Rightarrow> None | Some None \<Rightarrow> Some None | Some (Some (VBool b)) \<Rightarrow> Some None
  | Some (Some (VAbs en2 m ey r)) \<Rightarrow> (if r = Second \<and> n = First then Some None
    else (case teval k en ex m of None \<Rightarrow> None | Some None \<Rightarrow> Some None
      | Some (Some vx) \<Rightarrow> teval k (extend (extend en2 (VAbs en2 m ey r) Second) vx m) ey r)))"

end
