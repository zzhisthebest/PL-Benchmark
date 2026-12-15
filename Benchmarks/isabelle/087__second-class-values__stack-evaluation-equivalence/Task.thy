theory Task
  imports Instrumented
begin

type_synonym 'a frame = "'a list \<times> nat"
type_synonym 'a stk = "'a frame list"
datatype st_ptr = S0 nat | Si nat
datatype sv = SBool bool | SAbs "sv list" st_ptr cl tm cl

fun slookup where
  "slookup (V First i) h st = idx i h"
| "slookup (V Second i) h [] = None"
| "slookup (V Second i) h ((fr,offsetN)#rest) = (if offsetN \<le> i then idx (i-offsetN) fr else None)"
fun sextend where
  "sextend (h,(fr,offsetN)) x First = (x#h,(fr,offsetN))"
| "sextend (h,(fr,offsetN)) x Second = (h,(x#fr,offsetN))"
fun get_frame where
  "get_frame st (S0 i) = Some ([],i)"
| "get_frame st (Si i) = idx i st"

inductive wf_val :: "cl \<Rightarrow> sv \<Rightarrow> bool"
  and fc_env :: "sv list \<Rightarrow> bool"
  and sc_env :: "sv stk \<Rightarrow> bool" where
  const: "wf_val c (SBool b)"
| cloF: "fc_env h \<Longrightarrow> wf_val First (SAbs h (S0 i) m t r)"
| cloS: "fc_env h \<Longrightarrow> wf_val Second (SAbs h i m t r)"
| hnil: "fc_env []"
| hcons: "wf_val First v \<Longrightarrow> fc_env h \<Longrightarrow> fc_env (v#h)"
| snil: "sc_env []"
| scons: "sc_env st \<Longrightarrow> (\<And>v. v \<in> set fr \<Longrightarrow> wf_val Second v) \<Longrightarrow> sc_env ((fr,i)#st)"

fun stack_split where
  "stack_split [] n = None"
| "stack_split (fr#st) n = (if length (fr#st) = n then Some ([],fr#st)
    else (case stack_split st n of None \<Rightarrow> None | Some (xs,ys) \<Rightarrow> Some (fr#xs,ys)))"

fun teval_stack :: "nat \<Rightarrow> nat \<Rightarrow> sv stk \<Rightarrow> sv list \<Rightarrow> tm \<Rightarrow> cl \<Rightarrow> sv option option \<times> sv stk" where
  "teval_stack 0 lim over h t n = (None,over)"
| "teval_stack (Suc k) lim over h t n = (case stack_split over lim of None \<Rightarrow> (Some None,over)
   | Some (_,st) \<Rightarrow> (case t of
       TTrue \<Rightarrow> (Some (Some (SBool True)),over)
     | TFalse \<Rightarrow> (Some (Some (SBool False)),over)
     | TVar x \<Rightarrow> (case (x,n) of (V Second i, First) \<Rightarrow> (Some None,over)
                      | _ \<Rightarrow> (Some (slookup x h st),over))
     | TAbs m y r \<Rightarrow> (case st of [] \<Rightarrow> (Some None,over)
          | (fr,i)#xs \<Rightarrow> (Some (Some (SAbs h (if n=First then S0 (i+length fr) else Si (length xs)) m y r)),over))
     | TApp ef ex \<Rightarrow> (case teval_stack k lim over h ef Second of
          (None,_) \<Rightarrow> (None,over)
        | (Some None,_) \<Rightarrow> (Some None,over)
        | (Some (Some (SBool b)),_) \<Rightarrow> (Some None,over)
        | (Some (Some (SAbs h2 i m ey r)),st') \<Rightarrow> (if r=Second \<and> n=First then (Some None,over)
          else (case teval_stack k lim st' h ex m of
              (None,_) \<Rightarrow> (None,over) | (Some None,_) \<Rightarrow> (Some None,over)
            | (Some (Some vx),st'') \<Rightarrow> (case get_frame st' i of None \<Rightarrow> (Some None,over)
               | Some fr \<Rightarrow> (let (h',fr') = sextend (sextend (h2,fr) (SAbs h2 i m ey r) Second) vx m;
                                 frames = fr'#st'';
                                 (vr,st''') = teval_stack k (length frames) frames h' ey r
                              in (case (vr,r) of (Some (Some v),Second) \<Rightarrow> (vr,st''') | _ \<Rightarrow> (vr,over)))))))))"

inductive equiv_val :: "sv stk \<Rightarrow> vl \<Rightarrow> sv \<Rightarrow> bool"
  and equiv_env :: "sv stk \<Rightarrow> vl environment \<Rightarrow> sv list \<times> sv frame \<Rightarrow> bool" where
  eqbool: "equiv_val st (VBool b) (SBool b)"
| eqabs: "get_frame st p = Some (fr,i) \<Longrightarrow> equiv_env st (Def h1 h2 i) (h,(fr,i)) \<Longrightarrow>
    equiv_val st (VAbs (Def h1 h2 i) m t r) (SAbs h p m t r)"
| eqenv: "list_all2 (equiv_val st) h1 s1 \<Longrightarrow> list_all2 (equiv_val st) h2 s2 \<Longrightarrow>
    equiv_env st (Def h1 (h2@tailv) (length tailv)) (s1,(s2,length tailv))"

inductive equiv_opt where
  stuck: "equiv_opt st None None"
| val: "equiv_val st v s \<Longrightarrow> equiv_opt st (Some v) (Some s)"
inductive equiv_res where
  timeout: "equiv_res st None None"
| res: "equiv_opt st v s \<Longrightarrow> equiv_res st (Some v) (Some s)"

theorem teval_equiv:
  "teval k en t n = v \<Longrightarrow>
   teval_stack k (length (fr#ls)) (pre @ (fr#ls)) hs t n = (sv,st) \<Longrightarrow>
   equiv_env (fr#ls) en (hs,fr) \<Longrightarrow> fc_env hs \<Longrightarrow> sc_env (pre @ (fr#ls)) \<Longrightarrow> equiv_res st v sv"
  sorry

end
