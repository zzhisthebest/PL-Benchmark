theory Linear_Pi
  imports Main
begin
type_synonym pname = "nat \<times> nat"
datatype dproc = dZero | dBang nat nat nat nat dproc | dPar dproc dproc | dNu nat nat dproc | dInp nat nat nat nat dproc | dOut nat nat nat nat dproc
fun secLabs where
 "secLabs dZero=[]" | "secLabs (dBang a b x y p)=secLabs p" | "secLabs (dInp a b x y p)=secLabs p" | "secLabs (dOut a b x y p)=secLabs p" | "secLabs (dPar p q)=secLabs q @ secLabs p" | "secLabs (dNu h i p)=secLabs p @ [(h,i)]"
definition sl_pos where "sl_pos p = (\<forall>x\<in>set (secLabs p). snd x>0)"
definition mv where "mv y z v = (if y=z then v else y)"
fun pmap :: "dproc \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> dproc" where
 "pmap dZero a b u v=dZero"
| "pmap (dPar p q) a b u v=dPar (pmap p a b u v) (pmap q a b u v)"
| "pmap (dNu h i p) a b u v=dNu h i (pmap p a b u v)"
| "pmap (dBang h i x y p) a b u v = (let r=mv (h,i) (a,b) (u,v); s=(x,y) in dBang (fst r) (snd r) (fst s) (snd s) (pmap p a b u v))"
| "pmap (dInp h i x y p) a b u v = (let r=mv (h,i) (a,b) (u,v); s=(x,y) in dInp (fst r) (snd r) (fst s) (snd s) (pmap p a b u v))"
| "pmap (dOut h i x y p) a b u v = (let r=mv (h,i) (a,b) (u,v); s=mv (x,y) (a,b) (u,v) in dOut (fst r) (snd r) (fst s) (snd s) (pmap p a b u v))"
fun max_lab :: "pname list \<Rightarrow> nat" where "max_lab []=0" | "max_lab ((h,i)#s)=max i (max_lab s)"
fun dep_relabel where "dep_relabel dZero s=dZero" | "dep_relabel (dPar p q) s=dPar (dep_relabel p s) (dep_relabel q s)"
| "dep_relabel (dNu h i p) s=dNu h (i+max_lab s) (pmap (dep_relabel p s) h i h (i+max_lab s))"
| "dep_relabel (dBang h i x y p) s = dBang h i x y (dep_relabel p s)"
| "dep_relabel (dInp h i x y p) s = dInp h i x y (dep_relabel p s)"
| "dep_relabel (dOut h i x y p) s = dOut h i x y (dep_relabel p s)"
datatype pol = EmptyP | InP | OutP | IOP
datatype chan_mode = Lin | Unr
datatype pity = Chan chan_mode pol pity | Top
datatype flag = Hid | Ill | Vis
type_synonym tenv = "(pname \<times> flag \<times> pity) list"
definition isMap :: "tenv \<Rightarrow> bool" where "isMap g=(\<forall>x f t f' t'. (x,f,t)\<in>set g \<and> (x,f',t')\<in>set g \<longrightarrow> f=f' \<and> t=t')"
fun removeEntry :: "pname \<Rightarrow> tenv \<Rightarrow> tenv" where
 "removeEntry n []=[]" | "removeEntry n ((x,f,t)#g)=(if x=n then g else (x,f,t)#removeEntry n g)"
definition typeOf where "typeOf g n t = (\<exists>f. (n,f,t)\<in>set g)"
definition flagOf where "flagOf g n f = (\<exists>t. (n,f,t)\<in>set g)"
fun pol_cup where "pol_cup EmptyP p=p" | "pol_cup IOP p=IOP" | "pol_cup p IOP=IOP" | "pol_cup OutP InP=IOP" | "pol_cup OutP p=OutP" | "pol_cup InP OutP=IOP" | "pol_cup InP p=InP"
inductive pol_plus where "pol_plus EmptyP p p" | "pol_plus p EmptyP p" | "pol_plus InP OutP IOP" | "pol_plus OutP InP IOP"
inductive type_plus where "type_plus Top Top Top"
| "pol_plus p q r \<Longrightarrow> type_plus (Chan Lin p t) (Chan Lin q t) (Chan Lin r t)"
| "type_plus (Chan Unr p t) (Chan Unr q t) (Chan Unr (pol_cup p q) t)"
definition is_unrestricted where "is_unrestricted s=(\<exists>p t. s=Chan Unr p t)"
inductive type_sub where "type_sub t t" | "type_sub (Chan m EmptyP t) (Chan m q t)" | "type_sub (Chan m InP t) (Chan m IOP t)" | "type_sub (Chan m OutP t) (Chan m IOP t)"
definition type_remove where "type_remove t s r=(type_sub s t \<and> type_plus s r t \<and> (is_unrestricted t \<longrightarrow> r=t))"
inductive flag_plus where "flag_plus Hid Ill Hid" | "flag_plus Ill Hid Hid" | "flag_plus Vis Vis Vis" | "flag_plus Ill Ill Ill"
inductive env_split :: "tenv \<Rightarrow> tenv \<Rightarrow> tenv \<Rightarrow> bool" where
  SpNil: "env_split [] [] []"
| SpLin: "isMap g1 \<Longrightarrow>
    isMap g2 \<Longrightarrow>
    isMap g3 \<Longrightarrow>
    flag_plus f h f' \<Longrightarrow>
    pol_plus p q r \<Longrightarrow>
    (n,f,Chan Lin p t)\<in>set g1 \<Longrightarrow>
    (n,h,Chan Lin q t)\<in>set g2 \<Longrightarrow>
    env_split (removeEntry n g1) (removeEntry n g2) (removeEntry n g3) \<Longrightarrow>
    flagOf g3 n f' \<Longrightarrow>
    typeOf g3 n (Chan Lin r t) \<Longrightarrow>
    env_split g1 g2 g3"
| SpUn: "isMap g1 \<Longrightarrow>
    isMap g2 \<Longrightarrow>
    isMap g3 \<Longrightarrow>
    flag_plus f h f' \<Longrightarrow>
    (n,f,Chan Unr p t)\<in>set g1 \<Longrightarrow>
    (n,h,Chan Unr p t)\<in>set g2 \<Longrightarrow>
    env_split (removeEntry n g1) (removeEntry n g2) (removeEntry n g3) \<Longrightarrow>
    flagOf g3 n f' \<Longrightarrow>
    typeOf g3 n (Chan Unr p t) \<Longrightarrow>
    env_split g1 g2 g3"
| SpTop: "isMap g1 \<Longrightarrow>
    isMap g2 \<Longrightarrow>
    isMap g3 \<Longrightarrow>
    flag_plus f h f' \<Longrightarrow>
    (n,f,Top)\<in>set g1 \<Longrightarrow>
    (n,h,Top)\<in>set g2 \<Longrightarrow>
    env_split (removeEntry n g1) (removeEntry n g2) (removeEntry n g3) \<Longrightarrow>
    flagOf g3 n f' \<Longrightarrow>
    typeOf g3 n (Top) \<Longrightarrow>
    env_split g1 g2 g3"
definition domain :: "tenv \<Rightarrow> pname list" where "domain g = map fst g"
definition vis_proj :: "tenv \<Rightarrow> tenv" where "vis_proj g=filter (\<lambda>(x,f,t). f=Vis) g"
definition ill_proj :: "tenv \<Rightarrow> tenv" where "ill_proj g=filter (\<lambda>(x,f,t). f=Ill) g"
inductive consistent :: "tenv \<Rightarrow> bool" where "consistent []"
| "isMap g \<Longrightarrow> typeOf g n Top \<Longrightarrow> consistent (removeEntry n g) \<Longrightarrow> consistent g"
| "isMap g \<Longrightarrow> typeOf g n (Chan Unr p t) \<Longrightarrow> consistent (removeEntry n g) \<Longrightarrow> consistent g"
| "isMap g \<Longrightarrow> typeOf g n (Chan Lin EmptyP t) \<Longrightarrow> consistent (removeEntry n g) \<Longrightarrow> consistent g"
inductive typeCheck :: "tenv \<Rightarrow> dproc \<Rightarrow> bool" where
 TNil: "consistent g \<Longrightarrow> typeCheck g dZero"
| TNew: "isMap g \<Longrightarrow> (n,Hid,t)\<in>set g \<Longrightarrow> typeCheck ((n,Vis,t)#removeEntry n g) p \<Longrightarrow> typeCheck g (dNu (fst n) (snd n) p)"
| TPar: "env_split g1 g2 g \<Longrightarrow> typeCheck g1 p \<Longrightarrow> typeCheck g2 q \<Longrightarrow> typeCheck g (dPar p q)"
| TOutL: "isMap g \<Longrightarrow>
    type_remove (Chan Lin p t) (Chan Lin OutP t) t1 \<Longrightarrow>
    type_remove t' t t2 \<Longrightarrow>
    (u,Vis,Chan Lin p t)\<in>set g \<Longrightarrow>
    (v,Vis,t')\<in>set g \<Longrightarrow>
    typeCheck ((u,Vis,t1)#(v,Vis,t2)#removeEntry v (removeEntry u g)) q \<Longrightarrow>
    typeCheck g (dOut (fst u) (snd u) (fst v) (snd v) q)"
| TOutUn: "isMap g \<Longrightarrow>
    p=IOP \<or> p=OutP \<Longrightarrow>
    type_remove t' t t2 \<Longrightarrow>
    (u,Vis,Chan Unr p t)\<in>set g \<Longrightarrow>
    (v,Vis,t')\<in>set g \<Longrightarrow>
    typeCheck ((v,Vis,t2)#removeEntry v g) q \<Longrightarrow>
    typeCheck g (dOut (fst u) (snd u) (fst v) (snd v) q)"
| TInL: "isMap g \<Longrightarrow>
    type_remove (Chan Lin p t) (Chan Lin InP t) t1 \<Longrightarrow>
    (u,Vis,Chan Lin p t)\<in>set g \<Longrightarrow>
    x \<notin> set (domain g) \<Longrightarrow>
    snd x < max_lab (domain g) \<Longrightarrow>
    typeCheck ((u,Vis,t1)#(x,Vis,t)#removeEntry u g) q \<Longrightarrow>
    typeCheck g (dInp (fst u) (snd u) (fst x) (snd x) q)"
| TInUn: "isMap g \<Longrightarrow>
    p=IOP \<or> p=InP \<Longrightarrow>
    (u,Vis,Chan Unr p t)\<in>set g \<Longrightarrow>
    x \<notin> set (domain g) \<Longrightarrow>
    snd x < max_lab (domain g) \<Longrightarrow>
    typeCheck ((x,Vis,t)#g) q \<Longrightarrow>
    typeCheck g (dInp (fst u) (snd u) (fst x) (snd x) q)"
| TInU: "isMap g \<Longrightarrow>
    p=IOP \<or> p=InP \<Longrightarrow>
    (u,Vis,Chan Unr p t)\<in>set g \<Longrightarrow>
    x \<notin> set (domain g) \<Longrightarrow>
    snd x < max_lab (domain g) \<Longrightarrow>
    consistent (vis_proj g @ ill_proj g) \<Longrightarrow>
    typeCheck ((x,Vis,t)#g) q \<Longrightarrow>
    typeCheck g (dBang (fst u) (snd u) (fst x) (snd x) q)"
end
