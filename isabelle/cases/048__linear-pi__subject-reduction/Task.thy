theory Task
  imports Linear_Pi
begin
datatype action = aIn nat nat nat nat | aOut nat nat nat nat | aTau nat nat
fun in_b :: "pname \<Rightarrow> tenv \<Rightarrow> ((flag \<times> pity) \<times> bool)" where
 "in_b a []=((Ill,Top),False)"
| "in_b a ((b,f,t)#g)=(if a=b then ((f,t),True) else in_b a g)"
fun newEntries :: "tenv \<Rightarrow> pname list \<Rightarrow> nat \<Rightarrow> tenv" where
 "newEntries g [] m=[]"
| "newEntries g ((u,v)#xs) m=(if snd (in_b (u,v) g) then newEntries g xs m else
   (let ft=fst (in_b (u,v-m) g) in ((u,v),fst ft,snd ft)#newEntries g xs m))"
fun notHidden where
 "notHidden c d (aIn a b x y)=((a,b)\<noteq>(c,d) \<and> (x,y)\<noteq>(c,d))"
| "notHidden c d (aOut a b x y)=((a,b)\<noteq>(c,d) \<and> (x,y)\<noteq>(c,d))"
| "notHidden c d (aTau a b)=True"
abbreviation entry_in where "entry_in x g \<equiv> x\<in>set g"
inductive lts :: "tenv \<Rightarrow> dproc \<Rightarrow> action \<Rightarrow> tenv \<Rightarrow> dproc \<Rightarrow> bool" where
L_parL: "distinct (domain g) \<Longrightarrow> lts g p1 a g' p2  \<Longrightarrow> lts g (dPar p1 q) a g' (dPar p2 q)"
| L_lOut: "distinct (domain g) \<Longrightarrow>
    type_remove t1 t t2 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Lin OutP t) g \<Longrightarrow>
    entry_in ((b1, b2), Vis, t1) g \<Longrightarrow>
    lts g (dOut a1 a2 b1 b2 p) (aOut a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, t2) # (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p"
| L_uOut: "distinct (domain g) \<Longrightarrow>
    pl = OutP \<or> pl = IOP \<Longrightarrow>
    type_remove t1 t t2 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr pl t) g \<Longrightarrow>
    entry_in ((b1, b2), Vis, t1) g \<Longrightarrow>
    lts g (dOut a1 a2 b1 b2 p) (aOut a1 a2 b1 b2) (((b1, b2), Vis, t2) # removeEntry (b1, b2) g) p"
| L_lIn: "distinct (domain g) \<Longrightarrow>
    type_plus t1 t t2\<Longrightarrow> f \<noteq> Hid \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Lin InP t) g \<Longrightarrow>
    entry_in ((b1, b2), f, t1) g \<Longrightarrow>
    lts g (dInp a1 a2 x1 x2 p) (aIn a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, t2) # (removeEntry (a1, a2) (removeEntry (b1, b2) g))) (pmap p x1 x2 b1 b2)"
| L_uIn: "distinct (domain g) \<Longrightarrow>
    pl = InP \<or> pl = IOP \<Longrightarrow>
    type_plus t1 t t2 \<Longrightarrow>
    f \<noteq> Hid \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr pl t) g \<Longrightarrow>
    entry_in ((b1, b2), f, t1) g \<Longrightarrow>
    lts g (dInp a1 a2 x1 x2 p) (aIn a1 a2 b1 b2) (((b1, b2), Vis, t2) # removeEntry (b1, b2) g) (pmap p x1 x2 b1 b2)"
| L_uRin: "distinct (domain g) \<Longrightarrow>
    pl = InP \<or> pl = IOP \<Longrightarrow>
    type_plus t1 t t2 \<Longrightarrow>
    f \<noteq> Hid \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr pl t) g \<Longrightarrow>
    entry_in ((b1, b2), f, t1) g \<Longrightarrow>
    q = dep_relabel p (domain g) \<Longrightarrow>
    lts g (dBang a1 a2 x1 x2 p) (aIn a1 a2 b1 b2) ((newEntries g (secLabs q) (max_lab (domain g))) @ (((b1, b2), Vis, t2) # removeEntry (b1, b2) g)) (dPar (pmap p x1 x2 b1 b2) (dBang a1 a2 x1 x2 q))"
| L_lcomL: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (a1, a2) (removeEntry (b1, b2) g) \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Lin IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin OutP t) # ((b1, b2), Vis, s) # g0) p1 (aOut a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin InP t) # ((b1, b2), Vis, s1) # g0) q1 (aIn a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s) # g0) q2 \<Longrightarrow>
    lts g (dPar p1 q1) (aTau a1 a2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s) # g0) (dPar p2 q2)"
| L_lclsL: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (a1, a2) (removeEntry (b1, b2) g) \<Longrightarrow>
    g3 = (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Hid, s) # g0) \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Lin IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Hid, s) g \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin OutP t) # ((b1, b2), Hid, s) # g0) p1 (aOut a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin InP t) # ((b1, b2), Ill, s1) # g0) q1 (aIn a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s) # g0) q2 \<Longrightarrow>
    lts g (dPar p1 q1) (aTau a1 a2) g3 (dNu b1 b2 (dPar p2 q2))"
| L_ucomL: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (b1, b2) g \<Longrightarrow>
    g' = ((b1, b2), Vis, s1) # g0 \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g \<Longrightarrow>
    lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts g' q1 (aIn a1 a2 b1 b2) g3 q2 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g3 \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g3 \<Longrightarrow>
    lts g (dPar p1 q1) (aTau a1 a2) g3 (dPar p2 q2)"
| L_uclsL: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (b1, b2) g \<Longrightarrow>
    g' = ((b1, b2), Ill, s1) # g0 \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Hid, s) g \<Longrightarrow>
    lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts g' q1 (aIn a1 a2 b1 b2) g3 q2 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g3 \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g3 \<Longrightarrow>
    lts g (dPar p1 q1) (aTau a1 a2) (((b1, b2), Hid, s) # removeEntry (b1, b2) g3) (dNu b1 b2 (dPar p2 q2))"
| L_open: "distinct (domain g) \<Longrightarrow>
    entry_in ((b1, b2), Hid, t) g \<Longrightarrow>
    lts (((b1, b2), Vis, t) # removeEntry (b1, b2) g) p (aOut a1 a2 b1 b2) g' p' \<Longrightarrow>
    lts g (dNu b1 b2 p) (aOut a1 a2 b1 b2) g' p'"
| L_hide: "distinct (domain g) \<Longrightarrow>
    lts (h1 @ ((b1,b2), Vis, t) # h2) p a (h' @ ((b1,b2), Vis, t') # h'') p' \<Longrightarrow>
    notHidden b1 b2 a \<Longrightarrow>
    g = h1 @ ((b1,b2), Hid, t) # h2 \<Longrightarrow>
    lts g (dNu b1 b2 p) a (h' @ ((b1,b2), Hid, t') # h'') (dNu b1 b2 p')"
| L_parR: "distinct (domain g) \<Longrightarrow> lts g p1 a g' p2  \<Longrightarrow> lts g (dPar q p1) a g' (dPar q p2)"
| L_lcomR: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (a1, a2) (removeEntry (b1, b2) g) \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Lin IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin OutP t) # ((b1, b2), Vis, s) # g0) p1 (aOut a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin InP t) # ((b1, b2), Vis, s1) # g0) q1 (aIn a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s) # g0) q2 \<Longrightarrow>
    lts g (dPar q1 p1) (aTau a1 a2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s) # g0) (dPar q2 p2)"
| L_lclsR: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (a1, a2) (removeEntry (b1, b2) g) \<Longrightarrow>
    g3 = (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Hid, s) # g0) \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Lin IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Hid, s) g \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin OutP t) # ((b1, b2), Hid, s) # g0) p1 (aOut a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts (((a1, a2), Vis, Chan Lin InP t) # ((b1, b2), Ill, s1) # g0) q1 (aIn a1 a2 b1 b2) (((a1, a2), Vis, Chan Lin EmptyP t) # ((b1, b2), Vis, s) # g0) q2 \<Longrightarrow>
    lts g (dPar q1 p1) (aTau a1 a2) g3 (dNu b1 b2 (dPar q2 p2))"
| L_ucomR: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (b1, b2) g \<Longrightarrow>
    g' = ((b1, b2), Vis, s1) # g0 \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g \<Longrightarrow>
    lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts g' q1 (aIn a1 a2 b1 b2) g3 q2 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g3 \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g3 \<Longrightarrow>
    lts g (dPar q1 p1) (aTau a1 a2) g3 (dPar q2 p2)"
| L_uclsR: "distinct (domain g) \<Longrightarrow>
    g0 = removeEntry (b1, b2) g \<Longrightarrow>
    g' = ((b1, b2), Ill, s1) # g0 \<Longrightarrow>
    type_remove s t s1 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g \<Longrightarrow>
    entry_in ((b1, b2), Hid, s) g \<Longrightarrow>
    lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), Vis, s1) # g0) p2 \<Longrightarrow>
    lts g' q1 (aIn a1 a2 b1 b2) g3 q2 \<Longrightarrow>
    entry_in ((a1, a2), Vis, Chan Unr IOP t) g3 \<Longrightarrow>
    entry_in ((b1, b2), Vis, s) g3 \<Longrightarrow>
    lts g (dPar q1 p1) (aTau a1 a2) (((b1, b2), Hid, s) # removeEntry (b1, b2) g3) (dNu b1 b2 (dPar q2 p2))"
theorem sr:
 "isMap g \<Longrightarrow> isMap g' \<Longrightarrow> distinct (domain g) \<Longrightarrow> sl_pos p \<Longrightarrow> typeCheck g p \<Longrightarrow> lts g p a g' p' \<Longrightarrow> typeCheck g' p'"
  sorry
end
