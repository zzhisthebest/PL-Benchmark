theory Typing
imports Runtime
begin

codatatype lty = UnitT | VoidT | NatT | PairT lty lty | SumT lty lty | SumNT "lty list" | FunT lty lty | UFunT lty lty | ChanT sess
and sess = SendT nat "(lty \<times> sess) list" | RecvT nat "(lty \<times> sess) list" | EndT
coinductive teq :: "lty \<Rightarrow> lty \<Rightarrow> bool" and seqv :: "sess \<Rightarrow> sess \<Rightarrow> bool" where
  "teq UnitT UnitT" | "teq VoidT VoidT" | "teq NatT NatT"
| "teq a c \<Longrightarrow> teq b d \<Longrightarrow> teq (PairT a b) (PairT c d)"
| "teq a c \<Longrightarrow> teq b d \<Longrightarrow> teq (SumT a b) (SumT c d)"
| "list_all2 teq xs ys \<Longrightarrow> teq (SumNT xs) (SumNT ys)"
| "teq a c \<Longrightarrow> teq b d \<Longrightarrow> teq (FunT a b) (FunT c d)"
| "teq a c \<Longrightarrow> teq b d \<Longrightarrow> teq (UFunT a b) (UFunT c d)"
| "seqv a b \<Longrightarrow> teq (ChanT a) (ChanT b)"
| "seqv EndT EndT"
| "list_all2 (\<lambda>x y. teq (fst x) (fst y) \<and> seqv (snd x) (snd y)) xs ys \<Longrightarrow> seqv (SendT p xs) (SendT p ys)"
| "list_all2 (\<lambda>x y. teq (fst x) (fst y) \<and> seqv (snd x) (snd y)) xs ys \<Longrightarrow> seqv (RecvT p xs) (RecvT p ys)"

primcorec relabelT where
  "relabelT f t = (case t of EndT \<Rightarrow> EndT | SendT p xs \<Rightarrow> SendT (f p) (map (map_prod id (relabelT f)) xs) | RecvT p xs \<Rightarrow> RecvT (f p) (map (map_prod id (relabelT f)) xs))"

coinductive unrestricted where
  "unrestricted NatT" | "unrestricted UnitT" | "unrestricted VoidT" | "unrestricted (UFunT a b)"
| "unrestricted a \<Longrightarrow> unrestricted b \<Longrightarrow> unrestricted (PairT a b)"
| "unrestricted a \<Longrightarrow> unrestricted b \<Longrightarrow> unrestricted (SumT a b)"
| "(\<forall>a\<in>set xs. unrestricted a) \<Longrightarrow> unrestricted (SumNT xs)"
type_synonym env = "(string,lty) fmap"
definition disj_env :: "env \<Rightarrow> env \<Rightarrow> bool" where
  "disj_env g h \<longleftrightarrow> (\<forall>x a b. fmlookup g x = Some a \<longrightarrow> fmlookup h x = Some b \<longrightarrow> teq a b \<and> unrestricted a)"
definition env_unr where "env_unr g \<longleftrightarrow> (\<forall>x a. fmlookup g x = Some a \<longrightarrow> unrestricted a)"
definition disj_union where "disj_union g gs \<longleftrightarrow>
  (\<forall>i<length gs. \<forall>j<length gs. i \<noteq> j \<longrightarrow> disj_env (gs!i) (gs!j)) \<and>
  (\<forall>h\<in>set gs. \<forall>x t. rel_option teq (fmlookup h x) (Some t) \<longrightarrow> rel_option teq (fmlookup g x) (Some t)) \<and>
  (\<forall>x t. rel_option teq (fmlookup g x) (Some t) \<longrightarrow> (\<exists>h\<in>set gs. rel_option teq (fmlookup h x) (Some t)))"

type_synonym tbufs = "(nat,nat,nat \<times> lty) bufs"
definition can_progress where "can_progress b ss \<longleftrightarrow> (\<exists>q s. fmlookup ss q = Some s \<and> (case s of RecvT p xs \<Rightarrow> popq p q b \<noteq> None | _ \<Rightarrow> True))"
definition buf_empty where "buf_empty b p \<longleftrightarrow> (\<forall>m q vs. fmlookup b p = Some m \<longrightarrow> fmlookup m q = Some vs \<longrightarrow> vs = [])"
definition is_present where "is_present p q b \<longleftrightarrow> (\<exists>m. fmlookup b q = Some m \<and> fmlookup m p \<noteq> None)"
coinductive sbufs_typed :: "tbufs \<Rightarrow> (nat,sess) fmap \<Rightarrow> bool" where
  "(\<forall>p q xs i. i < length xs \<longrightarrow> fmlookup ss p = Some (SendT q xs) \<longrightarrow> is_present p q b \<and> sbufs_typed (push p q (i,fst (xs!i)) b) (fmupd p (snd (xs!i)) ss)) \<Longrightarrow>
   (\<forall>p q xs i t b'. fmlookup ss q = Some (RecvT p xs) \<longrightarrow> popq p q b = Some ((i,t),b') \<longrightarrow> i < length xs \<and> t = fst (xs!i) \<and> sbufs_typed b' (fmupd q (snd (xs!i)) ss)) \<Longrightarrow>
   (\<forall>p. fmlookup ss p = Some EndT \<longrightarrow> buf_empty b p \<and> sbufs_typed (fmdrop p b) (fmdrop p ss)) \<Longrightarrow>
   (b = fmempty \<or> can_progress b ss) \<Longrightarrow> fmdom b = fmdom ss \<Longrightarrow> sbufs_typed b ss"
definition consistent where "consistent ss \<longleftrightarrow> sbufs_typed (init_chans (length ss)) (finmap ss)"

inductive typed :: "env \<Rightarrow> expr \<Rightarrow> lty \<Rightarrow> bool" where
  "env_unr g \<Longrightarrow> typed g (Val UnitV) UnitT"
| "env_unr g \<Longrightarrow> typed g (Val (NatV n)) NatT"
| "fmlookup g x = None \<Longrightarrow> env_unr g \<Longrightarrow> teq t u \<Longrightarrow> typed (fmupd x t g) (Var x) u"
| "disj_env g h \<Longrightarrow> typed g e a \<Longrightarrow> typed h f b \<Longrightarrow> typed (fmadd h g) (PairE e f) (PairT a b)"
| "disj_env g h \<Longrightarrow> typed g e (FunT a b) \<Longrightarrow> typed h f a \<Longrightarrow> typed (fmadd h g) (App e f) b"
| "disj_env g h \<Longrightarrow> typed g e (UFunT a b) \<Longrightarrow> typed h f a \<Longrightarrow> typed (fmadd h g) (UApp e f) b"
| "fmlookup g x = None \<Longrightarrow> typed (fmupd x a g) e b \<Longrightarrow> typed g (Lam x e) (FunT a b)"
| "fmlookup g x = None \<Longrightarrow> env_unr g \<Longrightarrow> typed (fmupd x a g) e b \<Longrightarrow> typed g (ULam x e) (UFunT a b)"
| "disj_env g h \<Longrightarrow> i < length xs \<Longrightarrow> typed g e (ChanT (SendT p xs)) \<Longrightarrow> typed h f (fst (xs!i)) \<Longrightarrow> typed (fmadd h g) (Send p e i f) (ChanT (snd (xs!i)))"
| "typed g e (ChanT (RecvT p xs)) \<Longrightarrow> typed g (Recv p e) (SumNT (map (\<lambda>x. PairT (ChanT (snd x)) (fst x)) xs))"
| "disj_env g h \<Longrightarrow> fmlookup h x = None \<Longrightarrow> typed g e a \<Longrightarrow> typed (fmupd x a h) f b \<Longrightarrow> typed (fmadd h g) (LetE x e f) b"
| "disj_env g h \<Longrightarrow> typed g e UnitT \<Longrightarrow> typed h f t \<Longrightarrow> typed (fmadd h g) (LetUnit e f) t"
| "disj_env g h \<Longrightarrow> x \<noteq> y \<Longrightarrow> fmlookup h x = None \<Longrightarrow> fmlookup h y = None \<Longrightarrow> typed g e (PairT a b) \<Longrightarrow> typed (fmupd y b (fmupd x a h)) f t \<Longrightarrow> typed (fmadd h g) (LetProd x y e f) t"
| "typed g e VoidT \<Longrightarrow> typed g (MatchVoid e) t"
| "disj_env g h \<Longrightarrow> fmlookup h x = None \<Longrightarrow> typed g e (SumT a b) \<Longrightarrow> typed (fmupd x a h) l t \<Longrightarrow> typed (fmupd x b h) r t \<Longrightarrow> typed (fmadd h g) (MatchSum e x l r) t"
| "i < length ts \<Longrightarrow> typed g e (ts!i) \<Longrightarrow> typed g (InjN i e) (SumNT ts)"
| "disj_env g h \<Longrightarrow> length fs = length ts \<Longrightarrow> (ts = [] \<longrightarrow> h = fmempty) \<Longrightarrow> typed g e (SumNT ts) \<Longrightarrow> (\<forall>i<length ts. typed h (fs!i) (FunT (ts!i) t)) \<Longrightarrow> typed (fmadd h g) (MatchSumN e fs) t"
| "disj_env g h \<Longrightarrow> typed g e NatT \<Longrightarrow> typed h f t \<Longrightarrow> typed h j t \<Longrightarrow> typed (fmadd h g) (IfE e f j) t"
| "length gs = length fs \<Longrightarrow> length ss = Suc (length fs) \<Longrightarrow> consistent ss \<Longrightarrow> disj_union g gs \<Longrightarrow> (\<forall>i<length fs. typed (gs!i) (fs!i) (FunT (ChanT (ss!Suc i)) UnitT)) \<Longrightarrow> typed g (Spawn fs) (ChanT (ss!0))"
| "typed g e (ChanT EndT) \<Longrightarrow> typed g (Close e) UnitT"
| "typed g e (ChanT (relabelT f s)) \<Longrightarrow> typed g (Relabel f e) (ChanT s)"
| "teq t u \<Longrightarrow> typed g e t \<Longrightarrow> typed g e u"

end
