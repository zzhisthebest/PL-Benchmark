theory Task
  imports "HOL-Library.Finite_Map"
begin

datatype expr = Val lockval | Var string | Fun string expr | App expr expr | UnitE | PairE expr expr | LetPair expr expr | SumE nat expr | MatchSum expr "expr list" | ForkBarrier expr | NewLock expr | ForkLock expr expr | Acquire expr | Release expr expr | Wait expr | Drop expr
and lockval = FunV string expr | UnitV | PairV lockval lockval | SumV nat lockval | BarrierV nat | LockV nat
datatype linearity = Lin | Unr
datatype lockstate = Opened | Closed
datatype ownership = Owner | Client
type_synonym lockcap = "ownership \<times> lockstate"
inductive ownership_split where
  "ownership_split Owner Client Owner" | "ownership_split Owner Owner Client" | "ownership_split Client Client Client"
inductive state_split where
  "state_split Opened Closed Opened" | "state_split Opened Opened Closed" | "state_split Closed Closed Closed"
definition lockcap_split :: "lockcap \<Rightarrow> lockcap \<Rightarrow> lockcap \<Rightarrow> bool" where
  "lockcap_split l a b \<longleftrightarrow> ownership_split (fst l) (fst a) (fst b) \<and> state_split (snd l) (snd a) (snd b)"

codatatype lty = FunT linearity lty lty | UnitT | PairT lty lty | SumT "lty list" | LockT lockcap lty
coinductive unr where
  "unr (FunT Unr a b)" | "unr UnitT" | "unr a \<Longrightarrow> unr b \<Longrightarrow> unr (PairT a b)" | "(\<forall>a\<in>set ts. unr a) \<Longrightarrow> unr (SumT ts)"

type_synonym env = "(string,lty) fmap"
definition env_unr where "env_unr g \<longleftrightarrow> (\<forall>x t. fmlookup g x = Some t \<longrightarrow> unr t)"
definition disj where "disj g h \<longleftrightarrow> (\<forall>x a b. fmlookup g x = Some a \<longrightarrow> fmlookup h x = Some b \<longrightarrow> a = b \<and> unr a)"
definition env_split where "env_split g a b \<longleftrightarrow> g = b ++\<^sub>f a \<and> disj a b"
definition env_bind where "env_bind h x t g \<longleftrightarrow> h = fmupd x t g \<and> (\<forall>u. fmlookup g x = Some u \<longrightarrow> unr u)"
definition env_var where "env_var g x t \<longleftrightarrow> (\<exists>h. g = fmupd x t h \<and> env_unr h)"

inductive typed :: "env \<Rightarrow> expr \<Rightarrow> lty \<Rightarrow> bool" where
  "env_var g x t \<Longrightarrow> typed g (Var x) t"
| "env_bind h x a g \<Longrightarrow> (l = Unr \<longrightarrow> env_unr g) \<Longrightarrow> typed h e b \<Longrightarrow> typed g (Fun x e) (FunT l a b)"
| "env_split g h j \<Longrightarrow> typed h e (FunT l a b) \<Longrightarrow> typed j f a \<Longrightarrow> typed g (App e f) b"
| "env_unr g \<Longrightarrow> typed g UnitE UnitT"
| "env_split g h j \<Longrightarrow> typed h e a \<Longrightarrow> typed j f b \<Longrightarrow> typed g (PairE e f) (PairT a b)"
| "env_split g h j \<Longrightarrow> typed h e (PairT a b) \<Longrightarrow> typed j f (FunT Lin a (FunT Lin b t)) \<Longrightarrow> typed g (LetPair e f) t"
| "i < length ts \<Longrightarrow> typed g e (ts ! i) \<Longrightarrow> typed g (SumE i e) (SumT ts)"
| "env_split g h j \<Longrightarrow> (ts = [] \<longrightarrow> env_unr j) \<Longrightarrow> typed h e (SumT ts) \<Longrightarrow> length es = length ts \<Longrightarrow> (\<forall>i<length ts. typed j (es ! i) (FunT Lin (ts ! i) t)) \<Longrightarrow> typed g (MatchSum e es) t"
| "typed g e (FunT Lin (FunT Lin b a) UnitT) \<Longrightarrow> typed g (ForkBarrier e) (FunT Lin a b)"
| "typed g e t \<Longrightarrow> typed g (NewLock e) (LockT (Owner,Closed) t)"
| "env_split g h j \<Longrightarrow> lockcap_split l m n \<Longrightarrow> typed h e (LockT l t) \<Longrightarrow> typed j f (FunT Lin (LockT m t) UnitT) \<Longrightarrow> typed g (ForkLock e f) (LockT n t)"
| "typed g e (LockT (o',Closed) t) \<Longrightarrow> typed g (Acquire e) (PairT (LockT (o',Opened) t) t)"
| "env_split g h j \<Longrightarrow> typed h e (LockT (o',Opened) t) \<Longrightarrow> typed j f t \<Longrightarrow> typed g (Release e f) (LockT (o',Closed) t)"
| "typed g e (LockT (Owner,Closed) t) \<Longrightarrow> typed g (Wait e) t"
| "typed g e (LockT (Client,Closed) t) \<Longrightarrow> typed g (Drop e) UnitT"

primrec subst :: "string \<Rightarrow> lockval \<Rightarrow> expr \<Rightarrow> expr" where
  "subst x a (Val v) = Val v"
| "subst x a (Var y) = (if x = y then Val a else Var y)"
| "subst x a (Fun y e) = Fun y (if x = y then e else subst x a e)"
| "subst x a (App e f) = App (subst x a e) (subst x a f)"
| "subst x a (UnitE) = UnitE"
| "subst x a (PairE e f) = PairE (subst x a e) (subst x a f)"
| "subst x a (LetPair e f) = LetPair (subst x a e) (subst x a f)"
| "subst x a (SumE i e) = SumE i (subst x a e)"
| "subst x a (MatchSum e es) = MatchSum (subst x a e) (map (subst x a) es)"
| "subst x a (ForkBarrier e) = ForkBarrier (subst x a e)"
| "subst x a (NewLock e) = NewLock (subst x a e)"
| "subst x a (ForkLock e f) = ForkLock (subst x a e) (subst x a f)"
| "subst x a (Acquire e) = Acquire (subst x a e)"
| "subst x a (Release e f) = Release (subst x a e) (subst x a f)"
| "subst x a (Wait e) = Wait (subst x a e)"
| "subst x a (Drop e) = Drop (subst x a e)"

inductive pure_step where
  "pure_step (Fun x e) (Val (FunV x e))"
| "pure_step (App (Val (FunV x e)) (Val v)) (subst x v e)"
| "pure_step UnitE (Val UnitV)"
| "pure_step (PairE (Val v) (Val w)) (Val (PairV v w))"
| "pure_step (LetPair (Val (PairV v w)) e) (App (App e (Val v)) (Val w))"
| "pure_step (SumE i (Val v)) (Val (SumV i v))"
| "i < length es \<Longrightarrow> pure_step (MatchSum (Val (SumV i v)) es) (App (es ! i) (Val v))"

inductive ctx1 :: "(expr \<Rightarrow> expr) \<Rightarrow> bool" where
  "ctx1 (\<lambda>x. App x e)"
| "ctx1 (\<lambda>x. App e x)"
| "ctx1 (\<lambda>x. PairE x e)"
| "ctx1 (\<lambda>x. PairE e x)"
| "ctx1 (\<lambda>x. LetPair x e)"
| "ctx1 (\<lambda>x. SumE i x)"
| "ctx1 (\<lambda>x. MatchSum x es)"
| "ctx1 (\<lambda>x. ForkBarrier x)"
| "ctx1 (\<lambda>x. NewLock x)"
| "ctx1 (\<lambda>x. ForkLock x e)"
| "ctx1 (\<lambda>x. ForkLock e x)"
| "ctx1 (\<lambda>x. Acquire x)"
| "ctx1 (\<lambda>x. Release x e)"
| "ctx1 (\<lambda>x. Release e x)"
| "ctx1 (\<lambda>x. Wait x)"
| "ctx1 (\<lambda>x. Drop x)"
inductive ctx where "ctx id" | "ctx1 k \<Longrightarrow> ctx h \<Longrightarrow> ctx (k \<circ> h)"

datatype obj = Thread expr | Barrier | Lock nat "lockval option"
type_synonym cfg = "(nat,obj) fmap"
inductive local_step :: "nat \<Rightarrow> cfg \<Rightarrow> cfg \<Rightarrow> bool" where
  "ctx k \<Longrightarrow> pure_step e f \<Longrightarrow> local_step i (fmupd i (Thread (k (e))) fmempty) (fmupd i (Thread (k (f))) fmempty)"
| "local_step i (fmupd i (Thread (Val UnitV)) fmempty) fmempty"
| "i \<noteq> j \<Longrightarrow> i \<noteq> n \<Longrightarrow> j \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step i (fmupd i (Thread (k (ForkBarrier (Val v)))) fmempty) (fmupd i (Thread (k (Val (BarrierV n)))) (fmupd j (Thread (App (Val v) (Val (BarrierV n)))) (fmupd n (Barrier) fmempty)))"
| "i \<noteq> j \<Longrightarrow> i \<noteq> n \<Longrightarrow> j \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> ctx h \<Longrightarrow> local_step n (fmupd i (Thread (k (App (Val (BarrierV n)) (Val v)))) (fmupd j (Thread (h (App (Val (BarrierV n)) (Val w)))) (fmupd n (Barrier) fmempty))) (fmupd i (Thread (k (Val w))) (fmupd j (Thread (h (Val v))) fmempty))"
| "i \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step i (fmupd i (Thread (k (NewLock (Val v)))) fmempty) (fmupd i (Thread (k (Val (LockV n)))) (fmupd n (Lock 0 (Some v)) fmempty))"
| "i \<noteq> j \<Longrightarrow> i \<noteq> n \<Longrightarrow> j \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step n (fmupd i (Thread (k (ForkLock (Val (LockV n)) (Val v)))) (fmupd n (Lock c z) fmempty)) (fmupd i (Thread (k (Val (LockV n)))) (fmupd j (Thread (App (Val v) (Val (LockV n)))) (fmupd n (Lock (Suc c) z) fmempty)))"
| "i \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step n (fmupd i (Thread (k (Acquire (Val (LockV n))))) (fmupd n (Lock c (Some v)) fmempty)) (fmupd i (Thread (k (Val (PairV (LockV n) v)))) (fmupd n (Lock c None) fmempty))"
| "i \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step n (fmupd i (Thread (k (Release (Val (LockV n)) (Val v)))) (fmupd n (Lock c None) fmempty)) (fmupd i (Thread (k (Val (LockV n)))) (fmupd n (Lock c (Some v)) fmempty))"
| "i \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step n (fmupd i (Thread (k (Wait (Val (LockV n))))) (fmupd n (Lock 0 (Some v)) fmempty)) (fmupd i (Thread (k (Val v))) fmempty)"
| "i \<noteq> n \<Longrightarrow> ctx k \<Longrightarrow> local_step n (fmupd i (Thread (k (Drop (Val (LockV n))))) (fmupd n (Lock (Suc c) z) fmempty)) (fmupd i (Thread (k (Val UnitV))) (fmupd n (Lock c z) fmempty))"
inductive step where
  "(\<forall>x. fmlookup a x = None \<or> fmlookup f x = None) \<Longrightarrow> (\<forall>x. fmlookup b x = None \<or> fmlookup f x = None) \<Longrightarrow> local_step i a b \<Longrightarrow> step i (f ++\<^sub>f a) (f ++\<^sub>f b)"
definition steps where "steps = rtranclp (\<lambda>a b. \<exists>i. step i a b)"

primrec expr_refs :: "expr \<Rightarrow> nat set" and val_refs :: "lockval \<Rightarrow> nat set" where
  "expr_refs (Val v) = val_refs v"
| "expr_refs (Var y) = {}"
| "expr_refs (Fun y e) = expr_refs e"
| "expr_refs (App e f) = expr_refs e \<union> expr_refs f"
| "expr_refs (UnitE) = {}"
| "expr_refs (PairE e f) = expr_refs e \<union> expr_refs f"
| "expr_refs (LetPair e f) = expr_refs e \<union> expr_refs f"
| "expr_refs (SumE i e) = expr_refs e"
| "expr_refs (MatchSum e es) = expr_refs e \<union> \<Union>(set (map expr_refs es))"
| "expr_refs (ForkBarrier e) = expr_refs e"
| "expr_refs (NewLock e) = expr_refs e"
| "expr_refs (ForkLock e f) = expr_refs e \<union> expr_refs f"
| "expr_refs (Acquire e) = expr_refs e"
| "expr_refs (Release e f) = expr_refs e \<union> expr_refs f"
| "expr_refs (Wait e) = expr_refs e"
| "expr_refs (Drop e) = expr_refs e"
| "val_refs (FunV x e) = expr_refs e"
| "val_refs UnitV = {}"
| "val_refs (PairV v w) = val_refs v \<union> val_refs w"
| "val_refs (SumV i v) = val_refs v"
| "val_refs (BarrierV i) = {i}"
| "val_refs (LockV i) = {i}"

fun obj_refs where
  "obj_refs (Thread e) = expr_refs e" | "obj_refs Barrier = {}"
| "obj_refs (Lock c None) = {}" | "obj_refs (Lock c (Some v)) = val_refs v"

inductive expr_head_waiting where
  "expr_head_waiting (App (Val (BarrierV j)) (Val v)) j"
| "expr_head_waiting (ForkLock (Val (LockV j)) (Val v)) j"
| "expr_head_waiting (Acquire (Val (LockV j))) j"
| "expr_head_waiting (Release (Val (LockV j)) (Val v)) j"
| "expr_head_waiting (Wait (Val (LockV j))) j"
| "expr_head_waiting (Drop (Val (LockV j))) j"
definition expr_waiting where "expr_waiting e j \<longleftrightarrow> (\<exists>k e'. ctx k \<and> e = k e' \<and> expr_head_waiting e' j)"
definition waiting where "waiting r i j \<longleftrightarrow>
  (\<exists>e. fmlookup r i = Some (Thread e) \<and> expr_waiting e j) \<or>
  (\<exists>y. fmlookup r j = Some y \<and> i \<in> obj_refs y \<and> (\<forall>e. y = Thread e \<longrightarrow> \<not> expr_waiting e i))"
definition can_step where "can_step r i \<longleftrightarrow> (\<exists>s. step i r s)"
definition inactive where "inactive r i \<longleftrightarrow> fmlookup r i = None"
inductive reachable for r where
  "can_step r i \<Longrightarrow> reachable r i" | "waiting r i j \<Longrightarrow> reachable r j \<Longrightarrow> reachable r i"
definition fully_reachable where "fully_reachable r \<longleftrightarrow> (\<forall>i. inactive r i \<or> reachable r i)"

theorem typed_full_reachability:
  "typed fmempty e UnitT \<Longrightarrow> steps (fmupd 0 (Thread e) fmempty) r \<Longrightarrow> fully_reachable r"
  sorry

end
