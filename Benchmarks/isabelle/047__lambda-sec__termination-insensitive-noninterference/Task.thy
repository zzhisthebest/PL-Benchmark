theory Task
  imports Sec_Types
begin
fun binop_type :: "binop \<Rightarrow> 'a sty" where
 "binop_type Add=TNat" | "binop_type Sub=TNat" | "binop_type Mult=TNat" | "binop_type Eq=TBool" | "binop_type Le=TBool" | "binop_type Lt=TBool"
context security_lattice
begin
inductive subtype :: "'a sty \<Rightarrow> 'a sty \<Rightarrow> bool" and secsubtype :: "'a secty \<Rightarrow> 'a secty \<Rightarrow> bool" where
  TSubRefl: "subtype t t"
| TSubTrans: "subtype t u \<Longrightarrow> subtype u v \<Longrightarrow> subtype t v"
| TArrowSub: "secsubtype a' a \<Longrightarrow> secsubtype b b' \<Longrightarrow> flowsto q p \<Longrightarrow> subtype (TArrow p a b) (TArrow q a' b')"
| TForallSub: "flowsto q p \<Longrightarrow> secsubtype a b \<Longrightarrow> subtype (TForall p a) (TForall q b)"
| TLForallSub: "flowsto q p \<Longrightarrow> secsubtype a b \<Longrightarrow> subtype (TLForall p a) (TLForall q b)"
| TProdSub: "secsubtype a a' \<Longrightarrow> secsubtype b b' \<Longrightarrow> subtype (TProd a b) (TProd a' b')"
| TSumSub: "secsubtype a a' \<Longrightarrow> secsubtype b b' \<Longrightarrow> subtype (TSum a b) (TSum a' b')"
| TRecSub: "secsubtype (tinst_sec a (TRec a)) (tinst_sec b (TRec b)) \<Longrightarrow> subtype (TRec a) (TRec b)"
| TSubsec: "flowsto l m \<Longrightarrow> subtype t u \<Longrightarrow> secsubtype (TSec l t) (TSec m u)"
fun type_flowsto where "type_flowsto (TSec k t) l = flowsto l k"
inductive typed :: "'a secty list \<Rightarrow> 'a lab \<Rightarrow> expr \<Rightarrow> 'a secty \<Rightarrow> bool" where
  Unit_typed: "typed g pc EUnit (TSec (LLabel low) TUnit)"
| Bool_typed: "typed g pc (EBool b) (TSec (LLabel low) TBool)"
| Nat_typed: "typed g pc (ENat n) (TSec (LLabel low) TNat)"
| Var_typed: "x<length g \<Longrightarrow> g!x=t \<Longrightarrow> typed g pc (EVar x) t"
| Lam_typed: "typed (a#g) k e b \<Longrightarrow> typed g pc (ELam e) (TSec (LLabel low) (TArrow k a b))"
| BinOp_typed: "typed g pc e (TSec l TNat) \<Longrightarrow> typed g pc f (TSec m TNat) \<Longrightarrow> typed g pc (EBinOp opn e f) (TSec (LJoin l m) (binop_type opn))"
| App_typed: "typed g pc e (TSec l (TArrow k a b)) \<Longrightarrow> typed g pc f a \<Longrightarrow> type_flowsto b l \<Longrightarrow> flowsto (LJoin pc l) k \<Longrightarrow> typed g pc (EApp e f) b"
| LetIn_typed: "typed g pc e a \<Longrightarrow> typed (a#g) pc f b \<Longrightarrow> typed g pc (ELetIn e f) b"
| Seq_typed: "typed g pc e a \<Longrightarrow> typed g pc f b \<Longrightarrow> typed g pc (ESeq e f) b"
| TLam_typed: "typed (map (ts_sec (TVar \<circ> Suc)) g) k e a \<Longrightarrow> typed g pc (ETLam e) (TSec (LLabel low) (TForall k a))"
| TApp_typed: "flowsto (LJoin pc l) k \<Longrightarrow> type_flowsto (tinst_sec a t) l \<Longrightarrow> typed g pc e (TSec l (TForall k a)) \<Longrightarrow> typed g pc (ETApp e) (tinst_sec a t)"
| TLLam_typed: "typed (map (ls_sec (LVar \<circ> Suc)) g) k e a \<Longrightarrow> typed g pc (ETLLam e) (TSec (LLabel low) (TLForall k a))"
| TLApp_typed: "flowsto (LJoin pc l) (linst k u) \<Longrightarrow> type_flowsto (linst_sec a u) l \<Longrightarrow> typed g pc e (TSec l (TLForall k a)) \<Longrightarrow> typed g pc (ETLApp e) (linst_sec a u)"
| Cond_typed: "typed g pc e (TSec l TBool) \<Longrightarrow> typed g (LJoin pc l) f a \<Longrightarrow> typed g (LJoin pc l) h a \<Longrightarrow> type_flowsto a l \<Longrightarrow> typed g pc (EIf e f h) a"
| Pair_typed: "typed g pc e a \<Longrightarrow> typed g pc f b \<Longrightarrow> typed g pc (EPair e f) (TSec (LLabel low) (TProd a b))"
| Proj1_typed: "typed g pc e (TSec l (TProd a b)) \<Longrightarrow> type_flowsto a l \<Longrightarrow> typed g pc (EProj1 e) a"
| Proj2_typed: "typed g pc e (TSec l (TProd a b)) \<Longrightarrow> type_flowsto b l \<Longrightarrow> typed g pc (EProj2 e) b"
| InjL_typed: "typed g pc e a \<Longrightarrow> typed g pc (EInjL e) (TSec (LLabel low) (TSum a b))"
| InjR_typed: "typed g pc e b \<Longrightarrow> typed g pc (EInjR e) (TSec (LLabel low) (TSum a b))"
| Case_typed: "typed g pc e (TSec l (TSum a b)) \<Longrightarrow> typed (a#g) (LJoin pc l) f t \<Longrightarrow> typed (b#g) (LJoin pc l) h t \<Longrightarrow> type_flowsto t l \<Longrightarrow> typed g pc (ECase e f h) t"
| Alloc_typed: "typed g pc e a \<Longrightarrow> type_flowsto a pc \<Longrightarrow> typed g pc (EAlloc e) (TSec (LLabel low) (TRef a))"
| Store_typed: "typed g pc e (TSec l (TRef a)) \<Longrightarrow> typed g pc f a \<Longrightarrow> type_flowsto a (LJoin pc l) \<Longrightarrow> typed g pc (EStore e f) (TSec (LLabel low) TUnit)"
| Load_typed: "typed g pc e (TSec l (TRef a)) \<Longrightarrow> secsubtype a b \<Longrightarrow> type_flowsto b l \<Longrightarrow> typed g pc (ELoad e) b"
| TPack: "typed g pc e (tinst_sec a t) \<Longrightarrow> typed g pc (EPack e) (TSec (LLabel low) (TExist a))"
| TUnpack: "type_flowsto b l \<Longrightarrow> typed g pc e (TSec l (TExist a)) \<Longrightarrow> typed (a#map (ts_sec (TVar \<circ> Suc)) g) (LJoin pc l) f (ts_sec (TVar \<circ> Suc) b) \<Longrightarrow> typed g pc (EUnpack e f) b"
| TFold: "typed g pc e (tinst_sec a (TRec a)) \<Longrightarrow> typed g pc (EFold e) (TSec (LLabel low) (TRec a))"
| TUnfold: "type_flowsto (tinst_sec a (TRec a)) l \<Longrightarrow> typed g pc e (TSec l (TRec a)) \<Longrightarrow> typed g pc (EUnfold e) (tinst_sec a (TRec a))"
| Sub_typed: "typed g q e a \<Longrightarrow> flowsto pc q \<Longrightarrow> secsubtype a b \<Longrightarrow> typed g pc e b"
theorem soundness_tini:
  "\<not> order_l hi observer \<Longrightarrow> order_l lo observer \<Longrightarrow>
   typed [TSec (LLabel hi) TBool] (LLabel lo) e (TSec (LLabel lo) TBool) \<Longrightarrow>
   typed [] (LLabel lo) (of_val v1) (TSec (LLabel hi) TBool) \<Longrightarrow>
   typed [] (LLabel lo) (of_val v2) (TSec (LLabel hi) TBool) \<Longrightarrow>
   ((\<exists>h. rtranclp pstep (inst e (of_val v1),fmempty) (of_val w1,h)) \<and>
    (\<exists>h. rtranclp pstep (inst e (of_val v2),fmempty) (of_val w2,h))) \<Longrightarrow> w1=w2"
  sorry
end
end
