theory P4_Expression
  imports Main "HOL.Bit_Operations"
begin
unbundle bit_operations_syntax
datatype pos_width = PW nat
fun width where "width (PW n)=Suc n"
fun add_width where "add_width (PW n) k=PW (n+k)"
datatype ptype = TBool | TVarBit nat | TBit nat | TInt pos_width | TError | TArray nat ptype | TStruct bool "ptype list" | TVar nat
datatype una = BNot | BitNot | UMinus | IsValid | SetValidity bool
datatype binop = Plus | PlusSat | Minus | MinusSat | Times | Shl | Shr | Le | Ge | Lt | Gt | Eq | NotEq | BitAnd | BitXor | BitOr | Cat | BoolAnd | BoolOr
datatype lkind = StructK | ArrayK ptype | HeaderK bool
datatype expr = EBool bool | EVarBit nat nat int | EBit nat int | EInt pos_width int | EVar ptype string nat | ESlice pos_width pos_width expr | ECast ptype expr | EUop ptype una expr | EBop ptype binop expr expr | ELists lkind "expr list" | EIndex ptype expr expr | EMember ptype nat expr | EError string
datatype pval = VBool bool | VBit nat int | VInt pos_width int | VVarBit nat nat int | VLists lkind "pval list" | VError string
definition modulus :: "nat \<Rightarrow> int" where "modulus w=2^w"
definition ubound where "ubound w x=(0\<le>x \<and> x<modulus w)"
definition sbound where "sbound w x=(-modulus (width w-1)\<le>x \<and> x<modulus (width w-1))"
definition umod where "umod w x=x mod modulus w"
definition smod where "smod w x=(let m=umod (width w) x in if m<modulus (width w-1) then m else m-modulus (width w))"
definition usat where "usat w x=min (modulus w-1) (max 0 x)"
definition ssat where "ssat w x=min (modulus (width w-1)-1) (max (-modulus (width w-1)) x)"
definition shift_l :: "int \<Rightarrow> int \<Rightarrow> int" where "shift_l x y=(if y<0 then x div modulus (nat (-y)) else x*modulus (nat y))"
definition shift_r where "shift_r x y=shift_l x (-y)"
definition concat_bits where "concat_bits w x y=x*modulus w + umod w y"
fun le_bits :: "nat \<Rightarrow> int \<Rightarrow> bool list" where "le_bits 0 x=[]" | "le_bits (Suc w) x=odd x # le_bits w (x div 2)"
fun slice_aux where
 "slice_aux [] l h acc=acc"
| "slice_aux (x#xs) (Suc l) (Suc h) acc=slice_aux xs l h acc"
| "slice_aux (x#xs) 0 (Suc h) acc=slice_aux xs 0 h (x#acc)"
| "slice_aux (x#xs) 0 0 acc=x#acc"
| "slice_aux (x#xs) (Suc l) 0 acc=acc"
definition sliced where "sliced hi lo w x=(let bs=slice_aux (le_bits w x) (width lo) (width hi) [] in VBit (length bs) (foldl (\<lambda>n b. 2*n+(if b then 1 else 0)) 0 bs))"
fun slice_val where "slice_val hi lo (VBit w n)=Some (sliced hi lo w n)" | "slice_val hi lo (VInt w n)=Some (sliced hi lo (width w) n)" | "slice_val hi lo v=None"
fun eval_una where
 "eval_una BNot (VBool b)=Some (VBool (\<not>b))"
| "eval_una BitNot (VBit w x)=Some (VBit w (umod w (modulus w-1-x)))"
| "eval_una BitNot (VInt w x)=Some (VInt w (smod w (-(x+1))))"
| "eval_una UMinus (VBit w x)=Some (VBit w (umod w (-x)))"
| "eval_una UMinus (VInt w x)=Some (VInt w (smod w (-x)))"
| "eval_una IsValid (VLists (HeaderK b) vs)=Some (VBool b)"
| "eval_una (SetValidity b) (VLists k vs)=Some (VLists (HeaderK b) vs)"
| "eval_una opn v=None"
definition eval_bin where
 "eval_bin opn leftval rightval = (case (opn,leftval,rightval) of
    (Eq, v, w) \<Rightarrow> Some (VBool (v=w))
  | (NotEq, v, w) \<Rightarrow> Some (VBool (v\<noteq>w))
  | (Plus, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (x+y)))
  | (PlusSat, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (usat w (x+y)))
  | (Minus, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (x-y)))
  | (MinusSat, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (usat w (x-y)))
  | (Times, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (x*y)))
  | (Shl, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (shift_l x y)))
  | (Shr, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (shift_r x y)))
  | (BitAnd, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (x AND y)))
  | (BitXor, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (x XOR y)))
  | (BitOr, VBit w x, VBit k y) \<Rightarrow> Some (VBit w (umod w (x OR y)))
  | (Le, VBit w x, VBit k y) \<Rightarrow> Some (VBool (x\<le>y))
  | (Ge, VBit w x, VBit k y) \<Rightarrow> Some (VBool (y\<le>x))
  | (Lt, VBit w x, VBit k y) \<Rightarrow> Some (VBool (x<y))
  | (Gt, VBit w x, VBit k y) \<Rightarrow> Some (VBool (y<x))
  | (Plus, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (smod w (x+y)))
  | (PlusSat, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (ssat w (x+y)))
  | (Minus, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (smod w (x-y)))
  | (MinusSat, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (ssat w (x-y)))
  | (Times, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (smod w (x*y)))
  | (Shl, VInt w x, VBit k y) \<Rightarrow> Some (VInt w (smod w (shift_l x y)))
  | (Shr, VInt w x, VBit k y) \<Rightarrow> Some (VInt w (smod w (shift_r x y)))
  | (BitAnd, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (smod w (x AND y)))
  | (BitXor, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (smod w (x XOR y)))
  | (BitOr, VInt w x, VInt k y) \<Rightarrow> Some (VInt w (smod w (x OR y)))
  | (Le, VInt w x, VInt k y) \<Rightarrow> Some (VBool (x\<le>y))
  | (Ge, VInt w x, VInt k y) \<Rightarrow> Some (VBool (y\<le>x))
  | (Lt, VInt w x, VInt k y) \<Rightarrow> Some (VBool (x<y))
  | (Gt, VInt w x, VInt k y) \<Rightarrow> Some (VBool (y<x))
  | (BoolAnd, VBool x, VBool y) \<Rightarrow> Some (VBool (x \<and> y))
  | (BoolOr, VBool x, VBool y) \<Rightarrow> Some (VBool (x \<or> y))
  | (Cat, VBit w x, VBit k y) \<Rightarrow> Some (VBit (w+k) (umod (w+k) (concat_bits k x y)))
  | (Cat, VBit w x, VInt k y) \<Rightarrow> Some (VBit (w+width k) (umod (w+width k) (concat_bits (width k) x y)))
  | (Cat, VInt w x, VInt k y) \<Rightarrow> Some (VInt (add_width w (width k)) (smod (add_width w (width k)) (concat_bits (width k) x y)))
  | (Cat, VInt w x, VBit k y) \<Rightarrow> Some (if k=0 then VInt w x else VInt (add_width w k) (smod (add_width w k) (concat_bits k x y)))
  | _ \<Rightarrow> None)"
fun eval_cast where
 "eval_cast (TBit w) (VBool b)=(if w=1 then Some (VBit 1 (if b then 1 else 0)) else None)"
| "eval_cast TBool (VBit w x)=(if w=1 then Some (VBool (x\<noteq>0)) else None)"
| "eval_cast (TBit w) (VInt k x)=Some (VBit w (umod w x))"
| "eval_cast (TInt w) (VBit k x)=Some (VInt w (smod w x))"
| "eval_cast (TBit w) (VBit k x)=Some (VBit w (umod w x))"
| "eval_cast (TInt w) (VInt k x)=Some (VInt w (smod w x))"
| "eval_cast (TStruct False ts) (VLists (HeaderK b) vs)=Some (VLists StructK vs)"
| "eval_cast t v=None"
end
