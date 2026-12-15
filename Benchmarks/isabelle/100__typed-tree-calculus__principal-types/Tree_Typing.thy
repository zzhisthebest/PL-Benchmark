theory Tree_Typing
  imports Main
begin

datatype tree = Ref string | Node | App tree tree (infixl "\<bullet>" 65)
definition K where "K = Node \<bullet> Node"
definition S1 where "S1 x = Node \<bullet> (Node \<bullet> x)"
definition ident where "ident = S1 K \<bullet> K"

fun occurs :: "string \<Rightarrow> tree \<Rightarrow> bool" where
  "occurs x (Ref y) = (x=y)" | "occurs x Node = False"
| "occurs x (App m n) = (occurs x m \<or> occurs x n)"
fun star :: "string \<Rightarrow> tree \<Rightarrow> tree" where
  "star x (Ref y) = (if x=y then ident else K \<bullet> Ref y)"
| "star x Node = K \<bullet> Node"
| "star x (App m n) = (if occurs x (m \<bullet> n) then S1 (star x m) \<bullet> star x n else K \<bullet> (m \<bullet> n))"

definition wait2 where "wait2 m n x = S1 (S1 (S1 (K \<bullet> m) \<bullet> (K \<bullet> n)) \<bullet> (K \<bullet> x)) \<bullet> ident"
definition omega21 where "omega21 = K \<bullet> (Node \<bullet> (Node \<bullet> ident))"
definition omega22 where "omega22 = star ''w'' (star ''f'' (wait2 (Ref ''w'') (Ref ''w'') (Ref ''f'')))"

datatype dtype = Var nat | Quant dtype | Funty dtype dtype | Leaf | Stem dtype | Fork dtype dtype | Asf dtype

fun program_type :: "tree \<Rightarrow> dtype" where
  "program_type Node = Leaf"
| "program_type (Ref x) = Funty Leaf Leaf"
| "program_type (App x y) = (case program_type x of Leaf \<Rightarrow> Stem (program_type y)
    | Stem t \<Rightarrow> Fork t (program_type y) | _ \<Rightarrow> Funty Leaf Leaf)"

fun lift_rec :: "dtype \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> dtype" where
  "lift_rec (Var i) k n = Var (if k \<le> i then n+i else i)"
| "lift_rec Leaf k n = Leaf"
| "lift_rec (Stem a) k n = Stem (lift_rec a k n)"
| "lift_rec (Fork a b) k n = Fork (lift_rec a k n) (lift_rec b k n)"
| "lift_rec (Funty a b) k n = Funty (lift_rec a k n) (lift_rec b k n)"
| "lift_rec (Quant a) k n = Quant (lift_rec a (Suc k) n)"
| "lift_rec (Asf a) k n = Asf (lift_rec a k n)"
definition lift where "lift n a = lift_rec a 0 n"

fun subst_rec :: "dtype \<Rightarrow> dtype \<Rightarrow> nat \<Rightarrow> dtype" where
  "subst_rec (Var i) b k = (if k < i then Var (i-1) else if k=i then lift k b else Var i)"
| "subst_rec Leaf b k = Leaf"
| "subst_rec (Stem a) b k = Stem (subst_rec a b k)"
| "subst_rec (Fork a c) b k = Fork (subst_rec a b k) (subst_rec c b k)"
| "subst_rec (Funty a c) b k = Funty (subst_rec a b k) (subst_rec c b k)"
| "subst_rec (Quant a) b k = Quant (subst_rec a b (Suc k))"
| "subst_rec (Asf a) b k = Asf (subst_rec a b k)"
definition subst where "subst a b = subst_rec a b 0"

fun quant :: "nat \<Rightarrow> dtype \<Rightarrow> dtype" where
  "quant 0 a = a" | "quant (Suc n) a = quant n (Quant a)"
fun variant :: "bool \<Rightarrow> nat \<Rightarrow> dtype \<Rightarrow> bool" where
  "variant pos k (Var i) = (if k=i then pos else True)"
| "variant pos k (Quant a) = variant pos (Suc k) a"
| "variant pos k (Funty a b) = (variant (\<not>pos) k a \<and> variant pos k b)"
| "variant pos k Leaf = True"
| "variant pos k (Stem a) = variant pos k a"
| "variant pos k (Fork a b) = (variant pos k a \<and> variant pos k b)"
| "variant pos k (Asf a) = variant pos k a"
definition covariant where "covariant ty = variant True 0 ty"

definition omega21_ty where "omega21_ty = program_type omega21"
definition omega22_ty where "omega22_ty = program_type omega22"
definition omega2_ty where "omega2_ty = Fork (Stem omega21_ty) omega22_ty"
definition eval_ty where "eval_ty = quant 1 (Funty (Var 0) (Asf (Var 0)))"
definition eager_ty where "eager_ty = quant 2 (Funty (Funty (Var 0) (Var 1)) (Funty (Var 0) (Var 1)))"
definition bfff_aug where "bfff_aug uty = Fork (Stem (Fork Leaf eval_ty)) (Asf uty)"
definition bffs_aug where "bffs_aug uty = Fork (Stem (Fork Leaf eager_ty)) (bfff_aug uty)"

inductive subtype :: "dtype \<Rightarrow> dtype \<Rightarrow> bool" where
  sub_zero: "subtype ty ty"
| sub_trans: "subtype ty1 ty2 \<Longrightarrow> subtype ty2 ty3 \<Longrightarrow> subtype ty1 ty3"
| sub_stem: "subtype uty1 uty2 \<Longrightarrow> subtype (Stem uty1) (Stem uty2)"
| sub_fork: "subtype uty1 uty2 \<Longrightarrow> subtype vty1 vty2 \<Longrightarrow> subtype (Fork uty1 vty1) (Fork uty2 vty2)"
| sub_asf: "subtype uty1 uty2 \<Longrightarrow> subtype (Asf uty1) (Asf uty2)"
| sub_funty: "subtype uty2 uty1 \<Longrightarrow> subtype vty1 vty2 \<Longrightarrow> subtype (Funty uty1 vty1) (Funty uty2 vty2)"
| sub_quant: "subtype vty1 vty2 \<Longrightarrow> subtype (Quant vty1) (Quant vty2)"
| sub_quant_stem: "subtype (Quant (Stem uty)) (Stem (Quant uty))"
| sub_quant_fork: "subtype (Quant (Fork uty vty)) (Fork (Quant uty) (Quant vty))"
| sub_quant_asf: "subtype (Quant (Asf uty)) (Asf (Quant uty))"
| sub_dist: "subtype (Quant (Funty uty vty)) (Funty (Quant uty) (Quant vty))"
| sub_inst: "subtype (Quant ty) (subst ty u)"
| sub_lift: "subtype ty (Quant (lift 1 ty))"
| sub_leaf_fun: "subtype Leaf (Funty uty (Stem uty))"
| sub_stem_fun: "subtype (Stem uty) (Funty vty (Fork uty vty))"
| sub_fork_leaf: "subtype (Fork Leaf uty) (Funty vty uty)"
| sub_fork_stem: "subtype (Fork (Stem (Funty uty (Funty vty wty))) (Funty uty vty)) (Funty uty wty)"
| sub_fork_fork_leaf: "subtype (Fork (Fork uty vty) wty) (Funty Leaf uty)"
| sub_fork_fork_stem: "subtype (Fork (Fork uty (Funty vty1 vty2)) wty) (Funty (Stem vty1) vty2)"
| sub_fork_fork_fork: "subtype (Fork (Fork uty vty) (Funty wty1 (Funty wty2 wty3))) (Funty (Fork wty1 wty2) wty3)"
| sub_recursion: "subtype omega2_ty (Funty omega2_ty (Funty (Funty (quant k (Funty uty vty)) (quant k (Funty uty vty))) (quant k (Funty uty vty))))"
| sub_tree: "covariant ty \<Longrightarrow> subtype (Fork (Fork (subst ty Leaf) (quant 1 (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0)))))) (quant 2 (Funty (Var 1) (Funty (Var 0) (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0))))) )) (Funty uty (subst ty uty))"
| sub_to_asf: "subtype ty (Asf ty)"
| sub_from_asf: "subtype (Asf (Funty uty vty)) (Funty uty vty)"
| sub_bffs: "subtype (Fork (Stem (bffs_aug uty)) (Asf vty)) (Asf (Fork (Stem uty) vty))"
| sub_bfff: "subtype (Fork (Fork uty (Asf vty)) (bfff_aug wty)) (Asf (Fork (Fork uty vty) wty))"

inductive derive :: "(string \<times> dtype) list \<Rightarrow> tree \<Rightarrow> dtype \<Rightarrow> bool" where
  ref: "map_of g x = Some u \<Longrightarrow> subtype u t \<Longrightarrow> derive g (Ref x) t"
| node: "subtype Leaf u \<Longrightarrow> derive g Node u"
| app: "derive g m (Funty u t) \<Longrightarrow> derive g n u \<Longrightarrow> derive g (m \<bullet> n) t"

end
