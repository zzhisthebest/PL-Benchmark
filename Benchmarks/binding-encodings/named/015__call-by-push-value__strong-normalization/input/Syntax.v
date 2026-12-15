From Stdlib Require Export List PeanoNat.
Import ListNotations.
Definition atom := nat.
(* Each listed binder scopes only its following body. In a pair pattern,
   x is the first component and y, the innermost binder, is the second. *)
Inductive value : Type :=
 | var_value (z:atom)
 | u
 | pair (a:value) (b:value)
 | inj (tag:bool) (a:value)
 | thunk (d:comp)
with comp : Type :=
 | cu
 | force (a:value)
 | lambda (x:atom) (body:comp)
 | app (d:comp) (a:value)
 | tuple (a:comp) (b:comp)
 | ret (a:value)
 | letin (d:comp) (x:atom) (body:comp)
 | proj (tag:bool) (d:comp)
 | caseZ (a:value)
 | caseS (a:value) (x:atom) (arm1:comp) (y:atom) (arm2:comp)
 | caseP (a:value) (x:atom) (y:atom) (body:comp).
Scheme value_induction := Induction for value Sort Prop
with comp_induction := Induction for comp Sort Prop.
Combined Scheme syntax_induction from value_induction,comp_induction.

Fixpoint scoped_value (s:list atom) (e:value) {struct e} : bool := match e with
 | var_value z => existsb (Nat.eqb z) s
 | u => true
 | pair a b => (scoped_value s a) && (scoped_value s b)
 | inj tag a => (scoped_value s a)
 | thunk d => (scoped_comp s d)
 end
with scoped_comp (s:list atom) (e:comp) {struct e} : bool := match e with
 | cu => true
 | force a => (scoped_value s a)
 | lambda x body => (scoped_comp (x :: s) body)
 | app d a => (scoped_comp s d) && (scoped_value s a)
 | tuple a b => (scoped_comp s a) && (scoped_comp s b)
 | ret a => (scoped_value s a)
 | letin d x body => (scoped_comp s d) && (scoped_comp (x :: s) body)
 | proj tag d => (scoped_comp s d)
 | caseZ a => (scoped_value s a)
 | caseS a x arm1 y arm2 => (scoped_value s a) && (scoped_comp (x :: s) arm1) && (scoped_comp (y :: s) arm2)
 | caseP a x y body => (scoped_value s a) && (scoped_comp (y :: x :: s) body)
 end.
Definition computation_in s := {P : comp | scoped_comp s P = true}.
Fixpoint largest_value (e:value) : nat := match e with
 | var_value z => z
 | u => 0
 | pair a b => (Nat.max (largest_value a) (largest_value b))
 | inj tag a => (largest_value a)
 | thunk d => (largest_comp d)
 end
with largest_comp (e:comp) : nat := match e with
 | cu => 0
 | force a => (largest_value a)
 | lambda x body => (Nat.max x (largest_comp body))
 | app d a => (Nat.max (largest_comp d) (largest_value a))
 | tuple a b => (Nat.max (largest_comp a) (largest_comp b))
 | ret a => (largest_value a)
 | letin d x body => (Nat.max (Nat.max (largest_comp d) x) (largest_comp body))
 | proj tag d => (largest_comp d)
 | caseZ a => (largest_value a)
 | caseS a x arm1 y arm2 => (Nat.max (Nat.max (Nat.max (Nat.max (largest_value a) x) (largest_comp arm1)) y) (largest_comp arm2))
 | caseP a x y body => (Nat.max (Nat.max (Nat.max (largest_value a) x) y) (largest_comp body))
 end.
Fixpoint walk_value (next:atom) (f:atom -> value) (e:value) {struct e} : value := match e with
 | var_value z => f z
 | u => u
 | pair a b => pair (walk_value next f a) (walk_value next f b)
 | inj tag a => inj tag (walk_value next f a)
 | thunk d => thunk (walk_comp next f d)
 end
with walk_comp (next:atom) (f:atom -> value) (e:comp) {struct e} : comp := match e with
 | cu => cu
 | force a => force (walk_value next f a)
 | lambda x body => lambda next (walk_comp (S (next)) (fun z => if Nat.eqb x z then var_value next else f z) body)
 | app d a => app (walk_comp next f d) (walk_value next f a)
 | tuple a b => tuple (walk_comp next f a) (walk_comp next f b)
 | ret a => ret (walk_value next f a)
 | letin d x body => letin (walk_comp next f d) next (walk_comp (S (next)) (fun z => if Nat.eqb x z then var_value next else f z) body)
 | proj tag d => proj tag (walk_comp next f d)
 | caseZ a => caseZ (walk_value next f a)
 | caseS a x arm1 y arm2 => caseS (walk_value next f a) next (walk_comp (S (next)) (fun z => if Nat.eqb x z then var_value next else f z) arm1) next (walk_comp (S (next)) (fun z => if Nat.eqb y z then var_value next else f z) arm2)
 | caseP a x y body => caseP (walk_value next f a) next (S (next)) (walk_comp (S (S (next))) (fun z => if Nat.eqb y z then var_value (S (next)) else (fun z => if Nat.eqb x z then var_value next else f z) z) body)
 end.

Definition one_sub (x:atom) (v:value) (body:comp) :=
 walk_comp (S (Nat.max x (Nat.max (largest_value v) (largest_comp body))))
   (fun z=>if Nat.eqb z x then v else var_value z) body.
Definition pair_sub (x y:atom) (a b:value) (body:comp) :=
 walk_comp (S (Nat.max (Nat.max x y)
     (Nat.max (Nat.max (largest_value a) (largest_value b)) (largest_comp body))))
   (fun z=>if Nat.eqb z y then b else if Nat.eqb z x then a else var_value z) body.

(* Compare representatives without treating alpha-conversion as a step. *)
Fixpoint position x (s:list atom) : option nat := match s with
 | nil=>None | p::tl=> if Nat.eqb x p then Some 0 else option_map S (position x tl) end.
Definition same_name l r x y := match position x l,position y r with
 | Some i,Some j=>i=j | None,None=>x=y | _,_=>False end.
Fixpoint same_value (l r:list atom) (e other:value) {struct e} : Prop := match e,other with
 | var_value z, var_value z' => same_name l r z z'
 | u, u => True
 | pair a b, pair a' b' => same_value l r a a' /\ same_value l r b b'
 | inj tag a, inj tag' a' => tag = tag' /\ same_value l r a a'
 | thunk d, thunk d' => same_comp l r d d'
 | _,_=>False end
with same_comp (l r:list atom) (e other:comp) {struct e} : Prop := match e,other with
 | cu, cu => True
 | force a, force a' => same_value l r a a'
 | lambda x body, lambda x' body' => same_comp (x :: l) (x' :: r) body body'
 | app d a, app d' a' => same_comp l r d d' /\ same_value l r a a'
 | tuple a b, tuple a' b' => same_comp l r a a' /\ same_comp l r b b'
 | ret a, ret a' => same_value l r a a'
 | letin d x body, letin d' x' body' => same_comp l r d d' /\ same_comp (x :: l) (x' :: r) body body'
 | proj tag d, proj tag' d' => tag = tag' /\ same_comp l r d d'
 | caseZ a, caseZ a' => same_value l r a a'
 | caseS a x arm1 y arm2, caseS a' x' arm1' y' arm2' => same_value l r a a' /\ same_comp (x :: l) (x' :: r) arm1 arm1' /\ same_comp (y :: l) (y' :: r) arm2 arm2'
 | caseP a x y body, caseP a' x' y' body' => same_value l r a a' /\ same_comp (y :: x :: l) (y' :: x' :: r) body body'
 | _,_=>False end.

Definition alphaV := same_value nil nil.
Definition alphaC := same_comp nil nil.
