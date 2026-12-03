Require Export NamedContext.
From Stdlib Require Import List Arith.
Import ListNotations.

(* Pair left and right binders, nearest first. A free name can only compare
   to itself, and only if neither occurrence has been shadowed. *)
Fixpoint same_var (rho : list (name * name)) (x y : name) : bool :=
  match rho with
  | [] => Nat.eqb x y
  | (l,r)::rest =>
    if Nat.eqb x l then Nat.eqb y r
    else if Nat.eqb y r then false else same_var rest x y
  end.

(* The extension label binds the subject of the explicit substitution, not
   the image. A weakening removes one binder; it may uncover an older
   occurrence with exactly the same printed name. *)
Fixpoint paired_subject (rho : list (name * name)) (f : sub) (g : sub) {struct f}
  : list (name * name) :=
  match f,g with
  | identity,identity => rho
  | weaken,weaken => tl rho
  | compose f1 f2,compose g1 g2 => paired_subject (paired_subject rho f2 g2) f1 g1
  | extend f' x _,extend g' y _ => (x,y)::paired_subject rho f' g'
  | _,_ => [] (* only used after alpha_sub checks the constructors *)
  end.

Fixpoint alpha (rho : list (name * name)) (e f : exp) {struct e} : Prop :=
 match e,f with
 | typ i,typ j => i=j
 | nat_type,nat_type | zero,zero => True
 | var x,var y => same_var rho x y = true
 | succ M,succ N | fst_tm M,fst_tm N | snd_tm M,snd_tm N => alpha rho M N
 | NamedSurface.app M A,NamedSurface.app N B | refl_tm M A,refl_tm N B => alpha rho M N /\ alpha rho A B
 | fn A x B,fn C y D | pi A x B,pi C y D | sigma A x B,sigma C y D =>
      alpha rho A C /\ alpha ((x,y)::rho) B D
 | pair M A N x B,pair M' A' N' y B' =>
      alpha rho M M' /\ alpha rho A A' /\ alpha rho N N' /\ alpha ((x,y)::rho) B B'
 | eq_ty A M N,eq_ty B U V => alpha rho A B /\ alpha rho M U /\ alpha rho N V
 | natrec x A Z p h step M,natrec y B Z' p' h' step' M' =>
      alpha ((x,y)::rho) A B /\ alpha rho Z Z' /\
      alpha ((h,h')::(p,p')::rho) step step' /\ alpha rho M M'
 | eqrec A x y q B b BR U V M,eqrec A' x' y' q' B' b' BR' U' V' M' =>
      alpha rho A A' /\ alpha ((q,q')::(y,y')::(x,x')::rho) B B' /\
      alpha ((b,b')::rho) BR BR' /\ alpha rho U U' /\ alpha rho V V' /\ alpha rho M M'
 | explicit M s,explicit N t => alpha_sub rho s t /\ alpha (paired_subject rho s t) M N
 | _,_ => False
 end
with alpha_sub (rho : list (name * name)) (s t : sub) {struct s} : Prop :=
 match s,t with
 | identity,identity | weaken,weaken => True
 | extend f _ M,extend g _ N => alpha_sub rho f g /\ alpha rho M N
 | compose f a,compose g b => alpha_sub rho a b /\ alpha_sub (paired_subject rho a b) f g
 | _,_ => False
 end.
