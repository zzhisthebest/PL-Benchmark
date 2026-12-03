Require Export NominalContext.
From Stdlib Require Import List Arith.
Import ListNotations.

Definition ceiling := fold_right Nat.max 0.
Fixpoint max_atom (e : exp) : nat :=
 match e with
 | typ _ | nat_type | zero => 0 | var x => x
 | succ M | fst_tm M | snd_tm M => max_atom M
 | fn A x B | pi A x B | sigma A x B => ceiling [max_atom A;x;max_atom B]
 | NominalSurface.app M N | refl_tm M N => Nat.max (max_atom M) (max_atom N)
 | eq_ty A M N => ceiling [max_atom A;max_atom M;max_atom N]
 | pair M A N x B => ceiling [max_atom M;max_atom A;max_atom N;x;max_atom B]
 | natrec x A Z p h k n => ceiling [x;max_atom A;max_atom Z;p;h;max_atom k;max_atom n]
 | eqrec A x y q B b br M N k => ceiling [max_atom A;x;y;q;max_atom B;b;max_atom br;
                                           max_atom M;max_atom N;max_atom k]
 | explicit M s => Nat.max (max_atom M) (max_sub_atom s)
 end
with max_sub_atom (s : sub) : nat :=
 match s with
 | identity | weaken => 0 | compose f g => Nat.max (max_sub_atom f) (max_sub_atom g)
 | extend f x M => ceiling [max_sub_atom f;x;max_atom M]
 end.

Definition swap (a b x : name) := if Nat.eqb x a then b else if Nat.eqb x b then a else x.
Definition perm := list (name * name).
Fixpoint act (p : perm) (x : name) :=
 match p with [] => x | (a,b)::rest => swap a b (act rest x) end.

(* Each binder opens BOTH bodies at the same fresh atom. The stack retains
   older permutations because the explicit Wk operator goes out of scope. *)
Definition frames := list (perm * perm).
Definition current (r : frames) : perm * perm := hd ([],[]) r.
Definition open_frame base (r : frames) x y : frames :=
 let '(l,p) := current r in
 let z := base + length r in
 (((act l x,z)::l, (act p y,z)::p)::r).
Fixpoint subject_frames base (rho : frames) (f g : sub) {struct f} : frames :=
 match f,g with
 | identity,identity => rho | weaken,weaken => tl rho
 | compose a b,compose c d => subject_frames base (subject_frames base rho b d) a c
 | extend a x _,extend b y _ => open_frame base (subject_frames base rho a b) x y
 | _,_ => []
 end.
Fixpoint alpha_at (base : nat) (rho : frames) (e f : exp) {struct e} : Prop :=
 match e,f with
 | typ i,typ j => i=j
 | nat_type,nat_type | zero,zero => True
 | var x,var y => act (fst (current rho)) x = act (snd (current rho)) y
 | succ M,succ N | fst_tm M,fst_tm N | snd_tm M,snd_tm N => alpha_at base rho M N
 | NominalSurface.app M A,NominalSurface.app N B | refl_tm M A,refl_tm N B => alpha_at base rho M N /\ alpha_at base rho A B
 | fn A x B,fn C y D | pi A x B,pi C y D | sigma A x B,sigma C y D =>
      alpha_at base rho A C /\ alpha_at base (open_frame base rho x y) B D
 | pair M A N x B,pair M' A' N' y B' =>
      alpha_at base rho M M' /\ alpha_at base rho A A' /\ alpha_at base rho N N' /\ alpha_at base (open_frame base rho x y) B B'
 | eq_ty A M N,eq_ty B U V => alpha_at base rho A B /\ alpha_at base rho M U /\ alpha_at base rho N V
 | natrec x A Z p h step M,natrec y B Z' p' h' step' M' =>
      alpha_at base (open_frame base rho x y) A B /\ alpha_at base rho Z Z' /\
      alpha_at base (open_frame base (open_frame base rho p p') h h') step step' /\ alpha_at base rho M M'
 | eqrec A x y q B b BR U V M,eqrec A' x' y' q' B' b' BR' U' V' M' =>
      alpha_at base rho A A' /\ alpha_at base (open_frame base (open_frame base (open_frame base rho x x') y y') q q') B B' /\
      alpha_at base (open_frame base rho b b') BR BR' /\ alpha_at base rho U U' /\ alpha_at base rho V V' /\ alpha_at base rho M M'
 | explicit M s,explicit N t => sub_at base rho s t /\ alpha_at base (subject_frames base rho s t) M N
 | _,_ => False
 end
with sub_at (base : nat) (rho : frames) (s t : sub) {struct s} : Prop :=
 match s,t with
 | identity,identity | weaken,weaken => True
 | extend f _ M,extend g _ N => sub_at base rho f g /\ alpha_at base rho M N
 | compose f a,compose g b => sub_at base rho a b /\ sub_at base (subject_frames base rho a b) f g
 | _,_ => False
 end.

Definition nominal_alpha (e f : exp) := alpha_at (S (Nat.max (max_atom e) (max_atom f))) [] e f.
