namespace LinearPi

abbrev Key := Nat × Nat
inductive Proc where
  | dZero
  | dBang (x y z w : Nat) (p : Proc)
  | dPar (p q : Proc)
  | dNu (h i : Nat) (p : Proc)
  | dInp (x y z w : Nat) (p : Proc)
  | dOut (x y z w : Nat) (p : Proc)
open Proc

def secLabs : Proc → List Key
  | dZero => []
  | dBang _ _ _ _ p | dInp _ _ _ _ p | dOut _ _ _ _ p => secLabs p
  | dPar p q => secLabs q ++ secLabs p
  | dNu h i p => secLabs p ++ [(h,i)]
def sl_pos (p : Proc) := ∀ a b : Nat, (a,b) ∈ secLabs p → 0 < b
def mv (y z v : Key) := if y = z then v else y
def pmap (p : Proc) (z1 z2 v1 v2 : Nat) : Proc :=
  let m := fun a b => mv (a,b) (z1,z2) (v1,v2)
  match p with
  | dZero => dZero
  | dBang a b c d p => dBang (m a b).1 (m a b).2 c d (pmap p z1 z2 v1 v2)
  | dInp a b c d p => dInp (m a b).1 (m a b).2 c d (pmap p z1 z2 v1 v2)
  | dOut a b c d p => dOut (m a b).1 (m a b).2 (m c d).1 (m c d).2 (pmap p z1 z2 v1 v2)
  | dPar p q => dPar (pmap p z1 z2 v1 v2) (pmap q z1 z2 v1 v2)
  | dNu h i p => dNu h i (pmap p z1 z2 v1 v2)

def maxLabel : List Key → Nat
  | [] => 0
  | (_,i)::xs => max i (maxLabel xs)
def dep_relabel (p : Proc) (s : List Key) (h : s.Nodup) : Proc :=
  match p with
  | dZero => dZero
  | dBang a b c d p => dBang a b c d (dep_relabel p s h)
  | dInp a b c d p => dInp a b c d (dep_relabel p s h)
  | dOut a b c d p => dOut a b c d (dep_relabel p s h)
  | dPar p q => dPar (dep_relabel p s h) (dep_relabel q s h)
  | dNu a i p => dNu a (i+maxLabel s) (pmap (dep_relabel p s h) a i a (i+maxLabel s))

inductive Pol where | empty | inp | out | io
inductive Mode where | lin | un
inductive PiType where | Chan (m : Mode) (p : Pol) (t : PiType) | Top
inductive Flag where | hid | ill | vis
open Pol Mode PiType Flag
abbrev Entry := Key × Flag × PiType
abbrev Env := List Entry
def isMap (g : Env) := ∀ x f t f' t', (x,f,t) ∈ g ∧ (x,f',t') ∈ g → f = f' ∧ t = t'
def removeEntry (k : Key) : Env → Env
  | [] => []
  | e::es => if e.1 = k then es else e::removeEntry k es
def typeOf (g : Env) (k : Key) (t : PiType) := ∃ f, (k,f,t) ∈ g
def flagOf (g : Env) (k : Key) (f : Flag) := ∃ t, (k,f,t) ∈ g
def pol_cup (a b : Pol) : Pol :=
  match a with
  | empty => b
  | io => io
  | inp => match b with | out | io => io | inp | empty => inp
  | out => match b with | inp | io => io | out | empty => out
inductive pol_plus : Pol → Pol → Pol → Prop where
  | left : pol_plus empty p p
  | right : pol_plus p empty p
  | inOut : pol_plus inp out io
  | outIn : pol_plus out inp io
inductive type_plus : PiType → PiType → PiType → Prop where
  | top : type_plus Top Top Top
  | linear : pol_plus p q r → type_plus (Chan lin p t) (Chan lin q t) (Chan lin r t)
  | unrestricted : type_plus (Chan un p t) (Chan un q t) (Chan un (pol_cup p q) t)
inductive type_sub : PiType → PiType → Prop where
  | refl : type_sub t t
  | emptyP : type_sub (Chan m empty t) (Chan m q t)
  | inpP : type_sub (Chan m inp t) (Chan m io t)
  | outP : type_sub (Chan m out t) (Chan m io t)
def type_remove (t s r : PiType) :=
  type_sub s t ∧ type_plus s r t ∧ ((∃ p u, t = Chan un p u) → r = t)
inductive flag_plus : Flag → Flag → Flag → Prop where
  | hi : flag_plus hid ill hid
  | ih : flag_plus ill hid hid
  | vv : flag_plus vis vis vis
  | ii : flag_plus ill ill ill

def domain (g : Env) := g.map Prod.fst
def vis_proj (g : Env) := g.filter fun e => match e.2.1 with | vis => true | hid | ill => false
def ill_proj (g : Env) := g.filter fun e => match e.2.1 with | ill => true | vis | hid => false
def inside {α} (x : α) (xs : List α) := x ∈ xs

inductive tEnv_split : (g1 g2 g3 : Env) → isMap g1 → isMap g2 → isMap g3 → Prop where
  | SpNil {g1 g2 g3 : Env} {pf1 : isMap g1} {pf2 : isMap g2} {pf3 : isMap g3} : g1 = [] →
      g2 = [] →
      g3 = [] →
      tEnv_split g1 g2 g3 pf1 pf2 pf3
  | SpLin {g1 g2 g3 : Env} {pf1 : isMap g1} {pf2 : isMap g2} {pf3 : isMap g3} {n f f' g p q p' t g''' pf' pf'' pf'''} : flag_plus f g f' →
      pol_plus p q p' →
      inside (n, f, Chan lin p t) g1 →
      inside (n, g, Chan lin q t) g2 →
      tEnv_split (removeEntry n g1) (removeEntry n g2) g''' pf' pf'' pf''' →
      removeEntry n g3 = g''' →
      flagOf g3 n f' →
      typeOf g3 n (Chan lin p' t) →
      tEnv_split g1 g2 g3 pf1 pf2 pf3
  | SpUn {g1 g2 g3 : Env} {pf1 : isMap g1} {pf2 : isMap g2} {pf3 : isMap g3} {n f f' g p t g''' pf' pf'' pf'''} : flag_plus f g f' →
      inside (n, f, Chan un p t) g1 →
      inside (n, g, Chan un p t) g2 →
      tEnv_split (removeEntry n g1) (removeEntry n g2) g''' pf' pf'' pf''' →
      removeEntry n g3 = g''' →
      flagOf g3 n f' →
      typeOf g3 n (Chan un p t) →
      tEnv_split g1 g2 g3 pf1 pf2 pf3
  | SpTop {g1 g2 g3 : Env} {pf1 : isMap g1} {pf2 : isMap g2} {pf3 : isMap g3} {n f f' g g''' pf' pf'' pf'''} : flag_plus f g f' →
      inside (n, f, Top) g1 →
      inside (n, g, Top) g2 →
      tEnv_split (removeEntry n g1) (removeEntry n g2) g''' pf' pf'' pf''' →
      removeEntry n g3 = g''' →
      flagOf g3 n f' →
      typeOf g3 n Top →
      tEnv_split g1 g2 g3 pf1 pf2 pf3
inductive cons : (g : Env) → isMap g → Prop where
  | Co_nil {g : Env} {pf : isMap g} : g = [] →
      cons g pf
  | Co_top {g : Env} {pf : isMap g} {n pf'} : typeOf g n Top →
      cons (removeEntry n g) pf' →
      cons g pf
  | Co_un {g : Env} {pf : isMap g} {n p t pf'} : typeOf g n (Chan un p t) →
      cons (removeEntry n g) pf' →
      cons g pf
  | Co_lin {g : Env} {pf : isMap g} {n t pf'} : typeOf g n (Chan lin empty t) →
      cons (removeEntry n g) pf' →
      cons g pf
inductive typeCheck : (g : Env) → isMap g → Proc → Prop where
  | TNil {g : Env} {pf : isMap g} : cons g pf →
      typeCheck g pf dZero
  | TNew {g : Env} {pf : isMap g} {p n t pf1} : inside (n, hid, t) g →
      typeCheck ((n, vis, t) :: (removeEntry n g)) pf1 p →
      typeCheck g pf (dNu (Prod.fst n) (Prod.snd n) p)
  | TPar {g : Env} {pf : isMap g} {g1 g2 p1 p2 pf1 pf2} : tEnv_split g1 g2 g pf1 pf2 pf →
      typeCheck g1 pf1 p1 →
      typeCheck g2 pf2 p2 →
      typeCheck g pf (dPar p1 p2)
  | TOutL {g : Env} {pf : isMap g} {u p t v t' q t1 t2 pf1} : type_remove (Chan lin p t) (Chan lin out t) t1 →
      type_remove t' t t2 →
      inside (u, vis, Chan lin p t) g →
      inside (v, vis, t') g →
      typeCheck ((u, vis, t1) :: (v, vis, t2) :: (removeEntry v (removeEntry u g))) pf1 q →
      typeCheck g pf (dOut (Prod.fst u) (Prod.snd u) (Prod.fst v) (Prod.snd v) q)
  | TOutUn {g : Env} {pf : isMap g} {u p t v t' q t2 pf1} : (p = io ∨ p = out) →
      type_remove t' t t2 →
      inside (u, vis, Chan un p t) g →
      inside (v, vis, t') g →
      typeCheck ((v, vis, t2) :: (removeEntry v g)) pf1 q →
      typeCheck g pf (dOut (Prod.fst u) (Prod.snd u) (Prod.fst v) (Prod.snd v) q)
  | TInL {g : Env} {pf : isMap g} {u p t x q t1 pf1} : type_remove (Chan lin p t) (Chan lin inp t) t1 →
      inside (u, vis, Chan lin p t) g →
      ¬ inside x (domain g) →
      Prod.snd x < maxLabel (domain g) →
      typeCheck ((u, vis, t1) :: (x, vis, t) :: removeEntry u g) pf1 q →
      typeCheck g pf (dInp (Prod.fst u) (Prod.snd u) (Prod.fst x) (Prod.snd x) q)
  | TInUn {g : Env} {pf : isMap g} {u p t x q pf1} : (p = io ∨ p = inp) →
      inside (u, vis, Chan un p t) g →
      ¬ inside x (domain g) →
      Prod.snd x < maxLabel (domain g) →
      typeCheck ((x, vis, t) :: g) pf1 q →
      typeCheck g pf (dInp (Prod.fst u) (Prod.snd u) (Prod.fst x) (Prod.snd x) q)
  | TInU {g : Env} {pf : isMap g} {u p t x q pf1 pf2} : (p = io ∨ p = inp) →
      inside (u, vis, Chan un p t) g →
      ¬ inside x (domain g) →
      Prod.snd x < maxLabel (domain g) →
      cons (vis_proj g ++ ill_proj g) pf2 →
      typeCheck ( (x, vis, t) :: g) pf1 q →
      typeCheck g pf (dBang (Prod.fst u) (Prod.snd u) (Prod.fst x) (Prod.snd x) q)

inductive Action where
  | aIn (a b c d : Nat)
  | aOut (a b c d : Nat)
  | aTau (a b : Nat)
open Action
def inB (a : Key) : Env → (Flag × PiType) × Bool
  | [] => ((ill,Top), false)
  | (b,f,t)::rest => if a = b then ((f,t), true) else inB a rest
def newEntries (g : Env) (xs : List Key) (m : Nat) : Env :=
  match xs with
  | [] => []
  | (a,b)::rest =>
    if (inB (a,b) g).2 then newEntries g rest m else
      ((a,b), (inB (a,b-m) g).1) :: newEntries g rest m
def notHidden (a b : Nat) : Action → Prop
  | aIn x y z w | aOut x y z w => (x,y) ≠ (a,b) ∧ (z,w) ≠ (a,b)
  | aTau _ _ => True

inductive lts : (g : Env) → Proc → Action → Env → Proc → (domain g).Nodup → Prop where
  | parL {g : Env} {p1 a g' q p2 pf} : lts g p1 a g' p2 pf →
      lts g (dPar p1 q) a g' (dPar p2 q) pf
  | lOut {g : Env} {p a1 a2 b1 b2 pf t t1 t2} : type_remove t1 t t2 →
      inside ((a1, a2), vis, Chan lin out t) g →
      inside ((b1, b2), vis, t1) g →
      lts g (dOut a1 a2 b1 b2 p) (aOut a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, t2) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p pf
  | uOut {g : Env} {pol p a1 a2 b1 b2 pf t t1 t2} : pol = out ∨ pol = io →
      type_remove t1 t t2 →
      inside ((a1, a2), vis, Chan un pol t) g →
      inside ((b1, b2), vis, t1) g →
      lts g (dOut a1 a2 b1 b2 p) (aOut a1 a2 b1 b2) (((b1, b2), vis, t2) :: removeEntry (b1, b2) g) p pf
  | lIn {g : Env} {p a1 a2 x1 x2 b1 b2 pf f t t1 t2} : type_plus t1 t t2 →
      f ≠ hid →
      inside ((a1, a2), vis, Chan lin inp t) g →
      inside ((b1, b2), f, t1) g →
      lts g (dInp a1 a2 x1 x2 p) (aIn a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, t2) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) (pmap p x1 x2 b1 b2) pf
  | uIn {g : Env} {pol p a1 a2 x1 x2 b1 b2 pf f t t1 t2} : pol = inp ∨ pol = io →
      type_plus t1 t t2 →
      f ≠ hid →
      inside ((a1, a2), vis, Chan un pol t) g →
      inside ((b1, b2), f, t1) g →
      lts g (dInp a1 a2 x1 x2 p) (aIn a1 a2 b1 b2) (((b1, b2), vis, t2) :: removeEntry (b1, b2) g) (pmap p x1 x2 b1 b2) pf
  | uRin {g : Env} {pol p a1 a2 x1 x2 b1 b2 pf f t t1 t2} : pol = inp ∨ pol = io →
      type_plus t1 t t2 →
      f ≠ hid →
      inside ((a1, a2), vis, Chan un pol t) g →
      inside ((b1, b2), f, t1) g →
      lts g (dBang a1 a2 x1 x2 p) (aIn a1 a2 b1 b2) ((newEntries g (secLabs (dep_relabel p (domain g) pf)) (maxLabel (domain g))) ++ (((b1, b2), vis, t2) :: removeEntry (b1, b2) g)) (dPar (pmap p x1 x2 b1 b2) (dBang a1 a2 x1 x2 (dep_relabel p (domain g) pf))) pf
  | lcomL {g : Env} {p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan lin io t) g →
      inside ((b1, b2), vis, s) g →
      lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p1 (aOut a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p2 pf1 →
      lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q1 (aIn a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q2 pf2 →
      lts g (dPar p1 q1) (aTau a1 a2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) (dPar p2 q2) pf
  | lclsL {g : Env} {p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan lin io t) g →
      inside ((b1, b2), hid, s) g →
      lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p1 (aOut a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p2 pf1 →
      lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q1 (aIn a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q2 pf2 →
      lts g (dPar p1 q1) (aTau a1 a2) ((((a1, a2), vis, Chan lin empty t) :: ((b1, b2), hid, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g)))) (dNu b1 b2 (dPar p2 q2)) pf
  | ucomL {g : Env} {g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan un io t) g →
      inside ((b1, b2), vis, s) g →
      lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: (removeEntry (b1, b2) g)) p2 pf1 →
      lts (((b1, b2), vis, s1) :: (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 →
      inside ((a1, a2), vis, Chan un io t) g3 →
      inside ((b1, b2), vis, s) g3 →
      lts g (dPar p1 q1) (aTau a1 a2) g3 (dPar p2 q2) pf
  | uclsL {g : Env} {g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan un io t) g →
      inside ((b1, b2), hid, s) g →
      lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: (removeEntry (b1, b2) g)) p2 pf1 →
      lts (((b1, b2), ill, s1) :: (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 →
      inside ((a1, a2), vis, Chan un io t) g3 →
      inside ((b1, b2), vis, s) g3 →
      lts g (dPar p1 q1) (aTau a1 a2) (((b1, b2), hid, s) :: removeEntry (b1, b2) g3) (dNu b1 b2 (dPar p2 q2)) pf
  | openChan {g : Env} {p a1 a2 b1 b2 g' p' t pf pf1} : inside ((b1, b2), hid, t) g →
      lts (((b1, b2), vis, t) :: removeEntry (b1, b2) g) p (aOut a1 a2 b1 b2) g' p' pf1 →
      lts g (dNu b1 b2 p) (aOut a1 a2 b1 b2) g' p' pf
  | hide {g : Env} {b1 b2 t p a h1 h2 h' h'' t' p' pf pf1} : lts (h1 ++ (((b1,b2), vis, t) :: h2)) p a (h' ++ (((b1,b2), vis, t') :: h'')) p' pf1 →
      notHidden b1 b2 a →
      g = h1 ++ (((b1,b2), hid, t) :: h2) →
      lts g (dNu b1 b2 p) a (h' ++ (((b1,b2), hid, t') :: h'')) (dNu b1 b2 p') pf
  | parR {g : Env} {p1 a g' q p2 pf} : lts g p1 a g' p2 pf →
      lts g (dPar q p1) a g' (dPar q p2) pf
  | lcomR {g : Env} {p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan lin io t) g →
      inside ((b1, b2), vis, s) g →
      lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p1 (aOut a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p2 pf1 →
      lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q1 (aIn a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q2 pf2 →
      lts g (dPar q1 p1) (aTau a1 a2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) (dPar q2 p2) pf
  | lclsR {g : Env} {p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan lin io t) g →
      inside ((b1, b2), hid, s) g →
      lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p1 (aOut a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) p2 pf1 →
      lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q1 (aIn a1 a2 b1 b2) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g))) q2 pf2 →
      lts g (dPar q1 p1) (aTau a1 a2) ((((a1, a2), vis, Chan lin empty t) :: ((b1, b2), hid, s) :: (removeEntry (a1, a2) (removeEntry (b1, b2) g)))) (dNu b1 b2 (dPar q2 p2)) pf
  | ucomR {g : Env} {g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan un io t) g →
      inside ((b1, b2), vis, s) g →
      lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: (removeEntry (b1, b2) g)) p2 pf1 →
      lts (((b1, b2), vis, s1) :: (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 →
      inside ((a1, a2), vis, Chan un io t) g3 →
      inside ((b1, b2), vis, s) g3 →
      lts g (dPar q1 p1) (aTau a1 a2) g3 (dPar q2 p2) pf
  | uclsR {g : Env} {g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2} : type_remove s t s1 →
      inside ((a1, a2), vis, Chan un io t) g →
      inside ((b1, b2), hid, s) g →
      lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: (removeEntry (b1, b2) g)) p2 pf1 →
      lts (((b1, b2), ill, s1) :: (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 →
      inside ((a1, a2), vis, Chan un io t) g3 →
      inside ((b1, b2), vis, s) g3 →
      lts g (dPar q1 p1) (aTau a1 a2) (((b1, b2), hid, s) :: removeEntry (b1, b2) g3) (dNu b1 b2 (dPar q2 p2)) pf

-- Rocq permits classical excluded middle, not a choice operator.
axiom excludedMiddle (P : Prop) : P ∨ ¬ P

theorem sr (g : Env) (p : Proc) (a : Action) (g' : Env) (p' : Proc)
    (nd_pf : (domain g).Nodup) (pf : isMap g) (pf' : isMap g') :
    sl_pos p → typeCheck g pf p → lts g p a g' p' nd_pf → typeCheck g' pf' p' := by
  sorry

end LinearPi
