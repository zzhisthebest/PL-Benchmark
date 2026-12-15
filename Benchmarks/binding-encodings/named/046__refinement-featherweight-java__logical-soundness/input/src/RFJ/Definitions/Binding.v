From Stdlib Require Import List PeanoNat ZArith.
Local Open Scope list_scope.
Module Type RFJSymbols.
 Parameter unop binop base : Set.
End RFJSymbols.
Module RFJBinding (L:RFJSymbols).
Inductive formal := first | second | outer (k:nat).
Definition formal_at n := match n with 0=>first | S 0=>second | S (S k)=>outer k end.
Definition ordinal f := match f with first=>0 | second=>1 | outer k=>S (S k) end.
Inductive name := use (n:nat) | interface_name (f:formal).
Inductive expr :=
 | Bc (b:bool) | Ic (n:Z) | Var (x:name)
 | ExpUnOp (op:L.unop) (e:expr) | ExpBinOp (op:L.binop) (l r:expr)
 | ExpFieldAccess (e:expr) (field:nat)
 | ExpMethodInvoc (e:expr) (method:nat) (arg:expr)
 | ExpNew (cls:nat) (args:list expr)
 | ExpLet (rhs:expr) (binder:nat) (body:expr).
Inductive preds := PEmpty | PCons (p:expr) (tail:preds).
Inductive type := TRefn (base:L.base) (result:nat) (ps:preds).

Fixpoint upper (e:expr) : nat := match e with
 | Var (use x) => x | Var (interface_name _) => 0
 | Bc a0 => 0
 | Ic a0 => 0
 | ExpUnOp a0 a1 => (upper a1)
 | ExpBinOp a0 a1 a2 => Nat.max ((upper a1)) (upper a2)
 | ExpFieldAccess a0 a1 => (upper a0)
 | ExpMethodInvoc a0 a1 a2 => Nat.max ((upper a0)) (upper a2)
 | ExpNew a0 a1 => ((fix go (l:list expr) : nat := match l with nil=>0 | h::tl=>Nat.max (upper h) (go tl) end) a1)
 | ExpLet a0 x a1 => Nat.max (Nat.max ((upper a0)) x) (upper a1)
 end.
(* Reinterpret an inserted open expression at its point of insertion.
   The source replaces even ill-scoped raw arguments without lifting them. *)
Definition at_insertion (s:list nat) f :=
 let i:=ordinal f in match nth_error s i with
 | Some x=>use x | None=>interface_name (formal_at (i-length s)) end.
Fixpoint embed (s:list nat) (e:expr) {struct e} : expr := match e with
 | Var (use x)=>Var (use x) | Var (interface_name f)=>Var (at_insertion s f)
 | Bc a0 => Bc a0
 | Ic a0 => Ic a0
 | ExpUnOp a0 a1 => ExpUnOp a0 (embed s a1)
 | ExpBinOp a0 a1 a2 => ExpBinOp a0 (embed s a1) (embed s a2)
 | ExpFieldAccess a0 a1 => ExpFieldAccess (embed s a0) a1
 | ExpMethodInvoc a0 a1 a2 => ExpMethodInvoc (embed s a0) a1 (embed s a2)
 | ExpNew a0 a1 => ExpNew a0 ((fix go (l:list expr) : list expr := match l with nil=>nil | h::tl=>embed s h::go tl end) a1)
 | ExpLet a0 x a1 => ExpLet (embed s a0) x (embed s a1)
 end.
Fixpoint lexical (x:nat) (rho:list (nat*nat)) : option nat :=
 match rho with nil=>None | (old,new)::tl=>if Nat.eqb x old then Some new else lexical x tl end.
Fixpoint walk (rho:list (nat*nat)) (s:list nat) (next:nat)
 (free:nat -> list nat -> expr) (formal_case:formal -> list nat -> expr) (e:expr) {struct e} : expr := match e with
 | Var (use z) => match lexical z rho with Some y=>Var (use y) | None=>free z s end
 | Var (interface_name k) => formal_case k s
 | Bc a0 => Bc a0
 | Ic a0 => Ic a0
 | ExpUnOp a0 a1 => ExpUnOp a0 (walk rho s next free formal_case a1)
 | ExpBinOp a0 a1 a2 => ExpBinOp a0 (walk rho s next free formal_case a1) (walk rho s next free formal_case a2)
 | ExpFieldAccess a0 a1 => ExpFieldAccess (walk rho s next free formal_case a0) a1
 | ExpMethodInvoc a0 a1 a2 => ExpMethodInvoc (walk rho s next free formal_case a0) a1 (walk rho s next free formal_case a2)
 | ExpNew a0 a1 => ExpNew a0 ((fix go (l:list expr) : list expr := match l with nil=>nil | h::tl=>walk rho s next free formal_case h::go tl end) a1)
 | ExpLet a0 x a1 => ExpLet (walk rho s next free formal_case a0) next (walk ((x,next)::rho) (next::s) (S next) free formal_case a1)
 end.
Definition rewrite_names body arg free formal_case :=
 walk nil nil (S (Nat.max (upper body) (upper arg))) free formal_case body.
Definition subst_free x arg body := rewrite_names body arg
 (fun z s=> if Nat.eqb x z then embed s arg else Var (use z))
 (fun f _=>Var (interface_name f)).
Definition instantiate_formal role arg body := rewrite_names body arg
 (fun z _=>Var (use z))
 (fun f s=>if Nat.eqb (ordinal role) (ordinal f) then embed s arg else Var (interface_name f)).
(* Remove one actual lexical binder. The original opening does not decrement
   untouched indices, including dangling ones in raw input. *)
Definition instantiate_binder x arg body := rewrite_names body arg
 (fun z s=>if Nat.eqb x z then embed s arg else Var (use z))
 (fun f _=>Var (interface_name (formal_at (S (ordinal f))))).
Fixpoint upperP ps := match ps with PEmpty=>0 | PCons p tl=>Nat.max (upper p) (upperP tl) end.
Fixpoint walkP (rho:list (nat*nat)) s next free formal_case ps :=
 match ps with PEmpty=>PEmpty | PCons p tl=>
 PCons (walk rho s next free formal_case p) (walkP rho s next free formal_case tl) end.
Definition rewrite_type body arg free formal_case := match body with TRefn b old ps=>
 let fresh := S (Nat.max old (Nat.max (upperP ps) (upper arg))) in
 TRefn b fresh (walkP ((old,fresh)::nil) (fresh::nil) (S fresh) free formal_case ps)
 end.
Definition subst_free_type x arg t := rewrite_type t arg
 (fun z s=>if Nat.eqb x z then embed s arg else Var (use z))
 (fun f _=>Var (interface_name f)).
Definition instantiate_formal_type role arg t := rewrite_type t arg
 (fun z _=>Var (use z))
 (fun f s=>if Nat.eqb (ordinal role) (ordinal f) then embed s arg else Var (interface_name f)).
Definition instantiate_result x arg ps :=
 walkP nil nil (S (Nat.max (upperP ps) (upper arg)))
 (fun z s=>if Nat.eqb x z then embed s arg else Var (use z))
 (fun f _=>Var (interface_name (formal_at (S (ordinal f))))) ps.
Definition map_roles ps x := walkP nil nil (S x)
 (fun z _=>Var (use z)) (fun f _=>match ordinal f with
 | 0 =>Var (use x) | S k=>Var (interface_name (formal_at k)) end) ps.
Definition alpha_body old fresh ps := walkP ((old,fresh)::nil) (fresh::nil) (S fresh)
 (fun z _=>Var (use z)) (fun f _=>Var (interface_name f)) ps.
Definition subst_free_preds x arg ps := walkP nil nil (S (Nat.max (upperP ps) (upper arg)))
 (fun z s=>if Nat.eqb x z then embed s arg else Var (use z))
 (fun f _=>Var (interface_name f)) ps.
Definition formal_preds role arg ps := walkP nil nil (S (Nat.max (upperP ps) (upper arg)))
 (fun z _=>Var (use z)) (fun f s=>if Nat.eqb (ordinal f) (ordinal role) then embed s arg else Var (interface_name f)) ps.
End RFJBinding.
