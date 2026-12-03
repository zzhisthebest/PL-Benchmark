(* Differential test only: the reference syntax is the unmodified formal task.
   Let and refinement bind concrete names. A method signature or body supplied
   separately also has formal parameters. Keep these distinct from program names
   and retain arbitrary dangling formals of the original raw input. *)
Require Import Definitions.Syntax.
From Stdlib Require Import List PeanoNat Lia ZArith.
Local Open Scope list_scope.
Module O := Syntax.
Require Import Definitions.Binding.
Module Symbols <: RFJSymbols.
 Definition unop:=O.UnOp. Definition binop:=O.BinOp. Definition base:=O.fjtype.
End Symbols.
Module N := RFJBinding Symbols.

Fixpoint position (x:nat) (s:list nat) := match s with
 | nil=>None | y::ys=>if Nat.eqb x y then Some 0 else option_map S (position x ys) end.
Definition to_name (s:list nat) i :=
 match nth_error s i with Some x=>N.use x | None=>N.interface_name (N.formal_at (i-length s)) end.
Definition from_name (s:list nat) x := match x with
 | N.use y => match position y s with Some i=>O.BV i | None=>O.FV y end
 | N.interface_name role=>O.BV (length s + N.ordinal role) end.
Fixpoint upper (e:O.expr) : nat := match e with
 | O.Bc a0 => 0
 | O.Ic a0 => 0
 | O.BV a0 => 0
 | O.FV a0 => a0
 | O.ExpUnOp a0 a1 => (upper a1)
 | O.ExpBinOp a0 a1 a2 => (Nat.max (upper a1) (upper a2))
 | O.ExpFieldAccess a0 a1 => (upper a0)
 | O.ExpMethodInvoc a0 a1 a2 => (Nat.max (upper a0) (upper a2))
 | O.ExpNew a0 a1 => ((fix go (l:list O.expr) : nat := match l with nil=>0 | e::tl=>Nat.max (upper e) (go tl) end) a1)
 | O.ExpLet a0 a1 => (Nat.max (upper a0) (upper a1))
 end.
Fixpoint write (e:O.expr) (s:list nat) (next:nat) {struct e} : N.expr := match e with
 | O.Bc a0 => N.Bc a0
 | O.Ic a0 => N.Ic a0
 | O.BV a0 => N.Var (to_name s a0)
 | O.FV a0 => N.Var (N.use a0)
 | O.ExpUnOp a0 a1 => N.ExpUnOp a0 (write a1 s next)
 | O.ExpBinOp a0 a1 a2 => N.ExpBinOp a0 (write a1 s next) (write a2 s next)
 | O.ExpFieldAccess a0 a1 => N.ExpFieldAccess (write a0 s next) a1
 | O.ExpMethodInvoc a0 a1 a2 => N.ExpMethodInvoc (write a0 s next) a1 (write a2 s next)
 | O.ExpNew a0 a1 => N.ExpNew a0 ((fix go (l:list O.expr) : list N.expr := match l with nil=>nil | e::tl=>write e s next::go tl end) a1)
 | O.ExpLet a0 a1 => N.ExpLet (write a0 s next) next (write a1 (next::s) (S next))
 end.
Fixpoint read (e:N.expr) (s:list nat) {struct e} : O.expr := match e with
 | N.Var x=>from_name s x
 | N.Bc a0 => O.Bc a0
 | N.Ic a0 => O.Ic a0
 | N.ExpUnOp a0 a1 => O.ExpUnOp a0 (read a1 s)
 | N.ExpBinOp a0 a1 a2 => O.ExpBinOp a0 (read a1 s) (read a2 s)
 | N.ExpFieldAccess a0 a1 => O.ExpFieldAccess (read a0 s) a1
 | N.ExpMethodInvoc a0 a1 a2 => O.ExpMethodInvoc (read a0 s) a1 (read a2 s)
 | N.ExpNew a0 a1 => O.ExpNew a0 ((fix go (l:list N.expr) : list O.expr := match l with nil=>nil | e::tl=>read e s::go tl end) a1)
 | N.ExpLet a0 x a1 => O.ExpLet (read a0 s) (read a1 (x::s))
 end.
Fixpoint upperP ps := match ps with O.PEmpty=>0 | O.PCons p tl=>Nat.max (upper p) (upperP tl) end.
Fixpoint writeP ps s next := match ps with
 | O.PEmpty=>N.PEmpty | O.PCons p tl=>N.PCons (write p s next) (writeP tl s next) end.
Fixpoint readP ps s := match ps with
 | N.PEmpty=>O.PEmpty | N.PCons p tl=>O.PCons (read p s) (readP tl s) end.
Definition writeT t := match t with O.TRefn b ps =>
 let result := S (upperP ps) in N.TRefn b result (writeP ps (result::nil) (S result)) end.
Definition readT t := match t with N.TRefn b result ps=>O.TRefn b (readP ps (result::nil)) end.

Lemma position_absent x s : ~ In x s -> position x s = None.
Proof. induction s as [|y tl IH]; cbn; intros H; auto.
 destruct (Nat.eqb_spec x y); [subst; tauto | rewrite IH by tauto; reflexivity]. Qed.
Lemma position_nth s i x : NoDup s -> nth_error s i = Some x -> position x s = Some i.
Proof. revert i; induction s as [|y tl IH]; intros [|i] D E; cbn in *; try discriminate;
 inversion D; subst.
 - inversion E; subst; rewrite Nat.eqb_refl; reflexivity.
 - destruct (Nat.eqb_spec x y); [subst; exfalso; eauto using nth_error_In|].
   rewrite IH with (i:=i) by assumption; reflexivity.
Qed.
Lemma read_bound s i : NoDup s -> from_name s (to_name s i) = O.BV i.
Proof.
 intro D. unfold to_name. destruct (nth_error s i) as [x|] eqn:E; cbn.
 - rewrite (position_nth _ _ _ D E); reflexivity.
 - assert (K:forall j, N.ordinal (N.formal_at j)=j) by (intros [|[|j]]; reflexivity).
   rewrite K. apply nth_error_None in E. f_equal; lia.
Qed.
Definition fresh_between low high s :=
 NoDup s /\ forall x, In x s -> low <= x < high.
Lemma fresh_push low high s : low <= high -> fresh_between low high s ->
 fresh_between low (S high) (high::s).
Proof. intros L [D B]. split.
 - constructor; [intro I; specialize (B _ I); lia|exact D].
 - intros x [->|I]; [lia|specialize (B _ I); lia].
Qed.
Lemma change_low l k h s : k <= l -> fresh_between l h s -> fresh_between k h s.
Proof. intros L [D B]. split; auto. intros x I; specialize (B _ I); lia. Qed.
Lemma roundtrip e : forall s n,
 upper e < n -> fresh_between (S (upper e)) n s ->
 read (write e s n) s = e.
Proof.
 revert e. fix IH 1. intro e; destruct e; intros s n0 L B; cbn in *; try reflexivity.
 - apply read_bound; apply B.
 - rewrite position_absent; [reflexivity|intro I; destruct B as [_ B]; specialize (B _ I); lia].
 - f_equal; apply IH; assumption.
 - f_equal; apply IH; [lia|eapply change_low; [|exact B]; lia|lia|eapply change_low; [|exact B]; lia].
 - f_equal; apply IH; assumption.
 - f_equal; apply IH; [lia|eapply change_low; [|exact B]; lia|lia|eapply change_low; [|exact B]; lia].
 - f_equal. induction l as [|h tl I]; cbn in *; [reflexivity|].
   f_equal; [apply IH|apply I]; [lia|eapply change_low; [|exact B]; lia|lia|eapply change_low; [|exact B]; lia].
 - f_equal; apply IH; [lia|eapply change_low; [|exact B]; lia|lia|].
   apply fresh_push; [lia|eapply change_low; [|exact B]; lia].
Qed.
Lemma roundtripP ps : forall s n, upperP ps < n -> fresh_between (S (upperP ps)) n s ->
 readP (writeP ps s n) s=ps.
Proof. induction ps; intros s n L B; cbn in *; [reflexivity|].
 f_equal; [apply roundtrip|apply IHps]; try lia.
 all: eapply change_low; [|exact B]; lia.
Qed.
Lemma all_expressions e : read (write e nil (S (upper e))) nil = e.
Proof. apply roundtrip; [lia|split; [constructor|contradiction]]. Qed.
Lemma all_refinements t : readT (writeT t) = t.
Proof. destruct t; cbn; f_equal; apply roundtripP; [lia|apply fresh_push; [lia|split; [constructor|contradiction]]]. Qed.
Print Assumptions all_expressions.
Print Assumptions all_refinements.

Definition quoted e := write e nil (S (upper e)).
Definition unquoted e := read e nil.
Definition before := O.ExpLet (O.FV 1)
 (O.ExpBinOp O.Eq (O.FV 1) (O.ExpBinOp O.And (O.BV 0) (O.BV 2))).
Example insert_free_name_avoids_capture :
 unquoted (N.subst_free 1 (quoted (O.FV 2)) (quoted before)) = O.subFV 1 (O.FV 2) before.
Proof. reflexivity. Qed.
Example insert_raw_dangling_matches_original :
 unquoted (N.subst_free 1 (quoted (O.BV 0)) (quoted before)) = O.subFV 1 (O.BV 0) before.
Proof. reflexivity. Qed.
Example split_body_preserves_remaining_slots :
 let body:=O.ExpBinOp O.Eq (O.BV 0) (O.BV 1) in
 match quoted (O.ExpLet (O.Bc true) body) with
 | N.ExpLet rhs x d=>unquoted (N.instantiate_binder x rhs d)=O.subBV (O.Bc true) body
 | _=>False end.
Proof. reflexivity. Qed.
Example class_field_method_unchanged :
 let body:=O.ExpMethodInvoc (O.ExpFieldAccess (O.BV 1) 7) 7 (O.ExpNew 7 (O.BV 0::nil)) in
 unquoted (N.instantiate_formal N.second (quoted (O.FV 7))
             (N.instantiate_formal N.first (quoted (O.Ic 4)) (quoted body))) =
 O.subBV_at 1 (O.FV 7) (O.subBV (O.Ic 4) body).
Proof. reflexivity. Qed.
Definition postcondition := O.TRefn O.TBool (O.PCons
 (O.ExpBinOp O.Eq (O.BV 0) (O.ExpBinOp O.And (O.BV 1) (O.BV 2))) O.PEmpty).
Example result_arg_receiver_distinct :
 readT (N.instantiate_formal_type N.second (quoted (O.FV 7))
        (N.instantiate_formal_type N.first (quoted (O.FV 8)) (writeT postcondition))) =
 O.tsubBV_at 1 (O.FV 7) (O.tsubBV (O.FV 8) postcondition).
Proof. reflexivity. Qed.
Example instantiate_postcondition :
 let t:=O.TRefn O.TBool (O.PCons before O.PEmpty) in
 match writeT t, t with N.TRefn _ x ps, O.TRefn _ original =>
 readP (N.instantiate_result x (quoted (O.FV 4)) ps) nil = O.psubBV (O.FV 4) original end.
Proof. reflexivity. Qed.
Print Assumptions insert_raw_dangling_matches_original.
Print Assumptions result_arg_receiver_distinct.
