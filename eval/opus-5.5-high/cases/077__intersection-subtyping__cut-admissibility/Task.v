From Stdlib Require Import PeanoNat Lia Wf_nat.

From OLlibs Require Import Logic_Datatypes_more List_more.

From InterPT Require Export lformulas.

Export LogicNotations ListNotations.

Set Default Proof Using "Type".

Set Implicit Arguments.

Unset Printing Use Implicit Types.

Reserved Notation "l ⎹ bp ⊦ a" (at level 65, format "l ⎹ bp ⊦  a").

Inductive lprove {bp : bool} : list lform -> lform -> Type :=
| lidentity a : [a]⎹bp⊦ a
| ltop_right l : l⎹bp⊦ 𝖳
| lwith_left1 a b c l1 l2 : l1 ++ a :: l2⎹bp⊦ c -> l1 ++ a ∧ b :: l2⎹bp⊦ c
| lwith_left2 a b c l1 l2 : l1 ++ a :: l2⎹bp⊦ c -> l1 ++ b ∧ a :: l2⎹bp⊦ c
| lwith_right a b l : l⎹bp⊦ a -> l⎹bp⊦ b -> l⎹bp⊦ a ∧ b
| lmap_left a b c l1 l2 l3 : (bp = true -> l1 = [] /\ length l2 = 1%nat) ->
    l2⎹bp⊦ a -> l1 ++ b :: l3⎹bp⊦ c -> l1 ++ b / a :: l2 ++ l3⎹bp⊦ c
| lmap_right a b l : l · a⎹bp⊦ b -> l⎹bp⊦ b / a
| lzero_left a l1 l2 : l1 ++ 0 :: l2⎹bp⊦ a
| lplus_left a b c l1 l2 : l1 ++ a :: l2⎹bp⊦ c -> l1 ++ b :: l2⎹bp⊦ c -> l1 ++ a ∨ b :: l2⎹bp⊦ c
| lplus_right1 a b l : l⎹bp⊦ a -> l⎹bp⊦ a ∨ b
| lplus_right2 a b l : l⎹bp⊦ a -> l⎹bp⊦ b ∨ a
| lone_left a l1 l2 : l1 ++ l2⎹bp⊦ a -> l1 ++ 1 :: l2⎹bp⊦ a
| lone_right : nil⎹bp⊦ 1
| lfrl_left a x b c l1 l2 : closed b -> l1 ++ subs x b a :: l2⎹bp⊦ c -> l1 ++ lfrl x a :: l2⎹bp⊦ c
| lfrl_right a x l : map fupz l⎹bp⊦ subs x (dvar 0) (fupz a) -> l⎹bp⊦ lfrl x a
| lexs_left a x c l1 l2 : map fupz l1 ++ subs x (dvar 0) (fupz a) :: map fupz l2⎹bp⊦ fupz c ->
   l1 ++ lexs x a :: l2⎹bp⊦ c
| lexs_right a x b l : closed b -> l⎹bp⊦ subs x b a -> l⎹bp⊦ lexs x a
where "l ⎹ bp ⊦ a" := (@lprove bp l a).

Arguments lidentity {_ _}, [_] _, _ _.

Arguments ltop_right {_ _}, [_] _, _ _.

Arguments lwith_left1 [_ _ _ _ _ _] _, [_ _] _ [_ _ _] _, [_] _ _ _ _ _ _, _ _ _ _ _ _ _.

Arguments lwith_left2 [_ _ _ _ _ _] _, [_ _] _ [_ _ _] _, [_] _ _ _ _ _ _, _ _ _ _ _ _ _.

Arguments lwith_right [_ _ _ _] _ _, [_] _ _ _ _ _, _ _ _ _ _ _.

Arguments lmap_left [_ _ _ _ _ _ _ _] _ _, [_ _ _ _ _ _ _] _ _ _, [_] _ _ _ _ _ _ _ _ _, _ _ _ _ _ _ _ _ _ _.

Arguments lmap_right [_ _ _ _] _, [_] _ _ _ _, _ _ _ _ _.

Arguments lzero_left {_ _ _ _}, [_] _ _ _, _ _ _ _.

Arguments lplus_left [_ _ _ _ _ _] _ _, [_] _ _ _ _ _ _ _, _ _ _ _ _ _ _ _.

Arguments lplus_right1 [_ _ _ _] _, [_ _] _ [_] _, [_] _ _ _ _, _ _ _ _ _.

Arguments lplus_right2 [_ _ _ _] _, [_ _] _ [_] _, [_] _ _ _ _, _ _ _ _ _.

Arguments lone_left [_ _ _ _] _, [_ _] _ _ _, [_] _ _ _ _, _ _ _ _ _.

Arguments lone_right {_}, _.

Arguments lfrl_left [_ _ _ _ _ _ _ _] _, [_ _ _ _ _ _ _] _ _, _ _ _ _ _ _ _ _.

Arguments lfrl_right [_ _ _ _] _, [_ _] _ [_] _, [_] _ _ _ _, _ _ _ _ _.

Arguments lexs_left [_ _ _ _ _ _] _, [_ _] _ [_ _] _, [_] _ _ _ _ _, _ _ _ _ _ _.

Arguments lexs_right [_ _ _ _ _ _] _, [_ _ _ _ _] _ _, _ _ _ _ _ _ _.

Section WithParameter.

Variable bp : bool.

Notation lprove := (@lprove bp).

Notation "l ⊦ a" := (lprove l a) (at level 65, format "l  ⊦  a").

Fixpoint lweight l b (pi : l ⊦ b) := S
match pi with
| lidentity | ltop_right | lzero_left | lone_right => 0
| lwith_left1 pi1 | lwith_left2 pi1 | lmap_right pi1 | lplus_right1 pi1 | lplus_right2 pi1
| lone_left pi1 | lfrl_left pi1 | lfrl_right pi1 | lexs_left pi1 | lexs_right pi1 => lweight pi1
| lwith_right pi1 pi2 | lplus_left pi1 pi2 => max (lweight pi1) (lweight pi2)
| lmap_left pi1 pi2 => lweight pi1 + lweight pi2
end.

Lemma lprove_cast l l' a a' (pi : l ⊦ a) : l = l' -> a = a' ->
  { pi' : l' ⊦ a' | lweight pi' = lweight pi }.
Proof. intros -> ->. exists pi. reflexivity. Qed.

Lemma lprove_cast_lt l l' a (pi : l ⊦ a) N : l = l' -> lweight pi < N ->
  { pi' : l' ⊦ a | lweight pi' < N }.
Proof. intros -> H. exists pi. exact H. Qed.

Lemma lweight_pos l a (pi : l ⊦ a) : 0 < lweight pi.
Proof. destruct pi; cbn; lia. Qed.

Fixpoint psubs (σ : nat -> lform) A :=
match A with
| dvar n => σ n
| lvar c n => lvar c n
| lmap B C => lmap (psubs σ B) (psubs σ C)
| ltop => ltop
| lwith B C => lwith (psubs σ B) (psubs σ C)
| lzero => lzero
| lplus B C => lplus (psubs σ B) (psubs σ C)
| lone => lone
| lfrl X B => lfrl X (psubs σ B)
| lexs X B => lexs X (psubs σ B)
end.

Definition lift (σ : nat -> lform) n := match n with O => dvar O | S k => fupz (σ k) end.

Definition inst b n := match n with O => b | S k => dvar k end.

Lemma subs_notin x F A : ~ In x (freevars A) -> subs x F A = A.
Proof.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; intros Hin; try reflexivity;
  try (rewrite IHB, IHC; [ reflexivity | | ]; intros Hx; apply Hin; apply in_or_app; auto; fail).
- destruct (Nat.eq_dec n x); [ subst; exfalso; apply Hin; left; reflexivity | reflexivity ].
- destruct (Nat.eq_dec Y x); [ reflexivity | ].
  rewrite IHB; [ reflexivity | ].
  intros Hx; apply Hin; apply in_in_remove; [ congruence | assumption ].
- destruct (Nat.eq_dec Y x); [ reflexivity | ].
  rewrite IHB; [ reflexivity | ].
  intros Hx; apply Hin; apply in_in_remove; [ congruence | assumption ].
Qed.

Lemma freevars_fup k A : freevars (fup k A) = freevars A.
Proof.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; try reflexivity; try (rewrite IHB, IHC; reflexivity); try (rewrite IHB; reflexivity).
match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma freevars_psubs σ A : (forall n, closed (σ n)) -> freevars (psubs σ A) = freevars A.
Proof.
intros Hσ.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; try reflexivity; try (rewrite IHB, IHC; reflexivity); try (rewrite IHB; reflexivity).
apply Hσ.
Qed.

Lemma psubs_subs σ x F A : (forall n, ~ In x (freevars (σ n))) ->
  psubs σ (subs x F A) = subs x (psubs σ F) (psubs σ A).
Proof.
intros Hσ.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; try reflexivity; try (rewrite IHB, IHC; reflexivity).
- rewrite subs_notin; [ reflexivity | apply Hσ ].
- destruct (Nat.eq_dec n x); reflexivity.
- destruct (Nat.eq_dec Y x); [ reflexivity | rewrite IHB; reflexivity ].
- destruct (Nat.eq_dec Y x); [ reflexivity | rewrite IHB; reflexivity ].
Qed.

Lemma psubs_fupz σ A : psubs (lift σ) (fupz A) = fupz (psubs σ A).
Proof.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; try reflexivity; try (rewrite IHB, IHC; reflexivity); try (rewrite IHB; reflexivity).
Qed.

Lemma lift_closed σ : (forall n, closed (σ n)) -> forall n, closed (lift σ n).
Proof. intros Hσ [|n]; cbn; [ reflexivity | rewrite freevars_fup; apply Hσ ]. Qed.

Lemma fupz_psubs A : fupz A = psubs (fun n => dvar (S n)) A.
Proof.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; try reflexivity; try (rewrite IHB, IHC; reflexivity); try (rewrite IHB; reflexivity).
Qed.

Lemma psubs_inst b A : psubs (inst b) (fupz A) = A.
Proof.
induction A as [ [] n | B IHB C IHC | | B IHB C IHC | | B IHB C IHC | | Y B IHB | Y B IHB ];
  cbn; try reflexivity; try (rewrite IHB, IHC; reflexivity); try (rewrite IHB; reflexivity).
Qed.

Lemma inst_closed b : closed b -> forall n, closed (inst b n).
Proof. intros Hb [|n]; [ exact Hb | reflexivity ]. Qed.

Lemma closed_notin (σ : nat -> lform) x : (forall n, closed (σ n)) -> forall n, ~ In x (freevars (σ n)).
Proof. intros Hσ n; rewrite Hσ; intros []. Qed.
Ltac spec_ih s H := repeat match goal with
  | IH : forall σ, (forall n, closed (σ n)) -> _ |- _ =>
      specialize (IH s H); try rewrite map_app in IH; simpl in IH
  end.
Lemma map_psubs_fupz σ l : map (psubs (lift σ)) (map fupz l) = map fupz (map (psubs σ) l).
Proof. rewrite ! map_map. apply map_ext. intros A. apply psubs_fupz. Qed.

Lemma lprove_psubs σ l a (pi : l ⊦ a) : (forall n, closed (σ n)) ->
  { pi' : map (psubs σ) l ⊦ psubs σ a | lweight pi' = lweight pi }.
Proof.
revert σ; induction pi; intros σ Hσ; cbn [lweight]; rewrite ? map_app;
  [ spec_ih σ Hσ .. | | | ]; [ | | | | | | | | | | | | | | spec_ih (lift σ) (lift_closed _ Hσ) | spec_ih (lift σ) (lift_closed _ Hσ) | spec_ih σ Hσ ].
- exists lidentity. reflexivity.
- exists ltop_right. reflexivity.
- destruct IHpi as [pi' Hw]. exists (lwith_left1 _ pi'). simpl. lia.
- destruct IHpi as [pi' Hw]. exists (lwith_left2 _ pi'). simpl. lia.
- destruct IHpi1 as [pi1' Hw1], IHpi2 as [pi2' Hw2].
  exists (lwith_right pi1' pi2'). simpl. lia.
- destruct IHpi1 as [pi1' Hw1], IHpi2 as [pi2' Hw2].
  simpl. rewrite map_app.
  assert (bp = true -> map (psubs σ) l1 = [] /\ length (map (psubs σ) l2) = 1%nat) as e'.
  { intros Hbp. match goal with e : bp = true -> _ |- _ => destruct (e Hbp) as [-> Hl] end. rewrite length_map. split; [ reflexivity | exact Hl ]. }
  exists (lmap_left e' pi1' pi2'). simpl. lia.
- destruct IHpi as [pi' Hw]. exists (lmap_right pi'). simpl. lia.
- exists lzero_left. reflexivity.
- destruct IHpi1 as [pi1' Hw1], IHpi2 as [pi2' Hw2].
  exists (lplus_left pi1' pi2'). simpl. lia.
- destruct IHpi as [pi1' Hw1]. exists (lplus_right1 _ pi1'). simpl. lia.
- destruct IHpi as [pi1' Hw1]. exists (lplus_right2 _ pi1'). simpl. lia.
- destruct IHpi as [pi' Hw]. exists (lone_left pi'). simpl. lia.
- exists lone_right. reflexivity.
- rewrite psubs_subs in IHpi by (apply closed_notin; assumption).
  destruct IHpi as [pi' Hw].
  assert (closed (psubs σ b)) as e' by (rewrite freevars_psubs; assumption).
  exists (lfrl_left e' pi'). simpl. lia.


- rewrite map_psubs_fupz, psubs_subs, psubs_fupz in IHpi
    by (apply closed_notin, lift_closed; assumption).
  change (psubs (lift σ) (dvar 0)) with (dvar 0) in IHpi.
  destruct IHpi as [pi' Hw].
  exists (lfrl_right pi'). simpl. lia.
- rewrite ! map_psubs_fupz in IHpi.
  rewrite psubs_subs, ! psubs_fupz in IHpi by (apply closed_notin, lift_closed; assumption).
  change (psubs (lift σ) (dvar 0)) with (dvar 0) in IHpi.
  destruct IHpi as [pi' Hw].
  exists (lexs_left pi'). simpl. lia.
- rewrite psubs_subs in IHpi by (apply closed_notin; assumption).
  destruct IHpi as [pi' Hw].
  assert (closed (psubs σ b)) as e' by (rewrite freevars_psubs; assumption).
  exists (lexs_right e' pi'). simpl. lia.
Qed.
Lemma map_psubs_inst b l : map (psubs (inst b)) (map fupz l) = l.
Proof.
rewrite map_map. rewrite <- (map_id l) at 2. apply map_ext. intros A. apply psubs_inst.
Qed.

Lemma lprove_frl_inst x a b l (Hb : closed b) (pi : map fupz l ⊦ subs x (dvar 0) (fupz a)) :
  { pi' : l ⊦ subs x b a | lweight pi' = lweight pi }.
Proof.
pose proof (lprove_psubs (inst b) pi (inst_closed _ Hb)) as H.
rewrite map_psubs_inst, psubs_subs, psubs_inst in H by (apply closed_notin, inst_closed; assumption).
exact H.
Qed.

Lemma lprove_exs_inst x a b c l1 l2 (Hb : closed b)
  (pi : map fupz l1 ++ subs x (dvar 0) (fupz a) :: map fupz l2 ⊦ fupz c) :
  { pi' : l1 ++ subs x b a :: l2 ⊦ c | lweight pi' = lweight pi }.
Proof.
pose proof (lprove_psubs (inst b) pi (inst_closed _ Hb)) as H.
rewrite map_app in H. simpl in H.
rewrite ! map_psubs_inst, psubs_subs, ! psubs_inst in H
  by (apply closed_notin, inst_closed; assumption).
exact H.
Qed.

Lemma lprove_fupz l a (pi : l ⊦ a) : { pi' : map fupz l ⊦ fupz a | lweight pi' = lweight pi }.
Proof.
destruct (lprove_psubs (fun n => dvar (S n)) pi (fun _ => eq_refl)) as [pi' Hw].
assert (map (psubs (fun n => dvar (S n))) l = map fupz l) as Hl.
{ apply map_ext. intros A. symmetry. apply fupz_psubs. }
destruct (lprove_cast pi' Hl (eq_sym (fupz_psubs a))) as [pi'' Hw'].
exists pi''. lia.
Qed.

Definition RightRule l a (pi : l ⊦ a) : Prop :=
match pi with
| ltop_right | lone_right => True
| lwith_right _ _ | lmap_right _ | lplus_right1 _ | lplus_right2 _
| lfrl_right _ | lexs_right _ => True
| _ => False
end.

Lemma RightRule_nil a (pi : [] ⊦ a) : RightRule pi.
Proof.
remember [] as l eqn:Hl. destruct pi; cbn; try exact I;
  try (exfalso; destruct l1; discriminate Hl); discriminate Hl.
Qed.

Lemma right_with l c d (pi : l ⊦ c ∧ d) : RightRule pi ->
  { p1 : l ⊦ c & { p2 : l ⊦ d | lweight pi = S (max (lweight p1) (lweight p2)) } }.
Proof.
remember (c ∧ d) as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
injection Hf as -> ->. exists pi1, pi2. reflexivity.
Qed.

Lemma right_map l a b (pi : l ⊦ b / a) : RightRule pi ->
  { p : l · a ⊦ b | lweight pi = S (lweight p) }.
Proof.
remember (b / a) as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
injection Hf as -> ->. exists pi. reflexivity.
Qed.

Lemma right_plus l c d (pi : l ⊦ c ∨ d) : RightRule pi ->
  { p : l ⊦ c | lweight pi = S (lweight p) } + { p : l ⊦ d | lweight pi = S (lweight p) }.
Proof.
remember (c ∨ d) as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
- injection Hf as -> ->. left. exists pi. reflexivity.
- injection Hf as -> ->. right. exists pi. reflexivity.
Qed.

Lemma right_one l (pi : l ⊦ 1) : RightRule pi -> l = [].
Proof.
remember 1 as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
reflexivity.
Qed.

Lemma right_zero l (pi : l ⊦ 0) : RightRule pi -> False.
Proof.
remember 0 as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
Qed.

Lemma right_frl l x a (pi : l ⊦ lfrl x a) : RightRule pi ->
  { p : map fupz l ⊦ subs x (dvar 0) (fupz a) | lweight pi = S (lweight p) }.
Proof.
remember (lfrl x a) as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
injection Hf as -> ->. exists pi. reflexivity.
Qed.

Lemma right_exs l x a (pi : l ⊦ lexs x a) : RightRule pi ->
  { b & closed b & { p : l ⊦ subs x b a | lweight pi = S (lweight p) } }.
Proof.
remember (lexs x a) as f eqn:Hf. destruct pi; cbn; intros HR; try contradiction; try discriminate Hf.
injection Hf as -> ->. exists b; [ assumption | ]. exists pi. reflexivity.
Qed.
Ltac wlin := cbn [lweight] in *;
  repeat match goal with
  | H : context [@lweight ?l ?a ?p] |- _ => let w := fresh "w" in set (w := @lweight l a p) in *
  | |- context [@lweight ?l ?a ?p] => let w := fresh "w" in set (w := @lweight l a p) in *
  end;
  repeat match goal with
  | w := @lweight _ _ ?p, w' := @lweight _ _ ?p |- _ =>
      tryif constr_eq w w' then fail else (change w' with w in *; clear w')
  end; lia.
Definition cut_stmt n := forall a b l1 l2 l3 L L' (pi1 : l2 ⊦ a) (pi2 : L ⊦ b),
  L = l1 ++ a :: l3 -> L' = l1 ++ l2 ++ l3 -> lweight pi1 + lweight pi2 < n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : L' ⊦ b | lweight pi' < lweight pi1 + lweight pi2 }.

Ltac eq_tac := subst; list_simpl; try reflexivity.

Ltac cut_ih IH p1 p2 k1 k3 L0 name :=
  lazymatch type of p1 with lprove ?l2 ?a =>
  lazymatch type of p2 with lprove ?L ?b =>
  assert (name : {pi' : L0 ⊦ b | lweight pi' < lweight p1 + lweight p2});
  [ refine (IH a b k1 l2 k3 L L0 p1 p2 _ _ _ _); [ eq_tac | eq_tac | wlin | ] | ]
  end end.

Ltac fin t := refine (lprove_cast_lt t _ _); [ eq_tac | wlin ].

Ltac len_tac := repeat progress (cbn [length] in *; rewrite ? length_app, ? length_map in *); lia.

Lemma commute1 n (IH : cut_stmt n) a b l1 l2 l3 L L' (pi1 : l2 ⊦ a) (pi2 : L ⊦ b) :
  L = l1 ++ a :: l3 -> L' = l1 ++ l2 ++ l3 -> lweight pi1 + lweight pi2 <= n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : L' ⊦ b | lweight pi' < lweight pi1 + lweight pi2 } +
  { l0 & { p : l0 ⊦ a & RightRule p /\ lweight p <= lweight pi1 &
    forall m1 m2 c (q : m1 ++ l0 ++ m2 ⊦ c),
      { q' : m1 ++ l2 ++ m2 ⊦ c | lweight q' <= S (lweight q) } } }.
Proof.
intros HL HL' Hn Hside. subst L'.
assert (Hr : RightRule pi1 ->
  { pi' : l1 ++ l2 ++ l3 ⊦ b | lweight pi' < lweight pi1 + lweight pi2 } +
  { l0 & { p : l0 ⊦ a & RightRule p /\ lweight p <= lweight pi1 &
    forall m1 m2 c (q : m1 ++ l0 ++ m2 ⊦ c),
      { q' : m1 ++ l2 ++ m2 ⊦ c | lweight q' <= S (lweight q) } } }).
{ intros HR. right. exists l2. exists pi1; [ split; [ exact HR | lia ] | ].
  intros m1 m2 c q. exists q. wlin. }
pose proof (lweight_pos pi2) as Hpos2.
revert HL Hn Hside Hr.
destruct pi1 as [ a0 | l0 | x y a0 m1 m2 p | x y a0 m1 m2 p | x y l0 p q
                | x y a0 m1 m2 m3 Hm p q | x y l0 p | a0 m1 m2 | x y a0 m1 m2 p q
                | x y l0 p | x y l0 p | a0 m1 m2 p | | x0 v t a0 m1 m2 Ht p
                | x0 v l0 p | x0 v a0 m1 m2 p | x0 v t l0 Ht p ];
  intros HL Hn Hside Hr; cbn [lweight] in Hn;
  try (exact (Hr I)).
- (* identity *)
  left. subst L. exists pi2. wlin.
- (* with_left1 *)
  left. cut_ih IH p pi2 l1 l3 ((l1 ++ m1) ++ x :: (m2 ++ l3)) Hc.
  { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
  destruct Hc as [p' Hw]. fin (lwith_left1 y p').
- (* with_left2 *)
  left. cut_ih IH p pi2 l1 l3 ((l1 ++ m1) ++ x :: (m2 ++ l3)) Hc.
  { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
  destruct Hc as [p' Hw]. fin (lwith_left2 y p').
- (* map_left *)
  left. cut_ih IH q pi2 l1 l3 ((l1 ++ m1) ++ y :: (m3 ++ l3)) Hc.
  { intros Hbp Hl1. exfalso. specialize (Hside Hbp Hl1). destruct (Hm Hbp) as [_ Hm2]. len_tac. }
  destruct Hc as [q' Hw].
  assert (bp = true -> l1 ++ m1 = [] /\ length m2 = 1%nat) as Hm'.
  { intros Hbp. destruct (Hm Hbp) as [-> Hm2]. split; [ | exact Hm2 ].
    destruct l1 as [|z l1]; [ reflexivity | exfalso ].
    specialize (Hside Hbp ltac:(discriminate)). len_tac. }
  fin (lmap_left Hm' p q').
- (* zero_left *)
  left. fin (@lzero_left bp b (l1 ++ m1) (m2 ++ l3)).
- (* plus_left *)
  left. cut_ih IH p pi2 l1 l3 ((l1 ++ m1) ++ x :: (m2 ++ l3)) Hc1.
  { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
  cut_ih IH q pi2 l1 l3 ((l1 ++ m1) ++ y :: (m2 ++ l3)) Hc2.
  { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
  destruct Hc1 as [p' Hw1], Hc2 as [q' Hw2]. fin (lplus_left p' q').
- (* one_left *)
  assert ({bp = true /\ l1 <> []} + {bp = true -> l1 <> [] -> length (m1 ++ m2) = 1%nat})
    as [[Hbp Hl1] | Hs].
  { destruct (Bool.bool_dec bp true) as [Hbp|Hbp].
    - destruct l1 as [|z l1].
      + right. intros _ H. contradiction H. reflexivity.
      + left. split; [ exact Hbp | discriminate ].
    - right. intros H. contradiction. }
  + specialize (Hside Hbp Hl1).
    destruct m1; [ | exfalso; len_tac ].
    destruct m2; [ | exfalso; len_tac ].
    right. exists []. exists p.
    * split; [ apply RightRule_nil | wlin ].
    * intros k1 k2 c q. exists (lone_left q). simpl. lia.
  + left. cut_ih IH p pi2 l1 l3 ((l1 ++ m1) ++ (m2 ++ l3)) Hc; [ exact Hs | ].
    destruct Hc as [p' Hw]. fin (lone_left p').
- (* frl_left *)
  left. cut_ih IH p pi2 l1 l3 ((l1 ++ m1) ++ subs v t x0 :: (m2 ++ l3)) Hc.
  { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
  destruct Hc as [p' Hw]. fin (lfrl_left Ht p').
- (* exs_left *)
  left. destruct (lprove_fupz pi2) as [pi2' Hw2].
  cut_ih IH p pi2' (map fupz l1) (map fupz l3)
    (map fupz (l1 ++ m1) ++ subs v (dvar 0) (fupz x0) :: map fupz (m2 ++ l3)) Hc.
  { intros Hbp Hl1. assert (l1 <> []) as Hl1' by (intros ->; apply Hl1; reflexivity).
    specialize (Hside Hbp Hl1'). len_tac. }
  destruct Hc as [p' Hw]. fin (lexs_left p').
Qed.

Lemma cut_main n : cut_stmt n.
Proof.
induction n as [|n IH]; intros a b l1 l2 l3 L L' pi1 pi2 HL HL' Hn Hside; [ lia | ].
destruct (@commute1 n IH a b l1 l2 l3 L L' pi1 pi2 HL HL' ltac:(lia) Hside) as [Hc | [l0 [p [Hp Hwp] Hwrap]]];
  [ exact Hc | ].
subst L'.
pose proof (lweight_pos pi1) as Hpos1.
revert HL Hn.
destruct pi2 as [ b0 | k0 | x y c k1 k2 r | x y c k1 k2 r | x y k0 r1 r2
                | x y c k1 k2 k3 Hk q r | x y k0 r | c k1 k2 | x y c k1 k2 r1 r2
                | x y k0 r | x y k0 r | c k1 k2 r | | x0 v t c k1 k2 Ht r
                | x0 v k0 r | x0 v c k1 k2 r | x0 v t k0 Ht r ];
  intros HL Hn; cbn [lweight] in Hn.
- (* identity *)
  destruct l1 as [|z [|z' l1]]; inversion HL; subst.
  fin pi1.
- (* top *)
  fin (@ltop_right bp (l1 ++ l2 ++ l3)).
- (* with_left1 *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3. cut_ih IH pi1 r l1 (k ++ x :: k2) ((l1 ++ l2 ++ k) ++ x :: k2) Hc; [ exact Hside | ].
    destruct Hc as [r' Hw]. fin (lwith_left1 y r').
  + subst k1 a k2. destruct (right_with p Hp) as [p1 [p2 Hwp']].
    destruct (lprove_cast p1 (eq_sym (app_nil_r l0)) eq_refl) as [p1' Hw1'].
    destruct (Hwrap [] [] x p1') as [q Hq].
    cut_ih IH q r l1 l3 (l1 ++ l2 ++ l3) Hc.
    { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
    destruct Hc as [r' Hw]. fin r'.
  + subst l1 k2. cut_ih IH pi1 r (k1 ++ x :: k) l3 (k1 ++ x :: k ++ l2 ++ l3) Hc.
    { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    destruct Hc as [r' Hw]. fin (lwith_left1 y r').
- (* with_left2 *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3. cut_ih IH pi1 r l1 (k ++ x :: k2) ((l1 ++ l2 ++ k) ++ x :: k2) Hc; [ exact Hside | ].
    destruct Hc as [r' Hw]. fin (lwith_left2 y r').
  + subst k1 a k2. destruct (right_with p Hp) as [p1 [p2 Hwp']].
    destruct (lprove_cast p2 (eq_sym (app_nil_r l0)) eq_refl) as [p2' Hw2'].
    destruct (Hwrap [] [] x p2') as [q Hq].
    cut_ih IH q r l1 l3 (l1 ++ l2 ++ l3) Hc.
    { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
    destruct Hc as [r' Hw]. fin r'.
  + subst l1 k2. cut_ih IH pi1 r (k1 ++ x :: k) l3 (k1 ++ x :: k ++ l2 ++ l3) Hc.
    { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    destruct Hc as [r' Hw]. fin (lwith_left2 y r').
- (* with_right *)
  cut_ih IH pi1 r1 l1 l3 (l1 ++ l2 ++ l3) Hc1; [ exact Hside | ].
  cut_ih IH pi1 r2 l1 l3 (l1 ++ l2 ++ l3) Hc2; [ exact Hside | ].
  destruct Hc1 as [r1' Hw1], Hc2 as [r2' Hw2]. fin (lwith_right r1' r2').
- (* map_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3. cut_ih IH pi1 r l1 (k ++ y :: k3) ((l1 ++ l2 ++ k) ++ y :: k3) Hc; [ exact Hside | ].
    destruct Hc as [r' Hw].
    assert (bp = true -> l1 ++ l2 ++ k = [] /\ length k2 = 1%nat) as Hk'.
    { intros Hbp. exfalso. destruct (Hk Hbp) as [H _]. destruct l1; discriminate H. }
    fin (lmap_left Hk' q r').
  + subst k1 a l3. destruct (right_map p Hp) as [p0 Hwp'].
    destruct (lprove_cast p0 (eq_refl : l0 ++ [x] = [] ++ l0 ++ [x]) eq_refl) as [p0' Hw0'].
    destruct (Hwrap [] [x] y p0') as [s Hs].
    cut_ih IH q s l2 (@nil lform) (l2 ++ k2) Hc1.
    { intros Hbp _. apply (Hk Hbp). }
    destruct Hc1 as [s' Hw1].
    cut_ih IH s' r l1 k3 (l1 ++ l2 ++ k2 ++ k3) Hc2.
    { intros Hbp Hl1. exfalso. destruct (Hk Hbp) as [H _]. contradiction. }
    destruct Hc2 as [r' Hw2]. fin r'.
  + subst l1.
    destruct (elt_eq_app_dichotT _ _ _ _ _ Hk2) as [[j Hj1 Hj2] | [j Hj1 Hj2]].
    * subst k2 l3. cut_ih IH pi1 q k j (k ++ l2 ++ j) Hc.
      { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
      destruct Hc as [q' Hw].
      assert (bp = true -> k1 = [] /\ length (k ++ l2 ++ j) = 1%nat) as Hk'.
      { intros Hbp. destruct (Hk Hbp) as [Hk1 Hlen]. split; [ exact Hk1 | ].
        assert (length l2 = 1%nat) by (apply Hside; [ exact Hbp | destruct k1; discriminate ]).
        len_tac. }
      fin (lmap_left Hk' q' r).
    * subst k k3. cut_ih IH pi1 r (k1 ++ y :: j) l3 (k1 ++ y :: j ++ l2 ++ l3) Hc.
      { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
      destruct Hc as [r' Hw]. fin (lmap_left Hk q r').
- (* map_right *)
  cut_ih IH pi1 r l1 (l3 ++ [x]) ((l1 ++ l2 ++ l3) ++ [x]) Hc; [ exact Hside | ].
  destruct Hc as [r' Hw]. fin (lmap_right r').
- (* zero_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3. fin (@lzero_left bp c (l1 ++ l2 ++ k) k2).
  + subst k1 a k2. destruct (right_zero p Hp).
  + subst l1 k2. fin (@lzero_left bp c k1 (k ++ l2 ++ l3)).
- (* plus_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3.
    cut_ih IH pi1 r1 l1 (k ++ x :: k2) ((l1 ++ l2 ++ k) ++ x :: k2) Hc1; [ exact Hside | ].
    cut_ih IH pi1 r2 l1 (k ++ y :: k2) ((l1 ++ l2 ++ k) ++ y :: k2) Hc2; [ exact Hside | ].
    destruct Hc1 as [r1' Hw1], Hc2 as [r2' Hw2]. fin (lplus_left r1' r2').
  + subst k1 a k2. destruct (right_plus p Hp) as [[p0 Hwp'] | [p0 Hwp']].
    * destruct (lprove_cast p0 (eq_sym (app_nil_r l0)) eq_refl) as [p0' Hw0'].
      destruct (Hwrap [] [] x p0') as [q Hq].
      cut_ih IH q r1 l1 l3 (l1 ++ l2 ++ l3) Hc.
      { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
      destruct Hc as [r' Hw]. fin r'.
    * destruct (lprove_cast p0 (eq_sym (app_nil_r l0)) eq_refl) as [p0' Hw0'].
      destruct (Hwrap [] [] y p0') as [q Hq].
      cut_ih IH q r2 l1 l3 (l1 ++ l2 ++ l3) Hc.
      { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
      destruct Hc as [r' Hw]. fin r'.
  + subst l1 k2.
    cut_ih IH pi1 r1 (k1 ++ x :: k) l3 (k1 ++ x :: k ++ l2 ++ l3) Hc1.
    { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    cut_ih IH pi1 r2 (k1 ++ y :: k) l3 (k1 ++ y :: k ++ l2 ++ l3) Hc2.
    { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    destruct Hc1 as [r1' Hw1], Hc2 as [r2' Hw2]. fin (lplus_left r1' r2').
- (* plus_right1 *)
  cut_ih IH pi1 r l1 l3 (l1 ++ l2 ++ l3) Hc; [ exact Hside | ].
  destruct Hc as [r' Hw]. fin (lplus_right1 y r').
- (* plus_right2 *)
  cut_ih IH pi1 r l1 l3 (l1 ++ l2 ++ l3) Hc; [ exact Hside | ].
  destruct Hc as [r' Hw]. fin (lplus_right2 y r').
- (* one_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3. cut_ih IH pi1 r l1 (k ++ k2) ((l1 ++ l2 ++ k) ++ k2) Hc; [ exact Hside | ].
    destruct Hc as [r' Hw]. fin (lone_left r').
  + subst k1 a k2. pose proof (right_one p Hp) as ->.
    destruct (lprove_cast r (eq_refl : l1 ++ l3 = l1 ++ [] ++ l3) eq_refl) as [r0 Hw0].
    destruct (Hwrap l1 l3 c r0) as [r' Hw]. fin r'.
  + subst l1 k2. cut_ih IH pi1 r (k1 ++ k) l3 (k1 ++ k ++ l2 ++ l3) Hc.
    { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    destruct Hc as [r' Hw]. fin (lone_left r').
- (* one_right *)
  destruct l1; discriminate HL.
- (* frl_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3.
    cut_ih IH pi1 r l1 (k ++ subs v t x0 :: k2) ((l1 ++ l2 ++ k) ++ subs v t x0 :: k2) Hc; [ exact Hside | ].
    destruct Hc as [r' Hw]. fin (lfrl_left Ht r').
  + subst k1 a k2. destruct (right_frl p Hp) as [p0 Hwp'].
    destruct (@lprove_frl_inst v x0 t l0 Ht p0) as [p1 Hw1].
    destruct (lprove_cast p1 (eq_sym (app_nil_r l0)) eq_refl) as [p1' Hw1'].
    destruct (Hwrap [] [] _ p1') as [q Hq].
    cut_ih IH q r l1 l3 (l1 ++ l2 ++ l3) Hc.
    { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
    destruct Hc as [r' Hw]. fin r'.
  + subst l1 k2.
    cut_ih IH pi1 r (k1 ++ subs v t x0 :: k) l3 (k1 ++ subs v t x0 :: k ++ l2 ++ l3) Hc.
    { intros Hbp _. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    destruct Hc as [r' Hw]. fin (lfrl_left Ht r').
- (* frl_right *)
  destruct (lprove_fupz pi1) as [pi1' Hw1].
  cut_ih IH pi1' r (map fupz l1) (map fupz l3) (map fupz (l1 ++ l2 ++ l3)) Hc.
  { intros Hbp Hl1. assert (l1 <> []) as Hl1' by (intros ->; apply Hl1; reflexivity).
    specialize (Hside Hbp Hl1'). len_tac. }
  destruct Hc as [r' Hw]. fin (lfrl_right r').
- (* exs_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym HL)) as [[[k Hk1 Hk2] | [Hk1 [Hk2 Hk3]]] | [k Hk1 Hk2]].
  + subst k1 l3. destruct (lprove_fupz pi1) as [pi1' Hw1].
    cut_ih IH pi1' r (map fupz l1) (map fupz k ++ subs v (dvar 0) (fupz x0) :: map fupz k2)
      (map fupz (l1 ++ l2 ++ k) ++ subs v (dvar 0) (fupz x0) :: map fupz k2) Hc.
    { intros Hbp Hl1. assert (l1 <> []) as Hl1' by (intros ->; apply Hl1; reflexivity).
      specialize (Hside Hbp Hl1'). len_tac. }
    destruct Hc as [r' Hw]. fin (lexs_left r').
  + subst k1 a k2. destruct (right_exs p Hp) as [t Ht [p0 Hwp']].
    destruct (@lprove_exs_inst v x0 t c l1 l3 Ht r) as [r0 Hw0].
    destruct (lprove_cast p0 (eq_sym (app_nil_r l0)) eq_refl) as [p0' Hw0'].
    destruct (Hwrap [] [] _ p0') as [q Hq].
    cut_ih IH q r0 l1 l3 (l1 ++ l2 ++ l3) Hc.
    { intros Hbp Hl1. specialize (Hside Hbp Hl1). len_tac. }
    destruct Hc as [r' Hw]. fin r'.
  + subst l1 k2. destruct (lprove_fupz pi1) as [pi1' Hw1].
    cut_ih IH pi1' r (map fupz k1 ++ subs v (dvar 0) (fupz x0) :: map fupz k) (map fupz l3)
      (map fupz k1 ++ subs v (dvar 0) (fupz x0) :: map fupz (k ++ l2 ++ l3)) Hc.
    { intros Hbp _. rewrite length_map. apply Hside; [ exact Hbp | destruct k1; discriminate ]. }
    destruct Hc as [r' Hw]. fin (lexs_left r').
- (* exs_right *)
  cut_ih IH pi1 r l1 l3 (l1 ++ l2 ++ l3) Hc; [ exact Hside | ].
  destruct Hc as [r' Hw]. fin (lexs_right Ht r').
Qed.

Theorem lprove_trans_weight a b l1 l2 l3 (pi1 : l2 ⊦ a) (pi2 : l1 ++ a :: l3 ⊦ b) :
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : l1 ++ l2 ++ l3 ⊦ b | lweight pi' < lweight pi1 + lweight pi2 }.
Proof.
intros Hside.
exact (@cut_main (S (lweight pi1 + lweight pi2)) a b l1 l2 l3 _ _ pi1 pi2
         eq_refl eq_refl (Nat.lt_succ_diag_r _) Hside).
Qed.

End WithParameter.
