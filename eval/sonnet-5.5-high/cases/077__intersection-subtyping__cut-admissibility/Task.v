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

(** * Helper material: substitution of de Bruijn-like indices *)

Fixpoint dsubst (θ : nat -> lform) A :=
match A with
| dvar k => θ k
| var Y => var Y
| cst R => cst R
| lmap B C => lmap (dsubst θ B) (dsubst θ C)
| ltop => ltop
| lwith B C => lwith (dsubst θ B) (dsubst θ C)
| lzero => lzero
| lplus B C => lplus (dsubst θ B) (dsubst θ C)
| lone => lone
| lfrl X B => lfrl X (dsubst θ B)
| lexs X B => lexs X (dsubst θ B)
end.

Definition dlift (θ : nat -> lform) (n : nat) :=
match n with
| O => dvar 0
| S m => fupz (θ m)
end.

Definition dscons (b : lform) (n : nat) :=
match n with
| O => b
| S m => dvar m
end.

Lemma freevars_fup k A : freevars (fup k A) = freevars A.
Proof.
induction A; simpl; try reflexivity; try (rewrite IHA1, IHA2; reflexivity).
- destruct c; simpl; try reflexivity.
  destruct (n <? k); reflexivity.
- rewrite IHA; reflexivity.
- rewrite IHA; reflexivity.
Qed.

Lemma freevars_dsubst θ : (forall n, closed (θ n)) -> forall A,
  freevars (dsubst θ A) = freevars A.
Proof.
intros Hθ A.
induction A; simpl; try reflexivity; try (rewrite IHA1, IHA2; reflexivity).
- destruct c; simpl; try reflexivity.
  apply Hθ.
- rewrite IHA; reflexivity.
- rewrite IHA; reflexivity.
Qed.

Lemma subs_notin x C A : ~ In x (freevars A) -> subs x C A = A.
Proof.
induction A; simpl; intros Hn; try reflexivity; try (rewrite in_app_iff in Hn; rewrite IHA1, IHA2; [reflexivity|tauto|tauto]).
- destruct c; simpl; try reflexivity.
  destruct (Nat.eq_dec n x); [exfalso; apply Hn; left; assumption|reflexivity].
- destruct (Nat.eq_dec n x) as [|Hne]; simpl; [reflexivity|].
  rewrite IHA; [reflexivity|].
  intros H; apply Hn; apply in_in_remove; [congruence|assumption].
- destruct (Nat.eq_dec n x) as [|Hne]; simpl; [reflexivity|].
  rewrite IHA; [reflexivity|].
  intros H; apply Hn; apply in_in_remove; [congruence|assumption].
Qed.

Lemma dsubst_subs θ : (forall n, closed (θ n)) -> forall x C A,
  dsubst θ (subs x C A) = subs x (dsubst θ C) (dsubst θ A).
Proof.
intros Hθ x C A.
induction A; simpl; try reflexivity; try (rewrite IHA1, IHA2; reflexivity).
- destruct c; simpl.
  + symmetry; apply subs_notin; rewrite (Hθ n); intros [].
  + reflexivity.
  + destruct (Nat.eq_dec n x); reflexivity.
- destruct (Nat.eq_dec n x); simpl; rewrite ?IHA; reflexivity.
- destruct (Nat.eq_dec n x); simpl; rewrite ?IHA; reflexivity.
Qed.

Lemma dsubst_dlift_fup θ A : dsubst (dlift θ) (fupz A) = fupz (dsubst θ A).
Proof.
induction A; simpl; try reflexivity; try (rewrite IHA1, IHA2; reflexivity).
- destruct c; simpl; try reflexivity.
- rewrite IHA; reflexivity.
- rewrite IHA; reflexivity.
Qed.

Lemma dsubst_dscons_fup b A : dsubst (dscons b) (fupz A) = A.
Proof.
induction A; simpl; try reflexivity; try (rewrite IHA1, IHA2; reflexivity).
- destruct c; simpl; try reflexivity.
- rewrite IHA; reflexivity.
- rewrite IHA; reflexivity.
Qed.

Lemma closed_dlift θ : (forall n, closed (θ n)) -> forall n, closed (dlift θ n).
Proof.
intros Hθ [|n]; simpl; [reflexivity|].
rewrite freevars_fup; apply Hθ.
Qed.

Lemma closed_dscons b : closed b -> forall n, closed (dscons b n).
Proof.
intros Hb [|n]; simpl; [assumption|reflexivity].
Qed.

Lemma dsubst_dvar0 θ : dsubst θ (dvar 0) = θ O.
Proof. reflexivity. Qed.

Lemma dsubst_shift A : dsubst (fun n => dvar (S n)) A = fupz A.
Proof.
induction A; simpl; try reflexivity; try (rewrite IHA1, IHA2; reflexivity).
- rewrite IHA; reflexivity.
- rewrite IHA; reflexivity.
Qed.

Lemma closed_shift : forall n, closed ((fun n => dvar (S n)) n).
Proof. intros; reflexivity. Qed.

Lemma elt_split_T (A : Type) (L2 L3 M : list A) a l3 : L2 ++ L3 = M ++ a :: l3 ->
  {N : list A & L2 = M ++ a :: N /\ l3 = N ++ L3} + {P : list A & M = L2 ++ P /\ L3 = P ++ a :: l3}.
Proof.
revert M; induction L2 as [|z L2 IH]; intros M H; simpl in H.
- right; exists M; split; [reflexivity|assumption].
- destruct M as [|y M]; simpl in H.
  + injection H as H1 H2; subst; left; exists L2; split; reflexivity.
  + injection H as <- H; destruct (IH _ H) as [(N&->&->)|(P&->&->)].
    * left; exists N; split; reflexivity.
    * right; exists P; split; reflexivity.
Qed.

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

Ltac leq := list_simpl; try reflexivity.

Lemma lcast l l' c (e : l = l') (p : l ⊦ c) : { p' : l' ⊦ c | lweight p' = lweight p }.
Proof. subst; exists p; reflexivity. Defined.

Lemma lcast' l l' c (p : l ⊦ c) (e : l = l') : { p' : l' ⊦ c | lweight p' = lweight p }.
Proof. subst; exists p; reflexivity. Defined.

Lemma map_dlift_fup θ l : map (dsubst (dlift θ)) (map fupz l) = map fupz (map (dsubst θ) l).
Proof.
rewrite !map_map; apply map_ext; intros; apply dsubst_dlift_fup.
Qed.

Lemma lprove_dsubst l c (pi : l ⊦ c) : forall θ, (forall n, closed (θ n)) ->
  forall L C, L = map (dsubst θ) l -> C = dsubst θ c ->
  { pi' : L ⊦ C | lweight pi' = lweight pi }.
Proof.
induction pi; intros θ Hθ L C HL HC; subst C; subst L; list_simpl.
- exists lidentity; reflexivity.
- exists ltop_right; reflexivity.
- destruct (IHpi θ Hθ (map (dsubst θ) l1 ++ dsubst θ a :: map (dsubst θ) l2) (dsubst θ c)) as [p Hp];
    [leq|reflexivity|].
  exists (lwith_left1 p); simpl; lia.
- destruct (IHpi θ Hθ (map (dsubst θ) l1 ++ dsubst θ a :: map (dsubst θ) l2) (dsubst θ c)) as [p Hp];
    [leq|reflexivity|].
  exists (lwith_left2 p); simpl; lia.
- destruct (IHpi1 θ Hθ (map (dsubst θ) l) (dsubst θ a)) as [p1 Hp1]; [reflexivity..|].
  destruct (IHpi2 θ Hθ (map (dsubst θ) l) (dsubst θ b)) as [p2 Hp2]; [reflexivity..|].
  exists (lwith_right p1 p2); simpl; lia.
- match goal with H : bp = true -> _ |- _ => rename H into h end.
  destruct (IHpi1 θ Hθ (map (dsubst θ) l2) (dsubst θ a)) as [p1 Hp1]; [reflexivity..|].
  destruct (IHpi2 θ Hθ (map (dsubst θ) l1 ++ dsubst θ b :: map (dsubst θ) l3) (dsubst θ c)) as [p2 Hp2];
    [leq|reflexivity|].
  assert (h' : bp = true -> map (dsubst θ) l1 = [] /\ length (map (dsubst θ) l2) = 1%nat).
  { intros hb; destruct (h hb) as [H1 H2]; split; [rewrite H1; reflexivity|rewrite length_map; exact H2]. }
  exists (lmap_left h' p1 p2).
  simpl; list_simpl; lia.
- destruct (IHpi θ Hθ (map (dsubst θ) l ++ [dsubst θ a]) (dsubst θ b)) as [p Hp]; [leq|reflexivity|].
  exists (lmap_right p); simpl; lia.
- exists lzero_left; reflexivity.
- destruct (IHpi1 θ Hθ (map (dsubst θ) l1 ++ dsubst θ a :: map (dsubst θ) l2) (dsubst θ c)) as [p1 Hp1];
    [leq|reflexivity|].
  destruct (IHpi2 θ Hθ (map (dsubst θ) l1 ++ dsubst θ b :: map (dsubst θ) l2) (dsubst θ c)) as [p2 Hp2];
    [leq|reflexivity|].
  exists (lplus_left p1 p2); simpl; lia.
- destruct (IHpi θ Hθ (map (dsubst θ) l) (dsubst θ a)) as [p Hp]; [reflexivity..|].
  exists (lplus_right1 p); simpl; lia.
- destruct (IHpi θ Hθ (map (dsubst θ) l) (dsubst θ a)) as [p Hp]; [reflexivity..|].
  exists (lplus_right2 p); simpl; lia.
- destruct (IHpi θ Hθ (map (dsubst θ) l1 ++ map (dsubst θ) l2) (dsubst θ a)) as [p Hp]; [leq|reflexivity|].
  exists (lone_left p); simpl; lia.
- exists lone_right; reflexivity.
- destruct (IHpi θ Hθ (map (dsubst θ) l1 ++ subs x (dsubst θ b) (dsubst θ a) :: map (dsubst θ) l2)
    (dsubst θ c)) as [p Hp].
  { list_simpl. rewrite dsubst_subs by assumption. reflexivity. }
  { reflexivity. }
  assert (cl' : closed (dsubst θ b)) by (rewrite freevars_dsubst by assumption; assumption).
  exists (lfrl_left cl' p); simpl; lia.
- destruct (IHpi (dlift θ) (closed_dlift θ Hθ) (map fupz (map (dsubst θ) l))
    (subs x (dvar 0) (fupz (dsubst θ a)))) as [p Hp].
  { symmetry; apply map_dlift_fup. }
  { rewrite dsubst_subs by (apply closed_dlift; assumption).
    rewrite dsubst_dlift_fup. reflexivity. }
  exists (lfrl_right p); simpl; lia.
- destruct (IHpi (dlift θ) (closed_dlift θ Hθ)
    (map fupz (map (dsubst θ) l1) ++ subs x (dvar 0) (fupz (dsubst θ a)) :: map fupz (map (dsubst θ) l2))
    (fupz (dsubst θ c))) as [p Hp].
  { rewrite map_app; simpl; rewrite !map_dlift_fup.
    rewrite dsubst_subs by (apply closed_dlift; assumption).
    rewrite dsubst_dlift_fup. reflexivity. }
  { symmetry; apply dsubst_dlift_fup. }
  exists (lexs_left p); simpl; lia.
- destruct (IHpi θ Hθ (map (dsubst θ) l) (subs x (dsubst θ b) (dsubst θ a))) as [p Hp].
  { reflexivity. }
  { rewrite dsubst_subs by assumption. reflexivity. }
  assert (cl' : closed (dsubst θ b)) by (rewrite freevars_dsubst by assumption; assumption).
  exists (lexs_right cl' p); simpl; lia.
Defined.

Lemma lprove_fup l c (pi : l ⊦ c) : { pi' : map fupz l ⊦ fupz c | lweight pi' = lweight pi }.
Proof.
apply (lprove_dsubst pi (fun n => dvar (S n))).
- exact closed_shift.
- apply map_ext; intros; symmetry; apply dsubst_shift.
- symmetry; apply dsubst_shift.
Defined.

Lemma map_dsubst_fup b l : map (dsubst (dscons b)) (map fupz l) = l.
Proof.
rewrite map_map; induction l; simpl; [reflexivity|].
rewrite dsubst_dscons_fup, IHl; reflexivity.
Qed.

Definition CutStmt n := forall a b l1 l2 l3 (pi1 : l2 ⊦ a) (pi2 : l1 ++ a :: l3 ⊦ b),
  lweight pi1 + lweight pi2 < n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : l1 ++ l2 ++ l3 ⊦ b | lweight pi' < lweight pi1 + lweight pi2 }.

Definition is_right l a (pi : l ⊦ a) : Prop :=
match pi with
| ltop_right | lwith_right _ _ | lmap_right _ | lplus_right1 _ | lplus_right2 _
| lone_right | lfrl_right _ | lexs_right _ => True
| _ => False
end.

Definition RF (l2 : list lform) (a : lform) (w : nat) : Type :=
match a with
| lvar _ _ => False
| lmap a' b' => { p : l2 ++ [a'] ⊦ b' | lweight p < w }
| ltop => True
| lwith a' b' => ({ p : l2 ⊦ a' | lweight p < w } * { p : l2 ⊦ b' | lweight p < w })%type
| lzero => False
| lplus a' b' => ({ p : l2 ⊦ a' | lweight p < w } + { p : l2 ⊦ b' | lweight p < w })%type
| lone => ((l2 = []) + (l2 = [lone]))%type
| lfrl x a' => forall b, closed b -> { p : l2 ⊦ subs x b a' | lweight p < w }
| lexs x a' => { b : lform & (closed b * { p : l2 ⊦ subs x b a' | lweight p < w })%type }
end.

Lemma RF_of_right l a (pi : l ⊦ a) : is_right pi -> RF l a (lweight pi).
Proof.
destruct pi; simpl; intros H; try contradiction.
- exact I.
- split; [exists pi1|exists pi2]; lia.
- exists pi; lia.
- left; exists pi; lia.
- right; exists pi; lia.
- left; reflexivity.
- intros b Hb.
  assert (E1 : l = map (dsubst (dscons b)) (map fupz l)) by (symmetry; apply map_dsubst_fup).
  assert (E2 : subs x b a = dsubst (dscons b) (subs x (dvar 0) (fupz a))).
  { rewrite dsubst_subs by (apply closed_dscons; assumption).
    rewrite dsubst_dscons_fup. reflexivity. }
  destruct (lprove_dsubst pi (dscons b) (closed_dscons b Hb) E1 E2) as [p Hp].
  exists p; lia.
- exists b; split; [assumption|]. exists pi; lia.
Qed.

Lemma RF_one a w : RF [] a w -> RF [lone] a (S w).
Proof.
destruct a as [c n| | | | | | | |]; simpl; intros H; try assumption.
- destruct H as [p Hp]. exists (@lone_left bp _ [] [a1] p). simpl; lia.
- destruct H as [[p1 H1] [p2 H2]]. split.
  + exists (@lone_left bp _ [] [] p1); simpl; lia.
  + exists (@lone_left bp _ [] [] p2); simpl; lia.
- destruct H as [[p Hp]|[p Hp]].
  + left; exists (@lone_left bp _ [] [] p); simpl; lia.
  + right; exists (@lone_left bp _ [] [] p); simpl; lia.
- right; reflexivity.
- intros b Hb; destruct (H b Hb) as [p Hp]. exists (@lone_left bp _ [] [] p); simpl; lia.
- destruct H as [b [Hb [p Hp]]]. exists b; split; [assumption|].
  exists (@lone_left bp _ [] [] p); simpl; lia.
Qed.

Lemma empty_right l a (pi : l ⊦ a) : l = [] -> is_right pi.
Proof.
destruct pi; simpl; intros E; try exact I; exfalso;
  assert (Hl := f_equal (@length lform) E); rewrite ?length_app in Hl; simpl in Hl; lia.
Qed.

Unset Implicit Arguments.

Lemma lweight_pos l a (pi : l ⊦ a) : 0 < lweight pi.
Proof. destruct pi; simpl; lia. Qed.

Lemma lcast_sig l l' c k : { p : l ⊦ c | lweight p < k } -> l = l' -> { p : l' ⊦ c | lweight p < k }.
Proof. intros s e; subst; exact s. Defined.

Definition Sch (X : lform) (Y : list lform) :=
  forall A B c (p : A ++ Y ++ B ⊦ c), { q : A ++ X :: B ⊦ c | lweight q = S (lweight p) }.

Lemma sch_with1 a b : Sch (a ∧ b) [a].
Proof. intros A B c p. exists (@lwith_left1 bp a b c A B p). reflexivity. Defined.

Lemma sch_with2 a b : Sch (b ∧ a) [a].
Proof. intros A B c p. exists (@lwith_left2 bp a b c A B p). reflexivity. Defined.

Lemma sch_frl x a b (cl : closed b) : Sch (lfrl x a) [subs x b a].
Proof. intros A B c p. exists (@lfrl_left bp a x b c A B cl p). reflexivity. Defined.

Lemma sch_one : Sch lone [].
Proof. intros A B c p. exists (@lone_left bp c A B p). reflexivity. Defined.

Lemma comm1_unary n (IH : CutStmt n) X Y (R : Sch X Y) A B a (pi1' : A ++ Y ++ B ⊦ a) w (Ew : lweight pi1' = w)
  b l1 l3 (pi2 : l1 ++ a :: l3 ⊦ b) :
  w + lweight pi2 < n ->
  (bp = true -> l1 <> [] -> length (A ++ Y ++ B) = 1%nat) ->
  { pi' : l1 ++ (A ++ X :: B) ++ l3 ⊦ b | lweight pi' < S w + lweight pi2 }.
Proof.
intros Hw Hc.
destruct (IH _ _ _ _ _ pi1' pi2 ltac:(lia) Hc) as [r Hr].

destruct (lcast' (l' := (l1 ++ A) ++ Y ++ (B ++ l3)) r ltac:(leq)) as [r' Hr'].
destruct (R _ _ _ r') as [q Hq].
destruct (lcast' (l' := l1 ++ (A ++ X :: B) ++ l3) q ltac:(leq)) as [q' Hq'].
exists q'. lia.
Defined.

Lemma comm1_exs n (IH : CutStmt n) A B x a1 a
  (pi1' : map fupz A ++ subs x (dvar 0) (fupz a1) :: map fupz B ⊦ fupz a)
  b l1 l3 (pi2 : l1 ++ a :: l3 ⊦ b) :
  lweight pi1' + lweight pi2 < n ->
  (bp = true -> l1 <> [] -> length (A ++ lexs x a1 :: B) = 1%nat) ->
  { pi' : l1 ++ (A ++ lexs x a1 :: B) ++ l3 ⊦ b | lweight pi' < S (lweight pi1') + lweight pi2 }.
Proof.
intros Hw Hc.
destruct (lprove_fup pi2) as [p2 Hp2].
destruct (lcast' (l' := map fupz l1 ++ fupz a :: map fupz l3) p2 ltac:(leq)) as [p2' Hp2'].
destruct (IH _ _ _ _ _ pi1' p2') as [r Hr]; [lia| |].
{ intros h1 h2.
  assert (Hl := Hc h1 (fun E => h2 (f_equal (map fupz) E))).
  rewrite length_app in Hl; simpl in Hl.
  rewrite length_app; simpl; rewrite !length_map; lia. }
destruct (lcast' (l' := map fupz (l1 ++ A) ++ subs x (dvar 0) (fupz a1) :: map fupz (B ++ l3))
  r ltac:(leq)) as [r' Hr'].
destruct (lcast' (l' := l1 ++ (A ++ lexs x a1 :: B) ++ l3)
  (@lexs_left bp a1 x b (l1 ++ A) (B ++ l3) r') ltac:(leq)) as [q Hq].
exists q. simpl in Hq. simpl. lia.
Defined.

Lemma cut_pi1 n (IH : CutStmt n) l2 a (pi1 : l2 ⊦ a) :
  forall b l1 l3 (pi2 : l1 ++ a :: l3 ⊦ b),
  lweight pi1 + lweight pi2 <= n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : l1 ++ l2 ++ l3 ⊦ b | lweight pi' < lweight pi1 + lweight pi2 } + RF l2 a (lweight pi1).
Proof.
destruct pi1 as [a|l|a b c A B p|a b c A B p|a b l p1 p2|a b c A B C h p1 p2|a b l p|a A B|
  a b c A B p1 p2|a b l p|a b l p|a A B p| |a x b c A B cl p|a x l p|a x c A B p|a x b l cl p];
  intros b0 L1 L3 pi2 Hw Hc; pose proof (lweight_pos _ _ pi2) as Hpos.
- left; exists pi2; simpl; lia.
- right; apply RF_of_right; exact I.
- left.
  destruct (comm1_unary _ IH _ _ (sch_with1 a b) A B _ p (lweight p) eq_refl _ _ _ pi2 ltac:(simpl in Hw; lia)
    ltac:(intros h1 h2; assert (E := Hc h1 h2); rewrite !length_app in E; simpl in E;
          rewrite !length_app; simpl; lia)) as [r Hr].
  exists r; simpl; lia.
- left.
  destruct (comm1_unary _ IH _ _ (sch_with2 a b) A B _ p (lweight p) eq_refl _ _ _ pi2 ltac:(simpl in Hw; lia)
    ltac:(intros h1 h2; assert (E := Hc h1 h2); rewrite !length_app in E; simpl in E;
          rewrite !length_app; simpl; lia)) as [r Hr].
  exists r; simpl; lia.
- right; apply RF_of_right; exact I.
- left.
  assert (Hl1 : bp = true -> L1 = []).
  { intros hb. destruct L1 as [|y L1']; [reflexivity|]. exfalso.
    assert (E := Hc hb ltac:(discriminate)).
    destruct (h hb) as [H1 H2].
    rewrite !length_app in E; simpl in E; rewrite length_app in E. lia. }
  destruct (IH _ _ _ _ _ p2 pi2) as [r Hr].
  { simpl in Hw. lia. }
  { intros h1 h2. exfalso. apply h2. exact (Hl1 h1). }
  destruct (lcast' (l' := (L1 ++ A) ++ b :: (C ++ L3)) r ltac:(leq)) as [r' Hr'].
  assert (h' : bp = true -> L1 ++ A = [] /\ length B = 1%nat).
  { intros hb. destruct (h hb) as [H1 H2]. rewrite (Hl1 hb), H1. split; [reflexivity|exact H2]. }
  destruct (lcast' (l' := L1 ++ (A ++ b / a :: B ++ C) ++ L3)
    (@lmap_left bp a b b0 (L1 ++ A) B (C ++ L3) h' p1 r') ltac:(leq)) as [q Hq].
  exists q. simpl in *. lia.
- right; apply RF_of_right; exact I.
- left.
  destruct (lcast' (l' := L1 ++ (A ++ lzero :: B) ++ L3) (@lzero_left bp b0 (L1 ++ A) (B ++ L3))
    ltac:(leq)) as [q Hq].
  exists q. simpl in *. lia.
- left.
  destruct (IH _ _ _ _ _ p1 pi2) as [r1 Hr1].
  { simpl in Hw. lia. }
  { intros h1 h2. assert (E := Hc h1 h2). rewrite !length_app in E; simpl in E.
    rewrite !length_app; simpl; lia. }
  destruct (IH _ _ _ _ _ p2 pi2) as [r2 Hr2].
  { simpl in Hw. lia. }
  { intros h1 h2. assert (E := Hc h1 h2). rewrite !length_app in E; simpl in E.
    rewrite !length_app; simpl; lia. }
  destruct (lcast' (l' := (L1 ++ A) ++ a :: (B ++ L3)) r1 ltac:(leq)) as [r1' Hr1'].
  destruct (lcast' (l' := (L1 ++ A) ++ b :: (B ++ L3)) r2 ltac:(leq)) as [r2' Hr2'].
  destruct (lcast' (l' := L1 ++ (A ++ a ∨ b :: B) ++ L3)
    (@lplus_left bp a b b0 (L1 ++ A) (B ++ L3) r1' r2') ltac:(leq)) as [q Hq].
  exists q. simpl in *. lia.
- right; apply RF_of_right; exact I.
- right; apply RF_of_right; exact I.
- simpl in Hw. destruct (Bool.bool_dec bp true) as [Ht|Hf].
  + destruct L1 as [|y L1'].
    * left.
      destruct (comm1_unary _ IH _ _ sch_one A B _ p (lweight p) eq_refl _ _ _ pi2 ltac:(lia)
        ltac:(intros h1 h2; exfalso; apply h2; reflexivity)) as [r Hr].
      exists r; cbn [lweight]; lia.
    * right.
      assert (E := Hc Ht ltac:(discriminate)).
      rewrite length_app in E; simpl in E.
      assert (HA : A = []) by (apply length_zero_iff_nil; lia).
      assert (HB : B = []) by (apply length_zero_iff_nil; lia).
      subst A B.
      exact (RF_one _ _ (RF_of_right p (empty_right p eq_refl))).
  + left.
    destruct (comm1_unary _ IH _ _ sch_one A B _ p (lweight p) eq_refl _ _ _ pi2 ltac:(lia)
      ltac:(intros h1 h2; exfalso; exact (Hf h1))) as [r Hr].
    exists r; simpl; lia.
- right; apply RF_of_right; exact I.
- left.
  destruct (comm1_unary _ IH _ _ (sch_frl x a b cl) A B _ p (lweight p) eq_refl _ _ _ pi2 ltac:(simpl in Hw; lia)
    ltac:(intros h1 h2; assert (E := Hc h1 h2); rewrite !length_app in E; simpl in E;
          rewrite !length_app; simpl; lia)) as [r Hr].
  exists r; simpl; lia.
- right; apply RF_of_right; exact I.
- left.
  destruct (comm1_exs _ IH A B x a _ p _ _ _ pi2 ltac:(simpl in Hw; lia)
    ltac:(intros h1 h2; exact (Hc h1 h2))) as [r Hr].
  exists r; simpl; lia.
- right; apply RF_of_right; exact I.
Defined.

Lemma nonnil_app_cons (A : Type) (L : list A) x M : L ++ x :: M <> [].
Proof. destruct L; discriminate. Qed.

Lemma comm2_unary n (IH : CutStmt n) X Y (R : Sch X Y) a l1 l2 l3 (pi1 : l2 ⊦ a)
  L1 L2 c (p : L1 ++ Y ++ L2 ⊦ c) w (Ew : lweight p = w) :
  l1 ++ a :: l3 = L1 ++ X :: L2 ->
  lweight pi1 + S w <= n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  (l1 = L1 /\ a = X /\ l3 = L2) +
  { pi' : l1 ++ l2 ++ l3 ⊦ c | lweight pi' < lweight pi1 + S w }.
Proof.
intros E Hw Hc.
destruct (elt_eq_elt_trichotT _ _ _ _ _ _ E) as [[[M E1 E2]|[E1 [E2 E3]]]|[M E1 E2]].
- subst L1 l3. right.
  destruct (lcast' (l' := l1 ++ a :: (M ++ Y ++ L2)) p ltac:(leq)) as [p' Hp'].
  destruct (IH _ _ _ _ _ pi1 p' ltac:(lia) Hc) as [r Hr].
  destruct (lcast' (l' := (l1 ++ l2 ++ M) ++ Y ++ L2) r ltac:(leq)) as [r' Hr'].
  destruct (R _ _ _ r') as [q Hq].
  destruct (lcast' (l' := l1 ++ l2 ++ (M ++ X :: L2)) q ltac:(leq)) as [q' Hq'].
  exists q'. lia.
- left. auto.
- subst l1 L2. right.
  destruct (lcast' (l' := (L1 ++ Y ++ M) ++ a :: l3) p ltac:(leq)) as [p' Hp'].
  destruct (IH _ _ _ _ _ pi1 p' ltac:(lia) (fun h _ => Hc h (nonnil_app_cons _ _ _ _))) as [r Hr].
  destruct (lcast' (l' := L1 ++ Y ++ (M ++ l2 ++ l3)) r ltac:(leq)) as [r' Hr'].
  destruct (R _ _ _ r') as [q Hq].
  destruct (lcast' (l' := (L1 ++ X :: M) ++ l2 ++ l3) q ltac:(leq)) as [q' Hq'].
  exists q'. lia.
Defined.

Definition Sch2 (X : lform) (Y Z : list lform) :=
  forall A B c (p : A ++ Y ++ B ⊦ c) (p' : A ++ Z ++ B ⊦ c),
  { q : A ++ X :: B ⊦ c | lweight q = S (max (lweight p) (lweight p')) }.

Lemma sch_plus a b : Sch2 (a ∨ b) [a] [b].
Proof. intros A B c p p'. exists (@lplus_left bp a b c A B p p'). reflexivity. Defined.

Lemma comm2_binary n (IH : CutStmt n) X Y Z (R : Sch2 X Y Z) a l1 l2 l3 (pi1 : l2 ⊦ a)
  L1 L2 c (p : L1 ++ Y ++ L2 ⊦ c) (p' : L1 ++ Z ++ L2 ⊦ c) w w' (Ew : lweight p = w) (Ew' : lweight p' = w') :
  l1 ++ a :: l3 = L1 ++ X :: L2 ->
  lweight pi1 + S (max w w') <= n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  (l1 = L1 /\ a = X /\ l3 = L2) +
  { pi' : l1 ++ l2 ++ l3 ⊦ c | lweight pi' < lweight pi1 + S (max w w') }.
Proof.
intros E Hw Hc.
destruct (elt_eq_elt_trichotT _ _ _ _ _ _ E) as [[[M E1 E2]|[E1 [E2 E3]]]|[M E1 E2]].
- subst L1 l3. right.
  destruct (lcast' (l' := l1 ++ a :: (M ++ Y ++ L2)) p ltac:(leq)) as [q1 Hq1].
  destruct (lcast' (l' := l1 ++ a :: (M ++ Z ++ L2)) p' ltac:(leq)) as [q2 Hq2].
  destruct (IH _ _ _ _ _ pi1 q1 ltac:(lia) Hc) as [r1 Hr1].
  destruct (IH _ _ _ _ _ pi1 q2 ltac:(lia) Hc) as [r2 Hr2].
  destruct (lcast' (l' := (l1 ++ l2 ++ M) ++ Y ++ L2) r1 ltac:(leq)) as [r1' Hr1'].
  destruct (lcast' (l' := (l1 ++ l2 ++ M) ++ Z ++ L2) r2 ltac:(leq)) as [r2' Hr2'].
  destruct (R _ _ _ r1' r2') as [q Hq].
  destruct (lcast' (l' := l1 ++ l2 ++ (M ++ X :: L2)) q ltac:(leq)) as [q' Hq'].
  exists q'. lia.
- left. auto.
- subst l1 L2. right.
  destruct (lcast' (l' := (L1 ++ Y ++ M) ++ a :: l3) p ltac:(leq)) as [q1 Hq1].
  destruct (lcast' (l' := (L1 ++ Z ++ M) ++ a :: l3) p' ltac:(leq)) as [q2 Hq2].
  destruct (IH _ _ _ _ _ pi1 q1 ltac:(lia) (fun h _ => Hc h (nonnil_app_cons _ _ _ _))) as [r1 Hr1].
  destruct (IH _ _ _ _ _ pi1 q2 ltac:(lia) (fun h _ => Hc h (nonnil_app_cons _ _ _ _))) as [r2 Hr2].
  destruct (lcast' (l' := L1 ++ Y ++ (M ++ l2 ++ l3)) r1 ltac:(leq)) as [r1' Hr1'].
  destruct (lcast' (l' := L1 ++ Z ++ (M ++ l2 ++ l3)) r2 ltac:(leq)) as [r2' Hr2'].
  destruct (R _ _ _ r1' r2') as [q Hq].
  destruct (lcast' (l' := (L1 ++ X :: M) ++ l2 ++ l3) q ltac:(leq)) as [q' Hq'].
  exists q'. lia.
Defined.

Lemma comm2_exs n (IH : CutStmt n) x a1 a l1 l2 l3 (pi1 : l2 ⊦ a)
  L1 L2 c (p : map fupz L1 ++ subs x (dvar 0) (fupz a1) :: map fupz L2 ⊦ fupz c) w (Ew : lweight p = w) :
  l1 ++ a :: l3 = L1 ++ lexs x a1 :: L2 ->
  lweight pi1 + S w <= n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  (l1 = L1 /\ a = lexs x a1 /\ l3 = L2) +
  { pi' : l1 ++ l2 ++ l3 ⊦ c | lweight pi' < lweight pi1 + S w }.
Proof.
intros E Hw Hc.
destruct (lprove_fup pi1) as [p1s Hp1s].
destruct (elt_eq_elt_trichotT _ _ _ _ _ _ E) as [[[M E1 E2]|[E1 [E2 E3]]]|[M E1 E2]].
- subst L1 l3. right.
  destruct (lcast' (l' := map fupz l1 ++ fupz a :: (map fupz M ++ subs x (dvar 0) (fupz a1) :: map fupz L2))
    p ltac:(leq)) as [p' Hp'].
  destruct (IH _ _ _ _ _ p1s p' ltac:(lia)) as [r Hr].
  { intros h1 h2. rewrite length_map. apply Hc; [assumption|]. intros E0; apply h2; rewrite E0; reflexivity. }
  destruct (lcast' (l' := map fupz (l1 ++ l2 ++ M) ++ subs x (dvar 0) (fupz a1) :: map fupz L2) r
    ltac:(leq)) as [r' Hr'].
  destruct (lcast' (l' := l1 ++ l2 ++ (M ++ lexs x a1 :: L2))
    (@lexs_left bp a1 x c (l1 ++ l2 ++ M) L2 r') ltac:(leq)) as [q' Hq'].
  exists q'. simpl in Hq'. lia.
- left. auto.
- subst l1 L2. right.
  destruct (lcast' (l' := (map fupz L1 ++ subs x (dvar 0) (fupz a1) :: map fupz M) ++ fupz a :: map fupz l3)
    p ltac:(leq)) as [p' Hp'].
  destruct (IH _ _ _ _ _ p1s p' ltac:(lia)) as [r Hr].
  { intros h1 h2. rewrite length_map. apply Hc; [assumption|]. apply nonnil_app_cons. }
  destruct (lcast' (l' := map fupz L1 ++ subs x (dvar 0) (fupz a1) :: map fupz (M ++ l2 ++ l3)) r
    ltac:(leq)) as [r' Hr'].
  destruct (lcast' (l' := (L1 ++ lexs x a1 :: M) ++ l2 ++ l3)
    (@lexs_left bp a1 x c L1 (M ++ l2 ++ l3) r') ltac:(leq)) as [q' Hq'].
  exists q'. simpl in Hq'. lia.
Defined.

Lemma cut_step n (IH : CutStmt n) LL B0 (pi2 : LL ⊦ B0) :
  forall a l1 l3 l2 (pi1 : l2 ⊦ a),
  LL = l1 ++ a :: l3 ->
  RF l2 a (lweight pi1) ->
  lweight pi1 + lweight pi2 <= n ->
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : l1 ++ l2 ++ l3 ⊦ B0 | lweight pi' < lweight pi1 + lweight pi2 }.
Proof.
destruct pi2 as [c|l|a' b' c L1 L2 p|a' b' c L1 L2 p|a' b' l p1 p2|a' b' c L1 L2 L3 h q1 q2|a' b' l p
  |a' L1 L2|a' b' c L1 L2 p1 p2|a' b' l p|a' b' l p|a' L1 L2 p| |a' x b' c L1 L2 cl p|a' x l p
  |a' x c L1 L2 p|a' x b' l cl p];
  intros a l1 l3 l2 pi1 E Hrf Hw Hc; pose proof (lweight_pos _ _ pi1) as Hpos1.
- (* identity *)
  destruct l1 as [|y l1']; simpl in E.
  + injection E as E1 E2. subst.
    destruct (lcast' (l' := [] ++ l2 ++ []) pi1 ltac:(leq)) as [q Hq].
    exists q. simpl in *. lia.
  + exfalso. injection E as E1 E2. destruct l1'; discriminate.
- (* top *)
  exists (ltop_right _). simpl. lia.
- (* with_left1 *)
  simpl in Hw.
  destruct (comm2_unary _ IH _ _ (sch_with1 a' b') a l1 l2 l3 pi1 L1 L2 c p (lweight p) eq_refl
    (eq_sym E) ltac:(lia) Hc) as [(E1 & E2 & E3)|[r Hr]].
  + subst. cbn in Hrf. destruct Hrf as [[pa Hpa] [pb Hpb]].
    destruct (IH _ _ _ _ _ pa p ltac:(lia) Hc) as [r Hr].
    exists r. simpl. lia.
  + exists r. simpl. lia.
- (* with_left2 *)
  simpl in Hw.
  destruct (comm2_unary _ IH _ _ (sch_with2 a' b') a l1 l2 l3 pi1 L1 L2 c p (lweight p) eq_refl
    (eq_sym E) ltac:(lia) Hc) as [(E1 & E2 & E3)|[r Hr]].
  + subst. cbn in Hrf. destruct Hrf as [[pb Hpb] [pa Hpa]].
    destruct (IH _ _ _ _ _ pa p ltac:(lia) Hc) as [r Hr].
    exists r. simpl. lia.
  + exists r. simpl. lia.
- (* with_right *)
  subst l. simpl in Hw.
  destruct (IH _ _ _ _ _ pi1 p1 ltac:(lia) Hc) as [r1 Hr1].
  destruct (IH _ _ _ _ _ pi1 p2 ltac:(lia) Hc) as [r2 Hr2].
  exists (lwith_right r1 r2). simpl. lia.
- (* map_left *)
  simpl in Hw.
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym E)) as [[[M E1 E2]|[E1 [E2 E3]]]|[M E1 E2]].
  + subst L1 l3.
    destruct (lcast' (l' := l1 ++ a :: (M ++ b' :: L3)) q2 ltac:(leq)) as [q2' Hq2'].
    destruct (IH _ _ _ _ _ pi1 q2' ltac:(lia) Hc) as [r Hr].
    destruct (lcast' (l' := (l1 ++ l2 ++ M) ++ b' :: L3) r ltac:(leq)) as [r' Hr'].
    assert (h' : bp = true -> l1 ++ l2 ++ M = [] /\ length L2 = 1%nat).
    { intros hb. exfalso. destruct (h hb) as [H1 _]. destruct l1; discriminate. }
    destruct (lcast' (l' := l1 ++ l2 ++ (M ++ b' / a' :: L2 ++ L3))
      (@lmap_left bp a' b' c (l1 ++ l2 ++ M) L2 L3 h' q1 r') ltac:(leq)) as [q Hq].
    exists q. simpl in Hq. simpl. lia.
  + subst. cbn in Hrf. destruct Hrf as [p Hp].
    destruct (IH _ _ _ _ _ q1 p ltac:(lia)) as [r1 Hr1].
    { intros hb _. exact (proj2 (h hb)). }
    destruct (lcast' (l' := l2 ++ L2) r1 ltac:(leq)) as [r1' Hr1'].
    destruct (IH _ _ _ _ _ r1' q2 ltac:(lia)) as [r2 Hr2].
    { intros hb h2. exfalso. apply h2. exact (proj1 (h hb)). }
    destruct (lcast' (l' := L1 ++ l2 ++ (L2 ++ L3)) r2 ltac:(leq)) as [r2' Hr2'].
    exists r2'. simpl. lia.
  + subst l1.
    destruct (elt_split_T _ _ _ _ _ (eq_sym E2)) as [(N & E3 & E4)|(P & E3 & E4)].
    * subst L2 l3.
      destruct (IH _ _ _ _ _ pi1 q1 ltac:(lia)) as [r1 Hr1].
      { intros hb h2. exfalso. destruct (h hb) as [_ H2].
        rewrite length_app in H2; simpl in H2.
        destruct M; [apply h2; reflexivity|simpl in H2; lia]. }
      assert (h' : bp = true -> L1 = [] /\ length (M ++ l2 ++ N) = 1%nat).
      { intros hb. destruct (h hb) as [H1 H2]. split; [exact H1|].
        rewrite length_app in H2; simpl in H2.
        assert (HM : M = []) by (apply length_zero_iff_nil; lia).
        assert (HN : N = []) by (apply length_zero_iff_nil; lia).
        subst M N. simpl. rewrite app_nil_r. apply (Hc hb (nonnil_app_cons _ _ _ _)). }
      destruct (lcast' (l' := (L1 ++ b' / a' :: M) ++ l2 ++ (N ++ L3))
        (@lmap_left bp a' b' c L1 (M ++ l2 ++ N) L3 h' r1 q2) ltac:(leq)) as [q Hq].
      exists q. simpl in Hq. simpl. lia.
    * subst M L3.
      destruct (lcast' (l' := (L1 ++ b' :: P) ++ a :: l3) q2 ltac:(leq)) as [q2' Hq2'].
      destruct (IH _ _ _ _ _ pi1 q2' ltac:(lia)
        (fun hb _ => Hc hb (nonnil_app_cons _ _ _ _))) as [r Hr].
      destruct (lcast' (l' := L1 ++ b' :: (P ++ l2 ++ l3)) r ltac:(leq)) as [r' Hr'].
      destruct (lcast' (l' := (L1 ++ b' / a' :: (L2 ++ P)) ++ l2 ++ l3)
        (@lmap_left bp a' b' c L1 L2 (P ++ l2 ++ l3) h q1 r') ltac:(leq)) as [q Hq].
      exists q. simpl in Hq. simpl. lia.
- (* map_right *)
  subst l. simpl in Hw.
  destruct (lcast' (l' := l1 ++ a :: (l3 ++ [a'])) p ltac:(leq)) as [p' Hp'].
  destruct (IH _ _ _ _ _ pi1 p' ltac:(lia) Hc) as [r Hr].
  destruct (lcast' (l' := (l1 ++ l2 ++ l3) ++ [a']) r ltac:(leq)) as [r' Hr'].
  exists (@lmap_right bp a' b' (l1 ++ l2 ++ l3) r'). simpl. lia.
- (* zero_left *)
  destruct (elt_eq_elt_trichotT _ _ _ _ _ _ (eq_sym E)) as [[[M E1 E2]|[E1 [E2 E3]]]|[M E1 E2]].
  + subst L1 l3.
    destruct (lcast' (l' := l1 ++ l2 ++ (M ++ lzero :: L2)) (@lzero_left bp a' (l1 ++ l2 ++ M) L2)
      ltac:(leq)) as [q Hq].
    exists q. simpl in *. lia.
  + subst. cbn in Hrf. contradiction.
  + subst l1 L2.
    destruct (lcast' (l' := (L1 ++ lzero :: M) ++ l2 ++ l3) (@lzero_left bp a' L1 (M ++ l2 ++ l3))
      ltac:(leq)) as [q Hq].
    exists q. simpl in *. lia.
- (* plus_left *)
  simpl in Hw.
  destruct (comm2_binary _ IH _ _ _ (sch_plus a' b') a l1 l2 l3 pi1 L1 L2 c p1 p2
    (lweight p1) (lweight p2) eq_refl eq_refl (eq_sym E) ltac:(lia) Hc) as [(E1 & E2 & E3)|[r Hr]].
  + subst. cbn in Hrf. destruct Hrf as [[pa Hpa]|[pb Hpb]].
    * destruct (IH _ _ _ _ _ pa p1 ltac:(lia) Hc) as [r Hr].
      exists r. simpl. lia.
    * destruct (IH _ _ _ _ _ pb p2 ltac:(lia) Hc) as [r Hr].
      exists r. simpl. lia.
  + exists r. simpl. lia.
- (* plus_right1 *)
  subst l. simpl in Hw.
  destruct (IH _ _ _ _ _ pi1 p ltac:(lia) Hc) as [r Hr].
  exists (@lplus_right1 bp a' b' _ r). simpl. lia.
- (* plus_right2 *)
  subst l. simpl in Hw.
  destruct (IH _ _ _ _ _ pi1 p ltac:(lia) Hc) as [r Hr].
  exists (@lplus_right2 bp a' b' _ r). simpl. lia.
- (* one_left *)
  simpl in Hw.
  destruct (comm2_unary _ IH _ _ sch_one a l1 l2 l3 pi1 L1 L2 a' p (lweight p) eq_refl
    (eq_sym E) ltac:(lia) Hc) as [(E1 & E2 & E3)|[r Hr]].
  + subst. cbn in Hrf. destruct Hrf as [E4|E4]; subst l2.
    * destruct (lcast' (l' := L1 ++ [] ++ L2) p ltac:(leq)) as [q Hq].
      exists q. simpl in *. lia.
    * destruct (lcast' (l' := L1 ++ [lone] ++ L2) (@lone_left bp a' L1 L2 p) ltac:(leq)) as [q Hq].
      exists q. simpl in *. lia.
  + exists r. simpl. lia.
- (* one_right *)
  exfalso. destruct l1; discriminate.
- (* frl_left *)
  simpl in Hw.
  destruct (comm2_unary _ IH _ _ (sch_frl x a' b' cl) a l1 l2 l3 pi1 L1 L2 c p (lweight p) eq_refl
    (eq_sym E) ltac:(lia) Hc) as [(E1 & E2 & E3)|[r Hr]].
  + subst. cbn in Hrf. destruct (Hrf b' cl) as [pa Hpa].
    destruct (IH _ _ _ _ _ pa p ltac:(lia) Hc) as [r Hr].
    exists r. simpl. lia.
  + exists r. simpl. lia.
- (* frl_right *)
  subst l. simpl in Hw.
  destruct (lprove_fup pi1) as [p1s Hp1s].
  destruct (lcast' (l' := map fupz l1 ++ fupz a :: map fupz l3) p ltac:(leq)) as [p' Hp'].
  destruct (IH _ _ _ _ _ p1s p' ltac:(lia)) as [r Hr].
  { intros h1 h2. rewrite length_map. apply Hc; [assumption|]. intros E0; apply h2; rewrite E0; reflexivity. }
  destruct (lcast' (l' := map fupz (l1 ++ l2 ++ l3)) r ltac:(leq)) as [r' Hr'].
  exists (@lfrl_right bp a' x (l1 ++ l2 ++ l3) r'). simpl. lia.
- (* exs_left *)
  simpl in Hw.
  destruct (comm2_exs _ IH x a' a l1 l2 l3 pi1 L1 L2 c p (lweight p) eq_refl
    (eq_sym E) ltac:(lia) Hc) as [(E1 & E2 & E3)|[r Hr]].
  + subst. cbn in Hrf. destruct Hrf as [b0 [Hb [pa Hpa]]].
    assert (E1 : L1 ++ subs x b0 a' :: L2 = map (dsubst (dscons b0))
      (map fupz L1 ++ subs x (dvar 0) (fupz a') :: map fupz L2)).
    { rewrite map_app; simpl. rewrite !map_dsubst_fup.
      rewrite dsubst_subs by (apply closed_dscons; assumption).
      rewrite dsubst_dscons_fup. reflexivity. }
    destruct (lprove_dsubst p (dscons b0) (closed_dscons b0 Hb) (L := L1 ++ subs x b0 a' :: L2) (C := c)
      E1 (eq_sym (dsubst_dscons_fup b0 c))) as [p' Hp'].
    destruct (IH _ _ _ _ _ pa p' ltac:(lia) Hc) as [r Hr].
    exists r. simpl. lia.
  + exists r. simpl. lia.
- (* exs_right *)
  subst l. simpl in Hw.
  destruct (IH _ _ _ _ _ pi1 p ltac:(lia) Hc) as [r Hr].
  exists (@lexs_right bp a' x b' _ cl r). simpl. lia.
Defined.

Lemma cut_all n : CutStmt n.
Proof.
induction n as [|n IH].
- intros a b l1 l2 l3 pi1 pi2 Hw. pose proof (lweight_pos _ _ pi1). lia.
- intros a b l1 l2 l3 pi1 pi2 Hw Hc.
  destruct (cut_pi1 n IH l2 a pi1 b l1 l3 pi2 ltac:(lia) Hc) as [res|Hrf]; [exact res|].
  exact (cut_step n IH _ _ pi2 a l1 l3 l2 pi1 eq_refl Hrf ltac:(lia) Hc).
Defined.

Set Implicit Arguments.

Theorem lprove_trans_weight a b l1 l2 l3 (pi1 : l2 ⊦ a) (pi2 : l1 ++ a :: l3 ⊦ b) :
  (bp = true -> l1 <> [] -> length l2 = 1%nat) ->
  { pi' : l1 ++ l2 ++ l3 ⊦ b | lweight pi' < lweight pi1 + lweight pi2 }.

Proof.
intros Hc.
exact (cut_all (S (lweight pi1 + lweight pi2)) a b l1 l2 l3 pi1 pi2 (Nat.lt_succ_diag_r _) Hc).
Qed.

End WithParameter.
