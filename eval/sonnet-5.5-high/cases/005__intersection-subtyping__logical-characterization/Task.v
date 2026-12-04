From Stdlib Require Import Lia.
From Stdlib Require Import List CRelationClasses.
Import ListNotations.

Set Implicit Arguments.

Notation "l · a" := (l ++ a :: nil) (at level 56, left associativity) : list_scope.
Infix "<=>" := iffT (at level 95, no associativity).

Fixpoint InT {A : Type} (a : A) (l : list A) : Type :=
  match l with
  | nil => False
  | b :: m => sum (b = a) (InT a m)
  end.

Definition Atom : Type := nat.

Inductive form := var (_ : Atom) | omega | inter (_ _ : form) | arrow (_ _ : form).

Notation Ω := omega.
Infix "∩" := inter (at level 35).
Infix "→" := arrow (right associativity, at level 39).

Reserved Notation "a ≤ b" (at level 70).

Inductive bcd_sub {lax : list (Atom -> form * form)} : crelation form :=
| bcd_identity a : a ≤ a
| bcd_trans a b c : a ≤ b -> b ≤ c -> a ≤ c
| bcd_omega_right a : a ≤ Ω
| bcd_inter_left1 a b : a ∩ b ≤ a
| bcd_inter_left2 a b : a ∩ b ≤ b
| bcd_inter_right a : a ≤ a ∩ a
| bcd_inter a b c d : a ≤ c -> b ≤ d -> a ∩ b ≤ c ∩ d
| bcd_arrow a b c d : c ≤ a -> b ≤ d -> a → b ≤ c → d
| bcd_arrow_inter a b c : (a → b) ∩ (a → c) ≤ a → b ∩ c
| bcd_arrow_omega : Ω ≤ Ω → Ω
| bcd_axiom ax x : InT ax lax -> fst (ax x) ≤ snd (ax x)
where "a ≤ b" := (bcd_sub a b).

Reserved Notation "a ❘ l ⊦ b" (at level 65, l at next level, b at next level).
Reserved Notation "a ❘ ⊦ b" (at level 65, b at next level).

Inductive sub : list form -> crelation form :=
| identity a : a ❘ ⊦ a
| omega_right a l : a ❘ l ⊦ Ω
| inter_left1 b a c l : a ❘ l ⊦ c -> a ∩ b ❘ l ⊦ c
| inter_left2 b a c l : a ❘ l ⊦ c -> b ∩ a ❘ l ⊦ c
| inter_right a b c l : c ❘ l ⊦ a -> c ❘ l ⊦ b -> c ❘ l ⊦ a ∩ b
| arrow_left a b c d l : c ❘ ⊦ a -> b ❘ l ⊦ d -> a → b ❘ c :: l ⊦ d
| arrow_right a b c l : c ❘ l · a ⊦ b -> c ❘ l ⊦ a → b
where "a ❘ l ⊦ b" := (sub l a b)
  and "a ❘ ⊦ b" := (sub nil a b).

Notation "a ⩽ b " := (@bcd_sub [] a b) (at level 70).


(* ---------- soundness: sequent => BCD ---------- *)

Fixpoint arrows (l : list form) (b : form) : form :=
  match l with
  | nil => b
  | c :: l' => c → arrows l' b
  end.

Lemma arrows_snoc l a b : arrows (l · a) b = arrows l (a → b).
Proof. induction l; simpl; congruence. Qed.

Lemma arrows_omega l : Ω ⩽ arrows l Ω.
Proof.
  induction l; simpl.
  - apply bcd_identity.
  - eapply bcd_trans; [apply bcd_arrow_omega|].
    apply bcd_arrow; [apply bcd_omega_right|assumption].
Qed.

Lemma arrows_inter l a b : arrows l a ∩ arrows l b ⩽ arrows l (a ∩ b).
Proof.
  induction l; simpl.
  - apply bcd_identity.
  - eapply bcd_trans; [apply bcd_arrow_inter|].
    apply bcd_arrow; [apply bcd_identity|assumption].
Qed.

Lemma sound l a b : a ❘ l ⊦ b -> a ⩽ arrows l b.
Proof.
  intros D; induction D; simpl.
  - apply bcd_identity.
  - eapply bcd_trans; [apply bcd_omega_right|apply arrows_omega].
  - eapply bcd_trans; [apply bcd_inter_left1|assumption].
  - eapply bcd_trans; [apply bcd_inter_left2|assumption].
  - eapply bcd_trans; [apply bcd_inter_right|].
    eapply bcd_trans; [exact (bcd_inter IHD1 IHD2)|apply arrows_inter].
  - apply bcd_arrow; assumption.
  - rewrite arrows_snoc in IHD. exact IHD.
Qed.

(* ---------- cut admissibility ---------- *)

Fixpoint size (a : form) : nat :=
  match a with
  | var _ => 1
  | omega => 1
  | inter a b => S (size a + size b)
  | arrow a b => S (size a + size b)
  end.

Lemma inv_inter l a d : a ❘ l ⊦ d -> forall b1 b2, d = b1 ∩ b2 ->
  (a ❘ l ⊦ b1) * (a ❘ l ⊦ b2).
Proof.
  intros D; induction D; intros b1 b2 E; try discriminate E.
  - subst. split.
    + apply inter_left1, identity.
    + apply inter_left2, identity.
  - destruct (IHD _ _ E) as [H1 H2]. split; apply inter_left1; assumption.
  - destruct (IHD _ _ E) as [H1 H2]. split; apply inter_left2; assumption.
  - injection E as <- <-. split; assumption.
  - destruct (IHD2 _ _ E) as [H1 H2]. split; apply arrow_left; assumption.
Qed.

Lemma inv_arrow l a d : a ❘ l ⊦ d -> forall b1 b2, d = b1 → b2 ->
  a ❘ l · b1 ⊦ b2.
Proof.
  intros D; induction D; intros b1 b2 E; try discriminate E.
  - subst. apply arrow_left; apply identity.
  - apply inter_left1. apply IHD; assumption.
  - apply inter_left2. apply IHD; assumption.
  - simpl. apply arrow_left; [assumption|]. apply IHD2; assumption.
  - injection E as <- <-. assumption.
Qed.

Lemma stack_cut b1 (cut1 : forall e a1, e ❘ ⊦ b1 -> b1 ❘ ⊦ a1 -> e ❘ ⊦ a1) l a x :
  a ❘ l ⊦ x -> forall l1 l2, l = l1 ++ b1 :: l2 -> forall e, e ❘ ⊦ b1 ->
  a ❘ l1 ++ e :: l2 ⊦ x.
Proof.
  intros D; induction D; intros l1 l2 E e He.
  - destruct l1; discriminate E.
  - apply omega_right.
  - apply inter_left1. eapply IHD; eassumption.
  - apply inter_left2. eapply IHD; eassumption.
  - apply inter_right; [eapply IHD1|eapply IHD2]; eassumption.
  - destruct l1 as [|c0 l1]; simpl in E; injection E as E1 E2.
    + subst. simpl. apply arrow_left; [|assumption].
      exact (cut1 _ _ He D1).
    + subst. simpl. apply arrow_left; [assumption|].
      eapply IHD2; reflexivity || eassumption.
  - subst l. apply arrow_right.
    assert (E : (l1 ++ b1 :: l2) · a = l1 ++ b1 :: (l2 · a)).
    { rewrite <- app_assoc. reflexivity. }
    specialize (IHD l1 (l2 · a) E e He).
    rewrite <- app_assoc. exact IHD.
Qed.

Lemma cut_aux n : forall b, size b < n -> forall m c, b ❘ m ⊦ c ->
  forall a l, a ❘ l ⊦ b -> a ❘ l ++ m ⊦ c.
Proof.
  induction n as [|n IHn]; intros b Hb.
  - destruct b; simpl in Hb; lia.
  - intros m c D. revert Hb. induction D; intros Hb a0 l0 DD.
    + rewrite app_nil_r. exact DD.
    + apply omega_right.
    + destruct (inv_inter DD eq_refl) as [DDa DDb].
      simpl in Hb. eapply IHn; [|eassumption|eassumption]. lia.
    + destruct (inv_inter DD eq_refl) as [DDa DDb].
      simpl in Hb. eapply IHn; [|eassumption|eassumption]. lia.
    + apply inter_right; [apply IHD1|apply IHD2]; assumption.
    + simpl in Hb.
      pose proof (inv_arrow DD eq_refl) as DD'.
      assert (Ha : size a < n) by lia.
      assert (Hb' : size b < n) by lia.
      pose proof (stack_cut (b1 := a)
        (fun e a1 h1 h2 => IHn a Ha [] a1 h2 e [] h1) DD' l0 [] eq_refl D1) as D3.
      pose proof (IHn b Hb' l d D2 a0 _ D3) as D4.
      rewrite <- app_assoc in D4. exact D4.
    + apply arrow_right. rewrite <- app_assoc. apply IHD; assumption.
Qed.

Lemma cut a b c : a ❘ ⊦ b -> b ❘ ⊦ c -> a ❘ ⊦ c.
Proof. intros. exact (@cut_aux (S (size b)) b ltac:(lia) _ _ X0 _ _ X). Qed.

Lemma complete a b : a ⩽ b -> a ❘ ⊦ b.
Proof.
  intros D; induction D.
  - apply identity.
  - eapply cut; eassumption.
  - apply omega_right.
  - apply inter_left1, identity.
  - apply inter_left2, identity.
  - apply inter_right; apply identity.
  - apply inter_right; [apply inter_left1|apply inter_left2]; assumption.
  - apply arrow_right. simpl. apply arrow_left; assumption.
  - apply arrow_right. simpl. apply inter_right.
    + apply inter_left1. apply arrow_left; apply identity.
    + apply inter_left2. apply arrow_left; apply identity.
  - apply arrow_right. apply omega_right.
  - destruct i.
Qed.

Theorem is_bcd_equiv a b : a ⩽ b <=> a ❘ ⊦ b.
Proof.
  split.
  - apply complete.
  - intros D. exact (sound D).
Qed.
