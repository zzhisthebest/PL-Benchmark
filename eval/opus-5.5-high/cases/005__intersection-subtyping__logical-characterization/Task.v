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
(** * From sequents to BCD *)

Definition arrows (l : list form) (b : form) := fold_right arrow b l.

Lemma bcd_omega_arrows l : Ω ⩽ arrows l Ω.
Proof.
induction l as [|x l IH]; simpl.
- apply bcd_identity.
- eapply bcd_trans; [ apply bcd_arrow_omega | ].
  apply bcd_arrow; [ apply bcd_omega_right | exact IH ].
Qed.

Lemma bcd_inter_arrows l a b : arrows l a ∩ arrows l b ⩽ arrows l (a ∩ b).
Proof.
induction l as [|x l IH]; simpl.
- apply bcd_identity.
- eapply bcd_trans; [ apply bcd_arrow_inter | ].
  apply bcd_arrow; [ apply bcd_identity | exact IH ].
Qed.

Lemma sub_to_bcd l a b : a ❘ l ⊦ b -> a ⩽ arrows l b.
Proof.
induction 1 as [ a | a l | b a c l _ IH | b a c l _ IH | a b c l _ IH1 _ IH2
               | a b c d l _ IH1 _ IH2 | a b c l _ IH ]; simpl.
- apply bcd_identity.
- eapply bcd_trans; [ apply bcd_omega_right | apply bcd_omega_arrows ].
- eapply bcd_trans; [ apply bcd_inter_left1 | exact IH ].
- eapply bcd_trans; [ apply bcd_inter_left2 | exact IH ].
- eapply bcd_trans; [ apply bcd_inter_right | ].
  eapply bcd_trans; [ apply bcd_inter; [ exact IH1 | exact IH2 ] | ].
  apply bcd_inter_arrows.
- apply bcd_arrow; assumption.
- unfold arrows in *. rewrite fold_right_app in IH. exact IH.
Qed.

(** * Cut elimination *)

Definition cut_prop b := forall a c l1 l2, a ❘ l1 ⊦ b -> b ❘ l2 ⊦ c -> a ❘ l1 ++ l2 ⊦ c.

Lemma subst_list x z : (forall a c, a ❘ ⊦ x -> x ❘ ⊦ c -> a ❘ ⊦ c) -> z ❘ ⊦ x ->
  forall l a c, a ❘ l ⊦ c -> forall l1 l2, l = l1 ++ x :: l2 -> a ❘ l1 ++ z :: l2 ⊦ c.
Proof.
intros Hcut Hz l a c pi.
induction pi as [ a | a l | b a c l _ IH | b a c l _ IH | a b c l _ IH1 _ IH2
               | a b c d l q _ p IH | a b c l _ IH ]; intros l1 l2 Heq.
- destruct l1; discriminate Heq.
- apply omega_right.
- apply inter_left1, IH, Heq.
- apply inter_left2, IH, Heq.
- apply inter_right; [ apply IH1 | apply IH2 ]; exact Heq.
- destruct l1 as [|w l1]; simpl in Heq; injection Heq as -> ->.
  + simpl. apply arrow_left; [ eapply Hcut; eassumption | assumption ].
  + simpl. apply arrow_left; [ assumption | apply IH; reflexivity ].
- apply arrow_right.
  specialize (IH l1 (l2 · a)).
  rewrite <- app_assoc. simpl.
  apply IH. rewrite Heq, <- app_assoc. reflexivity.
Qed.

Definition smaller_ok b : Type :=
  match b with
  | inter b1 b2 => cut_prop b1 * cut_prop b2
  | arrow b1 b2 => cut_prop b1 * cut_prop b2
  | _ => unit
  end.

Lemma cut_aux b : smaller_ok b -> cut_prop b.
Proof.
intros Hs a' c l1 l2 pi1 pi2. revert a' l1 pi1 Hs.
induction pi2 as [ a | a l | b a c l pi2 _ | b a c l pi2 _ | a b c l _ IH1 _ IH2
                 | a b c d l q _ p _ | a b c l _ IH ]; intros a' l1 pi1 Hs.
- rewrite app_nil_r. exact pi1.
- apply omega_right.
- simpl in Hs. remember (a ∩ b) as F eqn:HF.
  induction pi1 as [ a0 | a0 l0 | b0 a0 c0 l0 _ IH0 | b0 a0 c0 l0 _ IH0
                   | a0 b0 c0 l0 p1 _ p2 _ | a0 b0 c0 d0 l0 q0 _ _ IH0 | a0 b0 c0 l0 _ _ ];
    try discriminate HF.
  + subst. apply inter_left1. exact pi2.
  + apply inter_left1, IH0, HF.
  + apply inter_left2, IH0, HF.
  + injection HF as -> ->. exact (fst Hs _ _ _ _ p1 pi2).
  + simpl. apply arrow_left; [ exact q0 | apply IH0, HF ].
- simpl in Hs. remember (b ∩ a) as F eqn:HF.
  induction pi1 as [ a0 | a0 l0 | b0 a0 c0 l0 _ IH0 | b0 a0 c0 l0 _ IH0
                   | a0 b0 c0 l0 p1 _ p2 _ | a0 b0 c0 d0 l0 q0 _ _ IH0 | a0 b0 c0 l0 _ _ ];
    try discriminate HF.
  + subst. apply inter_left2. exact pi2.
  + apply inter_left1, IH0, HF.
  + apply inter_left2, IH0, HF.
  + injection HF as -> ->. exact (snd Hs _ _ _ _ p2 pi2).
  + simpl. apply arrow_left; [ exact q0 | apply IH0, HF ].
- apply inter_right; [ apply IH1 | apply IH2 ]; assumption.
- simpl in Hs. remember (a → b) as F eqn:HF.
  induction pi1 as [ a0 | a0 l0 | b0 a0 c0 l0 _ IH0 | b0 a0 c0 l0 _ IH0
                   | a0 b0 c0 l0 _ _ _ _ | a0 b0 c0 d0 l0 q0 _ _ IH0 | a0 b0 c0 l0 p0 _ ];
    try discriminate HF.
  + subst. apply arrow_left; assumption.
  + apply inter_left1, IH0, HF.
  + apply inter_left2, IH0, HF.
  + simpl. apply arrow_left; [ exact q0 | apply IH0, HF ].
  + injection HF as -> ->.
    pose proof ((snd Hs) _ _ _ _ p0 p) as H.
    rewrite <- app_assoc in H. simpl in H.
    apply (subst_list (x := a)) with (l := l0 ++ a :: l); [ | exact q | exact H | reflexivity ].
    intros a1 c1 H1 H2. exact ((fst Hs) _ _ [] [] H1 H2).
- apply arrow_right. rewrite <- app_assoc. apply IH; assumption.
Qed.

Lemma cut_all b : cut_prop b.
Proof.
induction b; apply cut_aux; simpl; try exact tt; split; assumption.
Qed.

Lemma bcd_to_sub a b : a ⩽ b -> a ❘ ⊦ b.
Proof.
induction 1 as [ a | a b c _ IH1 _ IH2 | a | a b | a b | a | a b c d _ IH1 _ IH2
               | a b c d _ IH1 _ IH2 | a b c | | ax x Hin ].
- apply identity.
- exact (cut_all IH1 IH2).
- apply omega_right.
- apply inter_left1, identity.
- apply inter_left2, identity.
- apply inter_right; apply identity.
- apply inter_right; [ apply inter_left1 | apply inter_left2 ]; assumption.
- apply arrow_right. apply arrow_left; assumption.
- apply arrow_right. apply inter_right;
    [ apply inter_left1 | apply inter_left2 ]; apply arrow_left; apply identity.
- apply arrow_right. apply omega_right.
- destruct Hin.
Qed.

Theorem is_bcd_equiv a b : a ⩽ b <=> a ❘ ⊦ b.
Proof.
split.
- apply bcd_to_sub.
- intros H. exact (sub_to_bcd H).
Qed.

