Require Export Qual.typing.

Set Implicit Arguments.

Open Scope grade_scope.

Fixpoint erasure (phi : grade) (a:tm)  : tm :=
  match a with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | (a_Pi psi A B) => a_Pi psi (erasure phi A) (erasure phi B)
  | (a_Abs psi A a) =>
      if q_leb q_Top phi then
        a_Abs psi (erasure phi A) (erasure phi a)
      else
        a_Abs psi a_TmUnit (erasure phi a)
  | (a_App a psi b) =>
      if q_leb psi phi then
        a_App (erasure phi a) psi (erasure phi b)
      else
        a_App (erasure phi a) psi a_TmUnit
  | (a_Type s) => a_Type s
  | (a_Var_b nat) => a_Var_b nat
  | (a_Var_f x) => a_Var_f x
  | (a_Sum A1 A2) => a_Sum (erasure phi A1) (erasure phi A2)
  | (a_Inj1 a) => a_Inj1 (erasure phi a)
  | (a_Inj2 a) => a_Inj2 (erasure phi a)
  | (a_Case psi a b1 b2) => a_Case psi (erasure phi a) (erasure phi b1) (erasure phi b2)
  | (a_WSigma psi A B) => a_WSigma psi (erasure phi A) (erasure phi B)
  | (a_WPair a psi b) =>
      if q_leb psi phi then
        a_WPair (erasure phi a) psi (erasure phi b)
      else
        a_WPair a_TmUnit psi (erasure phi b)
  | (a_LetPair psi a b) => a_LetPair psi (erasure phi a) (erasure phi b)
  | (a_SSigma psi A B) => a_SSigma psi (erasure phi A) (erasure phi B)
  | (a_SPair a psi b) =>
      if q_leb psi phi then
        a_SPair (erasure phi a) psi (erasure phi b)
      else
        a_SPair a_TmUnit psi (erasure phi b)
  | (a_Proj1 psi a) => a_Proj1 psi (erasure phi a)
  | (a_Proj2 psi a) => a_Proj2 psi (erasure phi a)
end.


From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.

Section NatHelpers.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------ *)
(* Degree (locally closed at depth n), size, free variables, substitution *)

Fixpoint deg (n:nat) (e:tm) : Prop :=
  match e with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => deg n A /\ deg (S n) B
  | a_Abs _ A a => deg n A /\ deg (S n) a
  | a_App a _ b => deg n a /\ deg n b
  | a_Type _ => True
  | a_Var_b m => m < n
  | a_Var_f _ => True
  | a_Sum A1 A2 => deg n A1 /\ deg n A2
  | a_Inj1 a => deg n a
  | a_Inj2 a => deg n a
  | a_Case _ a b1 b2 => deg n a /\ deg n b1 /\ deg n b2
  | a_WSigma _ A B => deg n A /\ deg (S n) B
  | a_WPair a _ b => deg n a /\ deg n b
  | a_LetPair _ a b => deg n a /\ deg (S n) b
  | a_SSigma _ A B => deg n A /\ deg (S n) B
  | a_SPair a _ b => deg n a /\ deg n b
  | a_Proj1 _ a => deg n a
  | a_Proj2 _ a => deg n a
  end.

Fixpoint size_tm (e:tm) : nat :=
  match e with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_Pi _ A B => 1 + size_tm A + size_tm B
  | a_Abs _ A a => 1 + size_tm A + size_tm a
  | a_App a _ b => 1 + size_tm a + size_tm b
  | a_Type _ => 1
  | a_Var_b _ => 1
  | a_Var_f _ => 1
  | a_Sum A1 A2 => 1 + size_tm A1 + size_tm A2
  | a_Inj1 a => 1 + size_tm a
  | a_Inj2 a => 1 + size_tm a
  | a_Case _ a b1 b2 => 1 + size_tm a + size_tm b1 + size_tm b2
  | a_WSigma _ A B => 1 + size_tm A + size_tm B
  | a_WPair a _ b => 1 + size_tm a + size_tm b
  | a_LetPair _ a b => 1 + size_tm a + size_tm b
  | a_SSigma _ A B => 1 + size_tm A + size_tm B
  | a_SPair a _ b => 1 + size_tm a + size_tm b
  | a_Proj1 _ a => 1 + size_tm a
  | a_Proj2 _ a => 1 + size_tm a
  end.

Fixpoint fv_tm (e:tm) : atoms :=
  match e with
  | a_TyUnit => empty
  | a_TmUnit => empty
  | a_Pi _ A B => fv_tm A `union` fv_tm B
  | a_Abs _ A a => fv_tm A `union` fv_tm a
  | a_App a _ b => fv_tm a `union` fv_tm b
  | a_Type _ => empty
  | a_Var_b _ => empty
  | a_Var_f x => singleton x
  | a_Sum A1 A2 => fv_tm A1 `union` fv_tm A2
  | a_Inj1 a => fv_tm a
  | a_Inj2 a => fv_tm a
  | a_Case _ a b1 b2 => fv_tm a `union` fv_tm b1 `union` fv_tm b2
  | a_WSigma _ A B => fv_tm A `union` fv_tm B
  | a_WPair a _ b => fv_tm a `union` fv_tm b
  | a_LetPair _ a b => fv_tm a `union` fv_tm b
  | a_SSigma _ A B => fv_tm A `union` fv_tm B
  | a_SPair a _ b => fv_tm a `union` fv_tm b
  | a_Proj1 _ a => fv_tm a
  | a_Proj2 _ a => fv_tm a
  end.

Fixpoint subst_tm (c:tm) (x:atom) (e:tm) : tm :=
  match e with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm c x A) (subst_tm c x B)
  | a_Abs psi A a => a_Abs psi (subst_tm c x A) (subst_tm c x a)
  | a_App a psi b => a_App (subst_tm c x a) psi (subst_tm c x b)
  | a_Type s => a_Type s
  | a_Var_b m => a_Var_b m
  | a_Var_f y => if y == x then c else a_Var_f y
  | a_Sum A1 A2 => a_Sum (subst_tm c x A1) (subst_tm c x A2)
  | a_Inj1 a => a_Inj1 (subst_tm c x a)
  | a_Inj2 a => a_Inj2 (subst_tm c x a)
  | a_Case psi a b1 b2 => a_Case psi (subst_tm c x a) (subst_tm c x b1) (subst_tm c x b2)
  | a_WSigma psi A B => a_WSigma psi (subst_tm c x A) (subst_tm c x B)
  | a_WPair a psi b => a_WPair (subst_tm c x a) psi (subst_tm c x b)
  | a_LetPair psi a b => a_LetPair psi (subst_tm c x a) (subst_tm c x b)
  | a_SSigma psi A B => a_SSigma psi (subst_tm c x A) (subst_tm c x B)
  | a_SPair a psi b => a_SPair (subst_tm c x a) psi (subst_tm c x b)
  | a_Proj1 psi a => a_Proj1 psi (subst_tm c x a)
  | a_Proj2 psi a => a_Proj2 psi (subst_tm c x a)
  end.

Ltac destruct_if := match goal with |- context [if ?q then _ else _] => destruct q end.
Ltac dhyp := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac dsplit :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split.

Lemma deg_mono : forall e d, deg d e -> deg (S d) e.
Proof.
  induction e; simpl; intros; try exact I; try lia; dsplit; eauto.
Qed.

Lemma deg_open_rec_inv : forall e d k u,
  k <= d -> deg d (open_tm_wrt_tm_rec k u e) -> deg (S d) e.
Proof.
  induction e; simpl; intros d k u Hk H; try exact I;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia).
  all: assert (Hk2 : S k <= S d) by lia; dsplit; eauto.
Qed.

Lemma deg_open_rec : forall e d k u,
  k <= d -> deg (S d) e -> deg d u -> deg d (open_tm_wrt_tm_rec k u e).
Proof.
  induction e; simpl; intros d k u Hk H Hu; try exact I;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia || auto; fail).
  all: assert (Hk2 : S k <= S d) by lia; assert (Hu2 : deg (S d) u) by (apply deg_mono; auto);
    dsplit; eauto.
Qed.

Lemma deg_open_rec_id : forall e d k u,
  deg d e -> d <= k -> open_tm_wrt_tm_rec k u e = e.
Proof.
  induction e; simpl; intros d k u H Hk; try reflexivity;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia).
  all: assert (Hk2 : S d <= S k) by lia; dsplit; f_equal;
    first [ eapply IHe | eapply IHe1 | eapply IHe2 | eapply IHe3 | eapply IHe4 ]; eauto.
Qed.

Lemma size_open_var : forall e k x,
  size_tm (open_tm_wrt_tm_rec k (a_Var_f x) e) = size_tm e.
Proof.
  induction e; simpl; intros; try (rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; auto).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma lc_deg : forall e, lc_tm e -> deg 0 e.
Proof.
  intros e H. induction H; simpl; auto.
  all: try (match goal with
    | H : forall x, deg 0 (open_tm_wrt_tm ?B (a_Var_f x)) |- _ =>
        let y := fresh "y" in
        destruct (atom_fresh empty) as [y _];
        specialize (H y); unfold open_tm_wrt_tm in H;
        apply deg_open_rec_inv in H; [|lia]
    end; auto).
  all: try tauto.
Qed.

Lemma deg_lc_size : forall m e, size_tm e <= m -> deg 0 e -> lc_tm e.
Proof.
  induction m; intros e Hs Hd; destruct e; simpl in Hs, Hd; try lia.
  all: try (constructor; fail).
  all: dhyp; constructor;
    first [ (apply IHm; [lia | assumption])
          | (intros x; apply IHm;
             [ unfold open_tm_wrt_tm; rewrite size_open_var; lia
             | unfold open_tm_wrt_tm; apply deg_open_rec; [lia | assumption | exact I]]) ].
Qed.

Lemma deg_lc : forall e, deg 0 e -> lc_tm e.
Proof. intros; eapply deg_lc_size; eauto. Qed.

Lemma lc_open_rec_id : forall e k u, lc_tm e -> open_tm_wrt_tm_rec k u e = e.
Proof. intros; eapply deg_open_rec_id; [apply lc_deg; eauto | lia]. Qed.

(* opening a body with any locally closed term gives a locally closed term *)
Lemma lc_body_open : forall B y u,
  lc_tm (open_tm_wrt_tm B (a_Var_f y)) -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof.
  intros B y u H Hu. apply lc_deg in H. apply lc_deg in Hu.
  unfold open_tm_wrt_tm in *. apply deg_lc. apply deg_open_rec; auto.
  eapply deg_open_rec_inv; [|eauto]. lia.
Qed.

Lemma lc_body_var : forall B y,
  lc_tm (open_tm_wrt_tm B (a_Var_f y)) -> forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros; eapply lc_body_open; eauto; constructor. Qed.

Lemma subst_deg : forall e c z d, deg d c -> deg d e -> deg d (subst_tm c z e).
Proof.
  induction e; simpl; intros c z d Hc H; try exact I; try assumption;
    try (destruct_if; simpl; auto; fail).
  all: assert (Hc2 : deg (S d) c) by (apply deg_mono; auto); dsplit; eauto.
Qed.

Lemma subst_lc : forall e c x, lc_tm c -> lc_tm e -> lc_tm (subst_tm c x e).
Proof.
  intros. apply deg_lc. apply subst_deg; apply lc_deg; auto.
Qed.

Lemma subst_open_rec : forall e c z k u,
  lc_tm c ->
  subst_tm c z (open_tm_wrt_tm_rec k u e) =
  open_tm_wrt_tm_rec k (subst_tm c z u) (subst_tm c z e).
Proof.
  induction e; simpl; intros c z k u Hc;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity; fail);
    try (destruct_if; simpl; [symmetry; apply lc_open_rec_id; auto | reflexivity]; fail);
    try reflexivity;
    repeat match goal with
      | IH : forall c z k u, lc_tm c -> _ |- _ => rewrite IH by assumption
    end; reflexivity.
Qed.

Lemma subst_open_var : forall e c z y,
  y <> z -> lc_tm c ->
  subst_tm c z (open_tm_wrt_tm e (a_Var_f y)) =
  open_tm_wrt_tm (subst_tm c z e) (a_Var_f y).
Proof.
  intros. unfold open_tm_wrt_tm. rewrite subst_open_rec by assumption.
  simpl. destruct_if; [congruence | reflexivity].
Qed.

Lemma subst_var_eq : forall u z, subst_tm u z (a_Var_f z) = u.
Proof. intros; simpl; destruct_if; [reflexivity | congruence]. Qed.

Lemma subst_intro : forall e z u k,
  z `notin` fv_tm e ->
  open_tm_wrt_tm_rec k u e = subst_tm u z (open_tm_wrt_tm_rec k (a_Var_f z) e).
Proof.
  induction e; simpl; intros z u k Hn; simpl in Hn;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; first [reflexivity | (symmetry; apply subst_var_eq)]; fail);
    try (destruct_if; [exfalso; fsetdec | reflexivity]; fail);
    try reflexivity;
    f_equal; first [ apply IHe | apply IHe1 | apply IHe2 | apply IHe3 | apply IHe4 ]; fsetdec.
Qed.
End NatHelpers.

(* ------------------------------------------------------------------ *)
(* Mutual induction principles *)

Scheme CEq_ind' := Induction for CEq Sort Prop
  with GEq_ind' := Induction for GEq Sort Prop.
Combined Scheme CEq_GEq_mutind from CEq_ind', GEq_ind'.

Scheme CGrade_ind' := Induction for CGrade Sort Prop
  with Grade_ind' := Induction for Grade Sort Prop.
Combined Scheme CGrade_Grade_mutind from CGrade_ind', Grade_ind'.

Ltac dhyp := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac destruct_if := match goal with |- context [if ?q then _ else _] => destruct q end.

(* ------------------------------------------------------------------ *)
(* Local closure of related terms *)

Lemma lc_cofinite : forall L B1 B2,
  (forall x, x `notin` L ->
     lc_tm (open_tm_wrt_tm B1 (a_Var_f x)) /\ lc_tm (open_tm_wrt_tm B2 (a_Var_f x))) ->
  (forall x, lc_tm (open_tm_wrt_tm B1 (a_Var_f x))) /\
  (forall x, lc_tm (open_tm_wrt_tm B2 (a_Var_f x))).
Proof.
  intros L B1 B2 H.
  destruct (atom_fresh L) as [y Hy]. destruct (H y Hy) as [H1 H2].
  split; intros x; eapply lc_body_var; eauto.
Qed.

Ltac lc_solve :=
  intros; dhyp; split; first [assumption | (constructor; eauto)].


Lemma CEq_GEq_lc :
  (forall P phi q a a', CEq P phi q a a' -> lc_tm a /\ lc_tm a') /\
  (forall P phi a a', GEq P phi a a' -> lc_tm a /\ lc_tm a').
Proof.
  apply CEq_GEq_mutind.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - intros L P psi psi0 A1 B1 A2 B2 _ IHA _ IHB.
    destruct IHA; destruct (@lc_cofinite _ _ _ IHB) as [Hb1 Hb2]; split; constructor; auto.
  - intros L P psi psi0 A1 b1 A2 b2 _ IHb _ IHA.
    destruct IHA; destruct (@lc_cofinite _ _ _ IHb) as [Hb1 Hb2]; split; constructor; auto.
  - lc_solve.
  - intros L P psi psi0 A1 B1 A2 B2 _ IHA _ IHB.
    destruct IHA; destruct (@lc_cofinite _ _ _ IHB) as [Hb1 Hb2]; split; constructor; auto.
  - lc_solve.
  - intros L P psi psi0 a1 b1 a2 b2 _ IHa _ IHb.
    destruct IHa; destruct (@lc_cofinite _ _ _ IHb) as [Hb1 Hb2]; split; constructor; auto.
  - intros L P psi psi0 A1 B1 A2 B2 _ IHA _ IHB.
    destruct IHA; destruct (@lc_cofinite _ _ _ IHB) as [Hb1 Hb2]; split; constructor; auto.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
  - lc_solve.
Qed.

(* ------------------------------------------------------------------ *)
(* Weakening *)

Lemma binds_ext : forall (x:atom) (q:grade) (P P' : econtext),
  (forall y p, binds y p P -> binds y p P') ->
  forall y p, binds y p (x ~ q ++ P) -> binds y p (x ~ q ++ P').
Proof.
  intros x q P P' H y p Hb.
  apply binds_app_1 in Hb. destruct Hb as [Hb | Hb].
  - apply binds_app_2; auto.
  - apply binds_app_3; auto.
Qed.

Ltac wkb :=
  intros ?x ?Hx;
  match goal with
  | IH : forall x, x `notin` ?L -> forall P', uniq P' -> _ -> _ |- _ =>
      apply IH; [ fsetdec
                | apply uniq_push; [assumption | fsetdec]
                | apply binds_ext; assumption ]
  end.

Lemma CEq_GEq_weaken :
  (forall P phi q a a', CEq P phi q a a' ->
     forall P', uniq P' -> (forall x p, binds x p P -> binds x p P') -> CEq P' phi q a a') /\
  (forall P phi a a', GEq P phi a a' ->
     forall P', uniq P' -> (forall x p, binds x p P -> binds x p P') -> GEq P' phi a a').
Proof.
  apply CEq_GEq_mutind; intros.
  - apply CEq_Leq; eauto.
  - apply CEq_Nleq; eauto.
  - apply GEq_Var with (psi0 := psi0); eauto.
  - apply GEq_Type; eauto.
  - eapply GEq_Pi with (L := L `union` dom P'); [eauto | wkb].
  - eapply GEq_Abs with (L := L `union` dom P'); [wkb | eauto].
  - eapply GEq_App; eauto.
  - eapply GEq_WSigma with (L := L `union` dom P'); [eauto | wkb].
  - eapply GEq_WPair; eauto.
  - eapply GEq_LetPair with (L := L `union` dom P'); [eauto | wkb].
  - eapply GEq_SSigma with (L := L `union` dom P'); [eauto | wkb].
  - eapply GEq_SPair; eauto.
  - eapply GEq_Proj1; eauto.
  - eapply GEq_Proj2; eauto.
  - eapply GEq_Sum; eauto.
  - eapply GEq_Inj1; eauto.
  - eapply GEq_Inj2; eauto.
  - eapply GEq_Case; eauto.
  - eapply GEq_TyUnit; eauto.
  - eapply GEq_TmUnit; eauto.
Qed.

Lemma CEq_weaken : forall P P' phi q a a',
  CEq P phi q a a' -> uniq P' -> (forall x p, binds x p P -> binds x p P') ->
  CEq P' phi q a a'.
Proof. intros; eapply (proj1 CEq_GEq_weaken); eauto. Qed.

Lemma GEq_weaken : forall P P' phi a a',
  GEq P phi a a' -> uniq P' -> (forall x p, binds x p P -> binds x p P') ->
  GEq P' phi a a'.
Proof. intros; eapply (proj2 CEq_GEq_weaken); eauto. Qed.

(* ------------------------------------------------------------------ *)
(* Substitution *)

Lemma binds_mid_cases : forall (G1 G2 : econtext) x (r:grade) y (p:grade),
  uniq (G1 ++ x ~ r ++ G2) -> binds y p (G1 ++ x ~ r ++ G2) ->
  (y = x /\ p = r) \/ (y <> x /\ binds y p (G1 ++ G2)).
Proof.
  intros G1 G2 x r y p Hu Hb.
  destruct (y == x) as [E | E].
  - left. subst. split; auto.
    eapply binds_unique; eauto.
  - right. split; auto. eapply binds_remove_mid; eauto.
Qed.

Lemma subst_open_var' : forall B c x y,
  y <> x -> lc_tm c ->
  open_tm_wrt_tm (subst_tm c x B) (a_Var_f y) =
  subst_tm c x (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. symmetry. apply subst_open_var; auto. Qed.

Lemma binds_G2 : forall (G1 G2 : econtext) x p, binds x p G2 -> binds x p (G1 ++ G2).
Proof. intros. apply binds_app_3. auto. Qed.

Ltac simple_subst :=
  intros; subst; simpl; econstructor; eauto using uniq_remove_mid.

Ltac bsubst :=
  intros y Hy;
  rewrite subst_open_var'; [| fsetdec | assumption ];
  rewrite subst_open_var'; [| fsetdec | assumption ].

Lemma CEq_GEq_subst :
  (forall P phi q a a', CEq P phi q a a' ->
     forall G1 G2 x r c c', P = G1 ++ x ~ r ++ G2 -> CEq G2 phi r c c' ->
     CEq (G1 ++ G2) phi q (subst_tm c x a) (subst_tm c' x a')) /\
  (forall P phi a a', GEq P phi a a' ->
     forall G1 G2 x r c c', P = G1 ++ x ~ r ++ G2 -> CEq G2 phi r c c' ->
     GEq (G1 ++ G2) phi (subst_tm c x a) (subst_tm c' x a')).
Proof.
  apply CEq_GEq_mutind.
  - (* CEq_Leq *)
    intros; subst. apply CEq_Leq; eauto.
  - (* CEq_Nleq *)
    intros P psi psi0 a1 a2 l1 l2 n u G1 G2 x r c c' HP Hce. subst P.
    pose proof (proj1 CEq_GEq_lc _ _ _ _ _ Hce) as [Hc Hc'].
    apply CEq_Nleq; [apply subst_lc; auto | apply subst_lc; auto | auto
      | eapply uniq_remove_mid; eauto].
  - (* GEq_Var *)
    intros P psi x0 psi0 Hu Hb Hle G1 G2 x r c c' HP Hce. subst P.
    simpl. destruct_if.
    + subst x0. destruct (@binds_mid_cases _ _ _ _ _ _ Hu Hb) as [[_ ?] | [? _]].
      * subst psi0. inversion Hce; subst.
        -- eapply GEq_weaken; [eassumption | eapply uniq_remove_mid; eauto | intros; apply binds_G2; auto].
        -- contradiction.
      * contradiction.
    + destruct (@binds_mid_cases _ _ _ _ _ _ Hu Hb) as [[? _] | [_ ?]].
      * contradiction.
      * apply GEq_Var with (psi0 := psi0); eauto using uniq_remove_mid.
  - (* GEq_Type *)
    simple_subst.
  - (* GEq_Pi *)
    intros L P psi psi0 A1 B1 A2 B2 gA IHA gB IHB G1 G2 x r c c' HP Hce. subst P.
    pose proof (proj1 CEq_GEq_lc _ _ _ _ _ Hce) as [Hc Hc'].
    simpl. eapply GEq_Pi with (L := L `union` singleton x).
    + eapply IHA; eauto.
    + bsubst. refine (IHB y _ (y ~ psi ++ G1) G2 x r c c' _ Hce); [fsetdec | reflexivity].
  - (* GEq_Abs *)
    intros L P psi psi0 A1 b1 A2 b2 gb IHb cA IHA G1 G2 x r c c' HP Hce. subst P.
    pose proof (proj1 CEq_GEq_lc _ _ _ _ _ Hce) as [Hc Hc'].
    simpl. eapply GEq_Abs with (L := L `union` singleton x).
    + bsubst. refine (IHb y _ (y ~ psi0 ++ G1) G2 x r c c' _ Hce); [fsetdec | reflexivity].
    + eapply IHA; eauto.
  - (* GEq_App *)
    simple_subst.
  - (* GEq_WSigma *)
    intros L P psi psi0 A1 B1 A2 B2 gA IHA gB IHB G1 G2 x r c c' HP Hce. subst P.
    pose proof (proj1 CEq_GEq_lc _ _ _ _ _ Hce) as [Hc Hc'].
    simpl. eapply GEq_WSigma with (L := L `union` singleton x).
    + eapply IHA; eauto.
    + bsubst. refine (IHB y _ (y ~ psi ++ G1) G2 x r c c' _ Hce); [fsetdec | reflexivity].
  - (* GEq_WPair *)
    simple_subst.
  - (* GEq_LetPair *)
    intros L P psi psi0 a1 b1 a2 b2 gA IHA gB IHB G1 G2 x r c c' HP Hce. subst P.
    pose proof (proj1 CEq_GEq_lc _ _ _ _ _ Hce) as [Hc Hc'].
    simpl. eapply GEq_LetPair with (L := L `union` singleton x).
    + eapply IHA; eauto.
    + bsubst. refine (IHB y _ (y ~ psi0 ++ G1) G2 x r c c' _ Hce); [fsetdec | reflexivity].
  - (* GEq_SSigma *)
    intros L P psi psi0 A1 B1 A2 B2 gA IHA gB IHB G1 G2 x r c c' HP Hce. subst P.
    pose proof (proj1 CEq_GEq_lc _ _ _ _ _ Hce) as [Hc Hc'].
    simpl. eapply GEq_SSigma with (L := L `union` singleton x).
    + eapply IHA; eauto.
    + bsubst. refine (IHB y _ (y ~ psi ++ G1) G2 x r c c' _ Hce); [fsetdec | reflexivity].
  - (* GEq_SPair *)
    simple_subst.
  - (* GEq_Proj1 *)
    simple_subst.
  - (* GEq_Proj2 *)
    simple_subst.
  - (* GEq_Sum *)
    simple_subst.
  - (* GEq_Inj1 *)
    simple_subst.
  - (* GEq_Inj2 *)
    simple_subst.
  - (* GEq_Case *)
    simple_subst.
  - (* GEq_TyUnit *)
    simple_subst.
  - (* GEq_TmUnit *)
    simple_subst.
Qed.

(* Substituting related arguments into related bodies. *)
Lemma GEq_open_cofinite : forall L P phi q b1 b2 c1 c2,
  (forall x, x `notin` L ->
     GEq (x ~ q ++ P) phi (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) ->
  CEq P phi q c1 c2 ->
  GEq P phi (open_tm_wrt_tm b1 c1) (open_tm_wrt_tm b2 c2).
Proof.
  intros L P phi q b1 b2 c1 c2 H Hc.
  destruct (atom_fresh (L `union` fv_tm b1 `union` fv_tm b2)) as [x Hx].
  assert (Hx1 : x `notin` L) by fsetdec.
  assert (Hx2 : x `notin` fv_tm b1) by fsetdec.
  assert (Hx3 : x `notin` fv_tm b2) by fsetdec.
  pose proof (H x Hx1) as Hg.
  unfold open_tm_wrt_tm in *.
  rewrite (subst_intro b1 c1 0 Hx2).
  rewrite (subst_intro b2 c2 0 Hx3).
  eapply (proj2 CEq_GEq_subst) with (G1 := nil) (G2 := P) (x := x) (r := q).
  - exact Hg.
  - reflexivity.
  - exact Hc.
Qed.

(* ------------------------------------------------------------------ *)
(* Reduction preserves local closure *)

Lemma lc_Abs_inv : forall psi A a,
  lc_tm (a_Abs psi A a) -> lc_tm A /\ (forall x, lc_tm (open_tm_wrt_tm a (a_Var_f x))).
Proof. intros. inversion H; subst; auto. Qed.

Lemma lc_LetPair_inv : forall psi a b,
  lc_tm (a_LetPair psi a b) -> lc_tm a /\ (forall x, lc_tm (open_tm_wrt_tm b (a_Var_f x))).
Proof. intros. inversion H; subst; auto. Qed.

Lemma Step_lc : forall a b, Step a b -> lc_tm a -> lc_tm b.
Proof.
  intros a b H. induction H; intros Hlc.
  - (* AppCong *)
    inversion Hlc; subst. constructor; auto.
  - (* Beta *)
    destruct (lc_Abs_inv H0) as [_ Hb].
    destruct (atom_fresh empty) as [y _]. exact (@lc_body_open _ y _ (Hb y) H1).
  - (* CaseCong *)
    inversion Hlc; subst. constructor; auto.
  - (* Case1Beta *)
    constructor; assumption.
  - (* Case2Beta *)
    constructor; assumption.
  - (* Proj1Cong *)
    inversion Hlc; subst. constructor; auto.
  - (* Proj2Cong *)
    inversion Hlc; subst. constructor; auto.
  - (* Proj1Beta *)
    assumption.
  - (* Proj2Beta *)
    assumption.
  - (* LetPairCong *)
    inversion Hlc; subst. constructor; auto.
  - (* LetPairBeta *)
    destruct (lc_LetPair_inv H) as [_ Hb].
    constructor; [ | assumption ].
    destruct (atom_fresh empty) as [y _]. exact (@lc_body_open _ y _ (Hb y) H0).
Qed.
Lemma Bot_le : forall q : grade, q_Bot <= q.
Proof.
  intros q. apply leq_meet. rewrite meet_comm. apply meet_Bot_r.
Qed.

Lemma GEq_lc_r : forall P phi a a', GEq P phi a a' -> lc_tm a'.
Proof. intros. exact (proj2 (proj2 CEq_GEq_lc _ _ _ _ H)). Qed.

Lemma GEq_lc_l : forall P phi a a', GEq P phi a a' -> lc_tm a.
Proof. intros. exact (proj1 (proj2 CEq_GEq_lc _ _ _ _ H)). Qed.

Lemma CEq_lc_r : forall P phi q a a', CEq P phi q a a' -> lc_tm a'.
Proof. intros. exact (proj2 (proj1 CEq_GEq_lc _ _ _ _ _ H)). Qed.

Lemma CEq_lc_l : forall P phi q a a', CEq P phi q a a' -> lc_tm a.
Proof. intros. exact (proj1 (proj1 CEq_GEq_lc _ _ _ _ _ H)). Qed.

Ltac no_step :=
  intros; match goal with H : Step _ _ |- _ => inversion H end.

Theorem CEq_GEq_respects_Step :
  (forall P phi phi0 b1 b1',
  CEq P phi phi0 b1 b1' ->  forall b2, Step b1 b2 ->
       exists b2', (phi0 <= phi -> Step b1' b2') /\ CEq P phi phi0 b2 b2') /\
  (forall P phi b1 b1',
  GEq P phi b1 b1' -> forall b2, Step b1 b2 ->
       exists b2', Step b1' b2' /\ GEq P phi b2 b2').
Proof.
  apply CEq_GEq_mutind.
  - (* CEq_Leq *)
    intros P psi psi0 a1 a2 Hle Hg IH b2 Hs.
    destruct (IH b2 Hs) as [b2' [Hs' Hg']].
    exists b2'. split; [intros _; exact Hs' | apply CEq_Leq; auto].
  - (* CEq_Nleq *)
    intros P psi psi0 a1 a2 l1 l2 n u b2 Hs.
    exists a2. split.
    + intros H. contradiction.
    + apply CEq_Nleq; auto. eapply Step_lc; eauto.
  - (* GEq_Var *) no_step.
  - (* GEq_Type *) no_step.
  - (* GEq_Pi *) no_step.
  - (* GEq_Abs *) no_step.
  - (* GEq_App *)
    intros P psi b1 psi0 a1 b2 a2 gb IHb ce IHc b Hs.
    pose proof (CEq_lc_r ce) as Hla2.
    inversion Hs; subst; try clear Hs.
    + (* AppCong *)
      edestruct IHb as [bn [Hs' Hg']]; [eassumption |].
      exists (a_App bn psi0 a2). split.
      * apply S_AppCong; auto.
      * apply GEq_App; auto.
    + (* Beta *)
      pose proof gb as gb0.
      inversion gb; subst.
      pose proof (GEq_lc_r gb0) as Hl2.
      destruct (lc_Abs_inv Hl2) as [HlA _].
      eexists. split.
      * apply S_Beta; auto.
      * eapply GEq_open_cofinite; eauto.
  - (* GEq_WSigma *) no_step.
  - (* GEq_WPair *) no_step.
  - (* GEq_LetPair *)
    intros L P psi psi0 a1 b1 a2 b2 ga IHa gb IHb b Hs.
    pose proof (GEq_lc_r (@GEq_LetPair L P psi psi0 a1 b1 a2 b2 ga gb)) as Hl2.
    inversion Hs; subst; try clear Hs.
    + (* LetPairCong *)
      edestruct IHa as [an [Hs' Hg']]; [eassumption |].
      exists (a_LetPair psi0 an b2). split.
      * apply S_LetPairCong; auto.
      * eapply GEq_LetPair; eauto.
    + (* LetPairBeta *)
      destruct (lc_LetPair_inv Hl2) as [Hlw _].
      inversion ga; subst.
      inversion Hlw; subst.
      eexists. split.
      * apply S_LetPairBeta; auto.
      * apply GEq_App.
        -- eapply GEq_open_cofinite; eauto.
        -- apply CEq_Leq; [apply Bot_le | assumption].
  - (* GEq_SSigma *) no_step.
  - (* GEq_SPair *) no_step.
  - (* GEq_Proj1 *)
    intros P psi psi0 a1 a2 ga IH hle b Hs.
    inversion Hs; subst; try clear Hs.
    + (* Proj1Cong *)
      edestruct IH as [an [Hs' Hg']]; [eassumption |].
      exists (a_Proj1 psi0 an). split.
      * apply S_Proj1Cong; auto.
      * apply GEq_Proj1; auto.
    + (* Proj1Beta *)
      pose proof (GEq_lc_r ga) as Hl2.
      inversion ga; subst.
      inversion Hl2; subst.
      match goal with ce : CEq _ _ _ _ _ |- _ => inversion ce; subst end.
      * eexists. split.
        -- apply S_Proj1Beta; auto.
        -- assumption.
      * contradiction.
  - (* GEq_Proj2 *)
    intros P psi psi0 a1 a2 ga IH b Hs.
    inversion Hs; subst; try clear Hs.
    + (* Proj2Cong *)
      edestruct IH as [an [Hs' Hg']]; [eassumption |].
      exists (a_Proj2 psi0 an). split.
      * apply S_Proj2Cong; auto.
      * apply GEq_Proj2; auto.
    + (* Proj2Beta *)
      pose proof (GEq_lc_r ga) as Hl2.
      inversion ga; subst.
      inversion Hl2; subst.
      eexists. split.
      * apply S_Proj2Beta; auto.
      * assumption.
  - (* GEq_Sum *) no_step.
  - (* GEq_Inj1 *) no_step.
  - (* GEq_Inj2 *) no_step.
  - (* GEq_Case *)
    intros P psi psi0 a b1 b2 a' b1' b2' ga IHa gb1 IHb1 gb2 IHb2 hle b Hs.
    pose proof (GEq_lc_r gb1) as Hl1.
    pose proof (GEq_lc_r gb2) as Hl2.
    pose proof (GEq_lc_r ga) as Hla.
    inversion Hs; subst; try clear Hs.
    + (* CaseCong *)
      edestruct IHa as [an [Hs' Hg']]; [eassumption |].
      exists (a_Case psi0 an b1' b2'). split.
      * apply S_CaseCong; auto.
      * apply GEq_Case; auto.
    + (* Case1Beta *)
      inversion ga; subst. inversion Hla; subst.
      exists (a_App b1' psi0 a1'). split.
      * apply S_Case1Beta; auto.
      * apply GEq_App; auto. apply CEq_Leq; auto.
    + (* Case2Beta *)
      inversion ga; subst. inversion Hla; subst.
      exists (a_App b2' psi0 a2'). split.
      * apply S_Case2Beta; auto.
      * apply GEq_App; auto. apply CEq_Leq; auto.
  - (* GEq_TyUnit *) no_step.
  - (* GEq_TmUnit *) no_step.
Qed.

(* ------------------------------------------------------------------ *)
(* Erasure *)

Ltac dleb := match goal with |- context [if q_leb ?a ?b then _ else _] => destruct (q_leb a b) end.

Lemma erasure_open_rec : forall e phi k u,
  erasure phi (open_tm_wrt_tm_rec k u e) =
  open_tm_wrt_tm_rec k (erasure phi u) (erasure phi e).
Proof.
  induction e; intros phi k u; simpl;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity);
    try reflexivity;
    repeat dleb; simpl; rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; reflexivity.
Qed.

Lemma erasure_open_var : forall B phi x,
  erasure phi (open_tm_wrt_tm B (a_Var_f x)) =
  open_tm_wrt_tm (erasure phi B) (a_Var_f x).
Proof.
  intros. unfold open_tm_wrt_tm. rewrite erasure_open_rec. reflexivity.
Qed.

Lemma lc_erasure : forall phi e, lc_tm e -> lc_tm (erasure phi e).
Proof.
  intros phi e H. induction H; simpl;
    repeat dleb; simpl;
    repeat first [ assumption
                 | (intros x; rewrite <- erasure_open_var; auto; fail)
                 | constructor ].
Qed.

Lemma CGrade_nleq : forall P phi q a,
  CGrade P phi q a -> ~ q <= phi -> lc_tm a /\ uniq P.
Proof.
  intros P phi q a H Hn. inversion H; subst; [contradiction | auto].
Qed.

Lemma leb_false_nle : forall a b : grade, q_leb a b = false -> ~ a <= b.
Proof. intros a b H H'. unfold is_true in H'. congruence. Qed.

Ltac wb_erase :=
  intros ?x ?Hx;
  match goal with
  | IH : forall x, x `notin` ?L -> _ |- _ =>
      let H := fresh in
      pose proof (IH _ Hx) as H; rewrite erasure_open_var in H; exact H
  end.

Theorem Erasure_Indistinguishability :
  (forall P phi psi a, CGrade P phi psi a -> CEq P phi psi a (erasure phi a)) /\
  (forall P phi a, Grade P phi a -> GEq P phi a (erasure phi a)).
Proof.
  apply CGrade_Grade_mutind.
  - (* CG_Leq *)
    intros P phi phi0 a Hle Hg IH. apply CEq_Leq; assumption.
  - (* CG_Nleq *)
    intros P phi phi0 a Hlc Hn Hu.
    apply CEq_Nleq; [exact Hlc | apply lc_erasure; exact Hlc | exact Hn | exact Hu].
  - (* G_Type *)
    intros. simpl. apply GEq_Type; auto.
  - (* G_Var *)
    intros P psi x psi0 Hu Hle Hb. simpl. apply GEq_Var with (psi0 := psi0); auto.
  - (* G_Pi *)
    intros L P psi psi0 A B gA IHA gB IHB. simpl.
    eapply GEq_Pi with (L := L); [exact IHA | wb_erase].
  - (* G_Abs *)
    intros L P psi psi0 A b gb IHb gA IHA. simpl.
    destruct (q_leb q_Top psi) eqn:E; simpl.
    + eapply GEq_Abs with (L := L); [wb_erase | exact IHA].
    + destruct (CGrade_nleq gA (leb_false_nle E)) as [Hlc Hu].
      eapply GEq_Abs with (L := L); [wb_erase |].
      apply CEq_Nleq; [exact Hlc | constructor | exact (leb_false_nle E) | exact Hu].
  - (* G_App *)
    intros P psi b psi0 a gb IHb ga IHa. simpl.
    destruct (q_leb psi0 psi) eqn:E; simpl.
    + apply GEq_App; assumption.
    + destruct (CGrade_nleq ga (leb_false_nle E)) as [Hlc Hu].
      apply GEq_App; [exact IHb |].
      apply CEq_Nleq; [exact Hlc | constructor | exact (leb_false_nle E) | exact Hu].
  - (* G_WSigma *)
    intros L P psi psi0 A B gA IHA gB IHB. simpl.
    eapply GEq_WSigma with (L := L); [exact IHA | wb_erase].
  - (* G_WPair *)
    intros P psi a psi0 b ga IHa gb IHb. simpl.
    destruct (q_leb psi0 psi) eqn:E; simpl.
    + apply GEq_WPair; assumption.
    + destruct (CGrade_nleq ga (leb_false_nle E)) as [Hlc Hu].
      apply GEq_WPair; [| exact IHb].
      apply CEq_Nleq; [exact Hlc | constructor | exact (leb_false_nle E) | exact Hu].
  - (* G_LetPair *)
    intros L P psi psi0 a c ga IHa gc IHc. simpl.
    eapply GEq_LetPair with (L := L); [exact IHa | wb_erase].
  - (* G_SSigma *)
    intros L P psi psi0 A B gA IHA gB IHB. simpl.
    eapply GEq_SSigma with (L := L); [exact IHA | wb_erase].
  - (* G_SPair *)
    intros P psi a psi0 b ga IHa gb IHb. simpl.
    destruct (q_leb psi0 psi) eqn:E; simpl.
    + apply GEq_SPair; assumption.
    + destruct (CGrade_nleq ga (leb_false_nle E)) as [Hlc Hu].
      apply GEq_SPair; [| exact IHb].
      apply CEq_Nleq; [exact Hlc | constructor | exact (leb_false_nle E) | exact Hu].
  - (* G_Proj1 *)
    intros. simpl. apply GEq_Proj1; assumption.
  - (* G_Proj2 *)
    intros. simpl. apply GEq_Proj2; assumption.
  - (* G_Sum *)
    intros. simpl. apply GEq_Sum; assumption.
  - (* G_Inj1 *)
    intros. simpl. apply GEq_Inj1; assumption.
  - (* G_Inj2 *)
    intros. simpl. apply GEq_Inj2; assumption.
  - (* G_Case *)
    intros. simpl. apply GEq_Case; assumption.
  - (* G_TyUnit *)
    intros. simpl. apply GEq_TyUnit; assumption.
  - (* G_TmUnit *)
    intros. simpl. apply GEq_TmUnit; assumption.
Qed.
