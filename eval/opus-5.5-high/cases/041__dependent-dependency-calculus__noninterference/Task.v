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

(** * Locally nameless infrastructure *)

From Stdlib Require Import Lia.

Fixpoint fv_tm (a : tm) : vars :=
  match a with
  | a_TyUnit => empty
  | a_TmUnit => empty
  | a_Pi _ A B => union (fv_tm A) (fv_tm B)
  | a_Abs _ A b => union (fv_tm A) (fv_tm b)
  | a_App a _ b => union (fv_tm a) (fv_tm b)
  | a_Type _ => empty
  | a_Var_b _ => empty
  | a_Var_f x => singleton x
  | a_Sum A1 A2 => union (fv_tm A1) (fv_tm A2)
  | a_Inj1 a => fv_tm a
  | a_Inj2 a => fv_tm a
  | a_Case _ a b1 b2 => union (fv_tm a) (union (fv_tm b1) (fv_tm b2))
  | a_WSigma _ A B => union (fv_tm A) (fv_tm B)
  | a_WPair a _ b => union (fv_tm a) (fv_tm b)
  | a_LetPair _ a b => union (fv_tm a) (fv_tm b)
  | a_SSigma _ A B => union (fv_tm A) (fv_tm B)
  | a_SPair a _ b => union (fv_tm a) (fv_tm b)
  | a_Proj1 _ a => fv_tm a
  | a_Proj2 _ a => fv_tm a
  end.

Fixpoint subst_tm (u : tm) (x : tmvar) (a : tm) : tm :=
  match a with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm u x A) (subst_tm u x B)
  | a_Abs psi A b => a_Abs psi (subst_tm u x A) (subst_tm u x b)
  | a_App a psi b => a_App (subst_tm u x a) psi (subst_tm u x b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if (y == x) then u else a_Var_f y
  | a_Sum A1 A2 => a_Sum (subst_tm u x A1) (subst_tm u x A2)
  | a_Inj1 a => a_Inj1 (subst_tm u x a)
  | a_Inj2 a => a_Inj2 (subst_tm u x a)
  | a_Case psi a b1 b2 => a_Case psi (subst_tm u x a) (subst_tm u x b1) (subst_tm u x b2)
  | a_WSigma psi A B => a_WSigma psi (subst_tm u x A) (subst_tm u x B)
  | a_WPair a psi b => a_WPair (subst_tm u x a) psi (subst_tm u x b)
  | a_LetPair psi a b => a_LetPair psi (subst_tm u x a) (subst_tm u x b)
  | a_SSigma psi A B => a_SSigma psi (subst_tm u x A) (subst_tm u x B)
  | a_SPair a psi b => a_SPair (subst_tm u x a) psi (subst_tm u x b)
  | a_Proj1 psi a => a_Proj1 psi (subst_tm u x a)
  | a_Proj2 psi a => a_Proj2 psi (subst_tm u x a)
  end.

Fixpoint deg (k : nat) (a : tm) : Prop :=
  match a with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => deg k A /\ deg (S k) B
  | a_Abs _ A b => deg k A /\ deg (S k) b
  | a_App a _ b => deg k a /\ deg k b
  | a_Type _ => True
  | a_Var_b n => Nat.lt n k
  | a_Var_f _ => True
  | a_Sum A1 A2 => deg k A1 /\ deg k A2
  | a_Inj1 a => deg k a
  | a_Inj2 a => deg k a
  | a_Case _ a b1 b2 => deg k a /\ deg k b1 /\ deg k b2
  | a_WSigma _ A B => deg k A /\ deg (S k) B
  | a_WPair a _ b => deg k a /\ deg k b
  | a_LetPair _ a b => deg k a /\ deg (S k) b
  | a_SSigma _ A B => deg k A /\ deg (S k) B
  | a_SPair a _ b => deg k a /\ deg k b
  | a_Proj1 _ a => deg k a
  | a_Proj2 _ a => deg k a
  end.

Fixpoint size_tm (a : tm) : nat :=
  match a with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_Pi _ A B => S (size_tm A + size_tm B)
  | a_Abs _ A b => S (size_tm A + size_tm b)
  | a_App a _ b => S (size_tm a + size_tm b)
  | a_Type _ => 1
  | a_Var_b n => 1
  | a_Var_f _ => 1
  | a_Sum A1 A2 => S (size_tm A1 + size_tm A2)
  | a_Inj1 a => S (size_tm a)
  | a_Inj2 a => S (size_tm a)
  | a_Case _ a b1 b2 => S (size_tm a + size_tm b1 + size_tm b2)
  | a_WSigma _ A B => S (size_tm A + size_tm B)
  | a_WPair a _ b => S (size_tm a + size_tm b)
  | a_LetPair _ a b => S (size_tm a + size_tm b)
  | a_SSigma _ A B => S (size_tm A + size_tm B)
  | a_SPair a _ b => S (size_tm a + size_tm b)
  | a_Proj1 _ a => S (size_tm a)
  | a_Proj2 _ a => S (size_tm a)
  end.

Ltac destruct_if :=
  repeat match goal with |- context [if ?d then _ else _] => destruct d end.

Ltac des_lt :=
  repeat match goal with
         | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
         | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
         end.

Ltac rw_ihs :=
  repeat match goal with
         | IH : forall _ : nat, _ = _ |- _ => rewrite IH
         | IH : forall _ : nat, forall _ : _, _ = _ |- _ => rewrite IH
         end.

Lemma size_open_var : forall a k y,
  size_tm (open_tm_wrt_tm_rec k (a_Var_f y) a) = size_tm a.
Proof.
  induction a; intros k y; simpl; des_lt; simpl;
    repeat match goal with IH : forall _ _, size_tm _ = _ |- _ => rewrite IH; clear IH end;
    reflexivity.
Qed.

Lemma deg_mono : forall a k k', deg k a -> (k <= k')%nat -> deg k' a.
Proof.
  induction a; intros k k' H Hle; simpl in *; intuition (try lia); eauto with arith.
Qed.

Lemma deg_open_inv : forall a k u, deg k (open_tm_wrt_tm_rec k u a) -> deg (S k) a.
Proof.
  induction a; intros k u H; simpl in *; intuition eauto.
  des_lt; simpl in *; lia.
Qed.

Lemma deg_open : forall a k u, deg (S k) a -> deg k u -> deg k (open_tm_wrt_tm_rec k u a).
Proof.
  induction a; intros k u H Hu; simpl in *; intuition eauto using deg_mono.
  des_lt; simpl; auto; lia.
Qed.

Lemma lc_deg : forall a, lc_tm a -> deg 0 a.
Proof.
  induction 1; simpl; intuition eauto;
    match goal with H : forall x, deg 0 (open_tm_wrt_tm ?B (a_Var_f x)) |- deg 1 ?B =>
      destruct (atom_fresh empty) as [y _]; eapply deg_open_inv; apply (H y) end.
Qed.

Lemma deg_lc_size : forall n a, (size_tm a < n)%nat -> deg 0 a -> lc_tm a.
Proof.
  induction n; intros a Hs Hd; [lia|].
  destruct a; simpl in *; intuition (try lia); constructor;
    try (intro y; apply IHn; [unfold open_tm_wrt_tm; rewrite size_open_var; lia | apply deg_open; simpl; auto]);
    apply IHn; auto; lia.
Qed.

Lemma deg_lc : forall a, deg 0 a -> lc_tm a.
Proof. intros; eapply deg_lc_size; eauto. Qed.

Lemma lc_open_deg : forall B u, deg 1 B -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof. intros. apply deg_lc, deg_open; auto using lc_deg. Qed.

Lemma lc_open_deg_inv : forall B u, lc_tm (open_tm_wrt_tm B u) -> deg 1 B.
Proof. intros. eapply deg_open_inv. apply lc_deg; eauto. Qed.

Lemma lc_open_rename : forall B x y,
  lc_tm (open_tm_wrt_tm B (a_Var_f x)) -> lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. apply lc_open_deg; [eapply lc_open_deg_inv; eauto | constructor]. Qed.

Lemma open_rec_deg : forall a k u, deg k a -> open_tm_wrt_tm_rec k u a = a.
Proof.
  induction a; intros k u H; simpl in *; intuition;
    repeat match goal with IH : forall _ _, deg _ ?a -> _ = ?a |- _ =>
      rewrite IH; [clear IH | solve [auto]] end; auto.
  des_lt; auto; lia.
Qed.

Lemma subst_open_rec : forall a k w u z, deg 0 u ->
  subst_tm u z (open_tm_wrt_tm_rec k w a) =
  open_tm_wrt_tm_rec k (subst_tm u z w) (subst_tm u z a).
Proof.
  induction a; intros k w u z Hu; simpl;
    repeat match goal with IH : forall _ _ _ _, deg 0 _ -> _ = _ |- _ =>
      rewrite IH; [clear IH | solve [auto]] end; auto.
  - des_lt; auto.
  - destruct (x == z); simpl; auto.
    rewrite open_rec_deg; auto. eapply deg_mono; eauto; lia.
Qed.

Lemma subst_open_var : forall B u x y, x <> y -> lc_tm u ->
  open_tm_wrt_tm (subst_tm u x B) (a_Var_f y) =
  subst_tm u x (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros. unfold open_tm_wrt_tm. rewrite subst_open_rec; auto using lc_deg.
  simpl. destruct (y == x); subst; congruence.
Qed.

Lemma subst_intro_rec : forall a k u z, z `notin` fv_tm a ->
  open_tm_wrt_tm_rec k u a = subst_tm u z (open_tm_wrt_tm_rec k (a_Var_f z) a).
Proof.
  induction a; intros k u z Hx; simpl in *;
    repeat match goal with IH : forall _ _ _, _ `notin` fv_tm ?a -> _ = _ |- _ =>
      rewrite <- IH; [clear IH | solve [fsetdec]] end; auto.
  - des_lt; simpl; auto. destruct_if; congruence.
  - destruct (x == z); subst; auto. exfalso; fsetdec.
Qed.

Lemma subst_intro : forall a u x, x `notin` fv_tm a ->
  open_tm_wrt_tm a u = subst_tm u x (open_tm_wrt_tm a (a_Var_f x)).
Proof. intros; apply subst_intro_rec; auto. Qed.

Lemma deg_subst : forall a k u z, deg k a -> deg 0 u -> deg k (subst_tm u z a).
Proof.
  induction a; intros k u z H Hu; simpl in *; intuition eauto.
  destruct (x == z); simpl; auto. eapply deg_mono; eauto; lia.
Qed.

Lemma lc_subst : forall a u x, lc_tm a -> lc_tm u -> lc_tm (subst_tm u x a).
Proof. intros. apply deg_lc, deg_subst; auto using lc_deg. Qed.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : vars => x) in
  let B := gather_atoms_with (fun x : var => singleton x) in
  let C := gather_atoms_with (fun x : econtext => dom x) in
  let D := gather_atoms_with fv_tm in
  constr:(union A (union B (union C D))).

(** * Erasure and local closure *)

Lemma erasure_open_rec : forall phi a k u,
  erasure phi (open_tm_wrt_tm_rec k u a) =
  open_tm_wrt_tm_rec k (erasure phi u) (erasure phi a).
Proof.
  induction a; intros k u; simpl; destruct_if; simpl;
    repeat match goal with IH : forall _ _, erasure _ _ = _ |- _ => rewrite IH; clear IH end;
    auto.
  des_lt; auto.
Qed.

Lemma erasure_open_var : forall phi B x,
  erasure phi (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (erasure phi B) (a_Var_f x).
Proof. intros. unfold open_tm_wrt_tm. rewrite erasure_open_rec. reflexivity. Qed.

Lemma deg_erasure : forall phi a k, deg k a -> deg k (erasure phi a).
Proof.
  induction a; intros k H; simpl in *; destruct_if; simpl; intuition eauto.
Qed.

Lemma lc_erasure : forall phi a, lc_tm a -> lc_tm (erasure phi a).
Proof. intros. apply deg_lc, deg_erasure, lc_deg; auto. Qed.

Lemma Step_lc : forall a b, Step a b -> lc_tm b.
Proof.
  induction 1; try solve [constructor; auto]; try assumption.
  - inversion H0; subst. apply lc_open_deg; auto.
    destruct (atom_fresh empty) as [y _]. apply (lc_open_deg_inv _ (a_Var_f y)); auto.
  - inversion H; subst. constructor; auto.
  - inversion H; subst. constructor; auto.
    apply lc_open_deg; auto.
    destruct (atom_fresh empty) as [y _]. apply (lc_open_deg_inv _ (a_Var_f y)); auto.
Qed.

Lemma bot_leq : forall psi, q_Bot <= psi.
Proof.
  intro psi. apply leq_meet. rewrite meet_comm. apply meet_Bot_r.
Qed.

(** * Indistinguishability: regularity, weakening, substitution *)

Scheme CEq_mut := Induction for CEq Sort Prop
with GEq_mut := Induction for GEq Sort Prop.
Combined Scheme CEq_GEq_mutind from CEq_mut, GEq_mut.

Scheme CGrade_mut := Induction for CGrade Sort Prop
with Grade_mut := Induction for Grade Sort Prop.
Combined Scheme CGrade_Grade_mutind from CGrade_mut, Grade_mut.

Ltac open_binders :=
  repeat match goal with
  | H : forall x, x `notin` ?L -> _ /\ _ |- _ =>
      let y := fresh "y" in
      let Fr := fresh "Fr" in
      destruct (atom_fresh L) as [y Fr];
      destruct (H y Fr) as [? ?]; clear H
  end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac lc_solve :=
  repeat first [ assumption | constructor | intro ];
  try (eapply lc_open_rename; eassumption).

Lemma Eq_regular :
  (forall P psi phi a b, CEq P psi phi a b -> lc_tm a /\ lc_tm b /\ uniq P) /\
  (forall P psi a b, GEq P psi a b -> lc_tm a /\ lc_tm b /\ uniq P).
Proof.
  apply CEq_GEq_mutind; intros; open_binders; repeat split; lc_solve.
Qed.

Lemma GEq_lc1 : forall P psi a b, GEq P psi a b -> lc_tm a.
Proof. intros. first [apply (proj1 Eq_regular) in H | apply (proj2 Eq_regular) in H]; tauto. Qed.
Lemma GEq_lc2 : forall P psi a b, GEq P psi a b -> lc_tm b.
Proof. intros. first [apply (proj1 Eq_regular) in H | apply (proj2 Eq_regular) in H]; tauto. Qed.
Lemma GEq_uniq : forall P psi a b, GEq P psi a b -> uniq P.
Proof. intros. first [apply (proj1 Eq_regular) in H | apply (proj2 Eq_regular) in H]; tauto. Qed.
Lemma CEq_lc1 : forall P psi phi a b, CEq P psi phi a b -> lc_tm a.
Proof. intros. first [apply (proj1 Eq_regular) in H | apply (proj2 Eq_regular) in H]; tauto. Qed.
Lemma CEq_lc2 : forall P psi phi a b, CEq P psi phi a b -> lc_tm b.
Proof. intros. first [apply (proj1 Eq_regular) in H | apply (proj2 Eq_regular) in H]; tauto. Qed.
Lemma CEq_uniq : forall P psi phi a b, CEq P psi phi a b -> uniq P.
Proof. intros. first [apply (proj1 Eq_regular) in H | apply (proj2 Eq_regular) in H]; tauto. Qed.

Lemma Grade_regular :
  (forall P psi phi a, CGrade P psi phi a -> lc_tm a /\ uniq P) /\
  (forall P psi a, Grade P psi a -> lc_tm a /\ uniq P).
Proof.
  apply CGrade_Grade_mutind; intros; open_binders; repeat split; lc_solve.
Qed.

Ltac apply_geq_binder :=
  let L := gather_atoms in
  match goal with
  | |- GEq _ _ (a_Pi _ _ _) _ => apply (GEq_Pi L)
  | |- GEq _ _ (a_Abs _ _ _) _ => apply (GEq_Abs L)
  | |- GEq _ _ (a_WSigma _ _ _) _ => apply (GEq_WSigma L)
  | |- GEq _ _ (a_SSigma _ _ _) _ => apply (GEq_SSigma L)
  | |- GEq _ _ (a_LetPair _ _ _) _ => apply (GEq_LetPair L)
  end.

Lemma Eq_weaken_mut :
  (forall P psi phi a b, CEq P psi phi a b -> forall P1 P2 P3,
      P = P2 ++ P1 -> uniq (P2 ++ P3 ++ P1) -> CEq (P2 ++ P3 ++ P1) psi phi a b) /\
  (forall P psi a b, GEq P psi a b -> forall P1 P2 P3,
      P = P2 ++ P1 -> uniq (P2 ++ P3 ++ P1) -> GEq (P2 ++ P3 ++ P1) psi a b).
Proof.
  apply CEq_GEq_mutind; intros; subst;
    try (apply_geq_binder; [..|eauto|eauto]; [eauto|..]);
    try solve [econstructor; eauto 3 using binds_weaken].
  all: intros y Fr; match goal with |- GEq (?z ~ ?q ++ _) _ _ _ => rewrite_env ((z ~ q ++ P2) ++ P3 ++ P1) end;
    match goal with IH : forall x, x `notin` _ -> forall P1 P2 P3, _ |- _ =>
      eapply IH; [auto | simpl_env; reflexivity | simpl_env; solve_uniq] end.
Qed.

Lemma GEq_weaken : forall P1 P2 psi a b, GEq P1 psi a b -> uniq (P2 ++ P1) -> GEq (P2 ++ P1) psi a b.
Proof.
  intros. rewrite_env (nil ++ P2 ++ P1). eapply Eq_weaken_mut; eauto.
Qed.

Ltac subst_case :=
  first [ apply_geq_binder | econstructor ];
  match goal with
  | |- forall y, y `notin` _ -> _ =>
      let y := fresh "y" in let Fr := fresh "Fr" in
      intros y Fr;
      rewrite subst_open_var by first [assumption | fsetdec];
      rewrite subst_open_var by first [assumption | fsetdec];
      match goal with |- GEq (?z ~ ?q ++ ?R2 ++ ?R1) _ _ _ => rewrite_env ((z ~ q ++ R2) ++ R1) end;
      match goal with IH : forall z, z `notin` _ -> forall P1 P2 x psi0 a a', _ = _ -> _ -> _ |- _ =>
        eapply IH; [ fsetdec | simpl_env; reflexivity | eassumption ] end
  | |- uniq _ => eapply uniq_remove_mid; eassumption
  | |- is_true _ => assumption
  | |- not _ => assumption
  | |- lc_tm _ => apply lc_subst; assumption
  | |- _ => match goal with IH : forall P1 P2 x psi0 a a', _ = _ -> _ -> _ |- _ =>
        eapply IH; [ reflexivity | eassumption ] end
  end.

Lemma Eq_subst_mut :
  (forall P psi phi b b', CEq P psi phi b b' -> forall P1 P2 x psi0 a a',
      P = P2 ++ x ~ psi0 ++ P1 -> CEq P1 psi psi0 a a' ->
      CEq (P2 ++ P1) psi phi (subst_tm a x b) (subst_tm a' x b')) /\
  (forall P psi b b', GEq P psi b b' -> forall P1 P2 x psi0 a a',
      P = P2 ++ x ~ psi0 ++ P1 -> CEq P1 psi psi0 a a' ->
      GEq (P2 ++ P1) psi (subst_tm a x b) (subst_tm a' x b')).
Proof.
  apply CEq_GEq_mutind; intros; subst;
    match goal with H : CEq ?Q _ _ ?a ?a' |- context [?Q] =>
      assert (lc_tm a) by (eapply CEq_lc1; eauto);
      assert (lc_tm a') by (eapply CEq_lc2; eauto) end;
    simpl;
    try solve [subst_case].
  - (* Var *)
    destruct_if; subst.
    + match goal with H : binds _ _ _ |- _ =>
        apply binds_mid_eq in H; auto; subst end.
      match goal with H : CEq _ _ _ _ _ |- _ => inversion H; subst end.
      * apply GEq_weaken; auto. eapply uniq_remove_mid; eauto.
      * contradiction.
    + eapply GEq_Var; eauto using uniq_remove_mid, binds_remove_mid.
Qed.

Lemma GEq_open : forall L P psi psi0 b b' a a',
  (forall x, x `notin` L -> GEq (x ~ psi0 ++ P) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  CEq P psi psi0 a a' ->
  GEq P psi (open_tm_wrt_tm b a) (open_tm_wrt_tm b' a').
Proof.
  intros L P psi psi0 b b' a a' Hb Ha.
  pick fresh y.
  rewrite (@subst_intro b a y), (@subst_intro b' a' y); auto.
  rewrite_env (nil ++ P).
  eapply Eq_subst_mut; eauto. reflexivity.
Qed.

Lemma GEq_binder_lc2 : forall L P q psi b b',
  (forall x, x `notin` L -> GEq (x ~ q ++ P) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm b' (a_Var_f y)).
Proof.
  intros. destruct (atom_fresh L) as [z Fr].
  eapply lc_open_rename. eapply GEq_lc2; eauto.
Qed.

Lemma GEq_respects_Step : forall P phi b1 b1',
  GEq P phi b1 b1' -> forall b2, Step b1 b2 ->
  exists b2', Step b1' b2' /\ GEq P phi b2 b2'.
Proof.
  induction 1; intros bb Hs; inversion Hs; subst;
    try (match goal with IH : forall _, Step ?s _ -> exists _, _, Hst : Step ?s ?t |- _ =>
           destruct (IH _ Hst) as [b' [Hs' Hg']] end;
         eexists; split;
         [ econstructor; eauto using CEq_lc2, GEq_lc2, GEq_binder_lc2
         | econstructor; eauto ]; fail).
  - (* Beta *)
    match goal with H : GEq _ _ (a_Abs _ _ _) _ |- _ => inversion H; subst end.
    eexists; split.
    + apply S_Beta; eauto using CEq_lc2, GEq_lc2.
    + eapply GEq_open; eauto.
  - (* LetPairCong *)
    match goal with IH : forall _, Step ?s _ -> exists _, _, Hst : Step ?s ?t |- _ =>
      destruct (IH _ Hst) as [b' [Hs' Hg']] end.
    eexists; split.
    + eapply S_LetPairCong; [eapply GEq_lc2; eapply GEq_LetPair; eauto | eauto].
    + eapply GEq_LetPair; eauto.
  - (* LetPairBeta *)
    match goal with H : GEq _ _ (a_WPair _ _ _) _ |- _ => inversion H; subst end.
    eexists; split.
    + apply S_LetPairBeta; eauto using CEq_lc2, GEq_lc2.
      eapply GEq_lc2. eapply GEq_LetPair; eauto.
    + apply GEq_App.
      * eapply GEq_open; eauto.
      * apply CEq_Leq; auto using bot_leq.
  - (* Proj1Beta *)
    match goal with H : GEq _ _ (a_SPair _ _ _) _ |- _ => inversion H; subst end.
    eexists; split.
    + apply S_Proj1Beta; eauto using CEq_lc2, GEq_lc2.
    + match goal with H : CEq _ _ _ _ _ |- _ => inversion H; subst end; [auto | contradiction].
  - (* Proj2Beta *)
    match goal with H : GEq _ _ (a_SPair _ _ _) _ |- _ => inversion H; subst end.
    eexists; split.
    + apply S_Proj2Beta; eauto using CEq_lc2, GEq_lc2.
    + auto.
  - (* Case1Beta *)
    match goal with H : GEq _ _ (a_Inj1 _) _ |- _ => inversion H; subst end.
    eexists; split.
    + apply S_Case1Beta; eauto using GEq_lc2.
    + apply GEq_App; auto. apply CEq_Leq; auto.
  - (* Case2Beta *)
    match goal with H : GEq _ _ (a_Inj2 _) _ |- _ => inversion H; subst end.
    eexists; split.
    + apply S_Case2Beta; eauto using GEq_lc2.
    + apply GEq_App; auto. apply CEq_Leq; auto.
Qed.

Theorem CEq_GEq_respects_Step :
  (forall P phi phi0 b1 b1',
  CEq P phi phi0 b1 b1' ->  forall b2, Step b1 b2 ->
       exists b2', (phi0 <= phi -> Step b1' b2') /\ CEq P phi phi0 b2 b2') /\
  (forall P phi b1 b1',
  GEq P phi b1 b1' -> forall b2, Step b1 b2 ->
       exists b2', Step b1' b2' /\ GEq P phi b2 b2').
Proof.
  split.
  - intros P phi phi0 b1 b1' H b2 Hs. inversion H; subst.
    + destruct (GEq_respects_Step H1 Hs) as [b2' [? ?]].
      exists b2'. split; auto. apply CEq_Leq; auto.
    + exists b1'. split; [intro; contradiction | apply CEq_Nleq; eauto using Step_lc].
  - intros; eapply GEq_respects_Step; eauto.
Qed.

Lemma CGrade_lc : forall P psi phi a, CGrade P psi phi a -> lc_tm a.
Proof. intros. apply (proj1 Grade_regular) in H; tauto. Qed.
Lemma CGrade_uniq : forall P psi phi a, CGrade P psi phi a -> uniq P.
Proof. intros. apply (proj1 Grade_regular) in H; tauto. Qed.
Lemma Grade_uniq : forall P psi a, Grade P psi a -> uniq P.
Proof. intros. apply (proj2 Grade_regular) in H; tauto. Qed.

Theorem Erasure_Indistinguishability :
  (forall P phi psi a, CGrade P phi psi a -> CEq P phi psi a (erasure phi a)) /\
  (forall P phi a, Grade P phi a -> GEq P phi a (erasure phi a)).
Proof.
  apply CGrade_Grade_mutind; intros; simpl;
    repeat match goal with |- context [if q_leb ?a ?b then _ else _] =>
      let E := fresh "E" in destruct (q_leb a b) eqn:E end;
    first [ apply CEq_Leq; solve [auto]
          | apply CEq_Nleq; solve [auto using lc_erasure]
          | apply_geq_binder
          | econstructor ];
    try match goal with
        | |- forall y, y `notin` _ -> _ =>
            let y := fresh "y" in let Fr := fresh "Fr" in
            intros y Fr; rewrite <- erasure_open_var; auto
        | |- CEq _ _ _ _ a_TmUnit =>
            apply CEq_Nleq;
            [ eapply CGrade_lc; eassumption
            | constructor
            | unfold is_true; congruence
            | eapply CGrade_uniq; eassumption ]
        end;
    eauto.
Qed.
