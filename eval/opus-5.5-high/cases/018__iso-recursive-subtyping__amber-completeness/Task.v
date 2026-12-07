Require Import AmberBase.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

Definition env_mode := list ( Mode).

Definition eqMode (a b: Mode)  : bool :=
  match a,b with
  | Pos, Pos => true
  | Neg, Neg => true
  | _,_ => false
  end.

Fixpoint amber_cov (Ea : env_amber) (Em : env_mode) (T:typ) (m:Mode) : typ :=
  match Ea, Em with
  | (X,Y)::E, m'::Em' => if (eqMode m' m) then amber_cov E Em' (subst_tt X Y T) m
                         else amber_cov E Em' T m
  | _,_ => T
  end.

(* ---------- Helpers ---------- *)

Fixpoint fv_tt (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_nat => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{X}}
  | typ_mu T => fv_tt T
  | typ_arrow T1 T2 => fv_tt T1 \u fv_tt T2
  end.

Fixpoint ren (h : atom -> atom) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_nat => typ_nat
  | typ_bvar n => typ_bvar n
  | typ_fvar X => typ_fvar (h X)
  | typ_mu T => typ_mu (ren h T)
  | typ_arrow T1 T2 => typ_arrow (ren h T1) (ren h T2)
  end.

Definition upd (h : atom -> atom) (Y Y' : atom) : atom -> atom :=
  fun X => if X == Y then Y' else h X.

Definition updb (md : atom -> bool) (Y : atom) (b : bool) : atom -> bool :=
  fun X => if X == Y then b else md X.

Inductive lc : typ -> Prop :=
| lc_top : lc typ_top
| lc_nat : lc typ_nat
| lc_fvar : forall X, lc (typ_fvar X)
| lc_arrow : forall A B, lc A -> lc B -> lc (typ_arrow A B)
| lc_mu : forall L A, (forall X, X \notin L -> lc (open_tt A X)) -> lc (typ_mu A).

Lemma typ_eq_dec : forall A B : typ, {A = B} + {A <> B}.
Proof. decide equality; first [apply Nat.eq_dec | apply eq_dec]. Qed.

Lemma ren_open : forall h T k U,
  ren h (open_tt_rec k U T) = open_tt_rec k (ren h U) (ren h T).
Proof.
  induction T; intros; simpl; auto.
  - destruct (k === n); auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma ren_ext : forall f g T,
  (forall X, X \in fv_tt T -> f X = g X) -> ren f T = ren g T.
Proof.
  induction T; simpl; intros; f_equal; auto.
  all: try (apply H; fsetdec).
  all: try (apply IHT1; intros; apply H; fsetdec).
  all: try (apply IHT2; intros; apply H; fsetdec).
Qed.

Lemma ren_id : forall T, ren (fun X => X) T = T.
Proof. induction T; simpl; f_equal; auto. Qed.

Lemma upd_eq : forall h Y Y', upd h Y Y' Y = Y'.
Proof. intros. unfold upd. destruct (Y == Y); congruence. Qed.

Lemma upd_neq : forall h Y Y' X, X <> Y -> upd h Y Y' X = h X.
Proof. intros. unfold upd. destruct (X == Y); congruence. Qed.

Lemma updb_eq : forall h Y b, updb h Y b Y = b.
Proof. intros. unfold updb. destruct (Y == Y); congruence. Qed.

Lemma updb_neq : forall h Y b X, X <> Y -> updb h Y b X = h X.
Proof. intros. unfold updb. destruct (X == Y); congruence. Qed.

Lemma ren_upd_fresh : forall h Y Y' T, Y \notin fv_tt T -> ren (upd h Y Y') T = ren h T.
Proof.
  intros. apply ren_ext. intros. apply upd_neq. intro; subst. contradiction.
Qed.

Lemma ren_open_swap : forall A (X V : atom), X \notin fv_tt A ->
  ren (upd (fun Y => Y) X V) (open_tt A X) = open_tt A V.
Proof.
  intros. unfold open_tt. rewrite ren_open. simpl. rewrite upd_eq.
  rewrite ren_upd_fresh; auto. rewrite ren_id. auto.
Qed.

Lemma ren_open_upd : forall f T (X Y : atom), X \notin fv_tt T ->
  open_tt (ren f T) Y = ren (upd f X Y) (open_tt T X).
Proof.
  intros. unfold open_tt. rewrite ren_open. simpl. rewrite upd_eq.
  rewrite ren_upd_fresh; auto.
Qed.

Lemma fv_or_closed : forall T, (exists X, X \in fv_tt T) \/ (forall f, ren f T = T).
Proof.
  induction T; simpl; auto.
  - left. exists a. fsetdec.
  - destruct IHT as [[X ?] | ?]; [left; exists X; auto | right; intros; f_equal; auto].
  - destruct IHT1 as [[X ?] | ?]; [left; exists X; fsetdec | ].
    destruct IHT2 as [[X ?] | ?]; [left; exists X; fsetdec | ].
    right; intros; f_equal; auto.
Qed.

Lemma subst_intro : forall T X U k, X \notin fv_tt T ->
  open_tt_rec k U T = subst_tt X U (open_tt_rec k (typ_fvar X) T).
Proof.
  induction T; simpl; intros; auto.
  - destruct (k === n); simpl; auto. destruct (X == X); congruence.
  - destruct (a == X); auto. subst. fsetdec.
  - f_equal; auto.
  - f_equal; [apply IHT1 | apply IHT2]; fsetdec.
Qed.

Lemma open_rec_lc_aux : forall T j V i U,
  i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal; eauto.
  destruct (j === n); destruct (i === n); subst; try congruence.
  simpl in *. destruct (n === n); congruence.
Qed.

Lemma open_lc : forall T, lc T -> forall k U, open_tt_rec k U T = T.
Proof.
  induction 1; intros; simpl; f_equal; auto.
  pick fresh X for L.
  symmetry. apply (open_rec_lc_aux A 0 (typ_fvar X) (S k) U); auto.
  unfold open_tt in H0. rewrite H0; auto.
Qed.

Lemma subst_open : forall Z U T S k, lc U ->
  subst_tt Z U (open_tt_rec k S T) = open_tt_rec k (subst_tt Z U S) (subst_tt Z U T).
Proof.
  induction T; simpl; intros; f_equal; auto.
  - destruct (k === n); auto.
  - destruct (a == Z); simpl; auto. rewrite open_lc; auto.
Qed.

Lemma subst_open_var : forall Z U T (Y : atom), lc U -> Y <> Z ->
  subst_tt Z U (open_tt T Y) = open_tt (subst_tt Z U T) Y.
Proof.
  intros. unfold open_tt. rewrite subst_open; auto. simpl.
  destruct (Y == Z); congruence.
Qed.

Lemma subst_open_open : forall Z U T (Y : atom), lc U -> Y <> Z ->
  subst_tt Z U (open_tt T (open_tt T Y)) =
  open_tt (subst_tt Z U T) (open_tt (subst_tt Z U T) Y).
Proof.
  intros. unfold open_tt at 1. rewrite subst_open; auto.
  rewrite subst_open_var; auto.
Qed.

Lemma fv_open_sub : forall T k U X, X \in fv_tt T -> X \in fv_tt (open_tt_rec k U T).
Proof.
  induction T; simpl; intros; auto; try fsetdec.
  apply AtomSetImpl.union_1 in H. destruct H.
  apply AtomSetImpl.union_2; auto. apply AtomSetImpl.union_3; auto.
Qed.

Lemma open_inj : forall T1 T2 k X, X \notin fv_tt T1 -> X \notin fv_tt T2 ->
  open_tt_rec k (typ_fvar X) T1 = open_tt_rec k (typ_fvar X) T2 -> T1 = T2.
Proof.
  induction T1; intros T2 k X H1 H2 Heq; destruct T2; simpl in *;
    repeat match goal with H : context [?a === ?b] |- _ => destruct (a === b) end;
    subst; try discriminate; auto;
    try (inversion Heq; subst; fsetdec).
  - inversion Heq; subst. f_equal. eapply IHT1; eauto.
  - inversion Heq; subst. f_equal; [eapply IHT1_1 | eapply IHT1_2]; eauto.
Qed.

Inductive Reach (X : atom) : bool -> typ -> typ -> bool -> Prop :=
| r_leaf : forall q, Reach X q (typ_fvar X) (typ_fvar X) q
| r_arrL : forall q A1 A2 B1 B2 r,
    Reach X (negb q) B1 A1 r -> Reach X q (typ_arrow A1 A2) (typ_arrow B1 B2) r
| r_arrR : forall q A1 A2 B1 B2 r,
    Reach X q A2 B2 r -> Reach X q (typ_arrow A1 A2) (typ_arrow B1 B2) r
| r_rec1 : forall L q A B r,
    (forall Y, Y \notin L -> Reach X q (open_tt A Y) (open_tt B Y) r) ->
    Reach X q (typ_mu A) (typ_mu B) r
| r_rec2 : forall L q A B r,
    (forall Y, Y \notin L ->
       Reach X q (open_tt A (open_tt A Y)) (open_tt B (open_tt B Y)) r) ->
    Reach X q (typ_mu A) (typ_mu B) r.

Lemma reach_ren : forall X q A B r, Reach X q A B r ->
  forall h, Reach (h X) q (ren h A) (ren h B) r.
Proof.
  induction 1; intros; simpl.
  - constructor.
  - apply r_arrL; auto.
  - apply r_arrR; auto.
  - apply r_rec1 with (L := L \u fv_tt A \u fv_tt B \u {{X}}). intros Y HY.
    specialize (H0 Y ltac:(fsetdec) (upd h Y Y)).
    unfold open_tt in *. rewrite !ren_open in H0. simpl in H0.
    rewrite upd_eq, !ren_upd_fresh, upd_neq in H0; auto; fsetdec.
  - apply r_rec2 with (L := L \u fv_tt A \u fv_tt B \u {{X}}). intros Y HY.
    specialize (H0 Y ltac:(fsetdec) (upd h Y Y)).
    unfold open_tt in *. rewrite !ren_open in H0. simpl in H0.
    rewrite upd_eq, !ren_upd_fresh, upd_neq in H0; auto; fsetdec.
Qed.

Lemma reach_rename_other : forall W q A B r (X V : atom),
  Reach W q (open_tt A X) (open_tt B X) r ->
  X \notin fv_tt A \u fv_tt B -> W <> X ->
  Reach W q (open_tt A V) (open_tt B V) r.
Proof.
  intros. apply reach_ren with (h := upd (fun Y => Y) X V) in H.
  rewrite !ren_open_swap, upd_neq in H; auto.
Qed.

Lemma reach_rename_self : forall q A B r (X V : atom),
  Reach X q (open_tt A X) (open_tt B X) r ->
  X \notin fv_tt A \u fv_tt B ->
  Reach V q (open_tt A V) (open_tt B V) r.
Proof.
  intros. apply reach_ren with (h := upd (fun Y => Y) X V) in H.
  rewrite !ren_open_swap, upd_eq in H; auto.
Qed.

Lemma reach_shift : forall X q A B r, Reach X q A B r -> Reach X (negb q) A B (negb r).
Proof.
  induction 1.
  - constructor.
  - apply r_arrL. rewrite Bool.negb_involutive in *. auto.
  - apply r_arrR; auto.
  - eapply r_rec1; eauto.
  - eapply r_rec2; eauto.
Qed.

Lemma reach_compose : forall Z q A B r1, Reach Z q A B r1 ->
  forall X U r2, lc U -> Reach X r1 U U r2 ->
  Reach X q (subst_tt Z U A) (subst_tt Z U B) r2.
Proof.
  induction 1; intros; simpl.
  - destruct (Z == Z); congruence.
  - apply r_arrL; auto.
  - apply r_arrR; auto.
  - apply r_rec1 with (L := L \u {{Z}}). intros Y HY.
    rewrite <- !subst_open_var; auto.
  - apply r_rec2 with (L := L \u {{Z}}). intros Y HY.
    rewrite <- !subst_open_open; auto.
Qed.

Lemma reach_all : forall T, lc T -> forall X q, X \in fv_tt T -> exists r, Reach X q T T r.
Proof.
  induction 1; simpl; intros.
  - fsetdec.
  - fsetdec.
  - exists q. assert (X0 = X) by fsetdec. subst. constructor.
  - apply AtomSetImpl.union_1 in H1. destruct H1.
    + destruct (IHlc1 X (negb q) H1) as [r ?]. exists r. apply r_arrL; auto.
    + destruct (IHlc2 X q H1) as [r ?]. exists r. apply r_arrR; auto.
  - pick fresh Y for (L \u fv_tt A \u {{X}}).
    destruct (H0 Y ltac:(fsetdec) X q) as [r ?].
    { unfold open_tt. apply fv_open_sub; auto. }
    exists r. apply r_rec1 with (L := fv_tt A \u {{X}} \u {{Y}}). intros.
    eapply reach_rename_other; eauto; fsetdec.
Qed.

(* Following a reach path inside a subtyping derivation *)
Lemma reach_sub : forall Z q A B r, Reach Z q A B r ->
  forall E U V, lc U -> lc V ->
  sub E (subst_tt Z U A) (subst_tt Z V B) ->
  exists E', sub E' (if Bool.eqb r q then U else V) (if Bool.eqb r q then V else U).
Proof.
  induction 1; intros E U V HU HV Hs; simpl in Hs.
  - destruct (Z == Z); try congruence. rewrite Bool.eqb_reflx. eauto.
  - inversion Hs; subst.
    match goal with Hb : sub _ (subst_tt Z V B1) _ |- _ => destruct (IHReach _ _ _ HV HU Hb) as [E' ?] end.
    exists E'. destruct r, q; simpl in *; auto.
  - inversion Hs; subst. eauto.
  - inversion Hs; subst.
    pick fresh Y for (L \u L0 \u {{Z}}).
    apply (H0 Y ltac:(fsetdec) (Y ~ bind_sub ++ E)); auto.
    rewrite !subst_open_var; auto.
  - inversion Hs; subst.
    pick fresh Y for (L \u L0 \u {{Z}}).
    apply (H0 Y ltac:(fsetdec) (Y ~ bind_sub ++ E)); auto.
    rewrite !subst_open_open; auto.
Qed.

Lemma sub_antisym : forall E1 A B, sub E1 A B -> forall E2, sub E2 B A -> A = B.
Proof.
  induction 1; intros E2 Hb; auto.
  - inversion Hb; auto.
  - inversion Hb; subst. f_equal; [symmetry|]; eauto.
  - inversion Hb; subst.
    pick fresh X for (L \u L0 \u fv_tt A1 \u fv_tt A2).
    f_equal. apply open_inj with (k := 0) (X := X); try fsetdec.
    eapply H0; eauto.
Qed.

Lemma WF_lc : forall E A, WF E A -> lc A.
Proof.
  induction 1; econstructor; eauto.
Qed.

Lemma WF_fv : forall E A, WF E A -> forall X, X \in fv_tt A -> X \in dom E.
Proof.
  induction 1; simpl; intros X0 HX0; try fsetdec.
  - assert (X0 = X) by fsetdec. subst. eapply binds_In; eauto.
  - apply AtomSetImpl.union_1 in HX0. destruct HX0; auto.
  - pick fresh Y for (L \u {{X0}}).
    assert (X0 \in dom (Y ~ bind_sub ++ E)).
    { apply H0; auto. unfold open_tt. apply fv_open_sub; auto. }
    simpl in *. fsetdec.
Qed.

Lemma sub_regular : forall E A B, sub E A B -> WF E A /\ WF E B.
Proof.
  induction 1; split; try destruct IHsub1; try destruct IHsub2; try constructor; auto.
  - apply WF_rec with (L := L); intros; [apply H0 | apply H2]; auto.
  - apply WF_rec with (L := L); intros; [apply H0 | apply H2]; auto.
Qed.

Definition inA (X : atom) (Ea : env_amber) := exists Y, In (X, Y) Ea \/ In (Y, X) Ea.

Lemma WF_wf_amber : forall E T, WF E T -> forall Ea g, wfe_amber Ea ->
  (forall X, X \in dom E -> inA (g X) Ea) -> wf_amber Ea (ren g T).
Proof.
  induction 1; intros Ea g Hwfe Hin; simpl.
  - apply wfa_top; auto.
  - apply wfa_nat; auto.
  - destruct (Hin X) as [Y [? | ?]]; [eapply binds_In; eauto | |].
    + eapply wfa_fvarl; eauto.
    + eapply wfa_fvarr; eauto.
  - apply wfa_arrow; auto.
  - apply wfa_rec with (L := L \u dom E \u domA Ea \u fv_tt A). intros X Y HX HY.
    rewrite ren_open_upd with (X := X); [| fsetdec].
    apply H0; [fsetdec | | ].
    + simpl. constructor; auto; fsetdec.
    + intros W HW. simpl in HW. destruct (W == X).
      * subst. rewrite upd_eq. exists Y. left. simpl. auto.
      * rewrite upd_neq; auto. destruct (Hin W) as [Z [? | ?]]; [fsetdec | |];
          exists Z; simpl; auto.
Qed.

Lemma mode_inA : forall (b : bool) X Y Ea,
  (if b then In (X, Y) Ea else In (Y, X) Ea) -> inA X Ea /\ inA Y Ea.
Proof.
  intros. destruct b; split; first [exists Y; now auto | exists X; now auto].
Qed.

Lemma rec_old : forall A1 A2 (X W : atom) q r,
  X \notin fv_tt A1 \u fv_tt A2 -> W <> X ->
  ~ Reach W q (typ_mu A1) (typ_mu A2) r ->
  ~ Reach W q (open_tt A1 X) (open_tt A2 X) r.
Proof.
  intros. intro HR. apply H1.
  apply r_rec1 with (L := fv_tt A1 \u fv_tt A2 \u {{X}} \u {{W}}). intros.
  eapply reach_rename_other; eauto.
Qed.

Lemma open_open_subst : forall A (X : atom), X \notin fv_tt A ->
  open_tt A (open_tt A X) = subst_tt X (open_tt A X) (open_tt A X).
Proof. intros. unfold open_tt at 1. apply subst_intro; auto. Qed.

Lemma rec_key : forall E A1 A2 X q (md : atom -> bool),
  X \notin fv_tt A1 \u fv_tt A2 \u dom E ->
  sub (X ~ bind_sub ++ E) (open_tt A1 X) (open_tt A2 X) ->
  sub (X ~ bind_sub ++ E) (open_tt A1 (open_tt A1 X)) (open_tt A2 (open_tt A2 X)) ->
  WF E (typ_mu A1) ->
  (forall Z, Z \in dom E -> ~ Reach Z q (typ_mu A1) (typ_mu A2) (negb (md Z))) ->
  (A1 <> A2 \/ exists Z, Z \in fv_tt A1) ->
  ~ Reach X q (open_tt A1 X) (open_tt A2 X) (negb q).
Proof.
  intros E A1 A2 X q md Hfr Hs Hd Hwf Hbad Hcase HR.
  destruct (sub_regular _ _ _ Hs) as [Hw1 Hw2].
  assert (Hd' : sub (X ~ bind_sub ++ E)
                 (subst_tt X (open_tt A1 X) (open_tt A1 X))
                 (subst_tt X (open_tt A2 X) (open_tt A2 X))).
  { rewrite <- !open_open_subst by fsetdec. exact Hd. }
  destruct (reach_sub _ _ _ _ _ HR _ _ _ (WF_lc _ _ Hw1) (WF_lc _ _ Hw2) Hd') as [E' HE'].
  replace (Bool.eqb (negb q) q) with false in HE' by (destruct q; reflexivity).
  pose proof (sub_antisym _ _ _ Hs _ HE') as Heq.
  apply open_inj in Heq; [| fsetdec | fsetdec]. subst A2.
  destruct Hcase as [Hc | [Z HZ]]; [congruence |].
  assert (HZE : Z \in dom E) by (apply (WF_fv _ _ Hwf); exact HZ).
  assert (HZX : Z <> X) by (intro; subst; fsetdec).
  inversion Hwf; subst.
  destruct (reach_all _ (WF_lc _ _ Hw1) Z q) as [r Hr].
  { unfold open_tt. apply fv_open_sub; auto. }
  assert (Hp1 : Reach Z q (typ_mu A1) (typ_mu A1) r).
  { apply r_rec1 with (L := fv_tt A1 \u {{X}} \u {{Z}}). intros V HV.
    apply (reach_rename_other Z q A1 A1 r X V Hr); fsetdec. }
  assert (Hp2 : Reach Z q (typ_mu A1) (typ_mu A1) (negb r)).
  { apply r_rec2 with (L := L \u fv_tt A1 \u {{X}} \u {{Z}}). intros V HV.
    rewrite open_open_subst by fsetdec.
    apply reach_compose with (r1 := negb q).
    - apply (reach_rename_self q A1 A1 (negb q) X V HR). fsetdec.
    - eapply WF_lc. apply H0. fsetdec.
    - apply reach_shift. apply (reach_rename_other Z q A1 A1 r X V Hr); fsetdec. }
  apply (Hbad Z HZE). destruct r, (md Z); simpl in *; auto.
Qed.

Lemma amber_trans : forall E P Q, sub E P Q -> forall (Ea : env_amber) (f : atom -> atom) (md : atom -> bool) (q : bool),
  wfe_amber Ea ->
  (forall X, X \in dom E -> if md X then In (X, f X) Ea else In (f X, X) Ea) ->
  (forall X, X \in dom E -> ~ Reach X q P Q (negb (md X))) ->
  sub_amber Ea (if q then P else ren f P) (if q then ren f Q else Q).
Proof.
  induction 1; intros Ea f md q Hwfe Hmd Hbad.
  - destruct q; simpl; apply sam_nat; auto.
  - assert (HX : X \in dom E) by (eapply binds_In; eauto).
    specialize (Hmd X HX). specialize (Hbad X HX).
    destruct q, (md X); simpl in *;
      try (exfalso; apply Hbad; constructor); apply sam_fvar; auto.
  - destruct q; simpl; apply sam_top; auto.
    + rewrite <- (ren_id A). apply WF_wf_amber with (E := E); auto.
      intros. destruct (mode_inA _ _ _ _ (Hmd X H1)); auto.
    + apply WF_wf_amber with (E := E); auto.
      intros. destruct (mode_inA _ _ _ _ (Hmd X H1)); auto.
  - destruct q; simpl; apply sam_arrow.
    + apply (IHsub1 Ea f md false); auto.
      intros. intro. apply (Hbad X H1). apply r_arrL. auto.
    + apply (IHsub2 Ea f md true); auto.
      intros. intro. apply (Hbad X H1). apply r_arrR. auto.
    + apply (IHsub1 Ea f md true); auto.
      intros. intro. apply (Hbad X H1). apply r_arrL. auto.
    + apply (IHsub2 Ea f md false); auto.
      intros. intro. apply (Hbad X H1). apply r_arrR. auto.
  - assert (Hreg : WF E (typ_mu A1) /\ WF E (typ_mu A2))
      by (apply sub_regular; eapply sa_rec; eauto).
    destruct Hreg as [Hw1 Hw2].
    assert (Hcase : (A1 = A2 /\ forall g, ren g A1 = A1) \/
                    (A1 <> A2 \/ exists Z, Z \in fv_tt A1)).
    { destruct (typ_eq_dec A1 A2); [| auto].
      destruct (fv_or_closed A1); auto. }
    destruct Hcase as [[Heq Hcl] | Hcase].
    + subst A2. assert (Hs : sub_amber Ea (typ_mu A1) (typ_mu A1)).
      { apply sam_refl; auto. rewrite <- (ren_id (typ_mu A1)).
        apply WF_wf_amber with (E := E); auto.
        intros. destruct (mode_inA _ _ _ _ (Hmd X H3)); auto. }
      destruct q; simpl; rewrite ?Hcl; auto.
    + destruct q; simpl.
      * apply sam_rec with (L := L \u dom E \u domA Ea \u fv_tt A1 \u fv_tt A2).
        intros X Y HX HY.
        rewrite ren_open_upd with (X := X); [| fsetdec].
        apply (H0 X ltac:(fsetdec) ((X, Y) :: Ea) (upd f X Y) (updb md X true) true).
        -- constructor; auto; fsetdec.
        -- intros W HW. simpl in HW. destruct (W == X).
           ++ subst. rewrite updb_eq, upd_eq. simpl; auto.
           ++ rewrite updb_neq, upd_neq; auto.
              specialize (Hmd W ltac:(fsetdec)). destruct (md W); simpl; auto.
        -- intros W HW. simpl in HW. destruct (W == X).
           ++ subst. rewrite updb_eq.
              apply (rec_key E A1 A2 _ _ md); [fsetdec | apply H; fsetdec | apply H1; fsetdec | exact Hw1 | exact Hbad | exact Hcase].
           ++ rewrite updb_neq; auto. apply rec_old; [fsetdec | assumption | apply Hbad; fsetdec].
      * apply sam_rec with (L := L \u dom E \u domA Ea \u fv_tt A1 \u fv_tt A2).
        intros X Y HX HY.
        rewrite ren_open_upd with (X := Y); [| fsetdec].
        apply (H0 Y ltac:(fsetdec) ((X, Y) :: Ea) (upd f Y X) (updb md Y false) false).
        -- constructor; auto; fsetdec.
        -- intros W HW. simpl in HW. destruct (W == Y).
           ++ subst. rewrite updb_eq, upd_eq. simpl; auto.
           ++ rewrite updb_neq, upd_neq; auto.
              specialize (Hmd W ltac:(fsetdec)). destruct (md W); simpl; auto.
        -- intros W HW. simpl in HW. destruct (W == Y).
           ++ subst. rewrite updb_eq.
              apply (rec_key E A1 A2 _ _ md); [fsetdec | apply H; fsetdec | apply H1; fsetdec | exact Hw1 | exact Hbad | exact Hcase].
           ++ rewrite updb_neq; auto. apply rec_old; [fsetdec | assumption | apply Hbad; fsetdec].
Qed.

Theorem amber_complete: forall  A B,
    sub nil A B ->
    sub_amber nil (amber_cov nil nil A Neg) (amber_cov nil nil B Pos) .
Proof.
  intros A B H. simpl.
  pose proof (amber_trans nil A B H nil (fun X => X) (fun _ => true) true wfea_base) as Ht.
  simpl in Ht. rewrite ren_id in Ht.
  apply Ht; intros X HX; simpl in HX; fsetdec.
Qed.
