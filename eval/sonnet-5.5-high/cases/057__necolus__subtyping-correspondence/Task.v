Require Import Metalib.Metatheory.

Require Import syntax_ott.

Require Import List.

Require Import Lia.

Import ListNotations.

Definition applyfs (fs : ls) (A : styp) :=
  fold_right (fun el acc =>
                match el with
                | st_ty A => styp_arrow A acc
                | st_la l => styp_rcd l acc
                end) A fs.

Lemma applyfs_app : forall fs gs B,
    applyfs (fs ++ gs) B = applyfs fs (applyfs gs B).
Proof.
  intros. unfold applyfs. rewrite fold_right_app. reflexivity.
Qed.

Lemma calTop_sub : forall fs, sub styp_top (applyfs fs styp_top) (calTop fs).
Proof.
  induction fs as [|a fs IH]; simpl.
  - apply S_top.
  - destruct a as [A|l]; simpl.
    + eapply S_trans.
      * apply S_arr; [apply S_refl | exact IH].
      * eapply S_trans.
        -- apply S_arr; apply S_top.
        -- eapply S_trans; [apply S_topArr | apply S_top].
    + eapply S_trans.
      * apply S_rcd. exact IH.
      * apply S_topRcd.
Qed.

Lemma calAnd_sub : forall fs X Y,
    sub (styp_and (applyfs fs X) (applyfs fs Y)) (applyfs fs (styp_and X Y)) (calAnd fs).
Proof.
  induction fs as [|a fs IH]; intros X Y; simpl.
  - apply S_refl.
  - destruct a as [A|l]; simpl.
    + eapply S_trans.
      * apply S_arr; [apply S_refl | apply IH].
      * apply S_distArr.
    + eapply S_trans.
      * apply S_rcd. apply IH.
      * apply S_distRcd.
Qed.

Theorem ASub2sub : forall fs A B c,
    ASub fs A B c -> sub A (applyfs fs B) c.
Proof.
  intros fs A B c H.
  induction H as [ | l fs A c H IH | fs A l B c H IH | fs A
                 | fs A B1 B2 c1 c2 H1 IH1 H2 IH2 | fs A B1 B2 c H IH
                 | fs A1 A2 c H IH | fs A1 A2 c H IH
                 | A fs A1 A2 c1 c2 H1 IH1 H2 IH2 ].
  - apply S_refl.
  - simpl. apply S_rcd. exact IH.
  - rewrite applyfs_app in IH. exact IH.
  - eapply S_trans; [apply calTop_sub | apply S_top].
  - eapply S_trans; [apply calAnd_sub | apply S_and; assumption].
  - rewrite applyfs_app in IH. exact IH.
  - eapply S_trans; [exact IH | apply S_andl].
  - eapply S_trans; [exact IH | apply S_andr].
  - simpl. apply S_arr; assumption.
Qed.

(* Inversion lemmas *)

Lemma inv_rcd : forall gs A l B c,
    ASub gs A (styp_rcd l B) c -> ASub (gs ++ [st_la l]) A B c.
Proof. intros. inversion H; subst. assumption. Qed.

Lemma inv_arr : forall gs A B1 B2 c,
    ASub gs A (styp_arrow B1 B2) c -> ASub (gs ++ [st_ty B1]) A B2 c.
Proof. intros. inversion H; subst. assumption. Qed.

Lemma inv_and : forall gs A B1 B2 c,
    ASub gs A (styp_and B1 B2) c ->
    exists c1 c2, ASub gs A B1 c1 /\ ASub gs A B2 c2.
Proof. intros. inversion H; subst. eauto. Qed.

(* Lifting a source type *)

Lemma lift : forall pre A A',
    (forall fs c, ASub fs A styp_nat c -> exists c', ASub (pre ++ fs) A' styp_nat c') ->
    forall B fs c, ASub fs A B c -> exists c', ASub (pre ++ fs) A' B c'.
Proof.
  intros pre A A' Hn B.
  induction B; intros fs c H.
  - eexists. apply A_top.
  - eapply Hn. exact H.
  - apply inv_and in H as (c1 & c2 & H1 & H2).
    destruct (IHB1 _ _ H1) as [d1 D1].
    destruct (IHB2 _ _ H2) as [d2 D2].
    eexists. apply A_and; eassumption.
  - apply inv_arr in H.
    destruct (IHB2 _ _ H) as [d D].
    rewrite app_assoc in D.
    eexists. apply A_arr. exact D.
  - apply inv_rcd in H.
    destruct (IHB _ _ H) as [d D].
    rewrite app_assoc in D.
    eexists. apply A_rcd. exact D.
Qed.

Lemma wk_l : forall A1 A2 B fs c,
    ASub fs A1 B c -> exists c', ASub fs (styp_and A1 A2) B c'.
Proof.
  intros A1 A2 B fs c H.
  destruct (lift nil A1 (styp_and A1 A2)) with (B := B) (fs := fs) (c := c) as [d D].
  - intros fs0 c0 H0. eexists. apply A_andN1. exact H0.
  - exact H.
  - eexists. exact D.
Qed.

Lemma wk_r : forall A1 A2 B fs c,
    ASub fs A2 B c -> exists c', ASub fs (styp_and A1 A2) B c'.
Proof.
  intros A1 A2 B fs c H.
  destruct (lift nil A2 (styp_and A1 A2)) with (B := B) (fs := fs) (c := c) as [d D].
  - intros fs0 c0 H0. eexists. apply A_andN2. exact H0.
  - exact H.
  - eexists. exact D.
Qed.

Lemma pre_arr : forall B1 A1 A2 B fs c c1,
    ASub nil B1 A1 c1 ->
    ASub fs A2 B c -> exists c', ASub (st_ty B1 :: fs) (styp_arrow A1 A2) B c'.
Proof.
  intros B1 A1 A2 B fs c c1 H1 H.
  destruct (lift [st_ty B1] A2 (styp_arrow A1 A2)) with (B := B) (fs := fs) (c := c) as [d D].
  - intros fs0 c0 H0. eexists. eapply A_arrNat; eassumption.
  - exact H.
  - eexists. exact D.
Qed.

Lemma pre_rcd : forall l A B fs c,
    ASub fs A B c -> exists c', ASub (st_la l :: fs) (styp_rcd l A) B c'.
Proof.
  intros l A B fs c H.
  destruct (lift [st_la l] A (styp_rcd l A)) with (B := B) (fs := fs) (c := c) as [d D].
  - intros fs0 c0 H0. eexists. apply A_rcdNat. exact H0.
  - exact H.
  - eexists. exact D.
Qed.

Lemma arr_lem : forall A1 A2 B1 B2 c1 c2,
    ASub nil B1 A1 c1 -> ASub nil A2 B2 c2 ->
    exists c, ASub nil (styp_arrow A1 A2) (styp_arrow B1 B2) c.
Proof.
  intros. destruct (pre_arr B1 A1 A2 B2 nil c2 c1 H H0) as [d D].
  eexists. apply A_arr. exact D.
Qed.

Lemma rcd_lem : forall l A B c,
    ASub nil A B c -> exists c', ASub nil (styp_rcd l A) (styp_rcd l B) c'.
Proof.
  intros. destruct (pre_rcd l A B nil c H) as [d D].
  eexists. apply A_rcd. exact D.
Qed.

Lemma refl_lem : forall A, exists c, ASub nil A A c.
Proof.
  induction A as [ | | A1 IH1 A2 IH2 | A1 IH1 A2 IH2 | l A IH].
  - eexists. apply A_top.
  - eexists. apply A_nat.
  - destruct IH1 as [c1 H1], IH2 as [c2 H2].
    destruct (wk_l _ A2 _ _ _ H1) as [d1 D1].
    destruct (wk_r A1 _ _ _ _ H2) as [d2 D2].
    eexists. apply A_and; eassumption.
  - destruct IH1 as [c1 H1], IH2 as [c2 H2].
    eapply arr_lem; eassumption.
  - destruct IH as [c H].
    eapply rcd_lem; eassumption.
Qed.

(* Transitivity *)

Fixpoint size (A : styp) : nat :=
  match A with
  | styp_top => 1
  | styp_nat => 1
  | styp_and A B => S (size A + size B)
  | styp_arrow A B => S (size A + size B)
  | styp_rcd _ A => S (size A)
  end.

Definition Tr (B : styp) : Prop :=
  forall A C c1 c2, ASub nil A B c1 -> ASub nil B C c2 -> exists c, ASub nil A C c.

Lemma contra : forall D, Tr D ->
    forall fs Y c' T, ASub fs Y T c' -> T = styp_nat ->
    forall gs hs, fs = gs ++ st_ty D :: hs ->
    forall X c, ASub nil X D c ->
    exists c'', ASub (gs ++ st_ty X :: hs) Y styp_nat c''.
Proof.
  intros D TD fs Y c' T H.
  induction H as [ | l fs A c H IH | fs A l B c H IH | fs A
                 | fs A B1 B2 c1 c2 H1 IH1 H2 IH2 | fs A B1 B2 c H IH
                 | fs A1 A2 c H IH | fs A1 A2 c H IH
                 | A fs A1 A2 c1 c2 H1 IH1 H2 IH2 ];
    intro HT; try discriminate HT; intros gs hs Hfs X cx HX.
  - destruct gs; discriminate Hfs.
  - destruct gs as [|g gs']; simpl in Hfs; [discriminate|].
    injection Hfs as E1 E2. subst g.
    destruct (IH eq_refl gs' hs E2 X cx HX) as [d Dd].
    eexists. simpl. apply A_rcdNat. exact Dd.
  - destruct (IH eq_refl gs hs Hfs X cx HX) as [d Dd].
    eexists. apply A_andN1. exact Dd.
  - destruct (IH eq_refl gs hs Hfs X cx HX) as [d Dd].
    eexists. apply A_andN2. exact Dd.
  - destruct gs as [|g gs']; simpl in Hfs; injection Hfs as E1 E2.
    + subst. destruct (TD X A1 cx c1 HX H1) as [d Dd].
      eexists. simpl. eapply A_arrNat; eassumption.
    + subst g. destruct (IH2 eq_refl gs' hs E2 X cx HX) as [d Dd].
      eexists. simpl. eapply A_arrNat; eassumption.
Qed.

Lemma nat_trans : forall m0, (forall B', size B' < m0 -> Tr B') ->
    forall fs B T c2, ASub fs B T c2 -> T = styp_nat -> size B <= m0 ->
    forall gs Y c1, ASub gs Y B c1 ->
    exists c, ASub (gs ++ fs) Y styp_nat c.
Proof.
  intros m0 Hm fs B T c2 H.
  induction H as [ | l fs A c H IH | fs A l B c H IH | fs A
                 | fs A B1 B2 c1 c2 H1 IH1 H2 IH2 | fs A B1 B2 c H IH
                 | fs A1 A2 c H IH | fs A1 A2 c H IH
                 | A fs A1 A2 c1 c2 H1 IH1 H2 IH2 ];
    intro HT; try discriminate HT; intros Hsz gs Y cy HY.
  - rewrite app_nil_r. eexists. exact HY.
  - apply inv_rcd in HY. simpl in Hsz.
    destruct (IH eq_refl ltac:(lia) _ _ _ HY) as [d Dd].
    rewrite <- app_assoc in Dd. eexists. exact Dd.
  - apply inv_and in HY as (d1 & d2 & HY1 & HY2). simpl in Hsz.
    destruct (IH eq_refl ltac:(lia) _ _ _ HY1) as [d Dd].
    eexists. exact Dd.
  - apply inv_and in HY as (d1 & d2 & HY1 & HY2). simpl in Hsz.
    destruct (IH eq_refl ltac:(lia) _ _ _ HY2) as [d Dd].
    eexists. exact Dd.
  - apply inv_arr in HY. simpl in Hsz.
    destruct (IH2 eq_refl ltac:(lia) _ _ _ HY) as [d Dd].
    assert (TA1 : Tr A1) by (apply Hm; lia).
    assert (Dd' : ASub (gs ++ st_ty A1 :: fs) Y styp_nat d)
      by (rewrite <- app_assoc in Dd; exact Dd).
    destruct (contra A1 TA1 _ _ _ _ Dd' eq_refl gs fs eq_refl A c1 H1) as [e De].
    eexists. exact De.
Qed.

Lemma trans_gen : forall B,
    (forall fs c2, ASub fs B styp_nat c2 -> forall Y c1, ASub nil Y B c1 ->
                   exists c, ASub fs Y styp_nat c) ->
    forall C fs Y c1 c2, ASub nil Y B c1 -> ASub fs B C c2 ->
    exists c, ASub fs Y C c.
Proof.
  intros B HN C.
  induction C; intros fs Y c1 c2 H1 H2.
  - eexists. apply A_top.
  - eapply HN; eassumption.
  - apply inv_and in H2 as (d1 & d2 & D1 & D2).
    destruct (IHC1 _ _ _ _ H1 D1) as [e1 E1].
    destruct (IHC2 _ _ _ _ H1 D2) as [e2 E2].
    eexists. apply A_and; eassumption.
  - apply inv_arr in H2.
    destruct (IHC2 _ _ _ _ H1 H2) as [e E].
    eexists. apply A_arr. exact E.
  - apply inv_rcd in H2.
    destruct (IHC _ _ _ _ H1 H2) as [e E].
    eexists. apply A_rcd. exact E.
Qed.

Lemma trans_all : forall m B, size B < m -> Tr B.
Proof.
  induction m; intros B Hsz.
  - lia.
  - intros Y C c1 c2 H1 H2.
    eapply trans_gen; [ | exact H1 | exact H2].
    intros fs c Hc Y' c1' HY'.
    destruct (nat_trans (size B) (fun B' H' => IHm B' ltac:(lia))
                fs B styp_nat c Hc eq_refl (le_n _) nil Y' c1' HY') as [d D].
    eexists. exact D.
Qed.

Lemma trans_lem : forall A B C c1 c2,
    ASub nil A B c1 -> ASub nil B C c2 -> exists c, ASub nil A C c.
Proof.
  intros. eapply (trans_all (S (size B)) B); [lia | exact H | exact H0].
Qed.

Theorem sub2ASub : forall A B c,
    sub A B c -> exists c', ASub nil A B c'.
Proof.
  intros A B c H.
  induction H as [ A | A1 A3 c1 c2 A2 H1 IH1 H2 IH2 | A | | l
                 | A1 A2 B1 B2 c1 c2 H1 IH1 H2 IH2
                 | A1 A2 A3 c1 c2 H1 IH1 H2 IH2 | A1 A2 | A1 A2
                 | A1 A2 A3 | l A B c H IH | l A B ].
  - apply refl_lem.
  - destruct IH1 as [d1 D1], IH2 as [d2 D2].
    eapply trans_lem; eassumption.
  - eexists. apply A_top.
  - eexists. apply A_arr. simpl. apply A_top.
  - eexists. apply A_rcd. simpl. apply A_top.
  - destruct IH1 as [d1 D1], IH2 as [d2 D2].
    eapply arr_lem; eassumption.
  - destruct IH1 as [d1 D1], IH2 as [d2 D2].
    eexists. apply A_and; eassumption.
  - destruct (refl_lem A1) as [c H].
    eapply wk_l. exact H.
  - destruct (refl_lem A2) as [c H].
    eapply wk_r. exact H.
  - destruct (refl_lem A2) as [c2 H2], (refl_lem A3) as [c3 H3], (refl_lem A1) as [c1 H1].
    destruct (pre_arr A1 A1 A2 A2 nil c2 c1 H1 H2) as [d D].
    destruct (wk_l _ (styp_arrow A1 A3) _ _ _ D) as [e E].
    destruct (pre_arr A1 A1 A3 A3 nil c3 c1 H1 H3) as [d' D'].
    destruct (wk_r (styp_arrow A1 A2) _ _ _ _ D') as [e' E'].
    eexists. apply A_arr. simpl. apply A_and; eassumption.
  - destruct IH as [d D]. eapply rcd_lem. exact D.
  - destruct (refl_lem A) as [c1 H1], (refl_lem B) as [c2 H2].
    destruct (pre_rcd l A A nil c1 H1) as [d D].
    destruct (wk_l _ (styp_rcd l B) _ _ _ D) as [e E].
    destruct (pre_rcd l B B nil c2 H2) as [d' D'].
    destruct (wk_r (styp_rcd l A) _ _ _ _ D') as [e' E'].
    eexists. apply A_rcd. simpl. apply A_and; eassumption.
Qed.
