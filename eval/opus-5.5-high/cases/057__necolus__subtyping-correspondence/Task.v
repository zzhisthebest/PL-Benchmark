Require Import Metalib.Metatheory.

Require Import syntax_ott.

Require Import List.

Import ListNotations.

Definition applyfs (fs : ls) (A : styp) :=
  fold_right (fun el acc =>
                match el with
                | st_ty A => styp_arrow A acc
                | st_la l => styp_rcd l acc
                end) A fs.
Lemma applyfs_app : forall fs x B,
    applyfs (fs ++ [x]) B = applyfs fs (applyfs [x] B).
Proof. intros. unfold applyfs. rewrite fold_right_app. reflexivity. Qed.

Lemma calTop_sub : forall fs, sub styp_top (applyfs fs styp_top) (calTop fs).
Proof.
  induction fs as [|[A|l] fs IH]; simpl.
  - apply S_top.
  - eapply S_trans.
    + apply S_arr. apply S_refl. apply IH.
    + eapply S_trans.
      * apply S_arr; apply S_top.
      * eapply S_trans. apply S_topArr. apply S_top.
  - eapply S_trans. apply S_rcd. apply IH. apply S_topRcd.
Qed.

Lemma calAnd_sub : forall fs B1 B2,
    sub (styp_and (applyfs fs B1) (applyfs fs B2))
        (applyfs fs (styp_and B1 B2)) (calAnd fs).
Proof.
  induction fs as [|[A|l] fs IH]; intros; simpl.
  - apply S_refl.
  - eapply S_trans. apply S_arr. apply S_refl. apply IH. apply S_distArr.
  - eapply S_trans. apply S_rcd. apply IH. apply S_distRcd.
Qed.

Theorem ASub2sub : forall fs A B c,
    ASub fs A B c -> sub A (applyfs fs B) c.
Proof.
  induction 1.
  - apply S_refl.
  - apply S_rcd. exact IHASub.
  - rewrite applyfs_app in IHASub. exact IHASub.
  - eapply S_trans. apply calTop_sub. apply S_top.
  - eapply S_trans. apply calAnd_sub. apply S_and; assumption.
  - rewrite applyfs_app in IHASub. exact IHASub.
  - eapply S_trans. exact IHASub. apply S_andl.
  - eapply S_trans. exact IHASub. apply S_andr.
  - apply S_arr; assumption.
Qed.

Definition AS fs A B := exists c, ASub fs A B c.

Lemma inv_and : forall fs A B1 B2 c,
    ASub fs A (styp_and B1 B2) c -> AS fs A B1 /\ AS fs A B2.
Proof. intros. inversion H; subst. split; eexists; eassumption. Qed.

Lemma inv_arr : forall fs A B1 B2 c,
    ASub fs A (styp_arrow B1 B2) c -> AS (fs ++ [st_ty B1]) A B2.
Proof. intros. inversion H; subst. eexists; eassumption. Qed.

Lemma inv_rcd : forall fs A l B c,
    ASub fs A (styp_rcd l B) c -> AS (fs ++ [st_la l]) A B.
Proof. intros. inversion H; subst. eexists; eassumption. Qed.

Lemma W : forall L A N c, ASub L A N c -> N = styp_nat ->
  forall gs fs Bx C, L = gs ++ st_ty Bx :: fs ->
  (forall A', AS nil Bx A' -> AS nil C A') ->
  AS (gs ++ st_ty C :: fs) A styp_nat.
Proof.
  induction 1; intros HN gs fsx Bx Cx HL Ht; try discriminate.
  - destruct gs; discriminate.
  - destruct gs as [|x gs]; simpl in HL; inversion HL; subst.
    destruct (IHASub eq_refl gs fsx Bx Cx eq_refl Ht) as [c' H'].
    eexists. simpl. apply A_rcdNat. exact H'.
  - destruct (IHASub eq_refl gs fsx Bx Cx HL Ht) as [c' H'].
    eexists. apply A_andN1. exact H'.
  - destruct (IHASub eq_refl gs fsx Bx Cx HL Ht) as [c' H'].
    eexists. apply A_andN2. exact H'.
  - destruct gs as [|x gs]; simpl in HL; inversion HL; subst.
    + destruct (Ht A1) as [c1' H1']; [eexists; eassumption|].
      eexists. simpl. apply A_arrNat; eassumption.
    + destruct (IHASub2 eq_refl gs fsx Bx Cx eq_refl Ht) as [c' H'].
      eexists. simpl. apply A_arrNat; eassumption.
Qed.

Definition P (B : styp) := forall gs A fs,
    AS gs A B -> AS fs B styp_nat -> AS (gs ++ fs) A styp_nat.

Lemma trans_of_P : forall B, P B -> forall C gs fs A,
    AS gs A B -> AS fs B C -> AS (gs ++ fs) A C.
Proof.
  intros B HP C. induction C; intros gs fs A H1 [c H2].
  - eexists. apply A_top.
  - apply HP; [assumption | eexists; eassumption].
  - destruct (inv_and _ _ _ _ _ H2) as [Ha Hb].
    destruct (IHC1 _ _ _ H1 Ha) as [c1 ?].
    destruct (IHC2 _ _ _ H1 Hb) as [c2 ?].
    eexists. apply A_and; eassumption.
  - apply inv_arr in H2. destruct (IHC2 _ _ _ H1 H2) as [c' H'].
    eexists. apply A_arr. rewrite <- app_assoc. exact H'.
  - apply inv_rcd in H2. destruct (IHC _ _ _ H1 H2) as [c' H'].
    eexists. apply A_rcd. rewrite <- app_assoc. exact H'.
Qed.

Lemma P_all : forall B, P B.
Proof.
  induction B; unfold P; intros gs A fs [c1 H1] [c H2]; inversion H2; subst.
  - rewrite app_nil_r. eexists; eassumption.
  - apply inv_and in H1 as [Ha _]. apply IHB1; [exact Ha | eexists; eassumption].
  - apply inv_and in H1 as [_ Hb]. apply IHB2; [exact Hb | eexists; eassumption].
  - apply inv_arr in H1.
    match goal with
    | H : ASub ?fs0 B2 styp_nat ?c2 |- _ =>
      destruct (IHB2 _ _ _ H1 (ex_intro _ _ H)) as [c' H']
    end.
    rewrite <- app_assoc in H'. simpl in H'.
    eapply W; [exact H' | reflexivity | reflexivity |].
    intros A' HA'.
    apply (trans_of_P B1 IHB1 A' nil nil A0); [eexists; eassumption | exact HA'].
  - apply inv_rcd in H1.
    match goal with
    | H : ASub ?fs0 B styp_nat ?c2 |- _ =>
      destruct (IHB _ _ _ H1 (ex_intro _ _ H)) as [c' H']
    end.
    rewrite <- app_assoc in H'. eexists; exact H'.
Qed.

Lemma lift : forall (g : ls -> ls) A A',
    (forall fs c, ASub fs A styp_nat c -> AS (g fs) A' styp_nat) ->
    (forall fs x, g (fs ++ [x]) = g fs ++ [x]) ->
    forall B fs, AS fs A B -> AS (g fs) A' B.
Proof.
  intros g A A' Hn Hg B. induction B; intros fs [c H].
  - eexists. apply A_top.
  - eapply Hn; eassumption.
  - destruct (inv_and _ _ _ _ _ H) as [Ha Hb].
    destruct (IHB1 _ Ha) as [c1 ?]. destruct (IHB2 _ Hb) as [c2 ?].
    eexists. apply A_and; eassumption.
  - apply inv_arr in H. destruct (IHB2 _ H) as [c' H'].
    rewrite Hg in H'. eexists. apply A_arr. exact H'.
  - apply inv_rcd in H. destruct (IHB _ H) as [c' H'].
    rewrite Hg in H'. eexists. apply A_rcd. exact H'.
Qed.

Lemma andl_lem : forall fs A1 A2 B, AS fs A1 B -> AS fs (styp_and A1 A2) B.
Proof.
  intros fs A1 A2 B H.
  apply (lift (fun fs => fs) A1); auto.
  intros. eexists. apply A_andN1. eassumption.
Qed.

Lemma andr_lem : forall fs A1 A2 B, AS fs A2 B -> AS fs (styp_and A1 A2) B.
Proof.
  intros fs A1 A2 B H.
  apply (lift (fun fs => fs) A2); auto.
  intros. eexists. apply A_andN2. eassumption.
Qed.

Lemma arr_lem : forall D A1 A2 fs B,
    AS nil D A1 -> AS fs A2 B -> AS (st_ty D :: fs) (styp_arrow A1 A2) B.
Proof.
  intros D A1 A2 fs B [c1 H1] H.
  apply (lift (cons (st_ty D)) A2); auto.
  intros. eexists. apply A_arrNat; eassumption.
Qed.

Lemma rcd_lem : forall l A fs B,
    AS fs A B -> AS (st_la l :: fs) (styp_rcd l A) B.
Proof.
  intros l A fs B H.
  apply (lift (cons (st_la l)) A); auto.
  intros. eexists. apply A_rcdNat; eassumption.
Qed.

Lemma ASrefl : forall A, AS nil A A.
Proof.
  induction A.
  - eexists. apply A_top.
  - eexists. apply A_nat.
  - destruct (andl_lem _ _ A2 _ IHA1) as [c1 ?].
    destruct (andr_lem _ A1 _ _ IHA2) as [c2 ?].
    eexists. apply A_and; eassumption.
  - destruct (arr_lem _ _ _ _ _ IHA1 IHA2) as [c ?].
    eexists. apply A_arr. simpl. eassumption.
  - destruct (rcd_lem l _ _ _ IHA) as [c ?].
    eexists. apply A_rcd. simpl. eassumption.
Qed.

Theorem sub2ASub : forall A B c,
    sub A B c -> exists c', ASub nil A B c'.
Proof.
  induction 1.
  - apply ASrefl.
  - apply (trans_of_P A2 (P_all A2) A3 nil nil A1); assumption.
  - eexists. apply A_top.
  - eexists. apply A_arr. apply A_top.
  - eexists. apply A_rcd. apply A_top.
  - destruct (arr_lem _ _ _ _ _ IHsub1 IHsub2) as [c ?].
    eexists. apply A_arr. simpl. eassumption.
  - destruct IHsub1 as [c1' ?]. destruct IHsub2 as [c2' ?].
    eexists. apply A_and; eassumption.
  - apply andl_lem. apply ASrefl.
  - apply andr_lem. apply ASrefl.
  - destruct (andl_lem _ _ (styp_arrow A1 A3) _
                (arr_lem A1 _ _ _ _ (ASrefl A1) (ASrefl A2))) as [c1 ?].
    destruct (andr_lem _ (styp_arrow A1 A2) _ _
                (arr_lem A1 _ _ _ _ (ASrefl A1) (ASrefl A3))) as [c2 ?].
    eexists. apply A_arr. simpl. apply A_and; eassumption.
  - destruct (rcd_lem l _ _ _ IHsub) as [c' ?].
    eexists. apply A_rcd. simpl. eassumption.
  - destruct (andl_lem _ _ (styp_rcd l B) _ (rcd_lem l _ _ _ (ASrefl A))) as [c1 ?].
    destruct (andr_lem _ (styp_rcd l A) _ _ (rcd_lem l _ _ _ (ASrefl B))) as [c2 ?].
    eexists. apply A_rcd. simpl. apply A_and; eassumption.
Qed.
