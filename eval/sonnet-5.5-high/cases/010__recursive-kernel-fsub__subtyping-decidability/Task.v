Require Import Rules.

Set Implicit Arguments.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Export Coq.micromega.Lia.

Unset Implicit Arguments.

(* ---------- part 1 ---------- *)

Ltac ind_typ T :=
  induction T as [ | | m | X | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T IH | l T IH | | j T1 IH1 T2 IH2].

Fixpoint fv_tt (T : typ) : atoms :=
  match T with
  | typ_nat => {}
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{X}}
  | typ_arrow a b => fv_tt a \u fv_tt b
  | typ_all a b => fv_tt a \u fv_tt b
  | typ_mu a => fv_tt a
  | typ_label _ a => fv_tt a
  | typ_rcd_nil => {}
  | typ_rcd_cons _ a b => fv_tt a \u fv_tt b
  end.

Fixpoint lab_tt (T : typ) : atoms :=
  match T with
  | typ_nat => {}
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => {}
  | typ_arrow a b => lab_tt a \u lab_tt b
  | typ_all a b => lab_tt a \u lab_tt b
  | typ_mu a => lab_tt a
  | typ_label l a => {{l}} \u lab_tt a
  | typ_rcd_nil => {}
  | typ_rcd_cons _ a b => lab_tt a \u lab_tt b
  end.

Definition fvl (T : typ) : atoms := fv_tt T \u lab_tt T.

Definition rna (Z Y X : atom) : atom := if X == Z then Y else X.

Fixpoint rn (Z Y : atom) (T : typ) : typ :=
  match T with
  | typ_nat => typ_nat
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => typ_fvar (rna Z Y X)
  | typ_arrow a b => typ_arrow (rn Z Y a) (rn Z Y b)
  | typ_all a b => typ_all (rn Z Y a) (rn Z Y b)
  | typ_mu a => typ_mu (rn Z Y a)
  | typ_label l a => typ_label (rna Z Y l) (rn Z Y a)
  | typ_rcd_nil => typ_rcd_nil
  | typ_rcd_cons i a b => typ_rcd_cons i (rn Z Y a) (rn Z Y b)
  end.

Lemma rn_open_rec : forall Z Y T K U,
  rn Z Y (open_tt_rec K U T) = open_tt_rec K (rn Z Y U) (rn Z Y T).
Proof.
  induction T; intros; simpl; auto.
  - destruct (K === n); simpl; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
  - rewrite IHT; auto.
  - rewrite IHT1, IHT2; auto.
Qed.

Lemma rn_fresh : forall Z Y T, Z `notin` fvl T -> rn Z Y T = T.
Proof.
  unfold fvl. ind_typ T; intros; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold rna. destruct (X == Z); [subst; fsetdec | reflexivity].
  - rewrite IH1 by fsetdec. rewrite IH2 by fsetdec. reflexivity.
  - rewrite IH1 by fsetdec. rewrite IH2 by fsetdec. reflexivity.
  - rewrite IH by fsetdec. reflexivity.
  - unfold rna. destruct (l == Z); [subst; fsetdec | ]. rewrite IH by fsetdec. reflexivity.
  - reflexivity.
  - rewrite IH1 by fsetdec. rewrite IH2 by fsetdec. reflexivity.
Qed.

Lemma open_rn_intro : forall (Z Y : atom) T,
  Z `notin` fvl T -> open_tt T Y = rn Z Y (open_tt T Z).
Proof.
  intros. unfold open_tt. rewrite rn_open_rec. rewrite (rn_fresh Z Y T H).
  simpl. unfold rna. destruct (Z == Z); [auto | congruence].
Qed.

Lemma fv_open_upper : forall T K U,
  fv_tt (open_tt_rec K U T) [<=] fv_tt U \u fv_tt T.
Proof.
  induction T as [ | | n | X | T1 IHT1 T2 IHT2 | T1 IHT1 T2 IHT2 | T IHT | l T IHT | | i T1 IHT1 T2 IHT2]; intros; simpl; try fsetdec.
  - destruct (K === n); simpl; fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 (S K) U); fsetdec.
  - specialize (IHT (S K) U); fsetdec.
  - specialize (IHT K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
Qed.

Lemma fv_open_lower : forall T K U,
  fv_tt T [<=] fv_tt (open_tt_rec K U T).
Proof.
  induction T as [ | | n | X | T1 IHT1 T2 IHT2 | T1 IHT1 T2 IHT2 | T IHT | l T IHT | | i T1 IHT1 T2 IHT2]; intros; simpl; try fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 (S K) U); fsetdec.
  - specialize (IHT (S K) U); fsetdec.
  - specialize (IHT K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
Qed.

Lemma lab_open_upper : forall T K U,
  lab_tt (open_tt_rec K U T) [<=] lab_tt U \u lab_tt T.
Proof.
  induction T as [ | | n | X | T1 IHT1 T2 IHT2 | T1 IHT1 T2 IHT2 | T IHT | l T IHT | | i T1 IHT1 T2 IHT2]; intros; simpl; try fsetdec.
  - destruct (K === n); simpl; fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 (S K) U); fsetdec.
  - specialize (IHT (S K) U); fsetdec.
  - specialize (IHT K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
Qed.

Lemma lab_open_lower : forall T K U,
  lab_tt T [<=] lab_tt (open_tt_rec K U T).
Proof.
  induction T as [ | | n | X | T1 IHT1 T2 IHT2 | T1 IHT1 T2 IHT2 | T IHT | l T IHT | | i T1 IHT1 T2 IHT2]; intros; simpl; try fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 (S K) U); fsetdec.
  - specialize (IHT (S K) U); fsetdec.
  - specialize (IHT K U); fsetdec.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
Qed.

Lemma collectLabel_rn : forall Z Y T, collectLabel (rn Z Y T) = collectLabel T.
Proof.
  induction T; simpl; auto.
  rewrite IHT2; auto.
Qed.

Lemma rt_rn : forall Z Y T, rt_type (rn Z Y T) <-> rt_type T.
Proof.
  intros; destruct T; simpl; split; intro H; try (inversion H; fail); constructor.
Qed.

Lemma Tlookup_rn : forall Z Y i T t,
  Tlookup i (rn Z Y T) = Some t -> exists t0, Tlookup i T = Some t0 /\ t = rn Z Y t0.
Proof.
  intros Z Y i T. induction T as [ | | n | X | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T IH | l T IH | | j T1 IH1 T2 IH2]; simpl; intros t H; try discriminate.
  destruct (j == i).
  - inversion H; subst. eexists; split; eauto.
  - eauto.
Qed.

Lemma Tlookup_rn' : forall Z Y i T t,
  Tlookup i T = Some t -> Tlookup i (rn Z Y T) = Some (rn Z Y t).
Proof.
  intros Z Y i T. induction T as [ | | n | X | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T IH | l T IH | | j T1 IH1 T2 IH2]; simpl; intros t H; try discriminate.
  destruct (j == i); auto. inversion H; auto.
Qed.

(* ---------- part 2 ---------- *)

Definition nonrec (U : typ) : Prop :=
  match U with typ_rcd_nil => False | typ_rcd_cons _ _ _ => False | _ => True end.

Lemma cl_nonrec : forall U, nonrec U -> collectLabel U = {}.
Proof. destruct U; simpl; intros; auto; contradiction. Qed.

Lemma rt_open : forall T K U, nonrec U -> (rt_type (open_tt_rec K U T) <-> rt_type T).
Proof.
  destruct T; simpl; intros K U HU; try (destruct (K === n)); split; intro H;
    try (inversion H; fail); try constructor;
    try (destruct U; simpl in *; try contradiction; inversion H; fail).
Qed.

Lemma cl_open : forall T K U, nonrec U ->
  collectLabel (open_tt_rec K U T) = collectLabel T.
Proof.
  induction T as [ | | n | X | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T IH | l T IH | | j T1 IH1 T2 IH2]; simpl; intros K U HU; auto.
  - destruct (K === n); simpl; auto. apply cl_nonrec; auto.
  - rewrite IH2; auto.
Qed.

Fixpoint tvars (E : env) : atoms :=
  match E with
  | nil => {}
  | (X, bind_sub _) :: E' => {{X}} \u tvars E'
  | (X, bind_typ _) :: E' => tvars E'
  end.

Lemma tvars_iff : forall E X, X `in` tvars E <-> exists U, binds X (bind_sub U) E.
Proof.
  induction E as [ | [Y b] E IH]; intros X; simpl.
  - split; intro H; [fsetdec | destruct H as [U H]; inversion H].
  - destruct b.
    + split; intro H.
      * destruct (X == Y).
        -- subst. exists t. unfold binds. simpl. auto.
        -- assert (X `in` tvars E) by fsetdec. apply IH in H0. destruct H0 as [U HU].
           exists U. unfold binds in *. simpl. auto.
      * destruct H as [U H]. unfold binds in H. simpl in H. destruct H as [H | H].
        -- inversion H; subst. fsetdec.
        -- assert (X `in` tvars E) by (apply IH; exists U; auto). fsetdec.
    + split; intro H.
      * apply IH in H. destruct H as [U HU]. exists U. unfold binds in *. simpl. auto.
      * destruct H as [U H]. unfold binds in H. simpl in H. destruct H as [H | H].
        -- inversion H.
        -- apply IH. exists U; auto.
Qed.

Fixpoint Wd (S : atoms) (n : nat) (T : typ) : Prop :=
  match T with
  | typ_nat => True
  | typ_top => True
  | typ_bvar i => i < n
  | typ_fvar X => X `in` S
  | typ_arrow a b => Wd S n a /\ Wd S n b
  | typ_all a b => Wd S n a /\ Wd S (Datatypes.S n) b
  | typ_mu a => Wd S (Datatypes.S n) a
  | typ_label _ a => Wd S n a
  | typ_rcd_nil => True
  | typ_rcd_cons i a b => Wd S n a /\ Wd S n b /\ rt_type b /\ i `notin` collectLabel b
  end.

Lemma Wd_mono : forall T S S' n, S [<=] S' -> Wd S n T -> Wd S' n T.
Proof.
  ind_typ T; simpl; intros S S' n Hs H.
  - exact I.
  - exact I.
  - exact H.
  - fsetdec.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
  - eauto.
  - exact I.
  - destruct H as [? [? [? ?]]]. repeat split; eauto.
Qed.

Lemma Wd_n : forall T S n n', n <= n' -> Wd S n T -> Wd S n' T.
Proof.
  ind_typ T; simpl; intros S n n' Hs H.
  - exact I.
  - exact I.
  - lia.
  - exact H.
  - destruct H; split; eauto.
  - destruct H; split; eauto with arith.
  - eauto with arith.
  - eauto.
  - exact I.
  - destruct H as [? [? [? ?]]]. repeat split; eauto.
Qed.

Lemma Wd_open : forall T S K U, nonrec U -> Wd S 0 U ->
  Wd S (Datatypes.S K) T -> Wd S K (open_tt_rec K U T).
Proof.
  ind_typ T; simpl; intros S K U HU HW H.
  - exact I.
  - exact I.
  - destruct (K === m); simpl.
    + eapply Wd_n with (n := 0); [lia | exact HW].
    + lia.
  - exact H.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
  - eauto.
  - exact I.
  - destruct H as [? [? [? ?]]]. repeat split; eauto.
    + apply rt_open; auto.
    + rewrite cl_open; auto.
Qed.

Lemma Wd_unopen : forall T S K W, W `notin` fv_tt T ->
  Wd (add W S) K (open_tt_rec K (typ_fvar W) T) -> Wd S (Datatypes.S K) T.
Proof.
  ind_typ T; simpl; intros S K W Hf H.
  - exact I.
  - exact I.
  - destruct (K === m); simpl in H; [subst; lia | lia].
  - assert (X <> W) by fsetdec. fsetdec.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
  - eauto.
  - exact I.
  - destruct H as [? [? [? ?]]]. repeat split; eauto.
    + apply rt_open in H1; auto; exact I.
    + rewrite cl_open in H2; auto; exact I.
Qed.

(* ---------- part 3 ---------- *)

Definition ext (w : nat) (rho : nat -> nat) : nat -> nat :=
  fun n => match n with 0 => w | Datatypes.S m => rho m end.

Definition rho0 : nat -> nat := fun _ => 0.

Definition upd (K v : nat) (rho : nat -> nat) : nat -> nat :=
  fun n => if K === n then v else rho n.

Fixpoint wt (phi : atom -> nat) (rho : nat -> nat) (T : typ) : nat :=
  match T with
  | typ_nat => 1
  | typ_top => 1
  | typ_bvar i => rho i
  | typ_fvar X => phi X
  | typ_arrow a b => S (wt phi rho a + wt phi rho b)
  | typ_all a b => S (wt phi rho a + wt phi (ext (S (wt phi rho a)) rho) b)
  | typ_mu a => S (wt phi (ext (S (wt phi (ext 2 rho) a)) rho) a)
  | typ_label _ a => S (wt phi rho a)
  | typ_rcd_nil => 1
  | typ_rcd_cons _ a b => S (wt phi rho a + wt phi rho b)
  end.

Fixpoint lcat (n : nat) (T : typ) : Prop :=
  match T with
  | typ_bvar i => i < n
  | typ_arrow a b => lcat n a /\ lcat n b
  | typ_all a b => lcat n a /\ lcat (Datatypes.S n) b
  | typ_mu a => lcat (Datatypes.S n) a
  | typ_label _ a => lcat n a
  | typ_rcd_cons _ a b => lcat n a /\ lcat n b
  | _ => True
  end.

Lemma Wd_lcat : forall T S n, Wd S n T -> lcat n T.
Proof.
  ind_typ T; simpl; intros S n H.
  - exact I.
  - exact I.
  - exact H.
  - exact I.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
  - eauto.
  - exact I.
  - destruct H as [? [? [? ?]]]. split; eauto.
Qed.

Lemma lcat_open : forall T K X, lcat (Datatypes.S K) T -> lcat K (open_tt_rec K (typ_fvar X) T).
Proof.
  ind_typ T; simpl; intros K W H.
  - exact I.
  - exact I.
  - destruct (K === m); simpl; lia.
  - exact I.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
  - eauto.
  - exact I.
  - destruct H; split; eauto.
Qed.

Lemma ext_cong : forall w rho rho', (forall i, rho i = rho' i) -> forall i, ext w rho i = ext w rho' i.
Proof. intros. destruct i; simpl; auto. Qed.

Lemma wt_rho_eq : forall T phi rho rho', (forall i, rho i = rho' i) -> wt phi rho T = wt phi rho' T.
Proof.
  ind_typ T; simpl; intros phi rho rho' H.
  - reflexivity.
  - reflexivity.
  - apply H.
  - reflexivity.
  - rewrite (IH1 phi rho rho' H), (IH2 phi rho rho' H); auto.
  - rewrite (IH1 phi rho rho' H).
    rewrite (IH2 phi (ext (S (wt phi rho' T1)) rho) (ext (S (wt phi rho' T1)) rho')); auto.
    apply ext_cong; auto.
  - rewrite (IH phi (ext 2 rho) (ext 2 rho')) by (apply ext_cong; auto).
    rewrite (IH phi (ext (S (wt phi (ext 2 rho') T)) rho) (ext (S (wt phi (ext 2 rho') T)) rho')); auto.
    apply ext_cong; auto.
  - rewrite (IH phi rho rho' H); auto.
  - reflexivity.
  - rewrite (IH1 phi rho rho' H), (IH2 phi rho rho' H); auto.
Qed.

Lemma wt_lcat : forall T n phi rho rho', lcat n T -> (forall i, i < n -> rho i = rho' i) ->
  wt phi rho T = wt phi rho' T.
Proof.
  ind_typ T; simpl; intros n phi rho rho' Hl H.
  - reflexivity.
  - reflexivity.
  - apply H; auto.
  - reflexivity.
  - destruct Hl as [Hl1 Hl2].
    rewrite (IH1 n phi rho rho' Hl1 H), (IH2 n phi rho rho' Hl2 H); auto.
  - destruct Hl as [Hl1 Hl2].
    rewrite (IH1 n phi rho rho' Hl1 H).
    erewrite (IH2 (Datatypes.S n) phi (ext (S (wt phi rho' T1)) rho) (ext (S (wt phi rho' T1)) rho')); auto.
    intros i Hi. destruct i; simpl; auto. apply H. lia.
  - rewrite (IH (Datatypes.S n) phi (ext 2 rho) (ext 2 rho')); auto.
    + erewrite (IH (Datatypes.S n) phi (ext (S (wt phi (ext 2 rho') T)) rho) (ext (S (wt phi (ext 2 rho') T)) rho')); auto.
      intros i Hi. destruct i; simpl; auto. apply H. lia.
    + intros i Hi. destruct i; simpl; auto. apply H. lia.
  - rewrite (IH n phi rho rho'); auto.
  - reflexivity.
  - destruct Hl. rewrite (IH1 n phi rho rho'), (IH2 n phi rho rho'); auto.
Qed.

Lemma wt_fv : forall T phi phi' rho, (forall X, X `in` fv_tt T -> phi X = phi' X) ->
  wt phi rho T = wt phi' rho T.
Proof.
  ind_typ T; simpl; intros phi phi' rho H.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply H. fsetdec.
  - rewrite (IH1 phi phi' rho), (IH2 phi phi' rho); auto; intros; apply H; fsetdec.
  - rewrite (IH1 phi phi' rho) by (intros; apply H; fsetdec).
    rewrite (IH2 phi phi' (ext (S (wt phi' rho T1)) rho)); auto; intros; apply H; fsetdec.
  - rewrite (IH phi phi' (ext 2 rho)) by auto.
    rewrite (IH phi phi' (ext (S (wt phi' (ext 2 rho) T)) rho)); auto.
  - rewrite (IH phi phi' rho); auto.
  - reflexivity.
  - rewrite (IH1 phi phi' rho), (IH2 phi phi' rho); auto; intros; apply H; fsetdec.
Qed.

Lemma wt_mono : forall T phi phi' rho rho', (forall X, phi X <= phi' X) -> (forall i, rho i <= rho' i) ->
  wt phi rho T <= wt phi' rho' T.
Proof.
  ind_typ T; simpl; intros phi phi' rho rho' Hp Hr.
  - lia.
  - lia.
  - apply Hr.
  - apply Hp.
  - specialize (IH1 phi phi' rho rho' Hp Hr); specialize (IH2 phi phi' rho rho' Hp Hr); lia.
  - pose proof (IH1 phi phi' rho rho' Hp Hr) as H1.
    assert (wt phi (ext (S (wt phi rho T1)) rho) T2 <= wt phi' (ext (S (wt phi' rho' T1)) rho') T2) as H3.
    { apply IH2; auto. intros i; destruct i; simpl; auto; lia. }
    lia.
  - assert (wt phi (ext 2 rho) T <= wt phi' (ext 2 rho') T) as H1.
    { apply IH; auto. intros i; destruct i; simpl; auto. }
    assert (wt phi (ext (S (wt phi (ext 2 rho) T)) rho) T <= wt phi' (ext (S (wt phi' (ext 2 rho') T)) rho') T) as H3.
    { apply IH; auto. intros i; destruct i; simpl; auto; lia. }
    lia.
  - specialize (IH phi phi' rho rho' Hp Hr); lia.
  - lia.
  - specialize (IH1 phi phi' rho rho' Hp Hr); specialize (IH2 phi phi' rho rho' Hp Hr); lia.
Qed.

Lemma upd_ext : forall K v w rho i, upd (Datatypes.S K) v (ext w rho) i = ext w (upd K v rho) i.
Proof.
  intros. unfold upd. destruct i; simpl.
  - destruct (Datatypes.S K === 0); [lia | auto].
  - destruct (Datatypes.S K === Datatypes.S i); destruct (K === i); simpl; auto; lia.
Qed.

Lemma wt_open_rec : forall T K U phi rho, lcat 0 U ->
  wt phi rho (open_tt_rec K U T) = wt phi (upd K (wt phi rho U) rho) T.
Proof.
  ind_typ T; simpl; intros K U phi rho HU.
  - reflexivity.
  - reflexivity.
  - unfold upd. destruct (K === m); simpl; reflexivity.
  - reflexivity.
  - rewrite IH1, IH2; auto.
  - rewrite IH1 by auto.
    set (v := wt phi rho U).
    rewrite IH2 by auto.
    assert (wt phi (ext (S (wt phi (upd K v rho) T1)) rho) U = v) as Hv.
    { unfold v. apply wt_lcat with (n := 0); auto. intros; lia. }
    rewrite Hv.
    rewrite (wt_rho_eq T2 phi (upd (Datatypes.S K) v (ext (S (wt phi (upd K v rho) T1)) rho)) (ext (S (wt phi (upd K v rho) T1)) (upd K v rho))); auto.
    apply upd_ext.
  - set (v := wt phi rho U).
    assert (forall w, wt phi (ext w rho) U = v) as Hv.
    { intros w. unfold v. apply wt_lcat with (n := 0); auto. intros; lia. }
    assert (forall w, wt phi (ext w rho) (open_tt_rec (Datatypes.S K) U T) = wt phi (ext w (upd K v rho)) T) as H2.
    { intros w. rewrite IH by auto. rewrite Hv. apply wt_rho_eq. apply upd_ext. }
    rewrite (H2 2). rewrite H2. reflexivity.
  - rewrite IH; auto.
  - reflexivity.
  - rewrite IH1, IH2; auto.
Qed.

(* ---------- part 4 ---------- *)

Lemma rho_upd_ext : forall v i, upd 0 v rho0 i = ext v rho0 i.
Proof.
  intros. unfold upd, ext, rho0. destruct i.
  - destruct (0 === 0); [reflexivity | lia].
  - destruct (0 === Datatypes.S i); [lia | reflexivity].
Qed.

Lemma wt_open_fvar0 : forall phi T (X : atom),
  wt phi rho0 (open_tt T X) = wt phi (ext (phi X) rho0) T.
Proof.
  intros. unfold open_tt. rewrite wt_open_rec by exact I.
  simpl. apply wt_rho_eq. apply rho_upd_ext.
Qed.

Lemma wt_mu_unfold : forall phi A (X : atom), lcat 1 A -> phi X = 2 ->
  S (wt phi rho0 (open_tt A (typ_label X (open_tt A X)))) = wt phi rho0 (typ_mu A).
Proof.
  intros phi A X HA HX. unfold open_tt at 1. rewrite wt_open_rec.
  - simpl. rewrite wt_open_fvar0. rewrite HX.
    f_equal. apply wt_rho_eq. apply rho_upd_ext.
  - simpl. apply lcat_open. auto.
Qed.

Lemma wt_ge1 : forall T phi rho, (forall X, 1 <= phi X) -> (forall i, T = typ_bvar i -> False) ->
  1 <= wt phi rho T.
Proof.
  intros. destruct T; simpl; try lia.
  - exfalso. eapply H0; eauto.
  - apply H.
Qed.

Definition phi2 : atom -> nat := fun _ => 2.

Lemma wt_ge1_ext : forall A phi, (forall X, 1 <= phi X) -> lcat 1 A -> 1 <= wt phi (ext 2 rho0) A.
Proof.
  intros A phi Hp Hl.
  destruct A as [ | | n | X | a b | a b | a | l a | | i a b]; try (apply wt_ge1; [exact Hp | intros; discriminate]).
  simpl in *. unfold ext. destruct n; lia.
Qed.

(* ---------- part 5 ---------- *)

Lemma phi2_val : forall X, phi2 X = 2.
Proof. reflexivity. Qed.

Lemma tvars_cons_sub : forall X T E, tvars (X ~ bind_sub T ++ E) = {{X}} \u tvars E.
Proof. reflexivity. Qed.

Lemma WF_Wd : forall E T, WF E T -> Wd (tvars E) 0 T.
Proof.
  intros E T H.
  induction H as [E | E | U E X Hb | E A B HA IHA HB IHB | L E T1 T2 H1 IH1 H2 IH2 | L E A H1 IH1 H2 IH2 | E A X HA IHA | E | E i T1 T2 H1 IH1 H2 IH2 Hr Hn]; simpl.
  - exact I.
  - exact I.
  - apply tvars_iff. eauto.
  - split; auto.
  - split; auto.
    pick fresh X for (L \u fv_tt T2).
    specialize (IH2 X ltac:(auto)).
    refine (Wd_unopen _ _ 0 X _ _); auto.
    eapply Wd_mono; [ | exact IH2]. rewrite tvars_cons_sub. fsetdec.
  - pick fresh X for (L \u fv_tt A).
    specialize (IH1 X ltac:(auto)).
    refine (Wd_unopen _ _ 0 X _ _); auto.
    eapply Wd_mono; [ | exact IH1]. rewrite tvars_cons_sub. fsetdec.
  - exact IHA.
  - exact I.
  - repeat split; auto.
Qed.

Lemma Wd0_nobvar : forall S a i, Wd S 0 a -> a = typ_bvar i -> False.
Proof. intros. subst. simpl in H. lia. Qed.

Lemma Wd_WF : forall m E T, wt phi2 rho0 T < m -> Wd (tvars E) 0 T -> WF E T.
Proof.
  induction m as [ | m IHm]; intros E T Hm HW; [lia | ].
  destruct T as [ | | n | X | a b | a b | a | l a | | i a b]; simpl in HW; simpl in Hm.
  - apply WF_nat.
  - apply WF_top.
  - lia.
  - apply tvars_iff in HW. destruct HW as [U HU]. eapply WF_var; eauto.
  - destruct HW. apply WF_arrow; apply IHm; auto; lia.
  - destruct HW as [HW1 HW2].
    assert (1 <= wt phi2 rho0 a) as Ha1.
    { apply wt_ge1; [intros; unfold phi2; lia | intros i Hi; eapply Wd0_nobvar; eauto]. }
    apply (WF_all {}).
    + apply IHm; auto; lia.
    + intros X _. apply IHm.
      * rewrite wt_open_fvar0.
        assert (wt phi2 (ext (phi2 X) rho0) b <= wt phi2 (ext (S (wt phi2 rho0 a)) rho0) b) as Hle.
        { apply wt_mono; [intros; lia | ]. intros i; destruct i; cbn; try rewrite phi2_val; lia. }
        lia.
      * rewrite tvars_cons_sub. unfold open_tt. apply Wd_open; [exact I | simpl; fsetdec | ].
        eapply Wd_mono; [ | exact HW2]. fsetdec.
  - assert (lcat 1 a) as Hl by (eapply Wd_lcat; eauto).
    assert (1 <= wt phi2 (ext 2 rho0) a) as Ha1 by (apply wt_ge1_ext; [intros; unfold phi2; lia | auto]).
    assert (forall X : atom, WF (X ~ bind_sub typ_top ++ E) (open_tt a X)) as Hfirst.
    { intros X. apply IHm.
      * rewrite wt_open_fvar0.
        assert (wt phi2 (ext (phi2 X) rho0) a <= wt phi2 (ext (S (wt phi2 (ext 2 rho0) a)) rho0) a) as Hle.
        { apply wt_mono; [intros; lia | ]. intros i; destruct i; cbn; try rewrite phi2_val; lia. }
        lia.
      * rewrite tvars_cons_sub. unfold open_tt. apply Wd_open; [exact I | simpl; fsetdec | ].
        eapply Wd_mono; [ | exact HW]. fsetdec. }
    apply (WF_rec {}).
    + intros X _. apply Hfirst.
    + intros X _. apply IHm.
      * pose proof (wt_mu_unfold phi2 a X Hl (eq_refl)) as Hu. simpl in Hu. lia.
      * rewrite tvars_cons_sub. unfold open_tt. apply Wd_open; [exact I | | ].
        -- simpl. pose proof (WF_Wd _ _ (Hfirst X)) as Hw. rewrite tvars_cons_sub in Hw. exact Hw.
        -- eapply Wd_mono; [ | exact HW]. fsetdec.
  - apply WF_label. apply IHm; auto; lia.
  - apply WF_rcd_nil.
  - destruct HW as [h1 [h2 [h3 h4]]]. apply WF_rcd_cons; auto; apply IHm; auto; lia.
Qed.

Theorem WF_iff_Wd : forall E T, WF E T <-> Wd (tvars E) 0 T.
Proof.
  intros. split. apply WF_Wd. intros H. eapply Wd_WF; [ | exact H]. apply Nat.lt_succ_diag_r.
Qed.

(* ---------- part 6 ---------- *)

Definition in_dec_atom (X : atom) (S : atoms) : {X `in` S} + {X `notin` S}.
Proof.
  destruct (AtomSetImpl.mem X S) eqn:H.
  - left. apply AtomSetImpl.mem_2; auto.
  - right. intro H0. apply AtomSetImpl.mem_1 in H0. congruence.
Defined.

Definition rt_dec (b : typ) : {rt_type b} + {~ rt_type b}.
Proof.
  destruct b; try (right; intro H; inversion H; fail); left; constructor.
Defined.

Lemma Wd_dec : forall T S n, {Wd S n T} + {~ Wd S n T}.
Proof.
  ind_typ T; simpl; intros S0 n.
  - left; exact I.
  - left; exact I.
  - destruct (Compare_dec.lt_dec m n); [left | right]; auto.
  - destruct (in_dec_atom X S0); [left | right]; auto.
  - destruct (IH1 S0 n), (IH2 S0 n); [left | right | right | right]; tauto.
  - destruct (IH1 S0 n), (IH2 S0 (Datatypes.S n)); [left | right | right | right]; tauto.
  - apply IH.
  - apply IH.
  - left; exact I.
  - destruct (IH1 S0 n), (IH2 S0 n), (rt_dec T2), (in_dec_atom j (collectLabel T2));
      try (right; tauto); left; tauto.
Defined.

Lemma Wd_fv : forall T S n, Wd S n T -> fv_tt T [<=] S.
Proof.
  ind_typ T; simpl; intros S0 n H.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - destruct H. pose proof (IH1 _ _ H). pose proof (IH2 _ _ H0). fsetdec.
  - destruct H. pose proof (IH1 _ _ H). pose proof (IH2 _ _ H0). fsetdec.
  - eapply IH; eauto.
  - eapply IH; eauto.
  - fsetdec.
  - destruct H as [? [? [? ?]]]. pose proof (IH1 _ _ H). pose proof (IH2 _ _ H0). fsetdec.
Qed.

Lemma tvars_dom : forall E, tvars E [<=] dom E.
Proof.
  induction E as [ | [Y b] E IH]; simpl; [fsetdec | ].
  destruct b; simpl; fsetdec.
Qed.

Lemma WF_fv : forall E T, WF E T -> fv_tt T [<=] dom E.
Proof.
  intros. apply WF_Wd in H. apply Wd_fv in H. pose proof (tvars_dom E). fsetdec.
Qed.

Lemma wf_env_inv_sub : forall E X T, wf_env (X ~ bind_sub T ++ E) -> wf_env E /\ WF E T /\ X `notin` dom E.
Proof. intros. inversion H; subst; auto. Qed.

Lemma wf_env_inv_typ : forall E X T, wf_env (X ~ bind_typ T ++ E) -> wf_env E /\ WF E T /\ X `notin` dom E.
Proof. intros. inversion H; subst; auto. Qed.

Definition WF_dec : forall E T, {WF E T} + {~ WF E T}.
Proof.
  intros. destruct (Wd_dec T (tvars E) 0); [left | right]; rewrite WF_iff_Wd; auto.
Defined.

Definition notin_dec (X : atom) (S : atoms) : {X `notin` S} + {~ X `notin` S}.
Proof.
  destruct (in_dec_atom X S); [right; auto | left; auto].
Defined.

Definition wf_env_dec : forall E, {wf_env E} + {~ wf_env E}.
Proof.
  induction E as [ | [X b] E IH].
  - left; constructor.
  - destruct b.
    + destruct IH as [IH | IH]; [ | right; intro H; apply wf_env_inv_sub in H; tauto].
      destruct (WF_dec E t); [ | right; intro H; apply wf_env_inv_sub in H; tauto].
      destruct (notin_dec X (dom E)); [ | right; intro H; apply wf_env_inv_sub in H; tauto].
      left; apply wf_env_sub; auto.
    + destruct IH as [IH | IH]; [ | right; intro H; apply wf_env_inv_typ in H; tauto].
      destruct (WF_dec E t); [ | right; intro H; apply wf_env_inv_typ in H; tauto].
      destruct (notin_dec X (dom E)); [ | right; intro H; apply wf_env_inv_typ in H; tauto].
      left; apply wf_env_typ; auto.
Defined.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  induction 1; auto.
Qed.

Lemma wf_env_binds_fv : forall E X U, wf_env E -> binds X (bind_sub U) E -> fv_tt U [<=] dom E.
Proof.
  intros E X U H. induction H; intros Hb.
  - inversion Hb.
  - unfold binds in Hb. simpl in Hb. destruct Hb as [Hb | Hb].
    + inversion Hb; subst. apply WF_fv in H0. simpl. fsetdec.
    + apply IHwf_env in Hb. simpl. fsetdec.
  - unfold binds in Hb. simpl in Hb. destruct Hb as [Hb | Hb].
    + inversion Hb.
    + apply IHwf_env in Hb. simpl. fsetdec.
Qed.

(* ---------- part 7 ---------- *)

Lemma sub_wf_env : forall E A B, sub E A B -> wf_env E.
Proof.
  intros E A B H.
  induction H as [E Hw | E X Hw Hwf | E A Hw Hwf | U E T X Hb Hs IH | E A1 A2 B1 B2 H1 IH1 H2 IH2 | L E S1 S2 T1 T2 H1 IH1 H2 IH2 H3 IH3 | L A1 A2 E W1 W2 H3 IH3 | E X A B H IH | A1 A2 E Hw R1 R2 Hl W1 W2 Hs IHs]; auto.
  - pick fresh X for L. specialize (IH3 X ltac:(auto)). apply wf_env_inv_sub in IH3; tauto.
Qed.

Lemma sub_Wd : forall E A B, sub E A B -> Wd (tvars E) 0 A /\ Wd (tvars E) 0 B.
Proof.
  intros E A B H.
  induction H as [E Hw | E X Hw Hwf | E A Hw Hwf | U E T X Hb Hs IH | E A1 A2 B1 B2 H1 IH1 H2 IH2 | L E S1 S2 T1 T2 H1 IH1 H2 IH2 H3 IH3 | L A1 A2 E W1 W2 H3 IH3 | E X A B H IH | A1 A2 E Hw R1 R2 Hl W1 W2 Hs IHs].
  - split; exact I.
  - apply WF_Wd in Hwf. split; auto.
  - apply WF_Wd in Hwf. split; auto. exact I.
  - split; [ | tauto]. simpl. apply tvars_iff. eauto.
  - simpl. tauto.
  - simpl. destruct IH1 as [IHa IHb]. destruct IH2 as [IHc IHd].
    pick fresh X for (L \u fv_tt T1 \u fv_tt T2).
    specialize (IH3 X ltac:(auto)). rewrite tvars_cons_sub in IH3. destruct IH3 as [IHe IHf].
    repeat split; auto.
    + refine (Wd_unopen _ _ 0 X _ _); auto. eapply Wd_mono; [ | exact IHe]. fsetdec.
    + refine (Wd_unopen _ _ 0 X _ _); auto. eapply Wd_mono; [ | exact IHf]. fsetdec.
  - simpl. pick fresh X for (L \u fv_tt A1 \u fv_tt A2).
    pose proof (W1 X ltac:(auto)) as V1. pose proof (W2 X ltac:(auto)) as V2.
    apply WF_Wd in V1. apply WF_Wd in V2. rewrite tvars_cons_sub in V1, V2.
    split.
    + refine (Wd_unopen _ _ 0 X _ _); auto. eapply Wd_mono; [ | exact V1]. fsetdec.
    + refine (Wd_unopen _ _ 0 X _ _); auto. eapply Wd_mono; [ | exact V2]. fsetdec.
  - simpl. auto.
  - apply WF_Wd in W1. apply WF_Wd in W2. split; auto.
Qed.

(* ---------- part 8 ---------- *)

Definition rnb (Z Y : atom) (b : binding) : binding :=
  match b with bind_sub T => bind_sub (rn Z Y T) | bind_typ T => bind_typ (rn Z Y T) end.

Fixpoint rne (Z Y : atom) (E : env) : env :=
  match E with
  | nil => nil
  | (X, b) :: E' => (rna Z Y X, rnb Z Y b) :: rne Z Y E'
  end.

Fixpoint labe (E : env) : atoms :=
  match E with
  | nil => {}
  | (X, bind_sub T) :: E' => lab_tt T \u labe E'
  | (X, bind_typ T) :: E' => lab_tt T \u labe E'
  end.

Lemma dom_rne_in : forall Z Y E W, W `in` dom E -> rna Z Y W `in` dom (rne Z Y E).
Proof.
  induction E as [ | [X b] E IH]; simpl; intros W H; [fsetdec | ].
  destruct (W == X).
  - subst. fsetdec.
  - assert (W `in` dom E) by fsetdec. specialize (IH _ H0). fsetdec.
Qed.

Lemma dom_rne_inv : forall Z Y E A, A `in` dom (rne Z Y E) -> exists W, W `in` dom E /\ A = rna Z Y W.
Proof.
  induction E as [ | [X b] E IH]; simpl; intros A H; [fsetdec | ].
  destruct (A == rna Z Y X).
  - exists X. split; [fsetdec | auto].
  - assert (A `in` dom (rne Z Y E)) by fsetdec. destruct (IH _ H0) as [W [H1 H2]].
    exists W. split; [fsetdec | auto].
Qed.

Lemma tvars_rne : forall Z Y E X, X `in` tvars E -> rna Z Y X `in` tvars (rne Z Y E).
Proof.
  induction E as [ | [X0 b] E IH]; simpl; intros X H; [fsetdec | ].
  destruct b; simpl in *.
  - destruct (X == X0).
    + subst. fsetdec.
    + assert (X `in` tvars E) by fsetdec. specialize (IH _ H0). fsetdec.
  - apply IH; auto.
Qed.

Lemma Wd_rn : forall T Z Y S S' n, (forall W, W `in` S -> rna Z Y W `in` S') ->
  Wd S n T -> Wd S' n (rn Z Y T).
Proof.
  ind_typ T; simpl; intros Z Y S0 S' n Hs H.
  - exact I.
  - exact I.
  - exact H.
  - apply Hs; auto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
  - eauto.
  - exact I.
  - destruct H as [? [? [? ?]]]. repeat split; eauto.
    + apply rt_rn; auto.
    + rewrite collectLabel_rn; auto.
Qed.

Lemma WF_rne : forall E T Z Y, WF E T -> WF (rne Z Y E) (rn Z Y T).
Proof.
  intros. rewrite WF_iff_Wd in *. eapply Wd_rn; [ | exact H]. intros. apply tvars_rne; auto.
Qed.

Lemma rna_fresh_dom : forall E Z Y X, Y `notin` dom E -> X `notin` dom E -> Y <> X -> rna Z Y X `notin` dom (rne Z Y E).
Proof.
  intros E Z Y X H1 H2 H3 Hin. apply dom_rne_inv in Hin. destruct Hin as [W [HW Heq]].
  unfold rna in Heq. destruct (W == Z), (X == Z); subst; try (simpl in *; fsetdec).
Qed.

Lemma wf_env_rne : forall E Z Y, wf_env E -> Y `notin` dom E -> wf_env (rne Z Y E).
Proof.
  intros E Z Y H. induction H as [ | E0 X0 T0 Hw IH Hwf Hn | E0 X0 T0 Hw IH Hwf Hn]; intros Hy; simpl.
  - constructor.
  - simpl in Hy. constructor.
    + apply IH; fsetdec.
    + apply WF_rne; auto.
    + apply rna_fresh_dom; auto; fsetdec.
  - simpl in Hy. constructor.
    + apply IH; fsetdec.
    + apply WF_rne; auto.
    + apply rna_fresh_dom; auto; fsetdec.
Qed.

Lemma binds_rne : forall Z Y E X U, binds X (bind_sub U) E ->
  binds (rna Z Y X) (bind_sub (rn Z Y U)) (rne Z Y E).
Proof.
  induction E as [ | [X0 b] E IH]; intros X U H; unfold binds in *; simpl in *.
  - contradiction.
  - destruct H as [H | H].
    + inversion H; subst. left. reflexivity.
    + right. apply IH; auto.
Qed.

Lemma rne_fresh : forall E Z Y, wf_env E -> Z `notin` dom E -> Z `notin` labe E -> rne Z Y E = E.
Proof.
  intros E Z Y H. induction H as [ | E0 X0 T0 Hw IH Hwf Hn | E0 X0 T0 Hw IH Hwf Hn]; intros H1 H2; simpl in *.
  - reflexivity.
  - assert (Z `notin` fvl T0).
    { unfold fvl. apply WF_fv in Hwf. fsetdec. }
    rewrite IH by fsetdec. rewrite rn_fresh by auto. unfold rna. destruct (X0 == Z); [fsetdec | reflexivity].
  - assert (Z `notin` fvl T0).
    { unfold fvl. apply WF_fv in Hwf. fsetdec. }
    rewrite IH by fsetdec. rewrite rn_fresh by auto. unfold rna. destruct (X0 == Z); [fsetdec | reflexivity].
Qed.

(* ---------- part 9 ---------- *)

Lemma rna_other : forall Z Y X, X <> Z -> rna Z Y X = X.
Proof. intros. unfold rna. destruct (X == Z); [congruence | reflexivity]. Qed.

Lemma rn_open_var : forall Z Y T X, X <> Z -> rn Z Y (open_tt T X) = open_tt (rn Z Y T) X.
Proof.
  intros. unfold open_tt. rewrite rn_open_rec. simpl. rewrite rna_other; auto.
Qed.

Lemma rn_open_label : forall Z Y A X, X <> Z ->
  rn Z Y (open_tt A (typ_label X (open_tt A X))) = open_tt (rn Z Y A) (typ_label X (open_tt (rn Z Y A) X)).
Proof.
  intros. unfold open_tt at 1. rewrite rn_open_rec. simpl. rewrite rna_other; auto.
  rewrite rn_open_var; auto.
Qed.

Lemma sub_rename : forall E A B, sub E A B -> forall Z Y, Y `notin` dom E ->
  sub (rne Z Y E) (rn Z Y A) (rn Z Y B).
Proof.
  intros E A B H.
  induction H as [E Hw | E X Hw Hwf | E A Hw Hwf | U E T X Hb Hs IH | E A1 A2 B1 B2 H1 IH1 H2 IH2 | L E S1 S2 T1 T2 H1 IH1 H2 IH2 H3 IH3 | L A1 A2 E W1 W2 H3 IH3 | E X A B H IH | A1 A2 E Hw R1 R2 Hl W1 W2 Hs IHs]; intros Z Y HY.
  - simpl. constructor. apply wf_env_rne; auto.
  - pose proof (WF_rne _ _ Z Y Hwf) as Hwf'. simpl in *. constructor; auto. apply wf_env_rne; auto.
  - pose proof (WF_rne _ _ Z Y Hwf) as Hwf'. simpl. constructor; auto. apply wf_env_rne; auto.
  - simpl. eapply sa_trans_tvar.
    + apply binds_rne; eauto.
    + apply IH; auto.
  - simpl. constructor; auto.
  - simpl. apply sa_all with (L := L \u {{Z}} \u {{Y}}).
    + apply IH1; auto.
    + apply IH2; auto.
    + intros X HX.
      assert (X <> Z) by fsetdec.
      assert (Y `notin` dom (X ~ bind_sub S2 ++ E)) by (simpl; fsetdec).
      pose proof (IH3 X ltac:(fsetdec) Z Y ltac:(auto)) as H4.
      simpl in H4. rewrite rna_other in H4 by auto.
      rewrite rn_open_var in H4 by auto. rewrite rn_open_var in H4 by auto.
      exact H4.
  - simpl. apply sa_rec with (L := L \u {{Z}} \u {{Y}}).
    + intros X HX.
      assert (X <> Z) by fsetdec.
      pose proof (WF_rne _ _ Z Y (W1 X ltac:(fsetdec))) as H4.
      simpl in H4. rewrite rna_other in H4 by auto. rewrite rn_open_var in H4 by auto. exact H4.
    + intros X HX.
      assert (X <> Z) by fsetdec.
      pose proof (WF_rne _ _ Z Y (W2 X ltac:(fsetdec))) as H4.
      simpl in H4. rewrite rna_other in H4 by auto. rewrite rn_open_var in H4 by auto. exact H4.
    + intros X HX.
      assert (X <> Z) by fsetdec.
      assert (Y `notin` dom (X ~ bind_sub typ_top ++ E)) by (simpl; fsetdec).
      pose proof (IH3 X ltac:(fsetdec) Z Y ltac:(auto)) as H4.
      simpl in H4. rewrite rna_other in H4 by auto.
      rewrite rn_open_label in H4 by auto. rewrite rn_open_label in H4 by auto.
      exact H4.
  - simpl. constructor; auto.
  - simpl. constructor.
    + apply wf_env_rne; auto.
    + apply rt_rn; auto.
    + apply rt_rn; auto.
    + rewrite !collectLabel_rn; auto.
    + apply WF_rne; auto.
    + apply WF_rne; auto.
    + intros i t1 t2 L1 L2.
      apply Tlookup_rn in L1. destruct L1 as [t1' [L1 ->]].
      apply Tlookup_rn in L2. destruct L2 as [t2' [L2 ->]].
      apply (IHs i t1' t2' L1 L2 Z Y HY).
Qed.

Lemma rna_self : forall Z Y, rna Z Y Z = Y.
Proof. intros. unfold rna. destruct (Z == Z); [reflexivity | congruence]. Qed.

Lemma sub_swap : forall E T A B Z Y,
  sub (Z ~ bind_sub T ++ E) A B -> Z `notin` dom E -> Z `notin` labe E -> Z `notin` fvl T ->
  Y `notin` dom E -> Y <> Z ->
  sub (Y ~ bind_sub T ++ E) (rn Z Y A) (rn Z Y B).
Proof.
  intros E T A B Z Y H H1 H2 H3 H4 H5.
  pose proof (sub_wf_env _ _ _ H) as Hw. apply wf_env_inv_sub in Hw. destruct Hw as [Hw [_ _]].
  pose proof (sub_rename _ _ _ H Z Y ltac:(simpl; fsetdec)) as H6.
  simpl in H6. rewrite rne_fresh in H6 by auto. rewrite rn_fresh in H6 by auto.
  rewrite rna_self in H6. exact H6.
Qed.

Lemma rn_unfold : forall Z Y A, Z `notin` fvl A ->
  rn Z Y (open_tt A (typ_label Z (open_tt A Z))) = open_tt A (typ_label Y (open_tt A Y)).
Proof.
  intros. unfold open_tt at 1. rewrite rn_open_rec. rewrite (rn_fresh Z Y A H). simpl.
  rewrite rna_self. f_equal. f_equal.
  apply (open_rn_intro Z Y A) in H. unfold open_tt in *. rewrite H. reflexivity.
Qed.

Lemma sub_swap_open : forall E T A B Z Y,
  sub (Z ~ bind_sub T ++ E) (open_tt A Z) (open_tt B Z) -> Z `notin` dom E -> Z `notin` labe E -> Z `notin` fvl T ->
  Z `notin` fvl A -> Z `notin` fvl B ->
  Y `notin` dom E -> Y <> Z ->
  sub (Y ~ bind_sub T ++ E) (open_tt A Y) (open_tt B Y).
Proof.
  intros. pose proof (sub_swap _ _ _ _ _ _ H H0 H1 H2 H5 H6) as H7.
  erewrite (open_rn_intro Z Y A) by auto. erewrite (open_rn_intro Z Y B) by auto. exact H7.
Qed.

Lemma sub_swap_unfold : forall E A B Z Y,
  sub (Z ~ bind_sub typ_top ++ E) (open_tt A (typ_label Z (open_tt A Z))) (open_tt B (typ_label Z (open_tt B Z))) ->
  Z `notin` dom E -> Z `notin` labe E -> Z `notin` fvl A -> Z `notin` fvl B ->
  Y `notin` dom E -> Y <> Z ->
  sub (Y ~ bind_sub typ_top ++ E) (open_tt A (typ_label Y (open_tt A Y))) (open_tt B (typ_label Y (open_tt B Y))).
Proof.
  intros E A B Z Y H H0 H1 H2 H3 H4 H5.
  assert (Z `notin` fvl typ_top) by (unfold fvl; simpl; fsetdec).
  pose proof (sub_swap _ _ _ _ _ _ H H0 H1 H6 H4 H5) as H7.
  rewrite !rn_unfold in H7 by auto. exact H7.
Qed.

(* ---------- part 10 ---------- *)

Fixpoint phiE (E : env) : atom -> nat :=
  match E with
  | nil => fun _ => 0
  | (X, bind_sub T) :: E' => fun Z => if Z == X then S (wt (phiE E') rho0 T) else phiE E' Z
  | (X, bind_typ _) :: E' => phiE E'
  end.

Lemma phiE_head_sub : forall X T E Z, phiE (X ~ bind_sub T ++ E) Z =
  if Z == X then S (wt (phiE E) rho0 T) else phiE E Z.
Proof. reflexivity. Qed.

Lemma phiE_other : forall X T E Z, Z <> X -> phiE (X ~ bind_sub T ++ E) Z = phiE E Z.
Proof. intros. rewrite phiE_head_sub. destruct (Z == X); [congruence | reflexivity]. Qed.

Lemma phiE_self : forall X T E, phiE (X ~ bind_sub T ++ E) X = S (wt (phiE E) rho0 T).
Proof. intros. rewrite phiE_head_sub. destruct (X == X); [reflexivity | congruence]. Qed.

Lemma phiE_binds : forall E X U, wf_env E -> binds X (bind_sub U) E ->
  phiE E X = S (wt (phiE E) rho0 U).
Proof.
  intros E X U H. induction H as [ | E0 X0 T0 Hw IH Hwf Hn | E0 X0 T0 Hw IH Hwf Hn]; intros Hb.
  - inversion Hb.
  - unfold binds in Hb. simpl in Hb. destruct Hb as [Hb | Hb].
    + inversion Hb; subst. rewrite phiE_self. f_equal. apply wt_fv. intros Z HZ.
      apply WF_fv in Hwf. rewrite phiE_other; auto. intro; subst; fsetdec.
    + assert (X <> X0).
      { intro; subst. apply binds_In in Hb. fsetdec. }
      rewrite phiE_other by auto. rewrite (IH Hb). f_equal. apply wt_fv. intros Z HZ.
      pose proof (wf_env_binds_fv _ _ _ Hw Hb). rewrite phiE_other; auto. intro; subst. fsetdec.
  - unfold binds in Hb. simpl in Hb. destruct Hb as [Hb | Hb].
    + inversion Hb.
    + simpl. exact (IH Hb).
Qed.

Lemma sub_fvar_ge : forall E A B Y, sub E A B -> B = typ_fvar Y -> wf_env E ->
  phiE E Y <= wt (phiE E) rho0 A.
Proof.
  intros E A B Y H. induction H as [E Hw | E X Hw Hwf | E A Hw Hwf | U E T X Hb Hs IH | E A1 A2 B1 B2 H1 IH1 H2 IH2 | L E S1 S2 T1 T2 H1 IH1 H2 IH2 H3 IH3 | L A1 A2 E W1 W2 H3 IH3 | E X A B H IH | A1 A2 E Hw R1 R2 Hl W1 W2 Hs IHs]; intros Heq Hwe; try discriminate.
  - inversion Heq; subst. simpl. lia.
  - simpl. pose proof (phiE_binds _ _ _ Hwe Hb) as H1. pose proof (IH Heq Hwe). lia.
  - subst. inversion R2.
Qed.

(* ---------- part 11 ---------- *)

Inductive rcd_struct : typ -> Prop :=
  | rs_nil : rcd_struct typ_rcd_nil
  | rs_cons : forall i a r, rcd_struct r -> i `notin` collectLabel r -> rcd_struct (typ_rcd_cons i a r).

Lemma Wd_rcd_struct : forall A S m0, rt_type A -> Wd S m0 A -> rcd_struct A.
Proof.
  induction A; intros S0 m0 Hr Hw; inversion Hr; subst.
  - constructor.
  - simpl in Hw. destruct Hw as [? [? [? ?]]]. constructor; auto. eapply IHA2; eauto.
Qed.

Lemma Tlookup_label : forall A i t, Tlookup i A = Some t -> i `in` collectLabel A.
Proof.
  intros A. ind_typ A; simpl; intros i t H; try discriminate.
  destruct (j == i).
  - subst. fsetdec.
  - apply IH2 in H. fsetdec.
Qed.

Lemma label_Tlookup : forall A i, i `in` collectLabel A -> exists t, Tlookup i A = Some t.
Proof.
  intros A. ind_typ A; simpl; intros i H; try (exfalso; fsetdec).
  destruct (j == i).
  - eauto.
  - assert (i `in` collectLabel T2) by fsetdec. auto.
Qed.

Fixpoint rsum (f : typ -> nat) (A : typ) : nat :=
  match A with
  | typ_rcd_cons _ a r => S (f a) + rsum f r
  | _ => 0
  end.

Lemma wt_rcd : forall phi rho A, rcd_struct A -> wt phi rho A = S (rsum (wt phi rho) A).
Proof.
  intros. induction H; simpl; auto. rewrite IHrcd_struct. lia.
Qed.

Fixpoint rmv (i : atom) (A : typ) : typ :=
  match A with
  | typ_rcd_cons j a r => if j == i then r else typ_rcd_cons j a (rmv i r)
  | _ => A
  end.

Lemma rmv_struct : forall i A, rcd_struct A -> rcd_struct (rmv i A) /\
  (forall j, j `in` collectLabel (rmv i A) <-> (j `in` collectLabel A /\ j <> i)).
Proof.
  intros i A H. induction H as [ | k a r Hr IH Hn]; simpl.
  - split; [constructor | intros; split; intro H; [fsetdec | destruct H; fsetdec]].
  - destruct IH as [IH1 IH2]. destruct (k == i).
    + subst. split; auto. intros j. split; intro H.
      * split; [fsetdec | intro; subst; fsetdec].
      * destruct H as [H H']. fsetdec.
    + split.
      * constructor; auto. intro Hin. apply IH2 in Hin. destruct Hin. fsetdec.
      * intros j. simpl. split; intro H.
        -- apply AtomSetImpl.union_1 in H. destruct H as [H | H].
           ++ apply AtomSetImpl.singleton_1 in H. subst. split; [fsetdec | auto].
           ++ apply IH2 in H. destruct H. split; [fsetdec | auto].
        -- destruct H as [H H']. apply AtomSetImpl.union_1 in H. destruct H as [H | H].
           ++ fsetdec.
           ++ apply AtomSetImpl.union_3. apply IH2. split; auto.
Qed.

Lemma rmv_lookup : forall i A j, rcd_struct A -> j <> i -> Tlookup j (rmv i A) = Tlookup j A.
Proof.
  intros i A j H Hj. induction H as [ | k a r Hr IH Hn]; simpl; auto.
  destruct (k == i).
  - subst. destruct (i == j); [congruence | reflexivity].
  - simpl. destruct (k == j); auto.
Qed.

Lemma rmv_rsum : forall f i A t, rcd_struct A -> Tlookup i A = Some t ->
  rsum f A = S (f t) + rsum f (rmv i A).
Proof.
  intros f i A t H. induction H as [ | k a r Hr IH Hn]; simpl; intros Hl; try discriminate.
  destruct (k == i).
  - subst. inversion Hl; subst. reflexivity.
  - simpl. rewrite (IH Hl). lia.
Qed.

Lemma rsum_eq : forall f1 f2 A1, rcd_struct A1 -> forall A2, rcd_struct A2 ->
  (forall i, i `in` collectLabel A1 <-> i `in` collectLabel A2) ->
  (forall i t1 t2, Tlookup i A1 = Some t1 -> Tlookup i A2 = Some t2 -> f1 t1 = f2 t2) ->
  rsum f1 A1 = rsum f2 A2.
Proof.
  intros f1 f2 A1 H1. induction H1 as [ | i a r Hr IH Hn]; intros A2 H2 Hlab Hf; simpl.
  - destruct H2 as [ | j b s Hs Hm]; [reflexivity | ].
    exfalso. simpl in Hlab. specialize (Hlab j). destruct Hlab as [_ Hlab]. assert (j `in` collectLabel (typ_rcd_cons j b s)) by (simpl; fsetdec). apply Hlab in H. simpl in H. fsetdec.
  - assert (i `in` collectLabel (typ_rcd_cons i a r)) as Hi by (simpl; fsetdec).
    apply Hlab in Hi. destruct (label_Tlookup _ _ Hi) as [t2 Ht2].
    assert (Tlookup i (typ_rcd_cons i a r) = Some a) as Ha by (simpl; destruct (i == i); [reflexivity | congruence]).
    pose proof (Hf _ _ _ Ha Ht2) as Hat.
    rewrite (rmv_rsum f2 i A2 t2 H2 Ht2).
    destruct (rmv_struct i A2 H2) as [Hs Hlab2].
    rewrite (IH (rmv i A2) Hs).
    + lia.
    + intros j. rewrite Hlab2. split; intro Hj.
      * assert (j <> i) by (intro; subst; contradiction).
        split; [apply Hlab; simpl; fsetdec | auto].
      * destruct Hj as [Hj Hne]. apply Hlab in Hj. simpl in Hj. apply AtomSetImpl.union_1 in Hj. destruct Hj as [Hj | Hj]; [apply AtomSetImpl.singleton_1 in Hj; congruence | auto].
    + intros j t1 t2' L1 L2. apply Tlookup_label in L1 as Hj1. assert (j <> i) by (intro; subst; contradiction).
      rewrite (rmv_lookup i A2 j H2 H) in L2. eapply Hf; eauto.
      simpl. destruct (i == j); [congruence | auto].
Qed.

(* ---------- part 12 ---------- *)

Lemma sub_WF_left : forall E A B, sub E A B -> WF E A.
Proof. intros. apply sub_Wd in H. rewrite WF_iff_Wd. tauto. Qed.

Lemma sub_WF_right : forall E A B, sub E A B -> WF E B.
Proof. intros. apply sub_Wd in H. rewrite WF_iff_Wd. tauto. Qed.

Lemma wt_open_env : forall E S T (X : atom), X `notin` fv_tt T ->
  wt (phiE (X ~ bind_sub S ++ E)) rho0 (open_tt T X) = wt (phiE E) (ext (Datatypes.S (wt (phiE E) rho0 S)) rho0) T.
Proof.
  intros. rewrite wt_open_fvar0. rewrite phiE_self. apply wt_fv. intros Z HZ.
  rewrite phiE_other; auto. intro; subst; fsetdec.
Qed.

Lemma wt_mu_env : forall E A (X : atom), lcat 1 A -> X `notin` fv_tt A ->
  wt (phiE E) rho0 (typ_mu A) =
  Datatypes.S (wt (phiE (X ~ bind_sub typ_top ++ E)) rho0 (open_tt A (typ_label X (open_tt A X)))).
Proof.
  intros. rewrite (wt_mu_unfold (phiE (X ~ bind_sub typ_top ++ E)) A X H).
  - apply wt_fv. intros Z HZ. simpl in HZ. rewrite phiE_other; auto. intro; subst; fsetdec.
  - rewrite phiE_self. reflexivity.
Qed.

Ltac kill_rt := repeat (match goal with Hr : rt_type ?T |- _ => first [ solve [inversion Hr] | clear Hr ] end).

Lemma eqw : forall E1 A B, sub E1 A B ->
  forall E2, sub E2 B A -> wf_env E1 -> wf_env E2 -> (forall Z, phiE E1 Z = phiE E2 Z) ->
  wt (phiE E1) rho0 A = wt (phiE E2) rho0 B /\ wt (phiE E1) rho0 B = wt (phiE E2) rho0 A.
Proof.
  intros E1 A B H.
  induction H as [E Hw | E X Hw Hwf | E A Hw Hwf | U E T X Hb Hs IH | E A1 A2 B1 B2 H1 IH1 H2 IH2 | L E S1 S2 T1 T2 H1 IH1 H2 IH2 H3 IH3 | L A1 A2 E W1 W2 H3 IH3 | E X A B H IH | A1 A2 E Hw R1 R2 Hl W1 W2 Hs IHs]; intros E2 D2 Hw1 Hw2 Hphi.
  - simpl. split; reflexivity.
  - simpl. split; apply Hphi.
  - inversion D2; subst; try (simpl; split; reflexivity); try (match goal with Hr : rt_type typ_top |- _ => inversion Hr end).
  - (* trans *)
    inversion D2; subst.
    + simpl. split; apply Hphi.
    + exfalso.
      match goal with
      | Hb2 : binds ?Y (bind_sub ?U0) E2, Hs2 : sub E2 ?U0 (typ_fvar X) |- _ =>
        pose proof (sub_fvar_ge _ _ _ _ Hs eq_refl Hw1) as G1;
        pose proof (sub_fvar_ge _ _ _ _ Hs2 eq_refl Hw2) as G2;
        pose proof (phiE_binds _ _ _ Hw1 Hb) as G3;
        pose proof (phiE_binds _ _ _ Hw2 Hb2) as G4;
        pose proof (Hphi X) as G5; pose proof (Hphi Y) as G6; lia
      end.
    + match goal with Hr : rt_type (typ_fvar X) |- _ => inversion Hr end.
  - (* arrow *)
    inversion D2; subst; kill_rt.
    match goal with H1' : sub E2 A1 B1, H2' : sub E2 B2 A2 |- _ =>
      destruct (IH1 E2 H1' Hw1 Hw2 Hphi) as [Ha Hb];
      destruct (IH2 E2 H2' Hw1 Hw2 Hphi) as [Hc Hd]; simpl; split; lia
    end.
  - (* all *)
    inversion D2; subst; kill_rt.
    rename L0 into L2, H7 into H1', H8 into H2', H9 into H3'.
    destruct (IH1 E2 H1' Hw1 Hw2 Hphi) as [Ha Hb].
    destruct (IH1 E H2 Hw1 Hw1 (fun Z => eq_refl)) as [Hc Hd].
    pick fresh X for (L \u L2 \u dom E \u dom E2 \u fv_tt T1 \u fv_tt T2).
    assert (wf_env (X ~ bind_sub S2 ++ E)) as Hw1'.
    { apply wf_env_sub; auto. eapply sub_WF_right; eauto. }
    assert (wf_env (X ~ bind_sub S1 ++ E2)) as Hw2'.
    { apply wf_env_sub; auto. eapply sub_WF_right; eauto. }
    assert (forall Z, phiE (X ~ bind_sub S2 ++ E) Z = phiE (X ~ bind_sub S1 ++ E2) Z) as Hphi'.
    { intros Z. rewrite !phiE_head_sub. destruct (Z == X); [f_equal; exact Hb | apply Hphi]. }
    destruct (IH3 X ltac:(auto) _ (H3' X ltac:(auto)) Hw1' Hw2' Hphi') as [He Hf].
    rewrite !wt_open_env in He, Hf by auto.
    rewrite <- Hb in He, Hf.
    simpl. split.
    + rewrite <- Ha. rewrite Hc. lia.
    + rewrite <- Hb. lia.
  - (* mu *)
    inversion D2; subst; kill_rt.
    rename L0 into L2, H5 into H3'.
    assert (Hd : sub E (typ_mu A1) (typ_mu A2)) by (eapply sa_rec; eauto).
    pose proof (sub_Wd _ _ _ Hd) as [Wa Wb]. simpl in Wa, Wb.
    assert (lcat 1 A1) as La1 by (eapply Wd_lcat; exact Wa).
    assert (lcat 1 A2) as La2 by (eapply Wd_lcat; exact Wb).
    pick fresh X for (L \u L2 \u dom E \u dom E2 \u fv_tt A1 \u fv_tt A2).
    assert (wf_env (X ~ bind_sub typ_top ++ E)) as Hw1' by (apply wf_env_sub; auto; apply WF_top).
    assert (wf_env (X ~ bind_sub typ_top ++ E2)) as Hw2' by (apply wf_env_sub; auto; apply WF_top).
    assert (forall Z, phiE (X ~ bind_sub typ_top ++ E) Z = phiE (X ~ bind_sub typ_top ++ E2) Z) as Hphi'.
    { intros Z. rewrite !phiE_head_sub. destruct (Z == X); [reflexivity | apply Hphi]. }
    destruct (IH3 X ltac:(auto) _ (H3' X ltac:(auto)) Hw1' Hw2' Hphi') as [He Hf].
    rewrite (wt_mu_env E A1 X La1 ltac:(auto)), (wt_mu_env E A2 X La2 ltac:(auto)),
            (wt_mu_env E2 A1 X La1 ltac:(auto)), (wt_mu_env E2 A2 X La2 ltac:(auto)).
    split; f_equal; auto.
  - (* label *)
    inversion D2; subst; kill_rt.
    match goal with Hs' : sub E2 B A |- _ =>
      destruct (IH E2 Hs' Hw1 Hw2 Hphi) as [Ha Hb]; simpl; split; lia
    end.
  - (* rcd *)
    inversion D2; subst; try (solve [inversion R1]); try (solve [inversion R2]).
    assert (rcd_struct A1) as S1 by (eapply Wd_rcd_struct; [exact R1 | apply WF_Wd; exact W1]).
    assert (rcd_struct A2) as S2 by (eapply Wd_rcd_struct; [exact R2 | apply WF_Wd; exact W2]).
    rewrite (wt_rcd (phiE E) rho0 A1 S1), (wt_rcd (phiE E) rho0 A2 S2), (wt_rcd (phiE E2) rho0 A1 S1), (wt_rcd (phiE E2) rho0 A2 S2).
    split; f_equal.
    + apply rsum_eq; auto.
      * intros i. split; intro Hi; [apply H2 | apply Hl]; auto.
      * intros i t1 t2 L1 L2. destruct (IHs i t1 t2 L1 L2 E2 (H5 i t2 t1 L2 L1) Hw1 Hw2 Hphi) as [? ?]; auto.
    + apply rsum_eq; auto.
      * intros i. split; intro Hi; [apply Hl | apply H2]; auto.
      * intros i t2 t1 L2 L1. destruct (IHs i t1 t2 L1 L2 E2 (H5 i t2 t1 L2 L1) Hw1 Hw2 Hphi) as [? ?]; auto.
Qed.

(* ---------- part 13 ---------- *)

Definition DEC (E : env) (A B : typ) : Type := {sub E A B} + {~ sub E A B}.

Definition wsum (E : env) (A B : typ) : nat := wt (phiE E) rho0 A + wt (phiE E) rho0 B.

Definition IHT (E : env) (A B : typ) : Type :=
  forall E' A' B', wsum E' A' B' < wsum E A B -> DEC E' A' B'.

Lemma sub_all_iff : forall E S1 T1 S2 T2 (X : atom),
  X `notin` dom E \u labe E \u fvl S2 \u fvl T1 \u fvl T2 ->
  (sub E (typ_all S1 T1) (typ_all S2 T2) <->
   sub E S1 S2 /\ sub E S2 S1 /\ sub (X ~ bind_sub S2 ++ E) (open_tt T1 X) (open_tt T2 X)).
Proof.
  intros E S1 T1 S2 T2 X HX. split; intro H.
  - inversion H; subst; kill_rt.
    split; auto. split; auto.
    pick fresh Yv for (L \u dom E \u labe E \u fvl S2 \u fvl T1 \u fvl T2 \u {{X}}).
    eapply (sub_swap_open _ _ _ _ Yv X); [apply H7; fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec].
  - destruct H as [H1 [H2 H3]].
    apply sa_all with (L := dom E \u {{X}}); auto.
    intros Y HY. eapply (sub_swap_open _ _ _ _ X Y); [exact H3 | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec].
Qed.

Lemma sub_mu_iff : forall E A1 A2 (X : atom),
  X `notin` dom E \u labe E \u fvl A1 \u fvl A2 ->
  (sub E (typ_mu A1) (typ_mu A2) <->
   Wd (tvars E) 1 A1 /\ Wd (tvars E) 1 A2 /\
   sub (X ~ bind_sub typ_top ++ E) (open_tt A1 (typ_label X (open_tt A1 X))) (open_tt A2 (typ_label X (open_tt A2 X)))).
Proof.
  intros E A1 A2 X HX. split; intro H.
  - pose proof (sub_Wd _ _ _ H) as [Wa Wb]. simpl in Wa, Wb.
    inversion H; subst; kill_rt.
    split; [exact Wa | split; [exact Wb | ]].
    pick fresh Yv for (L \u dom E \u labe E \u fvl A1 \u fvl A2 \u {{X}}).
    match goal with Hs : forall Z : atom, Z `notin` L -> sub _ _ _ |- _ =>
      eapply (sub_swap_unfold _ _ _ Yv X); [apply Hs; fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec]
    end.
  - destruct H as [W1 [W2 H3]].
    assert (forall (Y : atom) (A : typ), Wd (tvars E) 1 A -> WF (Y ~ bind_sub typ_top ++ E) (open_tt A Y)) as Hwf.
    { intros Y A HA. rewrite WF_iff_Wd. rewrite tvars_cons_sub. unfold open_tt. apply Wd_open; [exact I | simpl; fsetdec | ].
      eapply Wd_mono; [ | exact HA]. fsetdec. }
    apply sa_rec with (L := dom E \u {{X}}).
    + intros Y HY. apply Hwf; auto.
    + intros Y HY. apply Hwf; auto.
    + intros Y HY. eapply (sub_swap_unfold _ _ _ X Y); [exact H3 | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec].
Qed.

Lemma wt_lookup_lt : forall phi rho A i t, Tlookup i A = Some t -> wt phi rho t < wt phi rho A.
Proof.
  intros phi rho A. ind_typ A; simpl; intros i t H; try discriminate.
  destruct (j == i).
  - inversion H; subst. lia.
  - specialize (IH2 _ _ H). lia.
Qed.

Fixpoint sbound (X : atom) (E : env) : option typ :=
  match E with
  | nil => None
  | (Y, b) :: E' => if X == Y then (match b with bind_sub U => Some U | bind_typ _ => None end) else sbound X E'
  end.

Lemma sbound_sound : forall X E U, sbound X E = Some U -> binds X (bind_sub U) E.
Proof.
  induction E as [ | [Y b] E IH]; simpl; intros U H; [discriminate | ].
  destruct (X == Y).
  - subst. destruct b; inversion H; subst. unfold binds. simpl. auto.
  - unfold binds in *. simpl. right. apply IH; auto.
Qed.

Lemma sbound_complete : forall X E U, uniq E -> binds X (bind_sub U) E -> sbound X E = Some U.
Proof.
  induction E as [ | [Y b] E IH]; intros U Hu H; [inversion H | ].
  assert (Y `notin` dom E) as Hn by (inversion Hu; auto).
  assert (uniq E) as Hu' by (inversion Hu; auto).
  unfold binds in H. simpl in H. simpl.
  destruct (X == Y).
  - subst. destruct H as [H | H].
    + inversion H; subst. reflexivity.
    + exfalso. apply binds_In in H. contradiction.
  - destruct H as [H | H].
    + inversion H; congruence.
    + apply IH; auto.
Qed.

Lemma sbound_exists : forall X E, uniq E -> X `in` tvars E -> exists U, sbound X E = Some U.
Proof.
  intros X E Hu H. apply tvars_iff in H. destruct H as [U HU]. exists U. apply sbound_complete; auto.
Qed.

(* ---------- part 14 ---------- *)

Lemma dec_arrow : forall E A1 A2 B1 B2,
  IHT E (typ_arrow A1 A2) (typ_arrow B1 B2) -> DEC E (typ_arrow A1 A2) (typ_arrow B1 B2).
Proof.
  intros E A1 A2 B1 B2 IH. unfold IHT in IH.
  destruct (IH E B1 A1) as [h1 | n1]; [unfold wsum; simpl; lia | | ].
  - destruct (IH E A2 B2) as [h2 | n2]; [unfold wsum; simpl; lia | | ].
    + left; apply sa_arrow; auto.
    + right; intro H; inversion H; subst; kill_rt; apply n2; auto.
  - right; intro H; inversion H; subst; kill_rt; apply n1; auto.
Defined.

Lemma dec_label : forall E l1 l2 A B,
  IHT E (typ_label l1 A) (typ_label l2 B) -> DEC E (typ_label l1 A) (typ_label l2 B).
Proof.
  intros E l1 l2 A B IH. unfold IHT in IH.
  destruct (l1 == l2).
  - subst. destruct (IH E A B) as [h | n]; [unfold wsum; simpl; lia | | ].
    + left; apply sa_label; auto.
    + right; intro H; inversion H; subst; kill_rt; apply n; auto.
  - right; intro H; inversion H; subst; kill_rt; congruence.
Defined.

Lemma dec_all : forall E S1 T1 S2 T2, wf_env E ->
  IHT E (typ_all S1 T1) (typ_all S2 T2) -> DEC E (typ_all S1 T1) (typ_all S2 T2).
Proof.
  intros E S1 T1 S2 T2 hE IH. unfold IHT in IH.
  destruct (IH E S1 S2) as [h1 | n1]; [unfold wsum; simpl; lia | | ].
  2: { right; intro H; inversion H; subst; kill_rt; apply n1; auto. }
  destruct (IH E S2 S1) as [h2 | n2]; [unfold wsum; simpl; lia | | ].
  2: { right; intro H; inversion H; subst; kill_rt; apply n2; auto. }
  pose proof (eqw E S1 S2 h1 E h2 hE hE (fun Z => eq_refl)) as [Hw _].
  pick fresh X for (dom E \u labe E \u fvl S2 \u fvl T1 \u fvl T2).
  assert (X `notin` fv_tt T1) by (unfold fvl in *; fsetdec).
  assert (X `notin` fv_tt T2) by (unfold fvl in *; fsetdec).
  destruct (IH (X ~ bind_sub S2 ++ E) (open_tt T1 X) (open_tt T2 X)) as [h3 | n3].
  { unfold wsum. rewrite !wt_open_env by auto. simpl. rewrite Hw. lia. }
  - left. apply (proj2 (sub_all_iff E S1 T1 S2 T2 X Fr)). auto.
  - right. intro Hs. apply (proj1 (sub_all_iff E S1 T1 S2 T2 X Fr)) in Hs. tauto.
Defined.

Lemma dec_mu : forall E A1 A2, wf_env E ->
  Wd (tvars E) 0 (typ_mu A1) -> Wd (tvars E) 0 (typ_mu A2) ->
  IHT E (typ_mu A1) (typ_mu A2) -> DEC E (typ_mu A1) (typ_mu A2).
Proof.
  intros E A1 A2 hE W1 W2 IH. unfold IHT in IH. simpl in W1, W2.
  assert (lcat 1 A1) as La1 by (eapply Wd_lcat; exact W1).
  assert (lcat 1 A2) as La2 by (eapply Wd_lcat; exact W2).
  pick fresh X for (dom E \u labe E \u fvl A1 \u fvl A2).
  assert (X `notin` fv_tt A1) by (unfold fvl in *; fsetdec).
  assert (X `notin` fv_tt A2) by (unfold fvl in *; fsetdec).
  destruct (IH (X ~ bind_sub typ_top ++ E) (open_tt A1 (typ_label X (open_tt A1 X))) (open_tt A2 (typ_label X (open_tt A2 X)))) as [h | n].
  { unfold wsum. rewrite (wt_mu_env E A1 X La1 ltac:(auto)), (wt_mu_env E A2 X La2 ltac:(auto)). lia. }
  - left. apply (proj2 (sub_mu_iff E A1 A2 X Fr)). auto.
  - right. intro Hs. apply (proj1 (sub_mu_iff E A1 A2 X Fr)) in Hs. tauto.
Defined.

Definition is_fvar_dec (X : atom) (B : typ) : {B = typ_fvar X} + {B <> typ_fvar X}.
Proof.
  destruct B; try (right; discriminate).
  destruct (a == X).
  - subst. left; reflexivity.
  - right. intro H. inversion H. congruence.
Defined.

Definition is_top_dec (B : typ) : {B = typ_top} + {B <> typ_top}.
Proof. destruct B; try (right; discriminate); left; reflexivity. Defined.

Lemma dec_fvar : forall E X B, wf_env E -> X `in` tvars E -> B <> typ_top ->
  IHT E (typ_fvar X) B -> DEC E (typ_fvar X) B.
Proof.
  intros E X B hE hX hB IH. unfold IHT in IH.
  destruct (is_fvar_dec X B) as [e | ne].
  - subst. left. apply sa_fvar; auto. rewrite WF_iff_Wd. simpl. auto.
  - remember (sbound X E) as o eqn:Ho. destruct o as [U | ].
    + assert (binds X (bind_sub U) E) as Hb by (apply sbound_sound; auto).
      pose proof (phiE_binds _ _ _ hE Hb) as Hphi.
      destruct (IH E U B) as [h | n].
      { unfold wsum. simpl. lia. }
      * left. eapply sa_trans_tvar; eauto.
      * right. intro H. inversion H; subst; try (solve [inversion H1]); try congruence.
        match goal with Hb' : binds X (bind_sub ?U') E, Hs' : sub E ?U' B |- _ =>
          assert (U' = U) by (assert (bind_sub U' = bind_sub U) by (eapply binds_unique; eauto using wf_env_uniq); congruence);
          subst; apply n; auto
        end.
    + exfalso. destruct (sbound_exists X E (wf_env_uniq _ hE) hX) as [U HU]. congruence.
Defined.

(* ---------- part 15 ---------- *)

Definition FieldsOK (E : env) (A1 A2 : typ) : Prop :=
  forall i t1 t2, Tlookup i A1 = Some t1 -> Tlookup i A2 = Some t2 -> sub E t1 t2.

Lemma dec_fields : forall E A1 A2, IHT E A1 A2 -> forall A2', rcd_struct A2' ->
  wt (phiE E) rho0 A2' <= wt (phiE E) rho0 A2 -> {FieldsOK E A1 A2'} + {~ FieldsOK E A1 A2'}.
Proof.
  intros E A1 A2 Hd A2'. unfold IHT in Hd.
  ind_typ A2'; intros Hs Hle; try (exfalso; inversion Hs; fail).
  - left. intros i t1 t2 L1 L2. simpl in L2. discriminate.
  - assert (rcd_struct T2) as Hr by (inversion Hs; auto).
    assert (j `notin` collectLabel T2) as Hn by (inversion Hs; auto).
    simpl in Hle.
    assert (forall i t, Tlookup i T2 = Some t -> i <> j) as Hne.
    { intros i t Hl Hij. subst. apply Tlookup_label in Hl. contradiction. }
    destruct (IH2 Hr ltac:(simpl in *; lia)) as [hr | nr].
    + destruct (Tlookup j A1) as [t1 | ] eqn:Hl1.
      * assert (wt (phiE E) rho0 t1 < wt (phiE E) rho0 A1) by (eapply wt_lookup_lt; eauto).
        destruct (Hd E t1 T1) as [hs | ns]; [unfold wsum; simpl in *; lia | | ].
        -- left. intros i t1' t2 L1 L2. simpl in L2. destruct (j == i).
           ++ subst. inversion L2; subst. rewrite Hl1 in L1. inversion L1; subst. auto.
           ++ apply hr with (i := i); auto.
        -- right. intro Hok. apply ns. apply Hok with (i := j); auto. simpl. destruct (j == j); [reflexivity | congruence].
      * left. intros i t1' t2 L1 L2. simpl in L2. destruct (j == i).
        -- subst. rewrite Hl1 in L1. discriminate.
        -- apply hr with (i := i); auto.
    + right. intro Hok. apply nr. intros i t1 t2 L1 L2. apply Hok with (i := i); auto.
      simpl. destruct (j == i); [ | auto]. exfalso. subst. apply (Hne i t2); auto.
Defined.

Lemma dec_rcd : forall E A1 A2, wf_env E -> rt_type A1 -> rt_type A2 ->
  Wd (tvars E) 0 A1 -> Wd (tvars E) 0 A2 -> IHT E A1 A2 -> DEC E A1 A2.
Proof.
  intros E A1 A2 hE R1 R2 W1 W2 IH.
  assert (rcd_struct A2) as S2 by (eapply Wd_rcd_struct; eauto).
  assert (WF E A1) as WF1 by (rewrite WF_iff_Wd; auto).
  assert (WF E A2) as WF2 by (rewrite WF_iff_Wd; auto).
  destruct (AtomSetImpl.subset (collectLabel A2) (collectLabel A1)) eqn:Hsub.
  - apply AtomSetImpl.subset_2 in Hsub.
    destruct (dec_fields E A1 A2 IH A2 S2 (le_n _)) as [hf | nf].
    + left. apply sa_rcd; auto.
    + right. intro H. inversion H; subst; try (solve [inversion R1]); try (solve [inversion R2]). apply nf; auto.
  - right. intro H. inversion H; subst; try (solve [inversion R1]); try (solve [inversion R2]).
    match goal with Hl : collectLabel A2 [<=] collectLabel A1 |- _ => apply AtomSetImpl.subset_1 in Hl; congruence end.
Defined.

(* ---------- part 16 ---------- *)

Ltac mm := solve [right; intro Hs; inversion Hs; subst; kill_rt; try discriminate].

Lemma dec_main : forall n E A B, wsum E A B < n -> DEC E A B.
Proof.
  induction n as [ | n IHn]; intros E A B Hn; [lia | ].
  assert (IHE : IHT E A B) by (intros E' A' B' Hlt; apply IHn; unfold IHT in *; lia).
  destruct (wf_env_dec E) as [hE | hE]; [ | right; intro Hs; apply hE; eapply sub_wf_env; eauto].
  destruct (Wd_dec A (tvars E) 0) as [hA | hA]; [ | right; intro Hs; apply hA; apply sub_Wd in Hs; tauto].
  destruct (Wd_dec B (tvars E) 0) as [hB | hB]; [ | right; intro Hs; apply hB; apply sub_Wd in Hs; tauto].
  destruct (is_top_dec B) as [eB | nB].
  - subst. left. apply sa_top; auto. rewrite WF_iff_Wd; auto.
  - destruct A as [ | | m | X | A1 A2 | S1 T1 | A1 | l A1 | | i A1 A2].
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      left. constructor; auto.
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
    + exfalso. simpl in hA. lia.
    + exact (dec_fvar E X B hE hA nB IHE).
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      apply dec_arrow; exact IHE.
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      apply dec_all; auto.
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      apply dec_mu; auto.
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      apply dec_label; auto.
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      * apply dec_rcd; auto; constructor.
      * apply dec_rcd; auto; constructor.
    + destruct B as [ | | m' | Y | B1 B2 | U1 U2 | B1 | l' B1 | | k B1 B2]; try (exfalso; apply nB; reflexivity); try mm.
      * apply dec_rcd; auto; constructor.
      * apply dec_rcd; auto; constructor.
Defined.

Set Implicit Arguments.

Theorem decidability : forall A B E,
{sub E A B} + {~ sub E A B}.
Proof.
  intros A B E. apply (dec_main (S (wsum E A B))). lia.
Qed.
