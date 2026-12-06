Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Export LinearRule.

Inductive binding : Set :=
  | bind_sub : binding
  | bind_typ : typ -> binding.

Definition env := list (atom * binding).

Notation empty := (@nil (atom * binding)).

Inductive WFS : env -> typ -> Prop :=
| WFS_top : forall E, WFS E typ_top
| WFS_nat : forall E, WFS E typ_nat
| WFS_fvar : forall X E ,
    binds X (bind_sub) E ->
    WFS E (typ_fvar X)
| WFS_arrow : forall E A B,
    WFS E A ->
    WFS E B ->
    WFS E (typ_arrow A B)
| WFS_rec : forall L E A,


      (forall  X , X \notin L ->
        WFS (X ~ bind_sub ++ E) (open_tt A X)) ->
      WFS E (typ_mu A).

Inductive wf_env : env -> Prop :=
  | wf_env_empty :
      wf_env empty
  | wf_env_sub : forall (E : env) (X : atom) ,
      wf_env E ->
      X \notin dom E ->
      wf_env (X ~ bind_sub ++ E)
  | wf_env_typ : forall (E : env) (x : atom) (T : typ),
      wf_env E ->
      WFS E T ->
      x `notin` dom E ->
      wf_env (x ~ bind_typ T ++ E).

Inductive sub_amber2: env -> typ -> typ -> Prop :=
| sam2_nat: forall E,
    wf_env E ->
    sub_amber2 E typ_nat typ_nat
| sam2_top: forall E A,
    WFS E A ->
    wf_env E ->
    sub_amber2 E A typ_top
| sam2_fvar: forall E X,
    binds X (bind_sub) E ->
    wf_env E ->
    sub_amber2 E (typ_fvar X) (typ_fvar X)
| sam2_arrow: forall E A1 A2 B1 B2,
    sub_amber2 E B1 A1 ->
    sub_amber2 E A2 B2 ->
    sub_amber2 E (typ_arrow A1 A2) (typ_arrow B1 B2)
| sam2_rec: forall E A B L,
    (forall X , X \notin L ->
                sub_amber2 (X ~ bind_sub ++ E) (open_tt A X) (open_tt B X)) ->
    (forall X , X \notin L ->
                posvar Pos X (typ_mu A) (typ_mu B)) ->
    sub_amber2 E (typ_mu A) (typ_mu B)
.

Definition drop_im b :=
  match b with
  | Rules.bind_sub _ => bind_sub
  | Rules.bind_typ t => bind_typ t
  end.


(* ------------------------------------------------------------------ *)
(* Infrastructure *)

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_nat => typ_nat
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else T
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_mu T => typ_mu (subst_tt Z U T)
  end.

Lemma subst_tt_fresh : forall Z U T,
  Z \notin fv_tt T -> subst_tt Z U T = T.
Proof.
  induction T; simpl; intros; auto.
  - destruct (a == Z); subst; auto. fsetdec.
  - rewrite IHT; auto.
  - rewrite IHT1, IHT2; auto.
Qed.

Lemma subst_tt_open_tt_rec_var : forall T Z Y X k,
  X <> Z ->
  subst_tt Z (typ_fvar Y) (open_tt_rec k (typ_fvar X) T) =
  open_tt_rec k (typ_fvar X) (subst_tt Z (typ_fvar Y) T).
Proof.
  induction T; simpl; intros; auto.
  - destruct (k == n); simpl; auto.
    destruct (X == Z); subst; auto. congruence.
  - destruct (a == Z); simpl; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_tt_intro_rec : forall T X Y k,
  X \notin fv_tt T ->
  open_tt_rec k (typ_fvar Y) T = subst_tt X (typ_fvar Y) (open_tt_rec k (typ_fvar X) T).
Proof.
  induction T; simpl; intros; auto.
  - destruct (k == n); simpl; auto.
    destruct (X == X); congruence.
  - destruct (a == X); subst; auto. fsetdec.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_tt_intro : forall T (X Y : atom),
  X \notin fv_tt T ->
  open_tt T Y = subst_tt X (typ_fvar Y) (open_tt T X).
Proof.
  intros. apply subst_tt_intro_rec; auto.
Qed.

Lemma subst_tt_open_var : forall T Z Y (X : atom),
  X <> Z ->
  subst_tt Z (typ_fvar Y) (open_tt T X) = open_tt (subst_tt Z (typ_fvar Y) T) X.
Proof.
  intros. apply subst_tt_open_tt_rec_var; auto.
Qed.

Lemma type_subst_var : forall T Z Y,
  type T -> type (subst_tt Z (typ_fvar Y) T).
Proof.
  induction 1; simpl.
  - constructor.
  - constructor.
  - match goal with |- type (if ?a == ?b then _ else _) => destruct (a == b) end;
      constructor.
  - constructor; auto.
  - apply type_mu with (L := L \u {{Z}}). intros.
    rewrite <- subst_tt_open_var; auto.
Qed.

Lemma notin_fv_subst_var : forall T Z X Y,
  Z \notin fv_tt T -> Z <> Y -> Z \notin fv_tt (subst_tt X (typ_fvar Y) T).
Proof.
  induction T; simpl; intros; auto.
  destruct (a == X); simpl; auto.
Qed.

Lemma fv_open_upper : forall T k U,
  fv_tt (open_tt_rec k U T) [<=] fv_tt T \u fv_tt U.
Proof.
  induction T; simpl; intros; try fsetdec.
  - destruct (k == n); simpl; fsetdec.
  - specialize (IHT (S k) U). fsetdec.
  - specialize (IHT1 k U). specialize (IHT2 k U). fsetdec.
Qed.

Lemma fv_open_lower : forall T k U,
  fv_tt T [<=] fv_tt (open_tt_rec k U T).
Proof.
  induction T; simpl; intros; try fsetdec.
  - specialize (IHT (S k) U). fsetdec.
  - specialize (IHT1 k U). specialize (IHT2 k U). fsetdec.
Qed.

Lemma open_tt_rec_inj : forall A B X k,
  X \notin fv_tt A -> X \notin fv_tt B ->
  open_tt_rec k (typ_fvar X) A = open_tt_rec k (typ_fvar X) B -> A = B.
Proof.
  induction A; destruct B; simpl; intros; auto;
    repeat match goal with
           | H : context [?a == ?b] |- _ => destruct (a == b); subst
           end;
    try discriminate; try solve [inversion H1; subst; auto];
    try solve [inversion H1; subst; fsetdec].
  - inversion H1. f_equal. eapply IHA; eauto.
  - inversion H1. f_equal; eauto.
Qed.

Lemma open_tt_inj : forall A B (X : atom),
  X \notin fv_tt A -> X \notin fv_tt B ->
  open_tt A X = open_tt B X -> A = B.
Proof.
  intros. eapply open_tt_rec_inj; eauto.
Qed.

Lemma typ_eq_dec : forall (A B : typ), {A = B} + {A <> B}.
Proof.
  decide equality; first [apply Nat.eq_dec | apply eq_dec].
Qed.


(* ------------------------------------------------------------------ *)
(* Environments *)

Lemma binds_drop : forall X m (E : Rules.env),
  binds X (Rules.bind_sub m) E -> binds X bind_sub (map drop_im E).
Proof.
  intros. apply binds_map with (f := drop_im) in H. auto.
Qed.

Lemma binds_undrop : forall X (E : Rules.env),
  binds X bind_sub (map drop_im E) -> exists m, binds X (Rules.bind_sub m) E.
Proof.
  induction E as [|[Y b] E]; simpl; intros.
  - inversion H.
  - destruct H as [H|H].
    + inversion H; subst. destruct b; simpl in *; try discriminate.
      exists i. left. auto.
    + destruct IHE as [m Hm]; auto. exists m. right. auto.
Qed.

Lemma WFS_drop : forall E A,
  Rules.WFS E A -> WFS (map drop_im E) A.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - apply WFS_fvar. eapply binds_drop; eauto.
  - constructor; auto.
  - apply WFS_rec with (L := L). intros. apply H0 in H1. auto.
Qed.

Lemma wf_drop : forall E,
  Rules.wf_env E -> wf_env (map drop_im E).
Proof.
  induction 1; simpl_env.
  - constructor.
  - apply wf_env_sub; auto.
  - apply wf_env_typ; auto. apply WFS_drop; auto.
Qed.

Lemma WFS_undrop : forall E' A,
  WFS E' A -> forall E, E' = map drop_im E -> Rules.WFS E A.
Proof.
  induction 1; intros; subst.
  - constructor.
  - constructor.
  - destruct (binds_undrop _ _ H) as [m Hm]. eapply Rules.WFS_fvar; eauto.
  - constructor; auto.
  - apply Rules.WFS_rec with (L := L) (im := Pos). intros.
    apply H0; auto.
Qed.

Lemma wf_env_uniq : forall E, Rules.wf_env E -> uniq E.
Proof.
  induction 1; auto.
Qed.

Lemma WFS_type : forall E A, Rules.WFS E A -> type A.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor.
  - constructor; auto.
  - apply type_mu with (L := L). auto.
Qed.

Lemma WFS_fv : forall E A, Rules.WFS E A ->
  forall X, X \in fv_tt A -> exists m, binds X (Rules.bind_sub m) E.
Proof.
  induction 1; simpl; intros.
  - fsetdec.
  - fsetdec.
  - assert (X0 = X) by fsetdec. subst. eauto.
  - destruct (AtomSetProperties.In_dec X (fv_tt A)); auto.
    apply IHWFS2. fsetdec.
  - pick fresh Y for (L \u {{X}}).
    destruct (H0 Y ltac:(auto) X) as [m Hm].
    + unfold open_tt. apply fv_open_lower. auto.
    + exists m. analyze_binds Hm.
Qed.

(* ------------------------------------------------------------------ *)
(* Modes *)

Definition rel (im mX : IsoMode) : IsoMode :=
  match im, mX with
  | Pos, Pos => Pos
  | Neg, Neg => Pos
  | _, _ => Neg
  end.

Lemma rel_flip : forall im mX, rel (flip_im im) mX = flip_im (rel im mX).
Proof. destruct im, mX; auto. Qed.

Lemma rel_same : forall im, rel im im = Pos.
Proof. destruct im; auto. Qed.

(* ------------------------------------------------------------------ *)
(* posvar renaming *)

Lemma posvar_rename : forall m Z A B,
  posvar m Z A B -> forall X Y,
  Y \notin fv_tt A \u fv_tt B \u {{Z}} ->
  posvar m (if Z == X then Y else Z) (subst_tt X (typ_fvar Y) A) (subst_tt X (typ_fvar Y) B).
Proof.
  induction 1; intros; simpl.
  - constructor.
  - apply pos_top. apply type_subst_var; auto.
  - apply pos_top_flip. apply type_subst_var; auto.
  - destruct (X == X0); constructor.
  - simpl in H0.
    destruct (X == X0); destruct (Y == X0); subst; try congruence;
      apply pos_fvar_y; fsetdec.
  - simpl in H1. apply pos_arrow.
    + apply IHposvar1. fsetdec.
    + apply IHposvar2. fsetdec.
  - simpl in H3.
    apply pos_rec with (L := L \u {{X0}} \u {{Y}} \u {{X}} \u fv_tt A \u fv_tt B).
    + intros W HW.
      rewrite <- !subst_tt_open_var by fsetdec.
      apply H0; [fsetdec|].
      unfold open_tt.
      pose proof (fv_open_upper A 0 W). pose proof (fv_open_upper B 0 W).
      simpl in *. fsetdec.
    + intros W HW.
      rewrite <- !subst_tt_open_var by fsetdec.
      assert (Hw : W = (if W == X0 then Y else W)).
      { destruct (W == X0); subst; auto. fsetdec. }
      rewrite Hw at 1.
      apply H2; [fsetdec|].
      unfold open_tt.
      pose proof (fv_open_upper A 0 W). pose proof (fv_open_upper B 0 W).
      simpl in *. fsetdec.
  - simpl in H1.
    apply pos_rec_t with (L := L \u {{X0}} \u {{X}}).
    + destruct (X == X0).
      * subst. rewrite subst_tt_fresh by auto. fsetdec.
      * apply notin_fv_subst_var; [auto | fsetdec].
    + intros W HW.
      rewrite <- subst_tt_open_var by fsetdec.
      apply type_subst_var. apply H0. fsetdec.
Qed.

Lemma posvar_rename_open : forall m Z A B (X0 X : atom),
  X0 \notin fv_tt A \u fv_tt B ->
  X \notin fv_tt A \u fv_tt B \u {{Z}} \u {{X0}} ->
  posvar m Z (open_tt A X0) (open_tt B X0) ->
  posvar m (if Z == X0 then X else Z) (open_tt A X) (open_tt B X).
Proof.
  intros.
  rewrite (subst_tt_intro A X0 X) by fsetdec.
  rewrite (subst_tt_intro B X0 X) by fsetdec.
  apply posvar_rename; auto.
  unfold open_tt.
  pose proof (fv_open_upper A 0 X0). pose proof (fv_open_upper B 0 X0).
  simpl in *. fsetdec.
Qed.

Lemma posvar_rename_same : forall m Z A B (X0 X : atom),
  X0 \notin fv_tt A \u fv_tt B \u {{Z}} ->
  X \notin fv_tt A \u fv_tt B \u {{Z}} \u {{X0}} ->
  posvar m Z (open_tt A X0) (open_tt B X0) ->
  posvar m Z (open_tt A X) (open_tt B X).
Proof.
  intros.
  apply posvar_rename_open with (X := X) in H1; [|fsetdec|fsetdec].
  destruct (Z == X0); subst; auto. fsetdec.
Qed.

Lemma posvar_rename_bound : forall m A B (X0 X : atom),
  X0 \notin fv_tt A \u fv_tt B ->
  X \notin fv_tt A \u fv_tt B \u {{X0}} ->
  posvar m X0 (open_tt A X0) (open_tt B X0) ->
  posvar m X (open_tt A X) (open_tt B X).
Proof.
  intros.
  apply posvar_rename_open with (X := X) in H1; [|fsetdec|fsetdec].
  destruct (X0 == X0); congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Properties of Sub *)

Lemma sub_regular : forall im cm evs E A B,
  Sub im cm evs E A B ->
  Rules.wf_env E /\ Rules.WFS E A /\ Rules.WFS E B.
Proof.
  induction 1; intros.
  - repeat split; auto; constructor.
  - repeat split; auto; constructor.
  - repeat split; auto; constructor.
  - repeat split; auto; econstructor; eauto.
  - repeat split; auto; econstructor; eauto.
  - destruct IHSub1 as [? [? ?]]. destruct IHSub2 as [? [? ?]].
    repeat split; auto; constructor; auto.
  - pick fresh X for L.
    destruct (H0 X ltac:(auto)) as [Hwf _].
    inversion Hwf; subst.
    repeat split; auto.
    + apply Rules.WFS_rec with (L := L) (im := im). intros. apply H0; auto.
    + apply Rules.WFS_rec with (L := L) (im := im). intros. apply H0; auto.
  - pick fresh X for L.
    destruct (H0 X ltac:(auto)) as [Hwf _].
    inversion Hwf; subst.
    repeat split; auto.
    + apply Rules.WFS_rec with (L := L) (im := im). intros. apply H0; auto.
    + apply Rules.WFS_rec with (L := L) (im := im). intros. apply H0; auto.
  - pick fresh X for L.
    destruct (H0 X ltac:(auto)) as [Hwf _].
    inversion Hwf; subst.
    repeat split; auto.
    + apply Rules.WFS_rec with (L := L) (im := im). intros. apply H0; auto.
    + apply Rules.WFS_rec with (L := L) (im := im). intros. apply H0; auto.
  - auto.
Qed.

Lemma compose_eq : forall cm1 cm2 evs1 evs2,
  compose_cm cm1 cm2 evs1 evs2 = Some Eq -> cm1 = Eq /\ cm2 = Eq.
Proof.
  destruct cm1, cm2; simpl; intros; try discriminate;
    try (destruct (AtomSetImpl.is_empty _); discriminate); auto.
Qed.

Lemma sub_eq : forall im cm evs E A B,
  Sub im cm evs E A B -> cm = Eq -> A = B.
Proof.
  induction 1; intros; subst; try discriminate; auto.
  - apply compose_eq in H1. destruct H1; subst. f_equal; auto. symmetry; auto.
  - pick fresh X for (L \u fv_tt A1 \u fv_tt A2).
    f_equal. eapply open_tt_inj with (X := X); auto.
  - pick fresh X for (L \u fv_tt A1 \u fv_tt A2).
    f_equal. eapply open_tt_inj with (X := X); auto.
Qed.

Lemma sub_lt_empty : forall im cm evs E A B,
  Sub im cm evs E A B -> cm = Lt -> evs [=] {}.
Proof.
  induction 1; intros; subst; try discriminate; try fsetdec.
  - destruct cm1, cm2; simpl in H1.
    + rewrite IHSub1, IHSub2; auto. fsetdec.
    + destruct (AtomSetImpl.is_empty evs2) eqn:He; try discriminate.
      apply AtomSetImpl.is_empty_2 in He.
      rewrite IHSub1; auto. intro Z. split; intros HZ; [|fsetdec].
      apply AtomSetImpl.union_1 in HZ. destruct HZ as [HZ|HZ]; [fsetdec|].
      exfalso. apply (He Z). auto.
    + destruct (AtomSetImpl.is_empty evs1) eqn:He; try discriminate.
      apply AtomSetImpl.is_empty_2 in He.
      rewrite IHSub2; auto. intro Z. split; intros HZ; [|fsetdec].
      apply AtomSetImpl.union_1 in HZ. destruct HZ as [HZ|HZ]; [|fsetdec].
      exfalso. apply (He Z). auto.
    + inversion H1.
  - pick fresh X for L. eapply H0; eauto.
  - rewrite <- H0. auto.
Qed.

Lemma sub_evs_fv : forall im cm evs E A B,
  Sub im cm evs E A B -> evs [<=] fv_tt A \u fv_tt B.
Proof.
  induction 1; simpl; intros; try fsetdec.
  - pick fresh X for (L \u evs \u fv_tt A1 \u fv_tt A2).
    specialize (H0 X ltac:(auto)).
    pose proof (fv_open_upper A1 0 X). pose proof (fv_open_upper A2 0 X).
    unfold open_tt in *. simpl in *. fsetdec.
  - pick fresh X for (L \u evs \u fv_tt A1 \u fv_tt A2).
    specialize (H0 X ltac:(auto)).
    pose proof (fv_open_upper A1 0 X). pose proof (fv_open_upper A2 0 X).
    unfold open_tt in *. simpl in *. fsetdec.
  - pick fresh X for (L \u evs \u fv_tt A1 \u fv_tt A2).
    specialize (H0 X ltac:(auto)).
    pose proof (fv_open_upper A1 0 X). pose proof (fv_open_upper A2 0 X).
    unfold open_tt in *. simpl in *. fsetdec.
Qed.

Lemma sub_evs_bound : forall im cm evs E A B,
  Sub im cm evs E A B ->
  forall Z, Z \in evs -> exists m, binds Z (Rules.bind_sub m) E.
Proof.
  intros. apply sub_evs_fv in H as Hfv. apply sub_regular in H as [_ [HA HB]].
  apply Hfv in H0.
  destruct (AtomSetProperties.In_dec Z (fv_tt A)).
  - eapply WFS_fv; [exact HA|]; auto.
  - eapply WFS_fv; [exact HB|]. fsetdec.
Qed.

Definition PV (X : atom) (m im : IsoMode) (E : Rules.env) : Prop :=
  (exists mX, binds X (Rules.bind_sub mX) E /\ m = rel im mX) \/ X \notin dom E.

Lemma PV_flip : forall X m im E,
  PV X m im E -> PV X (flip_im m) (flip_im im) E.
Proof.
  unfold PV. intros. destruct H as [[mX [? ?]]|?]; auto.
  left. exists mX. split; auto. subst. rewrite rel_flip. auto.
Qed.

Lemma PV_weaken : forall X m im E Y im',
  X <> Y -> PV X m im E -> PV X m im (Y ~ Rules.bind_sub im' ++ E).
Proof.
  unfold PV. intros. destruct H0 as [[mX [? ?]]|?].
  - left. exists mX. split; auto.
  - right. simpl. fsetdec.
Qed.

Lemma sub_posvar : forall im cm evs E A B,
  Sub im cm evs E A B ->
  forall X m, X \notin evs -> PV X m im E -> posvar m X A B.
Proof.
  induction 1; intros.
  - constructor.
  - apply pos_top. constructor.
  - apply pos_top. eapply WFS_type; eauto.
  - destruct (X0 == X); subst.
    + destruct H2 as [[mX [? ?]]|?].
      * assert (Rules.bind_sub mX = Rules.bind_sub im).
        { eapply binds_unique; eauto. apply wf_env_uniq; auto. }
        inversion H4; subst. rewrite rel_same. constructor.
      * exfalso. apply H2. eapply binds_In; eauto.
    + constructor. auto.
  - constructor. fsetdec.
  - apply pos_arrow.
    + apply IHSub1; [fsetdec|]. apply PV_flip. auto.
    + apply IHSub2; [fsetdec|]. auto.
  - apply pos_rec with (L := L \u evs \u dom E).
    + intros Y HY. apply H0; [fsetdec|fsetdec|].
      apply PV_weaken; auto.
    + intros Y HY. apply H0; [fsetdec|fsetdec|].
      left. exists im. split; auto. rewrite rel_same. auto.
  - apply pos_rec with (L := L \u evs \u dom E).
    + intros Y HY. apply H0; [fsetdec|fsetdec|].
      apply PV_weaken; auto.
    + intros Y HY. apply H0; [fsetdec|fsetdec|].
      left. exists im. split; auto. rewrite rel_same. auto.
  - assert (A1 = A2).
    { pick fresh Y for (L \u fv_tt A1 \u fv_tt A2).
      eapply open_tt_inj with (X := Y); auto.
      eapply sub_eq; eauto. }
    subst.
    apply pos_rec_t with (L := L); [fsetdec|].
    intros Y HY.
    destruct (sub_regular _ _ _ _ _ _ (H Y ltac:(fsetdec))) as [_ [? _]].
    eapply WFS_type; eauto.
  - apply IHSub; auto. rewrite H0. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Soundness *)

Lemma sub_sound : forall im cm evs E A B,
  Sub im cm evs E A B ->
  sub_amber2 (map drop_im E) A B.
Proof.
  induction 1.
  - constructor. apply wf_drop; auto.
  - constructor; [constructor|]. apply wf_drop; auto.
  - constructor; [apply WFS_drop; auto|]. apply wf_drop; auto.
  - constructor; [eapply binds_drop; eauto|]. apply wf_drop; auto.
  - constructor; [eapply binds_drop; eauto|]. apply wf_drop; auto.
  - constructor; auto.
  - apply sam2_rec with (L := L \u evs \u dom E).
    + intros. apply H0; auto.
    + intros. eapply sub_posvar.
      * apply Sa_rec_lt with (L := L); eauto.
      * fsetdec.
      * right. fsetdec.
  - apply sam2_rec with (L := L \u evs \u dom E).
    + intros. apply H0; auto.
    + intros. eapply sub_posvar.
      * apply Sa_rec_eq_notin with (L := L); eauto.
      * fsetdec.
      * right. fsetdec.
  - apply sam2_rec with (L := L \u evs \u fv_tt A1 \u dom E).
    + intros. apply H0; auto.
    + intros. eapply sub_posvar.
      * apply Sa_rec_eq_in with (L := L); eauto.
      * fsetdec.
      * right. fsetdec.
  - auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Completeness *)

Lemma sam2_regular : forall E A B,
  sub_amber2 E A B -> wf_env E /\ WFS E A /\ WFS E B.
Proof.
  induction 1.
  - repeat split; auto; constructor.
  - repeat split; auto; constructor.
  - repeat split; auto; constructor; auto.
  - destruct IHsub_amber2_1 as [? [? ?]]. destruct IHsub_amber2_2 as [? [? ?]].
    repeat split; auto; constructor; auto.
  - pick fresh X for L.
    destruct (H0 X ltac:(auto)) as [Hwf _].
    inversion Hwf; subst.
    repeat split; auto.
    + apply WFS_rec with (L := L). intros. apply H0; auto.
    + apply WFS_rec with (L := L). intros. apply H0; auto.
Qed.

Definition evs_char im evs E A B : Prop :=
  forall Z mZ, binds Z (Rules.bind_sub mZ) E -> posvar (rel im mZ) Z A B -> Z \notin evs.

Lemma binds_tail_sub : forall Z b (X : atom) b' (E : Rules.env),
  binds Z b (X ~ b' ++ E) -> Z <> X -> binds Z b E.
Proof.
  intros. analyze_binds H.
Qed.

Lemma uniform_dir : forall im E A B (X X0 : atom) cmX cm0 evsX evs0,
  X \notin fv_tt A \u fv_tt B \u dom E ->
  X0 \notin fv_tt A \u fv_tt B \u dom E ->
  X <> X0 ->
  Sub im cmX evsX (X ~ Rules.bind_sub im ++ E) (open_tt A X) (open_tt B X) ->
  Sub im cm0 evs0 (X0 ~ Rules.bind_sub im ++ E) (open_tt A X0) (open_tt B X0) ->
  evs_char im evs0 (X0 ~ Rules.bind_sub im ++ E) (open_tt A X0) (open_tt B X0) ->
  forall Z, Z \in evs0 -> Z <> X0 -> Z \in evsX.
Proof.
  intros.
  destruct (sub_evs_bound _ _ _ _ _ _ H3 Z H5) as [mZ HZ].
  assert (HZE : binds Z (Rules.bind_sub mZ) E).
  { analyze_binds HZ. }
  assert (Z <> X).
  { intro; subst. apply H. apply binds_In in HZE. fsetdec. }
  destruct (AtomSetProperties.In_dec Z evsX) as [|Hn]; auto.
  exfalso.
  eapply sub_posvar with (X := Z) (m := rel im mZ) in H2; auto.
  2: { left. exists mZ. split; auto. }
  apply posvar_rename_same with (X := X0) in H2; [|fsetdec|fsetdec].
  eapply H4 in H2; eauto.
Qed.

Lemma bound_dir : forall im E A B (X X0 : atom) cmX cm0 evsX evs0,
  X \notin fv_tt A \u fv_tt B \u dom E ->
  X0 \notin fv_tt A \u fv_tt B \u dom E ->
  X <> X0 ->
  Sub im cmX evsX (X ~ Rules.bind_sub im ++ E) (open_tt A X) (open_tt B X) ->
  Sub im cm0 evs0 (X0 ~ Rules.bind_sub im ++ E) (open_tt A X0) (open_tt B X0) ->
  evs_char im evsX (X ~ Rules.bind_sub im ++ E) (open_tt A X) (open_tt B X) ->
  X0 \notin evs0 -> X \notin evsX.
Proof.
  intros.
  eapply sub_posvar with (X := X0) (m := Pos) in H3; auto.
  2: { left. exists im. split; auto. rewrite rel_same. auto. }
  apply posvar_rename_bound with (X := X) in H3; [|fsetdec|fsetdec].
  apply (H4 X im); auto.
  rewrite rel_same. auto.
Qed.

Lemma evs_open_fv : forall im cm evs E A B (X : atom),
  Sub im cm evs E (open_tt A X) (open_tt B X) ->
  evs [<=] fv_tt A \u fv_tt B \u {{X}}.
Proof.
  intros. apply sub_evs_fv in H.
  pose proof (fv_open_upper A 0 X). pose proof (fv_open_upper B 0 X).
  unfold open_tt in *. simpl in *. fsetdec.
Qed.

Lemma posvar_mu_inv : forall m Z A B,
  posvar m Z (typ_mu A) (typ_mu B) ->
  (exists L, (forall Y, Y \notin L \u {{Z}} -> posvar m Z (open_tt A Y) (open_tt B Y)) /\
             (forall Y, Y \notin L \u {{Z}} -> posvar Pos Y (open_tt A Y) (open_tt B Y)))
  \/ (A = B /\ Z \notin fv_tt A).
Proof.
  intros. inversion H; subst; eauto.
Qed.

Lemma posvar_arrow_inv : forall m Z A1 A2 B1 B2,
  posvar m Z (typ_arrow A1 A2) (typ_arrow B1 B2) ->
  posvar (flip_im m) Z B1 A1 /\ posvar m Z A2 B2.
Proof.
  intros. inversion H; subst; auto.
Qed.

Lemma sub_refl : forall E' A,
  WFS E' A -> forall E im, E' = map drop_im E -> Rules.wf_env E ->
  exists evs, Sub im Eq evs E A A /\ evs_char im evs E A A.
Proof.
  induction 1; intros E0 im HE Hwf; subst; unfold evs_char.
  - exists {}. split; [constructor; auto|]. intros. fsetdec.
  - exists {}. split; [constructor; auto|]. intros. fsetdec.
  - destruct (binds_undrop _ _ H) as [mX HX].
    destruct im, mX.
    + exists {}. split; [apply Sa_fvar_pos; auto|]. intros. fsetdec.
    + exists {{X}}. split; [apply Sa_fvar_neg; auto|].
      intros Z mZ HZ Hp. intro. assert (Z = X) by fsetdec. subst.
      assert (Hu : Rules.bind_sub mZ = Rules.bind_sub _) by (eapply binds_unique; [exact HZ | exact HX | apply wf_env_uniq; auto]).
      inversion Hu; subst. simpl in Hp. inversion Hp; subst. congruence.
    + exists {{X}}. split; [apply Sa_fvar_neg; auto|].
      intros Z mZ HZ Hp. intro. assert (Z = X) by fsetdec. subst.
      assert (Hu : Rules.bind_sub mZ = Rules.bind_sub _) by (eapply binds_unique; [exact HZ | exact HX | apply wf_env_uniq; auto]).
      inversion Hu; subst. simpl in Hp. inversion Hp; subst. congruence.
    + exists {}. split; [apply Sa_fvar_pos; auto|]. intros. fsetdec.
  - destruct (IHWFS1 E0 (flip_im im) eq_refl Hwf) as [evs1 [Hs1 Hc1]].
    destruct (IHWFS2 E0 im eq_refl Hwf) as [evs2 [Hs2 Hc2]].
    exists (evs1 \u evs2). split.
    + eapply Sa_arrow; [exact Hs1|exact Hs2|reflexivity].
    + intros Z mZ HZ Hp. apply posvar_arrow_inv in Hp as [Hp1 Hp2].
      rewrite <- rel_flip in Hp1.
      specialize (Hc1 Z mZ HZ Hp1). specialize (Hc2 Z mZ HZ Hp2). fsetdec.
  - rename E0 into E.
    assert (IH : forall X, X \notin L \u dom E ->
              exists evs, Sub im Eq evs (X ~ Rules.bind_sub im ++ E) (open_tt A X) (open_tt A X)
                          /\ evs_char im evs (X ~ Rules.bind_sub im ++ E) (open_tt A X) (open_tt A X)).
    { intros. apply H0; auto. constructor; auto. }
    pick fresh X0 for (L \u dom E \u fv_tt A).
    destruct (IH X0 ltac:(auto)) as [evs0 [Hs0 Hc0]].
    pose proof (evs_open_fv _ _ _ _ _ _ _ Hs0) as Hfv0.
    destruct (AtomSetProperties.In_dec X0 evs0) as [Hin|Hnin].
    + exists (AtomSetImpl.remove X0 evs0 \u fv_tt A). split.
      * apply Sa_rec_eq_in with (L := L \u dom E \u fv_tt A \u {{X0}}).
        intros X HX.
        destruct (IH X ltac:(auto)) as [evsX [HsX HcX]].
        apply Sa_evs_proper with (evs := evsX); auto.
        assert (HXin : X \in evsX).
        { destruct (AtomSetProperties.In_dec X evsX) as [|Hn]; auto.
          exfalso.
          apply (bound_dir im E A A X0 X Eq Eq evs0 evsX) in Hn; auto; fsetdec. }
        intro Z. destruct (Z == X) as [|HZX]; subst.
        { split; intros; fsetdec. }
        split; intros HZ.
        { destruct (sub_evs_bound _ _ _ _ _ _ HsX Z HZ) as [mZ HZb].
          assert (Z <> X0).
          { intro; subst. apply binds_tail_sub in HZb; auto.
            apply binds_In in HZb. fsetdec. }
          assert (Z \in evs0).
          { apply (uniform_dir im E A A X0 X Eq Eq evs0 evsX); auto; fsetdec. }
          fsetdec. }
        { assert (Z \in evs0 /\ Z <> X0) as [? ?] by (split; fsetdec).
          apply (uniform_dir im E A A X X0 Eq Eq evsX evs0); auto; fsetdec. }
      * intros Z mZ HZ Hp.
        apply posvar_mu_inv in Hp as [[L' [Hp1 Hp2]]|[_ Hp]].
        { exfalso.
          pick fresh Y for (L' \u {{Z}} \u fv_tt A \u {{X0}}).
          specialize (Hp2 Y ltac:(auto)).
          apply posvar_rename_bound with (X := X0) in Hp2; [|fsetdec|fsetdec].
          apply (Hc0 X0 im) in Hin; auto.
          rewrite rel_same. auto. }
        { fsetdec. }
    + exists (AtomSetImpl.remove X0 evs0). split.
      * apply Sa_rec_eq_notin with (L := L \u dom E \u fv_tt A \u {{X0}}).
        intros X HX.
        destruct (IH X ltac:(auto)) as [evsX [HsX HcX]].
        apply Sa_evs_proper with (evs := evsX); auto.
        assert (HXin : X \notin evsX).
        { apply (bound_dir im E A A X X0 Eq Eq evsX evs0); auto; fsetdec. }
        intro Z. destruct (Z == X) as [|HZX]; subst.
        { split; intros; fsetdec. }
        split; intros HZ.
        { destruct (sub_evs_bound _ _ _ _ _ _ HsX Z HZ) as [mZ HZb].
          assert (Z <> X0).
          { intro; subst. apply binds_tail_sub in HZb; auto.
            apply binds_In in HZb. fsetdec. }
          assert (Z \in evs0).
          { apply (uniform_dir im E A A X0 X Eq Eq evs0 evsX); auto; fsetdec. }
          fsetdec. }
        { assert (Z \in evs0 /\ Z <> X0) as [? ?] by (split; fsetdec).
          apply (uniform_dir im E A A X X0 Eq Eq evsX evs0); auto; fsetdec. }
      * intros Z mZ HZ Hp.
        assert (Z <> X0).
        { intro; subst. apply binds_In in HZ. fsetdec. }
        apply posvar_mu_inv in Hp as [[L' [Hp1 Hp2]]|[_ Hp]].
        { pick fresh Y for (L' \u {{Z}} \u fv_tt A \u {{X0}}).
          specialize (Hp1 Y ltac:(auto)).
          apply posvar_rename_same with (X := X0) in Hp1; [|fsetdec|fsetdec].
          apply (Hc0 Z mZ) in Hp1; [fsetdec|auto]. }
        { fsetdec. }
Qed.

Lemma refl_empty : forall im evs E A,
  Sub im Eq evs E A A -> evs_char im evs E A A ->
  (forall Z mZ, binds Z (Rules.bind_sub mZ) E -> posvar (rel im mZ) Z A A) ->
  AtomSetImpl.is_empty evs = true.
Proof.
  intros. apply AtomSetImpl.is_empty_1. intros Z HZ.
  destruct (sub_evs_bound _ _ _ _ _ _ H Z HZ) as [mZ HZb].
  apply (H0 Z mZ HZb (H1 Z mZ HZb)). auto.
Qed.

Lemma sub_complete_lt : forall E' A B,
  sub_amber2 E' A B -> forall E im, E' = map drop_im E -> Rules.wf_env E ->
  (forall Z mZ, binds Z (Rules.bind_sub mZ) E -> posvar (rel im mZ) Z A B) ->
  A <> B ->
  exists evs, Sub im Lt evs E A B.
Proof.
  induction 1; intros E0 im HE Hwf Hpv Hne; subst.
  - congruence.
  - exists emp. apply Sa_top_lt; auto. eapply WFS_undrop; eauto.
  - congruence.
  - assert (Hpv1 : forall Z mZ, binds Z (Rules.bind_sub mZ) E0 ->
                     posvar (rel (flip_im im) mZ) Z B1 A1).
    { intros. rewrite rel_flip. apply posvar_arrow_inv with (A2 := A2) (B2 := B2). auto. }
    assert (Hpv2 : forall Z mZ, binds Z (Rules.bind_sub mZ) E0 ->
                     posvar (rel im mZ) Z A2 B2).
    { intros. apply posvar_arrow_inv with (A1 := A1) (B1 := B1). auto. }
    destruct (typ_eq_dec B1 A1) as [e1|n1]; destruct (typ_eq_dec A2 B2) as [e2|n2].
    + subst. congruence.
    + subst B1.
      apply sam2_regular in H as [_ [HA1 _]].
      destruct (sub_refl _ _ HA1 E0 (flip_im im) eq_refl Hwf) as [evs1 [Hs1 Hc1]].
      destruct (IHsub_amber2_2 E0 im eq_refl Hwf Hpv2 n2) as [evs2 Hs2].
      exists (evs1 \u evs2). eapply Sa_arrow; [exact Hs1|exact Hs2|].
      simpl. rewrite (refl_empty _ _ _ _ Hs1 Hc1 Hpv1). auto.
    + subst B2.
      apply sam2_regular in H0 as [_ [HA2 _]].
      destruct (sub_refl _ _ HA2 E0 im eq_refl Hwf) as [evs2 [Hs2 Hc2]].
      destruct (IHsub_amber2_1 E0 (flip_im im) eq_refl Hwf Hpv1 n1) as [evs1 Hs1].
      exists (evs1 \u evs2). eapply Sa_arrow; [exact Hs1|exact Hs2|].
      simpl. rewrite (refl_empty _ _ _ _ Hs2 Hc2 Hpv2). auto.
    + destruct (IHsub_amber2_1 E0 (flip_im im) eq_refl Hwf Hpv1 n1) as [evs1 Hs1].
      destruct (IHsub_amber2_2 E0 im eq_refl Hwf Hpv2 n2) as [evs2 Hs2].
      exists (evs1 \u evs2). eapply Sa_arrow; [exact Hs1|exact Hs2|]. reflexivity.
  - rename E0 into E.
    assert (HAB : A <> B) by congruence.
    pick fresh W0 for L.
    destruct (posvar_mu_inv _ _ _ _ (H1 W0 Fr)) as [[L' [_ Hq2]]|[Heq _]];
      [|congruence].
    exists {}.
    apply Sa_rec_lt with (L := L \u L' \u {{W0}} \u dom E \u fv_tt A \u fv_tt B).
    intros X HX.
    assert (Hex : exists evs, Sub im Lt evs (X ~ Rules.bind_sub im ++ E)
                                (open_tt A X) (open_tt B X)).
    { apply H0; auto.
      - constructor; auto.
      - intros Z mZ HZ. destruct (Z == X) as [|HZX].
        + subst.
          assert (Hu : Rules.bind_sub mZ = Rules.bind_sub im).
          { eapply binds_unique; [exact HZ| |].
            - left. auto.
            - apply wf_env_uniq. constructor; auto. }
          inversion Hu; subst. rewrite rel_same. apply Hq2. fsetdec.
        + apply binds_tail_sub in HZ; auto.
          assert (HZE : Z \in dom E) by (eapply binds_In; eauto).
          destruct (posvar_mu_inv _ _ _ _ (Hpv Z mZ HZ)) as [[L'' [Hr1 _]]|[Heq _]];
            [|congruence].
          pick fresh Y for (L'' \u {{Z}} \u fv_tt A \u fv_tt B \u {{X}}).
          apply posvar_rename_same with (X0 := Y); [fsetdec|fsetdec|].
          apply Hr1. fsetdec.
      - intro Heq. apply HAB. eapply open_tt_inj with (X := X); eauto. }
    destruct Hex as [evsX HsX].
    apply Sa_evs_proper with (evs := evsX); auto.
    apply (sub_lt_empty _ _ _ _ _ _ HsX). auto.
Qed.

Theorem pos_esa_sound: forall im cm evs E A B,
  Sub im cm evs E A B ->
  sub_amber2 (map drop_im E) A B.
Proof.
  exact sub_sound.
Qed.

Theorem pos_esa_complete_final: forall A B,
    sub_amber2 nil A B ->
    exists cm evs, Sub Pos cm evs nil A B.
Proof.
  intros A B H.
  destruct (typ_eq_dec A B) as [e|n].
  - subst. apply sam2_regular in H as [_ [HA _]].
    destruct (sub_refl _ _ HA nil Pos eq_refl Rules.wf_env_empty) as [evs [Hs _]].
    exists Eq, evs. exact Hs.
  - destruct (sub_complete_lt _ _ _ H nil Pos eq_refl Rules.wf_env_empty) as [evs Hs].
    + intros Z mZ HZ. inversion HZ.
    + exact n.
    + exists Lt, evs. exact Hs.
Qed.
