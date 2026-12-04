Require Import Metalib.Metatheory.

Require Import Rules.
Require Import Lia.

(** ------------------------------------------------------------ *)
(** Part A: free variables, substitution on types, WFS facts       *)

Fixpoint subst_tt (Z : atom) (P : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_nat => typ_nat
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then P else typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z P T1) (subst_tt Z P T2)
  | typ_mu T1 => typ_mu (subst_tt Z P T1)
  end.

Lemma fv_open_rec_iff : forall A k Y X,
  X <> Y ->
  (X `in` fv_tt (open_tt_rec k (typ_fvar Y) A) <-> X `in` fv_tt A).
Proof.
  induction A; intros k Y X Hne; simpl.
  - split; intro; fsetdec.
  - split; intro; fsetdec.
  - destruct (k === n); simpl; split; intro H; try fsetdec.
  - split; intro H; [ apply singleton_iff in H; subst; auto | auto ].
  - apply IHA; auto.
  - split; intro H.
    + apply union_iff in H; apply union_iff; destruct H as [H|H];
        [left; apply IHA1 in H | right; apply IHA2 in H]; auto.
    + apply union_iff in H; apply union_iff; destruct H as [H|H];
        [left; apply IHA1 | right; apply IHA2]; auto.
Qed.

Lemma fv_open_iff : forall A Y X,
  X <> Y -> (X `in` fv_tt (open_tt A (typ_fvar Y)) <-> X `in` fv_tt A).
Proof. intros; apply fv_open_rec_iff; auto. Qed.

Lemma WFS_fv : forall E T, WFS E T ->
  forall X, X `in` fv_tt T -> exists m, binds X (bind_sub m) E.
Proof.
  induction 1; intros X0 Hin; simpl in Hin; try fsetdec.
  - assert (X0 = X) by fsetdec; subst; eauto.
  - apply union_iff in Hin; destruct Hin; auto.
  - pick fresh Y for (L `union` singleton X0).
    assert (Hin' : X0 `in` fv_tt (open_tt A (typ_fvar Y))).
    { apply fv_open_iff; auto. }
    destruct (H0 Y ltac:(auto) X0 Hin') as [m Hb].
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb].
    + exfalso. subst. fsetdec.
    + eauto.
Qed.

Lemma WFS_env : forall E T, WFS E T ->
  forall E', (forall X m, X `in` fv_tt T -> binds X (bind_sub m) E ->
                exists m', binds X (bind_sub m') E') ->
  WFS E' T.
Proof.
  induction 1; intros E' Hinc.
  - constructor.
  - constructor.
  - destruct (Hinc X im) as [m' Hb]; [simpl; fsetdec | auto |]. econstructor; eauto.
  - constructor.
    + apply IHWFS1. intros. eapply Hinc; [simpl; fsetdec | eauto].
    + apply IHWFS2. intros. eapply Hinc; [simpl; fsetdec | eauto].
  - apply (WFS_rec (L `union` dom E `union` dom E') E' A im).
    intros Y HY.
    apply H0; [auto|].
    intros X m Hin Hb.
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb].
    + subst. exists im. apply binds_cons_iff; auto.
    + destruct (X == Y).
      * subst. exfalso. apply binds_In in Hb. fsetdec.
      * apply fv_open_iff in Hin; [|auto].
        destruct (Hinc X m Hin Hb) as [m' Hb'].
        exists m'. apply binds_cons_iff; right; auto.
Qed.

Lemma WFS_type : forall E T, WFS E T -> type T.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor.
  - constructor; auto.
  - eapply type_mu; eauto.
Qed.

Lemma open_tt_rec_core : forall T j V i U,
  i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Hne H; simpl in *; auto.
  - destruct (j === n); simpl in H.
    + subst. destruct (i === n); [congruence | auto].
    + destruct (i === n); [congruence | auto].
  - f_equal. inversion H. eapply IHT; [| eauto]. lia.
  - inversion H. f_equal; eauto.
Qed.

Lemma open_tt_rec_type : forall T, type T -> forall k U, T = open_tt_rec k U T.
Proof.
  induction 1; intros k U; simpl; auto.
  - f_equal; auto.
  - pick fresh X for L.
    f_equal.
    apply (open_tt_rec_core T 0 (typ_fvar X) (S k) U); auto.
    unfold open_tt in H0. apply H0. auto.
Qed.

Lemma subst_tt_fresh : forall T X P, X `notin` fv_tt T -> subst_tt X P T = T.
Proof.
  induction T; intros X P H; simpl in *; auto.
  - destruct (a == X); [subst; fsetdec | auto].
  - f_equal; auto.
  - f_equal; [apply IHT1 | apply IHT2]; fsetdec.
Qed.

Lemma subst_tt_open_rec : forall T k U X P, type P ->
  subst_tt X P (open_tt_rec k U T) =
  open_tt_rec k (subst_tt X P U) (subst_tt X P T).
Proof.
  induction T; intros k U X P HP; simpl; auto.
  - destruct (k === n); simpl; auto.
  - destruct (a == X); simpl; auto.
    apply open_tt_rec_type; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_tt_open_rec_var : forall T k Y X P, type P -> Y <> X ->
  subst_tt X P (open_tt_rec k (typ_fvar Y) T) =
  open_tt_rec k (typ_fvar Y) (subst_tt X P T).
Proof.
  intros. rewrite subst_tt_open_rec; auto. simpl.
  destruct (Y == X); [congruence | auto].
Qed.

Lemma subst_tt_intro : forall T X P, X `notin` fv_tt T -> type P ->
  open_tt T P = subst_tt X P (open_tt T (typ_fvar X)).
Proof.
  intros. unfold open_tt. rewrite subst_tt_open_rec; auto. simpl.
  destruct (X == X); [| congruence].
  rewrite subst_tt_fresh; auto.
Qed.

Lemma open_tt_rec_inj : forall T1 T2 k X,
  X `notin` fv_tt T1 -> X `notin` fv_tt T2 ->
  open_tt_rec k (typ_fvar X) T1 = open_tt_rec k (typ_fvar X) T2 ->
  T1 = T2.
Proof.
  induction T1; destruct T2; intros k X H1 H2 H; simpl in *;
    repeat match goal with
    | H : context [if ?k === ?n then _ else _] |- _ => destruct (k === n)
    end; simpl in *; try discriminate; try congruence; auto.
  - inversion H; subst. fsetdec.
  - inversion H; subst. fsetdec.
  - inversion H. f_equal. eapply IHT1; eauto.
  - inversion H. f_equal; [eapply IHT1_1 | eapply IHT1_2]; eauto; fsetdec.
Qed.

Lemma type_subst : forall T, type T -> forall X P, type P ->
  type (subst_tt X P T).
Proof.
  induction 1; intros X0 P HP; simpl; try constructor; auto.
  - destruct (X == X0); auto. constructor.
  - apply (type_mu (L `union` singleton X0)).
    intros Y HY.
    unfold open_tt. rewrite <- subst_tt_open_rec_var; auto.
    apply H0; auto.
Qed.

Lemma type_open_mu : forall T, type (typ_mu T) -> type (open_tt T (typ_mu T)).
Proof.
  intros T H. inversion H; subst.
  pick fresh X for (L `union` fv_tt T).
  rewrite (subst_tt_intro T X (typ_mu T)); auto.
  apply type_subst; auto.
Qed.

(** ------------------------------------------------------------ *)
(** Part C: facts about Sub                                        *)

Lemma is_empty_eq : forall s, AtomSetImpl.is_empty s = true <-> s [=] emp.
Proof.
  intro s; split; intro H.
  - apply AtomSetProperties.empty_is_empty_1. apply AtomSetImpl.is_empty_2; auto.
  - apply AtomSetImpl.is_empty_1. apply AtomSetProperties.empty_is_empty_2; auto.
Qed.

Lemma compose_cm_Some_Lt : forall cm1 cm2 evs1 evs2,
  compose_cm cm1 cm2 evs1 evs2 = Some Lt ->
  (cm1 = Lt /\ cm2 = Lt) \/ (cm1 = Eq /\ cm2 = Lt /\ evs1 [=] emp)
  \/ (cm1 = Lt /\ cm2 = Eq /\ evs2 [=] emp).
Proof.
  intros cm1 cm2 evs1 evs2 H; destruct cm1, cm2; simpl in H.
  - left; auto.
  - destruct (AtomSetImpl.is_empty evs2) eqn:E; try discriminate.
    right; right. apply is_empty_eq in E. auto.
  - destruct (AtomSetImpl.is_empty evs1) eqn:E; try discriminate.
    right; left. apply is_empty_eq in E. auto.
  - discriminate.
Qed.

Lemma compose_cm_Some_Eq : forall cm1 cm2 evs1 evs2,
  compose_cm cm1 cm2 evs1 evs2 = Some Eq -> cm1 = Eq /\ cm2 = Eq.
Proof.
  intros cm1 cm2 evs1 evs2 H; destruct cm1, cm2; simpl in H; auto;
    try discriminate.
  - destruct (AtomSetImpl.is_empty evs2); discriminate.
  - destruct (AtomSetImpl.is_empty evs1); discriminate.
Qed.

Lemma compose_cm_empty : forall cm1 cm2 evs1 evs2,
  evs1 [=] emp -> evs2 [=] emp ->
  compose_cm cm1 cm2 evs1 evs2 =
    match cm1, cm2 with Eq, Eq => Some Eq | _, _ => Some Lt end.
Proof.
  intros cm1 cm2 evs1 evs2 H1 H2; destruct cm1, cm2; simpl; auto.
  - replace (AtomSetImpl.is_empty evs2) with true; auto.
    symmetry; apply is_empty_eq; auto.
  - replace (AtomSetImpl.is_empty evs1) with true; auto.
    symmetry; apply is_empty_eq; auto.
Qed.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  induction 1; simpl; auto; constructor; auto.
Qed.

Lemma Sub_wf : forall im cm evs E A B, Sub im cm evs E A B -> wf_env E.
Proof.
  induction 1; auto.
  - pick fresh X for L. specialize (H0 X ltac:(auto)). inversion H0; auto.
  - pick fresh X for L. specialize (H0 X ltac:(auto)). inversion H0; auto.
  - pick fresh X for L. specialize (H0 X ltac:(auto)). inversion H0; auto.
Qed.

Lemma Sub_WFS : forall im cm evs E A B,
  Sub im cm evs E A B -> WFS E A /\ WFS E B.
Proof.
  induction 1.
  - split; constructor.
  - split; constructor.
  - split; [auto | constructor].
  - split; eapply WFS_fvar; eauto.
  - split; eapply WFS_fvar; eauto.
  - split; constructor; tauto.
  - split; eapply WFS_rec; intros X HX; destruct (H0 X HX); eauto.
  - split; eapply WFS_rec; intros X HX; destruct (H0 X HX); eauto.
  - split; eapply WFS_rec; intros X HX; destruct (H0 X HX); eauto.
  - auto.
Qed.

Lemma Sub_type : forall im cm evs E A B,
  Sub im cm evs E A B -> type A /\ type B.
Proof.
  intros. apply Sub_WFS in H. destruct H; split; eapply WFS_type; eauto.
Qed.

Lemma Sub_Lt_evs : forall im cm evs E A B,
  Sub im cm evs E A B -> cm = Lt -> evs [=] emp.
Proof.
  induction 1; intro Hc; try discriminate.
  - reflexivity.
  - subst. match goal with Hx : compose_cm _ _ _ _ = Some Lt |- _ =>
      apply compose_cm_Some_Lt in Hx; destruct Hx as [[Ha Hb] | [[Ha [Hb Hc]] | [Ha [Hb Hc]]]]; subst end.
    + rewrite (IHSub1 eq_refl), (IHSub2 eq_refl). fsetdec.
    + rewrite Hc, (IHSub2 eq_refl). fsetdec.
    + rewrite Hc, (IHSub1 eq_refl). fsetdec.
  - pick fresh X for L. eapply H0; eauto.
  - rewrite <- H0. auto.
Qed.

Lemma Sub_Eq_eq : forall im cm evs E A B,
  Sub im cm evs E A B -> cm = Eq -> A = B.
Proof.
  induction 1; intro Hc; try discriminate; auto.
  - subst. match goal with Hc : compose_cm _ _ _ _ = Some Eq |- _ => apply compose_cm_Some_Eq in Hc; destruct Hc; subst end.
    rewrite (IHSub1 eq_refl), (IHSub2 eq_refl). auto.
  - pick fresh X for (L `union` fv_tt A1 `union` fv_tt A2).
    f_equal. eapply open_tt_rec_inj with (k := 0) (X := X); auto.
    eapply H0; eauto.
  - pick fresh X for (L `union` fv_tt A1 `union` fv_tt A2).
    f_equal. eapply open_tt_rec_inj with (k := 0) (X := X); auto.
    eapply H0; eauto.
Qed.

Lemma Sub_arrow_inv : forall im cm evs E S R,
  Sub im cm evs E S R -> forall T1 T2, R = typ_arrow T1 T2 ->
  exists S1 S2 cm1 evs1 cm2 evs2, S = typ_arrow S1 S2 /\
    Sub (flip_im im) cm1 evs1 E T1 S1 /\ Sub im cm2 evs2 E S2 T2.
Proof.
  induction 1; intros T1' T2' Heq; try discriminate.
  - inversion Heq; subst. eauto 10.
  - eapply IHSub; eauto.
Qed.

Lemma Sub_mu_inv : forall im cm evs E S R,
  Sub im cm evs E S R -> forall T, R = typ_mu T -> exists S', S = typ_mu S'.
Proof.
  induction 1; intros T' Heq; try discriminate.
  - inversion Heq; subst. eauto.
  - inversion Heq; subst. eauto.
  - inversion Heq; subst. eauto.
  - eapply IHSub; eauto.
Qed.

(* flipping all the modes *)

Definition flip_b (b : binding) : binding :=
  match b with
  | bind_sub m => bind_sub (flip_im m)
  | bind_typ T => bind_typ T
  end.

Definition flipE (E : env) : env := map flip_b E.

Lemma flip_flip : forall m, flip_im (flip_im m) = m.
Proof. destruct m; auto. Qed.

Lemma flipE_cons : forall X b E, flipE (X ~ b ++ E) = X ~ flip_b b ++ flipE E.
Proof. intros; reflexivity. Qed.

Lemma WFS_flipE : forall E T, WFS E T -> WFS (flipE E) T.
Proof.
  intros. eapply WFS_env; eauto.
  intros X m Hin Hb. exists (flip_im m).
  apply (binds_map_2 _ _ flip_b) in Hb. exact Hb.
Qed.

Lemma wf_env_flipE : forall E, wf_env E -> wf_env (flipE E).
Proof.
  induction 1.
  - constructor.
  - rewrite flipE_cons. simpl. constructor; auto.
    unfold flipE. rewrite dom_map; auto.
  - rewrite flipE_cons. simpl. constructor; auto.
    + apply WFS_flipE; auto.
    + unfold flipE. rewrite dom_map; auto.
Qed.

Lemma Sub_flip : forall im cm evs E A B,
  Sub im cm evs E A B -> Sub (flip_im im) cm evs (flipE E) A B.
Proof.
  induction 1.
  - constructor. apply wf_env_flipE; auto.
  - constructor. apply wf_env_flipE; auto.
  - constructor; auto. apply wf_env_flipE; auto. apply WFS_flipE; auto.
  - apply Sa_fvar_pos; [apply wf_env_flipE; auto |].
    apply (binds_map_2 _ _ flip_b) in H0. exact H0.
  - apply Sa_fvar_neg; [apply wf_env_flipE; auto |].
    apply (binds_map_2 _ _ flip_b) in H0. simpl in H0.
    rewrite flip_flip in H0. rewrite flip_flip. exact H0.
  - eapply Sa_arrow; eauto.
  - apply Sa_rec_lt with L. intros X HX. specialize (H0 X HX).
    rewrite flipE_cons in H0. simpl in H0. auto.
  - apply Sa_rec_eq_notin with L. intros X HX. specialize (H0 X HX).
    rewrite flipE_cons in H0. simpl in H0. auto.
  - apply Sa_rec_eq_in with L. intros X HX. specialize (H0 X HX).
    rewrite flipE_cons in H0. simpl in H0. auto.
  - eapply Sa_evs_proper; eauto.
Qed.

Lemma Sub_env : forall im cm evs E A B,
  Sub im cm evs E A B ->
  forall E', wf_env E' ->
  (forall X m, X `in` fv_tt A `union` fv_tt B ->
     binds X (bind_sub m) E -> binds X (bind_sub m) E') ->
  Sub im cm evs E' A B.
Proof.
  induction 1; intros E' Hwf Hinc.
  - constructor; auto.
  - constructor; auto.
  - apply Sa_top_lt; auto.
    eapply WFS_env; [eassumption |]. intros X m Hin Hb.
    exists m. apply Hinc; [simpl; fsetdec | auto].
  - apply Sa_fvar_pos; auto. apply Hinc; [simpl; fsetdec | auto].
  - apply Sa_fvar_neg; auto. apply Hinc; [simpl; fsetdec | auto].
  - simpl in Hinc. eapply Sa_arrow; eauto.
    + apply IHSub1; auto. intros. apply Hinc; auto. fsetdec.
    + apply IHSub2; auto. intros. apply Hinc; auto. fsetdec.
  - apply Sa_rec_lt with (L := L `union` dom E `union` dom E').
    intros Y HY. apply H0; [auto | |].
    + constructor; auto.
    + intros X m Hin Hb. apply binds_cons_iff in Hb.
      destruct Hb as [[? ?] | Hb].
      * subst. apply binds_cons_iff; auto.
      * apply binds_cons_iff; right.
        destruct (X == Y).
        -- subst. exfalso. apply binds_In in Hb. fsetdec.
        -- apply Hinc; auto. simpl in *.
           apply union_iff in Hin; apply union_iff.
           destruct Hin as [Hin | Hin]; [left | right];
             apply (fv_open_iff _ _ _ n); auto.
  - apply Sa_rec_eq_notin with (L := L `union` dom E `union` dom E').
    intros Y HY. apply H0; [auto | |].
    + constructor; auto.
    + intros X m Hin Hb. apply binds_cons_iff in Hb.
      destruct Hb as [[? ?] | Hb].
      * subst. apply binds_cons_iff; auto.
      * apply binds_cons_iff; right.
        destruct (X == Y).
        -- subst. exfalso. apply binds_In in Hb. fsetdec.
        -- apply Hinc; auto. simpl in *.
           apply union_iff in Hin; apply union_iff.
           destruct Hin as [Hin | Hin]; [left | right];
             apply (fv_open_iff _ _ _ n); auto.
  - apply Sa_rec_eq_in with (L := L `union` dom E `union` dom E').
    intros Y HY. apply H0; [auto | |].
    + constructor; auto.
    + intros X m Hin Hb. apply binds_cons_iff in Hb.
      destruct Hb as [[? ?] | Hb].
      * subst. apply binds_cons_iff; auto.
      * apply binds_cons_iff; right.
        destruct (X == Y).
        -- subst. exfalso. apply binds_In in Hb. fsetdec.
        -- apply Hinc; auto. simpl in *.
           apply union_iff in Hin; apply union_iff.
           destruct Hin as [Hin | Hin]; [left | right];
             apply (fv_open_iff _ _ _ n); auto.
  - eapply Sa_evs_proper; eauto.
Qed.

(** ------------------------------------------------------------ *)
(** Part D: substitution in Sub, unfolding lemma                   *)

Definition all_sub (F : env) : Prop :=
  forall y b, In (y, b) F -> exists m, b = bind_sub m.

Lemma wf_env_remove_bottom : forall F X b,
  wf_env (F ++ [(X, b)]) -> all_sub F -> wf_env F.
Proof.
  induction F as [| [y b0] F IH]; intros X b Hwf Hall.
  - constructor.
  - destruct (Hall y b0) as [m ->]; [left; auto |].
    simpl in Hwf. inversion Hwf; subst.
    simpl. constructor.
    + eapply IH; eauto. intros y' b' Hin. apply (Hall y' b'). right; auto.
    + rewrite dom_app in *. fsetdec.
Qed.

Lemma WFS_subst : forall E A, WFS E A ->
  forall F X m0 P, E = F ++ [(X, bind_sub m0)] -> WFS nil P ->
  WFS F (subst_tt X P A).
Proof.
  induction 1; intros F X0 m0 P HE HP; subst; simpl; try constructor.
  - destruct (X == X0).
    + subst. eapply WFS_env; eauto. intros X1 m Hin Hb. inversion Hb.
    + apply binds_app_iff in H. destruct H as [H | H].
      * econstructor; eauto.
      * apply binds_one_1 in H. congruence.
  - eapply IHWFS1; eauto.
  - eapply IHWFS2; eauto.
  - apply (WFS_rec (L `union` singleton X0) F _ im).
    intros Y HY.
    unfold open_tt. rewrite <- subst_tt_open_rec_var.
    + apply (H0 Y ltac:(auto) (Y ~ bind_sub im ++ F) X0 m0 P); auto.
    + eapply WFS_type; eauto.
    + auto.
Qed.

Definition inb (X : atom) (s : atoms) : bool := AtomSetImpl.mem X s.

Lemma inb_true : forall X s, inb X s = true <-> X `in` s.
Proof. intros; unfold inb; rewrite AtomSetFacts.mem_iff; tauto. Qed.

Lemma inb_false : forall X s, inb X s = false <-> X `notin` s.
Proof.
  intros; unfold inb. rewrite <- AtomSetFacts.not_mem_iff. tauto.
Qed.

Definition res (X : atom) (cm : CmpMode) (A B : typ) : CmpMode :=
  match cm with
  | Lt => Lt
  | Eq => if inb X (fv_tt A `union` fv_tt B) then Lt else Eq
  end.

Arguments res : simpl never.

Definition PL (P Q : typ) (im : IsoMode) : typ :=
  match im with Pos => P | Neg => Q end.
Definition PR (P Q : typ) (im : IsoMode) : typ :=
  match im with Pos => Q | Neg => P end.

Lemma PL_flip : forall P Q im, PL P Q (flip_im im) = PR P Q im.
Proof. destruct im; reflexivity. Qed.
Lemma PR_flip : forall P Q im, PR P Q (flip_im im) = PL P Q im.
Proof. destruct im; reflexivity. Qed.

Lemma res_compose : forall X cm1 cm2 cm evs1 evs2 A1 A2 B1 B2,
  compose_cm cm1 cm2 evs1 evs2 = Some cm ->
  evs1 [=] emp -> evs2 [=] emp ->
  compose_cm (res X cm1 B1 A1) (res X cm2 A2 B2) emp emp =
    Some (res X cm (typ_arrow A1 A2) (typ_arrow B1 B2)).
Proof.
  intros X cm1 cm2 cm evs1 evs2 A1 A2 B1 B2 H H1 H2.
  rewrite (compose_cm_empty _ _ _ _ H1 H2) in H.
  rewrite compose_cm_empty; try reflexivity.
  destruct cm1, cm2; simpl in H; inversion H; subst; unfold res; simpl;
    repeat match goal with
    | |- context [if inb ?Z ?s then _ else _] => destruct (inb Z s) eqn:?
    end; try reflexivity; exfalso;
  repeat match goal with
    | Hi : inb _ _ = true |- _ => apply inb_true in Hi
    | Hi : inb _ _ = false |- _ => apply inb_false in Hi
    end; fsetdec.
Qed.

Lemma res_fv_open : forall X Y cm A1 A2,
  X <> Y ->
  res X cm (open_tt A1 (typ_fvar Y)) (open_tt A2 (typ_fvar Y)) =
  res X cm (typ_mu A1) (typ_mu A2).
Proof.
  intros. unfold res. destruct cm; simpl; auto.
  destruct (inb X (fv_tt (open_tt A1 Y) `union` fv_tt (open_tt A2 Y))) eqn:E1;
  destruct (inb X (fv_tt A1 `union` fv_tt A2)) eqn:E2; auto;
  first [ apply inb_true in E1 | apply inb_false in E1 ];
  first [ apply inb_true in E2 | apply inb_false in E2 ]; exfalso.
  - apply E2. apply union_iff in E1; apply union_iff.
    destruct E1; [left | right]; eapply fv_open_iff; eauto.
  - apply E1. apply union_iff in E2; apply union_iff.
    destruct E2; [left | right]; eapply fv_open_iff; eauto.
Qed.

Lemma res_Eq_notin : forall X A B,
  X `notin` fv_tt A `union` fv_tt B -> res X Eq A B = Eq.
Proof.
  intros. unfold res. destruct (inb X (fv_tt A `union` fv_tt B)) eqn:E; auto.
  apply inb_true in E. contradiction.
Qed.

Lemma res_Eq_in : forall X A B,
  X `in` fv_tt A `union` fv_tt B -> res X Eq A B = Lt.
Proof.
  intros. unfold res. destruct (inb X (fv_tt A `union` fv_tt B)) eqn:E; auto.
  apply inb_false in E. contradiction.
Qed.

Lemma PL_WFS : forall P Q im, WFS nil P -> WFS nil Q -> WFS nil (PL P Q im).
Proof. destruct im; simpl; auto. Qed.
Lemma PR_WFS : forall P Q im, WFS nil P -> WFS nil Q -> WFS nil (PR P Q im).
Proof. destruct im; simpl; auto. Qed.

Lemma PL_mu : forall P Q im, (exists T, P = typ_mu T) -> (exists T, Q = typ_mu T) ->
  exists T, PL P Q im = typ_mu T.
Proof. destruct im; simpl; auto. Qed.

Lemma subst_ne_top : forall A X P, (exists T, P = typ_mu T) -> A <> typ_top ->
  subst_tt X P A <> typ_top.
Proof.
  intros A X P [T HT] H. subst. destruct A; simpl; try discriminate.
  - congruence.
  - destruct (a == X); discriminate.
Qed.

Lemma binds_fv_closed : forall P, WFS nil P -> forall X, X `in` fv_tt P -> False.
Proof.
  intros P HP X Hin. destruct (WFS_fv _ _ HP X Hin) as [m Hb]. inversion Hb.
Qed.

Lemma sub_subst : forall P Q,
  WFS nil P -> WFS nil Q ->
  (exists T, P = typ_mu T) -> (exists T, Q = typ_mu T) ->
  Sub Pos Lt emp nil P Q ->
  forall im cm evs E A B, Sub im cm evs E A B ->
  forall F X, E = F ++ [(X, bind_sub Pos)] -> all_sub F -> evs [=] emp ->
  Sub im (res X cm A B) emp F (subst_tt X (PL P Q im) A) (subst_tt X (PR P Q im) B).
Proof.
  intros P Q HP HQ HPm HQm D.
  induction 1; intros F X0 HE Hall Hev; subst.
  - (* nat *)
    rewrite res_Eq_notin by (simpl; fsetdec). simpl.
    apply Sa_nat. eapply wf_env_remove_bottom; eauto.
  - (* top eq *)
    rewrite res_Eq_notin by (simpl; fsetdec). simpl.
    apply Sa_top_eq. eapply wf_env_remove_bottom; eauto.
  - (* top lt *)
    simpl. apply Sa_top_lt.
    + eapply wf_env_remove_bottom; eauto.
    + eapply WFS_subst; eauto. apply PL_WFS; auto.
    + apply subst_ne_top; auto. apply PL_mu; auto.
  - (* fvar pos *)
    destruct (X == X0).
    + subst X0.
      assert (Hb2 : binds X (bind_sub Pos) (F ++ [(X, bind_sub Pos)])).
      { apply binds_app_iff; right. simpl; auto. }
      assert (im = Pos).
      { pose proof (binds_unique _ _ _ _ _ H0 Hb2 (wf_env_uniq _ H)). congruence. }
      subst im. simpl.
      rewrite res_Eq_in by (simpl; fsetdec).
      destruct (X == X); [| congruence].
      eapply Sub_env; [exact D | eapply wf_env_remove_bottom; eauto |].
      intros X1 m Hin Hb. exfalso.
      apply union_iff in Hin; destruct Hin as [Hin | Hin];
        [exact (binds_fv_closed _ HP _ Hin) | exact (binds_fv_closed _ HQ _ Hin)].
    + rewrite res_Eq_notin by (simpl; fsetdec). simpl.
      destruct (X == X0); [congruence |].
      apply Sa_fvar_pos; [eapply wf_env_remove_bottom; eauto |].
      apply binds_app_iff in H0. destruct H0 as [H0 | H0]; auto.
      apply binds_one_1 in H0. congruence.
  - (* fvar neg *)
    exfalso. assert (Hin : X `in` singleton X) by fsetdec.
    rewrite Hev in Hin. unfold emp in Hin. fsetdec.
  - (* arrow *)
    assert (Hev1 : evs1 [=] emp) by (unfold emp in *; fsetdec).
    assert (Hev2 : evs2 [=] emp) by (unfold emp in *; fsetdec).
    specialize (IHSub1 F X0 eq_refl Hall Hev1).
    specialize (IHSub2 F X0 eq_refl Hall Hev2).
    rewrite PL_flip, PR_flip in IHSub1.
    eapply Sa_evs_proper.
    + simpl. eapply Sa_arrow; [exact IHSub1 | exact IHSub2 |].
      eapply res_compose; eauto.
    + unfold emp; fsetdec.
  - (* rec lt *)
    simpl. apply Sa_rec_lt with (L := L `union` singleton X0).
    intros Y HY.
    assert (Hty : type (PL P Q im)) by (eapply WFS_type; apply PL_WFS; auto).
    assert (Hty' : type (PR P Q im)) by (eapply WFS_type; apply PR_WFS; auto).
    assert (HYn : Y <> X0) by fsetdec.
    specialize (H0 Y ltac:(auto) (Y ~ bind_sub im ++ F) X0 eq_refl).
    assert (Hall' : all_sub (Y ~ bind_sub im ++ F)).
    { intros y b Hin. destruct Hin as [Hin | Hin].
      - inversion Hin; subst; eauto.
      - apply Hall in Hin; auto. }
    specialize (H0 Hall' Hev). simpl in H0.
    unfold open_tt in *.
    rewrite <- subst_tt_open_rec_var; auto.
    rewrite <- subst_tt_open_rec_var; auto.
  - (* rec eq notin *)
    assert (Hty : type (PL P Q im)) by (eapply WFS_type; apply PL_WFS; auto).
    assert (Hty' : type (PR P Q im)) by (eapply WFS_type; apply PR_WFS; auto).
    assert (Hall' : forall Y, all_sub (Y ~ bind_sub im ++ F)).
    { intros Y y b Hin. destruct Hin as [Hin | Hin].
      - inversion Hin; subst; eauto.
      - apply Hall in Hin; auto. }
    assert (HIH : forall Y, Y `notin` L `union` singleton X0 ->
       Sub im (res X0 Eq (typ_mu A1) (typ_mu A2)) emp (Y ~ bind_sub im ++ F)
         (open_tt (subst_tt X0 (PL P Q im) A1) (typ_fvar Y))
         (open_tt (subst_tt X0 (PR P Q im) A2) (typ_fvar Y))).
    { intros Y HY.
      assert (HYn : Y <> X0) by fsetdec.
      specialize (H0 Y ltac:(auto) (Y ~ bind_sub im ++ F) X0 eq_refl (Hall' Y) Hev).
      rewrite res_fv_open in H0 by auto.
      unfold open_tt in *.
      rewrite subst_tt_open_rec_var in H0; auto.
      rewrite subst_tt_open_rec_var in H0; auto. }
    destruct (res X0 Eq (typ_mu A1) (typ_mu A2)) eqn:Ec.
    + simpl. apply Sa_rec_lt with (L := L `union` singleton X0).
      intros Y HY. specialize (HIH Y HY). try rewrite Ec in HIH. auto.
    + simpl. apply Sa_rec_eq_notin with (L := L `union` singleton X0).
      intros Y HY. specialize (HIH Y HY). try rewrite Ec in HIH. auto.
  - (* rec eq in *)
    pose proof (Sa_rec_eq_in L A1 A2 evs (F ++ [(X0, bind_sub Pos)]) im H) as node.
    assert (Heq := Sub_Eq_eq _ _ _ _ _ _ node eq_refl).
    inversion Heq; subst A2.
    assert (Hnotin : X0 `notin` fv_tt A1).
    { intro Hin. assert (Hin2 : X0 `in` evs `union` fv_tt A1) by fsetdec.
      rewrite Hev in Hin2. unfold emp in Hin2. fsetdec. }
    rewrite res_Eq_notin by (simpl; fsetdec).
    simpl. rewrite (subst_tt_fresh A1 X0 (PL P Q im)) by auto.
    rewrite (subst_tt_fresh A1 X0 (PR P Q im)) by auto.
    eapply Sa_evs_proper; [| exact Hev].
    eapply Sub_env; [exact node | | ].
    + eapply wf_env_remove_bottom; [eapply Sub_wf; exact node | exact Hall].
    + intros X1 m Hin Hb. apply binds_app_iff in Hb. destruct Hb as [Hb | Hb]; auto.
      apply binds_one_1 in Hb. subst. exfalso. simpl in Hin. fsetdec.
  - (* evs proper *)
    eapply IHSub; eauto. rewrite H0; auto.
Qed.

Lemma sub_unfold_Lt : forall im cm evs E A B, Sub im cm evs E A B ->
  cm = Lt -> im = Pos -> E = nil -> forall T' T,
  A = typ_mu T' -> B = typ_mu T ->
  Sub Pos Lt emp nil (open_tt T' (typ_mu T')) (open_tt T (typ_mu T)).
Proof.
  induction 1; intros Hcm Him HE T' T HA HB; try discriminate; subst.
  - (* rec_lt *)
    inversion HA; inversion HB; subst.
    pose proof (Sa_rec_lt L T' T evs nil Pos H) as node.
    pose proof (Sub_Lt_evs _ _ _ _ _ _ node eq_refl) as Hev.
    assert (D : Sub Pos Lt emp nil (typ_mu T') (typ_mu T))
      by (eapply Sa_evs_proper; eauto).
    destruct (Sub_WFS _ _ _ _ _ _ D) as [HP HQ].
    pick fresh X for (L `union` fv_tt T' `union` fv_tt T).
    assert (Hall : all_sub nil) by (intros y b Hin; inversion Hin).
    pose proof (sub_subst (typ_mu T') (typ_mu T) HP HQ
      (ex_intro _ T' eq_refl) (ex_intro _ T eq_refl) D _ _ _ _ _ _
      (H X ltac:(auto)) nil X eq_refl Hall Hev) as Hs.
    cbv [res PL PR] in Hs.
    rewrite (subst_tt_intro T' X (typ_mu T')) by (auto; eapply WFS_type; eauto).
    rewrite (subst_tt_intro T X (typ_mu T)) by (auto; eapply WFS_type; eauto).
    auto.
  - eapply IHSub; eauto.
Qed.

Lemma sub_unfold : forall cm evs T' T,
  Sub Pos cm evs nil (typ_mu T') (typ_mu T) ->
  T' = T \/ Sub Pos Lt emp nil (open_tt T' (typ_mu T')) (open_tt T (typ_mu T)).
Proof.
  intros cm evs T' T H. destruct cm.
  - right. eapply sub_unfold_Lt; eauto.
  - left. pose proof (Sub_Eq_eq _ _ _ _ _ _ H eq_refl). congruence.
Qed.

(** ------------------------------------------------------------ *)
(** Part E: expressions                                            *)

Fixpoint fv_ee (e : exp) : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar x => {{ x }}
  | exp_abs _ e1 => fv_ee e1
  | exp_app e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_nat => {}
  | exp_unfold _ e1 => fv_ee e1
  | exp_fold _ e1 => fv_ee e1
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => if x == z then u else exp_fvar x
  | exp_abs T e1 => exp_abs T (subst_ee z u e1)
  | exp_app e1 e2 => exp_app (subst_ee z u e1) (subst_ee z u e2)
  | exp_nat => exp_nat
  | exp_unfold T e1 => exp_unfold T (subst_ee z u e1)
  | exp_fold T e1 => exp_fold T (subst_ee z u e1)
  end.

Lemma open_ee_rec_core : forall e j v i u,
  i <> j ->
  open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
  e = open_ee_rec i u e.
Proof.
  induction e; intros j v i u Hne H; simpl in *; auto.
  - destruct (j == n); simpl in H.
    + subst. destruct (i == n); [congruence | auto].
    + destruct (i == n); [congruence | auto].
  - f_equal. inversion H. eapply IHe; [| eauto]. lia.
  - inversion H. f_equal; eauto.
  - inversion H. f_equal; eauto.
  - inversion H. f_equal; eauto.
Qed.

Lemma open_ee_rec_expr : forall e, expr e -> forall k u, e = open_ee_rec k u e.
Proof.
  induction 1; intros k u; simpl; auto.
  - pick fresh x for L.
    f_equal.
    apply (open_ee_rec_core e 0 (exp_fvar x) (S k) u); auto.

  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_ee_open_ee_rec_var : forall e k y z u, expr u -> y <> z ->
  subst_ee z u (open_ee_rec k (exp_fvar y) e) =
  open_ee_rec k (exp_fvar y) (subst_ee z u e).
Proof.
  induction e; intros k y z u Hu Hne; simpl; auto.
  - destruct (k == n); simpl; auto.
    destruct (y == z); [congruence | auto].
  - destruct (a == z); simpl; auto.
    apply open_ee_rec_expr; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_ee_fresh : forall e z u, z `notin` fv_ee e -> subst_ee z u e = e.
Proof.
  induction e; intros z u H; simpl in *; auto.
  - destruct (a == z); [subst; fsetdec | auto].
  - f_equal; auto.
  - f_equal; [apply IHe1 | apply IHe2]; fsetdec.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_ee_open_ee_rec : forall e k v z u, expr u ->
  subst_ee z u (open_ee_rec k v e) =
  open_ee_rec k (subst_ee z u v) (subst_ee z u e).
Proof.
  induction e; intros k v z u Hu; simpl; auto.
  - destruct (k == n); simpl; auto.
  - destruct (a == z); simpl; auto.
    apply open_ee_rec_expr; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma subst_ee_intro : forall e z u, z `notin` fv_ee e -> expr u ->
  open_ee e u = subst_ee z u (open_ee e (exp_fvar z)).
Proof.
  intros. unfold open_ee. rewrite subst_ee_open_ee_rec; auto. simpl.
  destruct (z == z); [| congruence].
  rewrite subst_ee_fresh; auto.
Qed.

(** typing facts *)

Lemma typing_wf : forall G e T, typing G e T -> wf_env G.
Proof.
  induction 1; auto.
  - pick fresh x for L. specialize (H0 x ltac:(auto)).
    inversion H0; auto.
Qed.

Lemma wf_env_binds_type : forall G, wf_env G ->
  forall x T, binds x (bind_typ T) G -> type T.
Proof.
  induction 1; intros y T0 Hb.
  - inversion Hb.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb]; [discriminate | eauto].
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb].
    + inversion H3; subst. eapply WFS_type; eauto.
    + eauto.
Qed.

Lemma typing_type_expr : forall G e T, typing G e T -> type T /\ expr e.
Proof.
  induction 1.
  - split; constructor.
  - split; [eapply wf_env_binds_type; eauto | constructor].
  - pick fresh x for L.
    pose proof (typing_wf _ _ _ (H x ltac:(auto))) as Hwf.
    inversion Hwf; subst.
    assert (HT1 : type T1) by (eapply WFS_type; eauto).
    split.
    + constructor; auto. destruct (H0 x ltac:(auto)); auto.
    + apply (lc_abs e L); auto.
      intros y Hy. destruct (H0 y Hy); auto.
  - destruct IHtyping1 as [Hty1 He1], IHtyping2 as [Hty2 He2].
    inversion Hty1; subst. split; auto. constructor; auto.
  - destruct IHtyping as [Hty He]. split.
    + eapply WFS_type; eauto.
    + constructor; auto. eapply WFS_type; eauto.
  - destruct IHtyping as [Hty He]. split.
    + apply type_open_mu; auto.
    + constructor; auto.
  - destruct IHtyping as [Hty He]. split; auto.
    destruct (Sub_type _ _ _ _ _ _ H0); auto.
Qed.

Lemma typing_weaken : forall E e T, typing E e T ->
  forall E', wf_env E' -> (forall x b, binds x b E -> binds x b E') ->
  typing E' e T.
Proof.
  induction 1; intros E' Hwf Hinc.
  - constructor; auto.
  - constructor; auto.
  - pick fresh x0 for L.
    pose proof (typing_wf _ _ _ (H x0 ltac:(auto))) as Hwf0.
    inversion Hwf0; subst.
    assert (Hw1 : WFS E' T1).
    { eapply WFS_env; [eassumption |]. intros X m Hin Hb. exists m. apply Hinc; auto. }
    apply typing_abs with (L := L `union` dom E').
    intros x Hx. apply H0; [auto | | ].
    + constructor; auto.
    + intros y b Hb. apply binds_cons_iff in Hb. apply binds_cons_iff.
      destruct Hb as [Hb | Hb]; [left; auto | right; apply Hinc; auto].
  - econstructor; eauto.
  - constructor; auto.
    eapply WFS_env; [eassumption |]. intros X m Hin Hb. exists m. apply Hinc; auto.
  - constructor; auto.
  - eapply typing_sub; [apply IHtyping; auto |].
    eapply Sub_env; [eassumption | auto |]. intros X m Hin Hb. apply Hinc; auto.
Qed.

Lemma wf_env_remove_bottom_typ : forall F x U,
  wf_env (F ++ [(x, bind_typ U)]) -> wf_env F.
Proof.
  induction F as [| [y b0] F IH]; intros x U Hwf.
  - constructor.
  - simpl in Hwf. inversion Hwf; subst.
    + simpl. constructor.
      * eapply IH; eauto.
      * rewrite dom_app in *. fsetdec.
    + simpl. constructor.
      * eapply IH; eauto.
      * eapply WFS_env; [eassumption |]. intros X m Hin Hb.
        apply binds_app_iff in Hb. destruct Hb as [Hb | Hb]; [exists m; auto |].
        unfold binds in Hb. simpl in Hb. destruct Hb as [Hb | Hb]; [inversion Hb | contradiction].
      * rewrite dom_app in *. fsetdec.
Qed.

Lemma typing_subst : forall E e T, typing E e T ->
  forall F x U, E = F ++ [(x, bind_typ U)] ->
  forall u, typing nil u U ->
  typing F (subst_ee x u e) T.
Proof.
  induction 1; intros F x0 U HE u Hu; subst.
  - simpl. constructor. eapply wf_env_remove_bottom_typ; eauto.
  - simpl. destruct (x == x0).
    + subst.
      assert (Hb2 : binds x0 (bind_typ U) (F ++ [(x0, bind_typ U)])).
      { apply binds_app_iff; right. simpl; auto. }
      assert (T = U).
      { pose proof (binds_unique _ _ _ _ _ H0 Hb2 (wf_env_uniq _ H)).
        congruence. }
      subst.
      eapply typing_weaken; [exact Hu | | ].
      * eapply wf_env_remove_bottom_typ; eauto.
      * intros y b Hb. inversion Hb.
    + constructor; [eapply wf_env_remove_bottom_typ; eauto |].
      apply binds_app_iff in H0. destruct H0 as [H0 | H0]; auto.
      apply binds_one_1 in H0. congruence.
  - simpl. apply typing_abs with (L := L `union` singleton x0).
    intros y Hy.
    assert (Hex : expr u) by (destruct (typing_type_expr _ _ _ Hu); auto).
    specialize (H0 y ltac:(auto) (y ~ bind_typ T1 ++ F) x0 U eq_refl u Hu).
    unfold open_ee in *.
    rewrite subst_ee_open_ee_rec_var in H0; auto.
  - simpl. econstructor; eauto.
  - simpl. constructor; auto.
    + eapply IHtyping; eauto.
    + eapply WFS_env; [eassumption |]. intros X m Hin Hb.
      apply binds_app_iff in Hb. destruct Hb as [Hb | Hb]; [exists m; auto |].
      unfold binds in Hb. simpl in Hb.
      destruct Hb as [Hb | Hb]; [inversion Hb | contradiction].
  - simpl. constructor; eapply IHtyping; eauto.
  - simpl. eapply typing_sub; [eapply IHtyping; eauto |].
    eapply Sub_env; [eassumption | | ].
    + eapply wf_env_remove_bottom_typ. eapply Sub_wf; eauto.
    + intros X m Hin Hb.
      apply binds_app_iff in Hb. destruct Hb as [Hb | Hb]; auto.
      unfold binds in Hb. simpl in Hb.
      destruct Hb as [Hb | Hb]; [inversion Hb | contradiction].
Qed.

Lemma typing_nat_not_arrow : forall G e T, typing G e T ->
  e = exp_nat -> forall T1 T2, T = typ_arrow T1 T2 -> False.
Proof.
  induction 1; intros He T1' T2' HT; try discriminate.
  - subst. destruct (Sub_arrow_inv _ _ _ _ _ _ H0 _ _ eq_refl)
      as (S1 & S2 & _ & _ & _ & _ & HS & _).
    eapply IHtyping; eauto.
Qed.

Lemma typing_nat_not_mu : forall G e T, typing G e T ->
  e = exp_nat -> forall T0, T = typ_mu T0 -> False.
Proof.
  induction 1; intros He T0' HT; try discriminate.
  - subst. destruct (Sub_mu_inv _ _ _ _ _ _ H0 _ eq_refl) as (S' & HS).
    eapply IHtyping; eauto.
Qed.

Lemma typing_fold_not_arrow : forall G e T, typing G e T ->
  forall T0 v, e = exp_fold T0 v -> forall T1 T2, T = typ_arrow T1 T2 -> False.
Proof.
  induction 1; intros T0' v' He T1' T2' HT; try discriminate.
  - subst. destruct (Sub_arrow_inv _ _ _ _ _ _ H0 _ _ eq_refl)
      as (S1 & S2 & _ & _ & _ & _ & HS & _).
    eapply IHtyping; eauto.
Qed.

Lemma typing_abs_not_mu : forall G e T, typing G e T ->
  forall T0 B, e = exp_abs T0 B -> forall T1, T = typ_mu T1 -> False.
Proof.
  induction 1; intros T0' B' He T1' HT; try discriminate.
  - subst. destruct (Sub_mu_inv _ _ _ _ _ _ H0 _ eq_refl) as (S' & HS).
    eapply IHtyping; eauto.
Qed.

Lemma fold_inv : forall G e S, typing G e S -> G = nil ->
  forall T0 v T, e = exp_fold T0 v -> S = typ_mu T ->
  typing nil v (open_tt T (typ_mu T)).
Proof.
  induction 1; intros HG T0' v' T' He HS; try discriminate; subst.
  - inversion He; inversion HS; subst. auto.
  - destruct (Sub_mu_inv _ _ _ _ _ _ H0 _ eq_refl) as (S' & HS'). subst.
    pose proof (IHtyping eq_refl T0' v' S' eq_refl eq_refl) as Hv.
    destruct (sub_unfold _ _ _ _ H0) as [Heq | Hsub].
    + subst. auto.
    + eapply typing_sub; eauto.
Qed.

Lemma abs_inv : forall G e S, typing G e S -> G = nil ->
  forall T B T1 T2, e = exp_abs T B -> S = typ_arrow T1 T2 ->
  forall u2, typing nil u2 T1 -> typing nil (open_ee B u2) T2.
Proof.
  induction 1; intros HG T0' B0 T1' T2' He HS u2 Hu2; try discriminate; subst.
  - inversion He; inversion HS; subst.
    pick fresh x for (L `union` fv_ee B0).
    assert (Hex : expr u2) by (destruct (typing_type_expr _ _ _ Hu2); auto).
    pose proof (typing_subst _ _ _ (H x ltac:(auto)) nil x T1' eq_refl u2 Hu2) as Hs.
    rewrite <- subst_ee_intro in Hs; auto.
  - destruct (Sub_arrow_inv _ _ _ _ _ _ H0 _ _ eq_refl)
      as (S1 & S2 & cm1 & evs1 & cm2 & evs2 & HS & Hs1 & Hs2). subst.
    pose proof (Sub_flip _ _ _ _ _ _ Hs1) as Hf.
    change (flipE nil) with (@nil (atom * binding)) in Hf.
    simpl in Hf.
    assert (Hu2' : typing nil u2 S1) by (eapply typing_sub; eauto).
    pose proof (IHtyping eq_refl T0' B0 S1 S2 eq_refl eq_refl u2 Hu2') as Hb.
    eapply typing_sub; eauto.
Qed.

Lemma preservation_aux : forall G e T, typing G e T -> G = nil ->
  forall e', step e e' -> typing G e' T.
Proof.
  induction 1; intros HG e' Hs; subst; try (inversion Hs; fail).
  - inversion Hs; subst.
    + eapply abs_inv; [exact H | reflexivity | reflexivity | reflexivity | exact H0].
    + econstructor; [eapply IHtyping1; eauto | auto].
    + econstructor; [eauto | eapply IHtyping2; eauto].
  - inversion Hs; subst. constructor; auto.
  - inversion Hs; subst.
    + eapply fold_inv; [exact H | reflexivity | reflexivity | reflexivity].
    + constructor; eapply IHtyping; eauto.
  - eapply typing_sub; [eapply IHtyping; eauto | eauto].
Qed.

Lemma progress_aux : forall G e T, typing G e T -> G = nil ->
  value e \/ exists e', step e e'.
Proof.
  induction 1; intros HG; subst.
  - left; constructor.
  - inversion H0.
  - left. constructor.
    destruct (typing_type_expr _ _ _ (typing_abs L nil T1 e T2 H)) as [_ Hex]; auto.
  - right.
    destruct (IHtyping1 eq_refl) as [Hv1 | [e1' Hs1]].
    + destruct (IHtyping2 eq_refl) as [Hv2 | [e2' Hs2]].
      * inversion Hv1; subst.
        -- exists (open_ee t1 e2). apply step_beta; auto.
        -- exfalso. eapply typing_nat_not_arrow; eauto.
        -- exfalso. eapply typing_fold_not_arrow; eauto.
      * exists (exp_app e1 e2'). apply step_app2; auto.
    + exists (exp_app e1' e2). apply step_app1; auto.
      destruct (typing_type_expr _ _ _ H0); auto.
  - destruct (typing_type_expr _ _ _ (typing_fold nil A e H H0)) as [Hty _].
    destruct (IHtyping eq_refl) as [Hv | [e' Hs]].
    + left. constructor; auto.
    + right. exists (exp_fold (typ_mu A) e'). constructor; auto.
  - right.
    destruct (typing_type_expr _ _ _ H) as [Hty _].
    destruct (IHtyping eq_refl) as [Hv | [e' Hs]].
    + inversion Hv; subst.
      * exfalso. eapply typing_abs_not_mu; eauto.
      * exfalso. eapply typing_nat_not_mu; eauto.
      * exists e0. apply step_fld; auto.
    + exists (exp_unfold (typ_mu T) e'). constructor; auto.
  - apply IHtyping; auto.
Qed.

Theorem preservation : forall e e' T,
    typing nil e T ->
    step e e' ->
    typing nil e' T.
Proof.
  intros e e' T H Hs. eapply preservation_aux; eauto.
Qed.

Theorem progress : forall e T,
  typing empty e T ->
  value e \/ exists e', step e e'.
Proof.
  intros e T H. eapply progress_aux; eauto.
Qed.
