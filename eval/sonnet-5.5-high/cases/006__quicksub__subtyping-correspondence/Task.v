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


(* ---------- basic infrastructure ---------- *)

Definition rel (b i : IsoMode) : IsoMode :=
  match b, i with
  | Pos, Pos => Pos
  | Neg, Neg => Pos
  | _, _ => Neg
  end.

Lemma rel_flip : forall b i, rel b (flip_im i) = flip_im (rel b i).
Proof. intros [] []; reflexivity. Qed.

Lemma rel_same : forall i, rel i i = Pos.
Proof. intros []; reflexivity. Qed.

Lemma flip_flip : forall i, flip_im (flip_im i) = i.
Proof. intros []; reflexivity. Qed.

Lemma fv_open_rec_upper : forall T K U,
  fv_tt (open_tt_rec K U T) [<=] fv_tt U `union` fv_tt T.
Proof.
  induction T; intros K U; simpl; try fsetdec.
  - destruct (K === n); fsetdec.
  - apply IHT.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
Qed.

Lemma fv_open_rec_lower : forall T K U,
  fv_tt T [<=] fv_tt (open_tt_rec K U T).
Proof.
  induction T; intros K U; simpl; try fsetdec.
  - apply IHT.
  - specialize (IHT1 K U); specialize (IHT2 K U); fsetdec.
Qed.

Lemma fv_open_upper : forall A X,
  fv_tt (open_tt A (typ_fvar X)) [<=] singleton X `union` fv_tt A.
Proof.
  intros. unfold open_tt. pose proof (fv_open_rec_upper A 0 (typ_fvar X)). simpl in H. fsetdec.
Qed.

Lemma fv_open_lower : forall A X,
  fv_tt A [<=] fv_tt (open_tt A (typ_fvar X)).
Proof. intros. apply fv_open_rec_lower. Qed.

Lemma open_rec_inj : forall T U K X,
  X `notin` fv_tt T -> X `notin` fv_tt U ->
  open_tt_rec K (typ_fvar X) T = open_tt_rec K (typ_fvar X) U -> T = U.
Proof.
  induction T; intros U K X H1 H2 H3; destruct U; simpl in *;
    try discriminate; try reflexivity;
    repeat match goal with | H : context[K === ?n] |- _ => destruct (K === n) end;
    try discriminate; try congruence;
    try (inversion H3; subst; simpl in *; try fsetdec; fail);
    try (inversion H3; subst; f_equal; eauto; fail).
Qed.

Lemma open_inj : forall A B X,
  X `notin` fv_tt A -> X `notin` fv_tt B ->
  open_tt A (typ_fvar X) = open_tt B (typ_fvar X) -> A = B.
Proof. intros. eapply open_rec_inj; eauto. Qed.

(* ---------- well-formedness ---------- *)

Lemma WFS_type : forall E A, Rules.WFS E A -> type A.
Proof.
  intros E A H. induction H; try constructor; auto.
  econstructor. intros. eapply H0. eauto.
Qed.

Lemma WFS_fv : forall E A, Rules.WFS E A ->
  forall Z, Z `in` fv_tt A -> exists bm, binds Z (Rules.bind_sub bm) E.
Proof.
  intros E A H. induction H; intros Z HZ; simpl in HZ.
  - fsetdec.
  - fsetdec.
  - assert (Z = X) by fsetdec. subst. eauto.
  - apply union_iff in HZ. destruct HZ; eauto.
  - destruct (atom_fresh (L `union` singleton Z)) as [X HX].
    assert (Z `in` fv_tt (open_tt A (typ_fvar X))).
    { apply fv_open_lower. auto. }
    destruct (H0 X ltac:(fsetdec) Z H1) as [bm Hb].
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; eauto.
    exfalso. fsetdec.
Qed.

Lemma wf_env_uniq : forall E, Rules.wf_env E -> uniq E.
Proof.
  intros E H. induction H; auto using uniq_push.
Qed.

Lemma wf_env_tail : forall E X b, Rules.wf_env (X ~ b ++ E) -> Rules.wf_env E.
Proof. intros. inversion H; subst; auto. Qed.

(* ---------- dropping modes ---------- *)

Lemma binds_drop : forall X bm E,
  binds X (Rules.bind_sub bm) E -> binds X bind_sub (map drop_im E).
Proof.
  induction E as [|[Y b] E IH]; intros H.
  - inversion H.
  - apply binds_cons_iff in H. destruct H as [[? ?] | ?].
    + subst. simpl. apply binds_cons_2; auto.
    + simpl. apply binds_cons_3. auto.
Qed.

Lemma dom_drop : forall E, dom (map drop_im E) [=] dom E.
Proof.
  induction E as [|[Y b] E IH]; simpl; fsetdec.
Qed.

Lemma WFS_drop : forall E A, Rules.WFS E A -> WFS (map drop_im E) A.
Proof.
  intros E A H. induction H.
  - constructor.
  - constructor.
  - econstructor. eapply binds_drop; eauto.
  - constructor; auto.
  - econstructor. intros. apply H0 in H1. simpl in H1. exact H1.
Qed.

Lemma wf_env_drop : forall E, Rules.wf_env E -> wf_env (map drop_im E).
Proof.
  intros E H. induction H.
  - constructor.
  - simpl. constructor; [assumption | rewrite dom_drop; assumption].
  - simpl. constructor; [assumption | apply WFS_drop; assumption | rewrite dom_drop; assumption].
Qed.

(* ---------- facts about Sub ---------- *)

Lemma Sub_wf : forall im cm evs E A B, Sub im cm evs E A B -> Rules.wf_env E.
Proof.
  intros. induction H; auto.
  - destruct (atom_fresh L) as [X HX]. eapply wf_env_tail; eauto.
  - destruct (atom_fresh L) as [X HX]. eapply wf_env_tail; eauto.
  - destruct (atom_fresh L) as [X HX]. eapply wf_env_tail; eauto.
Qed.

Lemma Sub_type : forall im cm evs E A B, Sub im cm evs E A B -> type A /\ type B.
Proof.
  intros. induction H; try (split; constructor; fail).
  - split; [eapply WFS_type; eauto | constructor].
  - split; constructor; tauto.
  - split; econstructor; intros; eapply H0; eauto.
  - split; econstructor; intros; eapply H0; eauto.
  - split; econstructor; intros; eapply H0; eauto.
  - auto.
Qed.

Lemma is_empty_eq : forall s, AtomSetImpl.is_empty s = true -> s [=] {}.
Proof.
  intros. pose proof (AtomSetImpl.is_empty_2 H). intro a. split; intro Ha.
  - exfalso. eapply H0; eauto.
  - fsetdec.
Qed.

Lemma empty_is_empty : forall s, s [=] {} -> AtomSetImpl.is_empty s = true.
Proof.
  intros. apply AtomSetImpl.is_empty_1. intro a. intro Ha. fsetdec.
Qed.

Lemma Lt_empty : forall im cm evs E A B,
  Sub im cm evs E A B -> cm = Lt -> evs [=] {}.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Hlt; try discriminate Hlt.
  - unfold emp. fsetdec.
  - subst cm. destruct cm1, cm2; simpl in Hc; try discriminate Hc.
    + rewrite (IH1 eq_refl), (IH2 eq_refl). fsetdec.
    + destruct (AtomSetImpl.is_empty evs2) eqn:Hem; inversion Hc.
      apply is_empty_eq in Hem. rewrite Hem, (IH1 eq_refl). fsetdec.
    + destruct (AtomSetImpl.is_empty evs1) eqn:Hem; inversion Hc.
      apply is_empty_eq in Hem. rewrite Hem, (IH2 eq_refl). fsetdec.
  - destruct (atom_fresh L) as [X HX]. apply (IH X HX Hlt).
  - rewrite <- Heq. auto.
Qed.

Lemma Eq_eq : forall im cm evs E A B,
  Sub im cm evs E A B -> cm = Eq -> A = B.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Hlt; try discriminate Hlt; auto.
  - subst cm. destruct cm1, cm2; simpl in Hc; try discriminate Hc.
    + destruct (AtomSetImpl.is_empty evs2) eqn:Hem; inversion Hc.
    + destruct (AtomSetImpl.is_empty evs1) eqn:Hem; inversion Hc.
    + f_equal; [symmetry; apply IH1 | apply IH2]; auto.
  - destruct (atom_fresh (L `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
    f_equal. eapply open_inj with (X := X); [fsetdec | fsetdec | apply IH; auto].
  - destruct (atom_fresh (L `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
    f_equal. eapply open_inj with (X := X); [fsetdec | fsetdec | apply IH; auto].
Qed.

Lemma Sub_wf_binds : forall im cm evs E A B, Sub im cm evs E A B -> uniq E.
Proof. intros. apply wf_env_uniq. eapply Sub_wf; eauto. Qed.

Lemma posvar_P : forall im cm evs E A B,
  Sub im cm evs E A B ->
  forall Y bm, binds Y (Rules.bind_sub bm) E -> Y `notin` evs ->
  posvar (rel bm im) Y A B.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Y bm Hbd Hn.
  - apply pos_nat.
  - apply pos_top. constructor.
  - apply pos_top. eapply WFS_type; eauto.
  - destruct (Y == X).
    + subst. pose proof (wf_env_uniq _ Hwf).
      pose proof (binds_unique _ _ _ _ _ Hbd Hb H) as Heq. inversion Heq; subst.
      rewrite rel_same. apply pos_fvar_x.
    + apply pos_fvar_y. auto.
  - apply pos_fvar_y. unfold emp in *. fsetdec.
  - apply pos_arrow.
    + rewrite <- rel_flip. apply IH1; auto.
    + apply IH2; auto.
  - assert (Hev : evs [=] {}).
    { destruct (atom_fresh L) as [X HX]. eapply Lt_empty; eauto. }
    apply pos_rec with (L := L).
    + intros Z HZ. eapply IH; [fsetdec | apply binds_cons_3; eauto | fsetdec].
    + intros Z HZ. rewrite <- (rel_same im). eapply IH; [fsetdec | apply binds_cons_2; auto | fsetdec].
  - apply pos_rec with (L := L `union` evs).
    + intros Z HZ. eapply IH; [fsetdec | apply binds_cons_3; eauto | fsetdec].
    + intros Z HZ. rewrite <- (rel_same im). eapply IH; [fsetdec | apply binds_cons_2; auto | fsetdec].
  - assert (HA : A1 = A2).
    { destruct (atom_fresh (L `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
      eapply open_inj with (X := X); [fsetdec | fsetdec |].
      eapply Eq_eq; [apply H; fsetdec | auto]. }
    subst A2. apply pos_rec_t with (L := L).
    + fsetdec.
    + intros Z HZ. destruct (Sub_type _ _ _ _ _ _ (H Z ltac:(fsetdec))). auto.
  - apply IH; auto. rewrite Heq. auto.
Qed.

Lemma posvar_Q : forall im cm evs E A B,
  Sub im cm evs E A B ->
  forall Y, Y `notin` fv_tt A -> Y `notin` fv_tt B -> forall m, posvar m Y A B.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Y HA HB m.
  - apply pos_nat.
  - apply pos_top. constructor.
  - apply pos_top. eapply WFS_type; eauto.
  - apply pos_fvar_y. simpl in HA. fsetdec.
  - apply pos_fvar_y. simpl in HA. fsetdec.
  - simpl in HA, HB. apply pos_arrow.
    + apply IH1; auto.
    + apply IH2; auto.
  - assert (Hev : evs [=] {}).
    { destruct (atom_fresh L) as [X HX]. eapply Lt_empty; eauto. }
    simpl in HA, HB.
    apply pos_rec with (L := L).
    + intros Z HZ. apply IH; auto.
      * pose proof (fv_open_upper A1 Z). fsetdec.
      * pose proof (fv_open_upper A2 Z). fsetdec.
    + intros Z HZ. rewrite <- (rel_same im). eapply posvar_P; [apply H; fsetdec | apply binds_cons_2; auto | fsetdec].
  - simpl in HA, HB.
    apply pos_rec with (L := L `union` evs).
    + intros Z HZ. apply IH; auto.
      * pose proof (fv_open_upper A1 Z). fsetdec.
      * pose proof (fv_open_upper A2 Z). fsetdec.
    + intros Z HZ. rewrite <- (rel_same im). eapply posvar_P; [apply H; fsetdec | apply binds_cons_2; auto | fsetdec].
  - assert (HE : A1 = A2).
    { destruct (atom_fresh (L `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
      eapply open_inj with (X := X); [fsetdec | fsetdec |].
      eapply Eq_eq; [apply H; fsetdec | auto]. }
    subst A2. simpl in HA. apply pos_rec_t with (L := L).
    + fsetdec.
    + intros Z HZ. destruct (Sub_type _ _ _ _ _ _ (H Z ltac:(fsetdec))). auto.
  - apply IH; auto.
Qed.

Theorem pos_esa_sound: forall im cm evs E A B,
  Sub im cm evs E A B ->
  sub_amber2 (map drop_im E) A B.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq].
  - constructor. apply wf_env_drop; auto.
  - apply sam2_top; [constructor | apply wf_env_drop; auto].
  - apply sam2_top; [apply WFS_drop; auto | apply wf_env_drop; auto].
  - apply sam2_fvar; [eapply binds_drop; eauto | apply wf_env_drop; auto].
  - apply sam2_fvar; [eapply binds_drop; eauto | apply wf_env_drop; auto].
  - constructor; auto.
  - assert (HS : Sub im Lt evs E (typ_mu A1) (typ_mu A2)) by (eapply Sa_rec_lt; eauto).
    apply sam2_rec with (L := L `union` fv_tt A1 `union` fv_tt A2).
    + intros X HX. apply IH. fsetdec.
    + intros X HX. eapply posvar_Q; eauto; simpl; fsetdec.
  - assert (HS : Sub im Eq evs E (typ_mu A1) (typ_mu A2)) by (eapply Sa_rec_eq_notin; eauto).
    apply sam2_rec with (L := L `union` fv_tt A1 `union` fv_tt A2).
    + intros X HX. apply IH. fsetdec.
    + intros X HX. eapply posvar_Q; eauto; simpl; fsetdec.
  - assert (HS : Sub im Eq (evs `union` fv_tt A1) E (typ_mu A1) (typ_mu A2)) by (eapply Sa_rec_eq_in; eauto).
    apply sam2_rec with (L := L `union` fv_tt A1 `union` fv_tt A2).
    + intros X HX. apply IH. fsetdec.
    + intros X HX. eapply posvar_Q; eauto; simpl; fsetdec.
  - auto.
Qed.

(* ---------- renaming (swapping two atoms) ---------- *)

Section Swap.

Variables x y : atom.

Definition swp (z : atom) : atom :=
  if z == x then y else if z == y then x else z.

Lemma swp_invol : forall z, swp (swp z) = z.
Proof.
  intros z. unfold swp.
  destruct (z == x); destruct (z == y); subst;
    repeat (match goal with
            | |- context [?a == ?b] => destruct (a == b)
            end); subst; congruence.
Qed.

Lemma swp_eq : forall z w, swp z = w <-> z = swp w.
Proof.
  intros z w. split; intros H.
  - rewrite <- H. rewrite swp_invol. auto.
  - rewrite H. rewrite swp_invol. auto.
Qed.

Fixpoint sw_tt (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_nat => typ_nat
  | typ_bvar n => typ_bvar n
  | typ_fvar z => typ_fvar (swp z)
  | typ_mu T1 => typ_mu (sw_tt T1)
  | typ_arrow T1 T2 => typ_arrow (sw_tt T1) (sw_tt T2)
  end.

Lemma sw_open_rec : forall T K U,
  sw_tt (open_tt_rec K U T) = open_tt_rec K (sw_tt U) (sw_tt T).
Proof.
  induction T; intros K U; simpl; auto.
  - destruct (K === n); simpl; auto.
  - rewrite IHT. auto.
  - rewrite IHT1, IHT2. auto.
Qed.

Lemma sw_open_var : forall A z,
  sw_tt (open_tt A (typ_fvar z)) = open_tt (sw_tt A) (typ_fvar (swp z)).
Proof. intros. unfold open_tt. rewrite sw_open_rec. auto. Qed.

Lemma fv_sw : forall T z, z `in` fv_tt (sw_tt T) <-> swp z `in` fv_tt T.
Proof.
  induction T as [| | n | v | T IHT | T1 IHT1 T2 IHT2]; intros z; simpl; try (split; intros; fsetdec).
  - split; intros H.
    + assert (z = swp v) by fsetdec. apply swp_eq in H0. rewrite H0. fsetdec.
    + assert (swp z = v) by fsetdec. apply swp_eq in H0. rewrite H0. fsetdec.
  - apply IHT.
  - split; intros H; apply union_iff in H; apply union_iff;
      destruct H; [left; apply IHT1; auto | right; apply IHT2; auto
                  | left; apply IHT1; auto | right; apply IHT2; auto].
Qed.

Lemma sw_tt_id : forall T, x `notin` fv_tt T -> y `notin` fv_tt T -> sw_tt T = T.
Proof.
  induction T as [| | n | v | T IHT | T1 IHT1 T2 IHT2]; intros Hx Hy; simpl in *; auto.
  - unfold swp. destruct (v == x); destruct (v == y); try fsetdec; auto.
  - rewrite IHT; auto.
  - rewrite IHT1, IHT2; auto.
Qed.


Lemma ex_swset : forall S : atoms, exists S', forall z, z `in` S' <-> swp z `in` S.
Proof.
  intros S.
  induction S as [s Hs | s s' IH z0 Hnotin HA] using AtomSetProperties.set_induction.
  - exists {}. intros z. split; intros H.
    + fsetdec.
    + exfalso. eapply Hs; eauto.
  - destruct IH as [S0' H0]. exists (add (swp z0) S0'). intros z.
    unfold AtomSetProperties.Add in HA.
    split; intros H1.
    + apply HA. destruct (z == swp z0) as [e | ne].
      * left. rewrite e. symmetry. apply swp_invol.
      * right. apply H0. fsetdec.
    + apply HA in H1. destruct H1 as [e | h].
      * symmetry in e. apply swp_eq in e. fsetdec.
      * assert (z `in` S0') by (apply H0; auto). fsetdec.
Qed.

Lemma swset_is_empty : forall S S',
  (forall z, z `in` S' <-> swp z `in` S) ->
  AtomSetImpl.is_empty S' = AtomSetImpl.is_empty S.
Proof.
  intros S S' H.
  apply Bool.eq_iff_eq_true. split; intros E1.
  - apply AtomSetImpl.is_empty_1. intros z Hz.
    pose proof (AtomSetImpl.is_empty_2 E1) as E2.
    pose proof (H (swp z)) as H1. rewrite swp_invol in H1.
    apply (E2 (swp z)). apply H1. auto.
  - apply AtomSetImpl.is_empty_1. intros z Hz.
    pose proof (AtomSetImpl.is_empty_2 E1) as E2.
    apply (E2 (swp z)). apply H. auto.
Qed.

Definition sw_bd (b : Rules.binding) : Rules.binding :=
  match b with
  | Rules.bind_sub im => Rules.bind_sub im
  | Rules.bind_typ T => Rules.bind_typ (sw_tt T)
  end.

Definition sw_env (E : Rules.env) : Rules.env :=
  List.map (fun p => (swp (fst p), sw_bd (snd p))) E.

Lemma sw_env_cons : forall z b E, sw_env (z ~ b ++ E) = swp z ~ sw_bd b ++ sw_env E.
Proof. intros. reflexivity. Qed.

Lemma dom_sw : forall E z, z `in` dom (sw_env E) <-> swp z `in` dom E.
Proof.
  induction E as [|[a b] E IH]; intros z; simpl.
  - split; intros; fsetdec.
  - split; intros H.
    + destruct (z == swp a) as [e | ne].
      * subst. rewrite swp_invol. fsetdec.
      * assert (z `in` dom (sw_env E)) by fsetdec. apply IH in H0. fsetdec.
    + destruct (swp z == a) as [e | ne].
      * apply swp_eq in e. fsetdec.
      * assert (swp z `in` dom E) by fsetdec. apply IH in H0. fsetdec.
Qed.

Lemma binds_sw : forall E z b, binds z b E -> binds (swp z) (sw_bd b) (sw_env E).
Proof.
  induction E as [|[a b0] E IH]; intros z b H.
  - inversion H.
  - apply binds_cons_iff in H. destruct H as [[? ?] | ?]; subst.
    + simpl. apply binds_cons_2; auto.
    + simpl. apply binds_cons_3. apply IH. auto.
Qed.

Lemma WFS_sw : forall E A, Rules.WFS E A -> Rules.WFS (sw_env E) (sw_tt A).
Proof.
  intros E A H. induction H.
  - constructor.
  - constructor.
  - simpl. econstructor. apply binds_sw in H. simpl in H. eauto.
  - simpl. constructor; auto.
  - simpl. destruct (ex_swset L) as [L' HL'].
    apply Rules.WFS_rec with (L := L') (im := im). intros X' HX'.
    assert (Hn : swp X' `notin` L).
    { intro Hc. apply HX'. apply HL'. auto. }
    specialize (H0 (swp X') Hn).
    rewrite sw_env_cons, swp_invol in H0. simpl in H0.
    rewrite sw_open_var, swp_invol in H0. auto.
Qed.

Lemma wf_env_sw : forall E, Rules.wf_env E -> Rules.wf_env (sw_env E).
Proof.
  intros E H. induction H.
  - constructor.
  - rewrite sw_env_cons. simpl. constructor; auto.
    intro Hc. apply (proj1 (dom_sw _ _)) in Hc. rewrite swp_invol in Hc. auto.
  - rewrite sw_env_cons. simpl. constructor; auto.
    + apply WFS_sw. auto.
    + intro Hc. apply (proj1 (dom_sw _ _)) in Hc. rewrite swp_invol in Hc. auto.
Qed.

Lemma swset_empty : forall evs',
  (forall z, z `in` evs' <-> swp z `in` emp) -> emp [=] evs'.
Proof.
  intros evs' Hev z. unfold emp in *. split; intros Hz.
  - fsetdec.
  - apply Hev in Hz. fsetdec.
Qed.

Lemma Sub_swap : forall im cm evs E A B,
  Sub im cm evs E A B ->
  forall evs', (forall z, z `in` evs' <-> swp z `in` evs) ->
  Sub im cm evs' (sw_env E) (sw_tt A) (sw_tt B).
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros evs'' Hev.
  - apply Sa_evs_proper with (evs := emp); [| apply swset_empty; auto].
    apply Sa_nat. apply wf_env_sw; auto.
  - apply Sa_evs_proper with (evs := emp); [| apply swset_empty; auto].
    apply Sa_top_eq. apply wf_env_sw; auto.
  - apply Sa_evs_proper with (evs := emp); [| apply swset_empty; auto].
    apply Sa_top_lt; [apply wf_env_sw; auto | apply WFS_sw; auto |].
    intro Hc. apply Hne. destruct A; simpl in Hc; try discriminate; auto.
  - apply Sa_evs_proper with (evs := emp); [| apply swset_empty; auto].
    simpl. apply Sa_fvar_pos; [apply wf_env_sw; auto |].
    apply binds_sw in Hb. simpl in Hb. auto.
  - apply Sa_evs_proper with (evs := singleton (swp X)).
    + simpl. apply Sa_fvar_neg; [apply wf_env_sw; auto |].
      apply binds_sw in Hb. simpl in Hb. auto.
    + intro z. split; intros Hz.
      * assert (z = swp X) by fsetdec. subst. apply Hev. rewrite swp_invol. fsetdec.
      * apply Hev in Hz. assert (swp z = X) by fsetdec. apply swp_eq in H. fsetdec.
  - destruct (ex_swset evs1) as [S1 HS1]. destruct (ex_swset evs2) as [S2 HS2].
    apply Sa_evs_proper with (evs := S1 `union` S2).
    + simpl. eapply Sa_arrow; [apply IH1; exact HS1 | apply IH2; exact HS2 |].
      unfold compose_cm in *.
      rewrite (swset_is_empty _ _ HS1), (swset_is_empty _ _ HS2). exact Hc.
    + intro z. split; intros Hz.
      * apply Hev. apply union_iff in Hz. apply union_iff.
        destruct Hz as [h | h]; [left; apply HS1 | right; apply HS2]; auto.
      * apply Hev in Hz. apply union_iff in Hz. apply union_iff.
        destruct Hz as [h | h]; [left; apply HS1 | right; apply HS2]; auto.
  - simpl. destruct (ex_swset L) as [L' HL'].
    apply Sa_rec_lt with (L := L'). intros X' HX'.
    assert (Hn : swp X' `notin` L).
    { intro Hc. apply HX'. apply HL'. auto. }
    specialize (IH (swp X') Hn evs'' Hev).
    rewrite sw_env_cons, swp_invol in IH. simpl in IH.
    rewrite !sw_open_var, swp_invol in IH. auto.
  - simpl. destruct (ex_swset L) as [L' HL'].
    apply Sa_rec_eq_notin with (L := L'). intros X' HX'.
    assert (Hn : swp X' `notin` L).
    { intro Hc. apply HX'. apply HL'. auto. }
    specialize (IH (swp X') Hn evs'' Hev).
    rewrite sw_env_cons, swp_invol in IH. simpl in IH.
    rewrite !sw_open_var, swp_invol in IH. auto.
  - simpl. destruct (ex_swset L) as [L' HL'].
    destruct (ex_swset evs) as [S HS].
    apply Sa_evs_proper with (evs := S `union` fv_tt (sw_tt A1)).
    + apply Sa_rec_eq_in with (L := L'). intros X' HX'.
      assert (Hn : swp X' `notin` L).
      { intro Hc. apply HX'. apply HL'. auto. }
      specialize (IH (swp X') Hn (add X' S)).
      rewrite sw_env_cons, swp_invol in IH. simpl in IH.
      rewrite !sw_open_var, swp_invol in IH. apply IH.
      intro z. split; intro h.
      * destruct (z == X') as [e | ne].
        -- subst. fsetdec.
        -- assert (z `in` S) by fsetdec. apply HS in H0. fsetdec.
      * destruct (swp z == swp X') as [e | ne].
        -- apply swp_eq in e. rewrite swp_invol in e. subst. fsetdec.
        -- assert (swp z `in` evs) by fsetdec. apply HS in H0. fsetdec.
    + intro z. split; intros Hz.
      * apply Hev. apply union_iff in Hz. apply union_iff.
        destruct Hz as [h | h]; [left; apply HS | right; apply fv_sw]; auto.
      * apply Hev in Hz. apply union_iff in Hz. apply union_iff.
        destruct Hz as [h | h]; [left; apply HS | right; apply fv_sw]; auto.
  - apply IH. intro z. rewrite Hev. rewrite Heq. tauto.
Qed.

End Swap.

Lemma sw_env_id : forall x y E,
  Rules.wf_env E -> x `notin` dom E -> y `notin` dom E -> sw_env x y E = E.
Proof.
  intros x y E H. induction H as [| E X im H IH Hn | E z T H IH Hw Hn]; intros Hx Hy.
  - reflexivity.
  - rewrite sw_env_cons. simpl in *.
    assert (Hs : swp x y X = X) by (unfold swp; destruct (X == x); destruct (X == y); fsetdec).
    rewrite Hs. simpl. rewrite IH; [reflexivity | fsetdec | fsetdec].
  - rewrite sw_env_cons. simpl in *.
    assert (Hs : swp x y z = z) by (unfold swp; destruct (z == x); destruct (z == y); fsetdec).
    rewrite Hs. rewrite sw_tt_id.
    + rewrite IH; [reflexivity | fsetdec | fsetdec].
    + intro Hc. destruct (WFS_fv _ _ Hw _ Hc) as [bm Hb]. apply binds_In in Hb. fsetdec.
    + intro Hc. destruct (WFS_fv _ _ Hw _ Hc) as [bm Hb]. apply binds_In in Hb. fsetdec.
Qed.

Lemma Sub_rename : forall im cm evs E A B X0 X,
  Sub im cm evs (X0 ~ Rules.bind_sub im ++ E) (open_tt A (typ_fvar X0)) (open_tt B (typ_fvar X0)) ->
  Rules.wf_env E -> X0 `notin` dom E -> X `notin` dom E ->
  X0 `notin` fv_tt A -> X0 `notin` fv_tt B -> X `notin` fv_tt A -> X `notin` fv_tt B ->
  forall evs', (forall z, z `in` evs' <-> swp X0 X z `in` evs) ->
  Sub im cm evs' (X ~ Rules.bind_sub im ++ E) (open_tt A (typ_fvar X)) (open_tt B (typ_fvar X)).
Proof.
  intros im cm evs E A B X0 X H Hwf H1 H2 H3 H4 H5 H6 evs' Hev.
  pose proof (Sub_swap X0 X _ _ _ _ _ _ H evs' Hev) as HS.
  rewrite sw_env_cons in HS. simpl in HS.
  assert (Hs : swp X0 X X0 = X) by (unfold swp; destruct (X0 == X0); [auto | congruence]).
  rewrite Hs in HS. rewrite !sw_open_var in HS. rewrite Hs in HS.
  rewrite (sw_tt_id X0 X A H3 H5), (sw_tt_id X0 X B H4 H6) in HS.
  rewrite (sw_env_id X0 X E Hwf H1 H2) in HS. auto.
Qed.

Lemma Sub_fv : forall im cm evs E A B, Sub im cm evs E A B ->
  forall Z, Z `in` fv_tt A \/ Z `in` fv_tt B -> exists bm, binds Z (Rules.bind_sub bm) E.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Z HZ; simpl in HZ.
  - fsetdec.
  - fsetdec.
  - destruct HZ as [HZ | HZ]; [eapply WFS_fv; eauto | fsetdec].
  - assert (Z = X) by fsetdec. subst. eauto.
  - assert (Z = X) by fsetdec. subst. eauto.
  - assert (Hu : Z `in` fv_tt A1 \/ Z `in` fv_tt B1 \/ Z `in` fv_tt A2 \/ Z `in` fv_tt B2) by fsetdec.
    destruct Hu as [h | [h | [h | h]]]; [eapply IH1 | eapply IH1 | eapply IH2 | eapply IH2]; eauto.
  - destruct (atom_fresh (L `union` singleton Z `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
    destruct (IH X ltac:(fsetdec) Z) as [bm Hb].
    { pose proof (fv_open_lower A1 X). pose proof (fv_open_lower A2 X). fsetdec. }
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; [exfalso; fsetdec | eauto].
  - destruct (atom_fresh (L `union` singleton Z `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
    destruct (IH X ltac:(fsetdec) Z) as [bm Hb].
    { pose proof (fv_open_lower A1 X). pose proof (fv_open_lower A2 X). fsetdec. }
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; [exfalso; fsetdec | eauto].
  - destruct (atom_fresh (L `union` singleton Z `union` fv_tt A1 `union` fv_tt A2)) as [X HX].
    destruct (IH X ltac:(fsetdec) Z) as [bm Hb].
    { pose proof (fv_open_lower A1 X). pose proof (fv_open_lower A2 X). fsetdec. }
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; [exfalso; fsetdec | eauto].
  - apply IH; auto.
Qed.

Lemma Sub_evs_binds : forall im cm evs E A B, Sub im cm evs E A B ->
  forall Z, Z `in` evs -> exists bm, binds Z (Rules.bind_sub bm) E.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Z HZ.
  - unfold emp in HZ. fsetdec.
  - unfold emp in HZ. fsetdec.
  - unfold emp in HZ. fsetdec.
  - unfold emp in HZ. fsetdec.
  - assert (Z = X) by fsetdec. subst. eauto.
  - apply union_iff in HZ. destruct HZ as [h | h]; [eapply IH1 | eapply IH2]; eauto.
  - destruct (atom_fresh (L `union` singleton Z)) as [X HX].
    destruct (IH X ltac:(fsetdec) Z HZ) as [bm Hb].
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; [exfalso; fsetdec | eauto].
  - destruct (atom_fresh (L `union` singleton Z)) as [X HX].
    destruct (IH X ltac:(fsetdec) Z HZ) as [bm Hb].
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; [exfalso; fsetdec | eauto].
  - apply union_iff in HZ. destruct HZ as [h | h].
    + destruct (atom_fresh (L `union` singleton Z)) as [X HX].
      destruct (IH X ltac:(fsetdec) Z ltac:(fsetdec)) as [bm Hb].
      apply binds_cons_iff in Hb. destruct Hb as [[? ?] | ?]; [exfalso; fsetdec | eauto].
    + eapply Sub_fv; [eapply Sa_rec_eq_in; eauto | left; simpl; auto].
  - apply IH. rewrite Heq. auto.
Qed.

(* ---------- posvar facts ---------- *)

Lemma rel_flip_neg : forall i, rel (flip_im i) i = Neg.
Proof. intros []; reflexivity. Qed.

Lemma posvar_refl : forall C, type C -> forall Z m, Z `notin` fv_tt C -> posvar m Z C C.
Proof.
  intros C H. induction H; intros Z m HZ; simpl in HZ.
  - apply pos_top. constructor.
  - apply pos_nat.
  - apply pos_fvar_y. fsetdec.
  - apply pos_arrow; [apply IHtype1 | apply IHtype2]; fsetdec.
  - apply pos_rec_t with (L := L); auto.
Qed.

Lemma posvar_mu_inv : forall m Z A1 A2,
  posvar m Z (typ_mu A1) (typ_mu A2) ->
  (exists L, (forall Y, Y `notin` L `union` singleton Z -> posvar m Z (open_tt A1 (typ_fvar Y)) (open_tt A2 (typ_fvar Y))) /\
             (forall Y, Y `notin` L `union` singleton Z -> posvar Pos Y (open_tt A1 (typ_fvar Y)) (open_tt A2 (typ_fvar Y)))) \/
  (A1 = A2 /\ Z `notin` fv_tt A1 /\
   exists L, forall Y, Y `notin` L `union` singleton Z -> type (open_tt A1 (typ_fvar Y))).
Proof.
  intros m Z A1 A2 H. inversion H; subst.
  - left. eauto.
  - right. repeat split; auto. eauto.
Qed.

Lemma posvar_mu_open : forall m Z A1 A2,
  posvar m Z (typ_mu A1) (typ_mu A2) ->
  exists L, forall Y, Y `notin` L -> posvar m Z (open_tt A1 (typ_fvar Y)) (open_tt A2 (typ_fvar Y)).
Proof.
  intros m Z A1 A2 H. destruct (posvar_mu_inv _ _ _ _ H) as [[L [H1 H2]] | [E1 [E2 [L H3]]]].
  - exists (L `union` singleton Z). intros. apply H1. auto.
  - subst A2. exists (L `union` singleton Z `union` fv_tt A1). intros Y HY.
    apply posvar_refl; [apply H3; fsetdec |].
    pose proof (fv_open_upper A1 Y). fsetdec.
Qed.

Lemma posvar_arrow_inv : forall m Z A1 A2 B1 B2,
  posvar m Z (typ_arrow A1 A2) (typ_arrow B1 B2) ->
  posvar (flip_im m) Z B1 A1 /\ posvar m Z A2 B2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma posvar_fvar_neg : forall Z, ~ posvar Neg Z (typ_fvar Z) (typ_fvar Z).
Proof. intros Z H. inversion H; subst; congruence. Qed.

Lemma Sub_D : forall im cm evs E A B, Sub im cm evs E A B ->
  forall Z bm, binds Z (Rules.bind_sub bm) E -> posvar (rel bm im) Z A B -> Z `notin` evs.
Proof.
  intros im cm evs E A B H.
  induction H as [E im Hwf | E im Hwf | E im A Hwf Hws Hne | E X im Hwf Hb | E X im Hwf Hb
    | E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im H1 IH1 H2 IH2 Hc
    | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH | L A1 A2 evs E im H IH
    | im cm evs evs' E A1 A2 H IH Heq]; intros Z bm Hbd Hp.
  - unfold emp. fsetdec.
  - unfold emp. fsetdec.
  - unfold emp. fsetdec.
  - unfold emp. fsetdec.
  - destruct (Z == X) as [e | ne].
    + subst. pose proof (wf_env_uniq _ Hwf).
      pose proof (binds_unique _ _ _ _ _ Hbd Hb H) as Heq. inversion Heq; subst.
      exfalso. rewrite rel_flip_neg in Hp.
      apply (posvar_fvar_neg X). exact Hp.
    + fsetdec.
  - apply posvar_arrow_inv in Hp. destruct Hp as [P1 P2].
    rewrite <- rel_flip in P1.
    pose proof (IH1 Z bm Hbd P1). pose proof (IH2 Z bm Hbd P2). fsetdec.
  - assert (Hev : evs [=] {}).
    { destruct (atom_fresh L) as [X HX]. eapply Lt_empty; eauto. }
    fsetdec.
  - destruct (posvar_mu_open _ _ _ _ Hp) as [L1 HL1].
    destruct (atom_fresh (L `union` L1 `union` singleton Z)) as [X HX].
    apply (IH X ltac:(fsetdec) Z bm ltac:(apply binds_cons_3; eauto) (HL1 X ltac:(fsetdec))).
  - assert (HS : Sub im Eq (evs `union` fv_tt A1) E (typ_mu A1) (typ_mu A2)) by (eapply Sa_rec_eq_in; eauto).
    destruct (posvar_mu_inv _ _ _ _ Hp) as [[L1 [HL1 HL2]] | [E1 [E2 [L1 HL3]]]].
    + exfalso.
      destruct (atom_fresh (L `union` L1 `union` singleton Z)) as [X HX].
      assert (Hx : X `notin` add X evs).
      { apply (IH X ltac:(fsetdec) X im ltac:(apply binds_cons_2; auto) ltac:(rewrite rel_same; apply HL2; fsetdec)). }
      fsetdec.
    + subst A2.
      destruct (atom_fresh (L `union` L1 `union` singleton Z `union` fv_tt A1)) as [X HX].
      assert (Hx : Z `notin` add X evs).
      { apply (IH X ltac:(fsetdec) Z bm ltac:(apply binds_cons_3; eauto)).
        apply posvar_refl; [apply HL3; fsetdec |].
        pose proof (fv_open_upper A1 X). fsetdec. }
      apply notin_union; [fsetdec | auto].
  - pose proof (IH Z bm Hbd Hp). fsetdec.
Qed.

Lemma Sub_Hempty : forall im cm evs E A B, Sub im cm evs E A B ->
  (forall Z bm, binds Z (Rules.bind_sub bm) E -> posvar (rel bm im) Z A B) ->
  evs [=] {}.
Proof.
  intros im cm evs E A B H Hp z. split; intros Hz.
  - exfalso. destruct (Sub_evs_binds _ _ _ _ _ _ H z Hz) as [bm Hb].
    exact (Sub_D _ _ _ _ _ _ H z bm Hb (Hp z bm Hb) Hz).
  - fsetdec.
Qed.

Lemma binds_undrop : forall X E,
  binds X bind_sub (map drop_im E) -> exists bm, binds X (Rules.bind_sub bm) E.
Proof.
  induction E as [|[Y b] E IH]; intros H.
  - inversion H.
  - simpl in H. apply binds_cons_iff in H. destruct H as [[? ?] | ?].
    + subst. destruct b; simpl in *; [eexists; apply binds_cons_2; eauto | discriminate].
    + destruct (IH H) as [bm Hb]. eauto using binds_cons_3.
Qed.

Lemma WFS_lift : forall E A, WFS E A ->
  forall E', E = map drop_im E' -> Rules.WFS E' A.
Proof.
  intros E A H. induction H as [E | E | X E Hb | E A B H1 IH1 H2 IH2 | L E A H IH]; intros E' HE; subst.
  - constructor.
  - constructor.
  - destruct (binds_undrop _ _ Hb) as [bm Hb']. econstructor; eauto.
  - constructor; auto.
  - apply Rules.WFS_rec with (L := L) (im := Pos). intros X HX.
    apply IH; auto.
Qed.

Lemma Amber_WFS : forall E A B, sub_amber2 E A B -> WFS E A /\ WFS E B.
Proof.
  intros E A B H. induction H as [E Hwf | E A Hws Hwf | E X Hb Hwf | E A1 A2 B1 B2 H1 IH1 H2 IH2 | E A B L H IH Hpv].
  - split; constructor.
  - split; auto. constructor.
  - split; constructor; auto.
  - destruct IH1, IH2. split; constructor; auto.
  - split; apply WFS_rec with (L := L); intros X HX; destruct (IH X HX); auto.
Qed.

Lemma mode_cases : forall bm im, bm = im \/ bm = flip_im im.
Proof. intros [] []; simpl; auto. Qed.

Lemma Sub_refl : forall E C, WFS E C ->
  forall E' im, E = map drop_im E' -> Rules.wf_env E' -> exists evs, Sub im Eq evs E' C C.
Proof.
  intros E C H. induction H as [E | E | X E Hb | E A B H1 IH1 H2 IH2 | L E A H IH]; intros E' im HE Hwf; subst.
  - exists emp. apply Sa_top_eq; auto.
  - exists emp. apply Sa_nat; auto.
  - destruct (binds_undrop _ _ Hb) as [bm Hb'].
    destruct (mode_cases bm im) as [e | e]; subst bm.
    + exists emp. apply Sa_fvar_pos; auto.
    + exists (singleton X). apply Sa_fvar_neg; auto.
  - destruct (IH1 E' (flip_im im) eq_refl Hwf) as [evs1 Hs1].
    destruct (IH2 E' im eq_refl Hwf) as [evs2 Hs2].
    exists (evs1 `union` evs2). eapply Sa_arrow; [exact Hs1 | exact Hs2 | reflexivity].
  - destruct (atom_fresh (L `union` dom E' `union` fv_tt A)) as [X0 HX0].
    assert (Hwf'' : Rules.wf_env (X0 ~ Rules.bind_sub im ++ E')) by (constructor; auto).
    destruct (IH X0 ltac:(fsetdec) (X0 ~ Rules.bind_sub im ++ E') im eq_refl Hwf'') as [evs0 Hs0].
    destruct (AtomSetImpl.mem X0 evs0) eqn:Hm.
    + apply AtomSetImpl.mem_2 in Hm.
      exists (AtomSetImpl.remove X0 evs0 `union` fv_tt A).
      apply Sa_rec_eq_in with (L := L `union` dom E' `union` fv_tt A `union` singleton X0 `union` evs0).
      intros X HX.
      eapply Sub_rename; [exact Hs0 | exact Hwf | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec |].
      intro z. unfold swp. destruct (z == X0) as [e1 | n1]; simpl; [| destruct (z == X) as [e2 | n2]; simpl];
        split; intros h; fsetdec.
    + exists evs0.
      assert (Hm' : X0 `notin` evs0) by (intro Hc; apply AtomSetImpl.mem_1 in Hc; congruence).
      apply Sa_rec_eq_notin with (L := L `union` dom E' `union` fv_tt A `union` singleton X0 `union` evs0).
      intros X HX.
      eapply Sub_rename; [exact Hs0 | exact Hwf | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec |].
      intro z. unfold swp. destruct (z == X0) as [e1 | n1]; simpl; [| destruct (z == X) as [e2 | n2]; simpl];
        split; intros h; fsetdec.
Qed.

Lemma posvar_ctx_open : forall E' im A B,
  (forall Z bm, binds Z (Rules.bind_sub bm) E' -> posvar (rel bm im) Z (typ_mu A) (typ_mu B)) ->
  exists L, forall Y, Y `notin` L -> forall Z bm, binds Z (Rules.bind_sub bm) E' ->
    posvar (rel bm im) Z (open_tt A (typ_fvar Y)) (open_tt B (typ_fvar Y)).
Proof.
  induction E' as [|[Y b] E' IH]; intros im A B Hp.
  - exists {}. intros Y HY Z bm Hb. inversion Hb.
  - destruct (IH im A B) as [L1 HL1].
    { intros Z bm Hb. apply Hp. apply binds_cons_3. auto. }
    destruct b as [bm0 | T].
    + destruct (posvar_mu_open _ _ _ _ (Hp Y bm0 (binds_cons_2 _ _ _ _ _ _ eq_refl eq_refl))) as [L2 HL2].
      exists (L1 `union` L2). intros Y0 HY0 Z bm Hb.
      apply binds_cons_iff in Hb. destruct Hb as [[e1 e2] | Hb].
      * inversion e2; subst. apply HL2. fsetdec.
      * apply HL1; [fsetdec | auto].
    + exists L1. intros Y0 HY0 Z bm Hb.
      apply binds_cons_iff in Hb. destruct Hb as [[e1 e2] | Hb].
      * discriminate.
      * apply HL1; [fsetdec | auto].
Qed.

Lemma Sub_complete : forall E A B, sub_amber2 E A B ->
  forall E' im, E = map drop_im E' -> Rules.wf_env E' ->
  (forall Z bm, binds Z (Rules.bind_sub bm) E' -> posvar (rel bm im) Z A B) ->
  exists cm evs, Sub im cm evs E' A B.
Proof.
  intros E A B H. induction H as [E Hwf | E A Hws Hwf | E X Hb Hwf | E A1 A2 B1 B2 H1 IH1 H2 IH2 | E A B L H IH Hpv];
    intros E' im HE Hwf' Hp; subst.
  - exists Eq, emp. apply Sa_nat; auto.
  - destruct A; [ (exists Eq, emp; apply Sa_top_eq; assumption) | | | | | ];
      try (exists Lt, emp; apply Sa_top_lt; [assumption | eapply WFS_lift; [exact Hws | reflexivity] | discriminate]).
  - destruct (binds_undrop _ _ Hb) as [bm Hb'].
    destruct (mode_cases bm im) as [e | e]; subst bm.
    + exists Eq, emp. apply Sa_fvar_pos; auto.
    + exists Eq, (singleton X). apply Sa_fvar_neg; auto.
  - assert (Hp1 : forall Z bm, binds Z (Rules.bind_sub bm) E' -> posvar (rel bm (flip_im im)) Z B1 A1).
    { intros Z bm Hb. rewrite rel_flip. exact (proj1 (posvar_arrow_inv _ _ _ _ _ _ (Hp Z bm Hb))). }
    assert (Hp2 : forall Z bm, binds Z (Rules.bind_sub bm) E' -> posvar (rel bm im) Z A2 B2).
    { intros Z bm Hb. exact (proj2 (posvar_arrow_inv _ _ _ _ _ _ (Hp Z bm Hb))). }
    destruct (IH1 E' (flip_im im) eq_refl Hwf' Hp1) as [cm1 [evs1 Hs1]].
    destruct (IH2 E' im eq_refl Hwf' Hp2) as [cm2 [evs2 Hs2]].
    pose proof (Sub_Hempty _ _ _ _ _ _ Hs1 Hp1) as He1.
    pose proof (Sub_Hempty _ _ _ _ _ _ Hs2 Hp2) as He2.
    destruct cm1, cm2.
    + exists Lt, (evs1 `union` evs2). eapply Sa_arrow; [exact Hs1 | exact Hs2 | reflexivity].
    + exists Lt, (evs1 `union` evs2). eapply Sa_arrow; [exact Hs1 | exact Hs2 |].
      simpl. rewrite (empty_is_empty _ He2). reflexivity.
    + exists Lt, (evs1 `union` evs2). eapply Sa_arrow; [exact Hs1 | exact Hs2 |].
      simpl. rewrite (empty_is_empty _ He1). reflexivity.
    + exists Eq, (evs1 `union` evs2). eapply Sa_arrow; [exact Hs1 | exact Hs2 | reflexivity].
  - destruct (atom_fresh L) as [X1 HX1].
    destruct (posvar_mu_inv _ _ _ _ (Hpv X1 HX1)) as [[L1 [_ HL2]] | [Heq [Hfv [L1 Htyp]]]].
    + destruct (posvar_ctx_open E' im A B Hp) as [L0 HL0].
      destruct (atom_fresh (L `union` L1 `union` singleton X1 `union` L0 `union` dom E' `union` fv_tt A `union` fv_tt B)) as [X0 HX0].
      assert (Hwf'' : Rules.wf_env (X0 ~ Rules.bind_sub im ++ E')) by (constructor; auto).
      assert (Hp'' : forall Z bm, binds Z (Rules.bind_sub bm) (X0 ~ Rules.bind_sub im ++ E') ->
                posvar (rel bm im) Z (open_tt A (typ_fvar X0)) (open_tt B (typ_fvar X0))).
      { intros Z bm Hb. apply binds_cons_iff in Hb. destruct Hb as [[e1 e2] | Hb].
        - inversion e2; subst. rewrite rel_same. apply HL2. fsetdec.
        - apply HL0; [fsetdec | auto]. }
      destruct (IH X0 ltac:(fsetdec) (X0 ~ Rules.bind_sub im ++ E') im eq_refl Hwf'' Hp'')
        as [cm [evs0 Hs0]].
      pose proof (Sub_Hempty _ _ _ _ _ _ Hs0 Hp'') as He0.
      destruct cm.
      * exists Lt, {}.
        apply Sa_rec_lt with (L := dom E' `union` fv_tt A `union` fv_tt B `union` singleton X0).
        intros X HX.
        eapply Sub_rename; [exact Hs0 | exact Hwf' | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec |].
        intro z. split; intro h; exfalso;
        [ clear - h; fsetdec | pose proof (proj1 (He0 _) h) as h2; clear - h2; fsetdec ].
      * exists Eq, {}.
        apply Sa_rec_eq_notin with (L := dom E' `union` fv_tt A `union` fv_tt B `union` singleton X0).
        intros X HX.
        eapply Sub_rename; [exact Hs0 | exact Hwf' | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec | fsetdec |].
        intro z. split; intro h; exfalso;
        [ clear - h; fsetdec | pose proof (proj1 (He0 _) h) as h2; clear - h2; fsetdec ].
    + subst B.
      assert (HW : WFS (map drop_im E') (typ_mu A)).
      { apply WFS_rec with (L := L). intros X HX. destruct (Amber_WFS _ _ _ (H X HX)). auto. }
      destruct (Sub_refl _ _ HW E' im eq_refl Hwf') as [evs Hs].
      exists Eq, evs. auto.
Qed.

Theorem pos_esa_complete_final: forall A B,
    sub_amber2 nil A B ->
    exists cm evs, Sub Pos cm evs nil A B.
Proof.
  intros A B H.
  eapply Sub_complete; [exact H | reflexivity | constructor |].
  intros Z bm Hb. inversion Hb.
Qed.
