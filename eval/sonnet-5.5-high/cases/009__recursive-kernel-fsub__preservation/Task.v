Require Import Rules.

Set Implicit Arguments.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

(* ==== MODULE DEFS ==== *)

Fixpoint fv_tt (T : typ) {struct T} : atoms :=
  match T with
  | typ_nat => {}
  | typ_top => {}
  | typ_bvar J => {}
  | typ_fvar X => {{X}}
  | typ_arrow T1 T2 => (fv_tt T1) \u (fv_tt T2)
  | typ_all T1 T2 => (fv_tt T1) \u (fv_tt T2)
  | typ_mu T1 => fv_tt T1
  | typ_label l T1 => fv_tt T1
  | typ_rcd_nil => {}
  | typ_rcd_cons i T1 T2 => (fv_tt T1) \u (fv_tt T2)
  end.

Fixpoint fv_te (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar _ => {}
  | exp_abs V e1 => (fv_tt V) \u (fv_te e1)
  | exp_app e1 e2 => (fv_te e1) \u (fv_te e2)
  | exp_tabs V e1 => (fv_tt V) \u (fv_te e1)
  | exp_tapp e1 V => (fv_tt V) \u (fv_te e1)
  | exp_nat => {}
  | exp_unfold V e1 => (fv_tt V) \u (fv_te e1)
  | exp_fold V e1 => (fv_tt V) \u (fv_te e1)
  | exp_rcd_nil => {}
  | exp_rcd_cons i e1 e2 => (fv_te e1) \u (fv_te e2)
  | exp_rcd_proj e1 i => fv_te e1
  end.

Fixpoint fv_ee (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar x => {{x}}
  | exp_abs V e1 => (fv_ee e1)
  | exp_app e1 e2 => (fv_ee e1) \u (fv_ee e2)
  | exp_tabs V e1 => (fv_ee e1)
  | exp_tapp e1 V => (fv_ee e1)
  | exp_nat => {}
  | exp_unfold V e1 => (fv_ee e1)
  | exp_fold V e1 => (fv_ee e1)
  | exp_rcd_nil => {}
  | exp_rcd_cons i e1 e2 => (fv_ee e1) \u (fv_ee e2)
  | exp_rcd_proj e1 i => fv_ee e1
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_nat => typ_nat
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else (typ_fvar X)
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_mu T1 => typ_mu (subst_tt Z U T1)
  | typ_label l T1 => typ_label l (subst_tt Z U T1)
  | typ_rcd_nil => typ_rcd_nil
  | typ_rcd_cons i T1 T2 => typ_rcd_cons i (subst_tt Z U T1) (subst_tt Z U T2)
  end.

Definition subst_tb (Z : atom) (P : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z P T)
  | bind_typ T => bind_typ (subst_tt Z P T)
  end.

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs (subst_tt Z U V) (subst_te Z U e1)
  | exp_app e1 e2 => exp_app (subst_te Z U e1) (subst_te Z U e2)
  | exp_tabs V e1 => exp_tabs (subst_tt Z U V) (subst_te Z U e1)
  | exp_tapp e1 V => exp_tapp (subst_te Z U e1) (subst_tt Z U V)
  | exp_nat => exp_nat
  | exp_unfold V e1 => exp_unfold (subst_tt Z U V) (subst_te Z U e1)
  | exp_fold V e1 => exp_fold (subst_tt Z U V) (subst_te Z U e1)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (subst_te Z U e1) (subst_te Z U e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (subst_te Z U e1) i
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => if x == z then u else e
  | exp_abs V e1 => exp_abs V (subst_ee z u e1)
  | exp_app e1 e2 => exp_app (subst_ee z u e1) (subst_ee z u e2)
  | exp_tabs V e1 => exp_tabs V (subst_ee z u e1)
  | exp_tapp e1 V => exp_tapp (subst_ee z u e1) V
  | exp_nat => exp_nat
  | exp_unfold V e1 => exp_unfold V (subst_ee z u e1)
  | exp_fold V e1 => exp_fold V (subst_ee z u e1)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (subst_ee z u e1) (subst_ee z u e2)
  | exp_rcd_proj e1 i => exp_rcd_proj (subst_ee z u e1) i
  end.

(* ==== MODULE A ==== *)

Require Import Lia.

Lemma A_open_tt_rec_core : forall T j V i U, i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) -> T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal;
    try (eapply IHT; [|eauto]; lia);
    try (eapply IHT1; [|eauto]; lia);
    try (eapply IHT2; [|eauto]; lia);
    try (eapply IHT; eauto).
  all: try (match goal with |- typ_bvar ?n = _ => destruct (j === n); destruct (i === n); subst; simpl in *; try congruence; try (destruct (n === n); congruence) end).
  all: reflexivity.
Qed.

Lemma open_tt_rec_type : forall T U K, type T -> open_tt_rec K U T = T.
Proof.
  intros T U K Ht. revert K.
  induction Ht as [ | | X |T1 T2 H1 IH1 H2 IH2|L T H IH|L T1 T2 H1 IH1 H2 IH2|l A H IH | | i T1 T2 H1 IH1 H2 IH2 Hr];
    intros K; simpl; f_equal; auto.
  - pick fresh X.
    specialize (IH X ltac:(auto) (S K)).
    symmetry. eapply A_open_tt_rec_core with (j := 0) (V := X); [lia|].
    unfold open_tt in IH. symmetry. exact IH.
  - pick fresh X.
    specialize (IH2 X ltac:(auto) (S K)).
    symmetry. eapply A_open_tt_rec_core with (j := 0) (V := X); [lia|].
    unfold open_tt in IH2. symmetry. exact IH2.
Qed.

Lemma subst_tt_fresh : forall Z U T, Z \notin fv_tt T -> subst_tt Z U T = T.
Proof.
  induction T; simpl; intros; f_equal; auto.
  destruct (a == Z); [subst; fsetdec | reflexivity].
Qed.

Lemma subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P -> subst_tt X P (open_tt_rec k T2 T1) = open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof.
  induction T1; intros T2 X P k WP; simpl; f_equal; auto.
  - destruct (k === n); reflexivity.
  - destruct (a == X); [subst; symmetry; apply open_tt_rec_type; auto | reflexivity].
Qed.

Lemma subst_tt_open_tt : forall T1 T2 X P,
  type P -> subst_tt X P (open_tt T1 T2) = open_tt (subst_tt X P T1) (subst_tt X P T2).
Proof.
  intros. unfold open_tt. apply subst_tt_open_tt_rec; auto.
Qed.

Lemma subst_tt_open_tt_var : forall X Y P T,
  Y <> X -> type P -> open_tt (subst_tt X P T) (typ_fvar Y) = subst_tt X P (open_tt T (typ_fvar Y)).
Proof.
  intros. rewrite subst_tt_open_tt; auto. simpl.
  destruct (Y == X); [congruence | reflexivity].
Qed.

Lemma subst_tt_intro : forall X T2 U, X \notin fv_tt T2 -> type U ->
  open_tt T2 U = subst_tt X U (open_tt T2 (typ_fvar X)).
Proof.
  intros. rewrite subst_tt_open_tt; auto. simpl.
  destruct (X == X); [|congruence].
  rewrite subst_tt_fresh; auto.
Qed.

Lemma A_rt_type_subst : forall X P T, rt_type T -> rt_type (subst_tt X P T).
Proof. intros. destruct H; simpl; constructor. Qed.

Lemma subst_tt_type : forall T X P, type T -> type P -> type (subst_tt X P T).
Proof.
  intros T X P Ht HP.
  induction Ht as [ | | Y | T1 T2 H1 IH1 H2 IH2 | L T H IH | L T1 T2 H1 IH1 H2 IH2 | l A H IH | | i T1 T2 H1 IH1 H2 IH2 Hr ];
    simpl.
  - apply type_top.
  - apply type_nat.
  - destruct (Y == X); [auto | apply type_var].
  - apply type_arrow; auto.
  - apply type_mu with (L := L \u {{X}}). intros Z HZ.
    rewrite subst_tt_open_tt_var; auto.
  - apply type_all with (L := L \u {{X}}); auto. intros Z HZ.
    rewrite subst_tt_open_tt_var; auto.
  - apply type_label; auto.
  - apply type_rcd_nil.
  - apply type_rcd_cons; auto. apply A_rt_type_subst; auto.
Qed.

Lemma type_open_tt : forall L T U,
  (forall X, X \notin L -> type (open_tt T (typ_fvar X))) -> type U -> type (open_tt T U).
Proof.
  intros L T U H HU.
  pick fresh X for (L \u fv_tt T).
  rewrite (subst_tt_intro (X := X)); auto.
  apply subst_tt_type; auto.
Qed.

Lemma fv_tt_open_tt_rec_upper : forall T U K, fv_tt (open_tt_rec K U T) [<=] fv_tt T \u fv_tt U.
Proof.
  induction T; intros U K; simpl;
    repeat match goal with
      | H : forall (U:typ) (K:nat), _ |- _ =>
          pose proof (H U K); pose proof (H U (S K)); clear H
      end;
    try (destruct (K === n)); simpl; fsetdec.
Qed.

Lemma fv_tt_open_tt_rec_lower : forall T U K, fv_tt T [<=] fv_tt (open_tt_rec K U T).
Proof.
  induction T; intros U K; simpl;
    repeat match goal with
      | H : forall (U:typ) (K:nat), _ |- _ =>
          pose proof (H U K); pose proof (H U (S K)); clear H
      end;
    try (destruct (K === n)); simpl; fsetdec.
Qed.

Lemma rt_type_subst : forall X P T, rt_type T -> rt_type (subst_tt X P T).
Proof. exact A_rt_type_subst. Qed.

Lemma Tlookup_subst_some : forall i T t X P,
  Tlookup i T = Some t -> Tlookup i (subst_tt X P T) = Some (subst_tt X P t).
Proof.
  intros i T. induction T as [ | | n | x | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T0 IH | l T0 IH | | v T1 IH1 T2 IHT2 ]; simpl; intros; try discriminate.
  destruct (v == i); auto. inversion H; subst; auto.
Qed.

Lemma collectLabel_Tlookup : forall i T,
  i `in` collectLabel T <-> exists t, Tlookup i T = Some t.
Proof.
  intros i T. induction T as [ | | n | x | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T0 IH | l T0 IH | | v T1 IH1 T2 IHT2 ]; simpl; try (split; [intro; fsetdec | intros [t H]; discriminate]).
  destruct (v == i).
  - subst. split; intros; [eauto | fsetdec].
  - rewrite <- IHT2. split; intros; fsetdec.
Qed.

Lemma collectLabel_subst : forall E X P T,
  rt_type T -> WF E T -> collectLabel (subst_tt X P T) [=] collectLabel T.
Proof.
  intros E X P T. induction T as [ | | n | x | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T0 IH | l T0 IH | | v T1 IH1 T2 IHT2 ]; intros Hr Hw; try (inversion Hr; fail); simpl; try reflexivity.
  inversion Hw; subst.
  assert (collectLabel (subst_tt X P T2) [=] collectLabel T2).
  { inversion H5; subst; [apply IHT2; auto | apply IHT2; auto]. }
  fsetdec.
Qed.

Lemma Tlookup_subst_inv : forall E i T t' X P,
  rt_type T -> WF E T -> Tlookup i (subst_tt X P T) = Some t' ->
  exists t, Tlookup i T = Some t /\ t' = subst_tt X P t.
Proof.
  intros E i T. induction T as [ | | n | x | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T0 IH | l T0 IH | | v T1 IH1 T2 IHT2 ]; intros t' X P Hr Hw Hl; try (inversion Hr; fail); simpl in Hl; try discriminate.
  inversion Hw; subst. simpl in *.
  destruct (v == i).
  - inversion Hl; subst. eauto.
  - eapply IHT2; eauto.
Qed.

Lemma Tlookup_WF : forall E i T t, WF E T -> Tlookup i T = Some t -> WF E t.
Proof.
  intros E i T. induction T as [ | | n | x | T1 IH1 T2 IH2 | T1 IH1 T2 IH2 | T0 IH | l T0 IH | | v T1 IH1 T2 IHT2 ]; intros t Hw Hl; simpl in Hl; try discriminate.
  inversion Hw; subst.
  destruct (v == i).
  - inversion Hl; subst; auto.
  - eapply IHT2; eauto.
Qed.

(* --- well-formedness / environments --- *)

Lemma WF_type : forall E T, WF E T -> type T.
Proof.
  intros E T H. induction H; eauto using type.
Qed.

Lemma WF_fv : forall E T, WF E T -> fv_tt T [<=] dom E.
Proof.
  intros E T H.
  induction H as [E0|E0|U E0 Y Hb|E0 A B H1 IH1 H2 IH2|L E0 T1 T2 H1 IH1 H2 IH2|L E0 A H1 IH1 H2 IH2|E0 A l H1 IH1|E0|E0 i T1 T2 H1 IH1 H2 IH2 Hr Hn];
    simpl; try fsetdec.
  - apply binds_In in Hb. fsetdec.
  - pick fresh X for (L \u fv_tt T2 \u dom E0).
    specialize (IH2 X ltac:(auto)). simpl in IH2.
    pose proof (fv_tt_open_tt_rec_lower T2 (typ_fvar X) 0) as Hl.
    unfold open_tt in IH2. fsetdec.
  - pick fresh X for (L \u fv_tt A \u dom E0).
    specialize (IH1 X ltac:(auto)). simpl in IH1.
    pose proof (fv_tt_open_tt_rec_lower A (typ_fvar X) 0) as Hl.
    unfold open_tt in IH1. fsetdec.
Qed.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  intros E H. induction H; auto.
Qed.

Lemma wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F; intros E H; simpl in H; auto.
  inversion H; subst; eauto.
Qed.

Lemma A_binds_mid : forall (Y:atom) (b:binding) F (X:atom) (c:binding) E,
  binds Y b (F ++ X ~ c ++ E) -> binds Y b F \/ (Y = X /\ b = c) \/ binds Y b E.
Proof.
  intros. apply binds_app_1 in H. destruct H; auto.
  apply binds_cons_1 in H. tauto.
Qed.

Lemma WF_weaken : forall F G E T,
  WF (F ++ E) T -> wf_env (F ++ G ++ E) -> WF (F ++ G ++ E) T.
Proof.
  intros F G E T H. remember (F ++ E) as H0 eqn:Heq. revert F Heq.
  induction H as [E0|E0|U E0 Y Hb|E0 A B H1 IH1 H2 IH2|L E0 T1 T2 H1 IH1 H2 IH2|L E0 A H1 IH1 H2 IH2|E0 A l H1 IH1|E0|E0 i T1 T2 H1 IH1 H2 IH2 Hr Hn];
    intros F0 Heq Hwf; subst; try solve [constructor].
  - apply WF_var with U. apply binds_weaken; auto.
  - apply WF_arrow; auto.
  - apply WF_all with (L := L \u dom (F0 ++ G ++ E)).
    + apply IH1; auto.
    + intros Y HY.
      assert (Hw : wf_env (Y ~ bind_sub T1 ++ F0 ++ G ++ E)).
      { apply wf_env_sub; auto. }
      apply (IH2 Y ltac:(auto) (Y ~ bind_sub T1 ++ F0)); [reflexivity | exact Hw].
  - apply WF_rec with (L := L \u dom (F0 ++ G ++ E)).
    + intros Y HY.
      assert (Hw : wf_env (Y ~ bind_sub typ_top ++ F0 ++ G ++ E)).
      { apply wf_env_sub; auto using WF_top. }
      apply (IH1 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F0)); [reflexivity | exact Hw].
    + intros Y HY.
      assert (Hw : wf_env (Y ~ bind_sub typ_top ++ F0 ++ G ++ E)).
      { apply wf_env_sub; auto using WF_top. }
      apply (IH2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F0)); [reflexivity | exact Hw].
  - apply WF_label; auto.
  - apply WF_rcd_cons; auto.
Qed.

Lemma wf_env_binds_WF_sub : forall E X U, wf_env E -> binds X (bind_sub U) E -> WF E U.
Proof.
  intros E X U H. induction H; intros Hb.
  - inversion Hb.
  - apply binds_cons_1 in Hb. destruct Hb as [[? Heq]|Hb].
    + inversion Heq; subst.
      eapply (@WF_weaken nil (_ ~ _)); simpl_env; auto using wf_env.
    + eapply (@WF_weaken nil (_ ~ _)); simpl_env; auto using wf_env.
  - apply binds_cons_1 in Hb. destruct Hb as [[? Heq]|Hb].
    + inversion Heq.
    + eapply (@WF_weaken nil (_ ~ _)); simpl_env; auto using wf_env.
Qed.

Lemma wf_env_binds_WF_typ : forall E x U, wf_env E -> binds x (bind_typ U) E -> WF E U.
Proof.
  intros E X U H. induction H; intros Hb.
  - inversion Hb.
  - apply binds_cons_1 in Hb. destruct Hb as [[? Heq]|Hb].
    + inversion Heq.
    + eapply (@WF_weaken nil (_ ~ _)); simpl_env; auto using wf_env.
  - apply binds_cons_1 in Hb. destruct Hb as [[? Heq]|Hb].
    + inversion Heq; subst.
      eapply (@WF_weaken nil (_ ~ _)); simpl_env; auto using wf_env.
    + eapply (@WF_weaken nil (_ ~ _)); simpl_env; auto using wf_env.
Qed.

Lemma WF_narrow : forall F X Q Q' E T,
  WF (F ++ X ~ bind_sub Q ++ E) T -> WF (F ++ X ~ bind_sub Q' ++ E) T.
Proof.
  intros F X Q Q' E T H. remember (F ++ X ~ bind_sub Q ++ E) as H0 eqn:Heq. revert F Heq.
  induction H as [E0|E0|U E0 Y Hb|E0 A B H1 IH1 H2 IH2|L E0 T1 T2 H1 IH1 H2 IH2|L E0 A H1 IH1 H2 IH2|E0 A l H1 IH1|E0|E0 i T1 T2 H1 IH1 H2 IH2 Hr Hn];
    intros F0 Heq; subst; try solve [constructor].
  - apply A_binds_mid in Hb. destruct Hb as [Hb|[[? Heq]|Hb]].
    + apply WF_var with U. apply binds_app_2; auto.
    + inversion Heq; subst. apply WF_var with Q'. apply binds_app_3. apply binds_cons_2; auto.
    + apply WF_var with U. apply binds_app_3. apply binds_cons_3; auto.
  - apply WF_arrow; auto.
  - apply WF_all with (L := L).
    + apply IH1; auto.
    + intros Y HY. apply (IH2 Y HY (Y ~ bind_sub T1 ++ F0)). reflexivity.
  - apply WF_rec with (L := L).
    + intros Y HY. apply (IH1 Y HY (Y ~ bind_sub typ_top ++ F0)). reflexivity.
    + intros Y HY. apply (IH2 Y HY (Y ~ bind_sub typ_top ++ F0)). reflexivity.
  - apply WF_label; auto.
  - apply WF_rcd_cons; auto.
Qed.

Lemma A_dom_mid : forall F (X:atom) (b:binding) E,
  dom (F ++ X ~ b ++ E) [=] dom F \u {{X}} \u dom E.
Proof.
  induction F as [|[y c] F IH]; intros; simpl; [fsetdec|].
  specialize (IH X b E). fsetdec.
Qed.

Lemma A_dom_app : forall (F E : env), dom (F ++ E) [=] dom F \u dom E.
Proof.
  induction F as [|[y c] F IH]; intros; simpl; [fsetdec|].
  specialize (IH E). fsetdec.
Qed.

Lemma wf_env_narrow : forall F X Q Q' E,
  wf_env (F ++ X ~ bind_sub Q ++ E) -> WF E Q' -> wf_env (F ++ X ~ bind_sub Q' ++ E).
Proof.
  induction F; intros X Q Q' E H HQ; simpl_env in *.
  - inversion H; subst. apply wf_env_sub; auto.
  - inversion H; subst.
    + apply wf_env_sub.
      * apply (IHF X Q Q' E H2 HQ).
      * apply (@WF_narrow F X Q Q' E T H3).
      * match goal with H4 : ?y `notin` dom (F ++ (X, bind_sub Q) :: E) |- _ =>
          assert (H5 : y `notin` dom (F ++ X ~ bind_sub Q ++ E)) by exact H4 end.
        rewrite A_dom_mid in H5. rewrite A_dom_mid. exact H5.
    + apply wf_env_typ.
      * apply (IHF X Q Q' E H2 HQ).
      * apply (@WF_narrow F X Q Q' E T H3).
      * match goal with H4 : ?y `notin` dom (F ++ (X, bind_sub Q) :: E) |- _ =>
          assert (H5 : y `notin` dom (F ++ X ~ bind_sub Q ++ E)) by exact H4 end.
        rewrite A_dom_mid in H5. rewrite A_dom_mid. exact H5.
Qed.

Lemma WF_strengthen_typ : forall F x U E T,
  WF (F ++ x ~ bind_typ U ++ E) T -> WF (F ++ E) T.
Proof.
  intros F x U E T H. remember (F ++ x ~ bind_typ U ++ E) as H0 eqn:Heq. revert F Heq.
  induction H as [E0|E0|U0 E0 Y Hb|E0 A B H1 IH1 H2 IH2|L E0 T1 T2 H1 IH1 H2 IH2|L E0 A H1 IH1 H2 IH2|E0 A l H1 IH1|E0|E0 i T1 T2 H1 IH1 H2 IH2 Hr Hn];
    intros F0 Heq; subst; try solve [constructor].
  - apply A_binds_mid in Hb. destruct Hb as [Hb|[[? Heq]|Hb]].
    + apply WF_var with U0. apply binds_app_2; auto.
    + inversion Heq.
    + apply WF_var with U0. apply binds_app_3; auto.
  - apply WF_arrow; auto.
  - apply WF_all with (L := L).
    + apply IH1; auto.
    + intros Y HY. apply (IH2 Y HY (Y ~ bind_sub T1 ++ F0)). reflexivity.
  - apply WF_rec with (L := L).
    + intros Y HY. apply (IH1 Y HY (Y ~ bind_sub typ_top ++ F0)). reflexivity.
    + intros Y HY. apply (IH2 Y HY (Y ~ bind_sub typ_top ++ F0)). reflexivity.
  - apply WF_label; auto.
  - apply WF_rcd_cons; auto.
Qed.

Lemma wf_env_strengthen_typ : forall F x U E,
  wf_env (F ++ x ~ bind_typ U ++ E) -> wf_env (F ++ E).
Proof.
  induction F; intros x U E H; simpl_env in *.
  - eapply wf_env_tail with (F := x ~ bind_typ U). simpl_env. exact H.
  - inversion H; subst.
    + apply wf_env_sub.
      * apply (IHF x U E H2).
      * apply (@WF_strengthen_typ F x U E T H3).
      * match goal with H4 : ?y `notin` dom (F ++ (x, bind_typ U) :: E) |- _ =>
          assert (H5 : y `notin` dom (F ++ x ~ bind_typ U ++ E)) by exact H4;
          rewrite A_dom_mid in H5; rewrite A_dom_app; simpl in *; fsetdec end.
    + apply wf_env_typ.
      * apply (IHF x U E H2).
      * apply (@WF_strengthen_typ F x U E T H3).
      * match goal with H4 : ?y `notin` dom (F ++ (x, bind_typ U) :: E) |- _ =>
          assert (H5 : y `notin` dom (F ++ x ~ bind_typ U ++ E)) by exact H4;
          rewrite A_dom_mid in H5; rewrite A_dom_app; simpl in *; fsetdec end.
Qed.

Lemma WF_subst : forall F X Q E P T,
  WF (F ++ X ~ bind_sub Q ++ E) T -> WF E P -> wf_env (map (subst_tb X P) F ++ E) ->
  WF (map (subst_tb X P) F ++ E) (subst_tt X P T).
Proof.
  intros F X Q E P T H HP. remember (F ++ X ~ bind_sub Q ++ E) as H0 eqn:Heq. revert F Heq.
  induction H as [E0|E0|U E0 Y Hb|E0 A B H1 IH1 H2 IH2|L E0 T1 T2 H1 IH1 H2 IH2|L E0 A H1 IH1 H2 IH2|E0 A l H1 IH1|E0|E0 i T1 T2 H1 IH1 H2 IH2 Hr Hn];
    intros F0 Heq Hwf; subst; simpl; try solve [constructor].
  - destruct (Y == X).
    + subst. apply (@WF_weaken nil (map (subst_tb X P) F0) E P); simpl_env; auto.
    + apply A_binds_mid in Hb. destruct Hb as [Hb|[[? Heq]|Hb]].
      * apply WF_var with (subst_tt X P U).
        apply (@binds_map_2 _ _ (subst_tb X P)) in Hb. simpl in Hb.
        apply binds_app_2; auto.
      * congruence.
      * apply WF_var with U. apply binds_app_3; auto.
  - apply WF_arrow; auto.
  - apply WF_all with (L := L \u {{X}} \u dom (map (subst_tb X P) F0 ++ E)).
    + apply IH1; auto.
    + intros Y HY.
      assert (HYX : Y <> X) by fsetdec.
      rewrite subst_tt_open_tt_var by (eauto using WF_type).
      assert (Hw : wf_env (Y ~ bind_sub (subst_tt X P T1) ++ map (subst_tb X P) F0 ++ E)).
      { apply wf_env_sub; auto. }
      change (Y ~ bind_sub (subst_tt X P T1) ++ map (subst_tb X P) F0 ++ E)
        with (map (subst_tb X P) (Y ~ bind_sub T1 ++ F0) ++ E).
      apply (IH2 Y ltac:(auto) (Y ~ bind_sub T1 ++ F0)); [reflexivity | exact Hw].
  - apply WF_rec with (L := L \u {{X}} \u dom (map (subst_tb X P) F0 ++ E)).
    + intros Y HY.
      assert (HYX : Y <> X) by fsetdec.
      rewrite subst_tt_open_tt_var by (eauto using WF_type).
      assert (Hw : wf_env (Y ~ bind_sub typ_top ++ map (subst_tb X P) F0 ++ E)).
      { apply wf_env_sub; auto using WF_top. }
      change (Y ~ bind_sub typ_top ++ map (subst_tb X P) F0 ++ E)
        with (map (subst_tb X P) (Y ~ bind_sub typ_top ++ F0) ++ E).
      apply (IH1 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F0)); [reflexivity | exact Hw].
    + intros Y HY.
      assert (HYX : Y <> X) by fsetdec.
      assert (HPt : type P) by (eauto using WF_type).
      assert (Eq : subst_tt X P (open_tt A (typ_label Y (open_tt A Y))) = open_tt (subst_tt X P A) (typ_label Y (open_tt (subst_tt X P A) Y))).
      { rewrite subst_tt_open_tt by exact HPt. simpl. rewrite subst_tt_open_tt_var by auto. destruct (Y == X); [congruence | reflexivity]. }
      rewrite <- Eq.
      assert (Hw : wf_env (Y ~ bind_sub typ_top ++ map (subst_tb X P) F0 ++ E)).
      { apply wf_env_sub; auto using WF_top. }
      change (Y ~ bind_sub typ_top ++ map (subst_tb X P) F0 ++ E)
        with (map (subst_tb X P) (Y ~ bind_sub typ_top ++ F0) ++ E).
      apply (IH2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F0)); [reflexivity | exact Hw].
  - apply WF_label; auto.
  - apply WF_rcd_cons; auto using A_rt_type_subst.
    rewrite (collectLabel_subst X P Hr H2); auto.
Qed.

Lemma wf_env_subst : forall F X Q E P,
  wf_env (F ++ X ~ bind_sub Q ++ E) -> WF E P -> wf_env (map (subst_tb X P) F ++ E).
Proof.
  induction F as [|[y b] F IH]; intros X Q E P H HP; simpl in *.
  - eapply wf_env_tail with (F := X ~ bind_sub Q). simpl_env. exact H.
  - inversion H; subst; simpl.
    + apply wf_env_sub.
      * apply (IH X Q E P H3 HP).
      * eapply WF_subst; [exact H4 | exact HP | apply (IH X Q E P H3 HP)].
      * assert (H6 : y `notin` dom (F ++ X ~ bind_sub Q ++ E)) by exact H5.
        rewrite A_dom_mid in H6. rewrite A_dom_app. rewrite dom_map. fsetdec.
    + apply wf_env_typ.
      * apply (IH X Q E P H3 HP).
      * eapply WF_subst; [exact H4 | exact HP | apply (IH X Q E P H3 HP)].
      * assert (H6 : y `notin` dom (F ++ X ~ bind_sub Q ++ E)) by exact H5.
        rewrite A_dom_mid in H6. rewrite A_dom_app. rewrite dom_map. fsetdec.
Qed.

Lemma wf_env_binds_fv_sub : forall E X U, wf_env E -> binds X (bind_sub U) E -> fv_tt U [<=] dom E.
Proof.
  intros. eapply WF_fv. eapply wf_env_binds_WF_sub; eauto.
Qed.

Lemma wf_env_binds_fv_typ : forall E x U, wf_env E -> binds x (bind_typ U) E -> fv_tt U [<=] dom E.
Proof.
  intros. eapply WF_fv. eapply wf_env_binds_WF_typ; eauto.
Qed.

(* ==== MODULE S ==== *)

Lemma sub_wf_env : forall E A B, sub E A B -> wf_env E.
Proof.
  intros E A B H. induction H; auto.
  - pick fresh X. 
    assert (wf_env (X ~ bind_sub typ_top ++ E)) by auto.
    apply (wf_env_tail (X ~ bind_sub typ_top)). auto.
Qed.

Lemma sub_WF : forall E A B, sub E A B -> WF E A /\ WF E B.
Proof.
  intros E A B H. induction H.
  - split; apply WF_nat.
  - split; auto.
  - split; auto. apply WF_top.
  - split; auto.
    + eapply WF_var; eauto.
    + destruct IHsub as [_ ?]. auto.
  - destruct IHsub1 as [? ?], IHsub2 as [? ?]. split; apply WF_arrow; auto.
  - destruct IHsub1 as [? ?]. split.
    + apply WF_all with (L:=L); auto.
      intros X HX. destruct (H2 X HX) as [HH _].
      apply (@WF_narrow nil X S2 S1); exact HH.
    + apply WF_all with (L:=L); auto.
      intros X HX. destruct (H2 X HX) as [_ HH]. auto.
  - split.
    + apply WF_rec with (L:=L); auto.
      intros X HX. destruct (H2 X HX) as [HH _]. auto.
    + apply WF_rec with (L:=L); auto.
      intros X HX. destruct (H2 X HX) as [_ HH]. auto.
  - destruct IHsub. split; apply WF_label; auto.
  - split; auto.
Qed.

Lemma S_sub_weaken : forall E0 A B, sub E0 A B ->
  forall F G E, E0 = F ++ E -> wf_env (F ++ G ++ E) -> sub (F ++ G ++ E) A B.
Proof.
  intros E0 A B H. induction H; intros F G E0' Heq Hwf; subst.
  - apply sa_nat; auto.
  - apply sa_fvar; auto. apply WF_weaken; auto.
  - apply sa_top; auto. apply WF_weaken; auto.
  - eapply sa_trans_tvar; auto.
    apply binds_weaken. auto.
  - apply sa_arrow; auto.
  - assert (HW := sub_WF H). destruct HW as [_ HW2].
    apply sa_all with (L := L \u dom (F ++ G ++ E0')); auto.
    intros X HX.
    assert (X `notin` L) by auto.
    assert (X `notin` dom (F ++ G ++ E0')) by auto.
    replace (X ~ bind_sub S2 ++ F ++ G ++ E0') with ((X ~ bind_sub S2 ++ F) ++ G ++ E0') by (simpl_env; auto).
    apply (H2 X ltac:(auto) (X ~ bind_sub S2 ++ F) G E0' ltac:(simpl_env; reflexivity)).
    simpl_env. apply wf_env_sub; auto.
    apply WF_weaken; auto.
  - apply sa_rec with (L := L \u dom (F ++ G ++ E0')).
    + intros X HX.
      assert (X `notin` L) by auto.
      assert (X `notin` dom (F ++ G ++ E0')) by auto.
      replace (X ~ bind_sub typ_top ++ F ++ G ++ E0') with ((X ~ bind_sub typ_top ++ F) ++ G ++ E0') by (simpl_env; auto).
      apply WF_weaken.
      * simpl_env. auto.
      * simpl_env. apply wf_env_sub; auto using WF_top.
    + intros X HX.
      assert (X `notin` L) by auto.
      assert (X `notin` dom (F ++ G ++ E0')) by auto.
      replace (X ~ bind_sub typ_top ++ F ++ G ++ E0') with ((X ~ bind_sub typ_top ++ F) ++ G ++ E0') by (simpl_env; auto).
      apply WF_weaken.
      * simpl_env. auto.
      * simpl_env. apply wf_env_sub; auto using WF_top.
    + intros X HX.
      assert (X `notin` L) by auto.
      assert (X `notin` dom (F ++ G ++ E0')) by auto.
      replace (X ~ bind_sub typ_top ++ F ++ G ++ E0') with ((X ~ bind_sub typ_top ++ F) ++ G ++ E0') by (simpl_env; auto).
      apply (H2 X ltac:(auto) (X ~ bind_sub typ_top ++ F) G E0' ltac:(simpl_env; reflexivity)).
      simpl_env. apply wf_env_sub; auto using WF_top.
  - apply sa_label; auto.
  - apply sa_rcd; auto.
    + apply WF_weaken; auto.
    + apply WF_weaken; auto.
    + intros i t1 t2 Ha Hb. eauto.
Qed.

Lemma sub_weaken : forall F G E A B,
  sub (F ++ E) A B -> wf_env (F ++ G ++ E) -> sub (F ++ G ++ E) A B.
Proof.
  intros. eapply S_sub_weaken; eauto.
Qed.

Lemma sub_refl : forall E A, wf_env E -> WF E A -> sub E A A.
Proof.
  intros E A Hwf HW. revert Hwf. induction HW; intro Hwf.
  - apply sa_top; auto. apply WF_top.
  - apply sa_nat; auto.
  - apply sa_fvar; auto. eapply WF_var; eauto.
  - apply sa_arrow; auto.
  - apply sa_all with (L := L \u dom E); auto.
    intros X HX.
    apply H0; auto.
    apply wf_env_sub; auto.
  - apply sa_rec with (L := L \u dom E).
    + intros. apply H; auto.
    + intros. apply H; auto.
    + intros X HX.
      assert (X `notin` L) by auto.
      apply H2; auto.
      apply wf_env_sub; auto. apply WF_top.
  - apply sa_label; auto.
  - apply sa_rcd; auto using rt_type_rcd_nil, WF_rcd_nil; try fsetdec.
    intros i0 t1 t2 H1 H2; simpl in H1; discriminate.
  - specialize (IHHW2 Hwf).
    apply sa_rcd; auto using rt_type_rcd_cons, WF_rcd_cons; try fsetdec.
    intros i0 t1 t2 H1 H2.
    simpl in H1, H2.
    destruct (i == i0).
    + inversion H1; inversion H2; subst. auto.
    + inversion H; subst; simpl in H1.
      * discriminate.
      * inversion IHHW2; subst.
        eauto.
Qed.

Lemma S_sub_strengthen_typ : forall E0 A B, sub E0 A B ->
  forall F x U E, E0 = F ++ x ~ bind_typ U ++ E -> sub (F ++ E) A B.
Proof.
  intros E0 A B H. induction H; intros F x0 U0 E0' Heq; subst.
  - apply sa_nat. eapply wf_env_strengthen_typ; eauto.
  - apply sa_fvar.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply WF_strengthen_typ; eauto.
  - apply sa_top.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply WF_strengthen_typ; eauto.
  - eapply sa_trans_tvar; eauto.
    assert (Hu := wf_env_uniq (sub_wf_env H0)).
    eapply binds_remove_mid; eauto.
    intro Hx. subst.
    apply binds_mid_eq in H; [discriminate|exact Hu].
  - apply sa_arrow; eauto.
  - apply sa_all with (L := L); eauto.
    intros X HX.
    replace (X ~ bind_sub S2 ++ F ++ E0') with ((X ~ bind_sub S2 ++ F) ++ E0') by (simpl_env; auto).
    eapply H2; eauto. simpl_env. auto.
  - apply sa_rec with (L := L).
    + intros X HX.
      replace (X ~ bind_sub typ_top ++ F ++ E0') with ((X ~ bind_sub typ_top ++ F) ++ E0') by (simpl_env; auto).
      eapply WF_strengthen_typ with (x:=x0) (U:=U0). simpl_env. auto.
    + intros X HX.
      replace (X ~ bind_sub typ_top ++ F ++ E0') with ((X ~ bind_sub typ_top ++ F) ++ E0') by (simpl_env; auto).
      eapply WF_strengthen_typ with (x:=x0) (U:=U0). simpl_env. auto.
    + intros X HX.
      replace (X ~ bind_sub typ_top ++ F ++ E0') with ((X ~ bind_sub typ_top ++ F) ++ E0') by (simpl_env; auto).
      eapply H2; eauto. simpl_env. auto.
  - apply sa_label; eauto.
  - apply sa_rcd; eauto.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply WF_strengthen_typ; eauto.
    + eapply WF_strengthen_typ; eauto.
Qed.

Lemma sub_strengthen_typ : forall F x U E A B,
  sub (F ++ x ~ bind_typ U ++ E) A B -> sub (F ++ E) A B.
Proof.
  intros. eapply S_sub_strengthen_typ; eauto.
Qed.

(* ==== MODULE B ==== *)

From Stdlib Require Import Lia.

(* Measure.  B_E T w : "all-nesting depth of T after one unfolding of every mu",
   where w gives the weight of the loose bound variables.  (The plain
   all-nesting depth is NOT preserved by unfolding a mu-type.) *)
Definition B_cons (v : nat) (w : nat -> nat) : nat -> nat :=
  fun i => match i with O => v | S j => w j end.

Definition B_set (K e : nat) (w : nat -> nat) : nat -> nat :=
  fun i => if K === i then e else w i.

Definition B_zero : nat -> nat := fun _ => 0.

Fixpoint B_E (T : typ) (w : nat -> nat) {struct T} : nat :=
  match T with
  | typ_nat => 0
  | typ_top => 0
  | typ_bvar i => w i
  | typ_fvar _ => 0
  | typ_arrow a b => Nat.max (B_E a w) (B_E b w)
  | typ_all a b => S (Nat.max (B_E a w) (B_E b (B_cons 0 w)))
  | typ_mu a => B_E a (B_cons (B_E a (B_cons 0 w)) w)
  | typ_label _ a => B_E a w
  | typ_rcd_nil => 0
  | typ_rcd_cons _ a b => Nat.max (B_E a w) (B_E b w)
  end.

Definition B_mu (T : typ) : nat := B_E T B_zero.

Lemma B_cons_ext : forall v w w', (forall i, w i = w' i) ->
  forall i, B_cons v w i = B_cons v w' i.
Proof. intros v w w' H [|i]; simpl; auto. Qed.

Lemma B_E_ext : forall T w w', (forall i, w i = w' i) -> B_E T w = B_E T w'.
Proof.
  induction T; intros w w' H; cbn [B_E].
  - reflexivity.
  - reflexivity.
  - apply H.
  - reflexivity.
  - rewrite (IHT1 w w' H), (IHT2 w w' H); reflexivity.
  - rewrite (IHT1 w w' H).
    rewrite (IHT2 (B_cons 0 w) (B_cons 0 w') (@B_cons_ext 0 w w' H)); reflexivity.
  - assert (Hv : B_E T (B_cons 0 w) = B_E T (B_cons 0 w')).
    { apply IHT. apply B_cons_ext; auto. }
    rewrite Hv. apply IHT. apply B_cons_ext; auto.
  - apply IHT; auto.
  - reflexivity.
  - rewrite (IHT1 w w' H), (IHT2 w w' H); reflexivity.
Qed.

Lemma B_set_cons : forall K e v w i,
  B_set (S K) e (B_cons v w) i = B_cons v (B_set K e w) i.
Proof.
  intros K e v w [|j]; unfold B_set, B_cons.
  - destruct (S K === 0); [lia | reflexivity].
  - destruct (S K === S j); destruct (K === j); try reflexivity; exfalso; lia.
Qed.

Lemma B_E_open : forall T K W e, (forall w, B_E W w = e) ->
  forall w, B_E (open_tt_rec K W T) w = B_E T (B_set K e w).
Proof.
  induction T; intros K W e HW w; cbn [B_E open_tt_rec].
  - reflexivity.
  - reflexivity.
  - unfold B_set. destruct (K === n); cbn [B_E]; [apply HW|].
    unfold B_set. destruct (K === n); [contradiction | reflexivity].
  - reflexivity.
  - rewrite (IHT1 K W e HW w), (IHT2 K W e HW w); reflexivity.
  - rewrite (IHT1 K W e HW w), (IHT2 (S K) W e HW (B_cons 0 w)).
    f_equal. f_equal. apply B_E_ext. intros i. apply B_set_cons.
  - rewrite (IHT (S K) W e HW (B_cons (B_E (open_tt_rec (S K) W T) (B_cons 0 w)) w)).
    rewrite (IHT (S K) W e HW (B_cons 0 w)).
    assert (Hv : B_E T (B_set (S K) e (B_cons 0 w)) = B_E T (B_cons 0 (B_set K e w))).
    { apply B_E_ext. intros i. apply B_set_cons. }
    rewrite Hv. apply B_E_ext. intros i. rewrite B_set_cons. reflexivity.
  - apply IHT; auto.
  - reflexivity.
  - rewrite (IHT1 K W e HW w), (IHT2 K W e HW w); reflexivity.
Qed.

Fixpoint B_lc (k : nat) (T : typ) : Prop :=
  match T with
  | typ_bvar j => j < k
  | typ_arrow a b => B_lc k a /\ B_lc k b
  | typ_all a b => B_lc k a /\ B_lc (S k) b
  | typ_mu a => B_lc (S k) a
  | typ_label _ a => B_lc k a
  | typ_rcd_cons _ a b => B_lc k a /\ B_lc k b
  | _ => True
  end.

Lemma B_E_lc : forall T k w w', B_lc k T -> (forall i, i < k -> w i = w' i) ->
  B_E T w = B_E T w'.
Proof.
  induction T; intros k w w' Hc H; cbn [B_E B_lc] in *.
  - reflexivity.
  - reflexivity.
  - apply H; auto.
  - reflexivity.
  - destruct Hc. rewrite (IHT1 k w w'), (IHT2 k w w'); auto.
  - destruct Hc. rewrite (IHT1 k w w' H0 H).
    rewrite (IHT2 (S k) (B_cons 0 w) (B_cons 0 w') H1); [reflexivity|].
    intros [|i] Hi; simpl; auto. apply H. lia.
  - assert (Hv : B_E T (B_cons 0 w) = B_E T (B_cons 0 w')).
    { apply (IHT (S k)); auto. intros [|i] Hi; simpl; auto. apply H. lia. }
    rewrite Hv. apply (IHT (S k)); auto. intros [|i] Hi; simpl; auto. apply H. lia.
  - eapply IHT; eauto.
  - reflexivity.
  - destruct Hc. rewrite (IHT1 k w w'), (IHT2 k w w'); auto.
Qed.

Lemma B_lc_open : forall T j k X, j <= k ->
  B_lc k (open_tt_rec j (typ_fvar X) T) -> B_lc (S k) T.
Proof.
  induction T; intros j k X Hjk Hc; cbn [open_tt_rec B_lc] in *; auto.
  - destruct (j === n); cbn [B_lc] in *; lia.
  - destruct Hc. split; eauto.
  - destruct Hc. split; [eauto | eapply (IHT2 (S j) (S k)); eauto; lia].
  - eapply (IHT (S j) (S k)); eauto; lia.
  - eauto.
  - destruct Hc. split; eauto.
Qed.

Lemma B_type_lc : forall T, type T -> B_lc 0 T.
Proof.
  intros T H. induction H; cbn [B_lc].
  - exact I.
  - exact I.
  - exact I.
  - split; auto.
  - pick fresh X for L. specialize (H0 X ltac:(auto)).
    unfold open_tt in H0. eapply B_lc_open; [|eauto]. lia.
  - split; [auto|].
    pick fresh X for L. specialize (H1 X ltac:(auto)).
    unfold open_tt in H1. eapply B_lc_open; [|eauto]. lia.
  - auto.
  - exact I.
  - split; auto.
Qed.

Lemma B_type_lc_open : forall A L, (forall X, X \notin L -> type (open_tt A (typ_fvar X))) ->
  B_lc 1 A.
Proof.
  intros A L H. pick fresh X for L. specialize (H X ltac:(auto)).
  apply B_type_lc in H. unfold open_tt in H. eapply B_lc_open; [|eauto]. lia.
Qed.

Lemma B_mu_open_var : forall T X,
  B_mu (open_tt T (typ_fvar X)) = B_E T (B_cons 0 B_zero).
Proof.
  intros. unfold B_mu, open_tt. rewrite (@B_E_open T 0 (typ_fvar X) 0); [|reflexivity].
  apply B_E_ext. intros [|i]; unfold B_set, B_cons, B_zero; simpl; auto.
Qed.

Lemma B_mu_unfold : forall A X L,
  (forall Y, Y \notin L -> type (open_tt A (typ_fvar Y))) -> X \notin L ->
  B_mu (open_tt A (typ_label X (open_tt A (typ_fvar X)))) = B_mu (typ_mu A).
Proof.
  intros A X L Ht HX.
  assert (Hc : B_lc 1 A) by (eapply B_type_lc_open; eauto).
  set (e := B_E A (B_cons 0 B_zero)).
  assert (HW : forall w, B_E (typ_label X (open_tt A (typ_fvar X))) w = e).
  { intros w. cbn [B_E]. unfold open_tt. rewrite (@B_E_open A 0 (typ_fvar X) 0); [|reflexivity].
    unfold e. apply (@B_E_lc A 1); auto.
    intros [|i] Hi; unfold B_set, B_cons, B_zero; simpl; auto. lia. }
  unfold B_mu, open_tt at 1. rewrite (@B_E_open A 0 _ e HW).
  cbn [B_E]. 
  apply B_E_ext. intros [|i]; unfold B_set, B_cons, B_zero; simpl; auto.
Qed.

Lemma B_mu_all_l : forall S T, B_mu S < B_mu (typ_all S T).
Proof. intros. unfold B_mu. cbn [B_E]. lia. Qed.

Lemma B_mu_all_r : forall S T X, B_mu (open_tt T (typ_fvar X)) < B_mu (typ_all S T).
Proof. intros. rewrite B_mu_open_var. unfold B_mu. cbn [B_E]. lia. Qed.

Lemma B_mu_Tlookup : forall i T t, Tlookup i T = Some t -> B_mu t <= B_mu T.
Proof.
  intros i T. induction T as [| | | | | | | | | j T1 IHT1 T2 IHT2]; simpl; intros t H; try discriminate.
  destruct (j == i).
  - inversion H; subst. unfold B_mu. cbn [B_E]. lia.
  - specialize (IHT2 _ H). unfold B_mu in *. cbn [B_E]. lia.
Qed.

Lemma B_mu_arrow : forall a b, B_mu a <= B_mu (typ_arrow a b) /\ B_mu b <= B_mu (typ_arrow a b).
Proof. intros. unfold B_mu. cbn [B_E]. lia. Qed.

Lemma B_mu_label : forall l a, B_mu (typ_label l a) = B_mu a.
Proof. reflexivity. Qed.
Lemma B_binds_narrow : forall F X P Q E Y b,
  binds Y b (F ++ X ~ bind_sub Q ++ E) -> Y <> X ->
  binds Y b (F ++ X ~ bind_sub P ++ E).
Proof.
  intros F X P Q E Y b H Hn.
  unfold binds in *. rewrite in_app_iff in *. simpl in *.
  destruct H as [H|[H|H]].
  - auto.
  - inversion H; subst. congruence.
  - auto.
Qed.

Lemma B_narrow_gen : forall G M N, sub G M N ->
  forall F X Q E P, G = F ++ X ~ bind_sub Q ++ E ->
  (forall E' P' N', sub E' P' Q -> sub E' Q N' -> sub E' P' N') ->
  sub E P Q -> sub (F ++ X ~ bind_sub P ++ E) M N.
Proof.
  intros G M N s.
  induction s as [E Hwf | E X Hwf HW | E A Hwf HW | U E T X Hb s IHs
    | E A1 A2 B1 B2 s1 IHs1 s2 IHs2 | L E S1 S2 T1 T2 s1 IHs1 s2 IHs2 sb IHsb
    | L A1 A2 E W1 W2 s IHs | E X A B s IHs
    | A1 A2 E Hwf r1 r2 Hl W1 W2 Hlk IHlk];
    intros F0 X0 Q0 E0 P0 HG Htr HP; subst.
  - apply sa_nat. eapply wf_env_narrow; eauto. apply sub_WF in HP. tauto.
  - apply sa_fvar.
    + eapply wf_env_narrow; eauto. apply sub_WF in HP. tauto.
    + eapply WF_narrow; eauto.
  - apply sa_top.
    + eapply wf_env_narrow; eauto. apply sub_WF in HP. tauto.
    + eapply WF_narrow; eauto.
  - destruct (X == X0).
    + subst X0.
      assert (Hu : uniq (F0 ++ X ~ bind_sub Q0 ++ E0)) by
        (apply wf_env_uniq; eapply sub_wf_env; eassumption).
      assert (Hb' : binds X (bind_sub Q0) (F0 ++ X ~ bind_sub Q0 ++ E0)) by auto.
      pose proof (@binds_unique _ _ _ _ _ Hb Hb' Hu) as Heq.
      inversion Heq; subst U.
      assert (Hwe : wf_env (F0 ++ X ~ bind_sub P0 ++ E0)).
      { eapply wf_env_narrow; [eapply sub_wf_env; eassumption|].
        apply sub_WF in HP. tauto. }
      eapply sa_trans_tvar with (U := P0).
      * auto.
      * apply Htr.
        -- pose proof (sub_weaken nil (F0 ++ X ~ bind_sub P0) E0 HP) as H0.
           simpl_env in H0. apply H0. exact Hwe.
        -- apply (IHs F0 X Q0 E0 P0); auto.
    + eapply sa_trans_tvar with (U := U).
      * exact (@B_binds_narrow F0 X0 P0 Q0 E0 X (bind_sub U) Hb n).
      * apply (IHs F0 X0 Q0 E0 P0); auto.
  - apply sa_arrow; [apply (IHs1 F0 X0 Q0 E0 P0) | apply (IHs2 F0 X0 Q0 E0 P0)]; auto.
  - apply sa_all with (L := L).
    + apply (IHs1 F0 X0 Q0 E0 P0); auto.
    + apply (IHs2 F0 X0 Q0 E0 P0); auto.
    + intros Y HY.
      apply (IHsb Y HY (Y ~ bind_sub S2 ++ F0) X0 Q0 E0 P0); auto.
  - apply sa_rec with (L := L).
    + intros Y HY.
      apply (WF_narrow (Y ~ bind_sub typ_top ++ F0) X0 Q0 P0 E0). apply W1; auto.
    + intros Y HY.
      apply (WF_narrow (Y ~ bind_sub typ_top ++ F0) X0 Q0 P0 E0). apply W2; auto.
    + intros Y HY.
      apply (IHs Y HY (Y ~ bind_sub typ_top ++ F0) X0 Q0 E0 P0); auto.
  - apply sa_label. apply (IHs F0 X0 Q0 E0 P0); auto.
  - apply sa_rcd; auto.
    + eapply wf_env_narrow; eauto. apply sub_WF in HP. tauto.
    + eapply WF_narrow; eauto.
    + eapply WF_narrow; eauto.
    + intros i t1 t2 Ha Hb'. apply (IHlk i t1 t2 Ha Hb' F0 X0 Q0 E0 P0); auto.
Qed.

Lemma B_trans_var : forall E A' Y, sub E A' (typ_fvar Y) ->
  forall R, sub E (typ_fvar Y) R -> sub E A' R.
Proof.
  intros E A' Y z. remember (typ_fvar Y) as L eqn:HL.
  induction z; intros R0 HR; try discriminate.
  - inversion HL; subst. exact HR.
  - eapply sa_trans_tvar; [eassumption|]. apply IHz; auto.
  - subst. match goal with Hr : rt_type (typ_fvar _) |- _ => inversion Hr end.
Qed.

Definition B_comp (T : typ) : Prop :=
  match T with
  | typ_arrow _ _ | typ_all _ _ | typ_mu _ | typ_label _ _
  | typ_rcd_nil | typ_rcd_cons _ _ _ => True
  | _ => False
  end.

Lemma B_peel : forall E A' L, sub E A' L -> forall R, B_comp L ->
  (forall A'', sub E A'' L -> (forall Y, A'' <> typ_fvar Y) -> sub E A'' R) ->
  sub E A' R.
Proof.
  induction 1; intros R0 Hc H'; try (simpl in Hc; contradiction).
  - eapply sa_trans_tvar; [eassumption|]. apply IHsub; auto.
  - apply H'; [apply sa_arrow; assumption | intros; discriminate].
  - apply H'; [eapply sa_all; eassumption | intros; discriminate].
  - apply H'; [eapply sa_rec; eassumption | intros; discriminate].
  - apply H'; [apply sa_label; assumption | intros; discriminate].
  - apply H'; [apply sa_rcd; assumption |].
    intros Y Heq. subst. inversion H0.
Qed.

Definition B_Trans (n : nat) : Prop :=
  forall E A B C, B_mu B <= n -> sub E A B -> sub E B C -> sub E A C.

Lemma B_trans_all : forall n, (forall m, m < n -> B_Trans m) ->
  forall E S1 S2 S3 T1 T2 T3 L1 L2,
  B_mu (typ_all S2 T2) <= n ->
  sub E S1 S2 -> sub E S2 S1 ->
  (forall X : atom, X `notin` L1 -> sub (X ~ bind_sub S2 ++ E) (open_tt T1 X) (open_tt T2 X)) ->
  sub E S2 S3 -> sub E S3 S2 ->
  (forall X : atom, X `notin` L2 -> sub (X ~ bind_sub S3 ++ E) (open_tt T2 X) (open_tt T3 X)) ->
  sub E (typ_all S1 T1) (typ_all S3 T3).
Proof.
  intros n IHn E S1 S2 S3 T1 T2 T3 L1 L2 Hlam a1 a2 ab b1 b2 bb.
  assert (H1 : B_mu S2 < n) by (pose proof (B_mu_all_l S2 T2); lia).
  apply sa_all with (L := L1 \u L2).
  - eapply (IHn _ H1); eauto.
  - eapply (IHn _ H1); eauto.
  - intros X HX.
    assert (Hn : sub (X ~ bind_sub S3 ++ E) (open_tt T1 X) (open_tt T2 X)).
    { pose proof (@B_narrow_gen _ _ _ (ab X ltac:(auto)) nil X S2 E S3
        eq_refl) as H.
      simpl_env in H. apply H.
      - intros E' P' N' h1 h2. eapply (IHn _ H1); eauto.
      - exact b2. }
    assert (H2 : B_mu (open_tt T2 X) < n) by (pose proof (B_mu_all_r S2 T2 X); lia).
    eapply (IHn _ H2); [| exact Hn | apply bb; auto].
    lia.
Qed.

Ltac B_rtinv :=
  try (match goal with
       | Hr : rt_type (typ_arrow _ _) |- _ => inversion Hr
       | Hr : rt_type (typ_all _ _) |- _ => inversion Hr
       | Hr : rt_type (typ_mu _) |- _ => inversion Hr
       | Hr : rt_type (typ_label _ _) |- _ => inversion Hr
       | Hr : rt_type typ_top |- _ => inversion Hr
       | Hr : rt_type typ_nat |- _ => inversion Hr
       | Hr : rt_type (typ_fvar _) |- _ => inversion Hr
       end).

(* inversion lemmas on the left type *)
Lemma B_arrow_src : forall E B1 B2 C, sub E (typ_arrow B1 B2) C ->
  C = typ_top \/ exists C1 C2, C = typ_arrow C1 C2 /\ sub E C1 B1 /\ sub E B2 C2.
Proof.
  intros E B1 B2 C H. inversion H; subst; B_rtinv.
  - left; reflexivity.
  - right. do 2 eexists. split; [reflexivity | split; assumption].
Qed.

Lemma B_all_src : forall E S2 T2 C, sub E (typ_all S2 T2) C ->
  C = typ_top \/ exists S3 T3 L,
    C = typ_all S3 T3 /\ sub E S2 S3 /\ sub E S3 S2 /\
    (forall X : atom, X `notin` L -> sub (X ~ bind_sub S3 ++ E) (open_tt T2 X) (open_tt T3 X)).
Proof.
  intros E S2 T2 C H. inversion H; subst; B_rtinv.
  - left; reflexivity.
  - right. do 3 eexists. split; [reflexivity | split; [assumption | split; eassumption]].
Qed.

Lemma B_rec_src : forall E A2 C, sub E (typ_mu A2) C ->
  C = typ_top \/ exists A3 L, C = typ_mu A3 /\
    (forall X, X \notin L -> WF (X ~ bind_sub typ_top ++ E) (open_tt A2 X)) /\
    (forall X, X \notin L -> WF (X ~ bind_sub typ_top ++ E) (open_tt A3 X)) /\
    (forall X, X \notin L ->
       sub (X ~ bind_sub typ_top ++ E) (open_tt A2 (typ_label X (open_tt A2 X)))
           (open_tt A3 (typ_label X (open_tt A3 X)))).
Proof.
  intros E A2 C H. inversion H; subst; B_rtinv.
  - left; reflexivity.
  - right. do 2 eexists. split; [reflexivity | split; [eassumption | split; eassumption]].
Qed.

Lemma B_label_src : forall E l B C, sub E (typ_label l B) C ->
  C = typ_top \/ exists C', C = typ_label l C' /\ sub E B C'.
Proof.
  intros E l B C H. inversion H; subst; B_rtinv.
  - left; reflexivity.
  - right. eexists. split; [reflexivity | assumption].
Qed.

Lemma B_rcd_src : forall E A C, sub E A C -> rt_type A ->
  C = typ_top \/ (rt_type C /\ collectLabel C [<=] collectLabel A /\ WF E C /\
    (forall i t1 t2, Tlookup i A = Some t1 -> Tlookup i C = Some t2 -> sub E t1 t2)).
Proof.
  intros E A C H Hr. inversion H; subst; B_rtinv; try (inversion Hr; fail).
  - left; reflexivity.
  - right. repeat split; assumption.
Qed.

(* inversion lemmas on the right type, peeling variables *)
Lemma B_peel_arrow : forall E A' A1 A2 R, sub E A' (typ_arrow A1 A2) ->
  (forall Z1 Z2, sub E A1 Z1 -> sub E Z2 A2 -> sub E (typ_arrow Z1 Z2) R) ->
  sub E A' R.
Proof.
  intros E A' A1 A2 R z. remember (typ_arrow A1 A2) as L eqn:HL.
  induction z; intros HH; try discriminate.
  - eapply sa_trans_tvar; [eassumption|]. apply IHz; auto.
  - inversion HL; subst. apply HH; assumption.
  - subst. B_rtinv.
Qed.

Lemma B_peel_all : forall E A' S1 T1 R, sub E A' (typ_all S1 T1) ->
  (forall S0 T0 L0, sub E S0 S1 -> sub E S1 S0 ->
     (forall X : atom, X `notin` L0 -> sub (X ~ bind_sub S1 ++ E) (open_tt T0 X) (open_tt T1 X)) ->
     sub E (typ_all S0 T0) R) ->
  sub E A' R.
Proof.
  intros E A' S1 T1 R z. remember (typ_all S1 T1) as L eqn:HL.
  induction z; intros HH; try discriminate.
  - eapply sa_trans_tvar; [eassumption|]. apply IHz; auto.
  - inversion HL; subst. eapply HH; eassumption.
  - subst. B_rtinv.
Qed.

Lemma B_peel_rec : forall E A' A1 R, sub E A' (typ_mu A1) ->
  (forall L0 A0,
     (forall X, X \notin L0 -> WF (X ~ bind_sub typ_top ++ E) (open_tt A0 X)) ->
     (forall X, X \notin L0 -> WF (X ~ bind_sub typ_top ++ E) (open_tt A1 X)) ->
     (forall X, X \notin L0 ->
        sub (X ~ bind_sub typ_top ++ E) (open_tt A0 (typ_label X (open_tt A0 X)))
            (open_tt A1 (typ_label X (open_tt A1 X)))) ->
     sub E (typ_mu A0) R) ->
  sub E A' R.
Proof.
  intros E A' A1 R z. remember (typ_mu A1) as L eqn:HL.
  induction z; intros HH; try discriminate.
  - eapply sa_trans_tvar; [eassumption|]. apply IHz; auto.
  - inversion HL; subst. eapply HH; eassumption.
  - subst. B_rtinv.
Qed.

Lemma B_peel_label : forall E A' l C R, sub E A' (typ_label l C) ->
  (forall C0, sub E C0 C -> sub E (typ_label l C0) R) ->
  sub E A' R.
Proof.
  intros E A' l C R z. remember (typ_label l C) as L eqn:HL.
  induction z; intros HH; try discriminate.
  - eapply sa_trans_tvar; [eassumption|]. apply IHz; auto.
  - inversion HL; subst. apply HH; assumption.
  - subst. B_rtinv.
Qed.

Lemma B_peel_rcd : forall E A' A1 R, sub E A' A1 -> rt_type A1 ->
  (forall A0, wf_env E -> rt_type A0 -> collectLabel A1 [<=] collectLabel A0 ->
     WF E A0 ->
     (forall i t0 t1, Tlookup i A0 = Some t0 -> Tlookup i A1 = Some t1 -> sub E t0 t1) ->
     sub E A0 R) ->
  sub E A' R.
Proof.
  intros E A' A1 R z. induction z; intros Hr HH; try (inversion Hr; fail).
  - eapply sa_trans_tvar; [eassumption|]. apply IHz; auto.
  - eapply HH; eassumption.
Qed.

Lemma B_trans_aux : forall n, (forall m, m < n -> B_Trans m) ->
  forall E L R, sub E L R ->
  (B_mu R <= n -> forall C, sub E R C -> sub E L C) /\
  (B_mu L <= n -> forall A', sub E A' L -> sub E A' R).
Proof.
  intros n IHn E L R x.
  induction x as [E Hwf | E X Hwf HW | E A Hwf HW | U E T X Hb s IHs
    | E A1 A2 B1 B2 s1 IHs1 s2 IHs2 | Lc E S1 S2 T1 T2 s1 IHs1 s2 IHs2 sb IHsb
    | Lc A1 A2 E W1 W2 s IHs | E X A B s IHs
    | A1 A2 E Hwf r1 r2 Hl W1 W2 Hlk IHlk].
  - (* nat *) split; intros; assumption.
  - (* fvar *) split; intros; assumption.
  - (* top *)
    split.
    + intros _ C y. inversion y; subst; B_rtinv.
      apply sa_top; assumption.
    + intros _ A' z. apply sa_top.
      * eapply sub_wf_env; exact z.
      * exact (proj1 (sub_WF z)).
  - (* trans_tvar *)
    destruct IHs as [IH1 IH2]. split.
    + intros Hl C y. eapply sa_trans_tvar; [exact Hb | exact (IH1 Hl C y)].
    + intros _ A' z. exact (B_trans_var z (sa_trans_tvar _ _ _ _ Hb s)).
  - (* arrow *)
    destruct IHs1 as [P1a P2a]. destruct IHs2 as [P1b P2b].
    assert (Hx : sub E (typ_arrow A1 A2) (typ_arrow B1 B2)) by (apply sa_arrow; assumption).
    split.
    + intros Hl C y.
      destruct (B_arrow_src y) as [-> | (C1 & C2 & -> & ya & yb)].
      * apply sa_top; [eapply sub_wf_env; exact Hx | exact (proj1 (sub_WF Hx))].
      * pose proof (B_mu_arrow B1 B2).
        apply sa_arrow.
        -- apply P2a; [lia | exact ya].
        -- apply P1b; [lia | exact yb].
    + intros Hl A' z.
      pose proof (B_mu_arrow A1 A2).
      apply (B_peel_arrow z). intros Z1 Z2 za zb.
      apply sa_arrow.
      * apply P1a; [lia | exact za].
      * apply P2b; [lia | exact zb].
  - (* all *)
    assert (Hx : sub E (typ_all S1 T1) (typ_all S2 T2)) by (apply sa_all with (L := Lc); assumption).
    split.
    + intros Hl C y.
      destruct (B_all_src y) as [-> | (S3 & T3 & L' & -> & y1 & y2 & yb)].
      * apply sa_top; [eapply sub_wf_env; exact Hx | exact (proj1 (sub_WF Hx))].
      * exact (@B_trans_all n IHn E S1 S2 S3 T1 T2 T3 Lc L' Hl s1 s2 sb y1 y2 yb).
    + intros Hl A' z.
      apply (B_peel_all z). intros S0 T0 L0 z1 z2 zb.
      exact (@B_trans_all n IHn E S0 S1 S2 T0 T1 T2 L0 Lc Hl z1 z2 zb s1 s2 sb).
  - (* rec *)
    assert (Hx : sub E (typ_mu A1) (typ_mu A2)) by (apply sa_rec with (L := Lc); assumption).
    split.
    + intros Hl C y.
      destruct (B_rec_src y) as [-> | (A3 & L' & -> & ya & yb & yc)].
      * apply sa_top; [eapply sub_wf_env; exact Hx | exact (proj1 (sub_WF Hx))].
      * apply sa_rec with (L := Lc \u L').
        -- intros X HX. apply W1; auto.
        -- intros X HX. apply yb; auto.
        -- intros X HX.
           assert (HXc : X \notin Lc) by auto.
           destruct (IHs X HXc) as [IH1 _].
           apply IH1; [|apply yc; auto].
           rewrite (@B_mu_unfold A2 X Lc (fun Y HY => WF_type (W2 Y HY)) HXc). exact Hl.
    + intros Hl A' z.
      apply (B_peel_rec z). intros L0 A0 za zb zc.
      apply sa_rec with (L := Lc \u L0).
      * intros X HX. apply za; auto.
      * intros X HX. apply W2; auto.
      * intros X HX.
        assert (HXc : X \notin Lc) by auto.
        destruct (IHs X HXc) as [_ IH2].
        apply IH2; [|apply zc; auto].
        rewrite (@B_mu_unfold A1 X Lc (fun Y HY => WF_type (W1 Y HY)) HXc). exact Hl.
  - (* label *)
    destruct IHs as [IH1 IH2].
    assert (Hx : sub E (typ_label X A) (typ_label X B)) by (apply sa_label; assumption).
    split.
    + intros Hl C y.
      destruct (B_label_src y) as [-> | (C' & -> & yc)].
      * apply sa_top; [eapply sub_wf_env; exact Hx | exact (proj1 (sub_WF Hx))].
      * apply sa_label. apply IH1; [exact Hl | exact yc].
    + intros Hl A' z.
      apply (B_peel_label z). intros C0 zc.
      apply sa_label. apply IH2; [exact Hl | exact zc].
  - (* rcd *)
    assert (Hx : sub E A1 A2) by (apply sa_rcd; assumption).
    split.
    + intros Hn C y.
      destruct (B_rcd_src y r2) as [-> | (r3 & Hl3 & W3 & Hlk3)].
      * apply sa_top; assumption.
      * apply sa_rcd; auto.
        -- intros i Hi. apply Hl. apply Hl3. exact Hi.
        -- intros i t1 t3 Ht1 Ht3.
           assert (Hi : i `in` collectLabel A2).
           { apply Hl3. apply collectLabel_Tlookup. eauto. }
           apply collectLabel_Tlookup in Hi. destruct Hi as [t2 Ht2].
           destruct (IHlk i t1 t2 Ht1 Ht2) as [IH1 _].
           apply IH1; [|exact (Hlk3 i t2 t3 Ht2 Ht3)].
           pose proof (@B_mu_Tlookup i A2 t2 Ht2). lia.
    + intros Hn A' z.
      apply (B_peel_rcd z r1). intros A0 Hw0 r0 Hl0 W0 Hlk0.
      apply sa_rcd; auto.
      * intros i Hi. apply Hl0. apply Hl. exact Hi.
      * intros i t0 t2 Ht0 Ht2.
        assert (Hi : i `in` collectLabel A1).
        { apply Hl. apply collectLabel_Tlookup. eauto. }
        apply collectLabel_Tlookup in Hi. destruct Hi as [t1 Ht1].
        destruct (IHlk i t1 t2 Ht1 Ht2) as [_ IH2].
        apply IH2; [|exact (Hlk0 i t0 t1 Ht0 Ht1)].
        pose proof (@B_mu_Tlookup i A1 t1 Ht1). lia.
Qed.

Lemma B_trans_n : forall n, B_Trans n.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros E A B C Hl x y.
  destruct (B_trans_aux IH x) as [P1 _]. exact (P1 Hl C y).
Qed.

Lemma sub_narrow : forall F X P Q E M N,
  sub E P Q -> sub (F ++ X ~ bind_sub Q ++ E) M N -> sub (F ++ X ~ bind_sub P ++ E) M N.
Proof.
  intros F X P Q E M N HP H.
  eapply (@B_narrow_gen _ _ _ H F X Q E P eq_refl); [|exact HP].
  intros E' P' N' h1 h2. eapply (B_trans_n (n := B_mu Q)); [apply le_n | exact h1 | exact h2].
Qed.

Lemma sub_trans : forall E A B C, sub E A B -> sub E B C -> sub E A C.
Proof.
  intros E A B C x y. eapply (B_trans_n (n := B_mu B)); [apply le_n | exact x | exact y].
Qed.

(* ==== MODULE C ==== *)

Lemma C_open_rec : forall A Y X P, Y <> X -> type P ->
  subst_tt X P (open_tt A (typ_label Y (open_tt A Y))) =
  open_tt (subst_tt X P A) (typ_label Y (open_tt (subst_tt X P A) Y)).
Proof.
  intros A Y X P H HP.
  rewrite subst_tt_open_tt by auto.
  simpl. rewrite subst_tt_open_tt_var by auto. reflexivity.
Qed.

Lemma C_sub_subst : forall G A B, sub G A B ->
  forall F X P Q E, G = F ++ X ~ bind_sub Q ++ E -> sub E P Q ->
  sub (map (subst_tb X P) F ++ E) (subst_tt X P A) (subst_tt X P B).
Proof.
  intros G A B H.
  induction H; intros F X0 P Q E0 Heq HPQ; subst.
  - (* nat *)
    simpl. apply sa_nat. eapply wf_env_subst; eauto. apply sub_WF in HPQ; tauto.
  - (* fvar *)
    assert (HP : WF E0 P) by (apply sub_WF in HPQ; tauto).
    assert (Hwf : wf_env (map (subst_tb X0 P) F ++ E0)) by (eapply wf_env_subst; eauto).
    simpl. destruct (X == X0).
    + subst. replace (map (subst_tb X0 P) F ++ E0) with (nil ++ map (subst_tb X0 P) F ++ E0) by reflexivity.
      apply sub_weaken; simpl; auto. apply sub_refl; auto.
      eapply wf_env_tail. eauto.
    + apply sa_fvar; auto.
      pose proof (@WF_subst F X0 Q E0 P _ H0 HP Hwf) as W. simpl in W. destruct (X == X0); [congruence|]. auto.
  - (* top *)
    assert (HP : WF E0 P) by (apply sub_WF in HPQ; tauto).
    assert (Hwf : wf_env (map (subst_tb X0 P) F ++ E0)) by (eapply wf_env_subst; eauto).
    simpl. apply sa_top; auto. apply WF_subst with (Q := Q); auto.
  - (* trans_tvar *)
    assert (HP : WF E0 P) by (apply sub_WF in HPQ; tauto).
    assert (HQ : WF E0 Q) by (apply sub_WF in HPQ; tauto).
    pose proof (sub_wf_env H0) as Hwf0.
    assert (Hwf : wf_env (map (subst_tb X0 P) F ++ E0)) by (eapply wf_env_subst; eauto).
    pose proof (wf_env_uniq Hwf0) as Huniq.
    pose proof (fresh_mid_tail _ _ _ _ _ Huniq) as Hfr.
    specialize (IHsub F X0 P Q E0 eq_refl HPQ).
    simpl. destruct (X == X0).
    + subst X.
      assert (U = Q) by (assert (bind_sub U = bind_sub Q) by (eapply binds_mid_eq; eauto); congruence). subst U.
      assert (Hs : subst_tt X0 P Q = Q).
      { apply subst_tt_fresh. pose proof (WF_fv HQ). fsetdec. }
      rewrite Hs in IHsub.
      eapply sub_trans; [|exact IHsub].
      replace (map (subst_tb X0 P) F ++ E0) with (nil ++ map (subst_tb X0 P) F ++ E0) by reflexivity.
      apply sub_weaken; simpl; auto.
    + apply binds_app_iff in H. destruct H as [H | H].
      * eapply sa_trans_tvar; [|exact IHsub].
        apply binds_app_l. exact (@binds_map _ _ (subst_tb X0 P) _ _ _ H).
      * apply binds_cons_iff in H. destruct H as [[? ?] | H]; [congruence|].
        assert (Hs : subst_tt X0 P U = U).
        { apply subst_tt_fresh. pose proof (@wf_env_binds_fv_sub E0 X U (@wf_env_tail (X0 ~ bind_sub Q) E0 (@wf_env_tail F _ Hwf0)) H). 
          fsetdec. }
        rewrite Hs in IHsub.
        eapply sa_trans_tvar; [|exact IHsub].
        apply binds_app_r. auto.
  - (* arrow *)
    simpl. apply sa_arrow; eauto.
  - (* all *)
    assert (HP : WF E0 P) by (apply sub_WF in HPQ; tauto).
    assert (Ht : type P) by (eapply WF_type; eauto).
    simpl. apply sa_all with (L := L \u {{X0}}).
    + eauto.
    + eauto.
    + intros X' Hn.
      assert (X' <> X0) by fsetdec.
      assert (X' `notin` L) by fsetdec.
      rewrite subst_tt_open_tt_var by auto.
      rewrite subst_tt_open_tt_var by auto.
      change (X' ~ bind_sub (subst_tt X0 P S2) ++ map (subst_tb X0 P) F ++ E0)
        with (map (subst_tb X0 P) (X' ~ bind_sub S2 ++ F) ++ E0).
      eapply H2; [auto | reflexivity | auto].
  - (* rec *)
    assert (HP : WF E0 P) by (apply sub_WF in HPQ; tauto).
    assert (Ht : type P) by (eapply WF_type; eauto).
    simpl. apply sa_rec with (L := L \u {{X0}}).
    + intros X' Hn.
      assert (X' <> X0) by fsetdec.
      assert (X' `notin` L) by fsetdec.
      pose proof (sub_wf_env (H1 X' ltac:(auto))) as Hw.
      rewrite subst_tt_open_tt_var by auto.
      change (X' ~ bind_sub typ_top ++ map (subst_tb X0 P) F ++ E0)
        with (map (subst_tb X0 P) (X' ~ bind_sub typ_top ++ F) ++ E0).
      apply WF_subst with (Q := Q); auto.
      * apply (H X'); auto.
      * apply (@wf_env_subst (X' ~ bind_sub typ_top ++ F) X0 Q E0 P); auto.
    + intros X' Hn.
      assert (X' <> X0) by fsetdec.
      assert (X' `notin` L) by fsetdec.
      pose proof (sub_wf_env (H1 X' ltac:(auto))) as Hw.
      rewrite subst_tt_open_tt_var by auto.
      change (X' ~ bind_sub typ_top ++ map (subst_tb X0 P) F ++ E0)
        with (map (subst_tb X0 P) (X' ~ bind_sub typ_top ++ F) ++ E0).
      apply WF_subst with (Q := Q); auto.
      * apply (H0 X'); auto.
      * apply (@wf_env_subst (X' ~ bind_sub typ_top ++ F) X0 Q E0 P); auto.
    + intros X' Hn.
      assert (X' <> X0) by fsetdec.
      assert (X' `notin` L) by fsetdec.
      rewrite <- C_open_rec by auto.
      rewrite <- C_open_rec by auto.
      change (X' ~ bind_sub typ_top ++ map (subst_tb X0 P) F ++ E0)
        with (map (subst_tb X0 P) (X' ~ bind_sub typ_top ++ F) ++ E0).
      eapply H2; [auto | reflexivity | auto].
  - (* label *)
    simpl. apply sa_label; eauto.
  - (* rcd *)
    assert (HP : WF E0 P) by (apply sub_WF in HPQ; tauto).
    assert (Hwf : wf_env (map (subst_tb X0 P) F ++ E0)) by (eapply wf_env_subst; eauto).
    apply sa_rcd; auto.
    + apply rt_type_subst; auto.
    + apply rt_type_subst; auto.
    + rewrite (collectLabel_subst X0 P H0 H3).
      rewrite (collectLabel_subst X0 P H1 H4). auto.
    + apply WF_subst with (Q := Q); auto.
    + apply WF_subst with (Q := Q); auto.
    + intros i t1 t2 L1 L2.
      destruct (@Tlookup_subst_inv _ _ _ _ _ _ H0 H3 L1) as [t1' [Ha ->]].
      destruct (@Tlookup_subst_inv _ _ _ _ _ _ H1 H4 L2) as [t2' [Hb ->]].
      eapply H6; eauto.
Qed.

Lemma sub_subst : forall F X P Q E A B,
  sub (F ++ X ~ bind_sub Q ++ E) A B -> sub E P Q ->
  sub (map (subst_tb X P) F ++ E) (subst_tt X P A) (subst_tt X P B).
Proof.
  intros. eapply C_sub_subst; eauto.
Qed.

(* ==== MODULE D ==== *)

(* ---------- D: shared definitions (same in all D files) ---------- *)

Lemma D_typ_dec : forall a b : typ, {a = b} + {a <> b}.
Proof.
  decide equality; try apply eq_dec; try apply Nat.eq_dec.
Qed.

(* all label names occurring in a type / environment *)
Fixpoint D_labs (T : typ) : atoms :=
  match T with
  | typ_arrow T1 T2 => D_labs T1 \u D_labs T2
  | typ_all T1 T2 => D_labs T1 \u D_labs T2
  | typ_mu T1 => D_labs T1
  | typ_label l T1 => {{l}} \u D_labs T1
  | typ_rcd_cons i T1 T2 => D_labs T1 \u D_labs T2
  | _ => {}
  end.

Definition D_labs_b (b : binding) : atoms :=
  match b with bind_sub T => D_labs T | bind_typ T => D_labs T end.

Fixpoint D_labs_env (E : env) : atoms :=
  match E with
  | nil => {}
  | (x, b) :: E' => D_labs_b b \u D_labs_env E'
  end.

(* replace every label named X (with content c) by (g c), everywhere *)
Fixpoint D_sig (X : atom) (g : typ -> typ) (T : typ) : typ :=
  match T with
  | typ_arrow T1 T2 => typ_arrow (D_sig X g T1) (D_sig X g T2)
  | typ_all T1 T2 => typ_all (D_sig X g T1) (D_sig X g T2)
  | typ_mu T1 => typ_mu (D_sig X g T1)
  | typ_label l T1 => if l == X then g T1 else typ_label l (D_sig X g T1)
  | typ_rcd_cons i T1 T2 => typ_rcd_cons i (D_sig X g T1) (D_sig X g T2)
  | _ => T
  end.

Definition D_sb (X : atom) (g : typ -> typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (D_sig X g T)
  | bind_typ T => bind_typ (D_sig X g T)
  end.

(* invariant: every label named X has content satisfying Okc *)
Fixpoint D_okl (X : atom) (Okc : typ -> Prop) (T : typ) : Prop :=
  match T with
  | typ_arrow T1 T2 => D_okl X Okc T1 /\ D_okl X Okc T2
  | typ_all T1 T2 => D_okl X Okc T1 /\ D_okl X Okc T2
  | typ_mu T1 => D_okl X Okc T1
  | typ_label l T1 => if l == X then Okc T1 else D_okl X Okc T1
  | typ_rcd_cons i T1 T2 => D_okl X Okc T1 /\ D_okl X Okc T2
  | _ => True
  end.

Definition D_okb (X : atom) (Okc : typ -> Prop) (b : binding) : Prop :=
  match b with bind_sub T => D_okl X Okc T | bind_typ T => D_okl X Okc T end.

Definition D_okenv (X : atom) (Okc : typ -> Prop) (G : env) : Prop :=
  forall Y b, binds Y b G -> D_okb X Okc b.

Definition D_g (CA U1 U2 : typ) : typ -> typ :=
  fun c => if D_typ_dec c CA then U1 else U2.

(* ---------- D1: helpers for D_hole_map ---------- *)

Ltac D1_dest := match goal with |- context [if ?a == ?b then _ else _] => destruct (a == b) end.

Definition D1_ok (CA CB : typ) (c : typ) : Prop := c = CA \/ c = CB.

Lemma D1_binds_mid : forall (Y:atom) (b:binding) F (X:atom) (c:binding) E,
  binds Y b (F ++ X ~ c ++ E) -> binds Y b F \/ (Y = X /\ b = c) \/ binds Y b E.
Proof.
  intros. apply binds_app_1 in H. destruct H; auto.
  apply binds_cons_1 in H. tauto.
Qed.

Lemma D1_sig_fix : forall X g T, X \notin D_labs T -> D_sig X g T = T.
Proof.
  induction T; simpl; intros; auto;
    try (rewrite IHT1, IHT2; auto; fail);
    try (rewrite IHT; auto; fail).
  - D1_dest.
    + subst. exfalso. apply H. fsetdec.
    + rewrite IHT; auto.
Qed.

Lemma D1_okl_nolab : forall X Okc T, X \notin D_labs T -> D_okl X Okc T.
Proof.
  induction T; simpl; intros; auto;
    try (split; [apply IHT1|apply IHT2]; fsetdec; fail);
    try (apply IHT; fsetdec; fail).
  D1_dest.
  - subst. exfalso. apply H. fsetdec.
  - apply IHT. fsetdec.
Qed.

Lemma D1_okl_open : forall X (Okc : typ -> Prop),
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  forall T V K, D_okl X Okc T -> D_okl X Okc V -> D_okl X Okc (open_tt_rec K V T).
Proof.
  intros X Okc Hc.
  induction T; simpl; intros V K H1 H2; auto.
  - destruct (K === n); simpl; auto.
  - destruct H1; split; auto.
  - destruct H1; split; auto.
  - D1_dest.
    + rewrite Hc; auto.
    + auto.
  - destruct H1; split; auto.
Qed.

Lemma D1_sig_open : forall X (Okc : typ -> Prop) (g : typ -> typ),
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  (forall c, Okc c -> type (g c)) ->
  forall T V K, D_okl X Okc T ->
  D_sig X g (open_tt_rec K V T) = open_tt_rec K (D_sig X g V) (D_sig X g T).
Proof.
  intros X Okc g Hc Hg.
  induction T; simpl; intros V K H1; auto.
  - destruct (K === n); simpl; auto.
  - destruct H1; rewrite IHT1, IHT2; auto.
  - destruct H1; rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
  - D1_dest.
    + simpl; try D1_dest; try congruence.
      rewrite (Hc _ H1). symmetry. apply open_tt_rec_type.
      apply Hg; auto.
    + simpl; try D1_dest; try congruence. rewrite IHT; auto.
  - destruct H1; rewrite IHT1, IHT2; auto.
Qed.

Lemma D1_okl_open_var : forall X (Okc : typ -> Prop),
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  forall T Y, D_okl X Okc T -> D_okl X Okc (open_tt T (typ_fvar Y)).
Proof.
  intros. unfold open_tt. apply D1_okl_open; auto. simpl. auto.
Qed.

Lemma D1_sig_open_var : forall X (Okc : typ -> Prop) (g : typ -> typ),
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  (forall c, Okc c -> type (g c)) ->
  forall T Y, D_okl X Okc T ->
  D_sig X g (open_tt T (typ_fvar Y)) = open_tt (D_sig X g T) (typ_fvar Y).
Proof.
  intros. unfold open_tt. rewrite (@D1_sig_open _ _ g H H0); auto.
Qed.

Lemma D1_okl_open_lab : forall X (Okc : typ -> Prop),
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  forall T Y, Y <> X -> D_okl X Okc T ->
  D_okl X Okc (open_tt T (typ_label Y (open_tt T (typ_fvar Y)))).
Proof.
  intros. unfold open_tt at 1. apply D1_okl_open; auto. simpl.
  destruct (Y == X); try congruence.
  apply D1_okl_open_var; auto.
Qed.

Lemma D1_sig_open_lab : forall X (Okc : typ -> Prop) (g : typ -> typ),
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  (forall c, Okc c -> type (g c)) ->
  forall T Y, Y <> X -> D_okl X Okc T ->
  D_sig X g (open_tt T (typ_label Y (open_tt T (typ_fvar Y))))
  = open_tt (D_sig X g T) (typ_label Y (open_tt (D_sig X g T) (typ_fvar Y))).
Proof.
  intros. unfold open_tt at 1. rewrite (@D1_sig_open _ _ g H H0); auto.
  simpl. destruct (Y == X); try congruence.
  rewrite (@D1_sig_open_var _ _ g H H0); auto.
Qed.

Lemma D1_labs_binds : forall E Y b, binds Y b E -> D_labs_b b [<=] D_labs_env E.
Proof.
  induction E as [|[Z c] E IH]; intros Y b Hb.
  - inversion Hb.
  - apply binds_cons_1 in Hb. destruct Hb as [[? ?]|Hb].
    + subst. simpl. fsetdec.
    + simpl. apply IH in Hb. fsetdec.
Qed.

Lemma D1_sb_fix : forall X g b, X \notin D_labs_b b -> D_sb X g b = b.
Proof.
  intros X g [T|T] H; simpl in *; rewrite D1_sig_fix; auto.
Qed.

Lemma D1_binds_map : forall X g E, X \notin D_labs_env E ->
  forall F Y b, binds Y b (F ++ X ~ bind_sub typ_top ++ E) ->
  binds Y (D_sb X g b) (map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E).
Proof.
  intros X g E HX F Y b Hb.
  apply D1_binds_mid in Hb. destruct Hb as [Hb|[[? ?]|Hb]].
  - apply binds_app_2. apply binds_map; auto.
  - subst. simpl. apply binds_app_3. apply binds_cons_2; auto.
  - rewrite D1_sb_fix.
    + apply binds_app_3. apply binds_cons_3; auto.
    + apply D1_labs_binds in Hb. intro Hin. apply HX. apply Hb. auto.
Qed.

Lemma D1_okl_binds : forall X (Okc : typ -> Prop) E, X \notin D_labs_env E ->
  forall F, D_okenv X Okc F ->
  forall Y b, binds Y b (F ++ X ~ bind_sub typ_top ++ E) -> D_okb X Okc b.
Proof.
  intros X Okc E HX F Hf Y b Hb.
  apply D1_binds_mid in Hb. destruct Hb as [Hb|[[? ?]|Hb]].
  - eapply Hf; eauto.
  - subst. simpl. auto.
  - destruct b; simpl; apply D1_okl_nolab; apply D1_labs_binds in Hb;
      intro Hin; apply HX; apply Hb; auto.
Qed.

Lemma D1_okenv_cons : forall X (Okc : typ -> Prop) F Y b,
  D_okenv X Okc F -> D_okb X Okc b -> D_okenv X Okc (Y ~ b ++ F).
Proof.
  intros X Okc F Y b Hf Hb Z c Hc.
  apply binds_cons_1 in Hc. destruct Hc as [[? ?]|Hc].
  - subst. auto.
  - eapply Hf; eauto.
Qed.

Lemma D1_rt : forall X g T, rt_type T -> rt_type (D_sig X g T).
Proof.
  intros X g T H. inversion H; simpl; constructor.
Qed.

Lemma D1_collect : forall X g T E, rt_type T -> WF E T ->
  collectLabel (D_sig X g T) [=] collectLabel T.
Proof.
  induction T; intros E Hr Hw; try (inversion Hr; fail); simpl; try fsetdec.
  inversion Hw; subst.
  assert (collectLabel (D_sig X g T2) [=] collectLabel T2) by (eapply IHT2; eauto).
  fsetdec.
Qed.

Lemma D1_Tlookup_fwd : forall X g i T t,
  Tlookup i T = Some t -> Tlookup i (D_sig X g T) = Some (D_sig X g t).
Proof.
  induction T as [ | | | | | | | | | j T1 IH1 T2 IH2]; simpl; intros t H; try discriminate.
  destruct (j == i).
  - inversion H; subst. simpl. destruct (i == i); congruence.
  - simpl. destruct (j == i); try congruence. auto.
Qed.

Lemma D1_Tlookup_inv : forall X g E i T t', rt_type T -> WF E T ->
  Tlookup i (D_sig X g T) = Some t' ->
  exists t, Tlookup i T = Some t /\ t' = D_sig X g t.
Proof.
  induction T as [ | | | | | | | | | j T1 IH1 T2 IH2]; intros t' Hr Hw H; try (inversion Hr; fail).
  - simpl in H. discriminate.
  - inversion Hw; subst. simpl in H |- *.
    destruct (j == i).
    + inversion H; subst. eauto.
    + eapply IH2; eauto.
Qed.

Lemma D1_okl_Tlookup : forall X (Okc : typ -> Prop) i T t,
  D_okl X Okc T -> Tlookup i T = Some t -> D_okl X Okc t.
Proof.
  induction T as [ | | | | | | | | | j T1 IH1 T2 IH2]; simpl; intros t Hok H; try discriminate.
  destruct Hok. destruct (j == i).
  - inversion H; subst. auto.
  - eauto.
Qed.

Lemma D1_WF_map : forall X E (Okc : typ -> Prop) (g : typ -> typ),
  X \notin D_labs_env E ->
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  (forall c, Okc c -> WF (X ~ bind_sub typ_top ++ E) (g c)) ->
  forall G T, WF G T -> forall F, G = F ++ X ~ bind_sub typ_top ++ E ->
  D_okl X Okc T -> wf_env (map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E) ->
  WF (map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E) (D_sig X g T).
Proof.
  intros X E Okc g HX Hc HW.
  assert (Hg : forall c, Okc c -> type (g c)).
  { intros. eapply WF_type; eauto. }
  intros G T H.
  induction H; intros F HG Hok Hwf; subst; simpl in Hok |- *; try solve [constructor].
  - eapply WF_var. eapply (@D1_binds_map _ g _ HX) in H. simpl in H. exact H.
  - destruct Hok. apply WF_arrow; auto.
  - destruct Hok as [Hok1 Hok2].
    apply WF_all with (L := L \u dom (F ++ X ~ bind_sub typ_top ++ E)).
    + apply IHWF; auto.
    + intros Y HY.
      assert (HwY : wf_env (Y ~ bind_sub (D_sig X g T1) ++ map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E)).
      { apply wf_env_sub; [auto | apply IHWF; auto | rewrite dom_app, dom_map, <- dom_app; auto]. }
      assert (HokY : D_okl X Okc (open_tt T2 (typ_fvar Y))) by (apply D1_okl_open_var; auto).
      specialize (H1 Y ltac:(auto) (Y ~ bind_sub T1 ++ F) eq_refl HokY HwY).
      rewrite (@D1_sig_open_var _ _ g Hc Hg) in H1; auto.
  - apply WF_rec with (L := L \u {{X}} \u dom (F ++ X ~ bind_sub typ_top ++ E)).
    + intros Y HY.
      assert (HwY : wf_env (Y ~ bind_sub typ_top ++ map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E)).
      { apply wf_env_sub; [auto | apply WF_top | rewrite dom_app, dom_map, <- dom_app; auto]. }
      assert (HokY : D_okl X Okc (open_tt A (typ_fvar Y))) by (apply D1_okl_open_var; auto).
      specialize (H0 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F) eq_refl HokY HwY).
      rewrite (@D1_sig_open_var _ _ g Hc Hg) in H0; auto.
    + intros Y HY.
      assert (HwY : wf_env (Y ~ bind_sub typ_top ++ map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E)).
      { apply wf_env_sub; [auto | apply WF_top | rewrite dom_app, dom_map, <- dom_app; auto]. }
      assert (HYX : Y <> X) by (intro; subst; apply HY; fsetdec).
      assert (HokY : D_okl X Okc (open_tt A (typ_label Y (open_tt A (typ_fvar Y))))) by (apply D1_okl_open_lab; auto).
      specialize (H2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F) eq_refl HokY HwY).
      rewrite (@D1_sig_open_lab _ _ g Hc Hg) in H2; auto.
  - destruct (X0 == X).
    + subst. 
      apply WF_weaken with (F := nil) (G := map (D_sb X g) F); auto.
    + apply WF_label; auto.
  - destruct Hok as [Hok1 Hok2]. apply WF_rcd_cons; auto using D1_rt.
    pose proof (@D1_collect X g T2 _ H1 H0) as Hcl. fsetdec.
Qed.

Lemma D1_wf_env_map : forall X E (Okc : typ -> Prop) (g : typ -> typ),
  X \notin D_labs_env E ->
  (forall c, Okc c -> forall K V, open_tt_rec K V c = c) ->
  (forall c, Okc c -> WF (X ~ bind_sub typ_top ++ E) (g c)) ->
  forall F, wf_env (F ++ X ~ bind_sub typ_top ++ E) -> D_okenv X Okc F ->
  wf_env (map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E).
Proof.
  intros X E Okc g HX Hc HW.
  induction F as [|[Y b] F IH]; intros Hw Hok.
  - simpl in *. auto.
  - assert (Hok' : D_okenv X Okc F).
    { intros Z c Hb. eapply Hok. apply binds_cons_3; eauto. }
    assert (Hokb : D_okb X Okc b).
    { eapply Hok. apply binds_cons_2; auto. }
    simpl in Hw. inversion Hw; subst.
    + assert (Hw' : wf_env (map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E)) by (apply IH; auto).
      simpl. apply wf_env_sub; [auto | simpl in Hokb; eapply D1_WF_map; eauto | rewrite dom_app, dom_map, <- dom_app; auto].
    + assert (Hw' : wf_env (map (D_sb X g) F ++ X ~ bind_sub typ_top ++ E)) by (apply IH; auto).
      simpl. apply wf_env_typ; [auto | simpl in Hokb; eapply D1_WF_map; eauto | rewrite dom_app, dom_map, <- dom_app; auto].
Qed.

Lemma D1_hole_pair : forall X E CA CB U1 U2,
  sub (X ~ bind_sub typ_top ++ E) U1 U2 ->
  (forall F, sub (F ++ X ~ bind_sub typ_top ++ E) CB CA ->
             sub (X ~ bind_sub typ_top ++ E) U2 U1) ->
  forall F A B, sub (F ++ X ~ bind_sub typ_top ++ E) A B ->
  D1_ok CA CB A -> D1_ok CA CB B ->
  wf_env (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E) ->
  sub (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E)
      (D_g CA U1 U2 A) (D_g CA U1 U2 B).
Proof.
  intros X E CA CB U1 U2 Hpos Hneg F A B Hab HA HB Hwf.
  assert (Hw1 : forall U, WF (X ~ bind_sub typ_top ++ E) U ->
            WF (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E) U).
  { intros U HU. apply WF_weaken with (F := nil) (G := map (D_sb X (D_g CA U1 U2)) F); auto. }
  destruct (sub_WF Hpos) as [HW1 HW2].
  unfold D_g. destruct (D_typ_dec A CA).
  - subst A. destruct (D_typ_dec B CA).
    + apply sub_refl; auto.
    + apply (@sub_weaken nil (map (D_sb X (D_g CA U1 U2)) F) (X ~ bind_sub typ_top ++ E)); auto.
  - destruct HA as [|HA]; [congruence|]. subst A.
    destruct (D_typ_dec B CA).
    + subst B. exact (@sub_weaken nil (map (D_sb X (D_g CA U1 U2)) F) (X ~ bind_sub typ_top ++ E) _ _ (Hneg F Hab) Hwf).
    + apply sub_refl; auto.
Qed.

Lemma D1_main : forall X E CA CB U1 U2,
  wf_env (X ~ bind_sub typ_top ++ E) -> X \notin D_labs_env E ->
  type CA -> type CB ->
  sub (X ~ bind_sub typ_top ++ E) U1 U2 ->
  (forall F, sub (F ++ X ~ bind_sub typ_top ++ E) CB CA ->
             sub (X ~ bind_sub typ_top ++ E) U2 U1) ->
  forall G M N, sub G M N -> forall F, G = F ++ X ~ bind_sub typ_top ++ E ->
    D_okl X (D1_ok CA CB) M -> D_okl X (D1_ok CA CB) N ->
    D_okenv X (D1_ok CA CB) F ->
    sub (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E)
        (D_sig X (D_g CA U1 U2) M) (D_sig X (D_g CA U1 U2) N).
Proof.
  intros X E CA CB U1 U2 Hwf HX HtA HtB Hpos Hneg G M N H.
  assert (Hc : forall c, D1_ok CA CB c -> forall K V, open_tt_rec K V c = c).
  { intros c [Hc1|Hc1] K V; subst c; apply open_tt_rec_type; auto. }
  assert (HW : forall c, D1_ok CA CB c -> WF (X ~ bind_sub typ_top ++ E) (D_g CA U1 U2 c)).
  { intros c _. unfold D_g. destruct (D_typ_dec c CA).
    - exact (proj1 (sub_WF Hpos)).
    - exact (proj2 (sub_WF Hpos)). }
  assert (Hg : forall c, D1_ok CA CB c -> type (D_g CA U1 U2 c)).
  { intros. eapply WF_type; eauto. }
  induction H; intros F HG Hm Hn Hf; subst;
    pose proof (@D1_wf_env_map X E _ _ HX Hc HW F) as Hwfm.
  - (* sa_nat *)
    simpl. apply sa_nat. apply Hwfm; auto.
  - (* sa_fvar *)
    simpl. apply sa_fvar.
    + apply Hwfm; auto.
    + pose proof (@D1_WF_map X E _ (D_g CA U1 U2) HX Hc HW _ _ H0 F eq_refl I (Hwfm H Hf)) as HH.
      exact HH.
  - (* sa_top *)
    simpl. apply sa_top.
    + apply Hwfm; auto.
    + eapply D1_WF_map; eauto.
  - (* sa_trans_tvar *)
    simpl.
    assert (okU : D_okl X (D1_ok CA CB) U) by exact (@D1_okl_binds X _ E HX F Hf X0 (bind_sub U) H).
    eapply sa_trans_tvar.
    + eapply (@D1_binds_map X (D_g CA U1 U2) E HX) in H. simpl in H. exact H.
    + apply IHsub; auto.
  - (* sa_arrow *)
    simpl. destruct Hm as [Hm1 Hm2]. destruct Hn as [Hn1 Hn2].
    apply sa_arrow; [apply IHsub1 | apply IHsub2]; auto.
  - (* sa_all *)
    simpl. destruct Hm as [Hm1 Hm2]. destruct Hn as [Hn1 Hn2].
    apply sa_all with (L := L).
    + apply IHsub1; auto.
    + apply IHsub2; auto.
    + intros Y HY.
      assert (HokY1 : D_okl X (D1_ok CA CB) (open_tt T1 (typ_fvar Y))) by (apply D1_okl_open_var; auto).
      assert (HokY2 : D_okl X (D1_ok CA CB) (open_tt T2 (typ_fvar Y))) by (apply D1_okl_open_var; auto).
      assert (HfY : D_okenv X (D1_ok CA CB) (Y ~ bind_sub S2 ++ F)).
      { apply D1_okenv_cons; auto. }
      specialize (H2 Y HY (Y ~ bind_sub S2 ++ F) eq_refl HokY1 HokY2 HfY).
      rewrite (@D1_sig_open_var _ _ _ Hc Hg) in H2; auto.
      rewrite (@D1_sig_open_var _ _ _ Hc Hg) in H2; auto.
  - (* sa_rec *)
    simpl in Hm, Hn |- *.
    apply sa_rec with (L := L \u {{X}} \u dom (F ++ X ~ bind_sub typ_top ++ E)).
    + intros Y HY.
      assert (HwY : wf_env (Y ~ bind_sub typ_top ++ map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E)).
      { apply wf_env_sub; [apply Hwfm; [exact (@wf_env_tail (Y ~ bind_sub typ_top) _ (sub_wf_env (H1 Y ltac:(auto)))) | auto] | apply WF_top | rewrite dom_app, dom_map, <- dom_app; auto]. }
      assert (HokY : D_okl X (D1_ok CA CB) (open_tt A1 (typ_fvar Y))) by (apply D1_okl_open_var; auto).
      pose proof (@D1_WF_map X E _ (D_g CA U1 U2) HX Hc HW _ _ (H Y ltac:(auto)) (Y ~ bind_sub typ_top ++ F) eq_refl HokY HwY) as HH.
      rewrite (@D1_sig_open_var _ _ _ Hc Hg) in HH; auto.
    + intros Y HY.
      assert (HwY : wf_env (Y ~ bind_sub typ_top ++ map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E)).
      { apply wf_env_sub; [apply Hwfm; [exact (@wf_env_tail (Y ~ bind_sub typ_top) _ (sub_wf_env (H1 Y ltac:(auto)))) | auto] | apply WF_top | rewrite dom_app, dom_map, <- dom_app; auto]. }
      assert (HokY : D_okl X (D1_ok CA CB) (open_tt A2 (typ_fvar Y))) by (apply D1_okl_open_var; auto).
      pose proof (@D1_WF_map X E _ (D_g CA U1 U2) HX Hc HW _ _ (H0 Y ltac:(auto)) (Y ~ bind_sub typ_top ++ F) eq_refl HokY HwY) as HH.
      rewrite (@D1_sig_open_var _ _ _ Hc Hg) in HH; auto.
    + intros Y HY.
      assert (HYX : Y <> X) by (intro; subst; apply HY; fsetdec).
      assert (HokY1 : D_okl X (D1_ok CA CB) (open_tt A1 (typ_label Y (open_tt A1 (typ_fvar Y))))) by (apply D1_okl_open_lab; auto).
      assert (HokY2 : D_okl X (D1_ok CA CB) (open_tt A2 (typ_label Y (open_tt A2 (typ_fvar Y))))) by (apply D1_okl_open_lab; auto).
      assert (HfY : D_okenv X (D1_ok CA CB) (Y ~ bind_sub typ_top ++ F)).
      { apply D1_okenv_cons; simpl; auto. }
      specialize (H2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ F) eq_refl HokY1 HokY2 HfY).
      rewrite (@D1_sig_open_lab _ _ _ Hc Hg) in H2; auto.
      rewrite (@D1_sig_open_lab _ _ _ Hc Hg) in H2; auto.
  - (* sa_label *)
    simpl in Hm, Hn |- *.
    destruct (X0 == X).
    + subst. eapply (D1_hole_pair Hpos Hneg F); [eassumption | exact Hm | exact Hn | apply Hwfm; [exact (sub_wf_env H) | auto]].
    + apply sa_label. apply IHsub; auto.
  - (* sa_rcd *)
    assert (HA1 : WF (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E) (D_sig X (D_g CA U1 U2) A1)).
    { eapply D1_WF_map; eauto. }
    assert (HA2 : WF (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E) (D_sig X (D_g CA U1 U2) A2)).
    { eapply D1_WF_map; eauto. }
    pose proof (@D1_collect X (D_g CA U1 U2) A1 _ H0 H3) as C1.
    pose proof (@D1_collect X (D_g CA U1 U2) A2 _ H1 H4) as C2.
    apply sa_rcd; [apply Hwfm; auto | apply D1_rt; auto | apply D1_rt; auto | fsetdec | exact HA1 | exact HA2 |].
    { intros i t1' t2' L1 L2.
      destruct (@D1_Tlookup_inv X (D_g CA U1 U2) _ i A1 t1' H0 H3 L1) as [t1 [L1' ->]].
      destruct (@D1_Tlookup_inv X (D_g CA U1 U2) _ i A2 t2' H1 H4 L2) as [t2 [L2' ->]].
      eapply (H6 i t1 t2 L1' L2' F eq_refl); [exact (@D1_okl_Tlookup X _ i A1 t1 Hm L1') | exact (@D1_okl_Tlookup X _ i A2 t2 Hn L2') | auto].
    }
Qed.

(* THE HOLE-MAP LEMMA (proved by agent D1, used by agent D2).
   X is the fresh recursion variable of sa_rec; its labels are "holes" with contents CA / CB.
   Holes with content CA become U1, holes with content CB become U2. *)
Lemma D_hole_map : forall X E CA CB U1 U2,
  wf_env (X ~ bind_sub typ_top ++ E) -> X \notin D_labs_env E ->
  type CA -> type CB ->
  sub (X ~ bind_sub typ_top ++ E) U1 U2 ->
  (forall F, sub (F ++ X ~ bind_sub typ_top ++ E) CB CA ->
             sub (X ~ bind_sub typ_top ++ E) U2 U1) ->
  forall F M N, sub (F ++ X ~ bind_sub typ_top ++ E) M N ->
    D_okl X (fun c => c = CA \/ c = CB) M ->
    D_okl X (fun c => c = CA \/ c = CB) N ->
    D_okenv X (fun c => c = CA \/ c = CB) F ->
    sub (map (D_sb X (D_g CA U1 U2)) F ++ X ~ bind_sub typ_top ++ E)
        (D_sig X (D_g CA U1 U2) M) (D_sig X (D_g CA U1 U2) N).
Proof.
  intros X E CA CB U1 U2 Hwf HX HtA HtB Hpos Hneg F M N H Hm Hn Hf.
  exact (@D1_main X E CA CB U1 U2 Hwf HX HtA HtB Hpos Hneg _ M N H F eq_refl Hm Hn Hf).
Qed.

(* ---------- D: the three target lemmas ---------- *)

Lemma sub_mu_inst : forall E A B P,
  sub E (typ_mu A) (typ_mu B) -> WF E P ->
  sub E (open_tt A P) (open_tt B P).
Proof.
  intros E A B P H HP.
  inversion H; subst.
  2:{ exfalso. match goal with Hr : rt_type (typ_mu _) |- _ => inversion Hr end. }
  pick fresh X for (L \u dom E \u D_labs_env E \u D_labs A \u D_labs B \u fv_tt A \u fv_tt B).
  assert (HwfX : wf_env (X ~ bind_sub typ_top ++ E)) by exact (sub_wf_env (H5 X ltac:(auto))).
  assert (HwfE : wf_env E) by exact (@wf_env_tail (X ~ bind_sub typ_top) E HwfX).
  assert (tA : type (open_tt A X)) by exact (WF_type (H2 X ltac:(auto))).
  assert (tB : type (open_tt B X)) by exact (WF_type (H4 X ltac:(auto))).
  assert (HposX : sub (X ~ bind_sub typ_top ++ E) (typ_fvar X) (typ_fvar X)).
  { apply sa_fvar; auto. apply WF_var with (U := typ_top). apply binds_cons_2; auto. }
  assert (Hc : forall c, D1_ok (open_tt A X) (open_tt B X) c -> forall K V, open_tt_rec K V c = c).
  { intros c [Hc1|Hc1] K V; subst c; apply open_tt_rec_type; auto. }
  assert (Hg : forall c, D1_ok (open_tt A X) (open_tt B X) c ->
                type (D_g (open_tt A X) (typ_fvar X) (typ_fvar X) c)).
  { intros c _. unfold D_g. destruct (D_typ_dec c (open_tt A X)); constructor. }
  assert (HokA : D_okl X (fun c => c = open_tt A X \/ c = open_tt B X)
                  (open_tt A (typ_label X (open_tt A X)))).
  { unfold open_tt at 1. apply D1_okl_open; [exact Hc | apply D1_okl_nolab; auto |].
    simpl. destruct (X == X); [left; reflexivity | congruence]. }
  assert (HokB : D_okl X (fun c => c = open_tt A X \/ c = open_tt B X)
                  (open_tt B (typ_label X (open_tt B X)))).
  { unfold open_tt at 1. apply D1_okl_open; [exact Hc | apply D1_okl_nolab; auto |].
    simpl. destruct (X == X); [right; reflexivity | congruence]. }
  pose proof (@D_hole_map X E (open_tt A X) (open_tt B X) (typ_fvar X) (typ_fvar X)
                HwfX ltac:(auto) tA tB HposX (fun F _ => HposX) nil _ _
                (H5 X ltac:(auto)) HokA HokB
                (fun Y b Hb => ltac:(inversion Hb))) as HH.
  assert (Hgx : forall c, D_g (open_tt A X) (typ_fvar X) (typ_fvar X) c = typ_fvar X).
  { intros c. unfold D_g. destruct (D_typ_dec c (open_tt A X)); reflexivity. }
  assert (Hhole : forall c, D_sig X (D_g (open_tt A X) (typ_fvar X) (typ_fvar X)) (typ_label X c) = typ_fvar X).
  { intros c. simpl. destruct (X == X); [apply Hgx | congruence]. }
  assert (EA : D_sig X (D_g (open_tt A X) (typ_fvar X) (typ_fvar X))
                 (open_tt A (typ_label X (open_tt A X))) = open_tt A X).
  { refine (eq_trans (@D1_sig_open X _ _ Hc Hg A (typ_label X (open_tt A X)) 0 (@D1_okl_nolab X _ A ltac:(auto))) _).
    rewrite (@D1_sig_fix X _ A ltac:(auto)).
    rewrite Hhole. reflexivity. }
  assert (EB : D_sig X (D_g (open_tt A X) (typ_fvar X) (typ_fvar X))
                 (open_tt B (typ_label X (open_tt B X))) = open_tt B X).
  { refine (eq_trans (@D1_sig_open X _ _ Hc Hg B (typ_label X (open_tt B X)) 0 (@D1_okl_nolab X _ B ltac:(auto))) _).
    rewrite (@D1_sig_fix X _ B ltac:(auto)).
    rewrite Hhole. reflexivity. }
  rewrite EA, EB in HH. simpl in HH.
  assert (HPtop : sub E P typ_top) by (apply sa_top; auto).
  pose proof (@sub_subst nil X P typ_top E _ _ HH HPtop) as HS.
  simpl in HS.
  assert (tP : type P) by exact (WF_type HP).
  rewrite <- (@subst_tt_intro X A P ltac:(auto) tP) in HS.
  rewrite <- (@subst_tt_intro X B P ltac:(auto) tP) in HS.
  exact HS.
Qed.


(* ---------- D2 helpers ---------- *)

Lemma D2_sig_open : forall T K X g c,
  X \notin D_labs T ->
  D_sig X g (open_tt_rec K (typ_label X c) T) = open_tt_rec K (g c) T.
Proof.
  induction T as [ | | n | x | T1 IHT1 T2 IHT2 | T1 IHT1 T2 IHT2 | T IHT | l T IHT | | i T1 IHT1 T2 IHT2];
    intros K X g c HX; simpl in *.
  - reflexivity.
  - reflexivity.
  - destruct (K === n); simpl.
    + destruct (X == X); [reflexivity | congruence].
    + reflexivity.
  - reflexivity.
  - rewrite IHT1, IHT2; [reflexivity | fsetdec | fsetdec].
  - rewrite IHT1, IHT2; [reflexivity | fsetdec | fsetdec].
  - rewrite IHT; [reflexivity | fsetdec].
  - destruct (l == X).
    + exfalso. apply HX. subst. fsetdec.
    + rewrite IHT; [reflexivity | fsetdec].
  - reflexivity.
  - rewrite IHT1, IHT2; [reflexivity | fsetdec | fsetdec].
Qed.

Lemma D2_okl_open : forall T K X (Okc : typ -> Prop) c,
  X \notin D_labs T -> Okc c ->
  D_okl X Okc (open_tt_rec K (typ_label X c) T).
Proof.
  induction T as [ | | n | x | T1 IHT1 T2 IHT2 | T1 IHT1 T2 IHT2 | T IHT | l T IHT | | i T1 IHT1 T2 IHT2];
    intros K X Okc c HX Hc; simpl in *.
  - auto.
  - auto.
  - destruct (K === n); simpl.
    + destruct (X == X); [assumption | congruence].
    + auto.
  - auto.
  - split; [apply IHT1 | apply IHT2]; auto.
  - split; [apply IHT1 | apply IHT2]; auto.
  - apply IHT; auto.
  - destruct (l == X).
    + exfalso. apply HX. subst. fsetdec.
    + destruct (l == X); [congruence |]. apply IHT; auto.
  - auto.
  - split; [apply IHT1 | apply IHT2]; auto.
Qed.

Lemma D2_open_inj : forall A B K X,
  X \notin fv_tt A -> X \notin fv_tt B ->
  open_tt_rec K (typ_fvar X) A = open_tt_rec K (typ_fvar X) B -> A = B.
Proof.
  induction A as [ | | n | x | A1 IHA1 A2 IHA2 | A1 IHA1 A2 IHA2 | A IHA | l A IHA | | i A1 IHA1 A2 IHA2];
    intros B K X HA HB H;
    destruct B as [ | | m | y | B1 B2 | B1 B2 | B | l' B | | i' B1 B2]; simpl in H, HA, HB;
    try (destruct (K === n)); try (destruct (K === m));
    try discriminate H; try reflexivity.
  - congruence.
  - congruence.
  - inversion H; subst. exfalso. apply HB. fsetdec.
  - inversion H; subst. exfalso. apply HA. fsetdec.
  - congruence.
  - inversion H; f_equal; [eapply IHA1 | eapply IHA2]; try eassumption; fsetdec.
  - inversion H; f_equal; [eapply IHA1 | eapply IHA2]; try eassumption; fsetdec.
  - inversion H; f_equal; eapply IHA; try eassumption; fsetdec.
  - inversion H; f_equal; eapply IHA; try eassumption; fsetdec.
  - inversion H; f_equal; [eapply IHA1 | eapply IHA2]; try eassumption; fsetdec.
Qed.

Lemma D2_strip : forall G M N,
  fv_tt M [<=] dom G -> fv_tt N [<=] dom G ->
  forall F, sub (F ++ G) M N -> sub G M N.
Proof.
  intros G M N HM HN.
  induction F as [| [Y b] F IH]; intros H.
  - exact H.
  - apply IH.
    assert (Hwf : wf_env ((Y, b) :: (F ++ G))) by (eapply sub_wf_env; exact H).
    assert (Hu : uniq ((Y, b) :: (F ++ G))) by (apply wf_env_uniq; exact Hwf).
    destruct b as [T | T].
    + inversion Hwf; subst.
      pose proof (@sub_subst nil Y T T (F ++ G) M N H (sub_refl H3 H4)) as H'.
      simpl in H'.
      rewrite (@subst_tt_fresh Y T M) in H'; [| rewrite dom_app in *; fsetdec].
      rewrite (@subst_tt_fresh Y T N) in H'; [| rewrite dom_app in *; fsetdec].
      exact H'.
    + exact (@sub_strengthen_typ nil Y T (F ++ G) M N H).
Qed.

Lemma D2_rcd_lookup : forall E R1 R2,
  sub E R1 R2 -> rt_type R1 -> rt_type R2 ->
  forall j t1 t2, Tlookup j R1 = Some t1 -> Tlookup j R2 = Some t2 -> sub E t1 t2.
Proof.
  intros E R1 R2 H H1 H2.
  inversion H; subst; try (inversion H1; fail); try (inversion H2; fail).
  auto.
Qed.

Lemma D2_subst_unfold : forall A Z X U,
  Z <> X -> type U ->
  subst_tt X U (open_tt A (typ_label Z (open_tt A (typ_fvar Z)))) =
  open_tt (subst_tt X U A) (typ_label Z (open_tt (subst_tt X U A) (typ_fvar Z))).
Proof.
  intros A Z X U HZ HU.
  rewrite subst_tt_open_tt; [| exact HU].
  simpl. rewrite subst_tt_open_tt_var; auto.
Qed.

Lemma D2_rcd_cons_sub : forall E i a1 a2 B1 B2,
  wf_env E -> sub E a1 a2 -> sub E B1 B2 -> rt_type B1 -> rt_type B2 ->
  collectLabel B2 [<=] collectLabel B1 ->
  WF E (typ_rcd_cons i a1 B1) -> WF E (typ_rcd_cons i a2 B2) ->
  sub E (typ_rcd_cons i a1 B1) (typ_rcd_cons i a2 B2).
Proof.
  intros E i a1 a2 B1 B2 Hw Ha Hb R1 R2 Hc W1 W2.
  apply sa_rcd; auto using rt_type_rcd_cons.
  - simpl. fsetdec.
  - intros j t1 t2 L1 L2. simpl in L1, L2. destruct (i == j).
    + inversion L1; inversion L2; subst; auto.
    + eapply D2_rcd_lookup; eauto.
Qed.

Lemma D2_sig_open0 : forall T X g c,
  X \notin D_labs T ->
  D_sig X g (open_tt T (typ_label X c)) = open_tt T (g c).
Proof.
  intros. unfold open_tt. apply D2_sig_open. auto.
Qed.

Lemma D2_cong : forall E' U1 U2, sub E' U1 U2 -> sub E' U2 U1 ->
  forall Env T, WF Env T ->
  forall F X Q, Env = F ++ X ~ bind_sub Q ++ E' -> wf_env Env ->
  sub (map (subst_tb X U1) F ++ E') (subst_tt X U1 T) (subst_tt X U2 T) /\
  sub (map (subst_tb X U1) F ++ E') (subst_tt X U2 T) (subst_tt X U1 T).
Proof.
  intros E' U1 U2 H12 H21 Env T HW.
  assert (WU1 : WF E' U1) by (exact (proj1 (sub_WF H12))).
  assert (WU2 : WF E' U2) by (exact (proj2 (sub_WF H12))).
  assert (TU1 : type U1) by (eapply WF_type; exact WU1).
  assert (TU2 : type U2) by (eapply WF_type; exact WU2).
  induction HW as [ E | E | U E X0 Hb | E A B HA IHA HB IHB | L E T1 T2 HT1 IHT1 HT2 IHT2 | L E A HP1 IHP1 HP2 IHP2 | E A l HA IHA | E | E i T1 T2 H1 IH1 H2 IH2 Hrt Hnot ]; intros F X Q HE Hwf; subst E.
  - (* top *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    simpl. split; apply sa_top; auto using WF_top.
  - (* nat *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    simpl. split; apply sa_nat; auto.
  - (* var *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    assert (Hv : WF (F ++ X ~ bind_sub Q ++ E') (typ_fvar X0)) by (exact (@WF_var U _ X0 Hb)).
    pose proof (@WF_subst F X Q E' U1 (typ_fvar X0) Hv WU1 Hw) as Hv1.
    simpl in Hv1 |- *.
    destruct (X0 == X).
    + split.
      * exact (@sub_weaken nil (map (subst_tb X U1) F) E' U1 U2 H12 Hw).
      * exact (@sub_weaken nil (map (subst_tb X U1) F) E' U2 U1 H21 Hw).
    + split; apply sa_fvar; auto.
  - (* arrow *)
    destruct (IHA F X Q eq_refl Hwf) as [A1 A2].
    destruct (IHB F X Q eq_refl Hwf) as [B1 B2].
    simpl. split; apply sa_arrow; auto.
  - (* all *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    destruct (IHT1 F X Q eq_refl Hwf) as [S1 S2].
    simpl. split; apply sa_all with (L := L \u {{X}} \u dom (F ++ X ~ bind_sub Q ++ E')); auto.
    + intros Y HY.
      assert (HYX : Y <> X) by fsetdec.
      assert (Hwf' : wf_env (Y ~ bind_sub T1 ++ F ++ X ~ bind_sub Q ++ E')).
      { apply wf_env_sub; auto. }
      destruct (IHT2 Y ltac:(fsetdec) (Y ~ bind_sub T1 ++ F) X Q eq_refl Hwf') as [R1 R2].
      simpl in R1.
      rewrite <- (@subst_tt_open_tt_var X Y U1 T2 HYX TU1) in R1.
      rewrite <- (@subst_tt_open_tt_var X Y U2 T2 HYX TU2) in R1.
      exact (@sub_narrow nil Y (subst_tt X U2 T1) (subst_tt X U1 T1) _ _ _ S2 R1).
    + intros Y HY.
      assert (HYX : Y <> X) by fsetdec.
      assert (Hwf' : wf_env (Y ~ bind_sub T1 ++ F ++ X ~ bind_sub Q ++ E')).
      { apply wf_env_sub; auto. }
      destruct (IHT2 Y ltac:(fsetdec) (Y ~ bind_sub T1 ++ F) X Q eq_refl Hwf') as [R1 R2].
      simpl in R2.
      rewrite <- (@subst_tt_open_tt_var X Y U1 T2 HYX TU1) in R2.
      rewrite <- (@subst_tt_open_tt_var X Y U2 T2 HYX TU2) in R2.
      exact R2.
  - (* mu *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    set (LL := L \u {{X}} \u dom (F ++ X ~ bind_sub Q ++ E')).
    assert (KEY1 : forall Z, Z \notin LL ->
      sub (Z ~ bind_sub typ_top ++ map (subst_tb X U1) F ++ E')
          (open_tt (subst_tt X U1 A) Z) (open_tt (subst_tt X U2 A) Z) /\
      sub (Z ~ bind_sub typ_top ++ map (subst_tb X U1) F ++ E')
          (open_tt (subst_tt X U2 A) Z) (open_tt (subst_tt X U1 A) Z)).
    { intros Z HZ.
      assert (HZX : Z <> X) by (subst LL; fsetdec).
      assert (Hwf' : wf_env (Z ~ bind_sub typ_top ++ F ++ X ~ bind_sub Q ++ E')).
      { apply wf_env_sub; auto using WF_top. subst LL; fsetdec. }
      destruct (IHP1 Z ltac:(subst LL; fsetdec) (Z ~ bind_sub typ_top ++ F) X Q eq_refl Hwf') as [R1 R2].
      assert (Hm : map (subst_tb X U1) (Z ~ bind_sub typ_top ++ F) ++ E' =
                   Z ~ bind_sub typ_top ++ map (subst_tb X U1) F ++ E') by reflexivity.
      rewrite Hm in R1, R2.
      rewrite <- (@subst_tt_open_tt_var X Z U1 A HZX TU1) in R1, R2.
      rewrite <- (@subst_tt_open_tt_var X Z U2 A HZX TU2) in R1, R2.
      split; assumption. }
    assert (KEY2 : forall Z, Z \notin LL ->
      sub (Z ~ bind_sub typ_top ++ map (subst_tb X U1) F ++ E')
          (open_tt (subst_tt X U1 A) (typ_label Z (open_tt (subst_tt X U1 A) Z)))
          (open_tt (subst_tt X U2 A) (typ_label Z (open_tt (subst_tt X U2 A) Z))) /\
      sub (Z ~ bind_sub typ_top ++ map (subst_tb X U1) F ++ E')
          (open_tt (subst_tt X U2 A) (typ_label Z (open_tt (subst_tt X U2 A) Z)))
          (open_tt (subst_tt X U1 A) (typ_label Z (open_tt (subst_tt X U1 A) Z)))).
    { intros Z HZ.
      assert (HZX : Z <> X) by (subst LL; fsetdec).
      assert (Hwf' : wf_env (Z ~ bind_sub typ_top ++ F ++ X ~ bind_sub Q ++ E')).
      { apply wf_env_sub; auto using WF_top. subst LL; fsetdec. }
      destruct (IHP2 Z ltac:(subst LL; fsetdec) (Z ~ bind_sub typ_top ++ F) X Q eq_refl Hwf') as [R1 R2].
      assert (Hm : map (subst_tb X U1) (Z ~ bind_sub typ_top ++ F) ++ E' =
                   Z ~ bind_sub typ_top ++ map (subst_tb X U1) F ++ E') by reflexivity.
      rewrite Hm in R1, R2.
      rewrite (@D2_subst_unfold A Z X U1 HZX TU1) in R1, R2.
      rewrite (@D2_subst_unfold A Z X U2 HZX TU2) in R1, R2.
      split; assumption. }
    simpl. split; apply sa_rec with (L := LL).
    + intros Z HZ. exact (proj1 (sub_WF (proj1 (KEY1 Z HZ)))).
    + intros Z HZ. exact (proj2 (sub_WF (proj1 (KEY1 Z HZ)))).
    + intros Z HZ. exact (proj1 (KEY2 Z HZ)).
    + intros Z HZ. exact (proj2 (sub_WF (proj1 (KEY1 Z HZ)))).
    + intros Z HZ. exact (proj1 (sub_WF (proj1 (KEY1 Z HZ)))).
    + intros Z HZ. exact (proj2 (KEY2 Z HZ)).
  - (* label *)
    destruct (IHA F X Q eq_refl Hwf) as [R1 R2].
    simpl. split; apply sa_label; auto.
  - (* rcd_nil *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    simpl. split; apply sub_refl; auto using WF_rcd_nil.
  - (* rcd_cons *)
    assert (Hw : wf_env (map (subst_tb X U1) F ++ E')) by (eapply wf_env_subst; eauto).
    destruct (IH1 F X Q eq_refl Hwf) as [A1 A2].
    destruct (IH2 F X Q eq_refl Hwf) as [B1 B2].
    pose proof (proj1 (sub_WF A1)) as WA1.
    pose proof (proj2 (sub_WF A1)) as WA2.
    pose proof (proj1 (sub_WF B1)) as WB1.
    pose proof (proj2 (sub_WF B1)) as WB2.
    pose proof (collectLabel_subst X U1 Hrt H2) as C1.
    pose proof (collectLabel_subst X U2 Hrt H2) as C2.
    pose proof (rt_type_subst X U1 Hrt) as Rt1.
    pose proof (rt_type_subst X U2 Hrt) as Rt2.
    assert (Hn1 : i \notin collectLabel (subst_tt X U1 T2)) by (rewrite C1; exact Hnot).
    assert (Hn2 : i \notin collectLabel (subst_tt X U2 T2)) by (rewrite C2; exact Hnot).
    simpl. split.
    + apply D2_rcd_cons_sub; auto.
      * fsetdec.
      * apply WF_rcd_cons; auto.
      * apply WF_rcd_cons; auto.
    + apply D2_rcd_cons_sub; auto.
      * fsetdec.
      * apply WF_rcd_cons; auto.
      * apply WF_rcd_cons; auto.
Qed.

Lemma D2_inv_mu : forall E A B,
  sub E (typ_mu A) (typ_mu B) ->
  exists L,
    (forall X, X \notin L -> WF (X ~ bind_sub typ_top ++ E) (open_tt A X)) /\
    (forall X, X \notin L -> WF (X ~ bind_sub typ_top ++ E) (open_tt B X)) /\
    (forall X, X \notin L ->
       sub (X ~ bind_sub typ_top ++ E) (open_tt A (typ_label X (open_tt A X)))
                                       (open_tt B (typ_label X (open_tt B X)))).
Proof.
  intros E A B h.
  inversion h; subst; try (match goal with Hr : rt_type _ |- _ => inversion Hr end).
  exists L; auto.
Qed.

Lemma D2_rev : forall E A B X,
  sub E (typ_mu A) (typ_mu B) -> X \notin dom E ->
  X \notin fv_tt A -> X \notin fv_tt B ->
  sub (X ~ bind_sub typ_top ++ E) (open_tt B X) (open_tt A X) ->
  sub E (typ_mu B) (typ_mu A).
Proof.
  intros E A B X h HXE HXA HXB eneg.
  assert (wfE : wf_env E) by (eapply sub_wf_env; exact h).
  destruct (D2_inv_mu h) as [L [WFA [WFB _]]].
  apply sa_rec with (L := L \u {{X}} \u dom E).
  - intros Y HY. apply WFB. fsetdec.
  - intros Y HY. apply WFA. fsetdec.
  - intros Y HY.
    assert (HYX : Y <> X) by fsetdec.
    assert (HYE : Y \notin dom E) by fsetdec.
    assert (wfE1 : wf_env (Y ~ bind_sub typ_top ++ E)) by (apply wf_env_sub; auto using WF_top).
    assert (wfE2 : wf_env (X ~ bind_sub typ_top ++ Y ~ bind_sub typ_top ++ E)).
    { apply wf_env_sub; auto using WF_top. }
    assert (WY : WF (Y ~ bind_sub typ_top ++ E) (typ_fvar Y)).
    { apply (@WF_var typ_top _ Y). simpl. auto. }
    assert (hw : sub (Y ~ bind_sub typ_top ++ E) (typ_mu A) (typ_mu B)).
    { exact (@sub_weaken nil (Y ~ bind_sub typ_top) E _ _ h wfE1). }
    pose proof (sub_mu_inst hw WY) as hY.
    assert (enegw : sub (X ~ bind_sub typ_top ++ Y ~ bind_sub typ_top ++ E) (open_tt B X) (open_tt A X)).
    { exact (@sub_weaken (X ~ bind_sub typ_top) (Y ~ bind_sub typ_top) E _ _ eneg wfE2). }
    assert (nY : sub (Y ~ bind_sub typ_top ++ E) (open_tt B Y) (open_tt A Y)).
    { pose proof (@sub_subst nil X (typ_fvar Y) typ_top (Y ~ bind_sub typ_top ++ E) _ _ enegw
                    (sa_top _ _ wfE1 WY)) as R.
      simpl in R.
      rewrite <- (@subst_tt_intro X B (typ_fvar Y) HXB (type_var Y)) in R.
      rewrite <- (@subst_tt_intro X A (typ_fvar Y) HXA (type_var Y)) in R.
      exact R. }
    set (ZB := typ_label Y (open_tt B Y)).
    set (ZA := typ_label Y (open_tt A Y)).
    assert (sZ1 : sub (Y ~ bind_sub typ_top ++ E) ZB ZA) by (apply sa_label; exact nY).
    assert (sZ2 : sub (Y ~ bind_sub typ_top ++ E) ZA ZB) by (apply sa_label; exact hY).
    assert (WZB : WF (Y ~ bind_sub typ_top ++ E) ZB) by exact (proj1 (sub_WF sZ1)).
    assert (TZB : type ZB) by (eapply WF_type; exact WZB).
    assert (TZA : type ZA) by (eapply WF_type; exact (proj2 (sub_WF sZ1))).
    assert (n2 : sub (Y ~ bind_sub typ_top ++ E) (open_tt B ZB) (open_tt A ZB)).
    { pose proof (@sub_subst nil X ZB typ_top (Y ~ bind_sub typ_top ++ E) _ _ enegw
                    (sa_top _ _ wfE1 WZB)) as R.
      simpl in R.
      rewrite <- (@subst_tt_intro X B ZB HXB TZB) in R.
      rewrite <- (@subst_tt_intro X A ZB HXA TZB) in R.
      exact R. }
    assert (WAX : WF (X ~ bind_sub typ_top ++ Y ~ bind_sub typ_top ++ E) (open_tt A X)).
    { apply (@WF_weaken (X ~ bind_sub typ_top) (Y ~ bind_sub typ_top) E).
      - exact (proj2 (sub_WF eneg)).
      - exact wfE2. }
    pose proof (D2_cong sZ1 sZ2 WAX nil X typ_top eq_refl wfE2) as C.
    destruct C as [C1 _].
    simpl in C1.
    rewrite <- (@subst_tt_intro X A ZB HXA TZB) in C1.
    rewrite <- (@subst_tt_intro X A ZA HXA TZA) in C1.
    eapply sub_trans; [exact n2 | exact C1].
Qed.

Lemma sub_mu_unfold : forall E A B,
  sub E (typ_mu A) (typ_mu B) ->
  sub E (open_tt A (typ_mu A)) (open_tt B (typ_mu B)).
Proof.
  intros E A B h.
  assert (wfE : wf_env E) by (eapply sub_wf_env; exact h).
  destruct (D2_inv_mu h) as [L [WFA [WFB Hsub]]].
  pick fresh X for (L \u dom E \u D_labs_env E \u D_labs A \u D_labs B \u fv_tt A \u fv_tt B).
  assert (wfX : wf_env (X ~ bind_sub typ_top ++ E)) by (apply wf_env_sub; auto using WF_top).
  assert (hw : sub (X ~ bind_sub typ_top ++ E) (typ_mu A) (typ_mu B)).
  { exact (@sub_weaken nil (X ~ bind_sub typ_top) E _ _ h wfX). }
  assert (WA : WF (X ~ bind_sub typ_top ++ E) (open_tt A X)) by (apply WFA; auto).
  assert (WB : WF (X ~ bind_sub typ_top ++ E) (open_tt B X)) by (apply WFB; auto).
  assert (Hneg : forall F, sub (F ++ X ~ bind_sub typ_top ++ E) (open_tt B X) (open_tt A X) ->
                           sub (X ~ bind_sub typ_top ++ E) (typ_mu B) (typ_mu A)).
  { intros F HF.
    pose proof (@D2_strip (X ~ bind_sub typ_top ++ E) (open_tt B X) (open_tt A X)
                  (WF_fv WB) (WF_fv WA) F HF) as HF0.
    pose proof (D2_rev h ltac:(auto) ltac:(auto) ltac:(auto) HF0) as r.
    exact (@sub_weaken nil (X ~ bind_sub typ_top) E _ _ r wfX). }
  pose proof (@D_hole_map X E (open_tt A X) (open_tt B X) (typ_mu A) (typ_mu B) wfX ltac:(auto)
                (WF_type WA) (WF_type WB) hw Hneg nil
                (open_tt A (typ_label X (open_tt A X))) (open_tt B (typ_label X (open_tt B X)))
                (Hsub X ltac:(auto))
                (@D2_okl_open A 0 X (fun c => c = open_tt A X \/ c = open_tt B X) (open_tt A X)
                   ltac:(auto) (or_introl eq_refl))
                (@D2_okl_open B 0 X (fun c => c = open_tt A X \/ c = open_tt B X) (open_tt B X)
                   ltac:(auto) (or_intror eq_refl))
                ltac:(intros Y b Hb; inversion Hb)) as hm.
  rewrite (@D2_sig_open0 A X _ _ ltac:(auto)) in hm.
  rewrite (@D2_sig_open0 B X _ _ ltac:(auto)) in hm.
  unfold D_g in hm.
  cbv beta in hm.
  destruct (D_typ_dec (open_tt A X) (open_tt A X)) as [_ | Hne]; [| congruence].
  assert (hm2 : sub (X ~ bind_sub typ_top ++ E) (open_tt A (typ_mu A)) (open_tt B (typ_mu B))).
  { destruct (D_typ_dec (open_tt B X) (open_tt A X)) as [e | ne].
    - assert (BA : B = A).
      { eapply D2_open_inj; [ | | exact e]; auto. }
      subst B. exact hm.
    - exact hm. }
  pose proof (@sub_subst nil X typ_top typ_top E _ _ hm2 (sa_top _ _ wfE (WF_top E))) as R.
  simpl in R.
  rewrite (@subst_tt_fresh X typ_top (open_tt A (typ_mu A))) in R.
  rewrite (@subst_tt_fresh X typ_top (open_tt B (typ_mu B))) in R.
  - exact R.
  - pose proof (fv_tt_open_tt_rec_upper B (typ_mu B) 0) as Hu. unfold open_tt. simpl in Hu. fsetdec.
  - pose proof (fv_tt_open_tt_rec_upper A (typ_mu A) 0) as Hu. unfold open_tt. simpl in Hu. fsetdec.
Qed.

Lemma D2_inv_mu_l : forall E A T,
  sub E (typ_mu A) T -> T = typ_top \/ exists A', T = typ_mu A'.
Proof.
  intros E A T H.
  inversion H; subst; try (match goal with Hr : rt_type (typ_mu _) |- _ => inversion Hr end); eauto.
Qed.

Lemma D2_inv_top : forall E T, sub E typ_top T -> T = typ_top.
Proof.
  intros E T H.
  inversion H; subst; try (match goal with Hr : rt_type typ_top |- _ => inversion Hr end); eauto.
Qed.

Lemma D2_not_top_mu : forall E B, sub E typ_top (typ_mu B) -> False.
Proof.
  intros E B H.
  inversion H; subst; try (match goal with Hr : rt_type typ_top |- _ => inversion Hr end); eauto.
Qed.

Lemma sub_unfold_chain : forall E A B T S,
  sub E (typ_mu A) T -> sub E T S -> sub E S (typ_mu B) ->
  sub E (open_tt A T) (open_tt B S).
Proof.
  intros E A B T S h1 h2 h3.
  destruct (D2_inv_mu_l h1) as [-> | [A' ->]].
  - rewrite (D2_inv_top h2) in h3. exfalso. exact (D2_not_top_mu h3).
  - destruct (D2_inv_mu_l h2) as [-> | [A'' ->]].
    + exfalso. exact (D2_not_top_mu h3).
    + pose proof (sub_mu_inst h1 (proj2 (sub_WF h1))) as s1.
      pose proof (sub_mu_unfold h2) as s2.
      pose proof (sub_mu_inst h3 (proj1 (sub_WF h3))) as s3.
      eapply sub_trans; [exact s1 | eapply sub_trans; [exact s2 | exact s3]].
Qed.
(* ==== MODULE E ==== *)
Require Import Lia.

Notation E_nil := (@nil (atom * binding)).
(* ---------- term-level syntax lemmas ---------- *)

Ltac E_aux_bvar n j i H :=
  destruct (j === n); subst;
  [ destruct (i === n); subst; [congruence|]; reflexivity
  | simpl in H; destruct (i === n); subst; [congruence|]; reflexivity ].

Lemma E_open_tt_rec_type_aux : forall T j V U i, i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V U i Hij H; simpl in *;
    assert (HS : S i <> S j) by lia;
    first [ reflexivity | (injection H; intros; f_equal; eauto; fail) | E_aux_bvar n j i H ].
Qed.

Lemma E_open_te_rec_type_aux : forall e j V u i, i <> j ->
  open_te_rec j V e = open_te_rec i u (open_te_rec j V e) ->
  e = open_te_rec i u e.
Proof.
  induction e; intros j V u i Hij H; simpl in *;
    assert (HS : S i <> S j) by lia;
    first [ reflexivity | (injection H; intros; f_equal; eauto using E_open_tt_rec_type_aux; fail) ].
Qed.

Lemma E_open_ee_rec_expr_aux : forall e j v u i, i <> j ->
  open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
  e = open_ee_rec i u e.
Proof.
  induction e; intros j v u i Hij H; simpl in *;
    assert (HS : S i <> S j) by lia;
    first [ reflexivity | (injection H; intros; f_equal; eauto; fail) | E_aux_bvar n j i H ].
Qed.

Lemma E_open_ee_rec_type_aux : forall e j V u i,
  open_te_rec j V e = open_ee_rec i u (open_te_rec j V e) ->
  e = open_ee_rec i u e.
Proof.
  induction e; intros j V u i H; simpl in *;
    first [ reflexivity | (injection H; intros; f_equal; eauto; fail)
          | (destruct (i === n); auto) ].
Qed.

Lemma E_open_te_rec_expr_aux : forall e j Q i P,
  open_ee_rec j P e = open_ee_rec j P (open_te_rec i Q e) ->
  e = open_te_rec i Q e.
Proof.
  induction e; intros j Q i P H; simpl in *;
    first [ reflexivity | (injection H; intros; f_equal; eauto; fail) ].
Qed.

Lemma E_open_te_rec_open_ee_rec : forall e K U j x,
  open_te_rec K U (open_ee_rec j (exp_fvar x) e) = open_ee_rec j (exp_fvar x) (open_te_rec K U e).
Proof.
  induction e; intros; simpl; try (f_equal; auto; fail).
  destruct (j === n); auto.
Qed.

Lemma E_open_ee_rec_expr : forall e, expr e -> forall k u, e = open_ee_rec k u e.
Proof.
  induction 1; intros k u; simpl; auto; try (f_equal; auto; fail).
  - f_equal. pick fresh x for L.
    apply (@E_open_ee_rec_expr_aux e1 0 (exp_fvar x) u (S k)); [lia|].
    apply (H1 x Fr (S k) u).
  - f_equal. pick fresh X for L.
    apply (@E_open_ee_rec_type_aux e1 0 (typ_fvar X) u k).
    apply (H1 X Fr k u).
Qed.

Lemma E_open_tt_rec_type_sym : forall T U K, type T -> T = open_tt_rec K U T.
Proof. intros; symmetry; apply open_tt_rec_type; auto. Qed.

Lemma E_open_te_rec_expr : forall e, expr e -> forall K U, e = open_te_rec K U e.
Proof.
  induction 1; intros K U; simpl; auto;
    try (f_equal; auto using E_open_tt_rec_type_sym; fail).
  - f_equal; [apply E_open_tt_rec_type_sym; auto|]. pick fresh x for L.
    apply (@E_open_te_rec_expr_aux e1 0 U K x).
    pose proof (H1 x Fr K U) as H2. unfold open_ee in H2.
    rewrite E_open_te_rec_open_ee_rec in H2. auto.
  - f_equal; [apply E_open_tt_rec_type_sym; auto|]. pick fresh X for L.
    apply (@E_open_te_rec_type_aux e1 0 (typ_fvar X) U (S K)); [lia|].
    apply (H1 X Fr (S K) U).
Qed.

Lemma E_subst_ee_open_ee_rec : forall e1 e2 x u k, expr u ->
  subst_ee x u (open_ee_rec k e2 e1) = open_ee_rec k (subst_ee x u e2) (subst_ee x u e1).
Proof.
  induction e1; intros; simpl; try (f_equal; auto; fail).
  - destruct (k === n); auto.
  - destruct (a == x); auto. apply E_open_ee_rec_expr; auto.
Qed.

Lemma E_subst_ee_open_ee_var : forall x y u e, y <> x -> expr u ->
  open_ee (subst_ee x u e) (exp_fvar y) = subst_ee x u (open_ee e (exp_fvar y)).
Proof.
  intros. unfold open_ee. rewrite E_subst_ee_open_ee_rec; auto. simpl.
  destruct (y == x); [congruence | reflexivity].
Qed.

Lemma E_subst_ee_open_te_rec : forall e T x u k, expr u ->
  subst_ee x u (open_te_rec k T e) = open_te_rec k T (subst_ee x u e).
Proof.
  induction e; intros; simpl; try (f_equal; auto; fail).
  destruct (a == x); auto. apply E_open_te_rec_expr; auto.
Qed.

Lemma E_subst_ee_open_te_var : forall e X x u, expr u ->
  open_te (subst_ee x u e) (typ_fvar X) = subst_ee x u (open_te e (typ_fvar X)).
Proof.
  intros. unfold open_te. rewrite E_subst_ee_open_te_rec; auto.
Qed.

Lemma E_subst_te_open_ee_rec : forall e1 e2 Z P k,
  subst_te Z P (open_ee_rec k e2 e1) = open_ee_rec k (subst_te Z P e2) (subst_te Z P e1).
Proof.
  induction e1; intros; simpl; try (f_equal; auto; fail).
  destruct (k === n); auto.
Qed.

Lemma E_subst_te_open_ee_var : forall Z P e y,
  subst_te Z P (open_ee e (exp_fvar y)) = open_ee (subst_te Z P e) (exp_fvar y).
Proof.
  intros. unfold open_ee. rewrite E_subst_te_open_ee_rec. reflexivity.
Qed.

Lemma E_subst_te_open_te_rec : forall e T Z P k, type P ->
  subst_te Z P (open_te_rec k T e) = open_te_rec k (subst_tt Z P T) (subst_te Z P e).
Proof.
  induction e; intros; simpl; try (f_equal; auto using subst_tt_open_tt_rec; fail).
Qed.

Lemma E_subst_te_open_te_var : forall Z Y P e, Y <> Z -> type P ->
  open_te (subst_te Z P e) (typ_fvar Y) = subst_te Z P (open_te e (typ_fvar Y)).
Proof.
  intros. unfold open_te. rewrite E_subst_te_open_te_rec; auto. simpl.
  destruct (Y == Z); [congruence | reflexivity].
Qed.

Lemma E_subst_tt_intro_rec : forall T X U k, X \notin fv_tt T -> type U ->
  open_tt_rec k U T = subst_tt X U (open_tt_rec k (typ_fvar X) T).
Proof.
  induction T; intros; simpl in *; try (f_equal; auto; fail).
  - destruct (k === n); simpl; auto. destruct (X == X); [auto | congruence].
  - destruct (a == X); [subst; fsetdec | auto].
Qed.

Lemma E_subst_te_intro_rec : forall e X U k, X \notin fv_te e -> type U ->
  open_te_rec k U e = subst_te X U (open_te_rec k (typ_fvar X) e).
Proof.
  induction e; intros; simpl in *; try (f_equal; auto using E_subst_tt_intro_rec; fail).
Qed.

Lemma E_subst_ee_intro_rec : forall e x u k, x \notin fv_ee e -> expr u ->
  open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e).
Proof.
  induction e; intros; simpl in *; try (f_equal; auto; fail).
  - destruct (k === n); simpl; auto. destruct (x == x); [auto | congruence].
  - destruct (a == x); [subst; fsetdec | auto].
Qed.

Lemma E_subst_ee_intro : forall e x u, x \notin fv_ee e -> expr u ->
  open_ee e u = subst_ee x u (open_ee e (exp_fvar x)).
Proof. intros. apply E_subst_ee_intro_rec; auto. Qed.

Lemma E_subst_te_intro : forall e X U, X \notin fv_te e -> type U ->
  open_te e U = subst_te X U (open_te e (typ_fvar X)).
Proof. intros. apply E_subst_te_intro_rec; auto. Qed.

(* ---------- inversions on wf_env ---------- *)

Lemma E_wf_env_typ_inv : forall E x V,
  wf_env (x ~ bind_typ V ++ E) -> wf_env E /\ WF E V.
Proof. intros. inversion H; subst; auto. Qed.

Lemma E_wf_env_sub_inv : forall E x V,
  wf_env (x ~ bind_sub V ++ E) -> wf_env E /\ WF E V.
Proof. intros. inversion H; subst; auto. Qed.

Lemma E_typing_wf_env : forall E e T, typing E e T -> wf_env E.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    auto; try (eapply sub_wf_env; eauto; fail).
  - pick fresh x for L. destruct (E_wf_env_typ_inv (IH x Fr)); auto.
  - pick fresh x for L. destruct (E_wf_env_sub_inv (IH x Fr)); auto.
Qed.

Lemma E_wf_env_tail_typ : forall E x V,
  wf_env (x ~ bind_typ V ++ E) -> wf_env E.
Proof. intros. apply E_wf_env_typ_inv in H. tauto. Qed.

Lemma E_typing_wf_typ : forall L E V e1 T1,
  (forall x : atom, x `notin` L -> typing (x ~ bind_typ V ++ E) (open_ee e1 x) T1) ->
  WF E V.
Proof.
  intros. pick fresh x for L.
  pose proof (E_typing_wf_env (H x Fr)) as H'.
  destruct (E_wf_env_typ_inv H'); auto.
Qed.

Lemma E_typing_wf_sub : forall L E V e1 T1,
  (forall x : atom, x `notin` L -> typing (x ~ bind_sub V ++ E) (open_te e1 x) (open_tt T1 x)) ->
  WF E V.
Proof.
  intros. pick fresh x for L.
  pose proof (E_typing_wf_env (H x Fr)) as H'.
  destruct (E_wf_env_sub_inv H'); auto.
Qed.

Lemma E_typing_expr : forall E e T, typing E e T -> expr e.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn].
  - apply expr_nat.
  - apply expr_var.
  - apply expr_abs with (L := L); auto. apply WF_type with (E := E).
    eapply E_typing_wf_typ; eauto.
  - apply expr_app; auto.
  - apply expr_tabs with (L := L); auto. apply WF_type with (E := E).
    eapply E_typing_wf_sub; eauto.
  - apply expr_tapp; auto. apply sub_WF in Hs. destruct Hs. eauto using WF_type.
  - apply expr_fold; auto. apply sub_WF in Hs. destruct Hs. eauto using WF_type.
  - apply expr_unfold; auto. apply sub_WF in Hs. destruct Hs. eauto using WF_type.
  - auto.
  - apply expr_rcd_proj; auto.
  - apply expr_rcd_nil.
  - apply expr_rcd_cons; auto.
Qed.

Lemma E_WF_open : forall E Q T P L, wf_env E ->
  (forall X, X \notin L -> WF (X ~ bind_sub Q ++ E) (open_tt T X)) ->
  WF E P -> WF E (open_tt T P).
Proof.
  intros E Q T P L Hw H HP.
  pick fresh X for (L \u fv_tt T).
  rewrite (@subst_tt_intro X T P); [|auto | eauto using WF_type].
  exact (@WF_subst E_nil X Q E P (open_tt T X) (H X ltac:(auto)) HP Hw).
Qed.

(* shape of record expressions' types *)

Lemma E_sub_rt_inv : forall E S T, sub E S T -> rt_type S ->
  T = typ_top \/ (rt_type T /\ collectLabel T [<=] collectLabel S).
Proof.
  intros E S T Hs Hr. inversion Hr; subst; inversion Hs; subst; auto.
Qed.

Lemma E_sub_top_inv : forall E T, sub E typ_top T -> T = typ_top.
Proof.
  intros E T Hs. inversion Hs; subst; auto.
  match goal with H : rt_type typ_top |- _ => inversion H end.
Qed.

Lemma E_typing_rcd_shape : forall E e T, typing E e T -> rt_expr e ->
  T = typ_top \/ (rt_type T /\ collectLabel T [<=] collectLabele e).
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros Hrt; try (inversion Hrt; fail).
  - destruct (IH Hrt) as [-> | [Hr Hc]].
    + apply E_sub_top_inv in Hs. auto.
    + destruct (E_sub_rt_inv Hs Hr) as [? | [? ?]]; [left; auto | right].
      split; auto. fsetdec.
  - right. split; simpl; auto using rt_type. fsetdec.
  - right. split; auto using rt_type. simpl.
    destruct (IH2 Hre) as [-> | [_ Hc]]; [inversion Hr | ].
    fsetdec.
Qed.

Lemma E_typing_WF : forall E e T, typing E e T -> WF E T.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn].
  - apply WF_nat.
  - eauto using wf_env_binds_WF_typ.
  - pick fresh x for L. apply WF_arrow; [eapply E_typing_wf_typ; eauto|].
    exact (@WF_strengthen_typ E_nil x V E T1 (IH x Fr)).
  - inversion IH1; auto.
  - apply WF_all with (L := L); [eapply E_typing_wf_sub; eauto | auto].
  - inversion IH1; subst.
    apply sub_WF in Hs as [? ?]. eapply E_WF_open; eauto using E_typing_wf_env.
  - apply sub_WF in Hs; tauto.
  - apply sub_WF in Hs as [? Hm]. inversion Hm; subst.
    eapply E_WF_open; eauto using E_typing_wf_env.
  - apply sub_WF in Hs; tauto.
  - eauto using Tlookup_WF.
  - apply WF_rcd_nil.
  - apply WF_rcd_cons; auto.
    destruct (E_typing_rcd_shape H2 Hre) as [-> | [_ Hc]]; [inversion Hr|].
    intro. apply Hn. apply Hc. auto.
Qed.

Lemma E_typing_weaken_gen : forall G e T, typing G e T ->
  forall F E H', G = F ++ E -> wf_env (F ++ H' ++ E) -> typing (F ++ H' ++ E) e T.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros F E0 H' -> Hw'.
  - apply typing_nat; auto.
  - apply typing_var; auto using binds_weaken.
  - apply typing_abs with (L := L \u dom (F ++ H' ++ E0)). intros x Hx.
    assert (WF (F ++ E0) V) as HV.
    { pick fresh y for L.
      pose proof (E_typing_wf_env (Hb y Fr)) as H0.
      destruct (E_wf_env_typ_inv H0); auto. }
    pose proof (IH x ltac:(auto) (x ~ bind_typ V ++ F) E0 H') as HH.
    simpl_env in HH. apply HH; auto.
    apply wf_env_typ; auto using WF_weaken.
  - apply typing_app with (T1 := T1); auto.
  - apply typing_tabs with (L := L \u dom (F ++ H' ++ E0)). intros x Hx.
    assert (WF (F ++ E0) V) as HV.
    { pick fresh y for L.
      pose proof (E_typing_wf_env (Hb y Fr)) as H0.
      destruct (E_wf_env_sub_inv H0); auto. }
    pose proof (IH x ltac:(auto) (x ~ bind_sub V ++ F) E0 H') as HH.
    simpl_env in HH. apply HH; auto.
    apply wf_env_sub; auto using WF_weaken.
  - apply typing_tapp with (T1 := T1); auto. apply sub_weaken; auto.
  - apply typing_fold with (A := A); auto. apply sub_weaken; auto.
  - apply typing_unfold with (T := T); auto. apply sub_weaken; auto.
  - apply typing_sub with (S := S); auto. apply sub_weaken; auto.
  - apply typing_proj with (T := T); auto.
  - apply typing_rcd_nil; auto.
  - apply typing_rcd_cons; auto.
Qed.

Lemma E_typing_weaken : forall F G E e T,
  typing (F ++ E) e T -> wf_env (F ++ G ++ E) -> typing (F ++ G ++ E) e T.
Proof. intros. eapply E_typing_weaken_gen; eauto. Qed.

Inductive E_rcd_ok : exp -> Prop :=
  | E_ok_nil : E_rcd_ok exp_rcd_nil
  | E_ok_cons : forall i e1 e2, E_rcd_ok e2 -> E_rcd_ok (exp_rcd_cons i e1 e2).

Lemma E_ok_rt : forall e, E_rcd_ok e -> rt_expr e.
Proof. intros. inversion H; auto using rt_expr. Qed.

Lemma E_typing_rcd_ok : forall E e T, typing E e T -> rt_expr e -> E_rcd_ok e.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros Hrt; try (inversion Hrt; fail).
  - auto.
  - apply E_ok_nil.
  - apply E_ok_cons. auto.
Qed.

Lemma E_subst_ee_rt : forall x u e, rt_expr e -> rt_expr (subst_ee x u e).
Proof. intros. inversion H; simpl; auto using rt_expr. Qed.

Lemma E_subst_te_rt : forall X P e, rt_expr e -> rt_expr (subst_te X P e).
Proof. intros. inversion H; simpl; auto using rt_expr. Qed.

Lemma E_subst_ee_collect : forall x u e, E_rcd_ok e ->
  collectLabele (subst_ee x u e) = collectLabele e.
Proof. induction 1; simpl; auto. rewrite IHE_rcd_ok. auto. Qed.

Lemma E_subst_te_collect : forall X P e, E_rcd_ok e ->
  collectLabele (subst_te X P e) = collectLabele e.
Proof. induction 1; simpl; auto. rewrite IHE_rcd_ok. auto. Qed.

Lemma E_typing_subst_ee_gen : forall G e T, typing G e T ->
  forall F E x U u, G = F ++ x ~ bind_typ U ++ E -> typing E u U ->
  typing (F ++ E) (subst_ee x u e) T.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros F E0 x0 U u -> Hu; simpl.
  - apply typing_nat. eauto using wf_env_strengthen_typ.
  - destruct (x == x0).
    + subst. assert (bind_typ T = bind_typ U) as HTU by (eapply binds_mid_eq; eauto using wf_env_uniq).
      injection HTU as HTU.
      subst. apply E_typing_weaken with (F := E_nil); simpl_env; auto.
      eauto using wf_env_strengthen_typ.
    + apply typing_var; [eauto using wf_env_strengthen_typ|].
      eapply binds_remove_mid; eauto.
  - apply typing_abs with (L := L \u {{x0}}). intros y Hy.
    rewrite E_subst_ee_open_ee_var; [| auto | eauto using E_typing_expr].
    pose proof (IH y ltac:(auto) (y ~ bind_typ V ++ F) E0 x0 U u) as HH.
    simpl_env in HH. apply HH; auto.
  - apply typing_app with (T1 := T1); eauto.
  - apply typing_tabs with (L := L). intros y Hy.
    rewrite E_subst_ee_open_te_var; [| eauto using E_typing_expr].
    pose proof (IH y ltac:(auto) (y ~ bind_sub V ++ F) E0 x0 U u) as HH.
    simpl_env in HH. apply HH; auto.
  - apply typing_tapp with (T1 := T1); eauto using sub_strengthen_typ.
  - apply typing_fold with (A := A); eauto using sub_strengthen_typ.
  - apply typing_unfold with (T := T); eauto using sub_strengthen_typ.
  - apply typing_sub with (S := S); eauto using sub_strengthen_typ.
  - apply typing_proj with (T := T); eauto.
  - apply typing_rcd_nil. eauto using wf_env_strengthen_typ.
  - pose proof (E_subst_ee_collect x0 u (E_typing_rcd_ok H2 Hre)) as Hc.
    apply typing_rcd_cons; [eapply IH1; eauto | eapply IH2; eauto | auto | apply E_subst_ee_rt; auto | rewrite Hc; auto].
Qed.

Lemma E_typing_subst_ee : forall F x U E e u T,
  typing (F ++ x ~ bind_typ U ++ E) e T -> typing E u U ->
  typing (F ++ E) (subst_ee x u e) T.
Proof. intros. eapply E_typing_subst_ee_gen; eauto. Qed.

Lemma E_typing_subst_te_gen : forall G e T, typing G e T ->
  forall F E X Q P, G = F ++ X ~ bind_sub Q ++ E -> sub E P Q ->
  typing (map (subst_tb X P) F ++ E) (subst_te X P e) (subst_tt X P T).
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros F E0 X0 Q P -> HP;
    pose proof (sub_WF HP) as [HWP _];
    pose proof (WF_type HWP) as Htp; simpl.
  - apply typing_nat. eauto using wf_env_subst.
  - apply typing_var; [eauto using wf_env_subst|].
    destruct (binds_app_1 _ _ _ _ _ Hb) as [Hb1 | Hb1].
    + apply binds_app_l. apply (binds_map _ _ (subst_tb X0 P)) in Hb1. simpl in Hb1. auto.
    + destruct (binds_app_1 _ _ _ _ _ Hb1) as [Hb2 | Hb2].
      * apply binds_one_iff in Hb2. destruct Hb2 as [_ Hb2]. discriminate.
      * apply binds_app_r.
        assert (HwE : wf_env E0) by eauto using wf_env_tail.
        assert (HX : X0 `notin` dom E0) by eauto using fresh_mid_tail, wf_env_uniq.
        assert (Hfv := @wf_env_binds_fv_typ E0 x T HwE Hb2).
        rewrite subst_tt_fresh; auto.
  - apply typing_abs with (L := L \u {{X0}}). intros y Hy.
    pose proof (IH y ltac:(auto) (y ~ bind_typ V ++ F) E0 X0 Q P) as HH.
    simpl in HH. rewrite <- E_subst_te_open_ee_var.
    simpl_env in HH. apply HH; auto.
  - apply typing_app with (T1 := subst_tt X0 P T1); eauto.
  - apply typing_tabs with (L := L \u {{X0}}). intros Y HY.
    pose proof (IH Y ltac:(auto) (Y ~ bind_sub V ++ F) E0 X0 Q P) as HH.
    simpl in HH.
    rewrite E_subst_te_open_te_var; [| auto | auto].
    rewrite subst_tt_open_tt_var; [| auto | auto].
    simpl_env in HH. apply HH; auto.
  - rewrite subst_tt_open_tt; auto.
    apply typing_tapp with (T1 := subst_tt X0 P T1).
    + simpl in IH1. eapply IH1; eauto.
    + eapply sub_subst; eauto.
  - apply typing_fold with (A := subst_tt X0 P A).
    + pose proof (@sub_subst F X0 P Q E0 _ _ Hs HP) as HH. simpl in HH. auto.
    + rewrite <- subst_tt_open_tt; auto. eapply IH; eauto.
  - rewrite subst_tt_open_tt; auto.
    apply typing_unfold with (A := subst_tt X0 P A) (T := subst_tt X0 P T).
    + eapply IH; eauto.
    + pose proof (@sub_subst F X0 P Q E0 _ _ Hs HP) as HH. simpl in HH. auto.
  - apply typing_sub with (S := subst_tt X0 P S).
    + eapply IH; eauto.
    + eapply sub_subst; eauto.
  - apply typing_proj with (T := subst_tt X0 P T).
    + eapply IH; eauto.
    + apply Tlookup_subst_some; auto.
  - apply typing_rcd_nil. eauto using wf_env_subst.
  - pose proof (E_subst_te_collect X0 P (E_typing_rcd_ok H2 Hre)) as Hc.
    apply typing_rcd_cons; [eapply IH1; eauto | eapply IH2; eauto
      | apply rt_type_subst; auto | apply E_subst_te_rt; auto | rewrite Hc; auto].
Qed.

Lemma E_typing_subst_te : forall F X Q E e P T,
  typing (F ++ X ~ bind_sub Q ++ E) e T -> sub E P Q ->
  typing (map (subst_tb X P) F ++ E) (subst_te X P e) (subst_tt X P T).
Proof. intros. eapply E_typing_subst_te_gen; eauto. Qed.

(* ---------- inversion lemmas ---------- *)

Lemma E_sub_arrow_inv : forall E A1 A2 B1 B2,
  sub E (typ_arrow A1 A2) (typ_arrow B1 B2) -> sub E B1 A1 /\ sub E A2 B2.
Proof.
  intros. inversion H; subst; auto.
  match goal with H : rt_type (typ_arrow _ _) |- _ => inversion H end.
Qed.

Lemma E_sub_all_inv : forall E S1 S2 T1 T2,
  sub E (typ_all S1 T1) (typ_all S2 T2) ->
  sub E S1 S2 /\ sub E S2 S1 /\
  exists L, forall X, X \notin L -> sub (X ~ bind_sub S2 ++ E) (open_tt T1 X) (open_tt T2 X).
Proof.
  intros. inversion H; subst; auto.
  - split; auto. split; auto. exists L; auto.
  - match goal with H : rt_type (typ_all _ _) |- _ => inversion H end.
Qed.

Lemma E_typing_abs_inv_gen : forall E e0 T, typing E e0 T -> forall V e, e0 = exp_abs V e ->
  exists T1 L, sub E (typ_arrow V T1) T /\
    forall x, x \notin L -> typing (x ~ bind_typ V ++ E) (open_ee e x) T1.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros V0 e0 Heq; try discriminate Heq.
  - injection Heq as <- <-. exists T1, L. split; auto.
    pose proof (typing_abs L _ _ _ _ Hb) as Ht.
    apply sub_refl; eauto using E_typing_wf_env, E_typing_WF.
  - destruct (IH V0 e0 Heq) as [T1 [L [H1 H2]]]. exists T1, L. split; auto.
    eapply sub_trans; eauto.
Qed.

Lemma E_typing_abs_inv : forall E V e T, typing E (exp_abs V e) T ->
  exists T1 L, sub E (typ_arrow V T1) T /\
    forall x, x \notin L -> typing (x ~ bind_typ V ++ E) (open_ee e x) T1.
Proof. intros. eapply E_typing_abs_inv_gen; eauto. Qed.

Lemma E_typing_tabs_inv_gen : forall E e0 T, typing E e0 T -> forall V e, e0 = exp_tabs V e ->
  exists T1 L, sub E (typ_all V T1) T /\
    forall X, X \notin L -> typing (X ~ bind_sub V ++ E) (open_te e X) (open_tt T1 X).
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros V0 e0 Heq; try discriminate Heq.
  - injection Heq as <- <-. exists T1, L. split; auto.
    pose proof (typing_tabs L _ _ _ _ Hb) as Ht.
    apply sub_refl; eauto using E_typing_wf_env, E_typing_WF.
  - destruct (IH V0 e0 Heq) as [T1 [L [H1 H2]]]. exists T1, L. split; auto.
    eapply sub_trans; eauto.
Qed.

Lemma E_typing_tabs_inv : forall E V e T, typing E (exp_tabs V e) T ->
  exists T1 L, sub E (typ_all V T1) T /\
    forall X, X \notin L -> typing (X ~ bind_sub V ++ E) (open_te e X) (open_tt T1 X).
Proof. intros. eapply E_typing_tabs_inv_gen; eauto. Qed.

Lemma E_typing_fold_inv_gen : forall E e0 S, typing E e0 S -> forall T v, e0 = exp_fold T v ->
  exists A, sub E (typ_mu A) T /\ typing E v (open_tt A T) /\ sub E T S.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros T0 v0 Heq; try discriminate Heq.
  - injection Heq as <- <-. exists A. split; auto. split; auto.
    apply sub_refl; eauto using sub_wf_env.
    apply sub_WF in Hs. tauto.
  - destruct (IH T0 v0 Heq) as [A [H1 [H2 H3]]]. exists A. repeat split; auto.
    eapply sub_trans; eauto.
Qed.

Lemma E_typing_fold_inv : forall E T v S, typing E (exp_fold T v) S ->
  exists A, sub E (typ_mu A) T /\ typing E v (open_tt A T) /\ sub E T S.
Proof. intros. eapply E_typing_fold_inv_gen; eauto. Qed.

(* ---------- records ---------- *)

Lemma E_sub_rcd_aux : forall E S T i Ti,
  collectLabel T [<=] collectLabel S ->
  (forall i t1 t2, Tlookup i S = Some t1 -> Tlookup i T = Some t2 -> sub E t1 t2) ->
  Tlookup i T = Some Ti -> exists Si, Tlookup i S = Some Si /\ sub E Si Ti.
Proof.
  intros E S T i Ti Hc Hs Hl.
  assert (Hin : i `in` collectLabel T) by (apply collectLabel_Tlookup; eauto).
  apply Hc in Hin. apply collectLabel_Tlookup in Hin as [Si HSi].
  exists Si; split; [auto | eapply Hs; eauto].
Qed.

Lemma E_sub_rcd_lookup : forall E S T i Ti, sub E S T -> rt_type S ->
  Tlookup i T = Some Ti -> exists Si, Tlookup i S = Some Si /\ sub E Si Ti.
Proof.
  intros E S T i Ti Hs Hr Hl.
  inversion Hr; subst; inversion Hs; subst; try (simpl in Hl; discriminate Hl);
    eapply E_sub_rcd_aux; eauto.
Qed.

Lemma E_typing_rcd_lookup : forall E e T, typing E e T -> rt_expr e ->
  forall i vi Ti, tlookup i e = Some vi -> Tlookup i T = Some Ti -> typing E vi Ti.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros Hrt i0 vi Ti0 Hl1 Hl2; try (inversion Hrt; fail).
  - destruct (E_typing_rcd_shape H Hrt) as [-> | [Hr _]].
    + apply E_sub_top_inv in Hs. subst. simpl in Hl2. discriminate.
    + destruct (E_sub_rcd_lookup i0 Hs Hr Hl2) as [Si [HSi Hsub]].
      apply typing_sub with (S := Si); auto.
      eapply IH; eauto.
  - simpl in Hl1. discriminate.
  - simpl in Hl1, Hl2. destruct (i == i0).
    + injection Hl1 as <-. injection Hl2 as <-. auto.
    + eapply IH2; eauto.
Qed.

Lemma E_step_rcd : forall e e', step e e' -> E_rcd_ok e ->
  E_rcd_ok e' /\ collectLabele e' = collectLabele e.
Proof.
  induction 1; intros Hok; try (inversion Hok; fail).
  - inversion Hok; subst. split; simpl; auto using E_rcd_ok.
  - assert (Hok2 : E_rcd_ok e1) by (inversion Hok; assumption).
    destruct (IHstep Hok2) as [? Hc].
    split; simpl; auto using E_rcd_ok. rewrite Hc. auto.
Qed.

Lemma E_tlookup_rt : forall i e vi, tlookup i e = Some vi -> rt_expr e.
Proof. intros. destruct e; simpl in H; try discriminate; auto using rt_expr. Qed.

Lemma E_preservation_gen : forall G e T, typing G e T -> G = nil ->
  forall e', step e e' -> typing G e' T.
Proof.
  induction 1 as [G Hw | E x T Hw Hb | L E V e1 T1 Hb IH | T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E V e1 T1 Hb IH | T1 E e1 T T2 H1 IH1 Hs | G A T e Hs H IH | G A T e H IH Hs
    | S E e T H IH Hs | G e T i Ti H IH Hl | G Hw | G e1 e2 T1 T2 i H1 IH1 H2 IH2 Hr Hre Hn];
    intros -> e' Hstep.
  - inversion Hstep.
  - inversion Hb.
  - inversion Hstep.
  - inversion Hstep; subst.
    + (* beta *)
      destruct (E_typing_abs_inv H1) as [U1 [L0 [Hsub Hbody]]].
      destruct (E_sub_arrow_inv Hsub) as [Hs1 Hs2].
      pick fresh x for (L0 \u fv_ee e0).
      assert (Hfx : x \notin fv_ee e0) by auto.
      assert (Hex : expr e2) by (eapply E_typing_expr; eauto).
      rewrite (@E_subst_ee_intro e0 x e2 Hfx Hex).
      apply typing_sub with (S := U1); [|auto].
      apply (@E_typing_subst_ee E_nil x T E_nil (open_ee e0 x) e2 U1).
      * apply Hbody; auto.
      * eapply typing_sub; eauto.
    + eapply typing_app; [apply IH1; auto | auto].
    + eapply typing_app; [eauto | apply IH2; auto].
  - inversion Hstep.
  - inversion Hstep; subst.
    + eapply typing_tapp; [apply IH1; auto | auto].
    + (* tabs *)
      destruct (E_typing_tabs_inv H1) as [U1 [L0 [Hsub Hbody]]].
      destruct (E_sub_all_inv Hsub) as [HS1 [HS2 [L1 Hb2]]].
      pick fresh X for (L0 \u L1 \u fv_te e0 \u fv_tt U1 \u fv_tt T2).
      assert (HsV : sub nil T T0) by (eapply sub_trans; eauto).
      pose proof (@E_typing_subst_te E_nil X T0 E_nil (open_te e0 X) T (open_tt U1 X)
        (Hbody X ltac:(auto)) HsV) as HH.
      simpl in HH.
      rewrite <- (@E_subst_te_intro e0 X T ltac:(auto) H4) in HH.
      rewrite <- (@subst_tt_intro X U1 T ltac:(auto) H4) in HH.
      eapply typing_sub; [exact HH|].
      pose proof (@sub_subst E_nil X T T1 E_nil _ _ (Hb2 X ltac:(auto)) Hs) as HH2.
      simpl in HH2.
      rewrite <- (@subst_tt_intro X U1 T ltac:(auto) H4) in HH2.
      rewrite <- (@subst_tt_intro X T2 T ltac:(auto) H4) in HH2.
      auto.
  - inversion Hstep; subst.
    eapply typing_fold; [exact Hs | apply IH; auto].
  - inversion Hstep; subst.
    + (* fld *)
      destruct (E_typing_fold_inv H) as [A' [F1 [F2 F3]]].
      eapply typing_sub; [exact F2|].
      eapply sub_unfold_chain; eauto.
    + eapply typing_unfold; [apply IH; auto | auto].
  - eapply typing_sub; [apply IH; auto | auto].
  - inversion Hstep; subst.
    + match goal with Ht : tlookup _ _ = Some _ |- _ => assert (Hrt := @E_tlookup_rt _ _ _ Ht) end.
      eapply E_typing_rcd_lookup; eauto.
    + eapply typing_proj; [apply IH; auto | auto].
  - inversion Hstep.
  - inversion Hstep; subst.
    + eapply typing_rcd_cons; eauto.
    + pose proof (E_typing_rcd_ok H2 Hre) as Hok.
      destruct (E_step_rcd H6 Hok) as [Hok' Hc].
      eapply typing_rcd_cons; [eauto | apply IH2; auto | auto | apply E_ok_rt; auto | rewrite Hc; auto].
Qed.

Theorem preservation : forall e e' T,
    typing nil e T ->
    step e e' ->
    typing nil e' T.
Proof. intros. eapply E_preservation_gen; eauto. Qed.
