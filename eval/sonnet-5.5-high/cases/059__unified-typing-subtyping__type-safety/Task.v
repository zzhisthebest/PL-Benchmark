Set Implicit Arguments.

From TLC Require Import LibLN.

Require Import Full_ott Full_Infra.

Implicit Types x : var.

Unset Implicit Arguments.

(* ================================================================= *)
(* Definitions                                                        *)
(* ================================================================= *)

Fixpoint fv (t : trm) : vars :=
  match t with
  | trm_var_b _ => \{}
  | trm_var_f x => \{x}
  | trm_star => \{}
  | trm_top => \{}
  | trm_app a b => fv a \u fv b
  | trm_abs a b c => fv a \u fv b \u fv c
  | trm_prod a b c => fv a \u fv b \u fv c
  | trm_castup a b => fv a \u fv b
  | trm_castdn a => fv a
  | trm_anno a b => fv a \u fv b
  end.

Fixpoint tsubst (x : var) (u : trm) (t : trm) : trm :=
  match t with
  | trm_var_b n => trm_var_b n
  | trm_var_f y => If y = x then u else trm_var_f y
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_app a b => trm_app (tsubst x u a) (tsubst x u b)
  | trm_abs a b c => trm_abs (tsubst x u a) (tsubst x u b) (tsubst x u c)
  | trm_prod a b c => trm_prod (tsubst x u a) (tsubst x u b) (tsubst x u c)
  | trm_castup a b => trm_castup (tsubst x u a) (tsubst x u b)
  | trm_castdn a => trm_castdn (tsubst x u a)
  | trm_anno a b => trm_anno (tsubst x u a) (tsubst x u b)
  end.

Fixpoint size (t : trm) : nat :=
  match t with
  | trm_var_b _ => 1
  | trm_var_f _ => 1
  | trm_star => 1
  | trm_top => 1
  | trm_app a b => S (size a + size b)
  | trm_abs a b c => S (size a + size b + size c)
  | trm_prod a b c => S (size a + size b + size c)
  | trm_castup a b => S (size a + size b)
  | trm_castdn a => S (size a)
  | trm_anno a b => S (size a + size b)
  end.

Definition bsubst (x : var) (u : trm) (b : binding) : binding :=
  match b with bind_sub e A => bind_sub (tsubst x u e) (tsubst x u A) end.

(* ================================================================= *)
(* GROUP 1: locally nameless infrastructure                           *)
(* ================================================================= *)
(* BEGIN GROUP 1 *)

Lemma size_pos : forall t, 0 < size t.
Proof. induction t; simpl; auto with arith. Qed.

Lemma size_open_rec_var : forall t k x,
  size (open_trm_wrt_trm_rec k (trm_var_f x) t) = size t.
Proof.
  induction t; intros k x; simpl; auto;
  try (rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt; auto; fail).
  case_if; simpl; auto.
Qed.

Lemma size_open_var : forall t x, size (t ^ x) = size t.
Proof. intros. unfold open_trm_wrt_trm. apply size_open_rec_var. Qed.

Lemma open_rec_commute_inv : forall t i j u v, i <> j ->
  open_trm_wrt_trm_rec j v t = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v t) ->
  t = open_trm_wrt_trm_rec i u t.
Proof.
  induction t; intros i j u v Hne H; simpl in *; auto.
  - case_if as Hin.
    + subst. case_if as Hjn.
      * simpl in H. case_if. exact H.
    + reflexivity.
  - inversion H; clear H; f_equal; eauto.
  - inversion H; clear H; f_equal; eauto using (IHt3 (S i) (S j)).
  - inversion H; clear H; f_equal; eauto using (IHt3 (S i) (S j)).
  - inversion H; clear H; f_equal; eauto.
  - inversion H; clear H; f_equal; eauto.
  - inversion H; clear H; f_equal; eauto.
Qed.
Lemma open_rec_lc : forall t, lc_trm t ->
  forall k u, open_trm_wrt_trm_rec k u t = t.
Proof.
  intros t Hlc. induction Hlc; intros k u; simpl; auto.
  - rewrite IHHlc1, IHHlc2; auto.
  - rewrite IHHlc1, IHHlc2; auto. f_equal.
    destruct (var_fresh L) as [y Hy]. symmetry.
    apply (open_rec_commute_inv e2 (S k) 0 u (trm_var_f y)).
    + congruence.
    + symmetry. apply (H0 y Hy (S k) u).
  - rewrite IHHlc1, IHHlc2; auto. f_equal.
    destruct (var_fresh L) as [y Hy]. symmetry.
    apply (open_rec_commute_inv B (S k) 0 u (trm_var_f y)).
    + congruence.
    + symmetry. apply (H0 y Hy (S k) u).
  - rewrite IHHlc1, IHHlc2; auto.
  - rewrite IHHlc; auto.
  - rewrite IHHlc1, IHHlc2; auto.
Qed.

Lemma tsubst_fresh : forall t x u, x \notin fv t -> tsubst x u t = t.
Proof.
  induction t; intros x u Hn; simpl in *; auto;
  try (f_equal; auto 2; fail);
  try (rewrite ?notin_union in Hn; destruct_all; f_equal; auto; fail).
  - case_if; auto. exfalso. apply Hn. rewrite in_singleton. auto.
Qed.

Lemma tsubst_open_rec : forall t w u x k, lc_trm u ->
  tsubst x u (open_trm_wrt_trm_rec k w t)
  = open_trm_wrt_trm_rec k (tsubst x u w) (tsubst x u t).
Proof.
  induction t; intros w u x k Hu; simpl; auto;
  try (f_equal; auto; fail).
  - case_if; simpl; auto.
  - case_if; simpl.
    + rewrite open_rec_lc; auto.
    + simpl. auto.
Qed.

Lemma tsubst_open : forall t w u x, lc_trm u ->
  tsubst x u (t ^^ w) = (tsubst x u t) ^^ (tsubst x u w).
Proof. intros. unfold open_trm_wrt_trm. apply tsubst_open_rec; auto. Qed.

Lemma tsubst_open_var : forall t u x y, y <> x -> lc_trm u ->
  tsubst x u (t ^ y) = (tsubst x u t) ^ y.
Proof.
  intros. rewrite tsubst_open; auto. simpl. case_if. auto.
Qed.

Lemma tsubst_intro : forall t u x, x \notin fv t -> lc_trm u ->
  t ^^ u = tsubst x u (t ^ x).
Proof.
  intros. rewrite tsubst_open; auto. simpl. case_if.
  rewrite (tsubst_fresh t); auto.
Qed.

Lemma tsubst_lc : forall t u x, lc_trm t -> lc_trm u -> lc_trm (tsubst x u t).
Proof.
  intros t u x Ht Hu. induction Ht; simpl; try (constructor; auto; fail).
  - case_if; [exact Hu | constructor].
  - apply lc_trm_abs with (L := L \u \{x}); auto.
    intros y Hy. assert (Hyx : y <> x) by (intro; subst; apply Hy; rewrite in_union; right; rewrite in_singleton; auto).
    rewrite <- tsubst_open_var; auto.
  - apply lc_trm_prod with (L := L \u \{x}); auto.
    intros y Hy. assert (Hyx : y <> x) by (intro; subst; apply Hy; rewrite in_union; right; rewrite in_singleton; auto).
    rewrite <- tsubst_open_var; auto.
Qed.

Lemma lc_open_body : forall L t u,
  (forall x, x \notin L -> lc_trm (t ^ x)) -> lc_trm u -> lc_trm (t ^^ u).
Proof.
  intros L t u H Hu.
  destruct (var_fresh (L \u fv t)) as [x Hx].
  rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
  rewrite (tsubst_intro t u x Hx2 Hu).
  apply tsubst_lc; auto.
Qed.

Lemma reduct_subst : forall t t' u x, lc_trm u -> t --> t' ->
  tsubst x u t --> tsubst x u t'.
Proof.
  intros t t' u x Hu H. induction H; simpl.
  - rewrite tsubst_open; auto.
    pose proof (tsubst_lc _ _ x H1 Hu) as H5. simpl in H5.
    apply reduct_beta; auto; apply tsubst_lc; auto.
  - apply reduct_app; auto. apply tsubst_lc; auto.
  - apply reduct_castdn; auto.
  - apply reduct_castelim; apply tsubst_lc; auto.
Qed.

Lemma fv_open_rec_upper : forall t k u y,
  y \in fv (open_trm_wrt_trm_rec k u t) -> y \in fv t \/ y \in fv u.
Proof.
  induction t; intros k u y Hy; simpl in *; rewrite ?in_union in *.
  - case_if; simpl in Hy; [auto | rewrite in_empty in Hy; contradiction].
  - auto.
  - rewrite in_empty in Hy. contradiction.
  - rewrite in_empty in Hy. contradiction.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
Qed.

Lemma fv_open_rec_lower : forall t k u y,
  y \in fv t -> y \in fv (open_trm_wrt_trm_rec k u t).
Proof.
  induction t; intros k u y Hy; simpl in *; rewrite ?in_union in *.
  - rewrite in_empty in Hy. contradiction.
  - auto.
  - rewrite in_empty in Hy. contradiction.
  - rewrite in_empty in Hy. contradiction.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
Qed.

Lemma fv_open_upper : forall t u, fv (t ^^ u) \c fv t \u fv u.
Proof.
  intros t u y Hy. rewrite in_union. unfold open_trm_wrt_trm in Hy.
  apply fv_open_rec_upper in Hy. auto.
Qed.

Lemma fv_open_lower : forall t u, fv t \c fv (t ^^ u).
Proof.
  intros t u y Hy. unfold open_trm_wrt_trm. apply fv_open_rec_lower. auto.
Qed.

Lemma reduct_shape : forall t t', t --> t' ->
  (exists a b, t = trm_app a b) \/ (exists a, t = trm_castdn a).
Proof.
  intros t t' H. destruct H; [left|left|right|right]; eauto.
Qed.

(* END GROUP 1 *)

(* ================================================================= *)
(* The auxiliary judgment: sub with an extra (redundant) premise in   *)
(* the application rule saying that the resulting type is a type.     *)
(* ================================================================= *)

Inductive sb : env -> trm -> trm -> trm -> Prop :=
 | sb_ax : forall (G:env),
     wfb G ->
     sb G trm_star trm_star trm_star
 | sb_var_refl : forall (G:env) (x5:var) (A e:trm),
     wfb G ->
     binds x5 (bind_sub e A) G ->
     sb G (trm_var_f x5) (trm_var_f x5) A
 | sb_var_trans : forall (G:env) (x5:var) (e2 A e1:trm),
     binds x5 (bind_sub e1 A) G ->
     sb G e1 e2 A ->
     sb G (trm_var_f x5) e2 A
 | sb_top : forall (G:env) (e A:trm),
     sb G e e A ->
     sb G e trm_top A
 | sb_top_refl : forall (G:env) (A:trm),
     sb G A A trm_star ->
     sb G trm_top trm_top A
 | sb_abs : forall (L:vars) (G:env) (e1 A e2 e2' B:trm),
     sb G e1 e1 A ->
     sb G A A trm_star ->
     (forall x5, x5 \notin L -> sb (G & x5 ~ (bind_sub e1 A)) (e2 ^ x5) (e2' ^ x5) (B ^ x5)) ->
     (forall x5, x5 \notin L -> sb (G & x5 ~ (bind_sub e1 A)) (B ^ x5) (B ^ x5) trm_star) ->
     sb G (trm_abs e1 A e2) (trm_abs e1 A e2') (trm_prod e1 A B)
 | sb_app : forall (G:env) (e1 A e2 C e3 B:trm),
     sb G e1 e2 (trm_prod e3 B C) ->
     sb G A e3 B ->
     sb G (C ^^ A) (C ^^ A) trm_star ->
     sb G (trm_app e1 A) (trm_app e2 A) (C ^^ A)
 | sb_prod : forall (L:vars) (G:env) (e A B e' A' B':trm),
     sb G A' A trm_star ->
     sb G e' e A ->
     sb G A A trm_star ->
     (forall x5, x5 \notin L -> sb (G & x5 ~ (bind_sub e A)) (B ^ x5) (B ^ x5) trm_star) ->
     (forall x5, x5 \notin L -> sb (G & x5 ~ (bind_sub e' A')) (B ^ x5) (B' ^ x5) trm_star) ->
     sb G e e A ->
     sb G e' e' A' ->
     sb G (trm_prod e A B) (trm_prod e' A' B') trm_star
 | sb_castup : forall (G:env) (B e1 e2 A:trm),
     sb G B B trm_star ->
     sb G e1 e2 A ->
     reduct B A ->
     sb G (trm_castup B e1) (trm_castup B e2) B
 | sb_castdn : forall (G:env) (e1 e2 B A:trm),
     sb G B B trm_star ->
     sb G e1 e2 A ->
     reduct A B ->
     sb G (trm_castdn e1) (trm_castdn e2) B
 | sb_sub : forall (G:env) (e1 e2 B A:trm),
     sb G e1 e2 A ->
     sb G A B trm_star ->
     sb G e1 e2 B
with wfb : env -> Prop :=
 | wfb_nil : wfb empty
 | wfb_cons : forall (G:env) (x5:var) (e A:trm),
     sb G e e A ->
     sb G A A trm_star ->
     x5 # G ->
     wfb (G & x5 ~ (bind_sub e A)).

Scheme sb_mind := Induction for sb Sort Prop
  with wfb_mind := Induction for wfb Sort Prop.
Combined Scheme sb_wfb_mind from sb_mind, wfb_mind.

(* ================================================================= *)
(* GROUP 2: basic properties                                          *)
(* ================================================================= *)
(* BEGIN GROUP 2 *)


Lemma sb_wfb : forall G a b A, sb G a b A -> wfb G.
Proof.
  intros G a b A H. induction H; auto.
Qed.

Lemma sb_refl_l : forall G a b A, sb G a b A -> sb G a a A.
Proof.
  intros G a b A H. induction H.
  - apply sb_ax; auto.
  - eapply sb_var_refl; eauto.
  - eapply sb_var_refl; eauto using sb_wfb.
  - auto.
  - apply sb_top_refl; auto.
  - eapply sb_abs; eauto.
  - eapply sb_app; eauto.
  - eapply sb_prod; eauto.
  - eapply sb_castup; eauto.
  - eapply sb_castdn; eauto.
  - eapply sb_sub; eauto.
Qed.

Lemma wfb_ok : forall G, wfb G -> ok G.
Proof.
  intros G H.
  refine (proj2 (sb_wfb_mind (fun G a b A (_ : sb G a b A) => ok G) (fun G (_ : wfb G) => ok G) _ _ _ _ _ _ _ _ _ _ _ _ _) G H).
  all: intros; eauto.
Qed.

Lemma g2_wfb_push_inv : forall G x b, wfb (G & x ~ b) ->
  exists e A, b = bind_sub e A /\ sb G e e A /\ sb G A A trm_star /\ x # G.
Proof.
  intros G x b H.
  inversion H.
  - exfalso. symmetry in H1. eapply empty_push_inv; eauto.
  - match goal with Hq : _ & _ ~ _ = _ & _ ~ _ |- _ => apply eq_push_inv in Hq; destruct Hq as (? & ? & ?) end.
    subst. eauto 10.
Qed.

Lemma wfb_concat_left : forall G H, wfb (G & H) -> wfb G.
Proof.
  intros G H. induction H using env_ind; intros Hw.
  - rewrite concat_empty_r in Hw. auto.
  - rewrite concat_assoc in Hw. apply g2_wfb_push_inv in Hw.
    destruct Hw as (e & A & _ & h1 & h2 & h3).
    apply IHenv. eapply sb_wfb; eauto.
Qed.

Lemma g2_sb_weaken_aux : forall G0 a b A, sb G0 a b A ->
  forall E F G, G0 = E & G -> wfb (E & F & G) -> sb (E & F & G) a b A.
Proof.
  intros G0 a b A H. induction H; intros E F G0' Heq Hw; subst.
  - apply sb_ax; auto.
  - eapply sb_var_refl; [auto | eapply binds_weaken; eauto using wfb_ok].
  - eapply sb_var_trans; [eapply binds_weaken; eauto using wfb_ok | eauto].
  - apply sb_top; eauto.
  - apply sb_top_refl; eauto.
  - assert (h1 := IHsb1 E F G0' eq_refl Hw).
    assert (h2 := IHsb2 E F G0' eq_refl Hw).
    apply (sb_abs (L \u dom (E & F & G0'))); auto.
    + intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
      assert (Hw' : wfb (E & F & G0' & x ~ bind_sub e1 A)).
      { apply wfb_cons; auto. }
      assert (Hw'' : wfb (E & F & (G0' & x ~ bind_sub e1 A))).
      { rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e1 A)); auto. }
      pose proof (H2 x Hx1 E F (G0' & x ~ bind_sub e1 A) (eq_sym (concat_assoc E G0' (x ~ bind_sub e1 A))) Hw'') as R.
      rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e1 A)) in R. auto.
    + intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
      assert (Hw' : wfb (E & F & G0' & x ~ bind_sub e1 A)).
      { apply wfb_cons; auto. }
      assert (Hw'' : wfb (E & F & (G0' & x ~ bind_sub e1 A))).
      { rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e1 A)); auto. }
      pose proof (H4 x Hx1 E F (G0' & x ~ bind_sub e1 A) (eq_sym (concat_assoc E G0' (x ~ bind_sub e1 A))) Hw'') as R.
      rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e1 A)) in R. auto.
  - eapply sb_app; eauto.
  - assert (h1 := IHsb1 E F G0' eq_refl Hw).
    assert (h2 := IHsb2 E F G0' eq_refl Hw).
    assert (h3 := IHsb3 E F G0' eq_refl Hw).
    assert (h6 := IHsb4 E F G0' eq_refl Hw).
    assert (h7 := IHsb5 E F G0' eq_refl Hw).
    pose proof (sb_refl_l _ _ _ _ h1) as h1'.
    apply (sb_prod (L \u dom (E & F & G0'))); auto.
    + intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
      assert (Hw' : wfb (E & F & G0' & x ~ bind_sub e A)).
      { apply wfb_cons; auto. }
      assert (Hw'' : wfb (E & F & (G0' & x ~ bind_sub e A))).
      { rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e A)); auto. }
      pose proof (H3 x Hx1 E F (G0' & x ~ bind_sub e A) (eq_sym (concat_assoc E G0' (x ~ bind_sub e A))) Hw'') as R.
      rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e A)) in R. auto.
    + intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
      assert (Hw' : wfb (E & F & G0' & x ~ bind_sub e' A')).
      { apply wfb_cons; auto. }
      assert (Hw'' : wfb (E & F & (G0' & x ~ bind_sub e' A'))).
      { rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e' A')); auto. }
      pose proof (H5 x Hx1 E F (G0' & x ~ bind_sub e' A') (eq_sym (concat_assoc E G0' (x ~ bind_sub e' A'))) Hw'') as R.
      rewrite (concat_assoc (E & F) G0' (x ~ bind_sub e' A')) in R. auto.
  - eapply sb_castup; eauto.
  - eapply sb_castdn; eauto.
  - eapply sb_sub; eauto.
Qed.

Lemma sb_weaken : forall E F G a b A,
  sb (E & G) a b A -> wfb (E & F & G) -> sb (E & F & G) a b A.
Proof.
  intros. eapply g2_sb_weaken_aux; eauto.
Qed.

Lemma g2_sb_weaken1 : forall G y b a c A,
  sb G a c A -> wfb (G & y ~ b) -> sb (G & y ~ b) a c A.
Proof.
  intros G y b a c A H1 H2.
  pose proof (sb_weaken G (y ~ b) empty a c A) as H.
  rewrite concat_empty_r in H. rewrite concat_empty_r in H. auto.
Qed.

Lemma wfb_binds : forall G x e A,
  wfb G -> binds x (bind_sub e A) G -> sb G e e A /\ sb G A A trm_star.
Proof.
  intros G x0 e A. revert x0 e A. induction G using env_ind; intros x0 e A Hw Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - pose proof Hw as Hw0.
    apply g2_wfb_push_inv in Hw. destruct Hw as (e0 & A0 & Eq & h1 & h2 & h3).
    subst. apply binds_push_inv in Hb.
    destruct Hb as [[? Eq] | [? Hb]].
    + inversion Eq; subst. split; apply g2_sb_weaken1; auto.
    + destruct (IHG x0 e A (sb_wfb _ _ _ _ h1) Hb) as [k1 k2].
      split; apply g2_sb_weaken1; auto.
Qed.

Lemma sb_reg : forall G a b A, sb G a b A -> sb G b b A /\ sb G A A trm_star.
Proof.
  intros G a b A H. induction H.
  - split; apply sb_ax; auto.
  - split.
    + eapply sb_var_refl; eauto.
    + eapply wfb_binds; eauto.
  - auto.
  - destruct IHsb as [h1 h2]. split.
    + apply sb_top_refl; auto.
    + auto.
  - split; auto. apply sb_top_refl; auto.
  - split.
    + apply (sb_abs L); auto.
      * intros x Hx. apply (proj1 (H2 x Hx)).
    + apply (sb_prod L); auto.
  - destruct IHsb1 as [h1 h2]. split; auto.
    eapply sb_app; eauto.
  - split.
    + pose proof (sb_refl_l _ _ _ _ H) as ha.
      apply (sb_prod L); auto.
      * intros x Hx. apply (proj1 (H5 x Hx)).
      * intros x Hx. apply (proj1 (H5 x Hx)).
    + apply sb_ax. eapply sb_wfb; eauto.
  - destruct IHsb2 as [h1 h2]. split; auto.
    eapply sb_castup; eauto.
  - destruct IHsb2 as [h1 h2]. split; auto.
    eapply sb_castdn; eauto.
  - destruct IHsb1 as [h1 h2]. destruct IHsb2 as [h3 h4]. split; auto.
    eapply sb_sub; eauto.
Qed.

Lemma g2_binds_in_dom : forall (G : env) x v, binds x v G -> x \in dom G.
Proof.
  intros G x v H. tests Hd: (x \in dom G); auto.
  exfalso. eapply binds_fresh_inv; eauto.
Qed.

Definition G2FvEnv (G : env) : Prop :=
  forall x e A, binds x (bind_sub e A) G -> fv e \u fv A \c dom G.

Lemma g2_fv_un : forall (S T C : vars), S \c C -> T \c C -> S \u T \c C.
Proof.
  intros S T C H1 H2 y Hy. rewrite in_union in Hy. destruct Hy; auto.
Qed.

Lemma g2_fv_rm : forall (S T : vars) x, S \c \{x} \u T -> x \notin S -> S \c T.
Proof.
  intros S T x H Hx y Hy. pose proof (H y Hy) as H1. rewrite in_union in H1.
  destruct H1 as [H1|H1].
  - rewrite in_singleton in H1. subst. contradiction.
  - auto.
Qed.

Ltac g2fs :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy; simpl fv in *; rewrite ?in_union in Hy;
  repeat match goal with Hy : _ \/ _ |- _ => destruct Hy as [Hy|Hy] end;
  first [ solve [ rewrite ?in_empty in Hy; contradiction ]
        | solve [ match goal with H : _ \c _ |- _ => apply (H y); rewrite ?in_union; tauto end ]
        | solve [ rewrite ?in_singleton in Hy; subst; auto ] ].

Lemma g2_FvEnv_push : forall G x e A, G2FvEnv G -> fv e \u fv A \c dom G -> G2FvEnv (G & x ~ bind_sub e A).
Proof.
  intros G x e A H1 H2 y e0 A0 Hb.
  apply binds_push_inv in Hb. destruct Hb as [[? Eq]|[? Hb]].
  - inversion Eq; subst. rewrite dom_push. intros z Hz. rewrite in_union. right. auto.
  - pose proof (H1 _ _ _ Hb) as H3. rewrite dom_push. intros z Hz. rewrite in_union. right. auto.
Qed.

Lemma g2_sb_fv :
  (forall G a b A, sb G a b A -> G2FvEnv G /\ fv a \u fv b \u fv A \c dom G) /\
  (forall G, wfb G -> G2FvEnv G).
Proof.
  refine (sb_wfb_mind (fun G a b A (_ : sb G a b A) => G2FvEnv G /\ fv a \u fv b \u fv A \c dom G)
    (fun G (_ : wfb G) => G2FvEnv G) _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros G w IH. split; auto. simpl. g2fs.
  - intros G x A e w IH b. split; auto.
    pose proof (IH _ _ _ b). pose proof (g2_binds_in_dom _ _ _ b). g2fs.
  - intros G x e2 A e1 b s IH. destruct IH as [I1 I2]. split; auto.
    pose proof (g2_binds_in_dom _ _ _ b). g2fs.
  - intros G e A s IH. destruct IH as [I1 I2]. split; auto. g2fs.
  - intros G A s IH. destruct IH as [I1 I2]. split; auto. g2fs.
  - intros L G e1 A e2 e2' B s1 I1 s2 I2 s3 I3 s4 I4.
    destruct I1 as [I1 J1]. destruct I2 as [_ J2]. split; auto.
    destruct (var_fresh (L \u dom G \u fv e2 \u fv e2' \u fv B)) as [x Hx].
    rewrite ?notin_union in Hx. destruct Hx as (Hx1 & Hx2 & Hx3 & Hx4 & Hx5).
    destruct (I3 x Hx1) as [_ K]. rewrite dom_push in K.
    pose proof (fv_open_lower e2 (trm_var_f x)) as F1.
    pose proof (fv_open_lower e2' (trm_var_f x)) as F2.
    pose proof (fv_open_lower B (trm_var_f x)) as F3.
    assert (R1 : fv e2 \c dom G).
    { apply (g2_fv_rm _ _ x); auto. intros y Hy. apply K; rewrite ?in_union. left. apply F1; auto. }
    assert (R2 : fv e2' \c dom G).
    { apply (g2_fv_rm _ _ x); auto. intros y Hy. apply K; rewrite ?in_union. right. left. apply F2; auto. }
    assert (R3 : fv B \c dom G).
    { apply (g2_fv_rm _ _ x); auto. intros y Hy. apply K; rewrite ?in_union. right. right. apply F3; auto. }
    g2fs.
  - intros G e1 A e2 C e3 B s1 I1 s2 I2 s3 I3.
    destruct I1 as [I1 J1]. destruct I2 as [_ J2]. destruct I3 as [_ J3]. split; auto.
    pose proof (fv_open_upper C A) as F1. g2fs.
  - intros L G e A B e' A' B' s1 I1 s2 I2 s3 I3 s4 I4 s5 I5 s6 I6 s7 I7.
    destruct I1 as [I1 J1]. destruct I2 as [_ J2]. destruct I3 as [_ J3].
    destruct I6 as [_ J6]. destruct I7 as [_ J7]. split; auto.
    destruct (var_fresh (L \u dom G \u fv B \u fv B')) as [x Hx].
    rewrite ?notin_union in Hx. destruct Hx as (Hx1 & Hx2 & Hx3 & Hx4).
    destruct (I4 x Hx1) as [_ K4]. destruct (I5 x Hx1) as [_ K5].
    rewrite dom_push in K4, K5.
    pose proof (fv_open_lower B (trm_var_f x)) as F1.
    pose proof (fv_open_lower B' (trm_var_f x)) as F3.
    assert (R1 : fv B \c dom G).
    { apply (g2_fv_rm _ _ x); auto. intros y Hy. apply K4; rewrite ?in_union. left. apply F1; auto. }
    assert (R3 : fv B' \c dom G).
    { apply (g2_fv_rm _ _ x); auto. intros y Hy. apply K5; rewrite ?in_union. right. left. apply F3; auto. }
    g2fs.
  - intros G B e1 e2 A s1 I1 s2 I2 r.
    destruct I1 as [I1 J1]. destruct I2 as [_ J2]. split; auto. g2fs.
  - intros G e1 e2 B A s1 I1 s2 I2 r.
    destruct I1 as [I1 J1]. destruct I2 as [_ J2]. split; auto. g2fs.
  - intros G e1 e2 B A s1 I1 s2 I2.
    destruct I1 as [I1 J1]. destruct I2 as [_ J2]. split; auto. g2fs.
  - intros y e A Hb. exfalso. eapply binds_empty_inv; eauto.
  - intros G x e A s1 I1 s2 I2 n. destruct I1 as [I1 J1]. destruct I2 as [_ J2].
    apply g2_FvEnv_push; auto. g2fs.
Qed.

Lemma wfb_fv : forall G x e A,
  wfb G -> binds x (bind_sub e A) G -> fv e \u fv A \c dom G.
Proof.
  intros G x e A H Hb. exact (proj2 g2_sb_fv G H x e A Hb).
Qed.

Lemma sb_lc : forall G a b A, sb G a b A -> lc_trm a /\ lc_trm b.
Proof.
  intros G a b A H. induction H.
  - split; constructor.
  - split; constructor.
  - split; [constructor | tauto].
  - split; [tauto | constructor].
  - split; constructor.
  - split.
    + apply (lc_trm_abs L); [tauto | tauto |].
      intros x Hx. apply (proj1 (H2 x Hx)).
    + apply (lc_trm_abs L); [tauto | tauto |].
      intros x Hx. apply (proj2 (H2 x Hx)).
  - split; apply lc_trm_app; tauto.
  - split.
    + apply (lc_trm_prod L); [tauto | tauto |].
      intros x Hx. apply (proj1 (H3 x Hx)).
    + apply (lc_trm_prod L); [tauto | tauto |].
      intros x Hx. apply (proj2 (H5 x Hx)).
  - split; apply lc_trm_castup; tauto.
  - split; apply lc_trm_castdn; tauto.
  - auto.
Qed.

Lemma sb_to_sub :
  (forall G a b A, sb G a b A -> sub G a b A) /\ (forall G, wfb G -> wf G).
Proof.
  refine (sb_wfb_mind (fun G a b A (_ : sb G a b A) => sub G a b A)
    (fun G (_ : wfb G) => wf G) _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros; constructor; auto.
  - intros; econstructor; eauto.
  - intros; econstructor; eauto.
  - intros; apply sub_top; auto.
  - intros; apply sub_top_refl; auto.
  - intros; eapply sub_abs; eauto.
  - intros; eapply sub_app; eauto.
  - intros; eapply sub_prod; eauto.
  - intros; eapply sub_castup; eauto.
  - intros; eapply sub_castdn; eauto.
  - intros; eapply sub_sub; eauto.
  - constructor.
  - intros; constructor; auto.
Qed.

(* END GROUP 2 *)

(* ================================================================= *)
(* GROUP 3: shape/inversion lemmas and index lowering                 *)
(* ================================================================= *)
(* BEGIN GROUP 3 *)
From Stdlib Require Import Lia.

Lemma sb_top_inv : forall G b T, sb G trm_top b T -> b = trm_top.
Proof.
  intros G b T H. remember trm_top as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E; try reflexivity.
  apply IHsb1. exact E.
Qed.

Lemma sb_star_inv : forall G b T, sb G trm_star b T -> b = trm_star \/ b = trm_top.
Proof.
  intros G b T H. remember trm_star as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - auto.
  - auto.
  - apply IHsb1. exact E.
Qed.

Lemma sb_var_inv : forall G x b T,
  sb G (trm_var_f x) b T ->
  b = trm_top \/ b = trm_var_f x \/
  exists e1 A, binds x (bind_sub e1 A) G /\ sb G e1 b A.
Proof.
  intros G x b T H. remember (trm_var_f x) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - inversion E; subst. right; left; reflexivity.
  - inversion E; subst. right; right. eauto.
  - left; reflexivity.
  - apply IHsb1. exact E.
Qed.

Lemma sb_abs_inv : forall G e1 A e2 b T,
  sb G (trm_abs e1 A e2) b T ->
  b = trm_top \/
  exists e2' L B, b = trm_abs e1 A e2' /\
    sb G e1 e1 A /\ sb G A A trm_star /\
    (forall x, x \notin L -> sb (G & x ~ bind_sub e1 A) (e2 ^ x) (e2' ^ x) (B ^ x)) /\
    (forall x, x \notin L -> sb (G & x ~ bind_sub e1 A) (B ^ x) (B ^ x) trm_star).
Proof.
  intros G e1 A e2 b T H. remember (trm_abs e1 A e2) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - left; reflexivity.
  - inversion E; subst. right. exists e2', L, B. repeat split; auto.
  - apply IHsb1. exact E.
Qed.

Lemma sb_app_inv : forall G e1 a b T,
  sb G (trm_app e1 a) b T ->
  b = trm_top \/
  exists e2 e3 B C, b = trm_app e2 a /\
    sb G e1 e2 (trm_prod e3 B C) /\ sb G a e3 B /\
    sb G (C ^^ a) (C ^^ a) trm_star.
Proof.
  intros G e1 a b T H. remember (trm_app e1 a) as a0 eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - left; reflexivity.
  - inversion E; subst. right. exists e2, e3, B, C. repeat split; auto.
  - apply IHsb1. exact E.
Qed.

Lemma sb_prod_inv : forall G e A B b T,
  sb G (trm_prod e A B) b T ->
  b = trm_top \/
  exists e' A' B' L, b = trm_prod e' A' B' /\
    sb G A' A trm_star /\ sb G e' e A /\ sb G A A trm_star /\
    (forall x, x \notin L -> sb (G & x ~ bind_sub e A) (B ^ x) (B ^ x) trm_star) /\
    (forall x, x \notin L -> sb (G & x ~ bind_sub e' A') (B ^ x) (B' ^ x) trm_star) /\
    sb G e e A /\ sb G e' e' A'.
Proof.
  intros G e A B b T H. remember (trm_prod e A B) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - left; reflexivity.
  - inversion E; subst. right. exists e', A', B', L. repeat split; auto.
  - apply IHsb1. exact E.
Qed.

Lemma sb_castup_inv : forall G B e1 b T,
  sb G (trm_castup B e1) b T ->
  b = trm_top \/
  exists e2 A0, b = trm_castup B e2 /\
    sb G B B trm_star /\ sb G e1 e2 A0 /\ reduct B A0.
Proof.
  intros G B e1 b T H. remember (trm_castup B e1) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - left; reflexivity.
  - inversion E; subst. right. exists e2, A. repeat split; auto.
  - apply IHsb1. exact E.
Qed.

Lemma sb_castdn_inv : forall G e1 b T,
  sb G (trm_castdn e1) b T ->
  b = trm_top \/
  exists e2 A0 B0, b = trm_castdn e2 /\
    sb G B0 B0 trm_star /\ sb G e1 e2 A0 /\ reduct A0 B0.
Proof.
  intros G e1 b T H. remember (trm_castdn e1) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - left; reflexivity.
  - inversion E; subst. right. exists e2, A, B. repeat split; auto.
  - apply IHsb1. exact E.
Qed.

(* Lowering the type index: if a is typed at A, then any ordering a <= b
   can be read at index A. *)
Lemma sb_lower_aux : forall n G a b T A, size a <= n ->
  sb G a b T -> sb G a a A -> sb G a b A.
Proof.
  induction n; intros G a b T A Hs d H.
  - pose proof (size_pos a). lia.
  - assert (Hgen : forall G a1 a2 A, sb G a1 a2 A -> a1 = a -> a2 = a ->
      forall b T, sb G a b T -> sb G a b A).
    { clear G b T A d H.
      intros G a1 a2 A H. induction H; intros E1 E2 b0 T0 d.
      - (* ax *)
        subst. destruct (sb_star_inv _ _ _ d) as [-> | ->].
        + apply sb_ax; auto.
        + apply sb_top. apply sb_ax; auto.
      - (* var_refl *)
        subst. destruct (sb_var_inv _ _ _ _ d) as [-> | [-> | [e1 [A1 [Hb Hs1]]]]].
        + apply sb_top. eapply sb_var_refl; eauto.
        + eapply sb_var_refl; eauto.
        + assert (Heq := binds_functional Hb H0). inversion Heq; subst.
          eapply sb_var_trans; eauto.
      - (* var_trans *)
        subst. destruct (sb_var_inv _ _ _ _ d) as [-> | [-> | [e3 [A1 [Hb Hs1]]]]].
        + apply sb_top. eapply sb_var_trans; eauto.
        + eapply sb_var_trans; eauto.
        + assert (Heq := binds_functional Hb H). inversion Heq; subst.
          eapply sb_var_trans; eauto.
      - (* top *)
        subst. rewrite (sb_top_inv _ _ _ d). apply sb_top. assumption.
      - (* top_refl *)
        subst. rewrite (sb_top_inv _ _ _ d). apply sb_top_refl; auto.
      - (* abs *)
        subst. inversion E2; subst.
        destruct (sb_abs_inv _ _ _ _ _ _ d) as [-> | [e2'' [L' [B' [-> [_ [_ [Hb1 _]]]]]]]].
        + apply sb_top. apply sb_abs with (L := L); auto.
        + apply sb_abs with (L := L \u L'); auto.
          intros x Hx.
          assert (Hx1 : x \notin L) by auto.
          assert (Hx2 : x \notin L') by auto.
          eapply IHn; [ | apply (Hb1 x Hx2) | apply (H1 x Hx1) ].
          simpl in Hs. rewrite size_open_var. lia.
      - (* app *)
        subst. inversion E2; subst.
        destruct (sb_app_inv _ _ _ _ _ d) as [-> | [e2'' [e3'' [B'' [C'' [-> [Hd1 [Hd2 Hd3]]]]]]]].
        + apply sb_top. eapply sb_app; eauto.
        + eapply sb_app with (C := C) (e3 := e3) (B := B); [ | exact H0 | exact H1 ].
          eapply IHn; [ | apply Hd1 | apply H ].
          simpl in Hs. lia.
      - (* prod *)
        subst. inversion E2; subst.
        destruct (sb_prod_inv _ _ _ _ _ _ d) as [-> | [e'' [A'' [B'' [L' [-> Hd]]]]]].
        + apply sb_top. eapply sb_prod; eauto.
        + destruct Hd as [Hd1 [Hd2 [Hd3 [Hd4 [Hd5 [Hd6 Hd7]]]]]].
          eapply sb_prod; eauto.
      - (* castup *)
        subst. inversion E2; subst.
        destruct (sb_castup_inv _ _ _ _ _ d) as [-> | [e2'' [A'' [-> [Hd1 [Hd2 Hd3]]]]]].
        + apply sb_top. eapply sb_castup; eauto.
        + eapply sb_castup; eauto.
      - (* castdn *)
        subst. inversion E2; subst.
        destruct (sb_castdn_inv _ _ _ _ d) as [-> | [e2'' [A'' [B'' [-> [Hd1 [Hd2 Hd3]]]]]]].
        + apply sb_top. eapply sb_castdn; eauto.
        + eapply sb_castdn with (A := A) (B := B); [ exact H | | exact H1 ].
          eapply IHn; [ | apply Hd2 | apply H0 ].
          simpl in Hs. lia.
      - (* sub *)
        subst. eapply sb_sub; [ | apply H0 ]. eapply IHsb1; eauto.
    }
    eapply Hgen; eauto.
Qed.

Lemma sb_lower : forall G a b T A, sb G a b T -> sb G a a A -> sb G a b A.
Proof.
  intros. eapply sb_lower_aux; eauto.
Qed.

(* Type shape lemmas (for progress). *)
Lemma sb_star_type_aux : forall G b T, sb G trm_star b T ->
  T = trm_star \/ T = trm_top.
Proof.
  intros G b T H. remember trm_star as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - auto.
  - apply IHsb. exact E.
  - destruct (IHsb1 E) as [-> | ->].
    + apply sb_star_inv in H0. exact H0.
    + right. apply sb_top_inv in H0. exact H0.
Qed.

Lemma sb_star_type : forall G T, sb G trm_star trm_star T ->
  T = trm_star \/ T = trm_top.
Proof.
  intros. eapply sb_star_type_aux; eauto.
Qed.

Lemma sb_prod_type_aux : forall G e A B b T,
  sb G (trm_prod e A B) b T -> T = trm_star \/ T = trm_top.
Proof.
  intros G e A B b T H. remember (trm_prod e A B) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - apply IHsb. exact E.
  - auto.
  - destruct (IHsb1 E) as [-> | ->].
    + apply sb_star_inv in H0. exact H0.
    + right. apply sb_top_inv in H0. exact H0.
Qed.

Lemma sb_prod_type : forall G e A B T,
  sb G (trm_prod e A B) (trm_prod e A B) T -> T = trm_star \/ T = trm_top.
Proof.
  intros. eapply sb_prod_type_aux; eauto.
Qed.

Lemma sb_abs_type_aux : forall G e1 A e2 b T,
  sb G (trm_abs e1 A e2) b T ->
  T = trm_top \/ exists a b c, T = trm_prod a b c.
Proof.
  intros G e1 A e2 b T H. remember (trm_abs e1 A e2) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - apply IHsb. exact E.
  - right. inversion E; subst. eauto.
  - destruct (IHsb1 E) as [-> | [a1 [b1 [c1 ->]]]].
    + left. apply sb_top_inv in H0. exact H0.
    + destruct (sb_prod_inv _ _ _ _ _ _ H0) as [-> | [e' [A' [B' [L' [-> _]]]]]]; eauto.
Qed.

Lemma sb_abs_type : forall G e1 A e2 T,
  sb G (trm_abs e1 A e2) (trm_abs e1 A e2) T ->
  T = trm_top \/ exists a b c, T = trm_prod a b c.
Proof.
  intros. eapply sb_abs_type_aux; eauto.
Qed.

Lemma sb_castup_type_aux : forall G B e b T,
  sb G (trm_castup B e) b T ->
  T = trm_top \/ (exists a b, T = trm_app a b) \/ (exists a, T = trm_castdn a).
Proof.
  intros G B e b T H. remember (trm_castup B e) as a eqn:E in H.
  revert E; induction H; intro E; try discriminate E.
  - apply IHsb. exact E.
  - inversion E; subst.
    destruct (reduct_shape _ _ H1) as [[a1 [b1 ->]] | [a1 ->]]; eauto.
  - destruct (IHsb1 E) as [-> | [[a1 [b1 ->]] | [a1 ->]]].
    + left. apply sb_top_inv in H0. exact H0.
    + destruct (sb_app_inv _ _ _ _ _ H0) as [-> | [e2x [e3x [B1 [C1 [-> _]]]]]]; eauto.
    + destruct (sb_castdn_inv _ _ _ _ H0) as [-> | [e2x [A1 [B1 [-> _]]]]]; eauto.
Qed.

Lemma sb_castup_type : forall G B e T,
  sb G (trm_castup B e) (trm_castup B e) T ->
  T = trm_top \/ (exists a b, T = trm_app a b) \/ (exists a, T = trm_castdn a).
Proof.
  intros. eapply sb_castup_type_aux; eauto.
Qed.
(* END GROUP 3 *)

(* ================================================================= *)
(* GROUP 4: narrowing and transitivity                                *)
(* ================================================================= *)
(* BEGIN GROUP 4 *)
From Stdlib Require Import Lia.

Definition TransLe (n : nat) : Prop :=
  forall G a m b A, size m <= n -> sb G a m A -> sb G m b A -> sb G a b A.

Lemma weak_end : forall G F a b A, sb G a b A -> wfb (G & F) -> sb (G & F) a b A.
Proof.
  intros G F a b A H W.
  assert (H1 : sb (G & empty) a b A) by (rewrite concat_empty_r; exact H).
  assert (W1 : wfb (G & F & empty)) by (rewrite concat_empty_r; exact W).
  pose proof (sb_weaken G F empty a b A H1 W1) as H2.
  rewrite concat_empty_r in H2. exact H2.
Qed.

Lemma narrow_w : forall G x b G' a1 a2 A,
  sb G a1 a2 A -> wfb (G & x ~ b & G') -> sb (G & x ~ b & G') a1 a2 A.
Proof.
  intros G x b G' a1 a2 A H W.
  rewrite <- concat_assoc in W |- *.
  apply weak_end; auto.
Qed.

Arguments narrow_w {G x b G' a1 a2 A} _ _.

Lemma binds_keep : forall (y:var) (v:binding) (G:env) (x:var) (b b':binding) (G':env),
  binds y v (G & x ~ b & G') -> y <> x -> binds y v (G & x ~ b' & G').
Proof.
  intros y v G x b b' G' H N.
  destruct (binds_middle_inv H) as [B | [[F [E1 E2]] | [F [Ne B]]]].
  - apply binds_concat_right; auto.
  - subst. contradiction.
  - apply binds_concat_left.
    + apply binds_concat_left.
      * auto.
      * rewrite dom_single. rewrite notin_singleton. auto.
    + auto.
Qed.

Ltac nar_ext IH y Hy1 G' bnd Wy :=
  let R := fresh "R" in
  pose proof (IH y Hy1 (G' & y ~ bnd)) as R;
  rewrite !concat_assoc in R;
  specialize (R eq_refl Wy);
  exact R.

Lemma sb_narrow_aux : forall n, TransLe n ->
  forall G x e' A' e'' A'', size e' <= n ->
  sb G e'' e' A' -> sb G A'' A' trm_star -> sb G e'' e'' A'' ->
  forall E t1 t2 T, sb E t1 t2 T -> forall G',
  E = G & x ~ bind_sub e' A' & G' ->
  wfb (G & x ~ bind_sub e'' A'' & G') ->
  sb (G & x ~ bind_sub e'' A'' & G') t1 t2 T.
Proof.
  intros n TL G x e' A' e'' A'' hn h1 h2 h3 E t1 t2 T D.
  induction D as
 [ g w
 | g y A0 e0 w b
 | g y e2 A0 e1 b D IH
 | g e A0 D IH
 | g A0 D IH
 | Ls g e1 A0 e2 e2' B D1 IH1 D2 IH2 D3 IH3 D4 IH4
 | g e1 A0 e2 C e3 B D1 IH1 D2 IH2 D3 IH3
 | Ls g e A0 B e0 A1 B' D1 IH1 D2 IH2 D3 IH3 D4 IH4 D5 IH5 D6 IH6 D7 IH7
 | g B e1 e2 A0 D1 IH1 D2 IH2 r
 | g e1 e2 B A0 D1 IH1 D2 IH2 r
 | g e1 e2 B A0 D1 IH1 D2 IH2 ]; intros G' EQ W; subst.
  - apply sb_ax; auto.
  - destruct (binds_middle_inv b) as [B | [[F [E1 E2]] | [F [Ne B]]]].
    + eapply sb_var_refl; [exact W | apply binds_concat_right; exact B].
    + subst. injection E2 as E3 E4. subst e0 A0.
      eapply sb_sub with (A:=A'').
      * eapply sb_var_refl; [exact W |].
        apply binds_middle_eq; exact F.
      * apply narrow_w; auto.
    + eapply sb_var_refl; [exact W | eapply binds_keep; [exact b | exact Ne]].
  - specialize (IH G' eq_refl W).
    destruct (binds_middle_inv b) as [B | [[F [E1 E2]] | [F [Ne B]]]].
    + eapply sb_var_trans; [apply binds_concat_right; exact B | exact IH].
    + subst. injection E2 as E3 E4. subst e1 A0.
      assert (w1 := narrow_w h1 W).
      assert (w2 := narrow_w h2 W).
      assert (w3 := narrow_w h3 W).
      eapply sb_sub with (A:=A''); [| exact w2].
      eapply sb_var_trans with (e1 := e'').
      * apply binds_middle_eq; exact F.
      * eapply sb_lower; [| exact w3].
        apply (TL _ e'' e' e2 A'); auto.
    + eapply sb_var_trans; [eapply binds_keep; [exact b | exact Ne] | exact IH].
  - apply sb_top; auto.
  - apply sb_top_refl; auto.
  - pose proof (IH1 G' eq_refl W) as I1.
    pose proof (IH2 G' eq_refl W) as I2.
    eapply sb_abs with (L := Ls \u dom (G & x ~ bind_sub e'' A'' & G'));
      [exact I1 | exact I2 | | ].
    + intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
      assert (Wy : wfb (G & x ~ bind_sub e'' A'' & G' & y ~ bind_sub e1 A0))
        by (apply wfb_cons; [exact I1 | exact I2 | exact Hy2]).
      nar_ext IH3 y Hy1 G' (bind_sub e1 A0) Wy.
    + intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
      assert (Wy : wfb (G & x ~ bind_sub e'' A'' & G' & y ~ bind_sub e1 A0))
        by (apply wfb_cons; [exact I1 | exact I2 | exact Hy2]).
      nar_ext IH4 y Hy1 G' (bind_sub e1 A0) Wy.
  - eapply sb_app; auto.
  - pose proof (IH1 G' eq_refl W) as I1.
    pose proof (IH2 G' eq_refl W) as I2.
    pose proof (IH3 G' eq_refl W) as I3.
    pose proof (IH6 G' eq_refl W) as I6.
    pose proof (IH7 G' eq_refl W) as I7.
    pose proof (sb_refl_l _ _ _ _ I1) as I1'.
    eapply sb_prod with (L := Ls \u dom (G & x ~ bind_sub e'' A'' & G'));
      [exact I1 | exact I2 | exact I3 | | | exact I6 | exact I7].
    + intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
      assert (Wy : wfb (G & x ~ bind_sub e'' A'' & G' & y ~ bind_sub e A0))
        by (apply wfb_cons; [exact I6 | exact I3 | exact Hy2]).
      nar_ext IH4 y Hy1 G' (bind_sub e A0) Wy.
    + intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
      assert (Wy : wfb (G & x ~ bind_sub e'' A'' & G' & y ~ bind_sub e0 A1))
        by (apply wfb_cons; [exact I7 | exact I1' | exact Hy2]).
      nar_ext IH5 y Hy1 G' (bind_sub e0 A1) Wy.
  - eapply sb_castup; auto.
  - eapply sb_castdn; auto.
  - eapply sb_sub; auto.
Qed.

Lemma sb_narrow : forall n, TransLe n ->
  forall G x e' A' G' e'' A'' t1 t2 T,
  size e' <= n ->
  sb (G & x ~ bind_sub e' A' & G') t1 t2 T ->
  sb G e'' e' A' -> sb G A'' A' trm_star -> sb G e'' e'' A'' ->
  wfb (G & x ~ bind_sub e'' A'' & G') ->
  sb (G & x ~ bind_sub e'' A'' & G') t1 t2 T.
Proof.
  intros n TL G x e' A' G' e'' A'' t1 t2 T hn D h1 h2 h3 W.
  exact (sb_narrow_aux n TL G x e' A' e'' A'' hn h1 h2 h3 _ _ _ _ D G' eq_refl W).
Qed.

Lemma sb_trans_le : forall n, TransLe n.
Proof.
  induction n as [|n TL].
  { intros G a m b A hs d1 d2.
    pose proof (size_pos m). lia. }
  intros G a m b A hs d1.
    revert b hs.
    induction d1 as
 [ g w
 | g y A0 e0 w bi
 | g y e2 A0 e1 bi D IH
 | g e A0 D IH
 | g A0 D IH
 | Ls g e1 A0 e2 e2' B D1 IH1 D2 IH2 D3 IH3 D4 IH4
 | g e1 A0 e2 C e3 B D1 IH1 D2 IH2 D3 IH3
 | Ls g e A0 B e0 A1 B' D1 IH1 D2 IH2 D3 IH3 D4 IH4 D5 IH5 D6 IH6 D7 IH7
 | g B e1 e2 A0 D1 IH1 D2 IH2 r
 | g e1 e2 B A0 D1 IH1 D2 IH2 r
 | g e1 e2 B A0 D1 IH1 D2 IH2 ]; intros b hs d2.
  - exact d2.
  - exact d2.
  - eapply sb_var_trans; [exact bi | exact (IH b hs d2)].
  - rewrite (sb_top_inv _ _ _ d2). apply sb_top; exact D.
  - exact d2.
  - destruct (sb_abs_inv _ _ _ _ _ _ d2) as [-> | [e2'' [L' [B' [-> [q1 [q2 [q3 q4]]]]]]]].
    + apply sb_top. exact (sb_refl_l _ _ _ _ (sb_abs Ls g e1 A0 e2 e2' B D1 D2 D3 D4)).
    + simpl in hs.
      eapply sb_abs with (L := Ls \u L' \u dom g); [exact D1 | exact D2 | | intros y Hy; apply D4; rewrite !notin_union in Hy; tauto].
      intros y Hy. rewrite !notin_union in Hy. destruct Hy as [Hy1 [Hy2 Hy3]].
      pose proof (proj1 (sb_reg _ _ _ _ (D3 y Hy1))) as R.
      pose proof (sb_lower _ _ _ _ _ (q3 y Hy2) R) as R2.
      refine (TL _ _ _ _ _ _ (D3 y Hy1) R2).
      rewrite size_open_var. lia.
  - destruct (sb_app_inv _ _ _ _ _ d2) as [-> | [e2' [e3' [B' [C' [-> [q1 [q2 q3]]]]]]]].
    + apply sb_top. exact (sb_refl_l _ _ _ _ (sb_app g e1 A0 e2 C e3 B D1 D2 D3)).
    + simpl in hs.
      pose proof (proj1 (sb_reg _ _ _ _ D1)) as R.
      pose proof (sb_lower _ _ _ _ _ q1 R) as R2.
      eapply sb_app; [| exact D2 | exact D3].
      refine (TL _ _ _ _ _ _ D1 R2). lia.
  - destruct (sb_prod_inv _ _ _ _ _ _ d2) as [-> | [e'' [A'' [B'' [L' [-> [q1 [q2 [q3 [q4 [q5 [q6 q7]]]]]]]]]]]].
    + apply sb_top. exact (sb_refl_l _ _ _ _ (sb_prod Ls g e A0 B e0 A1 B' D1 D2 D3 D4 D5 D6 D7)).
    + simpl in hs.
      assert (r1 : sb g A'' A0 trm_star).
      { refine (TL _ _ _ _ _ _ q1 D1). lia. }
      assert (r2 : sb g e'' e A0).
      { refine (TL _ _ _ _ _ _ (sb_sub _ _ _ _ _ q2 D1) D2). lia. }
      assert (q1' := sb_refl_l _ _ _ _ q1).
      eapply sb_prod with (L := Ls \u L' \u dom g);
        [exact r1 | exact r2 | exact D3 | intros y Hy; apply D4; rewrite !notin_union in Hy; tauto | | exact D6 | exact q7].
      intros y Hy. rewrite !notin_union in Hy. destruct Hy as [Hy1 [Hy2 Hy3]].
      assert (Wy : wfb (g & y ~ bind_sub e'' A'')) by (apply wfb_cons; [exact q7 | exact q1' | exact Hy3]).
      assert (D5' : sb (g & y ~ bind_sub e0 A1 & empty) (B ^ y) (B' ^ y) trm_star)
        by (rewrite concat_empty_r; exact (D5 y Hy1)).
      pose proof (sb_narrow n TL g y e0 A1 empty e'' A'' _ _ _ ltac:(lia) D5' q2 q1 q7
        ltac:(rewrite concat_empty_r; exact Wy)) as R.
      rewrite concat_empty_r in R.
      refine (TL _ _ _ _ _ _ R (q5 y Hy2)).
      rewrite size_open_var. lia.
  - destruct (sb_castup_inv _ _ _ _ _ d2) as [-> | [e3 [A2 [-> [q1 [q2 q3]]]]]].
    + apply sb_top. exact (sb_refl_l _ _ _ _ (sb_castup g B e1 e2 A0 D1 D2 r)).
    + simpl in hs.
      pose proof (proj1 (sb_reg _ _ _ _ D2)) as R.
      pose proof (sb_lower _ _ _ _ _ q2 R) as R2.
      eapply sb_castup; [exact D1 | | exact r].
      refine (TL _ _ _ _ _ _ D2 R2). lia.
  - destruct (sb_castdn_inv _ _ _ _ d2) as [-> | [e3 [A2 [B2 [-> [q1 [q2 q3]]]]]]].
    + apply sb_top. exact (sb_refl_l _ _ _ _ (sb_castdn g e1 e2 B A0 D1 D2 r)).
    + simpl in hs.
      pose proof (proj1 (sb_reg _ _ _ _ D2)) as R.
      pose proof (sb_lower _ _ _ _ _ q2 R) as R2.
      eapply sb_castdn; [exact D1 | | exact r].
      refine (TL _ _ _ _ _ _ D2 R2). lia.
  - pose proof (proj1 (sb_reg _ _ _ _ D1)) as R.
    pose proof (sb_lower _ _ _ _ _ d2 R) as R2.
    eapply sb_sub; [| exact D2].
    exact (IH1 b hs R2).
Qed.

Lemma sb_trans : forall G a m b A, sb G a m A -> sb G m b A -> sb G a b A.
Proof.
  intros G a m b A d1 d2.
  exact (sb_trans_le (size m) G a m b A (le_n _) d1 d2).
Qed.
(* END GROUP 4 *)

(* ================================================================= *)
(* GROUP 5: substitution, beta, completeness                          *)
(* ================================================================= *)
(* BEGIN GROUP 5 *)

Lemma sb_weak_r : forall G H a b A,
  sb G a b A -> wfb (G & H) -> sb (G & H) a b A.
Proof.
  intros G H a b A S W.
  assert (S' : sb (G & empty) a b A) by (rewrite concat_empty_r; exact S).
  assert (W' : wfb (G & H & empty)) by (rewrite concat_empty_r; exact W).
  pose proof (sb_weaken G H empty a b A S' W') as R.
  rewrite concat_empty_r in R. exact R.
Qed.
Arguments sb_weak_r {G H a b A} _ _.

Lemma fv_sub_fresh : forall (S D : vars) x, S \c D -> x \notin D -> x \notin S.
Proof.
  intros S D x H Hn Hin. apply Hn. apply H. exact Hin.
Qed.
Arguments fv_sub_fresh {S D x} _ _.

Lemma fresh_split : forall y (L : vars) x (S : vars),
  y \notin L \u \{x} \u S -> y \notin L /\ y <> x /\ y \notin S.
Proof.
  intros y L x S H.
  rewrite notin_union in H. destruct H as [H1 H2].
  rewrite notin_union in H2. destruct H2 as [H2 H3].
  rewrite notin_singleton in H2.
  auto.
Qed.
Arguments fresh_split {y L x S} _.

Lemma uni_sub : forall (S1 S2 D : vars), S1 \c D -> S2 \c D -> S1 \u S2 \c D.
Proof.
  intros S1 S2 D H1 H2 z Hz. rewrite in_union in Hz. destruct Hz as [Hz|Hz]; auto.
Qed.

Lemma empty_sub : forall (D : vars), \{} \c D.
Proof.
  intros D z Hz. rewrite in_empty in Hz. contradiction.
Qed.

Lemma binds_dom : forall (G : env) x v, binds x v G -> x \in dom G.
Proof.
  intros G x v H. apply (get_some_inv (v:=v)). apply binds_get. exact H.
Qed.

Arguments binds_dom {G x v} _.



Lemma fv_body : forall (t : trm) y (S : vars),
  y \notin fv t -> fv (t ^ y) \c S \u \{y} -> fv t \c S.
Proof.
  intros t y S Hy H z Hz.
  assert (H1 : z \in fv (t ^ y)) by exact (fv_open_lower t (trm_var_f y) z Hz).
  pose proof (H z H1) as H2. rewrite in_union in H2.
  destruct H2 as [H2 | H2]; [exact H2 | ].
  rewrite in_singleton in H2. subst z. contradiction.
Qed.

Arguments fv_body {t y S} _ _.

Lemma sb_fv : forall G a b A, sb G a b A ->
  fv a \c dom G /\ fv b \c dom G /\ fv A \c dom G.
Proof.
  intros G a b A H.
  induction H as
    [E w
    |E y A0 e0 w b
    |E y e2 A0 e1 b s IH
    |E e0 A0 s IH
    |E A0 s IH
    |L E e1 A0 e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4
    |E e1 A0 e2 C e3 B s1 IH1 s2 IH2 s3 IH3
    |L E e0 A0 B e' A' B' s1 IH1 s2 IH2 s3 IH3 s4 IH4 s5 IH5 s6 IH6 s7 IH7
    |E B e1 e2 A0 s1 IH1 s2 IH2 r
    |E e1 e2 B A0 s1 IH1 s2 IH2 r
    |E e1 e2 B A0 s1 IH1 s2 IH2].
  - simpl fv. repeat split; apply empty_sub.
  - pose proof (wfb_fv _ _ _ _ w b) as Hfv. simpl fv.
    assert (Hy : \{y} \c dom E).
    { intros z Hz. rewrite in_singleton in Hz. subst z. exact (binds_dom b). }
    repeat split; auto.
    intros z Hz. apply Hfv. rewrite in_union. right. exact Hz.
  - destruct IH as [h1 [h2 h3]]. simpl fv.
    assert (Hy : \{y} \c dom E).
    { intros z Hz. rewrite in_singleton in Hz. subst z. exact (binds_dom b). }
    repeat split; auto.
  - destruct IH as [h1 [h2 h3]]. simpl fv. repeat split; auto using empty_sub.
  - destruct IH as [h1 [h2 h3]]. simpl fv. repeat split; auto using empty_sub.
  - destruct IH1 as [i1 [_ i3]]. destruct IH2 as [j1 _].
    destruct (var_fresh (L \u fv e2 \u fv e2' \u fv B \u dom E)) as [y Hy].
    rewrite !notin_union in Hy. destruct Hy as [Hy1 [Hy2 [Hy3 [Hy4 Hy5]]]].
    destruct (IH3 y Hy1) as [k1 [k2 k3]].
    destruct (IH4 y Hy1) as [l1 _].
    rewrite dom_concat, dom_single in k1, k2, k3.
    pose proof (fv_body Hy2 k1) as m1.
    pose proof (fv_body Hy3 k2) as m2.
    pose proof (fv_body Hy4 k3) as m3.
    simpl fv. repeat split; apply uni_sub; auto using uni_sub.
  - destruct IH1 as [i1 [i2 i3]]. destruct IH2 as [j1 [j2 j3]].
    simpl fv.
    destruct IH3 as [k1 [k2 k3]].
    repeat split; auto using uni_sub, empty_sub.
  - destruct IH1 as [i1 [i2 i3]]. destruct IH2 as [j1 [j2 j3]].
    destruct IH3 as [k1 [k2 k3]]. destruct IH6 as [n1 [n2 n3]].
    destruct IH7 as [o1 [o2 o3]].
    destruct (var_fresh (L \u fv B \u fv B' \u dom E)) as [y Hy].
    rewrite !notin_union in Hy. destruct Hy as [Hy1 [Hy2 [Hy3 Hy4]]].
    destruct (IH4 y Hy1) as [p1 _].
    destruct (IH5 y Hy1) as [q1 [q2 _]].
    rewrite dom_concat, dom_single in p1, q1, q2.
    pose proof (fv_body Hy2 p1) as m1.
    pose proof (fv_body Hy3 q2) as m2.
    simpl fv. repeat split; auto using uni_sub, empty_sub.
  - destruct IH1 as [i1 [i2 i3]]. destruct IH2 as [j1 [j2 j3]].
    simpl fv. repeat split; auto using uni_sub.
  - destruct IH1 as [i1 [i2 i3]]. destruct IH2 as [j1 [j2 j3]].
    simpl fv. repeat split; auto using uni_sub.
  - destruct IH1 as [i1 [i2 i3]]. destruct IH2 as [j1 [j2 j3]].
    repeat split; auto.
Qed.

Lemma wfb_push_inv : forall G x e A,
  wfb (G & x ~ bind_sub e A) -> sb G e e A /\ sb G A A trm_star /\ x # G.
Proof.
  intros G x e A H.
  remember (G & x ~ bind_sub e A) as E eqn:HE.
  destruct H as [ | G0 y e0 A0 s1 s2 n].
  - exfalso. exact (empty_push_inv HE).
  - destruct (eq_push_inv HE) as [-> [Hb ->]].
    injection Hb as <- <-. auto.
Qed.

Lemma sb_subst_binds : forall G x e A G' a y b,
  wfb (G & x ~ bind_sub e A & G') ->
  wfb (G & map (bsubst x a) G') ->
  binds y b (G & x ~ bind_sub e A & G') ->
  (y = x /\ b = bind_sub e A /\ tsubst x a e = e /\ tsubst x a A = A) \/
  (y <> x /\ binds y (bsubst x a b) (G & map (bsubst x a) G')).
Proof.
  intros G x e A G' a y b W W' B.
  pose proof (wfb_ok _ W) as Hok.
  destruct (ok_middle_inv Hok) as [HxG HxG'].
  assert (W1 : wfb (G & x ~ bind_sub e A)) by (eapply wfb_concat_left; exact W).
  assert (W0 : wfb G) by (eapply wfb_concat_left; exact W1).
  destruct (binds_middle_inv B) as [B1 | [[Hy [Hyx Hb]] | [Hy [Hne B1]]]].
  - right. split.
    + intro Hyx. subst y. exact (binds_fresh_inv B1 HxG').
    + apply binds_concat_right. apply binds_map. exact B1.
  - left. subst y b.
    destruct (wfb_push_inv _ _ _ _ W1) as [Pe [PA _]].
    pose proof (proj1 (sb_fv _ _ _ _ Pe)) as Hfe.
    pose proof (proj1 (sb_fv _ _ _ _ PA)) as HfA.
    repeat split.
    + apply tsubst_fresh. exact (fv_sub_fresh Hfe HxG).
    + apply tsubst_fresh. exact (fv_sub_fresh HfA HxG).
  - right. split; [exact Hne | ].
    destruct b as [e0 A0].
    pose proof (wfb_fv _ _ _ _ W0 B1) as Hfv.
    simpl bsubst.
    assert (Hf1 : fv e0 \c dom G) by (intros z Hz; apply Hfv; rewrite in_union; auto).
    assert (Hf2 : fv A0 \c dom G) by (intros z Hz; apply Hfv; rewrite in_union; auto).
    rewrite (tsubst_fresh e0 x a (fv_sub_fresh Hf1 HxG)).
    rewrite (tsubst_fresh A0 x a (fv_sub_fresh Hf2 HxG)).
    apply binds_concat_left_ok; [exact (wfb_ok _ W') | exact B1].
Qed.

Lemma sb_subst_push : forall G x a G' y e1 A1 t1 t2 T,
  sb (G & map (bsubst x a) (G' & y ~ bind_sub e1 A1)) t1 t2 T ->
  sb (G & map (bsubst x a) G' & y ~ bind_sub (tsubst x a e1) (tsubst x a A1)) t1 t2 T.
Proof.
  intros. rewrite map_concat, map_single, concat_assoc in H. exact H.
Qed.
Arguments sb_subst_push {G x a G' y e1 A1 t1 t2 T} _.

Lemma sb_subst_wfb_push : forall G x a G' y e1 A1,
  sb (G & map (bsubst x a) G') (tsubst x a e1) (tsubst x a e1) (tsubst x a A1) ->
  sb (G & map (bsubst x a) G') (tsubst x a A1) (tsubst x a A1) trm_star ->
  y \notin dom G \u dom G' ->
  wfb (G & map (bsubst x a) (G' & y ~ bind_sub e1 A1)).
Proof.
  intros. rewrite map_concat, map_single, concat_assoc.
  simpl bsubst. apply wfb_cons; [ exact H | exact H0 | ].
  rewrite dom_concat, dom_map. exact H1.
Qed.
Arguments sb_subst_wfb_push {G x a G' y e1 A1} _ _ _.

Lemma sb_subst : forall G x e A G' a t1 t2 T,
  sb (G & x ~ bind_sub e A & G') t1 t2 T ->
  sb G a e A ->
  wfb (G & map (bsubst x a) G') ->
  sb (G & map (bsubst x a) G') (tsubst x a t1) (tsubst x a t2) (tsubst x a T).
Proof.
  intros G x e A G' a t1 t2 T H.
  remember (G & x ~ bind_sub e A & G') as E eqn:HE.
  revert G' HE.
  induction H as
    [E w
    |E y A0 e0 w b
    |E y e2 A0 e1 b s IH
    |E e0 A0 s IH
    |E A0 s IH
    |L E e1 A0 e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4
    |E e1 A0 e2 C e3 B s1 IH1 s2 IH2 s3 IH3
    |L E e0 A0 B e' A' B' s1 IH1 s2 IH2 s3 IH3 s4 IH4 s5 IH5 s6 IH6 s7 IH7
    |E B e1 e2 A0 s1 IH1 s2 IH2 r
    |E e1 e2 B A0 s1 IH1 s2 IH2 r
    |E e1 e2 B A0 s1 IH1 s2 IH2];
  intros G' HE Ha Hw; subst E.
  - (* ax *) simpl tsubst. apply sb_ax. exact Hw.
  - (* var_refl *)
    destruct (sb_subst_binds _ _ _ _ _ a _ _ w Hw b)
      as [[Hyx [Hb [Hte HtA]]] | [Hne Hb']].
    + subst y. injection Hb as <- <-. simpl tsubst.
      rewrite If_l by reflexivity. rewrite HtA.
      exact (sb_weak_r (sb_refl_l _ _ _ _ Ha) Hw).
    + simpl tsubst. rewrite If_r by exact Hne.
      simpl bsubst in Hb'.
      eapply sb_var_refl; [exact Hw | exact Hb'].
  - (* var_trans *)
    specialize (IH G' eq_refl Ha Hw).
    destruct (sb_subst_binds _ _ _ _ _ a _ _ (sb_wfb _ _ _ _ s) Hw b)
      as [[Hyx [Hb [Hte HtA]]] | [Hne Hb']].
    + subst y. injection Hb as <- <-. rewrite Hte, HtA in IH.
      simpl tsubst. rewrite If_l by reflexivity. rewrite HtA.
      eapply sb_trans; [exact (sb_weak_r Ha Hw) | exact IH].
    + simpl tsubst. rewrite If_r by exact Hne.
      simpl bsubst in Hb'.
      eapply sb_var_trans; [exact Hb' | exact IH].
  - (* top *)
    specialize (IH G' eq_refl Ha Hw). simpl tsubst. apply sb_top. exact IH.
  - (* top_refl *)
    specialize (IH G' eq_refl Ha Hw). simpl tsubst in IH |- *.
    apply sb_top_refl. exact IH.
  - (* abs *)
    pose proof (IH1 G' eq_refl Ha Hw) as I1.
    pose proof (IH2 G' eq_refl Ha Hw) as I2.
    pose proof (proj1 (sb_lc _ _ _ _ Ha)) as lca.
    simpl tsubst.
    apply sb_abs with (L := L \u \{x} \u (dom G \u dom G')); [exact I1 | exact I2 | | ].
    + intros y Hy. destruct (fresh_split Hy) as [Hy1 [Hy2 Hy3]].
      pose proof (sb_subst_wfb_push I1 I2 Hy3) as Hwy.
      pose proof (IH3 y Hy1 (G' & y ~ bind_sub e1 A0) (eq_sym (concat_assoc _ _ _)) Ha Hwy) as I3.
      apply sb_subst_push in I3.
      rewrite (tsubst_open_var e2 a x y Hy2 lca), (tsubst_open_var e2' a x y Hy2 lca),
        (tsubst_open_var B a x y Hy2 lca) in I3.
      exact I3.
    + intros y Hy. destruct (fresh_split Hy) as [Hy1 [Hy2 Hy3]].
      pose proof (sb_subst_wfb_push I1 I2 Hy3) as Hwy.
      pose proof (IH4 y Hy1 (G' & y ~ bind_sub e1 A0) (eq_sym (concat_assoc _ _ _)) Ha Hwy) as I3.
      apply sb_subst_push in I3. simpl tsubst in I3.
      rewrite (tsubst_open_var B a x y Hy2 lca) in I3.
      exact I3.
  - (* app *)
    pose proof (IH1 G' eq_refl Ha Hw) as I1.
    pose proof (IH2 G' eq_refl Ha Hw) as I2.
    pose proof (IH3 G' eq_refl Ha Hw) as I3.
    pose proof (proj1 (sb_lc _ _ _ _ Ha)) as lca.
    simpl tsubst in I1, I3 |- *.
    rewrite tsubst_open in I3 by exact lca.
    rewrite tsubst_open by exact lca.
    eapply sb_app; [exact I1 | exact I2 | exact I3].
  - (* prod *)
    pose proof (IH1 G' eq_refl Ha Hw) as I1.
    pose proof (IH2 G' eq_refl Ha Hw) as I2.
    pose proof (IH3 G' eq_refl Ha Hw) as I3.
    pose proof (IH6 G' eq_refl Ha Hw) as I6.
    pose proof (IH7 G' eq_refl Ha Hw) as I7.
    pose proof (proj1 (sb_lc _ _ _ _ Ha)) as lca.
    simpl tsubst in *.
    pose proof (sb_refl_l _ _ _ _ I1) as I1'.
    apply sb_prod with (L := L \u \{x} \u (dom G \u dom G'));
      [exact I1 | exact I2 | exact I3 | | | exact I6 | exact I7].
    + intros y Hy. destruct (fresh_split Hy) as [Hy1 [Hy2 Hy3]].
      pose proof (sb_subst_wfb_push I6 I3 Hy3) as Hwy.
      pose proof (IH4 y Hy1 (G' & y ~ bind_sub e0 A0) (eq_sym (concat_assoc _ _ _)) Ha Hwy) as I4.
      apply sb_subst_push in I4. simpl tsubst in I4.
      rewrite (tsubst_open_var B a x y Hy2 lca) in I4.
      exact I4.
    + intros y Hy. destruct (fresh_split Hy) as [Hy1 [Hy2 Hy3]].
      pose proof (sb_subst_wfb_push I7 I1' Hy3) as Hwy.
      pose proof (IH5 y Hy1 (G' & y ~ bind_sub e' A') (eq_sym (concat_assoc _ _ _)) Ha Hwy) as I5.
      apply sb_subst_push in I5. simpl tsubst in I5.
      rewrite (tsubst_open_var B a x y Hy2 lca), (tsubst_open_var B' a x y Hy2 lca) in I5.
      exact I5.
  - (* castup *)
    pose proof (IH1 G' eq_refl Ha Hw) as I1.
    pose proof (IH2 G' eq_refl Ha Hw) as I2.
    pose proof (proj1 (sb_lc _ _ _ _ Ha)) as lca.
    simpl tsubst in *.
    eapply sb_castup; [exact I1 | exact I2 | ].
    eapply reduct_subst; [exact lca | exact r].
  - (* castdn *)
    pose proof (IH1 G' eq_refl Ha Hw) as I1.
    pose proof (IH2 G' eq_refl Ha Hw) as I2.
    pose proof (proj1 (sb_lc _ _ _ _ Ha)) as lca.
    simpl tsubst in *.
    eapply sb_castdn; [exact I1 | exact I2 | ].
    eapply reduct_subst; [exact lca | exact r].
  - (* sub *)
    pose proof (IH1 G' eq_refl Ha Hw) as I1.
    pose proof (IH2 G' eq_refl Ha Hw) as I2.
    simpl tsubst in I2.
    eapply sb_sub; [exact I1 | exact I2].
Qed.

Lemma sb_subst0 : forall G x e A a t1 t2 T,
  sb (G & x ~ bind_sub e A) t1 t2 T -> sb G a e A ->
  sb G (tsubst x a t1) (tsubst x a t2) (tsubst x a T).
Proof.
  intros G x e A a t1 t2 T H Ha.
  assert (W : wfb G) by (eapply wfb_concat_left; exact (sb_wfb _ _ _ _ H)).
  assert (H1 : sb (G & x ~ bind_sub e A & empty) t1 t2 T)
    by (rewrite concat_empty_r; exact H).
  assert (W1 : wfb (G & map (bsubst x a) empty))
    by (rewrite map_empty, concat_empty_r; exact W).
  pose proof (sb_subst G x e A empty a t1 t2 T H1 Ha W1) as R.
  rewrite map_empty, concat_empty_r in R. exact R.
Qed.
Arguments sb_subst0 {G x e A a t1 t2 T} _ _.

Lemma sb_abs_full : forall G e1 A b1 b2 T,
  sb G (trm_abs e1 A b1) (trm_abs e1 A b2) T ->
  exists L B0,
    sb G e1 e1 A /\ sb G A A trm_star /\
    (forall x, x \notin L -> sb (G & x ~ bind_sub e1 A) (b1 ^ x) (b2 ^ x) (B0 ^ x)) /\
    (forall x, x \notin L -> sb (G & x ~ bind_sub e1 A) (B0 ^ x) (B0 ^ x) trm_star) /\
    sb G (trm_prod e1 A B0) T trm_star.
Proof.
  intros G e1 A b1 b2 T H.
  remember (trm_abs e1 A b1) as a eqn:Ha.
  remember (trm_abs e1 A b2) as b eqn:Hb.
  revert e1 A b1 b2 Ha Hb.
  induction H; intros e1x A1x b1x b2x Ha Hb; try discriminate.
  - injection Ha as h1 h2 h3. injection Hb as h4 h5 h6. subst.
    exists L, B. repeat split; try assumption.
    eapply sb_prod with (L := L); try assumption.
  - destruct (IHsb1 _ _ _ _ Ha Hb) as [L [B0 [h1 [h2 [h3 [h4 h5]]]]]].
    exists L, B0. repeat split; try assumption.
    eapply sb_trans; [exact h5 | exact H0].
Qed.

Lemma sb_castup_full : forall G B e e' T,
  sb G (trm_castup B e) (trm_castup B e') T ->
  exists A1, sb G e e' A1 /\ reduct B A1 /\ sb G B T trm_star.
Proof.
  intros G B e e' T H.
  remember (trm_castup B e) as a eqn:Ha.
  remember (trm_castup B e') as b eqn:Hb.
  revert B e e' Ha Hb.
  induction H; intros Bx ex ey Ha Hb; try discriminate.
  - injection Ha as h1 h2. injection Hb as h3 h4. subst.
    exists A. repeat split; assumption.
  - destruct (IHsb1 _ _ _ Ha Hb) as [A1 [h1 [h2 h3]]].
    exists A1. repeat split; try assumption.
    eapply sb_trans; [exact h3 | exact H0].
Qed.

Lemma sb_beta : forall G e1 A b1 b2 e3 B C a,
  sb G (trm_abs e1 A b1) (trm_abs e1 A b2) (trm_prod e3 B C) ->
  sb G a e3 B ->
  sb G (b1 ^^ a) (b2 ^^ a) (C ^^ a).
Proof.
  intros G e1 A b1 b2 e3 B C a H Ha.
  destruct (sb_abs_full _ _ _ _ _ _ H) as [L [B0 [s1 [s2 [bd1 [bd2 Hp]]]]]].
  destruct (sb_prod_inv _ _ _ _ _ _ Hp) as [Htop | [e' [A' [B' [L' [Heq [h1 [h2 [h3 [h4 [h5 [h6 h7]]]]]]]]]]]].
  - discriminate.
  - injection Heq as <- <- <-.
    pose proof (proj1 (sb_lc _ _ _ _ Ha)) as lca.
    pose proof (sb_sub _ _ _ _ _ Ha h1) as Ha1.
    pose proof (sb_trans _ _ _ _ _ Ha1 h2) as Ha2.
    destruct (var_fresh (L \u L' \u fv b1 \u fv b2 \u fv B0 \u fv C)) as [x Hx].
    rewrite !notin_union in Hx. destruct Hx as [HxL [HxL' [Hb1 [Hb2 [HB0 HC]]]]].
    pose proof (sb_subst0 (bd1 x HxL) Ha2) as S1.
    pose proof (sb_subst0 (h5 x HxL') Ha) as S2.
    rewrite <- (tsubst_intro b1 a x Hb1 lca) in S1.
    rewrite <- (tsubst_intro b2 a x Hb2 lca) in S1.
    rewrite <- (tsubst_intro B0 a x HB0 lca) in S1.
    simpl tsubst in S2.
    rewrite <- (tsubst_intro B0 a x HB0 lca) in S2.
    rewrite <- (tsubst_intro C a x HC lca) in S2.
    eapply sb_sub; [exact S1 | exact S2].
Qed.

Scheme sub_mind := Induction for sub Sort Prop
  with wf_mind := Induction for wf Sort Prop.
Combined Scheme sub_wf_mind from sub_mind, wf_mind.

Lemma sub_to_sb :
  (forall G a b A, sub G a b A -> sb G a b A) /\ (forall G, wf G -> wfb G).
Proof.
  apply sub_wf_mind.
  - intros; apply sb_ax; auto.
  - intros G x A e w IH b. eapply sb_var_refl; eauto.
  - intros G x e2 A e1 b s IH. eapply sb_var_trans; eauto.
  - intros; apply sb_top; auto.
  - intros; apply sb_top_refl; auto.
  - intros L G e1 A e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4.
    eapply sb_abs; eauto.
  - intros G e1 A e2 C e3 B s1 IH1 s2 IH2.
    pose proof (proj2 (sb_reg _ _ _ _ IH1)) as R.
    destruct (sb_prod_inv _ _ _ _ _ _ R) as [Htop | [e' [A' [B' [L [Heq [h1 [h2 [h3 [h4 [h5 [h6 h7]]]]]]]]]]]].
    + discriminate.
    + injection Heq as <- <- <-.
      pose proof (proj1 (sb_lc _ _ _ _ IH2)) as lca.
      destruct (var_fresh (L \u fv C)) as [x Hx].
      rewrite notin_union in Hx. destruct Hx as [HxL HxC].
      pose proof (sb_subst0 (h4 x HxL) IH2) as S.
      simpl tsubst in S.
      rewrite <- (tsubst_intro C A x HxC lca) in S.
      eapply sb_app; eauto.
  - intros L G e A B e' A' B' s1 IH1 s2 IH2 s3 IH3 s4 IH4 s5 IH5 s6 IH6 s7 IH7.
    eapply sb_prod; eauto.
  - intros; eapply sb_castup; eauto.
  - intros; eapply sb_castdn; eauto.
  - intros; eapply sb_sub; eauto.
  - apply wfb_nil.
  - intros; apply wfb_cons; auto.
Qed.

(* END GROUP 5 *)

(* ================================================================= *)
(* GROUP 6: subject reduction and progress                            *)
(* ================================================================= *)
(* BEGIN GROUP 6 *)
From Stdlib Require Import Lia.

Ltac no_red :=
  first [ match goal with H : reduct trm_top _ |- _ => inversion H end
        | match goal with H : reduct (trm_abs _ _ _) _ |- _ => inversion H end
        | match goal with H : reduct (trm_castup _ _) _ |- _ => inversion H end ].

Lemma sb_sr2_aux : forall n G t1 t2 T,
  sb G t1 t2 T -> size t1 <= n ->
  forall t1' t2', t1 --> t1' -> t2 --> t2' -> sb G t1' t2' T.
Proof.
  induction n as [|n IHn].
  - intros G t1 t2 T H Hs. pose proof (size_pos t1). lia.
  - intros G t1 t2 T H. induction H; intros Hs t1' t2' Hr1 Hr2;
      try solve [inversion Hr1]; try solve [inversion Hr2].
    + (* sb_app *)
      inversion Hr1; subst.
      * (* beta *)
        destruct (sb_abs_inv _ _ _ _ _ _ H) as [E | (e2' & L & B0 & E & _)].
        { subst. inversion Hr2; subst. no_red. }
        subst. inversion Hr2; subst; try no_red.
        eapply sb_beta; eauto.
      * (* app *)
        match goal with Hr : reduct e1 _ |- _ => rename Hr into Hr1' end.
        destruct (reduct_shape _ _ Hr1') as [(a & b & ->) | (a & ->)].
        { destruct (sb_app_inv _ _ _ _ _ H) as [E | (e2' & e3' & B' & C' & -> & _)].
          { subst. inversion Hr2; subst. no_red. }
          inversion Hr2; subst.
          eapply sb_app; [ | eauto | eauto ].
          eapply IHsb1; eauto. simpl in Hs |- *. lia. }
        { destruct (sb_castdn_inv _ _ _ _ H) as [E | (e2' & A0 & B0 & -> & _)].
          { subst. inversion Hr2; subst. no_red. }
          inversion Hr2; subst.
          eapply sb_app; [ | eauto | eauto ].
          eapply IHsb1; eauto. simpl in Hs |- *. lia. }
    + (* sb_castdn *)
      inversion Hr1; subst.
      * (* castdn *)
        match goal with Hr : reduct e1 _ |- _ => rename Hr into Hr1' end.
        destruct (reduct_shape _ _ Hr1') as [(a & b & ->) | (a & ->)].
        { destruct (sb_app_inv _ _ _ _ _ H0) as [E | (e2' & e3' & B' & C' & -> & _)].
          { subst. inversion Hr2; subst. no_red. }
          inversion Hr2; subst.
          eapply sb_castdn; [ eauto | | eauto ].
          eapply IHsb2; eauto. simpl in Hs |- *. lia. }
        { destruct (sb_castdn_inv _ _ _ _ H0) as [E | (e2' & A0 & B0 & -> & _)].
          { subst. inversion Hr2; subst. no_red. }
          inversion Hr2; subst.
          eapply sb_castdn; [ eauto | | eauto ].
          eapply IHsb2; eauto. simpl in Hs |- *. lia. }
      * (* castelim *)
        destruct (sb_castup_inv _ _ _ _ _ H0) as [E | (e2' & A0' & -> & _)].
        { subst. inversion Hr2; subst. no_red. }
        inversion Hr2; subst; try no_red.
        destruct (sb_castup_full _ _ _ _ _ H0) as (A1 & Hee & HrA & HA).
        assert (HA1 : sb G A1 B trm_star).
        { eapply IHn; [ exact HA | | exact HrA | exact H1 ].
          simpl in Hs |- *. lia. }
        eapply sb_sub; eauto.
    + (* sb_sub *)
      eapply sb_sub; [ | eauto ]. eapply IHsb1; eauto.
Qed.

Lemma sb_sr2 : forall G t1 t2 T t1' t2',
  sb G t1 t2 T -> t1 --> t1' -> t2 --> t2' -> sb G t1' t2' T.
Proof.
  intros. eapply sb_sr2_aux; eauto.
Qed.

Lemma sb_progress_aux : forall G t1 t2 T, sb G t1 t2 T ->
  G = empty -> t1 = t2 -> value t1 \/ exists t', t1 --> t'.
Proof.
  intros G t1 t2 T H. induction H; intros Hg Heq; subst.
  - left. constructor.
  - exfalso. eapply binds_empty_inv; eauto.
  - exfalso. eapply binds_empty_inv; eauto.
  - left. apply value_ivalue. constructor.
  - left. apply value_ivalue. constructor.
  - injection Heq as <-. left.
    destruct (sb_lc _ _ _ _ H) as [? _]. destruct (sb_lc _ _ _ _ H0) as [? _].
    apply value_abs; auto.
    apply lc_trm_abs with (L := L); auto.
    intros x Hx. destruct (sb_lc _ _ _ _ (H1 x Hx)) as [? _]. auto.
  - injection Heq as <-.
    destruct (sb_lc _ _ _ _ H0) as [HlcA _].
    destruct (IHsb1 eq_refl eq_refl) as [Hv | (e1' & Hr)].
    + inversion Hv; subst.
      * exfalso. destruct (sb_star_type _ _ H) as [E | E]; discriminate.
      * left. apply value_ivalue. constructor; auto.
      * right. eexists. apply reduct_beta; auto.
      * exfalso. destruct (sb_prod_type _ _ _ _ _ H) as [E | E]; discriminate.
      * exfalso. destruct (sb_castup_type _ _ _ _ H) as [E | [(a & b & E) | (a & E)]]; discriminate.
    + right. exists (trm_app e1' A). constructor; auto.
  - injection Heq as <- <- <-. left.
    destruct (sb_lc _ _ _ _ H0) as [? _]. destruct (sb_lc _ _ _ _ H) as [? _].
    apply value_prod; auto.
    apply lc_trm_prod with (L := L); auto.
    intros x Hx. destruct (sb_lc _ _ _ _ (H2 x Hx)) as [? _]. auto.
  - injection Heq as <-. left.
    destruct (sb_lc _ _ _ _ H) as [? _]. destruct (sb_lc _ _ _ _ H0) as [? _].
    apply value_castup; auto.
  - injection Heq as <-.
    destruct (IHsb2 eq_refl eq_refl) as [Hv | (e1' & Hr)].
    + inversion Hv; subst.
      * exfalso. destruct (sb_star_type _ _ H0) as [E | E]; subst;
          destruct (reduct_shape _ _ H1) as [(? & ? & ?) | (? & ?)]; discriminate.
      * left. apply value_ivalue. constructor; auto.
      * exfalso. destruct (sb_abs_type _ _ _ _ _ H0) as [E | (a & b & c & E)]; subst;
          destruct (reduct_shape _ _ H1) as [(? & ? & ?) | (? & ?)]; discriminate.
      * exfalso. destruct (sb_prod_type _ _ _ _ _ H0) as [E | E]; subst;
          destruct (reduct_shape _ _ H1) as [(? & ? & ?) | (? & ?)]; discriminate.
      * right. eexists. apply reduct_castelim; auto.
    + right. exists (trm_castdn e1'). constructor; auto.
  - apply IHsb1; auto.
Qed.

Lemma sb_progress : forall t T,
  sb empty t t T -> value t \/ exists t', t --> t'.
Proof.
  intros. eapply sb_progress_aux; eauto.
Qed.

(* END GROUP 6 *)

Set Implicit Arguments.

Theorem subject_reduction_wh : forall E t t' T,
  sub E t t T -> t --> t' -> sub E t' t' T.
Proof.
  intros E t t' T H1 H2.
  apply (proj1 sb_to_sub).
  eapply sb_sr2; eauto.
  apply (proj1 sub_to_sb); auto.
Qed.

Theorem progress_empty_wh : forall t T,
  sub empty t t T ->
  value t \/ exists t', t --> t'.
Proof.
  intros t T H.
  apply sb_progress with (T := T).
  apply (proj1 sub_to_sb); auto.
Qed.
