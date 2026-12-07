Set Implicit Arguments.

From TLC Require Import LibLN.

Require Import Main_ott Main_Infra.

Implicit Types x : var.

Implicit Types G : env.

Fixpoint remove_anno (e : trm) {struct e} : trm :=
  match e with
  | trm_var_b i        => trm_var_b i
  | trm_var_f x        => trm_var_f x
  | trm_star          => trm_star
  | trm_top           => trm_top
  | trm_app t1 t2     => trm_app (remove_anno t1) (remove_anno t2)
  | trm_abs t0 t1 t2  => trm_abs (remove_anno t0) (remove_anno t1) (remove_anno t2)
  | trm_prod t0 t1 t2 => trm_prod (remove_anno t0) (remove_anno t1) (remove_anno t2)
  | trm_castup t1 t2  => trm_castup (remove_anno t1) (remove_anno t2)
  | trm_castdn t1     => trm_castdn (remove_anno t1)
  | trm_anno t1 t2    => remove_anno t1
  end.

Notation "[# e #]" := (remove_anno e) (at level 2).

Definition rem_anno_env (p:binding) :=
  match p with
  | bind_sub e A => bind_sub (remove_anno e) (remove_anno A)
  end.

Notation "{# E #}" := (map rem_anno_env E) (at level 2).

Inductive dsub : env -> trm -> trm -> Prop :=
  | dsub_star : forall G, ok G -> dsub G trm_star trm_star
  | dsub_var_refl : forall G x e A,
      ok G -> binds x (bind_sub e A) G -> dsub G (trm_var_f x) (trm_var_f x)
  | dsub_var_trans : forall e1 A G x e2,
      binds x (bind_sub e1 A) G -> dsub G e1 e2 ->
      dsub G (trm_var_f x) e2
  | dsub_top : forall G e,
      ok G -> lc_trm e -> dsub G e trm_top
  | dsub_lam : forall L G e1 e2 e3 A,
      ok G ->
      (forall x, x \notin L -> dsub (G & x ~ bind_sub [#e3#] [#A#]) (e1 ^ x) (e2 ^ x)) ->
      dsub G (trm_abs e3 A e1) (trm_abs e3 A e2)
  | dsub_app : forall G e1 e2 A,
      lc_trm A ->
      dsub G e1 e2 -> dsub G (trm_app e1 A) (trm_app e2 A)
  | dsub_pi : forall L G e A B C D,
      dsub G C A ->
      (forall x, x \notin L -> dsub (G & x ~ bind_sub [#e#] [#C#]) (B ^ x) (D ^ x)) ->
      dsub G (trm_prod e A B) (trm_prod e C D)
  | dsub_castup : forall G A e1 e2,
      lc_trm A -> dsub G e1 e2 -> dsub G (trm_castup A e1) (trm_castup A e2)
  | dsub_castdn : forall G e1 e2,
      dsub G e1 e2 -> dsub G (trm_castdn e1) (trm_castdn e2).

Inductive dir := inf | chk.

Inductive dtyping : dir -> env -> trm -> trm -> Prop :=
  | dtyping_star : forall G,
      dwf G -> dtyping inf G trm_star trm_star
  | dtyping_var : forall e G x A,
      dwf G -> binds x (bind_sub e A) G -> dtyping inf G (trm_var_f x) A
  | dtyping_top : forall G A,
      dtyping chk G A trm_star -> dtyping chk G trm_top A
  | dtyping_lam : forall L G e1 e2 A B,
      dtyping chk G e1 [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, x \notin L ->
                 dtyping inf (G & x ~ bind_sub [#e1#] [#A#]) (e2 ^ x) (B ^ x)) ->
      dtyping inf G (trm_abs e1 A e2) (trm_prod [#e1#] [#A#] B)
  | dtyping_app : forall e3 G e A B C,
      dtyping chk G A B ->
      dsub G [#A#] e3 ->
      dtyping inf G e (trm_prod e3 B C) ->
      dtyping inf G (trm_app e A) (C ^^ [#A#])
  | dtyping_pi : forall L G e A B,
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, x \notin L ->
        dtyping chk (G & x ~ bind_sub [#e#] [#A#]) (B ^ x) trm_star) ->
      dtyping inf G (trm_prod e A B) trm_star
  | dtyping_castup : forall G e A B,
      dtyping chk G B trm_star ->
      dtyping inf G e A ->
      reduct [#B#] [#A#] ->
      dtyping inf G (trm_castup B e) [#B#]
  | dtyping_castdn : forall G e A B,
      dtyping chk G B trm_star ->
      dtyping inf G e A ->
      reduct [#A#] [#B#] ->
      dtyping chk G (trm_castdn e) B
  | dtyping_anno : forall G e A,
      dtyping chk G e A ->
      dtyping chk G A trm_star ->
      dtyping inf G (trm_anno e A) [#A#]
  | dtyping_sub : forall A G e B,
      dtyping inf G e A ->
      dsub G A [#B#] ->
      dtyping chk G B trm_star ->
      dtyping chk G e B
  | dtyping_chk : forall G e A,
      dtyping inf G e A ->
      dtyping chk G e A

with dwf : env -> Prop :=
  | dwf_nil : dwf empty
  | dwf_cons : forall G x e A,
      x # G ->
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      dwf (G & x ~ bind_sub [#e#] [#A#]).

(* ======== auxiliary development ======== *)
Fixpoint fv_trm (t : trm) : vars :=
  match t with
  | trm_var_b _ => \{}
  | trm_var_f x => \{x}
  | trm_star => \{}
  | trm_top => \{}
  | trm_app a b => fv_trm a \u fv_trm b
  | trm_abs a b c => fv_trm a \u fv_trm b \u fv_trm c
  | trm_prod a b c => fv_trm a \u fv_trm b \u fv_trm c
  | trm_castup a b => fv_trm a \u fv_trm b
  | trm_castdn a => fv_trm a
  | trm_anno a b => fv_trm a \u fv_trm b
  end.

Fixpoint subst_trm (z : var) (u : trm) (t : trm) : trm :=
  match t with
  | trm_var_b i => trm_var_b i
  | trm_var_f x => If x = z then u else trm_var_f x
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_app a b => trm_app (subst_trm z u a) (subst_trm z u b)
  | trm_abs a b c => trm_abs (subst_trm z u a) (subst_trm z u b) (subst_trm z u c)
  | trm_prod a b c => trm_prod (subst_trm z u a) (subst_trm z u b) (subst_trm z u c)
  | trm_castup a b => trm_castup (subst_trm z u a) (subst_trm z u b)
  | trm_castdn a => trm_castdn (subst_trm z u a)
  | trm_anno a b => trm_anno (subst_trm z u a) (subst_trm z u b)
  end.
Notation "[ z ~> u ] t" := (subst_trm z u t) (at level 68).

(* erasure *)
Lemma rem_open_rec : forall t u k,
  [# open_trm_wrt_trm_rec k u t #] = open_trm_wrt_trm_rec k [#u#] [#t#].
Proof.
  induction t; intros; simpl; auto; try (repeat rewrite IHt1; repeat rewrite IHt2; repeat rewrite IHt3; auto);
  try (rewrite IHt; auto).
  case_nat; simpl; auto.
Qed.

Lemma rem_open : forall t u, [# t ^^ u #] = [#t#] ^^ [#u#].
Proof. intros. unfold open_trm_wrt_trm. apply rem_open_rec. Qed.

Lemma rem_idem : forall t, [# [#t#] #] = [#t#].
Proof.
  induction t; simpl; auto; try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto); try (rewrite IHt; auto).
Qed.

Lemma rem_subst : forall t z u, [# [z ~> u] t #] = [z ~> [#u#]] [#t#].
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto); try (rewrite IHt; auto).
  case_var; simpl; auto.
Qed.

(* free variables *)
Lemma fv_rem : forall t, fv_trm [#t#] \c fv_trm t.
Proof.
  induction t; simpl; try (intros y Hy; auto; fail);
  intros y Hy; repeat rewrite in_union in *;
  try (specialize (IHt1 y)); try (specialize (IHt2 y)); try (specialize (IHt3 y)); try (specialize (IHt y)); tauto.
Qed.

Lemma subst_fresh : forall t z u, z \notin fv_trm t -> [z ~> u] t = t.
Proof.
  induction t; intros; simpl in *; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; notin_solve; fail);
  try (rewrite IHt; auto; fail).
  - case_var; try notin_false; auto.
Qed.

(* ---- auxiliary definitions shared by all lemma groups ---- *)
Definition anno_free (t : trm) : Prop := [#t#] = t.

Definition lc_env (G : env) : Prop :=
  forall y e A, binds y (bind_sub e A) G -> lc_trm e /\ lc_trm A.

Definition fv_bind (b : binding) : vars :=
  match b with bind_sub e A => fv_trm e \u fv_trm A end.

Fixpoint fv_env (G : env) : vars :=
  match G with
  | nil => \{}
  | cons (y,b) G' => fv_bind b \u fv_env G'
  end.

Definition subst_bind (z : var) (u : trm) (b : binding) : binding :=
  match b with bind_sub e A => bind_sub ([z ~> u] e) ([z ~> u] A) end.

Definition subst_env (z : var) (u : trm) (G : env) : env := map (subst_bind z u) G.
From Stdlib Require Import Lia.
(* ---- P ---- *)
Local Hint Constructors lc_trm : p_lc.

(* ---------- term-level helpers (self-contained, p_ prefix) ---------- *)

Lemma p_open_core : forall t i j u v, i <> j ->
  open_trm_wrt_trm_rec j v t = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v t) ->
  t = open_trm_wrt_trm_rec i u t.
Proof.
  induction t; intros i j u v Hij H; simpl in *; auto.
  - case_if in H.
    + subst. case_if; try congruence.
    + simpl in H. case_if; auto.
  - inversion H; f_equal; eauto.
  - inversion H; f_equal; eauto.
  - inversion H; f_equal; eauto.
  - inversion H; f_equal; eauto.
  - inversion H; f_equal; eauto.
  - inversion H; f_equal; eauto.
Qed.

Lemma p_open_rec_lc : forall t, lc_trm t -> forall k w, open_trm_wrt_trm_rec k w t = t.
Proof.
  intros t H. induction H; intros k w; simpl; auto;
    try (rewrite IHlc_trm1, IHlc_trm2; auto; fail);
    try (rewrite IHlc_trm; auto; fail);
    try (rewrite IHlc_trm1, IHlc_trm2; auto; f_equal;
    destruct (var_fresh L) as [y Fr];
    pose proof (H2 y Fr (S k) w) as E; unfold open_trm_wrt_trm in E;
    symmetry; eapply p_open_core with (j := 0) (v := trm_var_f y); [lia | symmetry; exact E]).
Qed.

Lemma p_subst_open_rec : forall t w u z k, lc_trm u ->
  [z ~> u] (open_trm_wrt_trm_rec k w t) = open_trm_wrt_trm_rec k ([z ~> u] w) ([z ~> u] t).
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; fail);
  try (rewrite IHt; auto; fail).
  - case_nat; simpl; auto.
  - case_var; simpl; auto. rewrite p_open_rec_lc; auto.
Qed.

Lemma p_subst_open_var : forall t y u z, y <> z -> lc_trm u ->
  [z ~> u] (t ^ y) = ([z ~> u] t) ^ y.
Proof.
  intros. unfold open_trm_wrt_trm. rewrite p_subst_open_rec; auto.
  simpl. case_var; auto.
Qed.

Lemma p_lc_subst : forall t, lc_trm t -> forall z u, lc_trm u -> lc_trm ([z ~> u] t).
Proof.
  intros t H. induction H; intros z u Hu; simpl; auto with p_lc.
  - case_var; auto with p_lc.
  - apply lc_trm_abs with (L := L \u \{z}); auto.
    intros y Fr. rewrite <- p_subst_open_var; auto.
  - apply lc_trm_prod with (L := L \u \{z}); auto.
    intros y Fr. rewrite <- p_subst_open_var; auto.
Qed.

Lemma p_lc_rem : forall t, lc_trm t -> lc_trm [#t#].
Proof.
  intros t H. induction H; simpl; auto with p_lc.
  - apply lc_trm_abs with (L := L); auto.
    intros y Fr. specialize (H2 y Fr). rewrite rem_open in H2. simpl in H2. auto.
  - apply lc_trm_prod with (L := L); auto.
    intros y Fr. specialize (H2 y Fr). rewrite rem_open in H2. simpl in H2. auto.
Qed.

Lemma p_notin_open_rec : forall t k y z,
  z \notin fv_trm t -> z <> y -> z \notin fv_trm (open_trm_wrt_trm_rec k (trm_var_f y) t).
Proof.
  induction t; intros k y z H1 H2; simpl in *; auto;
    repeat rewrite notin_union in *; try (intuition; fail).
  - case_if; simpl; auto.
Qed.

Lemma p_fv_open : forall t y D, fv_trm t \c D -> y \in D -> fv_trm (t ^ y) \c D.
Proof.
  intros t y D H1 H2 z Hz.
  destruct (classicT (z \in fv_trm t)) as [Ht|Ht]; auto.
  destruct (classicT (z = y)) as [Hy|Hy]; [subst; auto|].
  exfalso. eapply p_notin_open_rec in Ht; [|exact Hy]. unfold open_trm_wrt_trm in Hz. eapply Ht. exact Hz.
Qed.

Lemma p_rem_not_anno : forall t e A, [#t#] <> trm_anno e A.
Proof.
  induction t; intros e A; simpl; try discriminate. apply IHt1.
Qed.

Fixpoint p_size (t : trm) : nat :=
  match t with
  | trm_app a b => S (p_size a + p_size b)
  | trm_abs a b c => S (p_size a + p_size b + p_size c)
  | trm_prod a b c => S (p_size a + p_size b + p_size c)
  | trm_castup a b => S (p_size a + p_size b)
  | trm_castdn a => S (p_size a)
  | trm_anno a b => S (p_size a + p_size b)
  | _ => 1
  end.

Lemma p_size_open_rec : forall t k y, p_size (open_trm_wrt_trm_rec k (trm_var_f y) t) = p_size t.
Proof.
  induction t; intros; simpl; auto; try (rewrite IHt1, IHt2; try rewrite IHt3; auto; fail).
  - case_if; auto.
Qed.

Lemma p_size_open : forall t y, p_size (t ^ y) = p_size t.
Proof. intros. apply p_size_open_rec. Qed.

(* ---------- dsub_ok ---------- *)
Lemma dsub_ok : forall G a b, dsub G a b -> ok G.
Proof. intros G a b H. induction H; auto. Qed.

(* ---------- dsub_weaken ---------- *)
Lemma p_weaken_gen : forall Gam a b, dsub Gam a b -> forall E F G,
  Gam = E & G -> ok (E & F & G) -> dsub (E & F & G) a b.
Proof.
  intros Gam a b H. induction H; intros E F G0 Heq Hok; subst.
  - apply dsub_star; auto.
  - eapply dsub_var_refl with (e:=e) (A:=A); auto. apply binds_weaken; auto.
  - eapply dsub_var_trans; [apply binds_weaken; eauto | eauto].
  - apply dsub_top; auto.
  - apply dsub_lam with (L := L \u dom (E & F & G0)); auto.
    intros x Fr. 
    assert (Hx : x \notin dom (E & F & G0)) by auto.
    rewrite <- concat_assoc.
    apply (H1 x); [auto | rewrite concat_assoc; reflexivity |].
    rewrite concat_assoc. apply ok_push; auto.
  - apply dsub_app; auto.
  - apply dsub_pi with (L := L \u dom (E & F & G0)); auto.
    intros x Fr.
    assert (Hx : x \notin dom (E & F & G0)) by auto.
    rewrite <- concat_assoc.
    apply (H1 x); [auto | rewrite concat_assoc; reflexivity |].
    rewrite concat_assoc. apply ok_push; auto.
  - apply dsub_castup; auto.
  - apply dsub_castdn; auto.
Qed.

Lemma dsub_weaken : forall E F G a b,
  dsub (E & G) a b -> ok (E & F & G) -> dsub (E & F & G) a b.
Proof. intros. eapply p_weaken_gen; eauto. Qed.

Lemma p_weaken_r : forall E F a b, dsub E a b -> ok (E & F) -> dsub (E & F) a b.
Proof.
  intros. assert (dsub (E & empty) a b) by (rewrite concat_empty_r; auto).
  assert (ok (E & F & empty)) by (rewrite concat_empty_r; auto).
  rewrite <- (concat_empty_r (E & F)). eapply dsub_weaken; eauto.
Qed.


(* ---------- env helpers ---------- *)
Lemma p_dom_binds : forall G y, y \in dom G -> exists v, binds y v G.
Proof.
  induction G using env_ind; intros y Hy.
  - rewrite dom_empty in Hy. rewrite in_empty in Hy. contradiction.
  - rewrite dom_push in Hy. rewrite in_union in Hy.
    destruct Hy as [Hy|Hy].
    + rewrite in_singleton in Hy. subst. exists v. apply binds_push_eq.
    + destruct (IHG _ Hy) as [w Hw].
      destruct (classicT (y = x)) as [->|Hne].
      * exists v. apply binds_push_eq.
      * exists w. apply binds_push_neq; auto.
Qed.

Lemma p_binds_map_inv : forall (f : binding -> binding) G y w,
  binds y w (map f G) -> exists w', w = f w' /\ binds y w' G.
Proof.
  intros f. induction G using env_ind; intros y w Hb.
  - rewrite map_empty in Hb. exfalso. eapply binds_empty_inv; eauto.
  - rewrite map_push in Hb. apply binds_push_inv in Hb.
    destruct Hb as [[-> ->]|[Hne Hb]].
    + exists v. split; auto.
    + destruct (IHG _ _ Hb) as [v' [-> Hb']]. exists v'. split; auto.
Qed.

Lemma p_fv_env_push : forall G y b, fv_env (G & y ~ b) = fv_bind b \u fv_env G.
Proof. intros. rewrite concat_def, single_def. simpl. reflexivity. Qed.

Lemma p_binds_fv : forall G y e A, binds y (bind_sub e A) G ->
  fv_trm e \c fv_env G /\ fv_trm A \c fv_env G.
Proof.
  induction G using env_ind; intros y0 e A Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - rewrite p_fv_env_push. apply binds_push_inv in Hb.
    destruct Hb as [[-> Hv]|[Hne Hb]].
    + inversion Hv; subst; simpl. split; intros z Hz; rewrite in_union; left; rewrite in_union; auto.
    + destruct (IHG _ _ _ Hb) as [H1 H2]. split; intros z Hz; rewrite in_union; auto.
Qed.

Lemma p_lc_env_push : forall G y e A, lc_env G -> lc_trm e -> lc_trm A ->
  lc_env (G & y ~ bind_sub e A).
Proof.
  intros G y e A H He HA z e' A' Hb. apply binds_push_inv in Hb.
  destruct Hb as [[-> Hv]|[Hne Hb]].
  - inversion Hv; subst; auto.
  - eapply H; eauto.
Qed.


Lemma p_lc_env_subst : forall G1 x e3 B G2 u,
  lc_env (G1 & x ~ bind_sub e3 B & G2) -> ok (G1 & x ~ bind_sub e3 B & G2) -> lc_trm u ->
  lc_env (G1 & subst_env x u G2).
Proof.
  intros G1 x e3 B G2 u Hlc Hok Hu y e A Hb.
  apply binds_concat_inv in Hb. destruct Hb as [Hb|[Hn Hb]].
  - unfold subst_env in Hb. apply p_binds_map_inv in Hb.
    destruct Hb as [[e' A'] [Hv Hb']]. simpl in Hv. inversion Hv; subst.
    assert (Hb2 : binds y (bind_sub e' A') (G1 & x ~ bind_sub e3 B & G2)) by (apply binds_concat_right; auto).
    destruct (Hlc _ _ _ Hb2) as [H1 H2]. split; apply p_lc_subst; auto.
  - assert (Hxn : x # G1) by (eapply ok_middle_inv_l; eauto).
    assert (Hb2 : binds y (bind_sub e A) (G1 & x ~ bind_sub e3 B & G2)).
    { apply binds_concat_left.
      - apply binds_concat_left; auto.
        destruct (classicT (y = x)) as [->|Hne].
        + exfalso. eapply binds_fresh_inv; eauto.
        + rewrite dom_single. rewrite notin_singleton. auto.
      - unfold subst_env in Hn. rewrite dom_map in Hn. auto. }
    eapply Hlc; eauto.
Qed.

(* ---------- dsub_refl ---------- *)
Lemma p_sub_union : forall (a b D : vars), a \u b \c D -> a \c D /\ b \c D.
Proof. intros a b D Hab; split; intros z Hz; apply Hab; rewrite in_union; auto. Qed.

Lemma p_dom_push_in : forall (G : env) y (b : binding), y \in dom (G & y ~ b).
Proof. intros. rewrite dom_push. rewrite in_union. left. apply in_singleton_self. Qed.

Lemma p_dom_push_sub : forall (G : env) y (b : binding), dom G \c dom (G & y ~ b).
Proof. intros G y b z Hz. rewrite dom_push. rewrite in_union. auto. Qed.

Lemma p_refl_gen : forall t, lc_trm t -> forall G,
  ok G -> anno_free t -> fv_trm t \c dom G -> dsub G t t.
Proof.
  intros t H. induction H; intros G0 Hok Haf Hfv; unfold anno_free in Haf; simpl in Haf, Hfv.
  - assert (Hx : x5 \in dom G0) by (apply Hfv; apply in_singleton_self).
    destruct (p_dom_binds Hx) as [[e A] Hb].
    eapply dsub_var_refl; eauto.
  - apply dsub_star; auto.
  - apply dsub_top; auto with p_lc.
  - inversion Haf as [[Ha Hb]]. apply p_sub_union in Hfv. destruct Hfv as [Hf1 Hf2].
    rewrite Ha, Hb. apply dsub_app; [auto | apply IHlc_trm1; auto].
  - inversion Haf as [[Ha Hb Hc]]. apply p_sub_union in Hfv. destruct Hfv as [Hf1 Hf23].
    apply p_sub_union in Hf23. destruct Hf23 as [Hf2 Hf3].
    rewrite Ha, Hb, Hc.
    apply dsub_lam with (L := L \u dom G0); auto.
    intros y Fr.
    assert (Hy : y \notin dom G0) by auto.
    apply (H2 y); [auto | apply ok_push; auto | | ].
    + unfold anno_free. unfold open_trm_wrt_trm in *. rewrite rem_open_rec. simpl.
      rewrite Hc. auto.
    + apply p_fv_open.
      * intros z Hz. apply p_dom_push_sub. auto.
      * apply p_dom_push_in.
  - inversion Haf as [[Ha Hb Hc]]. apply p_sub_union in Hfv. destruct Hfv as [Hf1 Hf23].
    apply p_sub_union in Hf23. destruct Hf23 as [Hf2 Hf3].
    rewrite Ha, Hb, Hc.
    apply dsub_pi with (L := L \u dom G0).
    + apply IHlc_trm2; auto.
    + intros y Fr.
      assert (Hy : y \notin dom G0) by auto.
      apply (H2 y); [auto | apply ok_push; auto | | ].
      * unfold anno_free. unfold open_trm_wrt_trm in *. rewrite rem_open_rec. simpl.
        rewrite Hc. auto.
      * apply p_fv_open.
        -- intros z Hz. apply p_dom_push_sub. auto.
        -- apply p_dom_push_in.
  - inversion Haf as [[Ha Hb]]. apply p_sub_union in Hfv. destruct Hfv as [Hf1 Hf2].
    rewrite Ha, Hb. apply dsub_castup; [auto | apply IHlc_trm2; auto].
  - inversion Haf as [Ha]. rewrite Ha. apply dsub_castdn. apply IHlc_trm; auto.
  - exfalso. eapply p_rem_not_anno; eauto.
Qed.

Lemma dsub_refl : forall G t,
  ok G -> lc_trm t -> anno_free t -> fv_trm t \c dom G -> dsub G t t.
Proof. intros. apply p_refl_gen; auto. Qed.

(* ---------- retyping a binding (dsub only looks at bound values) ---------- *)
Lemma p_binds_retype : forall E y e A A' F x e1 A1,
  binds x (bind_sub e1 A1) (E & y ~ bind_sub e A & F) ->
  exists A2, binds x (bind_sub e1 A2) (E & y ~ bind_sub e A' & F).
Proof.
  intros E y e A A' F x e1 A1 Hb.
  apply binds_middle_inv in Hb. destruct Hb as [Hb|[[Hn [-> Hv]]|[Hn [Hne Hb]]]].
  - exists A1. apply binds_concat_right; auto.
  - inversion Hv; subst. exists A'. apply binds_middle_eq; auto.
  - exists A1. apply binds_concat_left; auto.
Qed.

Lemma p_retype_gen : forall Gam a b, dsub Gam a b -> forall E y e A A' F,
  Gam = E & y ~ bind_sub e A & F -> dsub (E & y ~ bind_sub e A' & F) a b.
Proof.
  intros Gam a b H. induction H; intros E y0 e0 A0 A' F Heq; subst.
  - apply dsub_star. eapply ok_middle_change; eauto.
  - destruct (p_binds_retype A' H0) as [A2 Hb].
    eapply dsub_var_refl; eauto. eapply ok_middle_change; eauto.
  - destruct (p_binds_retype A' H) as [A2 Hb].
    eapply dsub_var_trans; eauto.
  - apply dsub_top; auto. eapply ok_middle_change; eauto.
  - apply dsub_lam with (L := L); auto.
    + eapply ok_middle_change; eauto.
    + intros x Fr. rewrite <- concat_assoc.
      apply (H1 x Fr E y0 e0 A0 A' (F & x ~ bind_sub [#e3#] [#A#])).
      rewrite concat_assoc. auto.
  - apply dsub_app; auto. eapply IHdsub; reflexivity.
  - apply dsub_pi with (L := L); [eapply IHdsub; reflexivity|].
    intros x Fr. rewrite <- concat_assoc.
    apply (H1 x Fr E y0 e0 A0 A' (F & x ~ bind_sub [#e#] [#C#])).
    rewrite concat_assoc. auto.
  - apply dsub_castup; auto. eapply IHdsub; reflexivity.
  - apply dsub_castdn; auto. eapply IHdsub; reflexivity.
Qed.

Lemma p_retype : forall G y e A A' a b,
  dsub (G & y ~ bind_sub e A) a b -> dsub (G & y ~ bind_sub e A') a b.
Proof.
  intros. assert (dsub (G & y ~ bind_sub e A & empty) a b) by (rewrite concat_empty_r; auto).
  rewrite <- (concat_empty_r (G & y ~ bind_sub e A')).
  eapply p_retype_gen; [exact H0 | reflexivity].
Qed.

(* ---------- dsub_trans ---------- *)
Lemma p_size_pos : forall t, 1 <= p_size t.
Proof. destruct t; simpl; lia. Qed.

Lemma p_trans_main : forall n G a b c, p_size b <= n ->
  dsub G a b -> dsub G b c -> lc_trm a -> lc_trm c -> lc_env G -> dsub G a c.
Proof.
  induction n; intros G a b c Hsz d1.
  - pose proof (p_size_pos b). lia.
  - revert c Hsz. induction d1; intros c Hsz d2 la lcc lenv.
    + exact d2.
    + exact d2.
    + eapply dsub_var_trans; [eauto|].
      destruct (lenv _ _ _ H) as [lce1 _].
      eapply IHd1; eauto.
    + inversion d2; subst. apply dsub_top; auto.
    + inversion d2; subst.
      * apply dsub_top; auto.
      * inversion la; subst. inversion lcc; subst.
        apply dsub_lam with (L := L \u L0 \u L1 \u L2 \u dom G); auto.
        intros x Fr.
        assert (Hx : x \notin dom G) by auto.
        simpl in Hsz.
        eapply (IHn (G & x ~ bind_sub [#e3#] [#A#]) (e1 ^ x) (e2 ^ x) (e4 ^ x)).
        -- rewrite p_size_open. lia.
        -- apply H0; auto.
        -- apply H8; auto.
        -- apply H9; auto.
        -- apply H12; auto.
        -- apply p_lc_env_push; auto; apply p_lc_rem; auto.
    + inversion d2; subst.
      * apply dsub_top; auto.
      * inversion la; subst. inversion lcc; subst.
        apply dsub_app; auto.
        apply IHd1; auto. simpl in Hsz. lia.
    + inversion d2; subst.
      * apply dsub_top; auto.
      * inversion la; subst. inversion lcc; subst.
        apply dsub_pi with (L := L \u L0 \u L1 \u L2 \u dom G).
        -- simpl in Hsz. eapply (IHn G C0 C A); auto. lia.
        -- intros x Fr.
           assert (Hx : x \notin dom G) by auto.
           simpl in Hsz.
           eapply (IHn (G & x ~ bind_sub [#e#] [#C0#]) (B ^ x) (D ^ x) (D0 ^ x)).
           ++ rewrite p_size_open. lia.
           ++ apply p_retype with (A := [#C#]). apply H; auto.
           ++ apply H7; auto.
           ++ apply H8; auto.
           ++ apply H11; auto.
           ++ apply p_lc_env_push; auto; apply p_lc_rem; auto.
    + inversion d2; subst.
      * apply dsub_top; auto.
      * inversion la; subst. inversion lcc; subst.
        apply dsub_castup; auto.
        apply IHd1; auto. simpl in Hsz. lia.
    + inversion d2; subst.
      * apply dsub_top; auto.
      * inversion la; subst. inversion lcc; subst.
        apply dsub_castdn; auto.
        apply IHd1; auto. simpl in Hsz. lia.
Qed.

Lemma dsub_trans : forall G a b c,
  dsub G a b -> dsub G b c -> lc_trm a -> lc_trm c -> lc_env G -> dsub G a c.
Proof. intros. eapply p_trans_main; eauto. Qed.

(* ---------- dsub_subst ---------- *)
Lemma p_subst_env_push : forall x u G2 y e A,
  subst_env x u (G2 & y ~ bind_sub e A) = subst_env x u G2 & y ~ bind_sub ([x ~> u] e) ([x ~> u] A).
Proof. intros. unfold subst_env. rewrite map_push. reflexivity. Qed.

Lemma p_dom_subst_env : forall x u G2, dom (subst_env x u G2) = dom G2.
Proof. intros. unfold subst_env. apply dom_map. Qed.

Lemma p_binds_subst : forall G1 x e3 B G2 u y e A,
  binds y (bind_sub e A) (G1 & x ~ bind_sub e3 B & G2) -> x \notin fv_env G1 -> y <> x ->
  binds y (bind_sub ([x ~> u] e) ([x ~> u] A)) (G1 & subst_env x u G2).
Proof.
  intros G1 x e3 B G2 u y e A Hb Hx Hne.
  apply binds_middle_inv in Hb. destruct Hb as [Hb|[[Hn [Heq Hv]]|[Hn [Hne' Hb]]]].
  - apply binds_concat_right. 
    change (bind_sub ([x ~> u] e) ([x ~> u] A)) with (subst_bind x u (bind_sub e A)).
    apply binds_map. auto.
  - congruence.
  - destruct (p_binds_fv Hb) as [F1 F2].
    rewrite subst_fresh; [|intro Hc; apply Hx; apply F1; auto].
    rewrite (subst_fresh A); [|intro Hc; apply Hx; apply F2; auto].
    apply binds_concat_left; auto.
    rewrite p_dom_subst_env. auto.
Qed.

Lemma p_lc_abs_inv : forall e A b, lc_trm (trm_abs e A b) ->
  lc_trm e /\ lc_trm A /\ exists L, forall y, y \notin L -> lc_trm (b ^ y).
Proof. intros e A b H. inversion H; subst. repeat split; auto. exists L; auto. Qed.

Lemma p_lc_prod_inv : forall e A b, lc_trm (trm_prod e A b) ->
  lc_trm e /\ lc_trm A /\ exists L, forall y, y \notin L -> lc_trm (b ^ y).
Proof. intros e A b H. inversion H; subst. repeat split; auto. exists L; auto. Qed.

Lemma p_rem_subst_u : forall x u t, anno_free u -> [# [x ~> u] t #] = [x ~> u] [#t#].
Proof. intros. rewrite rem_subst. unfold anno_free in H. rewrite H. reflexivity. Qed.

Lemma p_subst_gen : forall G1 x e3 B u Gam a b, dsub Gam a b ->
  forall G2, Gam = G1 & x ~ bind_sub e3 B & G2 ->
  lc_env Gam -> x \notin fv_env G1 -> x \notin fv_trm e3 ->
  lc_trm a -> lc_trm b -> lc_trm u -> anno_free u ->
  dsub G1 u e3 -> dsub G1 u u ->
  ok (G1 & subst_env x u G2) ->
  dsub (G1 & subst_env x u G2) ([x ~> u] a) ([x ~> u] b).
Proof.
  intros G1 x e3 B u Gam a b H.
  induction H; intros G2 HG lcenv Hx1 Hx2 lca lcb lcu afu Hue Huu Hok'; subst.
  - simpl. apply dsub_star; auto.
  - simpl. case_var.
    + apply p_weaken_r; auto.
    + eapply dsub_var_refl; auto.
      eapply p_binds_subst in H0; eauto.
  - simpl. case_var.
    + (* x = y *)
      assert (Hok : ok (G1 & x ~ bind_sub e3 B & G2)) by (eapply dsub_ok; eauto).
      assert (Heq : bind_sub e1 A = bind_sub e3 B) by (eapply binds_middle_eq_inv; eauto).
      inversion Heq; subst.
      destruct (lcenv _ _ _ H) as [lce1 _].
      specialize (IHdsub G2 eq_refl lcenv Hx1 Hx2 lce1 lcb lcu afu Hue Huu Hok').
      rewrite (@subst_fresh e3 x u Hx2) in IHdsub.
      eapply dsub_trans with (b := e3); auto.
      * apply p_weaken_r; auto.
      * apply p_lc_subst; auto.
      * eapply p_lc_env_subst; eauto.
    + destruct (lcenv _ _ _ H) as [lce1 _].
      specialize (IHdsub G2 eq_refl lcenv Hx1 Hx2 lce1 lcb lcu afu Hue Huu Hok').
      eapply dsub_var_trans; eauto.
      eapply p_binds_subst in H; eauto.
  - simpl. apply dsub_top; auto. apply p_lc_subst; auto.
  - simpl.
    destruct (p_lc_abs_inv lca) as [lc0 [lcA [La Hla]]].
    destruct (p_lc_abs_inv lcb) as [_ [_ [Lb Hlb]]].
    apply dsub_lam with (L := L \u La \u Lb \u \{x} \u dom (G1 & subst_env x u G2)); auto.
    intros y Fr.
    assert (Hyx : y <> x) by (intro; subst; notin_false).
    assert (Hy : y \notin dom (G1 & subst_env x u G2)) by auto.
    rewrite <- (@p_subst_open_var e1 y u x Hyx lcu).
    rewrite <- (@p_subst_open_var e2 y u x Hyx lcu).
    rewrite (@p_rem_subst_u x u e0 afu), (@p_rem_subst_u x u A afu).
    assert (IH := H1 y ltac:(auto) (G2 & y ~ bind_sub [#e0#] [#A#])).
    rewrite p_subst_env_push in IH. rewrite (concat_assoc G1 (subst_env x u G2)) in IH.
    apply IH; auto.
    + symmetry. apply concat_assoc.
    + apply p_lc_env_push; auto; apply p_lc_rem; auto.
  - simpl.
    inversion lca; subst. inversion lcb; subst.
    apply dsub_app; [apply p_lc_subst; auto|].
    apply IHdsub; auto.
  - simpl.
    destruct (p_lc_prod_inv lca) as [lc0 [lcA [La Hla]]].
    destruct (p_lc_prod_inv lcb) as [_ [lcC [Lb Hlb]]].
    apply dsub_pi with (L := L \u La \u Lb \u \{x} \u dom (G1 & subst_env x u G2)).
    + apply IHdsub; auto.
    + intros y Fr.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (Hy : y \notin dom (G1 & subst_env x u G2)) by auto.
      rewrite <- (@p_subst_open_var B0 y u x Hyx lcu).
      rewrite <- (@p_subst_open_var D y u x Hyx lcu).
      rewrite (@p_rem_subst_u x u e afu), (@p_rem_subst_u x u C afu).
      assert (IH := H1 y ltac:(auto) (G2 & y ~ bind_sub [#e#] [#C#])).
      rewrite p_subst_env_push in IH. rewrite (concat_assoc G1 (subst_env x u G2)) in IH.
      apply IH; auto.
      * symmetry. apply concat_assoc.
      * apply p_lc_env_push; auto; apply p_lc_rem; auto.
  - simpl.
    inversion lca; subst. inversion lcb; subst.
    apply dsub_castup; [apply p_lc_subst; auto|].
    apply IHdsub; auto.
  - simpl.
    inversion lca; subst. inversion lcb; subst.
    apply dsub_castdn.
    apply IHdsub; auto.
Qed.

Lemma dsub_subst : forall G1 G2 x e3 B u a b,
  dsub (G1 & x ~ bind_sub e3 B & G2) a b ->
  lc_env (G1 & x ~ bind_sub e3 B & G2) ->
  x \notin fv_env G1 -> x \notin fv_trm e3 ->
  lc_trm a -> lc_trm b -> lc_trm u -> anno_free u ->
  dsub G1 u e3 -> dsub G1 u u ->
  ok (G1 & subst_env x u G2) ->
  dsub (G1 & subst_env x u G2) ([x ~> u] a) ([x ~> u] b).
Proof. intros. eapply p_subst_gen; eauto. Qed.
(* ---- C ---- *)

Fixpoint close_trm_rec (k : nat) (z : var) (t : trm) {struct t} : trm :=
  match t with
  | trm_var_b i => trm_var_b i
  | trm_var_f x => If x = z then trm_var_b k else trm_var_f x
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_app a b => trm_app (close_trm_rec k z a) (close_trm_rec k z b)
  | trm_abs a b c => trm_abs (close_trm_rec k z a) (close_trm_rec k z b) (close_trm_rec (S k) z c)
  | trm_prod a b c => trm_prod (close_trm_rec k z a) (close_trm_rec k z b) (close_trm_rec (S k) z c)
  | trm_castup a b => trm_castup (close_trm_rec k z a) (close_trm_rec k z b)
  | trm_castdn a => trm_castdn (close_trm_rec k z a)
  | trm_anno a b => trm_anno (close_trm_rec k z a) (close_trm_rec k z b)
  end.
Definition close_trm (z : var) (t : trm) : trm := close_trm_rec 0 z t.

(* ---- bound-variable level predicate: all bound indices are < n ---- *)
Fixpoint c_lcn (n : nat) (t : trm) {struct t} : Prop :=
  match t with
  | trm_var_b i => i < n
  | trm_var_f x => True
  | trm_star => True
  | trm_top => True
  | trm_app a b => c_lcn n a /\ c_lcn n b
  | trm_abs a b c => c_lcn n a /\ c_lcn n b /\ c_lcn (S n) c
  | trm_prod a b c => c_lcn n a /\ c_lcn n b /\ c_lcn (S n) c
  | trm_castup a b => c_lcn n a /\ c_lcn n b
  | trm_castdn a => c_lcn n a
  | trm_anno a b => c_lcn n a /\ c_lcn n b
  end.

Fixpoint c_size (t : trm) : nat :=
  match t with
  | trm_app a b => S (c_size a + c_size b)
  | trm_abs a b c => S (c_size a + c_size b + c_size c)
  | trm_prod a b c => S (c_size a + c_size b + c_size c)
  | trm_castup a b => S (c_size a + c_size b)
  | trm_castdn a => S (c_size a)
  | trm_anno a b => S (c_size a + c_size b)
  | _ => 1
  end.

Lemma c_size_open : forall t k y, c_size (open_trm_wrt_trm_rec k (trm_var_f y) t) = c_size t.
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; fail);
  try (rewrite IHt; auto; fail).
  case_nat; simpl; auto.
Qed.

Lemma c_lcn_mono : forall t n, c_lcn n t -> c_lcn (S n) t.
Proof.
  induction t; intros; simpl in *; auto; try lia;
  try (destruct H as [? [? ?]]; auto; fail);
  try (destruct H; auto; fail).
Qed.

Lemma c_lcn_open_inv : forall t m k y, k <= m ->
  c_lcn m (open_trm_wrt_trm_rec k (trm_var_f y) t) -> c_lcn (S m) t.
Proof.
  induction t; intros m k y Hk H; simpl in *; auto.
  - case_nat; simpl in *; lia.
  - destruct H; split; eauto.
  - destruct H as [? [? ?]]; repeat split; eauto; eapply IHt3 with (k := S k); [lia|eauto].
  - destruct H as [? [? ?]]; repeat split; eauto; eapply IHt3 with (k := S k); [lia|eauto].
  - destruct H; split; eauto.
  - eauto.
  - destruct H; split; eauto.
Qed.

Lemma c_lcn_open : forall t u m, c_lcn (S m) t -> c_lcn m u ->
  c_lcn m (open_trm_wrt_trm_rec m u t).
Proof.
  induction t; intros u m H Hu; simpl in *; auto.
  1: (case_nat; simpl; auto; lia).
  all: try (destruct H as [? [? ?]]); try (destruct H); repeat split; eauto using c_lcn_mono.
Qed.

Lemma c_lc_lcn : forall t, lc_trm t -> forall n, c_lcn n t.
Proof.
  induction 1; intros n; simpl; auto.
  - destruct (var_fresh L) as [y Fr]. repeat split; auto.
    eapply c_lcn_open_inv with (k := 0) (y := y); [lia|]. apply H2; auto.
  - destruct (var_fresh L) as [y Fr]. repeat split; auto.
    eapply c_lcn_open_inv with (k := 0) (y := y); [lia|]. apply H2; auto.
Qed.

Lemma c_lcn_lc_aux : forall m t, c_size t <= m -> c_lcn 0 t -> lc_trm t.
Proof.
  induction m; intros t Hs H.
  - destruct t; simpl in Hs; lia.
  - destruct t; simpl in *; try lia.
    + constructor.
    + constructor.
    + constructor.
    + destruct H. constructor; eapply IHm; eauto; lia.
    + destruct H as [? [? ?]]. apply lc_trm_abs with (L := \{}).
      * eapply IHm; eauto; lia.
      * eapply IHm; eauto; lia.
      * intros x Fr. eapply IHm.
        -- unfold open_trm_wrt_trm. rewrite c_size_open. lia.
        -- unfold open_trm_wrt_trm. apply c_lcn_open; simpl; auto.
    + destruct H as [? [? ?]]. apply lc_trm_prod with (L := \{}).
      * eapply IHm; eauto; lia.
      * eapply IHm; eauto; lia.
      * intros x Fr. eapply IHm.
        -- unfold open_trm_wrt_trm. rewrite c_size_open. lia.
        -- unfold open_trm_wrt_trm. apply c_lcn_open; simpl; auto.
    + destruct H. constructor; eapply IHm; eauto; lia.
    + constructor. eapply IHm; eauto; lia.
    + destruct H. constructor; eapply IHm; eauto; lia.
Qed.

Lemma c_lcn_lc : forall t, c_lcn 0 t -> lc_trm t.
Proof. intros. eapply c_lcn_lc_aux; eauto. Qed.

Lemma c_lc_open : forall L B u, lc_trm u ->
  (forall x, x \notin L -> lc_trm (B ^ x)) -> lc_trm (B ^^ u).
Proof.
  intros L B u Hu H. destruct (var_fresh L) as [y Fr].
  apply c_lcn_lc. unfold open_trm_wrt_trm.
  apply c_lcn_open; [|apply c_lc_lcn; auto].
  eapply c_lcn_open_inv with (k := 0) (y := y); [lia|].
  apply c_lc_lcn. apply H; auto.
Qed.

(* ---- closing ---- *)
Lemma c_close_open_rec : forall t z k, c_lcn k t ->
  open_trm_wrt_trm_rec k (trm_var_f z) (close_trm_rec k z t) = t.
Proof.
  induction t; intros z k H; simpl in *; auto.
  - case_nat; auto. lia.
  - case_var; simpl; auto. case_nat; auto.
  - rewrite IHt1, IHt2; auto; tauto.
  - destruct H as [? [? ?]]. rewrite IHt1, IHt2, IHt3; auto.
  - destruct H as [? [? ?]]. rewrite IHt1, IHt2, IHt3; auto.
  - rewrite IHt1, IHt2; auto; tauto.
  - rewrite IHt; auto.
  - rewrite IHt1, IHt2; auto; tauto.
Qed.

Lemma close_open : forall z t, lc_trm t -> (close_trm z t) ^ z = t.
Proof.
  intros. unfold close_trm, open_trm_wrt_trm.
  apply c_close_open_rec. apply c_lc_lcn. auto.
Qed.

Lemma c_rem_close_rec : forall t z k, [# close_trm_rec k z t #] = close_trm_rec k z [#t#].
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; fail);
  try (rewrite IHt; auto; fail).
  case_var; simpl; auto.
Qed.

Lemma rem_close : forall z t, [# close_trm z t #] = close_trm z [#t#].
Proof. intros. apply c_rem_close_rec. Qed.

Lemma c_fv_close_rec : forall t z k, z \notin fv_trm (close_trm_rec k z t).
Proof.
  induction t; intros; simpl; auto;
  try (notin_simpl; auto; fail).
  case_var; simpl; auto.
Qed.

Lemma fv_close : forall z t, z \notin fv_trm (close_trm z t).
Proof. intros. apply c_fv_close_rec. Qed.

Lemma c_fv_close_sub_rec : forall t z k, fv_trm (close_trm_rec k z t) \c fv_trm t.
Proof.
  induction t; intros z k; simpl; intros y Hy; auto;
  repeat rewrite in_union in *;
  try (specialize (IHt1 z k y)); try (specialize (IHt2 z k y)); try (specialize (IHt3 (z) (S k) y));
  try (specialize (IHt z k y)); try tauto.
  - case_var; simpl in Hy; auto. rewrite in_empty in Hy; tauto.
Qed.

Lemma fv_close_sub : forall z t, fv_trm (close_trm z t) \c fv_trm t.
Proof. intros. apply c_fv_close_sub_rec. Qed.

(* substitution / opening *)
Lemma c_subst_intro_rec : forall t x u k, x \notin fv_trm t ->
  open_trm_wrt_trm_rec k u t = [x ~> u] (open_trm_wrt_trm_rec k (trm_var_f x) t).
Proof.
  induction t; intros; simpl in *; auto;
  try (rewrite <- IHt1; try rewrite <- IHt2; try rewrite <- IHt3; auto; notin_solve; fail);
  try (rewrite <- IHt; auto; fail).
  - case_nat; simpl; auto. case_var; auto.
  - case_var; try notin_false; auto.
Qed.

Lemma c_subst_intro : forall t x u, x \notin fv_trm t ->
  t ^^ u = [x ~> u] (t ^ x).
Proof. intros. unfold open_trm_wrt_trm. apply c_subst_intro_rec; auto. Qed.

(* renaming through closing *)
Lemma close_subst_var : forall z y t, lc_trm t -> (close_trm z t) ^ y = [z ~> trm_var_f y] t.
Proof.
  intros. pose proof (@c_subst_intro (close_trm z t) z (trm_var_f y) (@fv_close z t)) as E.
  unfold open_trm_wrt_trm in *. rewrite E. fold (open_trm_wrt_trm (close_trm z t) (trm_var_f z)).
  rewrite close_open; auto.
Qed.

Lemma c_close_exists : forall z t, lc_trm t ->
  exists c, c ^ z = t /\ [#c#] = close_trm z [#t#] /\ z \notin fv_trm c /\ fv_trm c \c fv_trm t.
Proof.
  intros. exists (close_trm z t). repeat split.
  - apply close_open; auto.
  - apply rem_close.
  - apply fv_close.
  - apply fv_close_sub.
Qed.

Lemma c_close_erase_open : forall z t, lc_trm t -> [# close_trm z t #] ^ z = [#t#].
Proof.
  intros. pose proof (close_open z H) as E. rewrite <- E at 2.
  rewrite rem_open. reflexivity.
Qed.
(* ---- R1 ---- *)

(* ------------------------------------------------------------------ *)
(* Term-level helpers (self-contained, prefix r1_) *)

Lemma r1_rem_lc : forall t, lc_trm t -> lc_trm [#t#].
Proof.
  intros t H. induction H; simpl; try (constructor; auto; fail).
  - apply lc_trm_abs with (L := L); auto.
    intros x Fr. specialize (H2 x Fr). rewrite rem_open in H2. simpl in H2. exact H2.
  - apply lc_trm_prod with (L := L); auto.
    intros x Fr. specialize (H2 x Fr). rewrite rem_open in H2. simpl in H2. exact H2.
  - assumption.
Qed.

Lemma r1_open_rec_lc_core : forall t j v i u,
  i <> j -> open_trm_wrt_trm_rec j v t = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v t) ->
  t = open_trm_wrt_trm_rec i u t.
Proof.
  induction t; intros j v i u Neq Eq; simpl in *;
    try (inversion Eq; f_equal; eauto; fail); auto.
  - case_nat; simpl in *; auto.
    case_nat; auto; congruence.
Qed.

Lemma r1_open_rec_lc : forall t, lc_trm t -> forall k u, open_trm_wrt_trm_rec k u t = t.
Proof.
  intros t H. induction H; intros k u; simpl; auto;
    try (rewrite IHlc_trm1; try rewrite IHlc_trm2; auto; fail);
    try (rewrite IHlc_trm; auto; fail).
  - destruct (var_fresh (L \u fv_trm e2)) as [y Fr].
    rewrite IHlc_trm1, IHlc_trm2.
    f_equal.
    pose proof (H2 y ltac:(notin_solve) (S k) u) as H3.
    unfold open_trm_wrt_trm in H3.
    symmetry. eapply r1_open_rec_lc_core with (j := 0) (v := trm_var_f y).
    + auto.
    + symmetry. exact H3.
  - destruct (var_fresh (L \u fv_trm B)) as [y Fr].
    rewrite IHlc_trm1, IHlc_trm2.
    f_equal.
    pose proof (H2 y ltac:(notin_solve) (S k) u) as H3.
    unfold open_trm_wrt_trm in H3.
    symmetry. eapply r1_open_rec_lc_core with (j := 0) (v := trm_var_f y).
    + auto.
    + symmetry. exact H3.
Qed.

Lemma r1_subst_open_rec : forall t w u z k, lc_trm u ->
  [z ~> u] (open_trm_wrt_trm_rec k w t) =
  open_trm_wrt_trm_rec k ([z ~> u] w) ([z ~> u] t).
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; fail);
  try (rewrite IHt; auto; fail).
  - case_nat; simpl; auto.
  - case_var; simpl; auto.
    rewrite r1_open_rec_lc; auto.
Qed.

Lemma r1_subst_open_var : forall t x y u, y <> x -> lc_trm u ->
  ([x ~> u] t) ^ y = [x ~> u] (t ^ y).
Proof.
  intros. unfold open_trm_wrt_trm. rewrite r1_subst_open_rec; auto.
  simpl. case_var; auto.
Qed.

Lemma r1_lc_subst : forall t x u, lc_trm t -> lc_trm u -> lc_trm ([x ~> u] t).
Proof.
  intros t x u H Hu. induction H; simpl; auto; try (constructor; auto; fail).
  - case_var; auto. constructor.
  - apply lc_trm_abs with (L := L \u \{x}); auto.
    intros y Fr. rewrite r1_subst_open_var; auto.
  - apply lc_trm_prod with (L := L \u \{x}); auto.
    intros y Fr. rewrite r1_subst_open_var; auto.
Qed.

Lemma r1_lc_open : forall B u L,
  (forall x, x \notin L -> lc_trm (B ^ x)) -> lc_trm u -> lc_trm (B ^^ u).
Proof.
  intros B u L H Hu.
  destruct (var_fresh (L \u fv_trm B)) as [x Fr].
  assert (B ^^ u = [x ~> u] (B ^ x)).
  { unfold open_trm_wrt_trm. rewrite r1_subst_open_rec; auto. simpl. case_var.
    rewrite subst_fresh; auto. }
  rewrite H0. apply r1_lc_subst; auto.
Qed.

Lemma r1_fv_open_rec_upper : forall t k u,
  fv_trm (open_trm_wrt_trm_rec k u t) \c fv_trm t \u fv_trm u.
Proof.
  induction t; intros k u y Hy; simpl in *.
  - case_nat; simpl in *; try rewrite in_empty in *; try tauto.
    rewrite in_union. tauto.
  - rewrite in_union. tauto.
  - rewrite in_union. tauto.
  - rewrite in_union. tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y); rewrite in_union in IHt1);
    try (specialize (IHt2 k u y); rewrite in_union in IHt2); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y); rewrite in_union in IHt1);
    try (specialize (IHt2 k u y); rewrite in_union in IHt2);
    try (specialize (IHt3 (S k) u y); rewrite in_union in IHt3); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y); rewrite in_union in IHt1);
    try (specialize (IHt2 k u y); rewrite in_union in IHt2);
    try (specialize (IHt3 (S k) u y); rewrite in_union in IHt3); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y); rewrite in_union in IHt1);
    try (specialize (IHt2 k u y); rewrite in_union in IHt2); tauto.
  - specialize (IHt k u y); rewrite in_union in IHt. rewrite in_union in *. tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y); rewrite in_union in IHt1);
    try (specialize (IHt2 k u y); rewrite in_union in IHt2); tauto.
Qed.

Lemma r1_fv_open_rec_lower : forall t k u,
  fv_trm t \c fv_trm (open_trm_wrt_trm_rec k u t).
Proof.
  induction t; intros k u y Hy; simpl in *; try (rewrite in_empty in Hy; tauto).
  - assumption.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y)); try (specialize (IHt2 k u y)); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y)); try (specialize (IHt2 k u y));
    try (specialize (IHt3 (S k) u y)); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y)); try (specialize (IHt2 k u y));
    try (specialize (IHt3 (S k) u y)); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y)); try (specialize (IHt2 k u y)); tauto.
  - specialize (IHt k u y); tauto.
  - repeat rewrite in_union in *.
    try (specialize (IHt1 k u y)); try (specialize (IHt2 k u y)); tauto.
Qed.

Lemma r1_rem_not_anno : forall t a b, [#t#] <> trm_anno a b.
Proof.
  induction t; intros a b; simpl; try discriminate; auto.
Qed.

Lemma r1_af_open_rec : forall B k x,
  [# open_trm_wrt_trm_rec k (trm_var_f x) B #] = open_trm_wrt_trm_rec k (trm_var_f x) B ->
  [#B#] = B.
Proof.
  induction B; intros k x H; simpl in H |- *; try reflexivity;
    try (injection H; intros; f_equal; eauto; fail).
  - apply r1_rem_not_anno in H. contradiction.
Qed.

Lemma r1_af_open : forall B x,
  anno_free (B ^ x) -> anno_free B.
Proof.
  intros B x H. unfold anno_free in *. unfold open_trm_wrt_trm in H.
  eapply r1_af_open_rec; eauto.
Qed.

Lemma r1_af_prod_inv : forall a b c, anno_free (trm_prod a b c) -> anno_free c.
Proof.
  unfold anno_free. simpl. intros a b c H. injection H. auto.
Qed.

Lemma r1_af_rem : forall t, anno_free [#t#].
Proof. intros. unfold anno_free. apply rem_idem. Qed.

Lemma r1_af_open_rem : forall C A, anno_free C -> anno_free (C ^^ [#A#]).
Proof.
  unfold anno_free. intros C A H. rewrite rem_open. rewrite H. rewrite rem_idem. reflexivity.
Qed.

Lemma r1_fv_open_upper : forall t u, fv_trm (t ^^ u) \c fv_trm t \u fv_trm u.
Proof. intros. apply r1_fv_open_rec_upper. Qed.

Lemma r1_fv_open_lower : forall t u, fv_trm t \c fv_trm (t ^^ u).
Proof. intros. apply r1_fv_open_rec_lower. Qed.

Lemma r1_fv_open_var : forall B x G,
  fv_trm (B ^ x) \c dom G \u \{x} -> x \notin fv_trm B -> fv_trm B \c dom G.
Proof.
  intros B x G H Fr y Hy.
  pose proof (r1_fv_open_lower B (trm_var_f x) Hy) as H1.
  pose proof (H y H1) as H2. rewrite in_union in H2.
  destruct H2 as [H2 | H2]; auto.
  rewrite in_singleton in H2. subst. contradiction.
Qed.

(* ------------------------------------------------------------------ *)
(* Mutual induction over dtyping / dwf *)

Scheme r1_dtyping_ind := Induction for dtyping Sort Prop
  with r1_dwf_ind := Induction for dwf Sort Prop.
Combined Scheme r1_dtyping_mut from r1_dtyping_ind, r1_dwf_ind.

Definition r1_bind_facts (G : env) : Prop :=
  forall y e A, binds y (bind_sub e A) G ->
    anno_free e /\ anno_free A /\ lc_trm e /\ lc_trm A /\
    fv_trm e \c dom G /\ fv_trm A \c dom G.

Lemma r1_in_dom : forall G y b, binds y b G -> y \in dom G.
Proof. intros. eapply get_some_inv; eauto. Qed.

Lemma r1_lc_prod_inv : forall e A B, lc_trm (trm_prod e A B) ->
  lc_trm e /\ lc_trm A /\ exists L, forall x, x \notin L -> lc_trm (B ^ x).
Proof.
  intros e A B H. inversion H; subst. splits; auto. exists L. auto.
Qed.

Definition r1_wfinfo (G : env) : Prop := ok G /\ r1_bind_facts G.

Lemma r1_main :
  (forall d G e A, dtyping d G e A ->
     dwf G /\ r1_wfinfo G /\ lc_trm e /\ lc_trm A /\
     fv_trm e \c dom G /\ fv_trm A \c dom G /\ (d = inf -> anno_free A)) /\
  (forall G, dwf G -> r1_wfinfo G).
Proof.
  apply r1_dtyping_mut.
  - (* star *)
    intros G Hw Hwf. splits.
    + exact Hw.
    + exact Hwf.
    + constructor.
    + constructor.
    + intros y Hy. simpl in Hy. rewrite in_empty in Hy. contradiction.
    + intros y Hy. simpl in Hy. rewrite in_empty in Hy. contradiction.
    + intros _. reflexivity.
  - (* var *)
    intros e G x A Hw Hwf Hbind.
    destruct Hwf as [Hok Hb].
    destruct (Hb _ _ _ Hbind) as (? & ? & ? & ? & ? & ?).
    splits.
    + exact Hw.
    + split; assumption.
    + constructor.
    + assumption.
    + intros y Hy. simpl in Hy. rewrite in_singleton in Hy. subst.
      eapply r1_in_dom; eauto.
    + assumption.
    + intros _. assumption.
  - (* top *)
    intros G A Hty (Hw & Hok & H1 & H2 & H3 & H4 & H5).
    splits.
    + exact Hw.
    + exact Hok.
    + constructor.
    + exact H1.
    + intros y Hy. simpl in Hy. rewrite in_empty in Hy. contradiction.
    + exact H3.
    + intros Hd. discriminate.
  - (* lam *)
    intros L G e1 e2 A B Hty1 (Hw & Hok & H1 & H2 & H3 & H4 & H5)
      Hty2 (_ & _ & H6 & H7 & H8 & H9 & H10) Hty3 IH.
    destruct (var_fresh (L \u dom G \u fv_trm e2 \u fv_trm B)) as [x Fr].
    destruct (IH x ltac:(notin_solve)) as (Hw3 & Hok3 & H11 & H12 & H13 & H14 & H15).
    assert (Hfv2 : fv_trm e2 \c dom G).
    { apply r1_fv_open_var with (x := x); auto.
      rewrite dom_concat, dom_single in H13. auto. }
    assert (HfvB : fv_trm B \c dom G).
    { apply r1_fv_open_var with (x := x); auto.
      rewrite dom_concat, dom_single in H14. auto. }
    splits.
    + exact Hw.
    + exact Hok.
    + apply lc_trm_abs with (L := L); auto.
      intros z Hz. destruct (IH z Hz) as (_ & _ & ?  & _). auto.
    + apply lc_trm_prod with (L := L).
      * apply r1_rem_lc; auto.
      * apply r1_rem_lc; auto.
      * intros z Hz. destruct (IH z Hz) as (_ & _ & _ & ?  & _). auto.
    + intros y Hy. simpl in Hy. repeat rewrite in_union in Hy.
      destruct Hy as [Hy | [Hy | Hy]].
      * exact (H3 y Hy).
      * exact (H8 y Hy).
      * exact (Hfv2 y Hy).
    + intros y Hy. simpl in Hy. repeat rewrite in_union in Hy.
      destruct Hy as [Hy | [Hy | Hy]].
      * exact (H3 y (fv_rem e1 Hy)).
      * exact (H8 y (fv_rem A Hy)).
      * exact (HfvB y Hy).
    + intros _. unfold anno_free. simpl.
      rewrite rem_idem, rem_idem.
      assert (Hf : anno_free B).
      { apply r1_af_open with (x := x). apply H15. reflexivity. }
      unfold anno_free in Hf. rewrite Hf. reflexivity.
  - (* app *)
    intros e3 G e A B C Hty1 (Hw & Hwf & L1 & L2 & F1 & F2 & _) Hsub
      Hty2 (_ & _ & M1 & M2 & G1 & G2 & AF).
    destruct (r1_lc_prod_inv M2) as (N1 & N2 & L & N3).
    splits.
    + exact Hw.
    + exact Hwf.
    + constructor; assumption.
    + apply r1_lc_open with (L := L); auto. apply r1_rem_lc; auto.
    + intros y Hy. simpl in Hy. rewrite in_union in Hy.
      destruct Hy as [Hy | Hy]; [exact (G1 y Hy) | exact (F1 y Hy)].
    + intros y Hy. pose proof (r1_fv_open_upper C _ Hy) as Hy'.
      rewrite in_union in Hy'. destruct Hy' as [Hy' | Hy'].
      * apply (G2 y). simpl. repeat rewrite in_union. tauto.
      * exact (F1 y (fv_rem A Hy')).
    + intros _. apply r1_af_open_rem. eapply r1_af_prod_inv. apply AF. reflexivity.
  - (* pi *)
    intros L G e A B Hty1 (Hw & Hwf & H1 & H2 & H3 & H4 & H5)
      Hty2 (_ & _ & H6 & H7 & H8 & H9 & H10) Hty3 IH.
    destruct (var_fresh (L \u dom G \u fv_trm B)) as [x Fr].
    destruct (IH x ltac:(notin_solve)) as (Hw3 & Hok3 & H11 & H12 & H13 & H14 & H15).
    assert (HfvB : fv_trm B \c dom G).
    { apply r1_fv_open_var with (x := x); auto.
      rewrite dom_concat, dom_single in H13. auto. }
    splits.
    + exact Hw.
    + exact Hwf.
    + apply lc_trm_prod with (L := L); auto.
      intros z Hz. destruct (IH z Hz) as (_ & _ & ?  & _). auto.
    + constructor.
    + intros y Hy. simpl in Hy. repeat rewrite in_union in Hy.
      destruct Hy as [Hy | [Hy | Hy]].
      * exact (H3 y Hy).
      * exact (H8 y Hy).
      * exact (HfvB y Hy).
    + intros y Hy. simpl in Hy. rewrite in_empty in Hy. contradiction.
    + intros _. reflexivity.
  - (* castup *)
    intros G e A B Hty1 (Hw & Hwf & H1 & H2 & H3 & H4 & _)
      Hty2 (_ & _ & H5 & H6 & H7 & H8 & _) Hred.
    splits.
    + exact Hw.
    + exact Hwf.
    + constructor; assumption.
    + apply r1_rem_lc; auto.
    + intros y Hy. simpl in Hy. rewrite in_union in Hy.
      destruct Hy as [Hy | Hy]; [exact (H3 y Hy) | exact (H7 y Hy)].
    + intros y Hy. exact (H3 y (fv_rem B Hy)).
    + intros _. apply r1_af_rem.
  - (* castdn *)
    intros G e A B Hty1 (Hw & Hwf & H1 & H2 & H3 & H4 & _)
      Hty2 (_ & _ & H5 & H6 & H7 & H8 & _) Hred.
    splits.
    + exact Hw.
    + exact Hwf.
    + constructor; assumption.
    + assumption.
    + intros y Hy. simpl in Hy. exact (H7 y Hy).
    + assumption.
    + intros Hd. discriminate.
  - (* anno *)
    intros G e A Hty1 (Hw & Hwf & H1 & H2 & H3 & H4 & _)
      Hty2 (_ & _ & H5 & H6 & H7 & H8 & _).
    splits.
    + exact Hw.
    + exact Hwf.
    + constructor; assumption.
    + apply r1_rem_lc; auto.
    + intros y Hy. simpl in Hy. rewrite in_union in Hy.
      destruct Hy as [Hy | Hy]; [exact (H3 y Hy) | exact (H4 y Hy)].
    + intros y Hy. exact (H4 y (fv_rem A Hy)).
    + intros _. apply r1_af_rem.
  - (* sub *)
    intros A G e B Hty1 (Hw & Hwf & H1 & H2 & H3 & H4 & _) Hsub
      Hty2 (_ & _ & H5 & H6 & H7 & H8 & _).
    splits; try assumption. intros Hd. discriminate.
  - (* chk *)
    intros G e A Hty (Hw & Hwf & H1 & H2 & H3 & H4 & _).
    splits; try assumption. intros Hd. discriminate.
  - (* wf nil *)
    split.
    + constructor.
    + intros y e A Hb. apply binds_empty_inv in Hb. contradiction.
  - (* wf cons *)
    intros G x e A Hfr Hty1 (Hw & [Hok Hb] & L1 & L2 & F1 & F2 & _)
      Hty2 (_ & _ & L3 & _ & F3 & _ & _).
    split.
    + apply ok_push; auto.
    + intros y e' A' Hbind.
      apply binds_push_inv in Hbind.
      destruct Hbind as [[Hy Heq] | [Hy Hbind]].
      * injection Heq as E1 E2. subst e' A'.
        splits.
        -- apply r1_af_rem.
        -- apply r1_af_rem.
        -- apply r1_rem_lc; auto.
        -- assumption.
        -- intros z Hz. rewrite dom_concat, in_union. left. exact (F1 z (fv_rem e Hz)).
        -- intros z Hz. rewrite dom_concat, in_union. left. exact (F2 z Hz).
      * destruct (Hb _ _ _ Hbind) as (a1 & a2 & a3 & a4 & a5 & a6).
        splits; try assumption.
        -- intros z Hz. rewrite dom_concat, in_union. left. exact (a5 z Hz).
        -- intros z Hz. rewrite dom_concat, in_union. left. exact (a6 z Hz).
Qed.

(* ------------------------------------------------------------------ *)
(* Exported lemmas *)

Lemma dwf_ok : forall G, dwf G -> ok G.
Proof. intros G H. exact (proj1 (proj2 r1_main G H)). Qed.

Lemma dtyping_dwf : forall d G e A, dtyping d G e A -> dwf G.
Proof. intros d G e A H. exact (proj1 (proj1 r1_main d G e A H)). Qed.

Lemma dtyping_lc : forall d G e A, dtyping d G e A -> lc_trm e /\ lc_trm A.
Proof.
  intros d G e A H. destruct (proj1 r1_main d G e A H) as (_ & _ & ? & ? & _).
  auto.
Qed.

Lemma dtyping_fv : forall d G e A,
  dtyping d G e A -> fv_trm e \c dom G /\ fv_trm A \c dom G.
Proof.
  intros d G e A H. destruct (proj1 r1_main d G e A H) as (_ & _ & _ & _ & ? & ? & _).
  auto.
Qed.

Lemma dwf_binds : forall G y e A,
  dwf G -> binds y (bind_sub e A) G ->
  anno_free e /\ anno_free A /\ lc_trm e /\ lc_trm A /\
  fv_trm e \c dom G /\ fv_trm A \c dom G.
Proof.
  intros G y e A H Hb. exact (proj2 (proj2 r1_main G H) y e A Hb).
Qed.

Lemma dwf_lc_env : forall G, dwf G -> lc_env G.
Proof.
  intros G H y e A Hb. destruct (dwf_binds H Hb) as (_ & _ & ? & ? & _). auto.
Qed.

Lemma dtyping_inf_anno_free : forall G e A, dtyping inf G e A -> anno_free A.
Proof.
  intros G e A H. destruct (proj1 r1_main inf G e A H) as (_ & _ & _ & _ & _ & _ & H1).
  apply H1. reflexivity.
Qed.

Lemma r1_dwf_tail : forall G x b, dwf (G & x ~ b) -> dwf G.
Proof.
  intros G x b H. remember (G & x ~ b) as G0 eqn:E. destruct H.
  - exfalso. eapply empty_push_inv. exact E.
  - apply eq_push_inv in E. destruct E as (E1 & E2 & E3). subst.
    eapply dtyping_dwf; eauto.
Qed.

Lemma dwf_fv_env : forall G, dwf G -> fv_env G \c dom G.
Proof.
  induction G as [| [y b] G IH]; intros Hw.
  - intros z Hz. simpl in Hz. rewrite in_empty in Hz. contradiction.
  - assert (E : cons (y,b) G = G & y ~ b) by (rew_env_defs; reflexivity).
    rewrite E in Hw |- *.
    pose proof (r1_dwf_tail Hw) as Hw'.
    pose proof (IH Hw') as IH'.
    assert (Hbind : binds y b (G & y ~ b)) by apply binds_push_eq.
    destruct b as [e A].
    destruct (dwf_binds Hw Hbind) as (_ & _ & _ & _ & F1 & F2).
    intros z Hz. 
    replace (fv_env (G & y ~ bind_sub e A)) with (fv_bind (bind_sub e A) \u fv_env G) in Hz
      by (rew_env_defs; reflexivity).
    simpl in Hz. repeat rewrite in_union in Hz.
    destruct Hz as [[Hz | Hz] | Hz].
    + exact (F1 z Hz).
    + exact (F2 z Hz).
    + rewrite dom_concat, in_union. left. exact (IH' z Hz).
Qed.

(* ------------------------------------------------------------------ *)
(* Weakening *)

Lemma r1_weak :
  (forall d G0 e A, dtyping d G0 e A ->
     forall E G F, G0 = E & G -> dwf (E & F & G) -> dtyping d (E & F & G) e A) /\
  (forall G0, dwf G0 -> True).
Proof.
  apply r1_dtyping_mut; try (intros; exact I).
  - (* star *)
    intros G Hw _ E G' F Heq Hw'. constructor. exact Hw'.
  - (* var *)
    intros e G x A Hw _ Hb E G' F Heq Hw'. subst G.
    apply dtyping_var with (e := e); auto.
    apply binds_weaken; auto. apply dwf_ok; auto.
  - (* top *)
    intros G A Hty IH E G' F Heq Hw'. subst G.
    constructor. apply IH; auto.
  - (* lam *)
    intros L G e1 e2 A B Hty1 IH1 Hty2 IH2 Hty3 IH3 E G' F Heq Hw'. subst G.
    apply dtyping_lam with (L := L \u dom (E & F & G')).
    + apply IH1; auto.
    + apply IH2; auto.
    + intros x Fr.
      assert (Hx : x # (E & F & G')) by notin_solve.
      assert (Hwx : dwf (E & F & G' & x ~ bind_sub [#e1#] [#A#])).
      { apply dwf_cons; [exact Hx | apply IH1; auto | apply IH2; auto]. }
      assert (Hq := IH3 x ltac:(notin_solve) E (G' & x ~ bind_sub [#e1#] [#A#]) F).
      rewrite concat_assoc in Hq. rewrite concat_assoc in Hq.
      apply Hq; auto.
  - (* app *)
    intros e3 G e A B C Hty1 IH1 Hsub Hty2 IH2 E G' F Heq Hw'. subst G.
    eapply dtyping_app with (e3 := e3) (B := B).
    + apply IH1; auto.
    + apply dsub_weaken; auto. apply dwf_ok; auto.
    + apply IH2; auto.
  - (* pi *)
    intros L G e A B Hty1 IH1 Hty2 IH2 Hty3 IH3 E G' F Heq Hw'. subst G.
    apply dtyping_pi with (L := L \u dom (E & F & G')).
    + apply IH1; auto.
    + apply IH2; auto.
    + intros x Fr.
      assert (Hx : x # (E & F & G')) by notin_solve.
      assert (Hwx : dwf (E & F & G' & x ~ bind_sub [#e#] [#A#])).
      { apply dwf_cons; [exact Hx | apply IH1; auto | apply IH2; auto]. }
      assert (Hq := IH3 x ltac:(notin_solve) E (G' & x ~ bind_sub [#e#] [#A#]) F).
      rewrite concat_assoc in Hq. rewrite concat_assoc in Hq.
      apply Hq; auto.
  - (* castup *)
    intros G e A B Hty1 IH1 Hty2 IH2 Hred E G' F Heq Hw'. subst G.
    eapply dtyping_castup with (A := A).
    + apply IH1; auto.
    + apply IH2; auto.
    + exact Hred.
  - (* castdn *)
    intros G e A B Hty1 IH1 Hty2 IH2 Hred E G' F Heq Hw'. subst G.
    eapply dtyping_castdn with (A := A).
    + apply IH1; auto.
    + apply IH2; auto.
    + exact Hred.
  - (* anno *)
    intros G e A Hty1 IH1 Hty2 IH2 E G' F Heq Hw'. subst G.
    constructor.
    + apply IH1; auto.
    + apply IH2; auto.
  - (* sub *)
    intros A G e B Hty1 IH1 Hsub Hty2 IH2 E G' F Heq Hw'. subst G.
    eapply dtyping_sub with (A := A).
    + apply IH1; auto.
    + apply dsub_weaken; auto. apply dwf_ok; auto.
    + apply IH2; auto.
  - (* chk *)
    intros G e A Hty IH E G' F Heq Hw'. subst G.
    constructor. apply IH; auto.
Qed.

Lemma dtyping_weaken : forall d E F G e A,
  dtyping d (E & G) e A -> dwf (E & F & G) -> dtyping d (E & F & G) e A.
Proof.
  intros d E F G e A H Hw. exact (proj1 r1_weak d _ e A H E G F eq_refl Hw).
Qed.

Lemma r1_weak1 : forall d G x b e A,
  dtyping d G e A -> dwf (G & x ~ b) -> dtyping d (G & x ~ b) e A.
Proof.
  intros d G x b e A H Hw.
  pose proof (@dtyping_weaken d G (x ~ b) empty e A) as H1.
  repeat rewrite concat_empty_r in H1. apply H1; auto.
Qed.

Lemma r1_dwf_inv : forall G x b, dwf (G & x ~ b) ->
  exists e A, b = bind_sub [#e#] [#A#] /\ dtyping chk G A trm_star.
Proof.
  intros G x b H. remember (G & x ~ b) as G0 eqn:E. destruct H.
  - exfalso. eapply empty_push_inv. exact E.
  - apply eq_push_inv in E. destruct E as (E1 & E2 & E3). subst.
    eauto.
Qed.

Lemma dwf_binds_star : forall G y e A,
  dwf G -> binds y (bind_sub e A) G ->
  exists A', dtyping chk G A' trm_star /\ [#A'#] = A.
Proof.
  induction G as [| G y0 b0 IH] using env_ind; intros y e A Hw Hb.
  - exfalso. eapply binds_empty_inv. exact Hb.
  - pose proof (r1_dwf_tail Hw) as Hw'.
    apply binds_push_inv in Hb. destruct Hb as [[Hy Heq] | [Hy Hb]].
    + destruct (r1_dwf_inv Hw) as (e0 & A0 & Hb0 & Hty). rewrite Hb0 in Heq.
      injection Heq as E1 E2. subst A.
      exists A0. split; auto. apply r1_weak1; auto.
    + destruct (IH _ _ _ Hw' Hb) as (A' & Hty & Hr).
      exists A'. split; auto. apply r1_weak1; auto.
Qed.

Lemma r1_pi_inv_aux :
  (forall d G t T, dtyping d G t T -> forall e3 B C, [#t#] = trm_prod e3 B C ->
    exists e3' B' C' L,
      [#e3'#] = e3 /\ [#B'#] = B /\ [#C'#] = C /\
      dtyping chk G e3' B /\ dtyping chk G B' trm_star /\
      (forall x, x \notin L ->
         dtyping chk (G & x ~ bind_sub e3 B) (C' ^ x) trm_star)) /\
  (forall G, dwf G -> True).
Proof.
  apply r1_dtyping_mut; try (intros; exact I);
    try (intros; simpl in *; discriminate; fail).
  - (* pi *)
    intros L G e A B Hty1 _ Hty2 _ Hty3 _ e3 B0 C H.
    simpl in H. injection H as H1 H2 H3.
    exists e, A, B, L. subst. splits; auto.
  - (* anno *)
    intros G e A Hty1 IH1 Hty2 _ e3 B C H. simpl in H. exact (IH1 e3 B C H).
  - (* sub *)
    intros A G e B Hty1 IH1 Hsub Hty2 _ e3 B0 C H. exact (IH1 e3 B0 C H).
  - (* chk *)
    intros G e A Hty IH e3 B C H. exact (IH e3 B C H).
Qed.

Lemma dtyping_pi_inv : forall d G t T e3 B C,
  dtyping d G t T -> [#t#] = trm_prod e3 B C ->
  exists e3' B' C' L,
    [#e3'#] = e3 /\ [#B'#] = B /\ [#C'#] = C /\
    dtyping chk G e3' B /\ dtyping chk G B' trm_star /\
    (forall x, x \notin L ->
       dtyping chk (G & x ~ bind_sub e3 B) (C' ^ x) trm_star).
Proof.
  intros d G t T e3 B C H H1.
  exact (proj1 r1_pi_inv_aux d G t T H e3 B C H1).
Qed.
(* ---- Pl ---- *)

(* ---------- term-level helper lemmas (self-contained) ---------- *)

Lemma pl_open_rec_core : forall t j v i u,
  i <> j ->
  open_trm_wrt_trm_rec j v t = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v t) ->
  t = open_trm_wrt_trm_rec i u t.
Proof.
  induction t; intros j v i u Hij H; simpl in *; auto;
  try (inversion H; f_equal; eauto; fail).
  destruct (Peano_dec.eq_nat_dec i n).
  2: { rewrite If_r by auto. auto. }
  subst. destruct (Peano_dec.eq_nat_dec j n).
  - exfalso; apply Hij; congruence.
  - rewrite If_r in H by auto. simpl in H. rewrite If_l in H by auto. rewrite If_l by auto. auto.
Qed.

Lemma pl_lc_open_rec : forall t, lc_trm t -> forall k u, open_trm_wrt_trm_rec k u t = t.
Proof.
  intros t Ht. induction Ht; intros k u; simpl; auto.
  - rewrite IHHt1, IHHt2. auto.
  - destruct (var_fresh L) as [y Fr].
    rewrite IHHt1, IHHt2. f_equal.
    specialize (H0 y Fr (S k) u).
    unfold open_trm_wrt_trm in H0. simpl in H0.
    symmetry. eapply pl_open_rec_core with (j := 0) (v := trm_var_f y); [congruence | symmetry; exact H0].
  - destruct (var_fresh L) as [y Fr].
    rewrite IHHt1, IHHt2. f_equal.
    specialize (H0 y Fr (S k) u).
    unfold open_trm_wrt_trm in H0. simpl in H0.
    symmetry. eapply pl_open_rec_core with (j := 0) (v := trm_var_f y); [congruence | symmetry; exact H0].
  - rewrite IHHt1, IHHt2. auto.
  - rewrite IHHt. auto.
  - rewrite IHHt1, IHHt2. auto.
Qed.

Lemma pl_subst_open_rec : forall t w u z k, lc_trm u ->
  [z ~> u] (open_trm_wrt_trm_rec k w t) = open_trm_wrt_trm_rec k ([z ~> u] w) ([z ~> u] t).
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; fail);
  try (rewrite IHt; auto; fail).
  - case_nat; simpl; auto.
  - case_var; simpl; auto.
    rewrite pl_lc_open_rec; auto.
Qed.

Lemma pl_subst_open : forall t w u z, lc_trm u ->
  [z ~> u] (t ^^ w) = ([z ~> u] t) ^^ ([z ~> u] w).
Proof. intros. unfold open_trm_wrt_trm. apply pl_subst_open_rec; auto. Qed.

Lemma pl_subst_open_var : forall t y u z, y <> z -> lc_trm u ->
  ([z ~> u] t) ^ y = [z ~> u] (t ^ y).
Proof.
  intros. rewrite pl_subst_open; auto. simpl. case_var. auto.
Qed.

Lemma pl_lc_subst : forall t z u, lc_trm t -> lc_trm u -> lc_trm ([z ~> u] t).
Proof.
  intros t z u Ht Hu. induction Ht; simpl.
  - case_var; try assumption; constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply lc_trm_abs with (L := L \u \{z}); auto.
    intros y Fry. rewrite pl_subst_open_var; auto.
  - apply lc_trm_prod with (L := L \u \{z}); auto.
    intros y Fry. rewrite pl_subst_open_var; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma pl_lc_rem : forall t, lc_trm t -> lc_trm [#t#].
Proof.
  intros t Ht.
  induction Ht as [ x | | | e1 e2 H1 I1 H2 I2
    | L e1 A e2 H1 I1 H2 I2 H3 I3 | L e1 A e2 H1 I1 H2 I2 H3 I3
    | A e H1 I1 H2 I2 | e H1 I1 | e A H1 I1 H2 I2 ]; simpl.
  - constructor.
  - constructor.
  - constructor.
  - constructor; auto.
  - apply lc_trm_abs with (L := L); auto.
    intros y Fry. specialize (I3 y Fry).
    rewrite rem_open in I3. simpl in I3. exact I3.
  - apply lc_trm_prod with (L := L); auto.
    intros y Fry. specialize (I3 y Fry).
    rewrite rem_open in I3. simpl in I3. exact I3.
  - constructor; auto.
  - constructor; auto.
  - auto.
Qed.

Lemma pl_subst_rem : forall u x t, anno_free u -> [x ~> u] [#t#] = [# [x ~> u] t #].
Proof.
  intros. rewrite rem_subst. unfold anno_free in H. rewrite H. auto.
Qed.

Lemma pl_reduct_subst : forall t t', reduct t t' -> forall x u, lc_trm u ->
  reduct ([x ~> u] t) ([x ~> u] t').
Proof.
  intros t t' H. induction H; intros x u Hu; simpl.
  - rewrite pl_subst_open; auto.
    apply reduct_beta; auto using pl_lc_subst.
    change (lc_trm ([x ~> u] (trm_abs e3 A e1))). apply pl_lc_subst; auto.
  - apply reduct_app; auto using pl_lc_subst.
  - apply reduct_castdn; auto.
  - apply reduct_castelim; auto using pl_lc_subst.
Qed.

(* ---------- environment helper lemmas ---------- *)

Scheme pl_dtyping_ind := Induction for dtyping Sort Prop
  with pl_dwf_ind := Induction for dwf Sort Prop.
Combined Scheme pl_dtd_mutind from pl_dtyping_ind, pl_dwf_ind.

Lemma pl_dwf_push_inv : forall G y e3 B,
  dwf (G & y ~ bind_sub e3 B) ->
  y # G /\ dwf G /\ fv_trm e3 \c dom G /\ fv_trm B \c dom G.
Proof.
  intros G y e3 B H.
  remember (G & y ~ bind_sub e3 B) as G' eqn:HG.
  destruct H.
  - exfalso. eapply empty_push_inv. exact HG.
  - apply eq_push_inv in HG. destruct HG as [? [Hb ?]]. subst.
    injection Hb; intros; subst.
    repeat split; auto.
    + eapply dtyping_dwf; eauto.
    + intros z Hz. apply (proj1 (dtyping_fv H0)). apply fv_rem; auto.
    + exact (proj2 (dtyping_fv H0)).
Qed.

Lemma pl_dwf_prefix : forall F E, dwf (E & F) -> dwf E.
Proof.
  intros F. induction F using env_ind; intros E H.
  - rewrite concat_empty_r in H. auto.
  - rewrite concat_assoc in H. destruct v.
    apply IHF. destruct (pl_dwf_push_inv H) as [_ [? _]]. auto.
Qed.

Lemma pl_subst_env_push : forall x u G2 y e A,
  subst_env x u (G2 & y ~ bind_sub e A) =
  subst_env x u G2 & y ~ bind_sub ([x ~> u] e) ([x ~> u] A).
Proof.
  intros. unfold subst_env. rewrite map_concat, map_single. reflexivity.
Qed.

Lemma pl_dsub_subst : forall G1 x e3 B G2 u a b,
  dwf (G1 & x ~ bind_sub e3 B & G2) ->
  dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
  dsub (G1 & x ~ bind_sub e3 B & G2) a b -> lc_trm a -> lc_trm b ->
  ok (G1 & subst_env x u G2) ->
  dsub (G1 & subst_env x u G2) ([x ~> u] a) ([x ~> u] b).
Proof.
  intros G1 x e3 B G2 u a b Hwf Hu Hfree Hsub Hab Ha Hb Hok.
  assert (Hwf1 : dwf (G1 & x ~ bind_sub e3 B)).
  { eapply pl_dwf_prefix. exact Hwf. }
  destruct (pl_dwf_push_inv Hwf1) as [Hx [HwG1 [Hfv3 HfvB]]].
  destruct (dtyping_lc Hu) as [Hlcu _].
  destruct (dtyping_fv Hu) as [Hfvu _].
  eapply dsub_subst; try eassumption.
  - apply dwf_lc_env; auto.
  - intro Hin. apply Hx. apply (dwf_fv_env HwG1); auto.
  - intro Hin. apply Hx. apply Hfv3; auto.
  - apply dsub_refl; auto.
Qed.

Arguments pl_subst_rem u x t _ : clear implicits.

Lemma pl_empty_eq : forall G1 x b G2, empty = G1 & x ~ b & G2 -> False.
Proof.
  intros G1 x b G2 H.
  destruct (env_case G2) as [-> | [y [v [G2' ->]]]].
  - rewrite concat_empty_r in H. eapply empty_push_inv; eauto.
  - rewrite concat_assoc in H. eapply empty_push_inv; eauto.
Qed.

Lemma pl_main :
  (forall d G t T, dtyping d G t T ->
    forall G1 x e3 B G2, G = G1 & x ~ bind_sub e3 B & G2 ->
    forall u, dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
    dtyping d (G1 & subst_env x u G2) ([x ~> u] t) ([x ~> u] T)) /\
  (forall G, dwf G ->
    forall G1 x e3 B G2, G = G1 & x ~ bind_sub e3 B & G2 ->
    forall u, dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
    dwf (G1 & subst_env x u G2)).
Proof.
  apply pl_dtd_mutind with
    (P := fun d G t T _ => forall G1 x e3 B G2, G = G1 & x ~ bind_sub e3 B & G2 ->
      forall u, dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
      dtyping d (G1 & subst_env x u G2) ([x ~> u] t) ([x ~> u] T))
    (P0 := fun G _ => forall G1 x e3 B G2, G = G1 & x ~ bind_sub e3 B & G2 ->
      forall u, dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
      dwf (G1 & subst_env x u G2)).
  - (* star *)
    intros G w IHw G1 x ec Bc G2 HG u Hu Hfr Hs.
    simpl. apply dtyping_star. exact (IHw G1 x ec Bc G2 HG u Hu Hfr Hs).
  - (* var *)
    intros e G y A w IHw bd G1 x ec Bc G2 HG u Hu Hfr Hs.
    subst G.
    pose proof (IHw G1 x ec Bc G2 eq_refl u Hu Hfr Hs) as Hw'.
    destruct (ok_middle_inv (dwf_ok w)) as [Hx1 Hx2].
    destruct (dtyping_fv Hu) as [_ HfvB].
    destruct (binds_concat_inv bd) as [bd2 | [Hy2 bd1]].
    + assert (Hyx : y <> x).
      { intro Heq. subst. exact (binds_fresh_inv bd2 Hx2). }
      simpl. rewrite If_r by auto.
      apply dtyping_var with (e := [x ~> u] e); auto.
      apply binds_concat_right.
      exact (binds_map (subst_bind x u) bd2).
    + destruct (binds_push_inv bd1) as [[Hyx Hb] | [Hyx bd1']].
      * subst y. injection Hb; intros; subst.
        simpl. rewrite If_l by auto.
        assert (HB : [x ~> u] Bc = Bc).
        { apply subst_fresh. intro Hin. apply Hx1. apply HfvB; auto. }
        rewrite HB.
        pose proof (@dtyping_weaken inf G1 (subst_env x u G2) empty u Bc) as Hwk.
        rewrite !concat_empty_r in Hwk. apply Hwk; auto.
      * simpl. rewrite If_r by auto.
        assert (HwG1 : dwf G1).
        { eapply pl_dwf_prefix in w. destruct (pl_dwf_push_inv w) as [_ [? _]]; auto. }
        destruct (dwf_binds HwG1 bd1') as [_ [_ [_ [_ [_ HfvA]]]]].
        assert (HA : [x ~> u] A = A).
        { apply subst_fresh. intro Hin. apply Hx1. apply HfvA; auto. }
        rewrite HA.
        apply dtyping_var with (e := e); auto.
        apply binds_concat_left; auto.
        unfold subst_env. rewrite dom_map. auto.
  - (* top *)
    intros G A h IH G1 x ec Bc G2 HG u Hu Hfr Hs.
    simpl. apply dtyping_top. exact (IH G1 x ec Bc G2 HG u Hu Hfr Hs).
  - (* lam *)
    intros L G e1 e2 A B h1 IH1 h2 IH2 h3 IH3 G1 x ec Bc G2 HG u Hu Hfr Hs.
    destruct (dtyping_lc Hu) as [Hlcu _].
    simpl. rewrite !(pl_subst_rem u x _ Hfr).
    apply dtyping_lam with (L := L \u \{x}).
    + rewrite <- (pl_subst_rem u x _ Hfr). exact (IH1 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + exact (IH2 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + intros y Fry.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (HyL : y \notin L) by notin_solve.
      pose proof (IH3 y HyL G1 x ec Bc (G2 & y ~ bind_sub [#e1#] [#A#])
        (ltac:(rewrite HG, concat_assoc; reflexivity)) u Hu Hfr Hs) as H3.
      rewrite pl_subst_env_push, concat_assoc in H3.
      rewrite <- (pl_subst_open_var e2 Hyx Hlcu), <- (pl_subst_open_var B Hyx Hlcu) in H3.
      rewrite <- !(pl_subst_rem u x _ Hfr). exact H3.
  - (* app *)
    intros ge3 G e A B C h1 IH1 hs h2 IH2 G1 x ec Bc G2 HG u Hu Hfr Hs.
    destruct (dtyping_lc Hu) as [Hlcu _].
    assert (Hwf : dwf (G1 & x ~ bind_sub ec Bc & G2)).
    { rewrite <- HG. eapply dtyping_dwf; eauto. }
    pose proof (IH1 G1 x ec Bc G2 HG u Hu Hfr Hs) as H1'.
    pose proof (IH2 G1 x ec Bc G2 HG u Hu Hfr Hs) as H2'.
    rewrite pl_subst_open by exact Hlcu.
    simpl. rewrite !(pl_subst_rem u x _ Hfr).
    apply dtyping_app with (e3 := [x ~> u] ge3) (B := [x ~> u] B).
    + exact H1'.
    + rewrite <- (pl_subst_rem u x _ Hfr).
      destruct (dtyping_lc h1) as [HlcA _].
      destruct (dtyping_lc h2) as [_ Hlcp].
      inversion Hlcp; subst.
      exact (pl_dsub_subst Hwf Hu Hfr Hs hs (pl_lc_rem HlcA) H2 (dwf_ok (dtyping_dwf H1'))).
    + exact H2'.
  - (* pi *)
    intros L G e A B h1 IH1 h2 IH2 h3 IH3 G1 x ec Bc G2 HG u Hu Hfr Hs.
    destruct (dtyping_lc Hu) as [Hlcu _].
    simpl. rewrite ?(pl_subst_rem u x _ Hfr).
    apply dtyping_pi with (L := L \u \{x}).
    + rewrite <- (pl_subst_rem u x _ Hfr). exact (IH1 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + exact (IH2 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + intros y Fry.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (HyL : y \notin L) by notin_solve.
      pose proof (IH3 y HyL G1 x ec Bc (G2 & y ~ bind_sub [#e#] [#A#])
        (ltac:(rewrite HG, concat_assoc; reflexivity)) u Hu Hfr Hs) as H3.
      rewrite pl_subst_env_push, concat_assoc in H3.
      rewrite <- (pl_subst_open_var B Hyx Hlcu) in H3.
      rewrite <- !(pl_subst_rem u x _ Hfr). exact H3.
  - (* castup *)
    intros G e A B h1 IH1 h2 IH2 hr G1 x ec Bc G2 HG u Hu Hfr Hs.
    destruct (dtyping_lc Hu) as [Hlcu _].
    simpl. rewrite !(pl_subst_rem u x _ Hfr).
    apply dtyping_castup with (A := [x ~> u] A).
    + exact (IH1 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + exact (IH2 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + rewrite <- !(pl_subst_rem u x _ Hfr). exact (pl_reduct_subst hr x Hlcu).
  - (* castdn *)
    intros G e A B h1 IH1 h2 IH2 hr G1 x ec Bc G2 HG u Hu Hfr Hs.
    destruct (dtyping_lc Hu) as [Hlcu _].
    simpl.
    apply dtyping_castdn with (A := [x ~> u] A).
    + exact (IH1 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + exact (IH2 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + rewrite <- !(pl_subst_rem u x _ Hfr). exact (pl_reduct_subst hr x Hlcu).
  - (* anno *)
    intros G e A h1 IH1 h2 IH2 G1 x ec Bc G2 HG u Hu Hfr Hs.
    simpl. rewrite !(pl_subst_rem u x _ Hfr).
    apply dtyping_anno.
    + exact (IH1 G1 x ec Bc G2 HG u Hu Hfr Hs).
    + exact (IH2 G1 x ec Bc G2 HG u Hu Hfr Hs).
  - (* sub *)
    intros A G e B h1 IH1 hs h2 IH2 G1 x ec Bc G2 HG u Hu Hfr Hs'.
    subst G.
    destruct (dtyping_lc Hu) as [Hlcu _].
    assert (Hwf : dwf (G1 & x ~ bind_sub ec Bc & G2)).
    { eapply dtyping_dwf; eauto. }
    pose proof (IH1 G1 x ec Bc G2 eq_refl u Hu Hfr Hs') as H1'.
    apply dtyping_sub with (A := [x ~> u] A).
    + exact H1'.
    + rewrite <- (pl_subst_rem u x _ Hfr).
      destruct (dtyping_lc h1) as [_ HlcA].
      destruct (dtyping_lc h2) as [HlcB _].
      exact (pl_dsub_subst Hwf Hu Hfr Hs' hs HlcA (pl_lc_rem HlcB) (dwf_ok (dtyping_dwf H1'))).
    + exact (IH2 G1 x ec Bc G2 eq_refl u Hu Hfr Hs').
  - (* chk *)
    intros G e A h IH G1 x ec Bc G2 HG u Hu Hfr Hs.
    apply dtyping_chk. exact (IH G1 x ec Bc G2 HG u Hu Hfr Hs).
  - (* wf nil *)
    intros G1 x ec Bc G2 HG u Hu Hfr Hs.
    exfalso. eapply pl_empty_eq; eauto.
  - (* wf cons *)
    intros G y e A hy h1 IH1 h2 IH2 G1 x ec Bc G2 HG u Hu Hfr Hs.
    destruct (env_case G2) as [-> | [z [v [G2' ->]]]].
    + rewrite concat_empty_r in HG.
      apply eq_push_inv in HG. destruct HG as [_ [_ HG]]. subst.
      unfold subst_env. rewrite map_empty, concat_empty_r.
      eapply dtyping_dwf; eauto.
    + rewrite concat_assoc in HG.
      apply eq_push_inv in HG. destruct HG as [? [? HG]]. subst z v.
      rewrite pl_subst_env_push, concat_assoc.
      rewrite !(pl_subst_rem u x _ Hfr).
      apply dwf_cons.
      * rewrite HG in hy. rewrite !dom_concat, !dom_single in hy.
        unfold subst_env. rewrite dom_concat, dom_map. notin_solve.
      * rewrite <- (pl_subst_rem u x _ Hfr). exact (IH1 G1 x ec Bc G2' HG u Hu Hfr Hs).
      * exact (IH2 G1 x ec Bc G2' HG u Hu Hfr Hs).
Qed.

(* ---------- exported lemmas ---------- *)

Lemma dtyping_subst_plain : forall d G1 x e3 B G2 t T u,
  dtyping d (G1 & x ~ bind_sub e3 B & G2) t T ->
  dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
  dtyping d (G1 & subst_env x u G2) ([x ~> u] t) ([x ~> u] T).
Proof.
  intros d G1 x e3 B G2 t T u H Hu Hfr Hs.
  exact (proj1 pl_main d _ t T H G1 x e3 B G2 eq_refl u Hu Hfr Hs).
Qed.

Lemma dwf_subst_plain : forall G1 x e3 B G2 u,
  dwf (G1 & x ~ bind_sub e3 B & G2) ->
  dtyping inf G1 u B -> anno_free u -> dsub G1 u e3 ->
  dwf (G1 & subst_env x u G2).
Proof.
  intros G1 x e3 B G2 u H Hu Hfr Hs.
  exact (proj2 pl_main _ H G1 x e3 B G2 eq_refl u Hu Hfr Hs).
Qed.
(* ---- Re ---- *)

Lemma re_open_rec_core : forall t j v i u, i <> j ->
  open_trm_wrt_trm_rec j v t = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v t) ->
  t = open_trm_wrt_trm_rec i u t.
Proof.
  induction t; intros j v i u Neq H; simpl in *; try reflexivity;
  inversion H; f_equal; eauto.
  case_nat.
  - case_nat; try congruence; try reflexivity.
  - simpl in H. case_nat; try exact H; try reflexivity.
Qed.

Lemma re_open_rec_lc : forall t, lc_trm t -> forall k w, open_trm_wrt_trm_rec k w t = t.
Proof.
  induction 1; intros k w; simpl; auto;
  try (rewrite IHlc_trm1; try rewrite IHlc_trm2; auto; fail);
  try (rewrite IHlc_trm; auto; fail).
  - rewrite IHlc_trm1, IHlc_trm2. f_equal.
    destruct (var_fresh L) as [y Fr].
    symmetry. apply re_open_rec_core with (j := 0) (v := trm_var_f y); [intro; discriminate|].
    symmetry. apply H2; auto.
  - rewrite IHlc_trm1, IHlc_trm2. f_equal.
    destruct (var_fresh L) as [y Fr].
    symmetry. apply re_open_rec_core with (j := 0) (v := trm_var_f y); [intro; discriminate|].
    symmetry. apply H2; auto.
Qed.

Lemma re_subst_open_rec : forall t w u z k, lc_trm u ->
  [z ~> u] (open_trm_wrt_trm_rec k w t) = open_trm_wrt_trm_rec k ([z ~> u] w) ([z ~> u] t).
Proof.
  induction t; intros; simpl; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; fail);
  try (rewrite IHt; auto; fail).
  - case_nat; simpl; auto.
  - case_var; simpl; auto.
    rewrite re_open_rec_lc; auto.
Qed.

Lemma re_subst_open : forall t w u z, lc_trm u ->
  [z ~> u] (t ^^ w) = ([z ~> u] t) ^^ ([z ~> u] w).
Proof. intros. unfold open_trm_wrt_trm. apply re_subst_open_rec; auto. Qed.

Lemma re_subst_open_var : forall t y u z, y <> z -> lc_trm u ->
  [z ~> u] (t ^ y) = ([z ~> u] t) ^ y.
Proof.
  intros. rewrite re_subst_open; auto. simpl. case_var; auto.
Qed.

Lemma re_subst_intro : forall t z u, z \notin fv_trm t -> lc_trm u ->
  t ^^ u = [z ~> u] (t ^ z).
Proof.
  intros. rewrite re_subst_open; auto. rewrite subst_fresh; auto.
  simpl. case_var; auto.
Qed.

Lemma re_notin_subst : forall t z u y, y \notin fv_trm t -> y \notin fv_trm u ->
  y \notin fv_trm ([z ~> u] t).
Proof.
  induction t; intros; simpl in *; auto;
  try (notin_solve; auto; fail).
  - case_var; simpl; auto.
Qed.

Lemma re_lc_subst : forall t z u, lc_trm t -> lc_trm u -> lc_trm ([z ~> u] t).
Proof.
  intros t z u H Hu. induction H; simpl; try (constructor; auto; fail).
  - case_var; auto using lc_trm_var_f.
  - apply lc_trm_abs with (L := L \u \{z}); auto.
    intros y Fr. rewrite <- re_subst_open_var; auto.
  - apply lc_trm_prod with (L := L \u \{z}); auto.
    intros y Fr. rewrite <- re_subst_open_var; auto.
Qed.

Lemma re_lc_rem : forall t, lc_trm t -> lc_trm [#t#].
Proof.
  induction 1; simpl; try (constructor; auto; fail).
  - apply lc_trm_abs with (L := L); auto.
    intros y Fr. specialize (H2 y Fr). rewrite rem_open in H2. simpl in H2. auto.
  - apply lc_trm_prod with (L := L); auto.
    intros y Fr. specialize (H2 y Fr). rewrite rem_open in H2. simpl in H2. auto.
  - assumption.
Qed.

Lemma re_close_open_rec : forall t k z, z \notin fv_trm t ->
  close_trm_rec k z (open_trm_wrt_trm_rec k (trm_var_f z) t) = t.
Proof.
  induction t; intros; simpl in *; auto.
  - case_nat; simpl; try case_var; auto.
  - case_var; auto.
  - f_equal; [apply IHt1 | apply IHt2]; notin_solve.
  - f_equal; [apply IHt1 | apply IHt2 | apply IHt3]; notin_solve.
  - f_equal; [apply IHt1 | apply IHt2 | apply IHt3]; notin_solve.
  - f_equal; [apply IHt1 | apply IHt2]; notin_solve.
  - f_equal; apply IHt; auto.
  - f_equal; [apply IHt1 | apply IHt2]; notin_solve.
Qed.

Lemma re_close_open_var : forall t z, z \notin fv_trm t ->
  close_trm z (t ^ z) = t.
Proof. intros. unfold close_trm, open_trm_wrt_trm. apply re_close_open_rec; auto. Qed.

Lemma re_reduct_subst : forall t t', reduct t t' -> forall z u, lc_trm u ->
  reduct ([z ~> u] t) ([z ~> u] t').
Proof.
  induction 1; intros z u Hu; simpl.
  - rewrite re_subst_open; auto.
    apply reduct_beta; auto using re_lc_subst.
    exact (re_lc_subst z H1 Hu).
  - apply reduct_app; auto using re_lc_subst.
  - apply reduct_castdn; auto.
  - apply reduct_castelim; auto using re_lc_subst.
Qed.

(* ------------------------------------------------------------------ *)
(* environment helpers                                                  *)
(* ------------------------------------------------------------------ *)

Lemma re_dwf_inv : forall G y e A,
  dwf (G & y ~ bind_sub e A) ->
  exists e' A', e = [#e'#] /\ A = [#A'#] /\ y # G /\
    dtyping chk G e' [#A'#] /\ dtyping chk G A' trm_star /\ dwf G.
Proof.
  intros G y e A H. inversion H.
  - exfalso. eapply empty_push_inv; eauto.
  - apply eq_push_inv in H0. destruct H0 as [E1 [E2 E3]]. subst.
    inversion E2. subst.
    exists e0 A0. repeat split; auto.
    eapply dtyping_dwf; eauto.
Qed.

Lemma re_dwf_trunc : forall F E, dwf (E & F) -> dwf E.
Proof.
  induction F using env_ind; intros E H.
  - rewrite concat_empty_r in H. auto.
  - destruct v. rewrite concat_assoc in H.
    apply re_dwf_inv in H. destruct H as [e' [A' [_ [_ [_ [_ [_ H]]]]]]].
    eauto.
Qed.

Lemma re_weak1 : forall d G1 F t T,
  dtyping d G1 t T -> dwf (G1 & F) -> dtyping d (G1 & F) t T.
Proof.
  intros d G1 F t T H W.
  pose proof (@dtyping_weaken d G1 F empty t T) as H1.
  repeat rewrite concat_empty_r in H1. apply H1; auto.
Qed.

Lemma re_dwf_push : forall G y e A,
  dwf G -> y # G -> dtyping chk G e [#A#] -> dtyping chk G A trm_star ->
  dwf (G & y ~ bind_sub [#e#] [#A#]).
Proof. intros. apply dwf_cons; auto. Qed.

Lemma re_fv_rem_dom : forall G F e,
  fv_trm e \c dom G -> fv_trm [#e#] \c dom (G & F).
Proof.
  intros G F e H z Hz. rewrite dom_concat, in_union. left.
  apply H. apply fv_rem. auto.
Qed.

(* exact renaming of the bound variable y0 to a fresh y *)
Lemma re_rename : forall d G e A y0 t T y,
  dtyping d (G & y0 ~ bind_sub e A) t T -> y # G -> y <> y0 ->
  dtyping d (G & y ~ bind_sub e A) ([y0 ~> trm_var_f y] t) ([y0 ~> trm_var_f y] T).
Proof.
  intros d G e A y0 t T y H Hy Hne.
  pose proof (dtyping_dwf H) as W0.
  apply re_dwf_inv in W0. destruct W0 as [e' [A' [Ee [EA [Hy0 [He [HA W]]]]]]].
  subst e A.
  assert (W1 : dwf (G & y ~ bind_sub [#e'#] [#A'#])) by (apply dwf_cons; auto).
  assert (W2 : dwf (G & y ~ bind_sub [#e'#] [#A'#] & y0 ~ bind_sub [#e'#] [#A'#])).
  { apply dwf_cons.
    - rewrite dom_concat, dom_single. notin_solve.
    - apply re_weak1; auto.
    - apply re_weak1; auto. }
  pose proof (dtyping_weaken (F := y ~ bind_sub [#e'#] [#A'#]) H W2) as H'.
  rewrite <- (concat_empty_r (G & y ~ bind_sub [#e'#] [#A'#] & y0 ~ bind_sub [#e'#] [#A'#])) in H'.
  pose proof (dtyping_subst_plain (u := trm_var_f y) H') as H2.
  unfold subst_env in H2. rewrite map_empty, concat_empty_r in H2.
  apply H2.
  - eapply dtyping_var; eauto using binds_push_eq.
  - reflexivity.
  - apply dsub_var_trans with (e1 := [#e'#]) (A := [#A'#]); [apply binds_push_eq|].
    apply dsub_refl.
    + apply dwf_ok; auto.
    + apply re_lc_rem. apply (proj1 (dtyping_lc He)).
    + apply rem_idem.
    + apply re_fv_rem_dom. apply (proj1 (dtyping_fv He)).
Qed.

(* turn a witness for one fresh variable into a uniform body *)
Lemma re_uniform : forall d G e A y0 t0 S,
  dtyping d (G & y0 ~ bind_sub e A) t0 (S ^ y0) -> y0 \notin fv_trm S ->
  forall y, y # G -> y <> y0 ->
    dtyping d (G & y ~ bind_sub e A) ((close_trm y0 t0) ^ y) (S ^ y).
Proof.
  intros d G e A y0 t0 S H Hf y Hy Hne.
  pose proof (proj1 (dtyping_lc H)) as Hlc.
  rewrite close_subst_var; auto.
  pose proof (re_rename H Hy Hne) as H2.
  rewrite <- (@re_subst_intro S y0 (trm_var_f y) Hf (lc_trm_var_f y)) in H2. exact H2.
Qed.

(* ------------------------------------------------------------------ *)
(* the mutual statement                                                 *)
(* ------------------------------------------------------------------ *)

Scheme re_dtyping_ind := Induction for dtyping Sort Prop
with re_dwf_ind := Induction for dwf Sort Prop.
Combined Scheme re_dtyping_mut from re_dtyping_ind, re_dwf_ind.

Definition re_P (G1 : env) (x : var) (e3 B a : trm) (d : dir) (G : env) (t T : trm) : Prop :=
  forall G2, G = G1 & x ~ bind_sub e3 B & G2 ->
    dwf (G1 & subst_env x [#a#] G2) /\
    match d with
    | inf => exists t', [#t'#] = [x ~> [#a#]] [#t#] /\
        dtyping inf (G1 & subst_env x [#a#] G2) t' ([x ~> [#a#]] T)
    | chk =>
      (anno_free T -> exists t', [#t'#] = [x ~> [#a#]] [#t#] /\
        dtyping chk (G1 & subst_env x [#a#] G2) t' ([x ~> [#a#]] T)) /\
      (forall T2, dtyping chk (G1 & subst_env x [#a#] G2) T2 trm_star ->
        [#T2#] = [x ~> [#a#]] [#T#] ->
        exists t', [#t'#] = [x ~> [#a#]] [#t#] /\
          dtyping chk (G1 & subst_env x [#a#] G2) t' T2)
    end.

Definition re_Q (G1 : env) (x : var) (e3 B a : trm) (G : env) : Prop :=
  forall G2, G = G1 & x ~ bind_sub e3 B & G2 -> dwf (G1 & subst_env x [#a#] G2).

Lemma re_facts : forall G1 x e3 B a,
  dtyping inf G1 a B -> dwf (G1 & x ~ bind_sub e3 B) ->
  lc_trm a /\ lc_trm [#a#] /\ fv_trm [#a#] \c dom G1 /\ x # G1 /\
  x \notin fv_trm e3 /\ x \notin fv_trm [#a#] /\ x \notin fv_env G1 /\
  [x ~> [#a#]] B = B.
Proof.
  intros G1 x e3 B a ha hwx.
  apply re_dwf_inv in hwx. destruct hwx as [e' [A' [Ee [EA [Hx [He [HA W]]]]]]].
  pose proof (dtyping_dwf ha) as W1.
  pose proof (proj1 (dtyping_lc ha)) as Hlc.
  pose proof (proj1 (dtyping_fv ha)) as Hfv.
  assert (Hfu : fv_trm [#a#] \c dom G1) by (intros z Hz; apply Hfv; apply fv_rem; auto).
  assert (Hxu : x \notin fv_trm [#a#]) by (intro Hc; apply Hfu in Hc; apply Hx; exact Hc).
  repeat split; auto.
  - apply re_lc_rem; auto.
  - subst e3. intro Hc. apply fv_rem in Hc. apply (proj1 (dtyping_fv He)) in Hc. auto.
  - intro Hc. apply dwf_fv_env in W1. apply W1 in Hc. auto.
  - subst B. apply subst_fresh. intro Hc. apply fv_rem in Hc.
    apply (proj1 (dtyping_fv HA)) in Hc. auto.
Qed.

Lemma re_dsub_sub : forall G1 x e3 B a G2 p q,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 ->
  dwf (G1 & x ~ bind_sub e3 B & G2) ->
  dwf (G1 & subst_env x [#a#] G2) ->
  dsub (G1 & x ~ bind_sub e3 B & G2) p q -> lc_trm p -> lc_trm q ->
  dsub (G1 & subst_env x [#a#] G2) ([x ~> [#a#]] p) ([x ~> [#a#]] q).
Proof.
  intros G1 x e3 B a G2 p q ha hs W W' Hd Hp Hq.
  pose proof (re_dwf_trunc W) as Wx.
  destruct (re_facts ha Wx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  exact (dsub_subst Hd (dwf_lc_env W) Hxenv Hxe Hp Hq Hlu (rem_idem a) hs
    (dsub_refl (dwf_ok (dtyping_dwf ha)) Hlu (rem_idem a) Hfu) (dwf_ok W')).
Qed.

(* ------------------------------------------------------------------ *)
(* the cases                                                            *)
(* ------------------------------------------------------------------ *)

Lemma re_wrap : forall G t T1,
  dtyping chk G t T1 -> dtyping chk G T1 trm_star ->
  dtyping chk G (trm_anno t T1) [#T1#].
Proof. intros. apply dtyping_chk. apply dtyping_anno; auto. Qed.

Lemma re_dom_subst_env : forall x u G, dom (subst_env x u G) = dom G.
Proof. intros. unfold subst_env. apply dom_map. Qed.

Lemma re_case_star : forall G1 x e3 B a G,
  re_Q G1 x e3 B a G -> re_P G1 x e3 B a inf G trm_star trm_star.
Proof.
  intros G1 x e3 B a G HQ G2 EQ. specialize (HQ G2 EQ).
  split; auto. exists trm_star. simpl. split; auto.
  apply dtyping_star; auto.
Qed.

Lemma re_case_var : forall G1 x e3 B a G e y A,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  dwf G -> re_Q G1 x e3 B a G -> binds y (bind_sub e A) G ->
  re_P G1 x e3 B a inf G (trm_var_f y) A.
Proof.
  intros G1 x e3 B a G e y A ha hs hwx Wf HQ Hb G2 EQ.
  pose proof (HQ G2 EQ) as W. split; auto.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  subst G.
  pose proof (dwf_ok Wf) as Hok.
  pose proof (ok_middle_inv_r Hok) as Hx2.
  apply binds_concat_inv in Hb. destruct Hb as [Hb | [Hy Hb]].
  - assert (Hne : y <> x) by (intro; subst; apply (binds_fresh_inv Hb Hx2)).
    exists (trm_var_f y). simpl. case_var. split; auto.
    apply dtyping_var with (e := [x ~> [#a#]] e).
    + exact W.
    + apply binds_concat_right.
      change (bind_sub ([x ~> [#a#]] e) ([x ~> [#a#]] A)) with (subst_bind x [#a#] (bind_sub e A)).
      unfold subst_env. apply binds_map. auto.
  - apply binds_concat_inv in Hb. destruct Hb as [Hb | [Hy1 Hb]].
    + apply binds_single_inv in Hb. destruct Hb as [E1 E2]. subst y.
      inversion E2. subst e A.
      exists a. simpl. case_var. split; auto.
      rewrite HB. apply re_weak1; auto.
    + assert (Hne : y <> x) by (intro; subst; apply Hy1; rewrite dom_single; auto; apply in_singleton_self).
      pose proof (dwf_binds (dtyping_dwf ha) Hb) as [_ [_ [_ [_ [Hfe HfA]]]]].
      exists (trm_var_f y). simpl. case_var. split; auto.
      rewrite subst_fresh.
      * apply dtyping_var with (e := [x ~> [#a#]] e).
        -- exact W.
        -- rewrite subst_fresh.
           ++ apply binds_concat_left; [exact Hb | rewrite re_dom_subst_env; auto].
           ++ intro Hc. apply Hfe in Hc. auto.
      * intro Hc. apply HfA in Hc. auto.
Qed.

Lemma re_case_top : forall G1 x e3 B a G A,
  re_P G1 x e3 B a chk G A trm_star -> re_P G1 x e3 B a chk G trm_top A.
Proof.
  intros G1 x e3 B a G A IH G2 EQ.
  destruct (IH G2 EQ) as [W [Ex Any]]. split; auto. split.
  - intros Haf. destruct (Ex eq_refl) as [A1 [E1 T1]]. simpl in T1.
    exists (trm_anno trm_top A1). split; [simpl; auto|].
    pose proof (re_wrap (dtyping_top T1) T1) as H.
    rewrite E1 in H. unfold anno_free in Haf. rewrite Haf in H. exact H.
  - intros T2 HT2 ET2. exists trm_top. split; [simpl; auto|].
    apply dtyping_top; auto.
Qed.

Lemma re_subst_env_push : forall x u G1 G2 y b,
  G1 & subst_env x u (G2 & y ~ b) = G1 & subst_env x u G2 & y ~ subst_bind x u b.
Proof.
  intros. unfold subst_env. rewrite map_concat, map_single. rewrite concat_assoc. auto.
Qed.

Lemma re_notin_rem : forall y t, y \notin fv_trm t -> y \notin fv_trm [#t#].
Proof. intros y t H Hc. apply fv_rem in Hc. auto. Qed.

Lemma re_case_lam : forall G1 x e3 B a L G e1 e2 A Bt,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  re_P G1 x e3 B a chk G e1 [#A#] ->
  re_P G1 x e3 B a chk G A trm_star ->
  (forall y, y \notin L -> re_P G1 x e3 B a inf (G & y ~ bind_sub [#e1#] [#A#]) (e2 ^ y) (Bt ^ y)) ->
  re_P G1 x e3 B a inf G (trm_abs e1 A e2) (trm_prod [#e1#] [#A#] Bt).
Proof.
  intros G1 x e3 B a L G e1 e2 A Bt ha hs hwx IH1 IH2 IH3 G2 EQ.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  destruct (IH1 G2 EQ) as [W [Ex1 _]].
  destruct (Ex1 (rem_idem A)) as [e1' [E1 T1]].
  destruct (IH2 G2 EQ) as [_ [_ Any2]].
  destruct (Any2 trm_star (dtyping_chk (dtyping_star W)) eq_refl) as [A1 [E2 T2]].
  split; auto.
  destruct (var_fresh (L \u dom (G1 & subst_env x [#a#] G2) \u \{x} \u fv_trm e2
    \u fv_trm Bt \u fv_trm [#a#])) as [y0 Fr].
  assert (Hy0L : y0 \notin L) by notin_solve.
  assert (Hy0G : y0 # (G1 & subst_env x [#a#] G2)) by notin_solve.
  assert (Hy0x : y0 <> x) by (intro; subst; notin_false).
  assert (Hy0e2 : y0 \notin fv_trm e2) by notin_solve.
  assert (Hy0B : y0 \notin fv_trm Bt) by notin_solve.
  assert (Hy0u : y0 \notin fv_trm [#a#]) by notin_solve.
  assert (EQ' : G & y0 ~ bind_sub [#e1#] [#A#] =
    G1 & x ~ bind_sub e3 B & (G2 & y0 ~ bind_sub [#e1#] [#A#])).
  { rewrite EQ. rewrite concat_assoc. auto. }
  destruct (IH3 y0 Hy0L _ EQ') as [_ [t0 [Et0 Tt0]]].
  rewrite re_subst_env_push in Tt0. simpl in Tt0.
  rewrite <- E1, <- E2 in Tt0.
  rewrite re_subst_open_var in Tt0; auto.
  assert (Hy0S : y0 \notin fv_trm ([x ~> [#a#]] Bt)) by (apply re_notin_subst; auto).
  pose proof (@re_uniform inf _ _ _ y0 t0 _ Tt0 Hy0S) as Hu.
  exists (trm_abs e1' A1 (close_trm y0 t0)). split.
  - simpl. rewrite E1, E2. f_equal.
    rewrite rem_close, Et0. rewrite rem_open. simpl.
    rewrite re_subst_open_var; auto.
    apply re_close_open_var.
    apply re_notin_subst; auto. apply re_notin_rem; auto.
  - simpl. rewrite <- E1, <- E2.
    apply dtyping_lam with (L := dom (G1 & subst_env x [#a#] G2) \u \{y0}).
    + rewrite E2. exact T1.
    + exact T2.
    + intros y Fy. apply Hu; auto.
Qed.

Lemma re_case_app : forall G1 x e3 B a G e3' e A Bt C,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  dtyping chk G A Bt -> re_P G1 x e3 B a chk G A Bt ->
  dsub G [#A#] e3' ->
  dtyping inf G e (trm_prod e3' Bt C) -> re_P G1 x e3 B a inf G e (trm_prod e3' Bt C) ->
  re_P G1 x e3 B a inf G (trm_app e A) (C ^^ [#A#]).
Proof.
  intros G1 x e3 B a G e3' e A Bt C ha hs hwx d1 IH1 Hds d2 IH2 G2 EQ.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  destruct (IH2 G2 EQ) as [W [e'' [E3 T3]]]. simpl in T3.
  split; auto.
  pose proof (dtyping_inf_anno_free d2) as Haf. unfold anno_free in Haf. simpl in Haf.
  injection Haf as He3 HBt HC.
  destruct (IH1 G2 EQ) as [_ [Ex1 _]].
  destruct (Ex1 HBt) as [A'' [E1 T1]].
  pose proof (dtyping_lc d2) as [_ Hlcp]. inversion Hlcp.
  pose proof (dtyping_lc d1) as [HlA _].
  assert (Hdw : dwf (G1 & x ~ bind_sub e3 B & G2)) by (rewrite <- EQ; eapply dtyping_dwf; eauto).
  pose proof (@re_dsub_sub G1 x e3 B a G2 [#A#] e3' ha hs Hdw W) as Hsub.
  rewrite EQ in Hds. specialize (Hsub Hds (re_lc_rem HlA) H2).
  exists (trm_app e'' A''). split.
  - simpl. rewrite E3, E1. auto.
  - rewrite re_subst_open; auto. rewrite <- E1.
    apply (dtyping_app (e3 := [x ~> [#a#]] e3') T1); [rewrite E1; exact Hsub | exact T3].
Qed.

Lemma re_case_pi : forall G1 x e3 B a L G e A Bt,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  re_P G1 x e3 B a chk G e [#A#] ->
  re_P G1 x e3 B a chk G A trm_star ->
  (forall y, y \notin L -> re_P G1 x e3 B a chk (G & y ~ bind_sub [#e#] [#A#]) (Bt ^ y) trm_star) ->
  re_P G1 x e3 B a inf G (trm_prod e A Bt) trm_star.
Proof.
  intros G1 x e3 B a L G e A Bt ha hs hwx IH1 IH2 IH3 G2 EQ.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  destruct (IH1 G2 EQ) as [W [Ex1 _]].
  destruct (Ex1 (rem_idem A)) as [e' [E1 T1]].
  destruct (IH2 G2 EQ) as [_ [_ Any2]].
  destruct (Any2 trm_star (dtyping_chk (dtyping_star W)) eq_refl) as [A1 [E2 T2]].
  split; auto.
  destruct (var_fresh (L \u dom (G1 & subst_env x [#a#] G2) \u \{x} \u fv_trm Bt
    \u fv_trm [#a#])) as [y0 Fr].
  assert (Hy0L : y0 \notin L) by notin_solve.
  assert (Hy0G : y0 # (G1 & subst_env x [#a#] G2)) by notin_solve.
  assert (Hy0x : y0 <> x) by (intro; subst; notin_false).
  assert (Hy0B : y0 \notin fv_trm Bt) by notin_solve.
  assert (Hy0u : y0 \notin fv_trm [#a#]) by notin_solve.
  assert (EQ' : G & y0 ~ bind_sub [#e#] [#A#] =
    G1 & x ~ bind_sub e3 B & (G2 & y0 ~ bind_sub [#e#] [#A#])).
  { rewrite EQ. rewrite concat_assoc. auto. }
  destruct (IH3 y0 Hy0L _ EQ') as [_ [Ex3 _]].
  destruct (Ex3 eq_refl) as [B0 [Et0 Tt0]].
  rewrite re_subst_env_push in Tt0. simpl in Tt0.
  rewrite <- E1, <- E2 in Tt0.
  assert (Hy0S : y0 \notin fv_trm trm_star) by (simpl; auto).
  pose proof (@re_uniform chk _ _ _ y0 B0 trm_star Tt0 Hy0S) as Hu.
  exists (trm_prod e' A1 (close_trm y0 B0)). split.
  - simpl. rewrite E1, E2. f_equal.
    rewrite rem_close, Et0. rewrite rem_open. simpl.
    rewrite re_subst_open_var; auto.
    apply re_close_open_var.
    apply re_notin_subst; auto. apply re_notin_rem; auto.
  - simpl.
    apply dtyping_pi with (L := dom (G1 & subst_env x [#a#] G2) \u \{y0}).
    + rewrite E2. exact T1.
    + exact T2.
    + intros y Fy. apply Hu; auto.
Qed.

Lemma re_rem_subst_af : forall x a A, anno_free A ->
  [# [x ~> [#a#]] A #] = [x ~> [#a#]] A.
Proof.
  intros. rewrite rem_subst, rem_idem. unfold anno_free in H. rewrite H. auto.
Qed.

Lemma re_case_castup : forall G1 x e3 B a G e A Bt,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  re_P G1 x e3 B a chk G Bt trm_star ->
  dtyping inf G e A -> re_P G1 x e3 B a inf G e A ->
  reduct [#Bt#] [#A#] ->
  re_P G1 x e3 B a inf G (trm_castup Bt e) [#Bt#].
Proof.
  intros G1 x e3 B a G e A Bt ha hs hwx IH1 d0 IH2 r G2 EQ.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  destruct (IH2 G2 EQ) as [W [e'' [E2 T2]]].
  destruct (IH1 G2 EQ) as [_ [_ Any1]].
  destruct (Any1 trm_star (dtyping_chk (dtyping_star W)) eq_refl) as [B1 [E1 T1]].
  split; auto.
  pose proof (dtyping_inf_anno_free d0) as Haf. unfold anno_free in Haf.
  pose proof (re_reduct_subst r x Hlu) as Hr.
  rewrite Haf, <- E1 in Hr.
  exists (trm_castup B1 e''). split.
  - simpl. rewrite E1, E2. auto.
  - rewrite <- (re_rem_subst_af x a (dtyping_inf_anno_free d0)) in Hr.
    pose proof (dtyping_castup T1 T2 Hr) as H. rewrite E1 in H. exact H.
Qed.

Lemma re_case_castdn : forall G1 x e3 B a G e A Bt,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  re_P G1 x e3 B a chk G Bt trm_star ->
  dtyping inf G e A -> re_P G1 x e3 B a inf G e A ->
  reduct [#A#] [#Bt#] ->
  re_P G1 x e3 B a chk G (trm_castdn e) Bt.
Proof.
  intros G1 x e3 B a G e A Bt ha hs hwx IH1 d0 IH2 r G2 EQ.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  destruct (IH2 G2 EQ) as [W [e'' [E2 T2]]].
  destruct (IH1 G2 EQ) as [_ [Ex1 _]].
  split; auto.
  pose proof (dtyping_inf_anno_free d0) as Haf.
  pose proof (re_reduct_subst r x Hlu) as Hr.
  unfold anno_free in Haf. rewrite Haf in Hr.
  rewrite <- (re_rem_subst_af x a (dtyping_inf_anno_free d0)) in Hr.
  assert (Any : forall T2, dtyping chk (G1 & subst_env x [#a#] G2) T2 trm_star ->
    [#T2#] = [x ~> [#a#]] [#Bt#] ->
    exists t', [#t'#] = [x ~> [#a#]] [#trm_castdn e#] /\
      dtyping chk (G1 & subst_env x [#a#] G2) t' T2).
  { intros T3 HT3 ET3. exists (trm_castdn e''). split.
    - simpl. rewrite E2. auto.
    - apply dtyping_castdn with (A := [x ~> [#a#]] A); auto.
      rewrite ET3. exact Hr. }
  split.
  - intros HBt. destruct (Ex1 eq_refl) as [B1 [E1 T1]].
    destruct (Any B1 T1 E1) as [t' [Et Tt]].
    exists (trm_anno t' B1). split; [simpl; auto|].
    pose proof (re_wrap Tt T1) as H. rewrite E1 in H.
    unfold anno_free in HBt. rewrite HBt in H. exact H.
  - exact Any.
Qed.

Lemma re_case_anno : forall G1 x e3 B a G e A,
  re_P G1 x e3 B a chk G e A -> re_P G1 x e3 B a chk G A trm_star ->
  re_P G1 x e3 B a inf G (trm_anno e A) [#A#].
Proof.
  intros G1 x e3 B a G e A IH1 IH2 G2 EQ.
  destruct (IH1 G2 EQ) as [W [_ Any1]].
  destruct (IH2 G2 EQ) as [_ [_ Any2]].
  split; auto.
  destruct (Any2 trm_star (dtyping_chk (dtyping_star W)) eq_refl) as [A1 [E2 T2]].
  destruct (Any1 A1 T2 E2) as [e' [E1 T1]].
  exists (trm_anno e' A1). split.
  - simpl. auto.
  - pose proof (dtyping_anno T1 T2) as H. rewrite E2 in H. exact H.
Qed.

Lemma re_case_sub : forall G1 x e3 B a G e A Bt,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  dtyping inf G e A -> re_P G1 x e3 B a inf G e A ->
  dsub G A [#Bt#] ->
  dtyping chk G Bt trm_star -> re_P G1 x e3 B a chk G Bt trm_star ->
  re_P G1 x e3 B a chk G e Bt.
Proof.
  intros G1 x e3 B a G e A Bt ha hs hwx d0 IH1 Hds d1 IH2 G2 EQ.
  destruct (re_facts ha hwx) as [Hla [Hlu [Hfu [Hx1 [Hxe [Hxu [Hxenv HB]]]]]]].
  destruct (IH1 G2 EQ) as [W [e' [E1 T1]]].
  destruct (IH2 G2 EQ) as [_ [Ex2 _]].
  split; auto.
  assert (Hdw : dwf (G1 & x ~ bind_sub e3 B & G2)) by (rewrite <- EQ; eapply dtyping_dwf; eauto).
  pose proof (@re_dsub_sub G1 x e3 B a G2 A [#Bt#] ha hs Hdw W) as Hsub.
  rewrite EQ in Hds.
  pose proof (proj2 (dtyping_lc d0)) as HlA.
  pose proof (proj1 (dtyping_lc d1)) as HlB.
  specialize (Hsub Hds HlA (re_lc_rem HlB)).
  assert (Any : forall T2, dtyping chk (G1 & subst_env x [#a#] G2) T2 trm_star ->
    [#T2#] = [x ~> [#a#]] [#Bt#] ->
    exists t', [#t'#] = [x ~> [#a#]] [#e#] /\
      dtyping chk (G1 & subst_env x [#a#] G2) t' T2).
  { intros T3 HT3 ET3. exists e'. split; auto.
    apply dtyping_sub with (A := [x ~> [#a#]] A); auto.
    rewrite ET3. exact Hsub. }
  split.
  - intros HBt. destruct (Ex2 eq_refl) as [B1 [E2 T2]].
    destruct (Any B1 T2 E2) as [t' [Et Tt]].
    exists (trm_anno t' B1). split; [simpl; auto|].
    pose proof (re_wrap Tt T2) as H. rewrite E2 in H.
    unfold anno_free in HBt. rewrite HBt in H. exact H.
  - exact Any.
Qed.

Lemma re_case_chk : forall G1 x e3 B a G e A,
  dtyping inf G e A -> re_P G1 x e3 B a inf G e A ->
  re_P G1 x e3 B a chk G e A.
Proof.
  intros G1 x e3 B a G e A d0 IH G2 EQ.
  destruct (IH G2 EQ) as [W [e' [E1 T1]]].
  split; auto. split.
  - intros _. exists e'. split; auto. apply dtyping_chk; auto.
  - intros T2 HT2 ET2. exists e'. split; auto.
    pose proof (dtyping_inf_anno_free d0) as Haf. unfold anno_free in Haf.
    pose proof (dtyping_inf_anno_free T1) as Haf1.
    apply dtyping_sub with (A := [x ~> [#a#]] A); auto.
    rewrite ET2, Haf.
    apply dsub_refl.
    + apply dwf_ok; auto.
    + exact (proj2 (dtyping_lc T1)).
    + exact Haf1.
    + exact (proj2 (dtyping_fv T1)).
Qed.

Lemma re_case_nil : forall G1 x e3 B a, re_Q G1 x e3 B a empty.
Proof.
  intros G1 x e3 B a G2 EQ.
  apply empty_concat_inv in EQ. destruct EQ as [E1 _].
  exfalso. eapply empty_push_inv; eauto.
Qed.

Lemma re_case_cons : forall G1 x e3 B a G y e A,
  dtyping inf G1 a B ->
  y # G -> dtyping chk G e [#A#] -> re_P G1 x e3 B a chk G e [#A#] ->
  dtyping chk G A trm_star -> re_P G1 x e3 B a chk G A trm_star ->
  re_Q G1 x e3 B a (G & y ~ bind_sub [#e#] [#A#]).
Proof.
  intros G1 x e3 B a G y e A ha n d1 IH1 d2 IH2 G2 EQ.
  destruct (env_case G2) as [E | [y' [v [G2' E]]]].
  - subst G2. rewrite concat_empty_r in EQ.
    apply eq_push_inv in EQ. destruct EQ as [_ [_ E]]. subst G.
    unfold subst_env. rewrite map_empty, concat_empty_r.
    eapply dtyping_dwf; exact ha.
  - subst G2. rewrite concat_assoc in EQ.
    apply eq_push_inv in EQ. destruct EQ as [E1 [E2 E3]]. subst y' v G.
    rewrite re_subst_env_push. simpl.
    destruct (IH1 G2' eq_refl) as [W [Ex1 _]].
    destruct (Ex1 (rem_idem A)) as [e' [Ee T1]].
    destruct (IH2 G2' eq_refl) as [_ [_ Any2]].
    destruct (Any2 trm_star (dtyping_chk (dtyping_star W)) eq_refl) as [A1 [EA T2]].
    rewrite <- Ee, <- EA.
    assert (Hn : y # (G1 & subst_env x [#a#] G2')).
    { rewrite dom_concat, re_dom_subst_env.
      rewrite dom_concat, dom_concat, dom_single in n. notin_solve. }
    assert (T1' : dtyping chk (G1 & subst_env x [#a#] G2') e' [#A1#]).
    { rewrite EA. exact T1. }
    pose proof (dwf_cons Hn T1' T2) as H. exact H.
Qed.

Lemma re_main : forall G1 x e3 B a,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & x ~ bind_sub e3 B) ->
  (forall d G t T, dtyping d G t T -> re_P G1 x e3 B a d G t T) /\
  (forall G, dwf G -> re_Q G1 x e3 B a G).
Proof.
  intros G1 x e3 B a ha hs hwx.
  apply re_dtyping_mut with
    (P := fun d G t T _ => re_P G1 x e3 B a d G t T)
    (P0 := fun G _ => re_Q G1 x e3 B a G).
  - intros G d IH. exact (re_case_star IH).
  - intros e G y A d IH b. exact (re_case_var ha hs hwx d IH b).
  - intros G A d IH. exact (re_case_top IH).
  - intros L G e1 e2 A Bt d IH1 d0 IH2 d1 IH3.
    exact (@re_case_lam G1 x e3 B a _ _ _ _ _ _ ha hs hwx IH1 IH2 IH3).
  - intros e3' G e A Bt C d IH1 d0 d1 IH2.
    exact (@re_case_app G1 x e3 B a _ _ _ _ _ _ ha hs hwx d IH1 d0 d1 IH2).
  - intros L G e A Bt d IH1 d0 IH2 d1 IH3.
    exact (@re_case_pi G1 x e3 B a _ _ _ _ _ ha hs hwx IH1 IH2 IH3).
  - intros G e A Bt d IH1 d0 IH2 r.
    exact (@re_case_castup G1 x e3 B a _ _ _ _ ha hs hwx IH1 d0 IH2 r).
  - intros G e A Bt d IH1 d0 IH2 r.
    exact (@re_case_castdn G1 x e3 B a _ _ _ _ ha hs hwx IH1 d0 IH2 r).
  - intros G e A d IH1 d0 IH2. exact (re_case_anno IH1 IH2).
  - intros A G e Bt d IH1 d0 d1 IH2.
    exact (@re_case_sub G1 x e3 B a _ _ _ _ ha hs hwx d IH1 d0 d1 IH2).
  - intros G e A d IH. exact (re_case_chk d IH).
  - apply re_case_nil.
  - intros G y e A n d1 IH1 d2 IH2.
    exact (re_case_cons ha n d1 IH1 d2 IH2).
Qed.

(* ------------------------------------------------------------------ *)
(* exported statements (as in Re.v)                                   *)
(* ------------------------------------------------------------------ *)

Lemma dtyping_subst_inf : forall G1 x e3 B G2 t T a,
  dtyping inf (G1 & x ~ bind_sub e3 B & G2) t T ->
  dtyping inf G1 a B -> dsub G1 [#a#] e3 ->
  exists t', [#t'#] = [x ~> [#a#]] [#t#] /\
    dtyping inf (G1 & subst_env x [#a#] G2) t' ([x ~> [#a#]] T).
Proof.
  intros G1 x e3 B G2 t T a H ha hs.
  pose proof (re_dwf_trunc (dtyping_dwf H)) as Hwx.
  destruct (re_main ha hs Hwx) as [HP _].
  destruct (HP _ _ _ _ H G2 eq_refl) as [_ H1]. exact H1.
Qed.

Lemma dtyping_subst_chk_exact : forall G1 x e3 B G2 t T a,
  dtyping chk (G1 & x ~ bind_sub e3 B & G2) t T -> anno_free T ->
  dtyping inf G1 a B -> dsub G1 [#a#] e3 ->
  exists t', [#t'#] = [x ~> [#a#]] [#t#] /\
    dtyping chk (G1 & subst_env x [#a#] G2) t' ([x ~> [#a#]] T).
Proof.
  intros G1 x e3 B G2 t T a H Haf ha hs.
  pose proof (re_dwf_trunc (dtyping_dwf H)) as Hwx.
  destruct (re_main ha hs Hwx) as [HP _].
  destruct (HP _ _ _ _ H G2 eq_refl) as [_ [H1 _]]. exact (H1 Haf).
Qed.

Lemma dtyping_subst_chk_any : forall G1 x e3 B G2 t T a T2,
  dtyping chk (G1 & x ~ bind_sub e3 B & G2) t T ->
  dtyping inf G1 a B -> dsub G1 [#a#] e3 ->
  dtyping chk (G1 & subst_env x [#a#] G2) T2 trm_star ->
  [#T2#] = [x ~> [#a#]] [#T#] ->
  exists t', [#t'#] = [x ~> [#a#]] [#t#] /\
    dtyping chk (G1 & subst_env x [#a#] G2) t' T2.
Proof.
  intros G1 x e3 B G2 t T a T2 H ha hs HT2 ET2.
  pose proof (re_dwf_trunc (dtyping_dwf H)) as Hwx.
  destruct (re_main ha hs Hwx) as [HP _].
  destruct (HP _ _ _ _ H G2 eq_refl) as [_ [_ H1]]. exact (H1 T2 HT2 ET2).
Qed.

Lemma dwf_subst_re : forall G1 x e3 B G2 a,
  dwf (G1 & x ~ bind_sub e3 B & G2) ->
  dtyping inf G1 a B -> dsub G1 [#a#] e3 ->
  dwf (G1 & subst_env x [#a#] G2).
Proof.
  intros G1 x e3 B G2 a H ha hs.
  pose proof (re_dwf_trunc H) as Hwx.
  destruct (re_main ha hs Hwx) as [_ HQ].
  exact (HQ _ H G2 eq_refl).
Qed.
(* ---- Q ---- *)

(* openings at a fresh variable are injective *)
Lemma q_open_inj_rec : forall a b k x,
  x \notin fv_trm a -> x \notin fv_trm b ->
  open_trm_wrt_trm_rec k (trm_var_f x) a = open_trm_wrt_trm_rec k (trm_var_f x) b -> a = b.
Proof.
  induction a; intros b k x Ha Hb H; destruct b; simpl in *; repeat case_if in H;
    try discriminate; try (inversion H; subst; first [reflexivity | notin_false | auto | idtac]).
  all: try (f_equal; (first [eapply IHa1 | eapply IHa2 | eapply IHa3 | eapply IHa]; [idtac|idtac|eassumption]; notin_solve)).
Qed.

Lemma q_open_inj : forall a b x,
  x \notin fv_trm a -> x \notin fv_trm b -> a ^ x = b ^ x -> a = b.
Proof. intros. eapply q_open_inj_rec; eauto. Qed.

Lemma q_anno_free_open : forall B x, x \notin fv_trm B ->
  anno_free (B ^ x) -> anno_free B.
Proof.
  unfold anno_free. intros B x Hx H.
  assert (E : [# B ^ x #] = [#B#] ^ x).
  { unfold open_trm_wrt_trm. rewrite rem_open_rec. reflexivity. }
  rewrite E in H.
  symmetry. eapply q_open_inj with (x := x); [auto| |symmetry; exact H].
  intro Hn. apply Hx. apply (fv_rem B). exact Hn.
Qed.

Scheme q_sub_ind := Induction for sub Sort Prop
with q_wf_ind := Induction for wf Sort Prop.
Combined Scheme q_sub_wf_ind from q_sub_ind, q_wf_ind.

Definition q_W (G : env) : Prop :=
  ok G /\ forall y e A, binds y (bind_sub e A) G ->
    lc_trm e /\ lc_trm A /\ anno_free e /\ anno_free A.

Definition q_P (G : env) (e1 e2 A : trm) : Prop :=
  lc_trm e1 /\ lc_trm e2 /\ lc_trm A /\
  anno_free e1 /\ anno_free e2 /\ anno_free A /\ q_W G.
Lemma q_af_abs : forall a b c, anno_free (trm_abs a b c) -> anno_free a /\ anno_free b /\ anno_free c.
Proof. unfold anno_free; simpl; intros a b c H. injection H as H1 H2 H3. repeat split; auto. Qed.

Lemma q_af_prod : forall a b c, anno_free (trm_prod a b c) -> anno_free a /\ anno_free b /\ anno_free c.
Proof. unfold anno_free; simpl; intros a b c H. injection H as H1 H2 H3. repeat split; auto. Qed.

Lemma q_lc_prod_inv : forall e A B, lc_trm (trm_prod e A B) ->
  lc_trm e /\ lc_trm A /\ exists L, forall x, x \notin L -> lc_trm (B ^ x).
Proof. intros. inversion H; subst. repeat split; auto. eauto. Qed.

Lemma q_af_open : forall C A, anno_free C -> anno_free A -> anno_free (C ^^ A).
Proof. unfold anno_free; intros. rewrite rem_open. rewrite H, H0. reflexivity. Qed.

Lemma q_W_intro : forall G, ok G ->
  (forall y e A, binds y (bind_sub e A) G -> lc_trm e /\ lc_trm A /\ anno_free e /\ anno_free A) ->
  q_W G.
Proof. intros. split; auto. Qed.

Lemma q_W_ok : forall G, q_W G -> ok G.
Proof. intros G [? ?]; auto. Qed.

Lemma q_W_binds : forall G y e A, q_W G -> binds y (bind_sub e A) G ->
  lc_trm e /\ lc_trm A /\ anno_free e /\ anno_free A.
Proof. intros G y e A [? H] Hb. eauto. Qed.

Ltac q_split := refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).

Lemma q_main : (forall G e1 e2 A, sub G e1 e2 A -> q_P G e1 e2 A) /\ (forall G, wf G -> q_W G).
Proof.
  apply q_sub_wf_ind; unfold q_P.
  Opaque q_W.
  - (* ax *) intros G Hw IH. q_split; try (constructor; auto; fail); auto.
  - (* var_refl *) intros G x A e Hw Hq Hbd.
    destruct (q_W_binds Hq Hbd) as [? [? [? ?]]]. q_split; auto; try (constructor; auto; fail).
  - (* var_trans *) intros G x e2 A e1 Hbd _ [? [? [? [? [? [? ?]]]]]].
    q_split; auto; try (constructor; auto; fail).
  - (* top *) intros G e A _ [? [? [? [? [? [? ?]]]]]]. q_split; auto; constructor.
  - (* top_refl *) intros G A _ [? [? [? [? [? [? ?]]]]]]. q_split; auto; constructor.
  - (* abs *) intros L G e1 A e2 e2' B _ IH1 _ IH2 _ IH3 _ IH4.
    destruct IH1 as [l1 [_ [lA1 [a1 [_ [aA1 Hq]]]]]].
    destruct (var_fresh (L \u fv_trm e2 \u fv_trm e2' \u fv_trm B)) as [y Fr].
    assert (Hy : y \notin L) by auto.
    destruct (IH3 y Hy) as [le2 [le2' [lB [ae2 [ae2' [aB _]]]]]].
    assert (L3 : forall x, x \notin L -> lc_trm (e2 ^ x)) by (intros x Hx; destruct (IH3 x Hx) as [? _]; auto).
    assert (L3' : forall x, x \notin L -> lc_trm (e2' ^ x)) by (intros x Hx; destruct (IH3 x Hx) as [_ [? _]]; auto).
    assert (L4 : forall x, x \notin L -> lc_trm (B ^ x)) by (intros x Hx; destruct (IH3 x Hx) as [_ [_ [? _]]]; auto).
    assert (fe2 : anno_free e2) by (eapply q_anno_free_open; [|eauto]; auto).
    assert (fe2' : anno_free e2') by (eapply q_anno_free_open; [|eauto]; auto).
    assert (fB : anno_free B) by (eapply q_anno_free_open; [|eauto]; auto).
    q_split.
    + apply lc_trm_abs with (L := L); auto.
    + apply lc_trm_abs with (L := L); auto.
    + apply lc_trm_prod with (L := L); auto.
    + unfold anno_free in *; simpl; rewrite a1, aA1, fe2; auto.
    + unfold anno_free in *; simpl; rewrite a1, aA1, fe2'; auto.
    + unfold anno_free in *; simpl; rewrite a1, aA1, fB; auto.
    + auto.
  - (* app *) intros G e1 A e2 C e3 B _ [l1 [l2 [lP [a1 [a2 [aP Hq]]]]]] _ [lA [l3 [lB [aA [a3 [aB _]]]]]].
    destruct (q_lc_prod_inv lP) as [? [? [L HL]]].
    destruct (q_af_prod aP) as [? [? aC]].
    q_split.
    + constructor; auto.
    + constructor; auto.
    + eapply c_lc_open; eauto.
    + unfold anno_free in *; simpl; rewrite a1, aA; auto.
    + unfold anno_free in *; simpl; rewrite a2, aA; auto.
    + apply q_af_open; auto.
    + auto.
  - (* prod *) intros L G e A B A' B' _ IH0 _ IH1 _ IH2 _ IH3 _ IH4.
    destruct IH1 as [le [_ [lA' [ae [_ [aA' Hq]]]]]].
    destruct IH2 as [lA [_ [_ [aA [_ [_ _]]]]]].
    destruct IH0 as [lA'2 [_ [_ [aA'2 [_ [_ _]]]]]].
    destruct (var_fresh (L \u fv_trm B \u fv_trm B')) as [y Fr].
    assert (Hy : y \notin L) by auto.
    destruct (IH3 y Hy) as [lBy [_ [_ [aBy _]]]].
    destruct (IH4 y Hy) as [_ [lB'y [_ [_ [aB'y _]]]]].
    assert (L3 : forall x, x \notin L -> lc_trm (B ^ x)) by (intros x Hx; destruct (IH3 x Hx) as [? _]; auto).
    assert (L4 : forall x, x \notin L -> lc_trm (B' ^ x)) by (intros x Hx; destruct (IH4 x Hx) as [_ [? _]]; auto).
    assert (fB : anno_free B) by (eapply q_anno_free_open; [|eauto]; auto).
    assert (fB' : anno_free B') by (eapply q_anno_free_open; [|eauto]; auto).
    q_split; try (constructor; auto; fail).
    + apply lc_trm_prod with (L := L); auto.
    + apply lc_trm_prod with (L := L); auto.
    + unfold anno_free in *; simpl; rewrite ae, aA, fB; auto.
    + unfold anno_free in *; simpl; rewrite ae, aA'2, fB'; auto.
    + auto.
  - (* castup *) intros G B e1 e2 A _ [lB [_ [_ [aB [_ [_ Hq]]]]]] _ [l1 [l2 [lA [a1 [a2 [aA _]]]]]] Hr.
    q_split; try (constructor; auto; fail); auto; unfold anno_free in *; simpl; rewrite ?aB, ?a1, ?a2; auto.
  - (* castdn *) intros G e1 e2 B A _ [lB [_ [_ [aB [_ [_ Hq]]]]]] _ [l1 [l2 [lA [a1 [a2 [aA _]]]]]] Hr.
    q_split; try (constructor; auto; fail); auto; unfold anno_free in *; simpl; rewrite ?aB, ?a1, ?a2; auto.
  - (* sub *) intros G e1 e2 B A _ [l1 [l2 [lA [a1 [a2 [aA Hq]]]]]] _ [_ [lB [_ [_ [aB [_ _]]]]]].
    q_split; auto.
  - (* wf_nil *) apply q_W_intro; [constructor|]. intros y e A Hb. exfalso. eapply binds_empty_inv; eauto.
  - (* wf_cons *) intros G x e A _ [le [_ [lA [ae [_ [aA Hq]]]]]] _ _ Hx.
    apply q_W_intro.
    + constructor; auto using q_W_ok.
    + intros y e0 A0 Hb. destruct (binds_push_inv Hb) as [[? ?]|[? ?]].
      * subst. inversion H0; subst. auto.
      * eapply q_W_binds; eauto.
Qed.

Lemma sub_facts : forall G e1 e2 A, sub G e1 e2 A ->
  lc_trm e1 /\ lc_trm e2 /\ lc_trm A /\
  anno_free e1 /\ anno_free e2 /\ anno_free A /\ ok G.
Proof.
  intros. destruct q_main as [H1 _]. destruct (H1 _ _ _ _ H) as [? [? [? [? [? [? ?]]]]]].
  q_split; auto using q_W_ok.
Qed.

Lemma wf_ok : forall G, wf G -> ok G.
Proof. intros. destruct q_main as [_ H2]. apply q_W_ok. apply H2; auto. Qed.
(* ---- M1 ---- *)

(* ---- term-level helpers ---- *)
Lemma m1_close_open_rec : forall t z k, z \notin fv_trm t ->
  close_trm_rec k z (open_trm_wrt_trm_rec k (trm_var_f z) t) = t.
Proof.
  induction t; intros z k Hz; simpl in *; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; notin_solve; fail);
  try (rewrite IHt; auto; fail).
  - case_nat; simpl; try case_var; auto.
  - case_var; auto.
Qed.

Lemma m1_close_open_inv : forall z t, z \notin fv_trm t -> close_trm z (t ^ z) = t.
Proof. intros. unfold close_trm, open_trm_wrt_trm. apply m1_close_open_rec; auto. Qed.

Lemma m1_subst_intro_rec : forall t x u k, x \notin fv_trm t ->
  [x ~> u] (open_trm_wrt_trm_rec k (trm_var_f x) t) = open_trm_wrt_trm_rec k u t.
Proof.
  induction t; intros x u k Hz; simpl in *; auto;
  try (rewrite IHt1; try rewrite IHt2; try rewrite IHt3; auto; notin_solve; fail);
  try (rewrite IHt; auto; fail).
  - case_nat; simpl; try case_var; auto.
  - case_var; auto.
Qed.

Lemma m1_subst_intro : forall t x u, x \notin fv_trm t -> [x ~> u] (t ^ x) = t ^^ u.
Proof. intros. unfold open_trm_wrt_trm. apply m1_subst_intro_rec; auto. Qed.

(* ---- environment helpers ---- *)
Lemma m1_dwf_inv : forall G x e A, dwf (G & x ~ bind_sub e A) ->
  exists e0 A0, e = [#e0#] /\ A = [#A0#] /\ x # G /\
    dtyping chk G e0 [#A0#] /\ dtyping chk G A0 trm_star.
Proof.
  intros G x e A H. inversion H.
  - exfalso. eapply empty_push_inv; eauto.
  - apply eq_push_inv in H0. destruct H0 as [? [Hb ?]]. subst.
    inversion Hb. subst. exists e0 A0. auto.
Qed.

Lemma m1_weak1 : forall d G y b e A,
  dtyping d G e A -> dwf (G & y ~ b) -> dtyping d (G & y ~ b) e A.
Proof.
  intros d G y b e A Ht Hw.
  assert (H1 : dtyping d (G & empty) e A) by (rewrite concat_empty_r; auto).
  assert (H2 : dwf (G & y ~ b & empty)) by (rewrite concat_empty_r; auto).
  pose proof (dtyping_weaken H1 H2) as H3.
  rewrite concat_empty_r in H3. auto.
Qed.

Lemma m1_rename : forall d G e A x0 y b T,
  dtyping d (G & x0 ~ bind_sub e A) b T -> y # G -> y <> x0 -> dsub G e e ->
  dtyping d (G & y ~ bind_sub e A) ([x0 ~> trm_var_f y] b) ([x0 ~> trm_var_f y] T).
Proof.
  intros d G e A x0 y b T Ht Hy Hyx Hs.
  assert (D1 : dwf (G & x0 ~ bind_sub e A)) by (eapply dtyping_dwf; eauto).
  destruct (m1_dwf_inv D1) as [e0 [A0 [E1 [E2 [Hx [H1 H2]]]]]]. subst e A.
  assert (Dy : dwf (G & y ~ bind_sub [#e0#] [#A0#])) by (apply dwf_cons; auto).
  assert (Dyx : dwf (G & y ~ bind_sub [#e0#] [#A0#] & x0 ~ bind_sub [#e0#] [#A0#])).
  { apply dwf_cons.
    - simpl_dom. notin_solve.
    - apply m1_weak1; auto.
    - apply m1_weak1; auto. }
  assert (Hw : dtyping d (G & y ~ bind_sub [#e0#] [#A0#] & x0 ~ bind_sub [#e0#] [#A0#]) b T).
  { apply (dtyping_weaken (E:=G) (F:=y ~ bind_sub [#e0#] [#A0#]) (G:=x0 ~ bind_sub [#e0#] [#A0#])); auto. }
  assert (Hvar : dtyping inf (G & y ~ bind_sub [#e0#] [#A0#]) (trm_var_f y) [#A0#]).
  { apply dtyping_var with (e := [#e0#]); auto. }
  assert (Hv2 : dsub (G & y ~ bind_sub [#e0#] [#A0#]) (trm_var_f y) [#e0#]).
  { eapply dsub_var_trans; [apply binds_push_eq|].
    assert (Hs1 : dsub (G & empty) [#e0#] [#e0#]) by (rewrite concat_empty_r; auto).
    assert (Hs0 : ok (G & y ~ bind_sub [#e0#] [#A0#] & empty)) by (rewrite concat_empty_r; apply dwf_ok; auto).
    pose proof (dsub_weaken (F:=y ~ bind_sub [#e0#] [#A0#]) Hs1 Hs0) as Hs3.
    rewrite concat_empty_r in Hs3. auto. }
  assert (Hw' : dtyping d (G & y ~ bind_sub [#e0#] [#A0#] & x0 ~ bind_sub [#e0#] [#A0#] & empty) b T)
    by (rewrite concat_empty_r; auto).
  assert (Han : anno_free (trm_var_f y)) by reflexivity.
  pose proof (dtyping_subst_plain Hw' Hvar Han Hv2) as Hs2.
  unfold subst_env in Hs2. rewrite map_empty in Hs2. rewrite concat_empty_r in Hs2.
  auto.
Qed.

Lemma m1_unif : forall d G e A x0 b T,
  dtyping d (G & x0 ~ bind_sub e A) b T -> dsub G e e ->
  forall y, y # G -> y <> x0 ->
  dtyping d (G & y ~ bind_sub e A) ((close_trm x0 b) ^ y) ([x0 ~> trm_var_f y] T).
Proof.
  intros d G e A x0 b T Ht Hs y Hy Hyx.
  destruct (dtyping_lc Ht) as [lcb _].
  rewrite close_subst_var; auto.
  eapply m1_rename; eauto.
Qed.

Lemma m1_close_erase : forall z b t, [#b#] = t ^ z -> z \notin fv_trm t ->
  [# close_trm z b #] = t.
Proof. intros. rewrite rem_close, H. apply m1_close_open_inv; auto. Qed.

Lemma m1_body : forall d G e A x0 b B,
  dtyping d (G & x0 ~ bind_sub e A) b (B ^ x0) -> dsub G e e -> x0 \notin fv_trm B ->
  forall y, y # G -> y <> x0 ->
  dtyping d (G & y ~ bind_sub e A) ((close_trm x0 b) ^ y) (B ^ y).
Proof.
  intros d G e A x0 b B H H0 H1 y H2 H3. pose proof (m1_unif H H0 H2 H3) as H5.
  rewrite m1_subst_intro in H5; auto.
Qed.

Definition m1_P (G : env) (e1 e2 A : trm) : Prop :=
  dsub G e1 e2 /\
  exists e1' e2', dtyping inf G e1' A /\ dtyping inf G e2' A /\
    [#e1'#] = e1 /\ [#e2'#] = e2 /\
    exists A', dtyping chk G A' trm_star /\ [#A'#] = A.

Scheme m1_sub_ind := Induction for sub Sort Prop
with m1_wf_ind := Induction for wf Sort Prop.
Combined Scheme m1_sub_wf_ind from m1_sub_ind, m1_wf_ind.

Theorem m1_main :
  (forall G e1 e2 A, sub G e1 e2 A -> m1_P G e1 e2 A) /\
  (forall G, wf G -> dwf G).
Proof.
  apply (m1_sub_wf_ind (fun G e1 e2 A _ => m1_P G e1 e2 A) (fun G _ => dwf G)).
  - (* sub_ax *)
    intros G w IH.
    split. { apply dsub_star. apply dwf_ok; auto. }
    exists trm_star, trm_star.
    refine (conj (dtyping_star IH) (conj (dtyping_star IH) (conj eq_refl (conj eq_refl _)))).
    exists trm_star. split; [apply dtyping_chk; apply dtyping_star; auto | reflexivity].
  - (* sub_var_refl *)
    intros G x A e w IH hb.
    split. { eapply dsub_var_refl; [apply dwf_ok; eauto | eauto]. }
    exists (trm_var_f x), (trm_var_f x).
    refine (conj (dtyping_var IH hb) (conj (dtyping_var IH hb) (conj eq_refl (conj eq_refl _)))).
    destruct (dwf_binds_star IH hb) as [A' [h1 h2]]. exists A'. auto.
  - (* sub_var_trans *)
    intros G x e2 A e1 hb s IH.
    destruct IH as [ds [p1 [p2 [t1 [t2 [r1 [r2 [A' [c r]]]]]]]]].
    split. { eapply dsub_var_trans; eauto. }
    exists (trm_var_f x), p2.
    refine (conj (dtyping_var (dtyping_dwf t1) hb) (conj t2 (conj eq_refl (conj r2 _)))).
    exists A'; auto.
  - (* sub_top *)
    intros G e A s IH.
    destruct IH as [ds [p1 [p2 [t1 [t2 [r1 [r2 [A' [c r]]]]]]]]].
    destruct (sub_facts s) as (lc1 & _ & _ & af1 & _ & afA & okG).
    split. { apply dsub_top; auto. }
    exists p1, (trm_anno trm_top A').
    refine (conj t1 (conj _ (conj r1 (conj eq_refl _)))).
    + rewrite <- r. apply dtyping_anno; auto. apply dtyping_top; auto.
    + exists A'; auto.
  - (* sub_top_refl *)
    intros G A s IH.
    destruct IH as [ds [a1 [a2 [t1 [t2 [r1 [r2 [A' [c r]]]]]]]]].
    destruct (sub_facts s) as (lc1 & _ & _ & af1 & _ & afA & okG).
    split. { apply dsub_top; auto. constructor. }
    assert (Hi : dtyping inf G (trm_anno trm_top a1) A).
    { rewrite <- r1. apply dtyping_anno; auto. apply dtyping_top. apply dtyping_chk; auto. apply dtyping_chk; auto. }
    exists (trm_anno trm_top a1), (trm_anno trm_top a1).
    refine (conj Hi (conj Hi (conj eq_refl (conj eq_refl _)))).
    exists a1. split; [apply dtyping_chk; auto | auto].
  - (* sub_abs *)
    intros L G e1 A e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4.
    destruct IH1 as [ds1 [p1 [p1' [t1 [t1' [r1 [r1' [A1 [c1 rr1]]]]]]]]].
    destruct IH2 as [ds2 [a1 [a1' [u1 [u1' [q1 [q1' [A2 [c2 rr2]]]]]]]]].
    destruct (sub_facts s1) as (lce1 & _ & lcA & afe1 & _ & afA & okG).
    clear t1' r1' c1 rr1 A1 u1' q1' c2 rr2 A2.
    subst e1 A.
    destruct (var_fresh (L \u dom G \u fv_trm e2 \u fv_trm e2' \u fv_trm B)) as [x0 Fr].
    assert (Hx0 : x0 \notin L) by notin_solve.
    destruct (IH3 x0 Hx0) as [ds3 [b1 [b2 [v1 [v2 [w1 [w2 [B1 [cB1 rB1]]]]]]]]].
    destruct (IH4 x0 Hx0) as [ds4 [d1 [d2 [z1 [z2 [y1 [y2 [B4 [cB4 rB4]]]]]]]]].
    assert (Hc1 : dtyping chk G p1 [#a1#]) by (apply dtyping_chk; auto).
    assert (Hc2 : dtyping chk G a1 trm_star) by (apply dtyping_chk; auto).
    assert (Hfy : forall y, y \notin dom G \u \{x0} -> y # G /\ y <> x0).
    { intros y Hy. split; [notin_solve|]. intro Heq. subst. notin_false. }
    split.
    { apply dsub_lam with (L := L); [auto|].
      intros x Hx. unfold anno_free in afe1, afA. rewrite afe1, afA.
      exact (proj1 (IH3 x Hx)). }
    exists (trm_abs p1 a1 (close_trm x0 b1)), (trm_abs p1 a1 (close_trm x0 b2)).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + apply dtyping_lam with (L := dom G \u \{x0}); auto.
      intros y Hy. destruct (Hfy y Hy) as [Hy1 Hy2].
      apply m1_body; auto; try notin_solve.
    + apply dtyping_lam with (L := dom G \u \{x0}); auto.
      intros y Hy. destruct (Hfy y Hy) as [Hy1 Hy2].
      apply m1_body; auto; try notin_solve.
    + simpl. rewrite (@m1_close_erase x0 b1 _ w1); auto; try notin_solve.
    + simpl. rewrite (@m1_close_erase x0 b2 _ w2); auto; try notin_solve.
    + exists (trm_prod p1 a1 (close_trm x0 d1)).
      split.
      * apply dtyping_chk. apply dtyping_pi with (L := dom G \u \{x0}); auto.
        intros y Hy. destruct (Hfy y Hy) as [Hy1 Hy2].
        apply dtyping_chk in z1.
        pose proof (@m1_body chk G [#p1#] [#a1#] x0 d1 trm_star z1 ds1 ltac:(simpl; notin_solve) y Hy1 Hy2) as H.
        exact H.
      * simpl. rewrite (@m1_close_erase x0 d1 _ y1); auto; try notin_solve.
  - (* sub_app *)
    intros G e1 A e2 C e3 B s1 IH1 s2 IH2.
    destruct IH1 as [ds1 [p1 [p2 [t1 [t2 [r1 [r2 [P [cP rP]]]]]]]]].
    destruct IH2 as [ds2 [a1 [a2 [u1 [u2 [q1 [q2 [Bw [cB rB]]]]]]]]].
    destruct (sub_facts s2) as (lcA & _ & _ & afA & _ & _ & okG).
    clear u2 q2 a2.
    subst A.
    split. { apply dsub_app; auto. }
    exists (trm_app p1 a1), (trm_app p2 a1).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + eapply dtyping_app; [apply dtyping_chk; exact u1 | exact ds2 | exact t1].
    + eapply dtyping_app; [apply dtyping_chk; exact u1 | exact ds2 | exact t2].
    + simpl. rewrite r1. auto.
    + simpl. rewrite r2. auto.
    + destruct (dtyping_pi_inv cP rP) as [e3' [B' [C' [L0 [h1 [h2 [h3 [h4 [h5 h6]]]]]]]]].
      destruct (var_fresh (L0 \u fv_trm C)) as [x Fr].
      assert (Hx : x \notin L0) by notin_solve.
      assert (Hc' : dtyping chk (G & x ~ bind_sub e3 B & empty) (C' ^ x) trm_star)
        by (rewrite concat_empty_r; apply h6; auto).
      destruct (dtyping_subst_chk_exact Hc' eq_refl u1 ds2) as [t' [h7 h8]].
      unfold subst_env in h8. rewrite map_empty, concat_empty_r in h8.
      simpl in h8.
      exists t'. split; auto.
      rewrite h7, rem_open. simpl. rewrite h3.
      apply m1_subst_intro. notin_solve.
  - (* sub_prod *)
    intros L G e A B A' B' s0 IH0 s1 IH1 s2 IH2 s3 IH3 s4 IH4.
    destruct IH0 as [ds0 [w1 [w2 [tw1 [tw2 [rw1 [rw2 [As [cs rs]]]]]]]]].
    destruct IH1 as [ds1 [p1 [p1' [t1 [t1' [r1 [r1' [A1 [c1 rr1]]]]]]]]].
    destruct IH2 as [ds2 [a1 [a1' [u1 [u1' [q1 [q1' [A2 [c2 rr2]]]]]]]]].
    clear tw2 rw2 w2 cs rs As t1' r1' c1 rr1 A1 u1' q1' c2 rr2 A2.
    subst A A' e.
    destruct (var_fresh (L \u dom G \u fv_trm B \u fv_trm B')) as [x0 Fr].
    assert (Hx0 : x0 \notin L) by notin_solve.
    destruct (IH3 x0 Hx0) as [ds3 [b1 [b2 [v1 [v2 [k1 [k2 [B1 [cB1 rB1]]]]]]]]].
    destruct (IH4 x0 Hx0) as [ds4 [d1 [d2 [z1 [z2 [y1 [y2 [B4 [cB4 rB4]]]]]]]]].
    assert (Hfy : forall y, y \notin dom G \u \{x0} -> y # G /\ y <> x0).
    { intros y Hy. split; [notin_solve|]. intro Heq. subst. notin_false. }
    assert (Hdw : dwf G) by (eapply dtyping_dwf; eauto).
    split.
    { eapply dsub_pi with (L := L); [exact ds0|].
      intros x Hx. rewrite !rem_idem.
      exact (proj1 (IH4 x Hx)). }
    assert (Hs1 : dtyping chk G p1 a1).
    { eapply dtyping_sub; [exact t1 | exact ds0 | apply dtyping_chk; exact u1]. }
    exists (trm_prod (trm_anno p1 a1) a1 (close_trm x0 b1)), (trm_prod p1 w1 (close_trm x0 d2)).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + apply dtyping_pi with (L := dom G \u \{x0}).
      * simpl. apply dtyping_chk. apply dtyping_anno; auto.
        apply dtyping_chk; auto.
      * apply dtyping_chk; auto.
      * intros y Hy. destruct (Hfy y Hy) as [Hy1 Hy2].
        simpl.
        apply dtyping_chk in v1.
        pose proof (@m1_body chk G [#p1#] [#a1#] x0 b1 trm_star v1 ds1 ltac:(simpl; notin_solve) y Hy1 Hy2) as H.
        exact H.
    + apply dtyping_pi with (L := dom G \u \{x0}).
      * apply dtyping_chk; auto.
      * apply dtyping_chk; auto.
      * intros y Hy. destruct (Hfy y Hy) as [Hy1 Hy2].
        apply dtyping_chk in z2.
        pose proof (@m1_body chk G [#p1#] [#w1#] x0 d2 trm_star z2 ds1 ltac:(simpl; notin_solve) y Hy1 Hy2) as H.
        exact H.
    + simpl. rewrite (@m1_close_erase x0 b1 _ k1); auto; try notin_solve.
    + simpl. rewrite (@m1_close_erase x0 d2 _ y2); auto; try notin_solve.
    + exists trm_star. split; [apply dtyping_chk; apply dtyping_star; auto | reflexivity].
  - (* sub_castup *)
    intros G B e1 e2 A s1 IH1 s2 IH2 hr.
    destruct IH1 as [ds1 [b1 [b1' [t1 [t1' [r1 [r1' [A1 [c1 rr1]]]]]]]]].
    destruct IH2 as [ds2 [p1 [p2 [t2 [t2' [r2 [r2' [A2 [c2 rr2]]]]]]]]].
    destruct (sub_facts s1) as (lcB & _ & _ & afB & _ & _ & okG).
    destruct (sub_facts s2) as (_ & _ & lcA & _ & _ & afA & _).
    subst B.
    assert (hr' : reduct [#b1#] [#A#]) by (unfold anno_free in afA; rewrite afA; auto).
    split. { apply dsub_castup; auto. }
    exists (trm_castup b1 p1), (trm_castup b1 p2).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + eapply dtyping_castup; eauto. apply dtyping_chk; auto.
    + eapply dtyping_castup; eauto. apply dtyping_chk; auto.
    + simpl. rewrite r2. auto.
    + simpl. rewrite r2'. auto.
    + exists b1. split; [apply dtyping_chk; auto | auto].
  - (* sub_castdn *)
    intros G e1 e2 B A s1 IH1 s2 IH2 hr.
    destruct IH1 as [ds1 [b1 [b1' [t1 [t1' [r1 [r1' [A1 [c1 rr1]]]]]]]]].
    destruct IH2 as [ds2 [p1 [p2 [t2 [t2' [r2 [r2' [A2 [c2 rr2]]]]]]]]].
    destruct (sub_facts s1) as (lcB & _ & _ & afB & _ & _ & okG).
    destruct (sub_facts s2) as (_ & _ & lcA & _ & _ & afA & _).
    subst B.
    assert (hr' : reduct [#A#] [#b1#]) by (unfold anno_free in afA; rewrite afA; auto).
    assert (Hb : dtyping chk G b1 trm_star) by (apply dtyping_chk; auto).
    split. { apply dsub_castdn; auto. }
    exists (trm_anno (trm_castdn p1) b1), (trm_anno (trm_castdn p2) b1).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + apply dtyping_anno; auto. eapply dtyping_castdn; eauto.
    + apply dtyping_anno; auto. eapply dtyping_castdn; eauto.
    + simpl. rewrite r2. auto.
    + simpl. rewrite r2'. auto.
    + exists b1. split; auto.
  - (* sub_sub *)
    intros G e1 e2 B A s1 IH1 s2 IH2.
    destruct IH1 as [ds1 [p1 [p2 [t1 [t2 [r1 [r2 [A1 [c1 rr1]]]]]]]]].
    destruct IH2 as [ds2 [a1 [b1 [u1 [u2 [q1 [q2 [A2 [c2 rr2]]]]]]]]].
    subst B.
    assert (Hb : dtyping chk G b1 trm_star) by (apply dtyping_chk; auto).
    assert (Hs1 : dtyping chk G p1 b1) by (eapply dtyping_sub; eauto).
    assert (Hs2 : dtyping chk G p2 b1) by (eapply dtyping_sub; eauto).
    split. { auto. }
    exists (trm_anno p1 b1), (trm_anno p2 b1).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + apply dtyping_anno; auto.
    + apply dtyping_anno; auto.
    + simpl. auto.
    + simpl. auto.
    + exists b1. split; auto.
  - (* wf_nil *)
    apply dwf_nil.
  - (* wf_cons *)
    intros G x e A s1 IH1 s2 IH2 hx.
    destruct IH1 as [ds1 [p1 [p1' [t1 [t1' [r1 [r1' [A1 [c1 rr1]]]]]]]]].
    destruct IH2 as [ds2 [a1 [a1' [u1 [u1' [q1 [q1' [A2 [c2 rr2]]]]]]]]].
    clear t1' r1' c1 rr1 A1 u1' q1' c2 rr2 A2.
    subst e A.
    apply dwf_cons; auto.
    + apply dtyping_chk; auto.
    + apply dtyping_chk; auto.
Qed.

Theorem sub_to_bidir : forall G e1 e2 A,
  sub G e1 e2 A ->
  dsub G e1 e2 /\
  exists e1' e2',
    dtyping inf G e1' A /\ dtyping inf G e2' A /\
    [#e1'#] = e1 /\ [#e2'#] = e2.
Proof.
  intros G e1 e2 A H.
  destruct m1_main as [Hm _].
  destruct (Hm _ _ _ _ H) as [ds [p1 [p2 [t1 [t2 [r1 [r2 _]]]]]]].
  split; auto.
  exists p1, p2. auto.
Qed.
(* ---- SB ---- *)

(* Induction principle for sub only (wf premises are plain hypotheses). *)
Lemma sb_sub_ind : forall (P : env -> trm -> trm -> trm -> Prop),
  (forall G, wf G -> P G trm_star trm_star trm_star) ->
  (forall G x A e, wf G -> binds x (bind_sub e A) G -> P G (trm_var_f x) (trm_var_f x) A) ->
  (forall G x e2 A e1, binds x (bind_sub e1 A) G -> sub G e1 e2 A -> P G e1 e2 A ->
     P G (trm_var_f x) e2 A) ->
  (forall G e A, sub G e e A -> P G e e A -> P G e trm_top A) ->
  (forall G A, sub G A A trm_star -> P G A A trm_star -> P G trm_top trm_top A) ->
  (forall L G e1 A e2 e2' B,
     sub G e1 e1 A -> P G e1 e1 A ->
     sub G A A trm_star -> P G A A trm_star ->
     (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (e2 ^ x) (e2' ^ x) (B ^ x)) ->
     (forall x, x \notin L -> P (G & x ~ bind_sub e1 A) (e2 ^ x) (e2' ^ x) (B ^ x)) ->
     (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (B ^ x) (B ^ x) trm_star) ->
     (forall x, x \notin L -> P (G & x ~ bind_sub e1 A) (B ^ x) (B ^ x) trm_star) ->
     P G (trm_abs e1 A e2) (trm_abs e1 A e2') (trm_prod e1 A B)) ->
  (forall G e1 A e2 C e3 B,
     sub G e1 e2 (trm_prod e3 B C) -> P G e1 e2 (trm_prod e3 B C) ->
     sub G A e3 B -> P G A e3 B ->
     P G (trm_app e1 A) (trm_app e2 A) (C ^^ A)) ->
  (forall L G e A B A' B',
     sub G A' A trm_star -> P G A' A trm_star ->
     sub G e e A' -> P G e e A' ->
     sub G A A trm_star -> P G A A trm_star ->
     (forall x, x \notin L -> sub (G & x ~ bind_sub e A) (B ^ x) (B ^ x) trm_star) ->
     (forall x, x \notin L -> P (G & x ~ bind_sub e A) (B ^ x) (B ^ x) trm_star) ->
     (forall x, x \notin L -> sub (G & x ~ bind_sub e A') (B ^ x) (B' ^ x) trm_star) ->
     (forall x, x \notin L -> P (G & x ~ bind_sub e A') (B ^ x) (B' ^ x) trm_star) ->
     P G (trm_prod e A B) (trm_prod e A' B') trm_star) ->
  (forall G B e1 e2 A,
     sub G B B trm_star -> P G B B trm_star ->
     sub G e1 e2 A -> P G e1 e2 A -> reduct B A ->
     P G (trm_castup B e1) (trm_castup B e2) B) ->
  (forall G e1 e2 B A,
     sub G B B trm_star -> P G B B trm_star ->
     sub G e1 e2 A -> P G e1 e2 A -> reduct A B ->
     P G (trm_castdn e1) (trm_castdn e2) B) ->
  (forall G e1 e2 B A,
     sub G e1 e2 A -> P G e1 e2 A -> sub G A B trm_star -> P G A B trm_star ->
     P G e1 e2 B) ->
  forall G e1 e2 A, sub G e1 e2 A -> P G e1 e2 A.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  intros G e1 e2 A H.
  destruct (q_sub_wf_ind (fun G e1 e2 A _ => P G e1 e2 A) (fun G _ => True)) as [R _].
  - intros; apply H1; auto.
  - intros; eapply H2; eauto.
  - intros; eapply H3; eauto.
  - intros; eapply H4; eauto.
  - intros; eapply H5; eauto.
  - intros; eapply H6; eauto.
  - intros; eapply H7; eauto.
  - intros; eapply H8; eauto.
  - intros; eapply H9; eauto.
  - intros; eapply H10; eauto.
  - intros; eapply H11; eauto.
  - exact I.
  - intros; exact I.
  - exact (R G e1 e2 A H).
Qed.


Lemma sub_wf_of_sub : forall G e1 e2 A, sub G e1 e2 A -> wf G.
Proof.
  intros G e1 e2 A H. induction H using sb_sub_ind; auto.
Qed.

Lemma sb_wf_inv : forall G x b, wf (G & x ~ b) ->
  exists e A, b = bind_sub e A /\ sub G e e A /\ sub G A A trm_star /\ x # G.
Proof.
  intros G x b H. inversion H; subst.
  - exfalso. eapply empty_push_inv; eauto.
  - lets (E1&E2&E3): eq_push_inv H0. subst. eauto 10.
Qed.

Lemma sb_wf_push : forall G x e A,
  sub G e e A -> sub G A A trm_star -> x # G -> wf (G & x ~ bind_sub e A).
Proof. intros. constructor; auto. Qed.


Lemma sb_wk_body : forall E F G0 x b a1 a2 a3,
  (forall E' F' G', E & G0 & x ~ b = E' & G' -> wf (E' & F' & G') ->
     sub (E' & F' & G') a1 a2 a3) ->
  wf (E & F & G0 & x ~ b) -> sub (E & F & G0 & x ~ b) a1 a2 a3.
Proof.
  intros E F G0 x b a1 a2 a3 H HW.
  rewrite <- concat_assoc in HW. rewrite <- concat_assoc.
  apply (H E F (G0 & x ~ b)); [symmetry; apply concat_assoc | auto].
Qed.

Definition sb_Wk (G : env) : Prop :=
  forall G' x e A, G = G' & x ~ bind_sub e A ->
  forall E F G0, G' = E & G0 -> wf (E & F & G0) -> sub (E & F & G0) A A trm_star.

Definition sb_Pw (G : env) (e1 e2 A : trm) : Prop :=
  sb_Wk G /\ forall E F G0, G = E & G0 -> wf (E & F & G0) -> sub (E & F & G0) e1 e2 A.

Ltac sb_cof IH Hs1 Hs2 :=
  intros x Hx; apply sb_wk_body; [apply (proj2 (IH x ltac:(notin_solve))) |
    apply sb_wf_push; [exact Hs1 | exact Hs2 | notin_solve]].

Lemma sb_weaken_main : (forall G e1 e2 A, sub G e1 e2 A -> sb_Pw G e1 e2 A) /\
  (forall G, wf G -> sb_Wk G).
Proof.
  apply q_sub_wf_ind; unfold sb_Pw.
  - intros G Hw IHw. split; [exact IHw|]. intros E F G0 EG HW; constructor; auto.
  - intros G x A e Hw IHw Hb. split; [exact IHw|]. intros E F G0 EG HW; subst.
    eapply sub_var_refl; eauto. eapply binds_weaken; eauto using wf_ok.
  - intros G x e2 A e1 Hb s IH. split; [exact (proj1 IH)|]. intros E F G0 EG HW; subst.
    eapply sub_var_trans; [|apply (proj2 IH); auto].
    eapply binds_weaken; eauto using wf_ok.
  - intros G e A s IH. split; [exact (proj1 IH)|]. intros E F G0 EG HW.
    constructor; apply (proj2 IH); auto.
  - intros G A s IH. split; [exact (proj1 IH)|]. intros E F G0 EG HW.
    constructor; apply (proj2 IH); auto.
  - intros L G e1 A e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4.
    split; [exact (proj1 IH1)|]. intros E0 F G0 EG HW. subst.
    assert (Hs1 := proj2 IH1 E0 F G0 eq_refl HW); assert (Hs2 := proj2 IH2 E0 F G0 eq_refl HW).
    apply sub_abs with (L := L \u dom (E0 & F & G0)); auto.
    + sb_cof IH3 Hs1 Hs2.
    + sb_cof IH4 Hs1 Hs2.
  - intros G e1 A e2 C e3 B s1 IH1 s2 IH2. split; [exact (proj1 IH1)|]. intros E F G0 EG HW.
    econstructor; [apply (proj2 IH1) | apply (proj2 IH2)]; eauto.
  - intros L G e A B A' B' s0 IH0 s1 IH1 s2 IH2 s3 IH3 s4 IH4.
    split; [exact (proj1 IH1)|]. intros E0 F G0 EG HW. subst.
    assert (Hs0 := proj2 IH0 E0 F G0 eq_refl HW).
    assert (Hs1 := proj2 IH1 E0 F G0 eq_refl HW); assert (Hs2 := proj2 IH2 E0 F G0 eq_refl HW).
    apply sub_prod with (L := L \u dom (E0 & F & G0)); auto.
    + sb_cof IH3 (@sub_sub _ _ _ _ _ Hs1 Hs0) Hs2.
    + intros x Hx.
      assert (Hs3 : sub (E0 & F & G0) A' A' trm_star).
      { exact (proj1 (IH4 x ltac:(notin_solve)) (E0 & G0) x e A' eq_refl E0 F G0 eq_refl HW). }
      apply sb_wk_body; [apply (proj2 (IH4 x ltac:(notin_solve))) | apply sb_wf_push; [exact Hs1 | exact Hs3 | notin_solve]].

  - intros G B e1 e2 A s1 IH1 s2 IH2 Hr. split; [exact (proj1 IH1)|]. intros E F G0 EG HW.
    econstructor; [apply (proj2 IH1) | apply (proj2 IH2) |]; eauto.
  - intros G e1 e2 B A s1 IH1 s2 IH2 Hr. split; [exact (proj1 IH1)|]. intros E F G0 EG HW.
    econstructor; [apply (proj2 IH1) | apply (proj2 IH2) |]; eauto.
  - intros G e1 e2 B A s1 IH1 s2 IH2. split; [exact (proj1 IH1)|]. intros E F G0 EG HW.
    eapply sub_sub; [apply (proj2 IH1) | apply (proj2 IH2)]; eauto.
  - intros G' x e A H. exfalso. eapply empty_push_inv; eauto.
  - intros G x e A s1 IH1 s2 IH2 n G' y e' A' Heq E F G0 EG HW.
    lets (E1&E2&E3): eq_push_inv Heq. injection E2 as E4 E5. subst.
    apply (proj2 IH2); auto.
Qed.

Lemma sub_weaken : forall E F G e1 e2 A,
  sub (E & G) e1 e2 A -> wf (E & F & G) -> sub (E & F & G) e1 e2 A.
Proof.
  intros. destruct sb_weaken_main as [H1 _].
  exact (proj2 (H1 _ _ _ _ H) E F G eq_refl H0).
Qed.

Lemma sb_weaken_push : forall G x b e1 e2 A,
  sub G e1 e2 A -> wf (G & x ~ b) -> sub (G & x ~ b) e1 e2 A.
Proof.
  intros G x b e1 e2 A H HW.
  assert (E : G & x ~ b = G & x ~ b & empty) by (rewrite concat_empty_r; auto).
  assert (E' : G = G & empty) by (rewrite concat_empty_r; auto).
  rewrite E. apply sub_weaken; rewrite <- ?E; rewrite <- ?E'; auto.
Qed.

Lemma wf_binds_sub : forall G x e A, wf G -> binds x (bind_sub e A) G ->
  sub G e e A /\ sub G A A trm_star.
Proof.
  intros G. induction G using env_ind; intros x0 e0 A0 H Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - destruct (sb_wf_inv H) as (e1&A1&Eb&S1&S2&Fr). subst v.
    destruct (binds_push_inv Hb) as [[? ?]|[? ?]].
    + subst. inversion H1; subst. split; apply sb_weaken_push; auto.
    + destruct (IHG _ _ _ (sub_wf_of_sub S1) H1).
      split; apply sb_weaken_push; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Inversion lemmas *)

Lemma sub_inv_star_l : forall G e2 T, sub G trm_star e2 T ->
  e2 = trm_star \/ e2 = trm_top.
Proof.
  intros G e2 T H. remember trm_star as e1 eqn:E. revert E.
  induction H using sb_sub_ind; intros E; try discriminate; auto.
Qed.

Lemma sub_inv_top_l : forall G e2 T, sub G trm_top e2 T -> e2 = trm_top.
Proof.
  intros G e2 T H. remember trm_top as e1 eqn:E. revert E.
  induction H using sb_sub_ind; intros E; try discriminate; auto.
Qed.

Lemma sub_inv_prod_l : forall G e A B e2 T, sub G (trm_prod e A B) e2 T ->
  e2 = trm_top \/ exists L A' B', e2 = trm_prod e A' B' /\
    sub G A' A trm_star /\ sub G e e A' /\ sub G A A trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e A) (B ^ x) (B ^ x) trm_star) /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e A') (B ^ x) (B' ^ x) trm_star).
Proof.
  intros G e A B e2 T H. remember (trm_prod e A B) as e1 eqn:E. revert e A B E.
  induction H using sb_sub_ind; intros e0 A0 B0 E; try discriminate; auto.
  - injection E as <- <- <-. right. eexists L, A', B'. eauto 10.
Qed.

Lemma sub_inv_abs_l : forall G e1 A e2 e T, sub G (trm_abs e1 A e2) e T ->
  e = trm_top \/ exists L e2' B, e = trm_abs e1 A e2' /\
    sub G e1 e1 A /\ sub G A A trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (e2 ^ x) (e2' ^ x) (B ^ x)) /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (B ^ x) (B ^ x) trm_star).
Proof.
  intros G e1 A e2 e T H. remember (trm_abs e1 A e2) as e0 eqn:E. revert e1 A e2 E.
  induction H using sb_sub_ind; intros a b c E; try discriminate; auto.
  - injection E as <- <- <-. right. eexists L, e2', B. eauto 10.
Qed.

Lemma sub_inv_app_l : forall G e1 A e T, sub G (trm_app e1 A) e T ->
  e = trm_top \/ exists e2 e3 B C, e = trm_app e2 A /\
    sub G e1 e2 (trm_prod e3 B C) /\ sub G A e3 B.
Proof.
  intros G e1 A e T H. remember (trm_app e1 A) as e0 eqn:E. revert e1 A E.
  induction H using sb_sub_ind; intros a b E; try discriminate; auto.
  - injection E as <- <-. right. eauto 10.
Qed.

Lemma sub_inv_castup_l : forall G B e1 e T, sub G (trm_castup B e1) e T ->
  e = trm_top \/ exists e2 A, e = trm_castup B e2 /\
    sub G B B trm_star /\ sub G e1 e2 A /\ reduct B A.
Proof.
  intros G B e1 e T H. remember (trm_castup B e1) as e0 eqn:E. revert B e1 E.
  induction H using sb_sub_ind; intros a b E; try discriminate; auto.
  - injection E as <- <-. right. eauto 10.
Qed.

Lemma sub_inv_castdn_l : forall G e1 e T, sub G (trm_castdn e1) e T ->
  e = trm_top \/ exists e2 B A, e = trm_castdn e2 /\
    sub G B B trm_star /\ sub G e1 e2 A /\ reduct A B.
Proof.
  intros G e1 e T H. remember (trm_castdn e1) as e0 eqn:E. revert e1 E.
  induction H using sb_sub_ind; intros a E; try discriminate; auto.
  - injection E as <-. right. eauto 10.
Qed.

Lemma sub_inv_var_l : forall G x e2 T, sub G (trm_var_f x) e2 T ->
  exists e1 A0, binds x (bind_sub e1 A0) G /\
    (e2 = trm_var_f x \/ sub G e1 e2 A0).
Proof.
  intros G x e2 T H. remember (trm_var_f x) as e0 eqn:E. revert x E.
  induction H using sb_sub_ind; intros y E; try discriminate.
  - injection E as <-. eauto.
  - injection E as <-. eauto.
  - subst. destruct (IHsub y eq_refl) as (e1&A0&Hb&_).
    exists e1, A0. split; auto. right.
    destruct (wf_binds_sub (sub_wf_of_sub H) Hb) as [S1 _].
    constructor; auto.
  - eapply IHsub1; eauto.
Qed.

Lemma sub_inv_var_l' : forall G x e2 T, sub G (trm_var_f x) e2 T ->
  e2 = trm_var_f x \/ exists e1 A0, binds x (bind_sub e1 A0) G /\ sub G e1 e2 A0.
Proof.
  intros. destruct (sub_inv_var_l H) as (e1&A0&Hb&[?|?]); eauto.
Qed.
(* ---- P0 ---- *)

(* ---------------- P0: basic sub/wf facts ---------------- *)
Lemma sub_wf : forall G a b T, sub G a b T -> wf G.
Proof. intros. eapply sub_wf_of_sub; eauto. Qed.

Lemma wf_push_inv : forall G x e A, wf (G & x ~ bind_sub e A) ->
  wf G /\ x # G /\ sub G e e A /\ sub G A A trm_star.
Proof.
  intros G x e A H. destruct (sb_wf_inv H) as (e0&A0&Eb&S1&S2&Fr).
  injection Eb as <- <-. splits; auto. eapply sub_wf_of_sub; eauto.
Qed.

Lemma wf_binds : forall G x e A, wf G -> binds x (bind_sub e A) G ->
  sub G e e A /\ sub G A A trm_star.
Proof. intros. eapply wf_binds_sub; eauto. Qed.

(* ---- sub_refl_l ---- *)
Lemma sub_refl_l : forall G a b T, sub G a b T -> sub G a a T.
Proof.
  intros G a b T H. induction H using sb_sub_ind.
  - constructor; auto.
  - eapply sub_var_refl; eauto.
  - eapply sub_var_refl; eauto. eapply sub_wf_of_sub; eauto.
  - auto.
  - apply sub_top_refl; auto.
  - apply sub_abs with (L := L); auto.
  - econstructor; eauto.
  - apply sub_prod with (L := L); auto.
    eapply sub_sub; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - eapply sub_sub; eauto.
Qed.

(* ---- sub_fv ---- *)
Definition p0_W (G : env) : Prop :=
  forall x e A, binds x (bind_sub e A) G -> fv_trm e \c dom G /\ fv_trm A \c dom G.

Definition p0_P (G : env) (a b T : trm) : Prop :=
  fv_trm a \c dom G /\ fv_trm b \c dom G /\ fv_trm T \c dom G.

Lemma p0_sub_union : forall (A B D : fset var), A \c D -> B \c D -> A \u B \c D.
Proof. intros A B D H1 H2 z Hz. rewrite in_union in Hz. destruct Hz; auto. Qed.

Lemma p0_sub_union3 : forall (A B C D : fset var), A \c D -> B \c D -> C \c D -> A \u B \u C \c D.
Proof. intros. repeat apply p0_sub_union; auto. Qed.

Lemma p0_sub_open : forall B x G, fv_trm (B ^ x) \c dom G \u \{x} -> x \notin fv_trm B ->
  x \notin dom G -> fv_trm B \c dom G.
Proof. intros. eapply r1_fv_open_var; eauto. Qed.

Lemma p0_body : forall G x B e A,
  x \notin dom G -> x \notin fv_trm B ->
  fv_trm (B ^ x) \c dom (G & x ~ bind_sub e A) -> fv_trm B \c dom G.
Proof.
  intros G x B e A Hx Hf H1. rewrite dom_concat, dom_single in H1.
  eapply r1_fv_open_var; eauto.
Qed.

Lemma p0_in_dom : forall x e A G, binds x (bind_sub e A) G -> \{x} \c dom G.
Proof.
  intros x e A G Hb z Hz. rewrite in_singleton in Hz. subst. eapply get_some_inv; eauto.
Qed.

Lemma p0_fv_star : forall D, fv_trm trm_star \c D.
Proof. intros D z Hz. simpl in Hz. rewrite in_empty in Hz. tauto. Qed.

Definition p0_Q (G : env) (a b T : trm) : Prop := p0_W G /\ p0_P G a b T.

Lemma p0_main : (forall G a b T, sub G a b T -> p0_Q G a b T) /\ (forall G, wf G -> p0_W G).
Proof.
  apply q_sub_wf_ind; unfold p0_Q, p0_P.
  - intros G Hw IH. split; [auto|]. splits; apply p0_fv_star.
  - intros G x A e Hw IH Hb. split; [auto|]. destruct (IH _ _ _ Hb). splits; auto; simpl; eapply p0_in_dom; eauto.
  - intros G x e2 A e1 Hb s (W&H1&H2&H3). split; [auto|]. splits; auto. simpl. eapply p0_in_dom; eauto.
  - intros G e A s (W&H1&H2&H3). split; [auto|]. splits; auto. apply p0_fv_star.
  - intros G A s (W&H1&H2&H3). split; auto.
  - intros L G e1 A e2 e2' B s1 (W&I1&_&_) s2 (_&I2&_&_) s3 I3 s4 I4.
    split; [auto|].
    destruct (var_fresh (L \u dom G \u fv_trm e2 \u fv_trm e2' \u fv_trm B)) as [y Fr].
    assert (Hy : y \notin L) by auto.
    assert (F1 := @p0_body G y e2 e1 A ltac:(auto) ltac:(auto) (proj1 (proj2 (I3 y Hy)))).
    assert (F2 : fv_trm e2' \c dom G).
    { destruct (I3 y Hy) as (_&_&H&_). rewrite dom_concat, dom_single in H.
      eapply r1_fv_open_var; eauto. }
    assert (F3 := @p0_body G y B e1 A ltac:(auto) ltac:(auto) (proj1 (proj2 (I4 y Hy)))).
    splits; simpl; apply p0_sub_union3; auto.
  - intros G e1 A e2 C e3 B s1 (W&I1&I2&I3) s2 (_&J1&J2&J3).
    split; [auto|].
    simpl in I3. splits; simpl; try (apply p0_sub_union; auto).
    intros z Hz. apply r1_fv_open_upper in Hz. rewrite in_union in Hz.
    destruct Hz as [Hz|Hz].
    + apply I3. repeat rewrite in_union. tauto.
    + apply J1. auto.
  - intros L G e A B A' B' s0 (W&I0&_&_) s1 (_&I1&_&_) s2 (_&I2&_&_) s3 I3 s4 I4.
    split; [auto|].
    destruct (var_fresh (L \u dom G \u fv_trm B \u fv_trm B')) as [y Fr].
    assert (Hy : y \notin L) by auto.
    assert (F1 := @p0_body G y B e A ltac:(auto) ltac:(auto) (proj1 (proj2 (I3 y Hy)))).
    assert (F2 : fv_trm B' \c dom G).
    { destruct (I4 y Hy) as (_&_&H&_). rewrite dom_concat, dom_single in H.
      eapply r1_fv_open_var; eauto. }
    splits; simpl; try apply p0_fv_star. all: apply p0_sub_union3; auto.
    all: apply p0_sub_union3; auto.
  - intros G B e1 e2 A s1 (W&I1&_&_) s2 (_&J1&J2&J3) Hr. split; [auto|].
    splits; simpl; try (apply p0_sub_union; auto); auto.
  - intros G e1 e2 B A s1 (W&I1&_&_) s2 (_&J1&J2&J3) Hr. split; [auto|].
    splits; simpl; auto.
  - intros G e1 e2 B A s1 (W&I1&I2&I3) s2 (_&J1&J2&J3). split; [auto|]. splits; auto.
  - unfold p0_W; intros x e A Hb. exfalso. eapply binds_empty_inv; eauto.
  - intros G x e A s1 (W&I1&_&_) s2 (_&I2&_&_) n. unfold p0_W in *. intros y e' A' Hb.
    rewrite dom_concat, dom_single.
    destruct (binds_push_inv Hb) as [[? E]|[? ?]].
    + injection E as <- <-. subst. split; intros z Hz; rewrite in_union; auto.
    + destruct (W _ _ _ H0). split; intros z Hz; rewrite in_union; auto.
Qed.

Lemma sub_fv : forall G a b T, sub G a b T ->
  fv_trm a \c dom G /\ fv_trm b \c dom G /\ fv_trm T \c dom G.
Proof. intros. exact (proj2 (proj1 p0_main _ _ _ _ H)). Qed.

(* ---------------- left inversions ---------------- *)
Lemma inv_star_l : forall G e' T, sub G trm_star e' T -> e' = trm_star \/ e' = trm_top.
Proof. intros. eapply sub_inv_star_l; eauto. Qed.

Lemma inv_top_l : forall G e' T, sub G trm_top e' T -> e' = trm_top.
Proof. intros. eapply sub_inv_top_l; eauto. Qed.

Lemma inv_var_l : forall G x e' T, sub G (trm_var_f x) e' T ->
  e' = trm_top \/ e' = trm_var_f x \/
  exists e A0, binds x (bind_sub e A0) G /\ sub G e e' A0.
Proof.
  intros G x e2 T H. remember (trm_var_f x) as e0 eqn:E. revert x E.
  induction H using sb_sub_ind; intros y E; try discriminate.
  - injection E as <-. auto.
  - injection E as <-. right. right. eauto.
  - subst. left. reflexivity.
  - eapply IHsub1; eauto.
Qed.

Lemma inv_abs_l : forall G e1 A e2 e' T, sub G (trm_abs e1 A e2) e' T ->
  e' = trm_top \/
  exists e2' L B, e' = trm_abs e1 A e2' /\
    sub G e1 e1 A /\ sub G A A trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (e2 ^ x) (e2' ^ x) (B ^ x)) /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (B ^ x) (B ^ x) trm_star).
Proof.
  intros. destruct (sub_inv_abs_l H) as [?|(L&e2'&B&?&?)]; auto.
  right. exists e2' L B. auto.
Qed.

Lemma inv_app_l : forall G a A' e' T, sub G (trm_app a A') e' T ->
  e' = trm_top \/
  exists a2 e3 B C, e' = trm_app a2 A' /\ sub G a a2 (trm_prod e3 B C) /\ sub G A' e3 B.
Proof. intros. eapply sub_inv_app_l; eauto. Qed.

Lemma inv_prod_l : forall G e A B e' T, sub G (trm_prod e A B) e' T ->
  e' = trm_top \/
  exists L A'' B'', e' = trm_prod e A'' B'' /\
    sub G A'' A trm_star /\ sub G e e A'' /\ sub G A A trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e A) (B ^ x) (B ^ x) trm_star) /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e A'') (B ^ x) (B'' ^ x) trm_star).
Proof. intros. eapply sub_inv_prod_l; eauto. Qed.

Lemma inv_castup_l : forall G B a e' T, sub G (trm_castup B a) e' T ->
  e' = trm_top \/
  exists a2 A0, e' = trm_castup B a2 /\ sub G B B trm_star /\ sub G a a2 A0 /\ reduct B A0.
Proof. intros. eapply sub_inv_castup_l; eauto. Qed.

Lemma inv_castdn_l : forall G a e' T, sub G (trm_castdn a) e' T ->
  e' = trm_top \/
  exists a2 B A0, e' = trm_castdn a2 /\ sub G B B trm_star /\ sub G a a2 A0 /\ reduct A0 B.
Proof. intros. eapply sub_inv_castdn_l; eauto. Qed.
(* ---- PAk ---- *)

(* ---------------- right inversions ---------------- *)
Lemma inv_abs_r : forall G e0 e1 A e2 T, sub G e0 (trm_abs e1 A e2) T ->
  exists e0' L B, sub G e1 e1 A /\ sub G A A trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (e0' ^ x) (e2 ^ x) (B ^ x)) /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e1 A) (B ^ x) (B ^ x) trm_star).
Proof.
  intros G e0 e1 A e2 T H. remember (trm_abs e1 A e2) as e' eqn:E. revert e1 A e2 E.
  induction H using sb_sub_ind; intros a b c E; try discriminate; auto.
  - injection E as <- <- <-. eexists _, L, B. eauto 10.
Qed.

Lemma inv_app_r : forall G e0 a A' T, sub G e0 (trm_app a A') T ->
  exists a0 e3 B C, sub G a0 a (trm_prod e3 B C) /\ sub G A' e3 B.
Proof.
  intros G e0 a A' T H. remember (trm_app a A') as e' eqn:E. revert a A' E.
  induction H using sb_sub_ind; intros a' b E; try discriminate; auto.
  - injection E as <- <-. eauto 10.
Qed.

Lemma inv_prod_r : forall G e0 e A' B' T, sub G e0 (trm_prod e A' B') T ->
  exists A0 B0 L, sub G A' A0 trm_star /\ sub G e e A' /\ sub G A0 A0 trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e A0) (B0 ^ x) (B0 ^ x) trm_star) /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e A') (B0 ^ x) (B' ^ x) trm_star).
Proof.
  intros G e0 e A' B' T H. remember (trm_prod e A' B') as e' eqn:E. revert e A' B' E.
  induction H using sb_sub_ind; intros a b c E; try discriminate; auto.
  - injection E as <- <- <-. eexists A, B, L. eauto 10.
Qed.

Lemma inv_castup_r : forall G e0 B a T, sub G e0 (trm_castup B a) T ->
  exists a0 A0, sub G B B trm_star /\ sub G a0 a A0 /\ reduct B A0.
Proof.
  intros G e0 B a T H. remember (trm_castup B a) as e' eqn:E. revert B a E.
  induction H using sb_sub_ind; intros a' b E; try discriminate; auto.
  - injection E as <- <-. eauto 10.
Qed.

Lemma inv_castdn_r : forall G e0 a T, sub G e0 (trm_castdn a) T ->
  exists a0 B A0, sub G B B trm_star /\ sub G a0 a A0 /\ reduct A0 B.
Proof.
  intros G e0 a T H. remember (trm_castdn a) as e' eqn:E. revert a E.
  induction H using sb_sub_ind; intros a' E; try discriminate; auto.
  - injection E as <-. eauto 10.
Qed.

(* ---------------- retype ---------------- *)
Lemma pa_binds_fun : forall G x b1 b2, binds x b1 G -> binds x b2 G -> b1 = b2.
Proof. intros. eapply binds_functional; eauto. Qed.

Lemma pa_retype_var : forall G x e A e2 A',
  binds x (bind_sub e A) G -> wf G ->
  sub G (trm_var_f x) e2 A' -> sub G (trm_var_f x) e2 A.
Proof.
  intros G x e A e2 A' Hb Hw H.
  destruct (sub_inv_var_l H) as (e1&A0&Hb0&[->|S]).
  - lets E: pa_binds_fun Hb Hb0. injection E as <- <-. eapply sub_var_refl; eauto.
  - lets E: pa_binds_fun Hb Hb0. injection E as <- <-. eapply sub_var_trans; eauto.
Qed.

Lemma pa_retype_gen : forall G a b C, sub G a b C -> a = b ->
  forall e2 A, sub G a e2 A -> sub G a e2 C.
Proof.
  intros G a b C H. induction H using sb_sub_ind; intros Eab ee AA S.
  - destruct (sub_inv_star_l S) as [-> | ->]; [constructor; auto | ].
    apply sub_top. constructor; auto.
  - eapply pa_retype_var; eauto.
  - eapply pa_retype_var; eauto using sub_wf_of_sub.
  - subst. rewrite (sub_inv_top_l S). exact H.
  - rewrite (sub_inv_top_l S). apply sub_top_refl; exact H.
  - injection Eab as <-. 
    destruct (sub_inv_abs_l S) as [-> | (L'&e2''&B'&->&S1&S2&S3&S4)].
    + apply sub_top. eapply sub_abs with (L := L); eauto.
    + eapply sub_abs with (L := L \u L'); eauto.
  - injection Eab as <-.
    destruct (sub_inv_app_l S) as [-> | (a2&e3'&B'&C'&->&S1&S2)].
    + apply sub_top. econstructor; eauto.
    + eapply sub_app with (e3 := e3) (B := B); [eapply IHsub1; [reflexivity | exact S1] | exact H0].
  - injection Eab as <- <-.
    destruct (sub_inv_prod_l S) as [-> | (L'&A''&B''&->&S1&S2&S3&S4&S5)].
    + apply sub_top. eapply sub_prod with (L := L); eauto.
    + eapply sub_prod with (L := L'); eauto.
  - injection Eab as <-.
    destruct (sub_inv_castup_l S) as [-> | (a2&A0&->&S1&S2&S3)].
    + apply sub_top. econstructor; eauto.
    + eapply sub_castup; [exact H | eapply IHsub2; [reflexivity | exact S2] | exact H1].
  - injection Eab as <-.
    destruct (sub_inv_castdn_l S) as [-> | (a2&B0&A0&->&S1&S2&S3)].
    + apply sub_top. econstructor; eauto.
    + eapply sub_castdn; [exact H | eapply IHsub2; [reflexivity | exact S2] | exact H1].
  - eapply sub_sub with (A := A); [eapply IHsub1; [exact Eab | exact S] | exact H0].
Qed.

Lemma sub_retype : forall G e1 e2 A C,
  sub G e1 e2 A -> sub G e1 e1 C -> sub G e1 e2 C.
Proof. intros. eapply pa_retype_gen; eauto. Qed.

(* ---------------- left reflexivity (own copy) ---------------- *)
Lemma pa_refl_l : forall G a b T, sub G a b T -> sub G a a T.
Proof.
  intros G a b T H. induction H using sb_sub_ind.
  - constructor; auto.
  - eapply sub_var_refl; eauto.
  - eapply sub_var_refl; eauto using sub_wf_of_sub.
  - auto.
  - apply sub_top_refl; auto.
  - eapply sub_abs with (L := L); eauto.
  - eapply sub_app; eauto.
  - eapply sub_prod with (L := L); eauto. eapply sub_sub; eauto.
  - eapply sub_castup; eauto.
  - eapply sub_castdn; eauto.
  - eapply sub_sub; eauto.
Qed.

(* ---------------- narrowing ---------------- *)
Lemma pa_wk : forall G1 F a b T, sub G1 a b T -> wf (G1 & F) -> sub (G1 & F) a b T.
Proof.
  intros G1 F a b T H HW.
  assert (H1 : sub (G1 & empty) a b T) by (rewrite concat_empty_r; auto).
  assert (H2 : wf (G1 & F & empty)) by (rewrite concat_empty_r; auto).
  pose proof (sub_weaken H1 H2) as H3. rewrite concat_empty_r in H3. auto.
Qed.

Lemma pa_wk3 : forall G1 x b G2 a b' T, sub G1 a b' T -> wf (G1 & x ~ b & G2) ->
  sub (G1 & x ~ b & G2) a b' T.
Proof.
  intros G1 x b G2 a b' T H HW.
  rewrite <- concat_assoc in *. apply pa_wk; auto.
Qed.

Lemma pa_binds_narrow : forall G1 x e A C G2 y b,
  binds y b (G1 & x ~ bind_sub e A & G2) ->
  binds y b (G1 & x ~ bind_sub e C & G2) \/ (y = x /\ b = bind_sub e A).
Proof.
  intros G1 x e A C G2 y b H.
  destruct (binds_concat_inv H) as [H1|[H1 H2]].
  - left. apply binds_concat_right; auto.
  - destruct (binds_push_inv H2) as [[-> ->]|[H3 H4]].
    + right. auto.
    + left. apply binds_concat_left; auto.
Qed.

Definition pa_N (x : var) (e A C : trm) (G : env) (a b T : trm) : Prop :=
  forall G1 G2, G = G1 & x ~ bind_sub e A & G2 ->
  sub G1 e e C -> sub G1 C A trm_star ->
  sub (G1 & x ~ bind_sub e C & G2) a b T.

Definition pa_NW (x : var) (e A C : trm) (G : env) : Prop :=
  forall G1 G2, G = G1 & x ~ bind_sub e A & G2 ->
  sub G1 e e C -> sub G1 C A trm_star ->
  wf (G1 & x ~ bind_sub e C & G2).

Ltac pa_cof IH :=
  intros y Hy; rewrite <- concat_assoc;
  eapply (IH y Hy _ _);
  [ symmetry; apply concat_assoc | assumption | assumption ].

Lemma pa_narrow_main : forall x e A C,
  (forall G a b T, sub G a b T -> pa_N x e A C G a b T) /\
  (forall G, wf G -> pa_NW x e A C G).
Proof.
  intros x e A C.
  apply q_sub_wf_ind; unfold pa_N, pa_NW.
  - (* ax *) intros G Hw IHw G1 G2 EG HC HCA. constructor. eapply IHw; eauto.
  - (* var_refl *) intros G y A' e' Hw IHw Hb G1 G2 EG HC HCA. subst G.
    assert (HW' := IHw G1 G2 eq_refl HC HCA).
    destruct (pa_binds_narrow C Hb) as [Hb'|[-> E]].
    + eapply sub_var_refl; eauto.
    + injection E as <- <-.
      assert (Hx : x # G2) by (eapply ok_middle_inv_r; eapply wf_ok; eauto).
      eapply sub_sub with (A := C).
      * eapply sub_var_refl; [exact HW' | apply binds_middle_eq; auto].
      * apply pa_wk3; auto.
  - (* var_trans *) intros G y e2 A' e1 Hb s IH G1 G2 EG HC HCA. subst G.
    assert (IH' := IH G1 G2 eq_refl HC HCA).
    assert (HW' := sub_wf_of_sub IH').
    destruct (pa_binds_narrow C Hb) as [Hb'|[-> E]].
    + eapply sub_var_trans; eauto.
    + injection E as <- <-.
      assert (Hx : x # G2) by (eapply ok_middle_inv_r; eapply wf_ok; eapply sub_wf_of_sub; eauto).
      eapply sub_sub with (A := C).
      * eapply sub_var_trans; [apply binds_middle_eq; auto|].
        eapply sub_retype; [exact IH' | apply pa_wk3; auto].
      * apply pa_wk3; auto.
  - (* top *) intros G e' A' s IH G1 G2 EG HC HCA. constructor. eapply IH; eauto.
  - (* top_refl *) intros G A' s IH G1 G2 EG HC HCA. apply sub_top_refl. eapply IH; eauto.
  - (* abs *) intros L G e1 A1 e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4 G1 G2 EG HC HCA. subst G.
    apply sub_abs with (L := L).
    + eapply IH1; eauto.
    + eapply IH2; eauto.
    + pa_cof IH3.
    + pa_cof IH4.
  - (* app *) intros G e1 A1 e2 C' e3 B s1 IH1 s2 IH2 G1 G2 EG HC HCA.
    eapply sub_app; [eapply IH1 | eapply IH2]; eauto.
  - (* prod *) intros L G e' A1 B A' B' s0 IH0 s1 IH1 s2 IH2 s3 IH3 s4 IH4 G1 G2 EG HC HCA. subst G.
    apply sub_prod with (L := L).
    + eapply IH0; eauto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
    + pa_cof IH3.
    + pa_cof IH4.
  - (* castup *) intros G B e1 e2 A' s1 IH1 s2 IH2 Hr G1 G2 EG HC HCA.
    eapply sub_castup; [eapply IH1 | eapply IH2 | exact Hr]; eauto.
  - (* castdn *) intros G e1 e2 B A' s1 IH1 s2 IH2 Hr G1 G2 EG HC HCA.
    eapply sub_castdn; [eapply IH1 | eapply IH2 | exact Hr]; eauto.
  - (* sub *) intros G e1 e2 B A' s1 IH1 s2 IH2 G1 G2 EG HC HCA.
    eapply sub_sub; [eapply IH1 | eapply IH2]; eauto.
  - (* wf_nil *) intros G1 G2 EG HC HCA. 
    destruct G2 using env_ind.
    + rewrite concat_empty_r in EG. exfalso. eapply empty_push_inv; eauto.
    + rewrite concat_assoc in EG. exfalso. eapply empty_push_inv; eauto.
  - (* wf_cons *) intros G y e' A' s IH1 s2 IH2 Hn G1 G2 EG HC HCA.
    destruct G2 using env_ind.
    + rewrite concat_empty_r in EG.
      lets (E1&E2&E3): eq_push_inv EG. injection E2 as <- <-. subst.
      rewrite concat_empty_r. apply wf_cons; [exact HC | exact (pa_refl_l HCA) | exact Hn].
    + rewrite concat_assoc in EG.
      lets (E1&E2&E3): eq_push_inv EG. subst.
      assert (H1 := IH1 G1 G2 eq_refl HC HCA).
      assert (H2 := IH2 G1 G2 eq_refl HC HCA).
      rewrite concat_assoc. apply wf_cons; [exact H1 | exact H2 |].
      revert Hn. simpl_dom. exact (fun H => H).
Qed.

Lemma sub_narrow : forall G1 x e A C G2 a b T,
  sub (G1 & x ~ bind_sub e A & G2) a b T ->
  sub G1 e e C -> sub G1 C A trm_star ->
  sub (G1 & x ~ bind_sub e C & G2) a b T.
Proof.
  intros G1 x e A C G2 a b T H HC HCA.
  destruct (pa_narrow_main x e A C) as [H1 _].
  exact (H1 _ _ _ _ H G1 G2 eq_refl HC HCA).
Qed.

Lemma wf_narrow : forall G1 x e A C G2,
  wf (G1 & x ~ bind_sub e A & G2) ->
  sub G1 e e C -> sub G1 C A trm_star ->
  wf (G1 & x ~ bind_sub e C & G2).
Proof.
  intros G1 x e A C G2 H HC HCA.
  destruct (pa_narrow_main x e A C) as [_ H1].
  exact (H1 _ H G1 G2 eq_refl HC HCA).
Qed.
(* ---- PBk ---- *)

Lemma pb_main : forall G e1 e2, dsub G e1 e2 ->
  forall A1, sub G e1 e1 A1 -> (exists e0 A0, sub G e0 e2 A0) ->
  exists A, sub G e1 e2 A.
Proof.
  induction 1; intros A1 Hs (e0&A0&Hx0).
  - (* star *) eauto.
  - (* var_refl *) eauto.
  - (* var_trans *)
    rename e1 into e1'. rename A into Ab.
    assert (Hw : wf G) by (eapply sub_wf; eauto).
    destruct (wf_binds Hw H) as [R1' _].
    destruct (IHdsub Ab R1' (ex_intro _ e0 (ex_intro _ A0 Hx0))) as (A'&HA').
    exists Ab. eapply sub_var_trans; [exact H|].
    eapply sub_retype; eauto.
  - (* top *) exists A1. apply sub_top; auto.
  - (* lam *)
    rename H into Hok. rename H0 into Hd.
    rename H1 into IH. rename A into AA.
    clear Hd.
    destruct (inv_abs_l Hs) as [E | (e2'&L1&B&E&S1&S2&S3&S4)]; [discriminate|].
    injection E as E1; subst e2'.
    destruct (inv_abs_r Hx0) as (e0'&L2&B'&_&_&T3&_).
    destruct (sub_facts S1) as (_&_&_&F1&_&_&_).
    destruct (sub_facts S2) as (_&_&_&F2&_&_&_).
    unfold anno_free in F1, F2. 
    rewrite F1, F2 in IH.
    exists (trm_prod e3 AA B).
    apply sub_abs with (L := L \u L1 \u L2); auto.
    intros x Hx.
    destruct (IH x ltac:(notin_solve) (B ^ x) (S3 x ltac:(notin_solve))
      (ex_intro _ (e0' ^ x) (ex_intro _ (B' ^ x) (T3 x ltac:(notin_solve))))) as (A'&H').
    eapply sub_retype; [exact H' | exact (S3 x ltac:(notin_solve))].
  - (* app *)
    destruct (inv_app_l Hs) as [E | (a2&e3&B&C&E&S1&S2)]; [discriminate|].
    injection E as E1; subst a2.
    destruct (inv_app_r Hx0) as (a0&e3'&B'&C'&T1&T2).
    destruct (IHdsub _ S1 (ex_intro _ a0 (ex_intro _ _ T1))) as (A'&H').
    exists (C ^^ A). econstructor; [|exact S2].
    eapply sub_retype; [exact H' | exact S1].
  - (* pi *)
    rename H into Hd1. rename H0 into Hd2. rename IHdsub into IH1. rename H1 into IH2.
    destruct (inv_prod_l Hs) as [E | (L1&A''&B''&E&P1&P2&P3&P4&P5)]; [discriminate|].
    injection E as EA EB; subst A'' B''.
    destruct (inv_prod_r Hx0) as (A0'&B0&L2&Q1&Q2&Q3&Q4&Q5).
    assert (CC : sub G C C trm_star) by (eapply sub_refl_l; eauto).
    destruct (IH1 _ CC (ex_intro _ A (ex_intro _ trm_star P3))) as (X&HX).
    assert (HCA : sub G C A trm_star) by (eapply sub_retype; eauto).
    assert (Hn : forall x, x \notin L1 -> sub (G & x ~ bind_sub e C) (B ^ x) (B ^ x) trm_star).
    { intros x Hx.
      pose proof (@sub_narrow G x e A C empty (B ^ x) (B ^ x) trm_star) as Hnn.
      rewrite !concat_empty_r in Hnn. apply Hnn; auto. }
    destruct (sub_facts Q2) as (_&_&_&Fe&_&FC&_).
    unfold anno_free in Fe, FC.
    rewrite Fe, FC in IH2.
    exists trm_star.
    apply sub_prod with (L := L \u L1 \u L2) (A' := C); auto.
    intros x Hx.
    destruct (IH2 x ltac:(notin_solve) trm_star (Hn x ltac:(notin_solve))
      (ex_intro _ (B0 ^ x) (ex_intro _ trm_star (Q5 x ltac:(notin_solve))))) as (A'&H').
    eapply sub_retype; [exact H' | exact (Hn x ltac:(notin_solve))].
  - (* castup *)
    destruct (inv_castup_l Hs) as [E | (a2&A0'&E&S1&S2&S3)]; [discriminate|].
    injection E as E1; subst a2.
    destruct (inv_castup_r Hx0) as (a0&A0''&_&R2&R3).
    destruct (IHdsub _ S2 (ex_intro _ a0 (ex_intro _ _ R2))) as (A'&H').
    exists A. econstructor; [exact S1| |exact S3].
    eapply sub_retype; [exact H' | exact S2].
  - (* castdn *)
    destruct (inv_castdn_l Hs) as [E | (a2&B&A0'&E&S1&S2&S3)]; [discriminate|].
    injection E as E1; subst a2.
    destruct (inv_castdn_r Hx0) as (a0&B'&A0''&_&R2&R3).
    destruct (IHdsub _ S2 (ex_intro _ a0 (ex_intro _ _ R2))) as (A'&H').
    exists B. econstructor; [exact S1| |exact S3].
    eapply sub_retype; [exact H' | exact S2].
Qed.

Lemma sub_of_dsub_ex : forall G e1 e2 A1,
  dsub G e1 e2 -> sub G e1 e1 A1 ->
  (exists e0 A0, sub G e0 e2 A0) ->
  exists A, sub G e1 e2 A.
Proof. intros. eapply pb_main; eauto. Qed.

Lemma sub_of_dsub : forall G e1 e2 A1,
  dsub G e1 e2 -> sub G e1 e1 A1 ->
  (exists e0 A0, sub G e0 e2 A0) ->
  sub G e1 e2 A1.
Proof.
  intros. destruct (sub_of_dsub_ex H H0 H1) as (A&HA).
  eapply sub_retype; eauto.
Qed.
(* ---- PCk ---- *)

(* ---------------- basic helpers ---------------- *)
Lemma pc_lc_env : forall G, wf G -> lc_env G.
Proof.
  intros G H y e A Hb. destruct q_main as [_ H2].
  destruct (q_W_binds (H2 _ H) Hb) as [? [? _]]. auto.
Qed.

(* ---------------- (1) sub_trans ---------------- *)
Lemma sub_trans : forall G a b c A,
  sub G a b A -> sub G b c A -> sub G a c A.
Proof.
  intros G a b c A H1 H2.
  destruct (sub_to_bidir H1) as [D1 _]. destruct (sub_to_bidir H2) as [D2 _].
  destruct (sub_facts H1) as [la _]. destruct (sub_facts H2) as [_ [lc _]].
  assert (Hw := sub_wf_of_sub H1).
  assert (Hd : dsub G a c) by (eapply dsub_trans; eauto using pc_lc_env).
  eapply (@sub_of_dsub G a c A Hd (sub_refl_l H1)).
  exists b, A. exact H2.
Qed.

(* ---------------- (2) substitution ---------------- *)
Lemma pc_fv_env : forall G, wf G -> fv_env G \c dom G.
Proof.
  induction G using env_ind; intros H.
  - intros z Hz. assert (E : fv_env (empty : env) = \{}) by (rew_env_defs; reflexivity). rewrite E in Hz. rewrite in_empty in Hz. contradiction.
  - destruct (sb_wf_inv H) as (e&A&Eb&S1&S2'&Fr). subst v.
    rewrite p_fv_env_push. rewrite dom_push. simpl.
    destruct (sub_fv S1) as [F1 _]. destruct (sub_fv S2') as [F2 _].
    pose proof (IHG (sub_wf_of_sub S1)) as IH.
    intros z Hz. rewrite in_union in Hz. rewrite in_union.
    destruct Hz as [Hz|Hz]; [|right; apply IH; auto].
    rewrite in_union in Hz. destruct Hz as [Hz|Hz]; right; [apply F1|apply F2]; auto.
Qed.

Lemma pc_wk : forall G H a b T, sub G a b T -> wf (G & H) -> sub (G & H) a b T.
Proof.
  intros G H a b T S W.
  assert (E1 : G = G & empty) by (rewrite concat_empty_r; auto).
  assert (E2 : G & H = G & H & empty) by (rewrite concat_empty_r; auto).
  rewrite E2. apply sub_weaken; rewrite <- ?E1, <- ?E2; auto.
Qed.

Lemma pc_side : forall G1 x e3 B G2 u, wf (G1 & x ~ bind_sub e3 B & G2) -> sub G1 u e3 B ->
  x # G1 /\ x \notin fv_env G1 /\ x \notin fv_trm e3 /\ x \notin fv_trm B /\ lc_trm u.
Proof.
  intros G1 x e3 B G2 u W S.
  assert (Hx : x # G1) by (eapply ok_middle_inv_l; apply wf_ok; eauto).
  destruct (sub_fv S) as [F1 [F2 F3]]. destruct (sub_facts S) as [lu _].
  pose proof (pc_fv_env (sub_wf_of_sub S)) as F4.
  repeat split; auto; intro Hc; apply Hx; auto.
Qed.

Definition pc_PS (G : env) (a b T : trm) : Prop :=
  forall G1 x e3 B G2 u, G = G1 & x ~ bind_sub e3 B & G2 -> sub G1 u e3 B ->
  sub (G1 & subst_env x u G2) ([x ~> u] a) ([x ~> u] b) ([x ~> u] T).

Definition pc_PW (G : env) : Prop :=
  forall G1 x e3 B G2 u, G = G1 & x ~ bind_sub e3 B & G2 -> sub G1 u e3 B ->
  wf (G1 & subst_env x u G2).

Lemma pc_subst_main : (forall G a b T, sub G a b T -> pc_PS G a b T) /\ (forall G, wf G -> pc_PW G).
Proof.
  apply q_sub_wf_ind; unfold pc_PS, pc_PW.
  - (* ax *) intros G Hw IHw G1 x e3 B G2 u HG Hu. subst. simpl. constructor. eapply IHw; eauto.
  - (* var_refl *) intros G y A e Hw IHw Hb G1 x e3 B G2 u HG Hu. subst.
    destruct (pc_side Hw Hu) as (Hx&Hx1&Hx3&HxB&lu).
    pose proof (IHw _ _ _ _ _ _ eq_refl Hu) as W'.
    simpl. case_var.
    + pose proof (binds_middle_eq_inv Hb (wf_ok Hw)) as E. injection E as <- <-.
      rewrite (@subst_fresh _ _ _ HxB).
      apply pc_wk; auto. eapply sub_refl_l; eauto.
    + eapply sub_var_refl; auto. eapply p_binds_subst in Hb; eauto.
  - (* var_trans *) intros G y e2 A e1 Hb s IH G1 x e3 B G2 u HG Hu. subst.
    pose proof (sub_wf_of_sub s) as Hw.
    destruct (pc_side Hw Hu) as (Hx&Hx1&Hx3&HxB&lu).
    pose proof (IH _ _ _ _ _ _ eq_refl Hu) as IH'.
    pose proof (sub_wf_of_sub IH') as W'.
    simpl. case_var.
    + pose proof (binds_middle_eq_inv Hb (wf_ok Hw)) as E. injection E as <- <-.
      rewrite (@subst_fresh _ _ _ HxB) in *. rewrite (@subst_fresh _ _ _ Hx3) in IH'.
      eapply sub_trans; [|exact IH'].
      apply pc_wk; auto.
    + eapply sub_var_trans; [|exact IH'].
      eapply p_binds_subst in Hb; eauto.
  - (* top *) intros G e A s IH G1 x e3 B G2 u HG Hu. simpl.
    constructor. eapply IH; eauto.
  - (* top_refl *) intros G A s IH G1 x e3 B G2 u HG Hu. simpl.
    pose proof (IH _ _ _ _ _ _ HG Hu) as I. simpl in I. constructor; exact I.
  - (* abs *) intros L G e1 A e2 e2' B s1 IH1 s2 IH2 s3 IH3 s4 IH4 G1 x e3 B0 G2 u HG Hu. subst.
    destruct (pc_side (sub_wf_of_sub s1) Hu) as (Hx&Hx1&Hx3&HxB&lu).
    simpl.
    pose proof (IH1 _ _ _ _ _ _ eq_refl Hu) as I1.
    pose proof (IH2 _ _ _ _ _ _ eq_refl Hu) as I2.
    apply sub_abs with (L := L \u \{x} \u dom (G1 & subst_env x u G2)); auto.
    + intros y Fr.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (IH := IH3 y ltac:(auto) G1 x e3 B0 (G2 & y ~ bind_sub e1 A) u ltac:(rewrite concat_assoc; auto) Hu).
      rewrite p_subst_env_push, concat_assoc in IH.
      rewrite !p_subst_open_var in IH; auto.
    + intros y Fr.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (IH := IH4 y ltac:(auto) G1 x e3 B0 (G2 & y ~ bind_sub e1 A) u ltac:(rewrite concat_assoc; auto) Hu).
      rewrite p_subst_env_push, concat_assoc in IH.
      rewrite !p_subst_open_var in IH; auto.
  - (* app *) intros G e1 A e2 C e3' B' s1 IH1 s2 IH2 G1 x e3 B G2 u HG Hu. subst.
    destruct (pc_side (sub_wf_of_sub s1) Hu) as (Hx&Hx1&Hx3&HxB&lu).
    pose proof (IH1 _ _ _ _ _ _ eq_refl Hu) as I1.
    pose proof (IH2 _ _ _ _ _ _ eq_refl Hu) as I2.
    simpl in *. unfold open_trm_wrt_trm. rewrite p_subst_open_rec; auto.
    eapply sub_app; eauto.
  - (* prod *) intros L G e A B A' B' s0 IH0 s1 IH1 s2 IH2 s3 IH3 s4 IH4 G1 x e3 B0 G2 u HG Hu. subst.
    destruct (pc_side (sub_wf_of_sub s1) Hu) as (Hx&Hx1&Hx3&HxB&lu).
    simpl.
    pose proof (IH0 _ _ _ _ _ _ eq_refl Hu) as I0.
    pose proof (IH1 _ _ _ _ _ _ eq_refl Hu) as I1.
    pose proof (IH2 _ _ _ _ _ _ eq_refl Hu) as I2.
    apply sub_prod with (L := L \u \{x} \u dom (G1 & subst_env x u G2)); auto.
    + intros y Fr.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (IH := IH3 y ltac:(auto) G1 x e3 B0 (G2 & y ~ bind_sub e A) u ltac:(rewrite concat_assoc; auto) Hu).
      rewrite p_subst_env_push, concat_assoc in IH.
      rewrite !p_subst_open_var in IH; auto.
    + intros y Fr.
      assert (Hyx : y <> x) by (intro; subst; notin_false).
      assert (IH := IH4 y ltac:(auto) G1 x e3 B0 (G2 & y ~ bind_sub e A') u ltac:(rewrite concat_assoc; auto) Hu).
      rewrite p_subst_env_push, concat_assoc in IH.
      rewrite !p_subst_open_var in IH; auto.
  - (* castup *) intros G B e1 e2 A s1 IH1 s2 IH2 Hr G1 x e3 B0 G2 u HG Hu. subst.
    destruct (pc_side (sub_wf_of_sub s1) Hu) as (Hx&Hx1&Hx3&HxB&lu).
    simpl. eapply sub_castup; [eapply IH1 | eapply IH2 | apply pl_reduct_subst]; eauto.
  - (* castdn *) intros G e1 e2 B A s1 IH1 s2 IH2 Hr G1 x e3 B0 G2 u HG Hu. subst.
    destruct (pc_side (sub_wf_of_sub s1) Hu) as (Hx&Hx1&Hx3&HxB&lu).
    simpl. eapply sub_castdn; [eapply IH1 | eapply IH2 | apply pl_reduct_subst]; eauto.
  - (* sub *) intros G e1 e2 B A s1 IH1 s2 IH2 G1 x e3 B0 G2 u HG Hu.
    eapply sub_sub; [eapply IH1 | eapply IH2]; eauto.
  - (* wf_nil *) intros G1 x e3 B G2 u HG Hu. exfalso.
    assert (Hin : x \in dom (G1 & x ~ bind_sub e3 B & G2)).
    { rewrite !dom_concat, dom_single. rewrite !in_union. left. right. apply in_singleton_self. }
    rewrite <- HG in Hin. rewrite dom_empty in Hin. rewrite in_empty in Hin. contradiction.
  - (* wf_cons *) intros G y e A s1 IH1 s2 IH2 Hn G1 x e3 B G2 u HG Hu.
    destruct (env_case G2) as [->|(z&v&G2'&->)].
    + rewrite concat_empty_r in HG. lets (E1&E2&E3): eq_push_inv HG. subst.
      unfold subst_env. rewrite map_empty, concat_empty_r. eapply sub_wf_of_sub; eauto.
    + rewrite concat_assoc in HG. lets (E1&E2&E3): eq_push_inv HG. subst.
      rewrite p_subst_env_push. rewrite concat_assoc.
      constructor.
      * apply (IH1 _ _ _ _ _ _ eq_refl Hu).
      * apply (IH2 _ _ _ _ _ _ eq_refl Hu).
      * rewrite dom_concat, p_dom_subst_env. rewrite !dom_concat, dom_single in Hn. notin_solve.
Qed.

Lemma sub_subst : forall G1 x e3 B G2 u a b T,
  sub (G1 & x ~ bind_sub e3 B & G2) a b T ->
  sub G1 u e3 B ->
  sub (G1 & subst_env x u G2) ([x ~> u] a) ([x ~> u] b) ([x ~> u] T).
Proof.
  intros. destruct pc_subst_main as [H1 _]. eapply H1; eauto.
Qed.

Lemma wf_subst : forall G1 x e3 B G2 u,
  wf (G1 & x ~ bind_sub e3 B & G2) ->
  sub G1 u e3 B ->
  wf (G1 & subst_env x u G2).
Proof.
  intros. destruct pc_subst_main as [_ H1]. eapply H1; eauto.
Qed.

(* ---------------- (3)+(4) regularity and right reflexivity (joint) ---------------- *)
Lemma pc_open_subst : forall L G e3 B C A, 
  (forall x, x \notin L -> sub (G & x ~ bind_sub e3 B) (C ^ x) (C ^ x) trm_star) ->
  sub G A e3 B -> sub G (C ^^ A) (C ^^ A) trm_star.
Proof.
  intros L G e3 B C A H Hs.
  destruct (sub_facts Hs) as [lA _].
  pose (x := var_gen (L \u fv_trm C \u dom G)).
  assert (Hx : x \notin L \u fv_trm C \u dom G) by apply var_gen_spec.
  assert (Hxc : x \notin fv_trm C) by auto.
  pose proof (H x ltac:(auto)) as H1.
  assert (E : G & x ~ bind_sub e3 B = G & x ~ bind_sub e3 B & empty) by (rewrite concat_empty_r; auto).
  rewrite E in H1.
  pose proof (sub_subst H1 Hs) as H2.
  unfold subst_env in H2. rewrite map_empty, concat_empty_r in H2.
  simpl in H2. rewrite (m1_subst_intro C A Hxc) in H2. exact H2.
Qed.

Lemma pc_reg_main : forall G a b T, sub G a b T -> sub G T T trm_star /\ sub G b b T.
Proof.
  intros G a b T H. induction H using sb_sub_ind.
  - split; constructor; auto.
  - destruct (wf_binds_sub H H0) as [? ?]. split; auto. eapply sub_var_refl; eauto.
  - destruct IHsub as [? ?]. split; auto.
  - destruct IHsub as [? ?]. split; auto. apply sub_top_refl; auto.
  - split; auto. apply sub_top_refl; auto.
  - split.
    + apply sub_prod with (L := L); auto.
    + apply sub_abs with (L := L); auto; intros x Hx; apply (proj2 (H2 x Hx)).
  - destruct IHsub1 as [R1' R2']. destruct IHsub2 as [R3 R4]. split.
    + destruct (inv_prod_l R1') as [E|(L&A''&B''&E&_&_&_&Hb&_)]; [discriminate|].
      injection E as <- <-.
      apply pc_open_subst with (L := L) (e3 := e3) (B := B); auto.
    + eapply sub_app; eauto.
  - destruct IHsub2 as [? ?]. split; [constructor; eauto using sub_wf_of_sub|].
    apply sub_prod with (L := L); auto.
    all: intros x Hx; apply (proj2 (H5 x Hx)).
  - destruct IHsub2 as [? ?]. split; auto. eapply sub_castup; eauto.
  - destruct IHsub2 as [? ?]. split; auto. eapply sub_castdn; eauto.
  - destruct IHsub1 as [? ?]. destruct IHsub2 as [? ?]. split; auto. eapply sub_sub; eauto.
Qed.

Lemma sub_reg : forall G a b T, sub G a b T -> sub G T T trm_star.
Proof. intros. exact (proj1 (pc_reg_main H)). Qed.

Lemma sub_refl_r : forall G a b T, sub G a b T -> sub G b b T.
Proof. intros. exact (proj2 (pc_reg_main H)). Qed.
(* ---- PDk ---- *)

Lemma pd_map_push : forall G x e A,
  {#G & x ~ bind_sub e A#} = {#G#} & x ~ bind_sub [#e#] [#A#].
Proof. intros. rewrite map_push. reflexivity. Qed.

Lemma pd_dwf_rem_env : forall G, dwf G -> {#G#} = G.
Proof.
  induction G as [| G x b IH] using env_ind; intros H.
  - rewrite map_empty. reflexivity.
  - destruct b as [e A].
    rewrite pd_map_push.
    assert (Hb : binds x (bind_sub e A) (G & x ~ bind_sub e A)) by apply binds_push_eq.
    destruct (dwf_binds H Hb) as (H1 & H2 & _). unfold anno_free in H1, H2. rewrite H1, H2.
    rewrite IH; auto. eapply r1_dwf_tail; eauto.
Qed.

Lemma pd_rem_open_var : forall t x, [#t#] ^ x = [#t ^ x#].
Proof. intros. rewrite rem_open. reflexivity. Qed.

Lemma pd_dsub_erase : forall G a b, dsub G a b ->
  (forall y e A, binds y (bind_sub e A) G -> anno_free e) ->
  dsub G [#a#] [#b#].
Proof.
  intros G a b H. induction H; intros Haf; simpl.
  - apply dsub_star; auto.
  - eapply dsub_var_refl; eauto.
  - specialize (IHdsub Haf). rewrite (Haf _ _ _ H) in IHdsub.
    eapply dsub_var_trans; eauto.
  - apply dsub_top; auto using r1_rem_lc.
  - apply dsub_lam with (L := L); auto.
    intros x Hx. rewrite (pd_rem_open_var _ x), (pd_rem_open_var _ x). rewrite 2 rem_idem.
    apply H1; auto.
    intros y e A0 Hy. apply binds_push_inv in Hy.
    destruct Hy as [[_ Hy] | [_ Hy]].
    + injection Hy as Hy1 _. first [rewrite <- Hy1 | rewrite Hy1]. apply rem_idem.
    + eauto.
  - apply dsub_app; auto using r1_rem_lc.
  - apply dsub_pi with (L := L); auto.
    intros x Hx. rewrite (pd_rem_open_var _ x), (pd_rem_open_var _ x). rewrite 2 rem_idem.
    apply H1; auto.
    intros y e0 A0 Hy. apply binds_push_inv in Hy.
    destruct Hy as [[_ Hy] | [_ Hy]].
    + injection Hy as Hy1 _. first [rewrite <- Hy1 | rewrite Hy1]. apply rem_idem.
    + eauto.
  - apply dsub_castup; auto using r1_rem_lc.
  - apply dsub_castdn; auto.
Qed.

Lemma pd_dsub_erase_dwf : forall G a b, dwf G -> dsub G a b -> dsub G [#a#] [#b#].
Proof.
  intros G a b Hw H. apply pd_dsub_erase; auto.
  intros y e A Hy. destruct (dwf_binds Hw Hy) as (? & _). auto.
Qed.

Lemma pd_af_prod : forall a b c, anno_free (trm_prod a b c) ->
  anno_free a /\ anno_free b /\ anno_free c.
Proof.
  intros a b c H. unfold anno_free in *. simpl in H.
  injection H as H1 H2 H3. auto.
Qed.

Lemma pd_main :
  (forall d G t A, dtyping d G t A -> sub {#G#} [#t#] [#t#] [#A#]) /\
  (forall G, dwf G -> wf {#G#}).
Proof.
  apply r1_dtyping_mut.
  - (* star *)
    intros G Hw IH. simpl. apply sub_ax. auto.
  - (* var *)
    intros e G x A Hw IH Hb. simpl.
    apply sub_var_refl with (e := [#e#]); auto.
    apply (binds_map rem_anno_env) in Hb. exact Hb.
  - (* top *)
    intros G A Hty IH. simpl in *. apply sub_top_refl. auto.
  - (* lam *)
    intros L G e1 e2 A B Hty1 IH1 Hty2 IH2 Hty3 IH3. simpl in *.
    rewrite rem_idem in IH1.
    rewrite 2 rem_idem.
    apply sub_abs with (L := L); auto.
    + intros x Hx. specialize (IH3 x Hx). rewrite pd_map_push, 2 rem_idem in IH3.
      rewrite <- (pd_rem_open_var e2 x), <- (pd_rem_open_var B x) in IH3.
      exact IH3.
    + intros x Hx. specialize (IH3 x Hx). rewrite pd_map_push, 2 rem_idem in IH3.
      apply sub_reg in IH3. 
      rewrite <- (pd_rem_open_var B x) in IH3. auto.
  - (* app *)
    intros e3 G e A B C Hty1 IH1 Hsub Hty2 IH2.
    pose proof (dtyping_inf_anno_free Hty2) as Haf.
    destruct (pd_af_prod Haf) as (H3 & HB & HC).
    unfold anno_free in H3, HB, HC. 
    simpl in IH2. rewrite H3, HB, HC in IH2.
    simpl. rewrite rem_open, HC, rem_idem.
    pose proof (pd_dwf_rem_env (dtyping_dwf Hty1)) as E.
    rewrite E in IH1, IH2 |- *.
    rewrite HB in IH1.
    pose proof (sub_reg IH2) as Hr.
    destruct (inv_prod_l Hr) as [Hd | (L & A'' & B'' & Heq & _ & Hs & _)].
    + discriminate.
    + injection Heq as <- <-.
      eapply sub_app; [exact IH2 |].
      apply (@sub_of_dsub G [#A#] e3 B); auto.
      exists e3, B. exact Hs.
  - (* pi *)
    intros L G e A B Hty1 IH1 Hty2 IH2 Hty3 IH3. simpl in *.
    rewrite rem_idem in IH1.
    apply sub_prod with (L := L) (A' := [#A#]); auto.
    + intros x Hx. specialize (IH3 x Hx). rewrite pd_map_push, 2 rem_idem in IH3.
      rewrite <- (pd_rem_open_var B x) in IH3. exact IH3.
    + intros x Hx. specialize (IH3 x Hx). rewrite pd_map_push, 2 rem_idem in IH3.
      rewrite <- (pd_rem_open_var B x) in IH3. exact IH3.
  - (* castup *)
    intros G e A B Hty1 IH1 Hty2 IH2 Hred. simpl in *.
    rewrite rem_idem.
    eapply sub_castup; eauto.
  - (* castdn *)
    intros G e A B Hty1 IH1 Hty2 IH2 Hred. simpl in *.
    eapply sub_castdn; eauto.
  - (* anno *)
    intros G e A Hty1 IH1 Hty2 IH2. simpl in *.
    rewrite rem_idem. auto.
  - (* sub *)
    intros A G e B Hty1 IH1 Hsub Hty2 IH2.
    pose proof (dtyping_inf_anno_free Hty1) as Haf. unfold anno_free in Haf.
    pose proof (pd_dwf_rem_env (dtyping_dwf Hty1)) as E.
    rewrite Haf in IH1. simpl in IH2.
    rewrite E in IH1, IH2 |- *.
    eapply sub_sub; [exact IH1 |].
    apply (@sub_of_dsub G A [#B#] trm_star); auto.
    + apply sub_reg in IH1. exact IH1.
    + exists [#B#], trm_star. exact IH2.
  - (* chk *)
    intros G e A Hty IH. exact IH.
  - (* nil *)
    rewrite map_empty. apply wf_nil.
  - (* cons *)
    intros G x e A Hx Hty1 IH1 Hty2 IH2.
    rewrite pd_map_push, 2 rem_idem.
    rewrite rem_idem in IH1. simpl in IH2.
    apply wf_cons; auto.
Qed.

Lemma pd_dwf_rem_env_stmt : forall G, dwf G -> {#G#} = G.
Proof. exact pd_dwf_rem_env. Qed.

(* CHANGED: extra hypothesis (erased bound terms in the environment) *)
Lemma pd_dsub_erase_stmt : forall G a b, dsub G a b ->
  (forall y e A, binds y (bind_sub e A) G -> anno_free e) ->
  dsub G [#a#] [#b#].
Proof. exact pd_dsub_erase. Qed.

Theorem pd_bidir_sound :
  (forall d G t A, dtyping d G t A -> sub {#G#} [#t#] [#t#] [#A#]) /\
  (forall G, dwf G -> wf {#G#}).
Proof. exact pd_main. Qed.

Theorem pd_final : forall G d e1 e2 A,
  dtyping d G e1 A ->
  dtyping d G e2 A ->
  dsub G e1 e2 ->
  sub {#G#} [#e1#] [#e2#] [#A#].
Proof.
  intros G d e1 e2 A H1 H2 Hd.
  destruct pd_main as [Hs _].
  pose proof (Hs _ _ _ _ H1) as S1. pose proof (Hs _ _ _ _ H2) as S2.
  pose proof (pd_dwf_rem_env (dtyping_dwf H1)) as E.
  rewrite E in *.
  apply (@sub_of_dsub G [#e1#] [#e2#] [#A#]); [apply pd_dsub_erase_dwf; eauto using dtyping_dwf | exact S1 |].
  exists [#e2#], [#A#]. exact S2.
Qed.

Theorem bidir_to_sub : forall G d e1 e2 A,
  dtyping d G e1 A ->
  dtyping d G e2 A ->
  dsub G e1 e2 ->
  sub {#G#} [#e1#] [#e2#] [#A#].
Proof. exact pd_final. Qed.
