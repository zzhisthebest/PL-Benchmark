Set Implicit Arguments.

Require Import LibExtra AbstractSyntax GeneralTyping ConfigTyping.
Require Import OperationalSemantics MutableReachability.
Require Import Indep Equivalence TFree RecordTypes InertContext EnvCorrespondence
  HeapCorrespondence ConfigVarkinds Deref HeapUpdate TypingContext.
From Stdlib Require Import Lia.

(* ---------------- part A ---------------- *)

(* ------------------------------------------------------------------ *)
(* Renaming of free variables *)

Definition rn_avar (s: var -> var) (a: avar) : avar :=
  match a with avar_b i => avar_b i | avar_f x => avar_f (s x) end.

Fixpoint rn_typ (s: var -> var) (T: typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (rn_dec s D)
  | typ_and T1 T2 => typ_and (rn_typ s T1) (rn_typ s T2)
  | typ_or T1 T2 => typ_or (rn_typ s T1) (rn_typ s T2)
  | typ_sel x L y => typ_sel (rn_avar s x) L (rn_avar s y)
  | typ_bnd T => typ_bnd (rn_typ s T)
  | typ_fun T1 T2 => typ_fun (rn_typ s T1) (rn_typ s T2)
  | typ_nocap => typ_nocap
  end
with rn_dec (s: var -> var) (D: dec) : dec :=
  match D with
  | dec_typ L T U => dec_typ L (rn_typ s T) (rn_typ s U)
  | dec_fld a T U => dec_fld a (rn_typ s T) (rn_typ s U)
  | dec_met m TC TZ TR => dec_met m (rn_typ s TC) (rn_typ s TZ) (rn_typ s TR)
  end.

Fixpoint rn_trm (s: var -> var) (t: trm) : trm :=
  match t with
  | trm_var a => trm_var (rn_avar s a)
  | trm_read a m => trm_read (rn_avar s a) m
  | trm_apply a b => trm_apply (rn_avar s a) (rn_avar s b)
  | trm_let t1 t2 => trm_let (rn_trm s t1) (rn_trm s t2)
  | trm_lit l t2 => trm_lit (rn_lit s l) (rn_trm s t2)
  | trm_write a m b => trm_write (rn_avar s a) m (rn_avar s b)
  | trm_call a m b => trm_call (rn_avar s a) m (rn_avar s b)
  end
with rn_lit (s: var -> var) (l: lit) : lit :=
  match l with
  | lit_fun T t => lit_fun (rn_typ s T) (rn_trm s t)
  | lit_obj T ds => lit_obj (rn_typ s T) (rn_defs s ds)
  end
with rn_def (s: var -> var) (d: def) : def :=
  match d with
  | def_typ L T => def_typ L (rn_typ s T)
  | def_fld a x => def_fld a (rn_avar s x)
  | def_met m t => def_met m (rn_trm s t)
  end
with rn_defs (s: var -> var) (ds: defs) : defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons ds d => defs_cons (rn_defs s ds) (rn_def s d)
  end.

Definition rn_objctx (s: var -> var) (Go: objctx) : objctx :=
  match Go with
  | objctx_empty => objctx_empty
  | objctx_lit x T => objctx_lit (s x) (rn_typ s T)
  | objctx_heap y T => objctx_heap (s y) (rn_typ s T)
  end.

Definition upd (s: var -> var) (x y: var) : var -> var :=
  fun z => If z = x then y else s z.

Scheme typ_mut := Induction for typ Sort Prop
with dec_mut := Induction for dec Sort Prop.
Combined Scheme typ_dec_mutind from typ_mut, dec_mut.

Scheme trm_mut := Induction for trm Sort Prop
with lit_mut := Induction for lit Sort Prop
with def_mut := Induction for def Sort Prop
with defs_mut := Induction for defs Sort Prop.
Combined Scheme trm_mutind from trm_mut, lit_mut, def_mut, defs_mut.

(* opening commutes with renaming *)
Lemma rn_open_avar : forall s k x a,
  rn_avar s (open_rec k x a) = open_rec k (s x) (rn_avar s a).
Proof.
  intros. destruct a; simpl; auto. case_if; auto.
Qed.

Lemma rn_open_typ_dec : forall s x,
  (forall T k, rn_typ s (open_rec k x T) = open_rec k (s x) (rn_typ s T)) /\
  (forall D k, rn_dec s (open_rec_dec k x D) = open_rec_dec k (s x) (rn_dec s D)).
Proof.
  intros s x. apply typ_dec_mutind; intros; simpl; try reflexivity; f_equal;
    try solve [ match goal with H: _ |- _ => apply H end ];
    try apply rn_open_avar.
Qed.

Lemma rn_open_typ : forall s k x T,
  rn_typ s (open_rec k x T) = open_rec k (s x) (rn_typ s T).
Proof. intros. apply (proj1 (rn_open_typ_dec s x)). Qed.

Lemma rn_open_dec : forall s k x D,
  rn_dec s (open_rec_dec k x D) = open_rec_dec k (s x) (rn_dec s D).
Proof. intros. apply (proj2 (rn_open_typ_dec s x)). Qed.

Lemma rn_open_trm_all : forall s x,
  (forall t k, rn_trm s (open_rec k x t) = open_rec k (s x) (rn_trm s t)) /\
  (forall l k, rn_lit s (open_rec_lit k x l) = open_rec_lit k (s x) (rn_lit s l)) /\
  (forall d k, rn_def s (open_rec_def k x d) = open_rec_def k (s x) (rn_def s d)) /\
  (forall ds k, rn_defs s (open_rec k x ds) = open_rec k (s x) (rn_defs s ds)).
Proof.
  intros s x. apply trm_mutind; intros; simpl; try reflexivity; f_equal;
    try solve [ match goal with H: _ |- _ => apply H end ];
    try apply rn_open_avar; try apply rn_open_typ.
Qed.

Lemma rn_open_trm : forall s k x t,
  rn_trm s (open_rec k x t) = open_rec k (s x) (rn_trm s t).
Proof. intros. apply (proj1 (rn_open_trm_all s x)). Qed.

Lemma rn_open_defs : forall s k x ds,
  rn_defs s (open_rec k x ds) = open_rec k (s x) (rn_defs s ds).
Proof. intros. apply (proj2 (proj2 (proj2 (rn_open_trm_all s x)))). Qed.

(* renaming only depends on free variables *)
Lemma rn_avar_ext : forall s1 s2 a,
  (forall x, x \in fv a -> s1 x = s2 x) -> rn_avar s1 a = rn_avar s2 a.
Proof.
  intros. destruct a; simpl; auto. f_equal. apply H. simpl. apply in_singleton_self.
Qed.

Ltac mem_solve :=
  match goal with Hs: forall x, x \in _ -> _ |- _ =>
    apply Hs; simpl in *; repeat rewrite in_union in *; try rewrite in_singleton in *; tauto end.

Ltac ext_case :=
  first [ match goal with IH: (forall _, _ -> _) -> ?L = ?R |- ?L = ?R =>
            apply IH; intros; mem_solve end
        | apply rn_avar_ext; intros; mem_solve
        | idtac ].

Lemma rn_typ_dec_ext : forall s1 s2,
  (forall T, (forall x, x \in fv_typ T -> s1 x = s2 x) -> rn_typ s1 T = rn_typ s2 T) /\
  (forall D, (forall x, x \in fv_dec D -> s1 x = s2 x) -> rn_dec s1 D = rn_dec s2 D).
Proof.
  intros s1 s2. apply typ_dec_mutind; intros; simpl in *; try reflexivity; f_equal; ext_case.
Qed.

Lemma rn_typ_ext : forall s1 s2 T,
  (forall x, x \in fv T -> s1 x = s2 x) -> rn_typ s1 T = rn_typ s2 T.
Proof. intros. apply (proj1 (rn_typ_dec_ext s1 s2)). auto. Qed.

Lemma rn_dec_ext : forall s1 s2 D,
  (forall x, x \in fv_dec D -> s1 x = s2 x) -> rn_dec s1 D = rn_dec s2 D.
Proof. intros. apply (proj2 (rn_typ_dec_ext s1 s2)). auto. Qed.

Lemma rn_trm_ext_all : forall s1 s2,
  (forall t, (forall x, x \in fv_trm t -> s1 x = s2 x) -> rn_trm s1 t = rn_trm s2 t) /\
  (forall l, (forall x, x \in fv_lit l -> s1 x = s2 x) -> rn_lit s1 l = rn_lit s2 l) /\
  (forall d, (forall x, x \in fv_def d -> s1 x = s2 x) -> rn_def s1 d = rn_def s2 d) /\
  (forall ds, (forall x, x \in fv_defs ds -> s1 x = s2 x) -> rn_defs s1 ds = rn_defs s2 ds).
Proof.
  intros s1 s2. apply trm_mutind; intros; simpl in *; try reflexivity; f_equal;
    first [ apply rn_typ_ext; intros; mem_solve | ext_case ].
Qed.

Lemma rn_avar_id : forall s a, (forall x, x \in fv a -> s x = x) -> rn_avar s a = a.
Proof.
  intros. destruct a; simpl; auto. f_equal. apply H. simpl. apply in_singleton_self.
Qed.

Lemma rn_typ_id : forall s T, (forall x, x \in fv T -> s x = x) -> rn_typ s T = T.
Proof.
  intros. transitivity (rn_typ (fun x => x) T).
  - apply rn_typ_ext. auto.
  - clear. induction T using typ_mut with
      (P0 := fun D => rn_dec (fun x => x) D = D); simpl; f_equal; auto;
      try (destruct a; auto); try (destruct a0; auto).
Qed.

Lemma rn_dec_id : forall s D, (forall x, x \in fv_dec D -> s x = x) -> rn_dec s D = D.
Proof.
  intros. pose proof (rn_typ_id s (typ_rcd D)). simpl in H0.
  specialize (H0 H). inversion H0. rewrite H2. auto.
Qed.

Lemma rn_trm_id_all : forall s,
  (forall t, (forall x, x \in fv_trm t -> s x = x) -> rn_trm s t = t) /\
  (forall l, (forall x, x \in fv_lit l -> s x = x) -> rn_lit s l = l) /\
  (forall d, (forall x, x \in fv_def d -> s x = x) -> rn_def s d = d) /\
  (forall ds, (forall x, x \in fv_defs ds -> s x = x) -> rn_defs s ds = ds).
Proof.
  intros s. apply trm_mutind; intros; simpl in *; try reflexivity; f_equal;
    first [ apply rn_typ_id; intros; mem_solve
          | match goal with IH: (forall _, _ -> _) -> ?L = ?R |- ?L = ?R =>
              apply IH; intros; mem_solve end
          | apply rn_avar_id; intros; mem_solve
          | idtac ].
Qed.

Lemma rn_trm_id : forall s t, (forall x, x \in fv t -> s x = x) -> rn_trm s t = t.
Proof. intros. apply (proj1 (rn_trm_id_all s)). auto. Qed.

Lemma rn_defs_id : forall s ds, (forall x, x \in fv ds -> s x = x) -> rn_defs s ds = ds.
Proof. intros. apply (proj2 (proj2 (proj2 (rn_trm_id_all s)))). auto. Qed.

Lemma upd_eq : forall s x y, upd s x y x = y.
Proof. intros. unfold upd. case_if; auto. Qed.

Lemma upd_neq : forall s x y z, z <> x -> upd s x y z = s z.
Proof. intros. unfold upd. case_if; auto. Qed.

Lemma rn_typ_upd_notin : forall s x y T, x \notin fv T -> rn_typ (upd s x y) T = rn_typ s T.
Proof.
  intros. apply rn_typ_ext. intros. apply upd_neq. intro; subst; auto.
Qed.

Lemma rn_dec_upd_notin : forall s x y D, x \notin fv_dec D -> rn_dec (upd s x y) D = rn_dec s D.
Proof.
  intros. apply rn_dec_ext. intros. apply upd_neq. intro; subst; auto.
Qed.

Lemma rn_trm_upd_notin : forall s x y t, x \notin fv t -> rn_trm (upd s x y) t = rn_trm s t.
Proof.
  intros. apply (proj1 (rn_trm_ext_all _ _)). intros. apply upd_neq. intro; subst; auto.
Qed.

Lemma rn_defs_upd_notin : forall s x y ds, x \notin fv ds -> rn_defs (upd s x y) ds = rn_defs s ds.
Proof.
  intros. apply (proj2 (proj2 (proj2 (rn_trm_ext_all _ _)))). intros. apply upd_neq. intro; subst; auto.
Qed.
(* ---------------- part B ---------------- *)

(* ------------------------------------------------------------------ *)
(* Context basics *)

Ltac fr := repeat match goal with
  | H: _ \notin _ \u _ |- _ => apply notin_union_r in H; destruct H
  end;
  repeat match goal with |- _ \notin _ \u _ => apply notin_union_l end;
  try assumption; auto.

Ltac in_solve := simpl in *; repeat rewrite in_union in *; repeat rewrite in_singleton in *; tauto.

Lemma ctx_binds_dom : forall v T G, ctx_binds v T G -> v \in ctx_dom G.
Proof.
  induction 1; simpl; repeat rewrite in_union; auto. left; apply in_singleton_self.
Qed.

Lemma ctx_binds_fv : forall v T G, ctx_binds v T G -> forall x, x \in fv T -> x \in ctx_fv G.
Proof.
  induction 1; simpl; intros; repeat rewrite in_union; auto.
Qed.

Lemma ctx_vis_dom : forall G v, ctx_vis G v -> v \in ctx_dom G.
Proof.
  induction 1; simpl; repeat rewrite in_union; auto. left; apply in_singleton_self.
Qed.

Lemma binds_in_dom : forall A (E: env A) x v, binds x v E -> x \in dom E.
Proof.
  intros. destruct (classic (x \in dom E)); auto. exfalso. eapply binds_fresh_inv; eauto.
Qed.

Lemma binds_in_fv_env : forall (E: env var) x v, binds x v E -> v \in fv_env E.
Proof.
  intros. destruct (classic (v \in fv_env E)); auto. exfalso.
  pose proof (fv_in_values_binds fv H H0). simpl in H1. apply H1. apply in_singleton_self.
Qed.

Inductive ctx_ext : ctx -> ctx -> Prop :=
| ce_refl : forall G, ctx_ext G G
| ce_push : forall G G' x vk T, ctx_ext G G' -> x \notin ctx_dom G' -> ctx_ext G (ctx_push G' x vk T)
| ce_hide : forall G G', ctx_ext G G' -> ctx_ext G (ctx_hide G').

Lemma ctx_ext_trans : forall G1 G2 G3, ctx_ext G1 G2 -> ctx_ext G2 G3 -> ctx_ext G1 G3.
Proof. introv H1 H2. induction H2; eauto using ctx_ext. Qed.

Lemma ctx_ext_dom : forall G G', ctx_ext G G' -> forall x, x \in ctx_dom G -> x \in ctx_dom G'.
Proof. induction 1; simpl; intros; auto. rewrite in_union. auto. Qed.

Lemma ctx_ext_binds : forall G G', ctx_ext G G' -> forall v T, ctx_binds v T G -> ctx_binds v T G'.
Proof.
  induction 1; intros; auto.
  - apply ctx_binds_n; auto. intro; subst. apply H0. eapply ctx_ext_dom; eauto. eapply ctx_binds_dom; eauto.
  - apply ctx_binds_hide; auto.
Qed.

Lemma ctx_ext_push : forall G x vk T, x \notin ctx_dom G -> ctx_ext G (ctx_push G x vk T).
Proof. intros. apply ce_push; auto. apply ce_refl. Qed.

(* ------------------------------------------------------------------ *)
(* Renaming and typ_indep *)

Ltac indep_inv := match goal with H: typ_indep _ _ |- _ => inversion H; subst; clear H end;
  try (match goal with H: typ_nulary _ |- _ => inversion H end).

Ltac ihi := match goal with
  | IH: forall n, typ_indep_b n ?A <-> _ |- typ_indep_b _ (rn_typ _ ?A) => apply IH; auto
  | IH: forall n, typ_indep_b n ?A <-> _ |- typ_indep_b _ ?A => apply IH; auto end.

Lemma rn_indep_iff : forall s T n, typ_indep (avar_b n) T <-> typ_indep (avar_b n) (rn_typ s T).
Proof.
  intros s T. induction T using typ_mut with
    (P0 := fun D => forall n, typ_indep (avar_b n) (typ_rcd D) <-> typ_indep (avar_b n) (typ_rcd (rn_dec s D)));
  intros n; simpl.
  - split; intros; constructor; constructor.
  - split; intros; constructor; constructor.
  - apply IHT.
  - split; intros; indep_inv; constructor; ihi.
  - split; intros; indep_inv; constructor; ihi.
  - destruct a; destruct a0; simpl; split; intros Hi; inversion Hi; subst; clear Hi;
      try (match goal with H: typ_nulary _ |- _ => inversion H end);
      solve [ apply typ_indep_sel; auto; intro Hc; inversion Hc; subst; auto; congruence
            | apply typ_indep_sel_normal; auto; intro Hc; inversion Hc; subst; auto; congruence ].
  - split; intros; indep_inv; apply typ_indep_bnd_b; ihi.
  - split; intros; indep_inv; apply typ_indep_fun_b; ihi.
  - split; intros; constructor; constructor.
  - split; intros; indep_inv; apply typ_indep_typ_b; ihi.
  - split; intros; indep_inv; apply typ_indep_fld; ihi.
  - split; intros; indep_inv; apply typ_indep_met_b; ihi.
Qed.

Lemma rn_indep : forall s T n, typ_indep (avar_b n) T -> typ_indep (avar_b n) (rn_typ s T).
Proof. intros. apply rn_indep_iff; auto. Qed.

Lemma rn_indep_inv : forall s T n, typ_indep (avar_b n) (rn_typ s T) -> typ_indep (avar_b n) T.
Proof. intros. eapply rn_indep_iff; eauto. Qed.

Lemma rn_nulary : forall s T, typ_nulary T -> rn_typ s T = T.
Proof. intros. inversion H; auto. Qed.

(* ------------------------------------------------------------------ *)
(* Renaming of type equivalence *)

Definition HE (s: var -> var) (e1 e2: env var) :=
  forall v1 v2, binds v1 v2 e1 -> e2 ⊢ s v1 ≈ s v2.

Definition env_vars (e: env var) := dom e \u fv_env e.

Lemma HE_upd : forall s e1 e2 x y, x \notin env_vars e1 -> HE s e1 e2 -> HE (upd s x y) e1 e2.
Proof.
  unfold HE, env_vars. intros. rewrite !upd_neq. auto.
  - intro; subst. apply H. rewrite in_union. right. eapply binds_in_fv_env; eauto.
  - intro; subst. apply H. rewrite in_union. left. eapply binds_in_dom; eauto.
Qed.

Lemma tyq_var_rn : forall e1 v1 v2, e1 ⊢ v1 ≈ v2 -> forall s e2, HE s e1 e2 -> e2 ⊢ s v1 ≈ s v2.
Proof.
  induction 1; intros.
  - apply tyq_var_refl.
  - apply H0; auto.
  - apply tyq_var_sym; auto.
  - eapply tyq_var_trans; eauto.
Qed.

Ltac pick_x0 L x0 := let F := fresh "Fr" in destruct (var_fresh L) as [x0 F].

Lemma tyq_typ_rn : forall e1 T1 T2, e1 ⊢ T1 ≈ T2 -> forall s e2, HE s e1 e2 -> e2 ⊢ rn_typ s T1 ≈ rn_typ s T2.
Proof.
  induction 1; intros; simpl.
  - rewrite rn_nulary; auto. apply tyq_typ_nulary; auto.
  - inversion H; subst; simpl; apply tyq_typ_andor; auto; constructor.
  - apply tyq_typ_fun; auto. intros x.
    pick_x0 (env_vars e \u fv t12 \u fv t22) x0.
    assert (HE (upd s x0 x) e e2) by (apply HE_upd; auto).
    specialize (H1 x0 (upd s x0 x) e2 ltac:(auto)).
    rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H1 by auto. auto.
  - apply tyq_typ_fld; auto.
  - apply tyq_typ_typ; intros x.
    + pick_x0 (env_vars e \u fv t11 \u fv t21) x0.
      assert (HE (upd s x0 x) e e2) by (apply HE_upd; auto).
    specialize (H0 x0 (upd s x0 x) e2 ltac:(auto)).
      rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H0 by auto. auto.
    + pick_x0 (env_vars e \u fv t12 \u fv t22) x0.
      assert (HE (upd s x0 x) e e2) by (apply HE_upd; auto).
    specialize (H2 x0 (upd s x0 x) e2 ltac:(auto)).
      rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H2 by auto. auto.
  - apply tyq_typ_sel_normal. eapply tyq_var_rn; eauto.
  - apply tyq_typ_sel.
  - apply tyq_typ_bnd. intros x.
    pick_x0 (env_vars e \u fv t1 \u fv t2) x0.
    assert (HE (upd s x0 x) e e2) by (apply HE_upd; auto).
    specialize (H0 x0 (upd s x0 x) e2 ltac:(auto)).
    rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H0 by auto. auto.
  - apply tyq_typ_met; auto.
    + intros x. pick_x0 (env_vars e \u fv t11 \u fv t21) x0.
      assert (HE (upd s x0 x) e e2) by (apply HE_upd; auto).
      specialize (H0 x0 (upd s x0 x) e2 ltac:(auto)).
      rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H0 by auto. auto.
    + intros x y. pick_x0 (env_vars e \u fv t13 \u fv t23) x0.
      pick_x0 (env_vars e \u fv t13 \u fv t23 \u \{x0}) y0.
      assert (HE (upd (upd s x0 x) y0 y) e e2).
      { apply HE_upd; auto. apply HE_upd; auto. }
      specialize (H3 x0 y0 _ e2 H5).
      rewrite !rn_open_typ, upd_eq, upd_neq, upd_eq, !rn_typ_upd_notin in H3 by auto. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Context morphisms *)

Section Morph.
Context {typing_mode: Mode}.

Definition HB (s: var -> var) G1 G2 e2 :=
  forall v T, ctx_binds v T G1 -> forall G2', ctx_ext G2 G2' -> G2' ⁏ e2 ⊢ s v ∶ rn_typ s T.

Definition HV (s: var -> var) G1 G2 :=
  forall v, ctx_vis G1 v -> ctx_vis G2 (s v).

Definition ctx_vars G := ctx_dom G \u ctx_fv G.

Lemma HB_upd : forall s G1 G2 e2 x y, x \notin ctx_vars G1 -> HB s G1 G2 e2 -> HB (upd s x y) G1 G2 e2.
Proof.
  unfold HB, ctx_vars. intros. rewrite upd_neq, rn_typ_upd_notin; auto.
  - intro Hx. apply H. rewrite in_union. right. eapply ctx_binds_fv; eauto.
  - intro; subst. apply H. rewrite in_union. left. eapply ctx_binds_dom; eauto.
Qed.

Lemma HV_upd : forall s G1 G2 x y, x \notin ctx_vars G1 -> HV s G1 G2 -> HV (upd s x y) G1 G2.
Proof.
  unfold HV, ctx_vars. intros. rewrite upd_neq; auto.
  intro; subst. apply H. rewrite in_union. left. eapply ctx_vis_dom; eauto.
Qed.

Lemma HB_push : forall s G1 G2 e2 x0 x vk T,
  HB s G1 G2 e2 -> s x0 = x -> x \notin ctx_dom G2 ->
  HB s (ctx_push G1 x0 vk T) (ctx_push G2 x vk (rn_typ s T)) e2.
Proof.
  unfold HB. intros. inversion H2; subst.
  - apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_e.
  - apply H; auto. eapply ctx_ext_trans; eauto. apply ctx_ext_push; auto.
Qed.

Lemma HV_push : forall s G1 G2 x0 x vk T vk' T',
  HV s G1 G2 -> s x0 = x -> x \notin ctx_dom G2 ->
  HV s (ctx_push G1 x0 vk T) (ctx_push G2 x vk' T').
Proof.
  unfold HV. intros. inversion H2; subst.
  - apply ctx_vis_e.
  - apply ctx_vis_n; auto. intro Hc. rewrite <- Hc in H1. apply H1. apply ctx_vis_dom; auto.
Qed.

Lemma HB_hide : forall s G1 G2 e2, HB s G1 G2 e2 -> HB s (ctx_hide G1) (ctx_hide G2) e2.
Proof.
  unfold HB. intros. inversion H0; subst. apply H; auto.
  eapply ctx_ext_trans; eauto. apply ce_hide. apply ce_refl.
Qed.

Lemma HV_hide : forall s G1 G2, HV s (ctx_hide G1) G2.
Proof. unfold HV. intros. inversion H. Qed.

Lemma ctx_vars_push : forall x G vk T y, y \notin ctx_vars (ctx_push G x vk T) ->
  y \notin ctx_vars G /\ y <> x /\ y \notin fv T.
Proof.
  unfold ctx_vars. simpl. intros. repeat rewrite notin_union in H.
  destruct H as [[Hx Hd] [Hf Hc]]. splits.
  - rewrite notin_union. auto.
  - intro; subst. apply Hx. apply in_singleton_self.
  - auto.
Qed.

Lemma rn_mut_marker : forall s T, rn_typ s (typ_mut_marker T) = typ_mut_marker (rn_typ s T).
Proof. reflexivity. Qed.

Lemma rn_objlit : forall s T, rn_typ s (typ_objlit typing_mode T) = typ_objlit typing_mode (rn_typ s T).
Proof. intros. destruct (mode_objlit_refcaps' typing_mode); reflexivity. Qed.

Scheme ty_var_mut := Induction for ty_var Sort Prop
with subtyp_mut := Induction for subtyp Sort Prop
with ty_incap_mut := Induction for ty_incap Sort Prop.
Combined Scheme ty_var_subtyp_mutind from ty_var_mut, subtyp_mut, ty_incap_mut.

Scheme ty_trm_mut := Induction for ty_trm Sort Prop
with ty_lit_mut := Induction for ty_lit Sort Prop
with ty_def_mut := Induction for ty_def Sort Prop
with ty_defs_mut := Induction for ty_defs Sort Prop.
Combined Scheme ty_trm_mutind from ty_trm_mut, ty_lit_mut, ty_def_mut, ty_defs_mut.

Definition src_vars G e := ctx_vars G \u env_vars e.

Ltac fa1 IH G1 e1 L x :=
  let x0 := fresh "x0" in
  pick_x0 (src_vars G1 e1 \u L) x0;
  unfold src_vars in *;
  specialize (IH x0 (upd _ x0 x)); rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in IH by auto;
  apply IH; [apply HB_upd | apply HE_upd]; auto.

Lemma morph_var_all :
  (forall G1 Go e1 x T, G1 §§ Go ⁏ e1 ⊢ x ∶ T -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 ->
      G2 §§ Go ⁏ e2 ⊢ s x ∶ rn_typ s T) /\
  (forall G1 Go e1 T U, subtyping G1 Go e1 T U -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 ->
      subtyping G2 Go e2 (rn_typ s T) (rn_typ s U)) /\
  (forall G1 Go e1 T U, obj_ref_incap G1 Go e1 T U -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 ->
      obj_ref_incap G2 Go e2 (rn_typ s T) (rn_typ s U)).
Proof.
  apply ty_var_subtyp_mutind; intros; simpl in *;
    try match goal with H: HB ?f _ _ _ |- _ => is_var f; rename f into sg end.
  (* ty_var *)
  - apply H; auto. apply ce_refl.
  - apply ty_rec_intro.
    + rewrite <- rn_open_typ. eauto.
    + apply rn_indep; auto.
    + intros. rewrite <- rn_open_typ. eapply H0; eauto.
  - rewrite rn_open_typ. apply ty_rec_elim; auto. apply rn_indep; auto.
  - apply ty_var_and; auto.
  - eapply ty_var_sub; eauto.
  - eapply ty_var_mut_top; eauto.
  (* subtyp *)
  - apply subtyp_top.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - eapply subtyp_trans; eauto.
  - apply subtyp_and11.
  - apply subtyp_and12.
  - apply subtyp_and2; eauto.
  - apply subtyp_or11.
  - apply subtyp_or12.
  - apply subtyp_or2; eauto.
  - apply subtyp_fld; eauto.
  - apply subtyp_typ; intros x.
    + pick_x0 (src_vars G e \u fv S1 \u fv S2) x0. unfold src_vars in *.
      specialize (H x0 (upd sg x0 x) G2 e2). rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H by auto.
      apply H; [apply HB_upd | apply HE_upd]; auto.
    + pick_x0 (src_vars G e \u fv T1 \u fv T2) x0. unfold src_vars in *.
      specialize (H0 x0 (upd sg x0 x) G2 e2). rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H0 by auto.
      apply H0; [apply HB_upd | apply HE_upd]; auto.
  - rewrite rn_open_typ. apply subtyp_sel2 with (T := rn_typ sg T). apply (H sg G2 e2); auto.
  - rewrite rn_open_typ. apply subtyp_sel1 with (S := rn_typ sg S). apply (H sg G2 e2); auto.
  - apply subtyp_fun with (L := L \u src_vars G e \u fv T1 \u fv T2 \u fv S2 \u ctx_dom G2); auto.
    intros x Hx.
    pick_x0 (L \u src_vars G e \u fv T1 \u fv T2 \u fv S2) x0. unfold src_vars in *.
    specialize (H0 x0 ltac:(auto) (upd sg x0 x) (ctx_push G2 x v_par (rn_typ sg S2)) e2).
    rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H0 by auto.
    apply H0; [ | apply HE_upd; auto].
    rewrite <- (rn_typ_upd_notin sg x S2) by auto.
    apply HB_push; [apply HB_upd | apply upd_eq | ]; auto.
  - apply subtyp_met with (L := L \u src_vars G e \u fv TC1 \u fv TC2 \u fv TZ2 \u fv TR1 \u fv TR2 \u ctx_dom G2); auto.
    + intros x Hx.
      pick_x0 (L \u src_vars G e \u fv TC1 \u fv TC2 \u fv TZ2) x0. unfold src_vars in *.
      specialize (H0 x0 ltac:(auto) (upd sg x0 x) (ctx_push G2 x v_par (rn_typ sg TZ2)) e2).
      rewrite !rn_open_typ, !upd_eq, !rn_typ_upd_notin in H0 by auto.
      apply H0; [ | apply HE_upd; auto].
      rewrite <- (rn_typ_upd_notin sg x TZ2) by auto.
      apply HB_push; [apply HB_upd | apply upd_eq | ]; auto.
    + intros. apply rn_indep. apply t; auto. eapply rn_indep_inv; eauto.
    + intros x Hx y Hxy Hy.
      pick_x0 (L \u src_vars G e \u fv TC1 \u fv TC2 \u fv TZ2 \u fv TR1 \u fv TR2) x0.
      pick_x0 (L \u src_vars G e \u fv TC1 \u fv TC2 \u fv TZ2 \u fv TR1 \u fv TR2 \u \{x0}) y0.
      unfold src_vars in *.
      specialize (H1 x0 ltac:(auto) y0 ltac:(auto) ltac:(auto) (upd (upd sg x0 x) y0 y)
        (ctx_push (ctx_push G2 x v_par (rn_typ sg TZ2)) y v_recv (open_rec 0 x (rn_typ sg TC2))) e2).
      rewrite !rn_open_typ, upd_eq, upd_neq, upd_eq, !rn_typ_upd_notin in H1 by auto.
      apply H1; [ | apply HE_upd; auto; apply HE_upd; auto].
      replace (open_rec 0 x (rn_typ sg TC2)) with (rn_typ (upd (upd sg x0 x) y0 y) (open_rec 0 x0 TC2)).
      2:{ rewrite rn_open_typ, upd_neq, upd_eq, !rn_typ_upd_notin; auto. }
      apply HB_push; [ | apply upd_eq | simpl; auto ].
      replace (rn_typ sg TZ2) with (rn_typ (upd (upd sg x0 x) y0 y) TZ2).
      2:{ rewrite !rn_typ_upd_notin; auto. }
      apply HB_push; [ | rewrite upd_neq, upd_eq; auto | auto ].
      apply HB_upd; auto. apply HB_upd; auto.
  - apply subtyp_tyq. eapply tyq_typ_rn; eauto.
  - apply subtyp_typ_and.
  - apply subtyp_dist.
  - apply subtyp_nocap_bnd.
  - apply subtyp_nocap_typ.
  - apply subtyp_nocap_fld.
  - apply subtyp_nocap_met.
  - apply subtyp_nocap_fun; auto.
  - apply subtyp_nocap_mut_top_boundless; auto.
  - apply subtyp_nocap_mut_top_complement; auto.
  - apply subtyp_nocap_mut_bot; auto.
  - apply subtyp_mut_top; auto.
  (* incap *)
  - apply ty_incap_top.
  - apply ty_incap_bot.
  - apply ty_incap_typ.
  - apply ty_incap_cap.
  - apply ty_incap_met.
  - apply ty_incap_fld.
  - apply ty_incap_sel with (S := rn_typ sg S) (T := rn_typ sg T);
      first [ rewrite <- rn_open_typ; eapply H0; eauto | eapply H; eauto ].
  - apply ty_incap_rec.
  - apply ty_incap_and; eauto.
  - apply ty_incap_or; eauto.
  - apply ty_incap_fun; auto.
  - apply ty_incap_nocap; auto.
Qed.

Lemma morph_var : forall G1 e1 x T, G1 ⁏ e1 ⊢ x ∶ T -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 ->
  G2 ⁏ e2 ⊢ s x ∶ rn_typ s T.
Proof. intros. eapply (proj1 morph_var_all); eauto. Qed.

Lemma morph_sub : forall G1 e1 T U, G1 ⁏ e1 ⊢ T <: U -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 ->
  G2 ⁏ e2 ⊢ rn_typ s T <: rn_typ s U.
Proof. intros. eapply (proj1 (proj2 morph_var_all)); eauto. Qed.

Lemma morph_incap : forall G1 e1 T U, G1 ⁏ e1 ⊢ T ∶icp U -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 ->
  G2 ⁏ e2 ⊢ rn_typ s T ∶icp rn_typ s U.
Proof. intros. eapply (proj2 (proj2 morph_var_all)); eauto. Qed.

Lemma morph_capbnd : forall C G1 Go e1 T1 T2, G1 §§ Go ⁏ e1 ⊢ T1 ∶cpb⟦C⟧ T2 ->
  forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 -> G2 §§ Go ⁏ e2 ⊢ rn_typ s T1 ∶cpb⟦C⟧ rn_typ s T2.
Proof.
  induction 1; intros; simpl.
  - apply ty_capbnd_top.
  - apply ty_capbnd_bot.
  - apply ty_capbnd_typ.
  - apply ty_capbnd_cap_sel.
  - apply ty_capbnd_cap_ignore; auto.
  - apply ty_capbnd_met.
  - apply ty_capbnd_fld.
  - apply ty_capbnd_sel with (S := rn_typ s S) (T := rn_typ s T).
    + apply (morph_var H H1 H2).
    + rewrite <- rn_open_typ. auto.
  - apply ty_capbnd_rec.
  - apply ty_capbnd_and; auto.
  - apply ty_capbnd_or; auto.
  - apply ty_capbnd_all.
Qed.

Lemma morph_vpa : forall G1 e1 x T U, G1 ⁏ e1 ⊢ x ▷ T ⟶ U ->
  forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 -> G2 ⁏ e2 ⊢ s x ▷ rn_typ s T ⟶ rn_typ s U.
Proof.
  unfold viewpoint_adapt. intros. destruct (mode_viewpoint_adaptation' typing_mode).
  - subst; auto.
  - inversion H; subst. simpl. apply viewpoint_adapt_cap_strip_combine.
    + eapply morph_incap; eauto.
    + eapply morph_capbnd; eauto.
Qed.

Definition Gok (s: var -> var) Go G2 :=
  match Go with objctx_lit x _ => s x \notin ctx_dom G2 | _ => True end.

Definition objctx_vars Go :=
  match Go with objctx_empty => \{} | objctx_lit x T => \{x} \u fv T | objctx_heap y T => \{y} \u fv T end.

Lemma HB_obj : forall s G1 G2 e2 Go, HB s G1 G2 e2 -> Gok s Go G2 ->
  HB s (ctx_obj G1 Go) (ctx_obj G2 (rn_objctx s Go)) e2.
Proof.
  intros. destruct Go; simpl in *; auto.
  rewrite <- rn_open_typ. apply HB_push; auto.
Qed.

Lemma HV_obj : forall s G1 G2 Go, HV s G1 G2 -> Gok s Go G2 ->
  HV s (ctx_obj G1 Go) (ctx_obj G2 (rn_objctx s Go)).
Proof.
  intros. destruct Go; simpl in *; auto. apply HV_push; auto.
Qed.

Lemma ctx_dom_obj : forall G Go x, x \in ctx_dom (ctx_obj G Go) -> x \in ctx_dom G \/ x \in objctx_vars Go.
Proof.
  intros. destruct Go; simpl in *; auto. repeat rewrite in_union in *. tauto.
Qed.

Definition vh G := match mode_visibility' typing_mode with
  | mode_visibility_all => G | mode_visibility_hide_method => ctx_hide G end.

Definition rcv_of Go xz TC xc :=
  match Go with
  | objctx_empty => open_rec 0 xz TC
  | objctx_lit x T => typ_and (open_rec 0 xz TC) (typ_and (open_rec 0 x T) (open_rec 0 xc T))
  | objctx_heap y T => typ_and (open_rec 0 xz TC) (typ_and (open_rec 0 y T) (open_rec 0 xc T))
  end.

Lemma ctx_obj_met_eq : forall G Go xz TZ xc TC,
  ctx_obj_met typing_mode G Go xz TZ xc TC =
  ctx_push (ctx_push (vh (ctx_obj G Go)) xz v_par TZ) xc v_recv (rcv_of Go xz TC xc).
Proof. intros. destruct Go; reflexivity. Qed.

Lemma rn_rcv_of : forall s Go xz TC xc,
  rn_typ s (rcv_of Go xz TC xc) = rcv_of (rn_objctx s Go) (s xz) (rn_typ s TC) (s xc).
Proof. intros. destruct Go; simpl; rewrite ?rn_open_typ; reflexivity. Qed.

Lemma HB_vh : forall s B1 B2 e2, HB s B1 B2 e2 -> HB s (vh B1) (vh B2) e2.
Proof. unfold vh. intros. destruct (mode_visibility' typing_mode); auto. apply HB_hide; auto. Qed.

Lemma HV_vh : forall s B1 B2, HV s B1 B2 -> HV s (vh B1) (vh B2).
Proof. unfold vh. intros. destruct (mode_visibility' typing_mode); auto. apply HV_hide. Qed.

Lemma ctx_dom_vh : forall B x, x \in ctx_dom (vh B) -> x \in ctx_dom B.
Proof. unfold vh. intros. destruct (mode_visibility' typing_mode); auto. Qed.

Lemma HB_obj_met : forall s G1 G2 e2 Go xz0 xc0 xz xc TZ TC,
  HB s G1 G2 e2 -> Gok s Go G2 -> s xz0 = xz -> s xc0 = xc ->
  xz \notin ctx_dom G2 \u objctx_vars (rn_objctx s Go) -> xc \notin ctx_dom G2 \u objctx_vars (rn_objctx s Go) \u \{xz} ->
  HB s (ctx_obj_met typing_mode G1 Go xz0 TZ xc0 TC)
       (ctx_obj_met typing_mode G2 (rn_objctx s Go) xz (rn_typ s TZ) xc (rn_typ s TC)) e2.
Proof.
  intros. rewrite !ctx_obj_met_eq.
  assert (Hob: HB s (ctx_obj G1 Go) (ctx_obj G2 (rn_objctx s Go)) e2) by (apply HB_obj; auto).
  replace (rcv_of (rn_objctx s Go) xz (rn_typ s TC) xc) with (rn_typ s (rcv_of Go xz0 TC xc0))
    by (rewrite rn_rcv_of; subst; auto).
  apply HB_push; auto.
  - apply HB_push; auto. apply HB_vh; auto.
    intro Hc. apply H3. apply ctx_dom_vh in Hc. apply ctx_dom_obj in Hc. rewrite in_union. auto.
  - simpl. intro Hc. apply H4. rewrite in_union in Hc. rewrite !in_union. destruct Hc.
    + right. auto.
    + apply ctx_dom_vh in H5. apply ctx_dom_obj in H5. tauto.
Qed.

Lemma HV_obj_met : forall s G1 G2 Go xz0 xc0 xz xc TZ TC TZ' TC',
  HV s G1 G2 -> Gok s Go G2 -> s xz0 = xz -> s xc0 = xc ->
  xz \notin ctx_dom G2 \u objctx_vars (rn_objctx s Go) -> xc \notin ctx_dom G2 \u objctx_vars (rn_objctx s Go) \u \{xz} ->
  HV s (ctx_obj_met typing_mode G1 Go xz0 TZ xc0 TC)
       (ctx_obj_met typing_mode G2 (rn_objctx s Go) xz TZ' xc TC').
Proof.
  intros. rewrite !ctx_obj_met_eq.
  assert (Hob: HV s (ctx_obj G1 Go) (ctx_obj G2 (rn_objctx s Go))) by (apply HV_obj; auto).
  apply HV_push; auto.
  - apply HV_push; auto. apply HV_vh; auto.
    intro Hc. apply H3. apply ctx_dom_vh in Hc. apply ctx_dom_obj in Hc. rewrite in_union. auto.
  - simpl. intro Hc. apply H4. rewrite in_union in Hc. rewrite !in_union. destruct Hc.
    + right. auto.
    + apply ctx_dom_vh in H5. apply ctx_dom_obj in H5. tauto.
Qed.

Lemma get_def_rn : forall s l ds,
  get_def l (rn_defs s ds) = match get_def l ds with Some d => Some (rn_def s d) | None => None end.
Proof.
  induction ds; simpl; auto. case_if; case_if; auto.
  - exfalso. destruct d; simpl in *; auto.
  - exfalso. destruct d; simpl in *; auto.
Qed.

Lemma label_rn_def : forall s d, label_of (rn_def s d) = label_of d.
Proof. destruct d; reflexivity. Qed.

Lemma defs_hasnt_rn : forall s ds l, defs_hasnt ds l -> defs_hasnt (rn_defs s ds) l.
Proof. unfold defs_hasnt. intros. rewrite get_def_rn, H. auto. Qed.

Lemma defs_has_rn : forall s ds d, defs_has ds d -> defs_has (rn_defs s ds) (rn_def s d).
Proof. unfold defs_has. intros. rewrite get_def_rn, label_rn_def, H. auto. Qed.

Lemma rn_objctx_upd_notin : forall s x y Go, x \notin objctx_vars Go -> rn_objctx (upd s x y) Go = rn_objctx s Go.
Proof.
  intros. destruct Go; simpl in *; auto; rewrite upd_neq, rn_typ_upd_notin; auto;
  intro; subst; apply H; rewrite in_union; auto using in_singleton_self.
Qed.

Lemma Gok_upd : forall s x y Go G2, x \notin objctx_vars Go -> Gok s Go G2 -> Gok (upd s x y) Go G2.
Proof.
  intros. destruct Go; simpl in *; auto. rewrite upd_neq; auto;
  intro; subst; apply H; rewrite in_union; left; apply in_singleton_self.
Qed.

Lemma morph_trm_all :
  (forall G1 Go e1 t T, G1 §§ Go ⁏ e1 ⊢ t ∶ T -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 -> HV s G1 G2 ->
      Gok s Go G2 -> G2 §§ rn_objctx s Go ⁏ e2 ⊢ rn_trm s t ∶ rn_typ s T) /\
  (forall G1 Go e1 l T, G1 §§ Go ⁏ e1 ⊢ l ∶ T -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 -> HV s G1 G2 ->
      Gok s Go G2 -> G2 §§ rn_objctx s Go ⁏ e2 ⊢ rn_lit s l ∶ rn_typ s T) /\
  (forall G1 Go e1 d D, G1 §§ Go ⁏ e1 ⊢ d ∶d D -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 -> HV s G1 G2 ->
      Gok s Go G2 -> G2 §§ rn_objctx s Go ⁏ e2 ⊢ rn_def s d ∶d rn_dec s D) /\
  (forall G1 Go e1 ds T, G1 §§ Go ⁏ e1 ⊢ ds ∶ T -> forall s G2 e2, HB s G1 G2 e2 -> HE s e1 e2 -> HV s G1 G2 ->
      Gok s Go G2 -> G2 §§ rn_objctx s Go ⁏ e2 ⊢ rn_defs s ds ∶ rn_typ s T).
Proof.
  apply ty_trm_mutind; intros; simpl in *;
    try match goal with H: HB ?f _ _ _ |- _ => is_var f; rename f into sg end.
  - apply ty_trm_var; auto. eapply morph_var; eauto.
  - rewrite rn_open_typ. eapply ty_trm_apply; eauto.
    + apply (morph_var o); auto.
    + apply (morph_var o0); auto.
  - eapply ty_trm_read; eauto.
    + apply (morph_var o); auto.
    + eapply morph_vpa; eauto.
  - eapply ty_trm_write; eauto.
    + intros. apply (morph_var (o H3)); auto.
    + apply (morph_var o0); auto.
    + apply (morph_var o1); auto.
  - rewrite !rn_open_typ. apply ty_trm_call with (TC := rn_typ sg TC) (TZ := rn_typ sg TZ); auto.
    + apply (morph_var o); auto.
    + apply (morph_var o0); auto.
    + intros. apply rn_indep; auto.
    + rewrite <- rn_open_typ. apply (morph_var o1); auto.
  - apply ty_trm_let with (L := L \u src_vars G e \u fv u \u fv U \u fv T \u ctx_dom G2) (T := rn_typ sg T); eauto.
    intros x Hx. pick_x0 (L \u src_vars G e \u fv u \u fv U \u fv T) x0. unfold src_vars in *.
    specialize (H0 x0 ltac:(auto) (upd sg x0 x) (ctx_push G2 x v_let (rn_typ sg T)) e2).
    rewrite rn_open_trm, !upd_eq, rn_trm_upd_notin, !rn_typ_upd_notin in H0 by auto.
    apply H0; auto.
    + rewrite <- (rn_typ_upd_notin sg x T) by auto. apply HB_push; [apply HB_upd | apply upd_eq | ]; auto.
    + apply HE_upd; auto.
    + apply HV_push; [apply HV_upd | apply upd_eq | ]; auto.
  - apply ty_trm_lit with (L := L \u src_vars G e \u fv u \u fv U \u fv T \u ctx_dom G2) (T := rn_typ sg T); eauto.
    intros x Hx. pick_x0 (L \u src_vars G e \u fv u \u fv U \u fv T) x0. unfold src_vars in *.
    specialize (H0 x0 ltac:(auto) (upd sg x0 x) (ctx_push G2 x v_let (rn_typ sg T)) e2).
    rewrite rn_open_trm, !upd_eq, rn_trm_upd_notin, !rn_typ_upd_notin in H0 by auto.
    apply H0; auto.
    + rewrite <- (rn_typ_upd_notin sg x T) by auto. apply HB_push; [apply HB_upd | apply upd_eq | ]; auto.
    + apply HE_upd; auto.
    + apply HV_push; [apply HV_upd | apply upd_eq | ]; auto.
  - eapply ty_trm_sub; eauto. eapply morph_sub; eauto.
  - apply ty_lit_fun with (L := L \u src_vars G e \u fv t \u fv U \u fv T \u ctx_dom G2); auto.
    intros x Hx. pick_x0 (L \u src_vars G e \u fv t \u fv U \u fv T) x0. unfold src_vars in *.
    specialize (H x0 ltac:(auto) (upd sg x0 x) (ctx_push G2 x v_par (rn_typ sg T)) e2).
    rewrite rn_open_trm, rn_open_typ, !upd_eq, rn_trm_upd_notin, !rn_typ_upd_notin in H by auto.
    apply H; auto.
    + rewrite <- (rn_typ_upd_notin sg x T) by auto. apply HB_push; [apply HB_upd | apply upd_eq | ]; auto.
    + apply HE_upd; auto.
    + apply HV_push; [apply HV_upd | apply upd_eq | ]; auto.
  - rewrite rn_objlit. apply ty_lit_obj with (L := L \u src_vars G e \u fv ds \u fv T \u ctx_dom G2).
    + intros x Hx. pick_x0 (L \u src_vars G e \u fv ds \u fv T) x0. unfold src_vars in *.
      specialize (H x0 ltac:(auto) (upd sg x0 x) G2 e2).
      simpl in H. rewrite rn_open_defs, rn_open_typ, !upd_eq, rn_defs_upd_notin, !rn_typ_upd_notin in H by auto.
      apply H; try (apply HB_upd; auto); try (apply HE_upd; auto); try (apply HV_upd; auto);
        try (simpl; rewrite upd_eq); fr.
    + apply rn_indep; auto.
  - apply ty_def_typ with (L := L \u env_vars e \u fv T \u fv U). intros x Hx.
    pick_x0 (L \u env_vars e \u fv T \u fv U) x0.
    assert (HE (upd sg x0 x) e e2) by (apply HE_upd; auto).
    pose proof (tyq_typ_rn (t x0 ltac:(auto)) H3).
    rewrite !rn_open_typ, upd_eq, !rn_typ_upd_notin in H4 by auto. auto.
  - apply ty_def_fld.
    + intros. apply (@HV_obj sg G G2 Go); auto.
    + apply (morph_var o); auto. apply HB_obj; auto.
  - apply ty_def_met with (L := L \u src_vars G e \u objctx_vars Go \u fv t \u fv TC \u fv TZ \u fv TR
                                  \u ctx_dom G2 \u objctx_vars (rn_objctx sg Go)).
    intros xz Hxz xc Hxc Hxc2.
    pick_x0 (L \u src_vars G e \u objctx_vars Go \u fv t \u fv TC \u fv TZ \u fv TR) x0.
    pick_x0 (L \u src_vars G e \u objctx_vars Go \u fv t \u fv TC \u fv TZ \u fv TR \u \{x0}) y0.
    unfold src_vars in *.
    specialize (H x0 ltac:(auto) y0 ltac:(auto) ltac:(auto) (upd (upd sg x0 xz) y0 xc)
      (ctx_obj_met typing_mode G2 (rn_objctx sg Go) xz (rn_typ sg TZ) xc (rn_typ sg TC)) e2).
    rewrite !rn_open_trm, !rn_open_typ, upd_eq, upd_neq, upd_eq, rn_trm_upd_notin, rn_trm_upd_notin,
      !rn_typ_upd_notin in H by auto.
    apply H; auto.
    + replace (rn_typ sg TZ) with (rn_typ (upd (upd sg x0 xz) y0 xc) TZ) by (rewrite !rn_typ_upd_notin; auto).
      replace (rn_typ sg TC) with (rn_typ (upd (upd sg x0 xz) y0 xc) TC) by (rewrite !rn_typ_upd_notin; auto).
      replace (rn_objctx sg Go) with (rn_objctx (upd (upd sg x0 xz) y0 xc) Go) by (rewrite !rn_objctx_upd_notin; auto).
      apply HB_obj_met; auto.
      * apply HB_upd; auto. apply HB_upd; auto.
      * apply Gok_upd; auto. apply Gok_upd; auto.
      * rewrite upd_neq, upd_eq; auto.
      * apply upd_eq.
      * rewrite !rn_objctx_upd_notin; auto.
      * rewrite !rn_objctx_upd_notin; auto.
    + apply HE_upd; auto. apply HE_upd; auto.
    + replace (rn_objctx sg Go) with (rn_objctx (upd (upd sg x0 xz) y0 xc) Go) by (rewrite !rn_objctx_upd_notin; auto).
      apply HV_obj_met; auto.
      * apply HV_upd; auto. apply HV_upd; auto.
      * apply Gok_upd; auto. apply Gok_upd; auto.
      * rewrite upd_neq, upd_eq; auto.
      * apply upd_eq.
      * rewrite !rn_objctx_upd_notin; auto.
      * rewrite !rn_objctx_upd_notin; auto.
  - apply ty_defs_one; auto.
  - apply ty_defs_cons; auto. rewrite label_rn_def. apply defs_hasnt_rn; auto.
Qed.

End Morph.
(* ---------------- part C ---------------- *)

Lemma rn_id_typ : forall T, rn_typ (fun x => x) T = T.
Proof. intros. apply rn_typ_id. auto. Qed.
Lemma rn_id_trm : forall t, rn_trm (fun x => x) t = t.
Proof. intros. apply rn_trm_id. auto. Qed.
Lemma rn_id_defs : forall t, rn_defs (fun x => x) t = t.
Proof. intros. apply rn_defs_id. auto. Qed.
Lemma rn_id_lit : forall l, rn_lit (fun x => x) l = l.
Proof. intros. apply (proj1 (proj2 (rn_trm_id_all _))). auto. Qed.
Lemma rn_id_def : forall d, rn_def (fun x => x) d = d.
Proof. intros. apply (proj1 (proj2 (proj2 (rn_trm_id_all _)))). auto. Qed.
Lemma rn_id_dec : forall D, rn_dec (fun x => x) D = D.
Proof. intros. apply rn_dec_id. auto. Qed.
Lemma rn_id_objctx : forall Go, rn_objctx (fun x => x) Go = Go.
Proof. destruct Go; simpl; rewrite ?rn_id_typ; auto. Qed.

Inductive ctx_extp : ctx -> ctx -> Prop :=
| cp_refl : forall G, ctx_extp G G
| cp_push : forall G G' x vk T, ctx_extp G G' -> x \notin ctx_dom G' -> ctx_extp G (ctx_push G' x vk T).

Lemma ctx_extp_ext : forall G G', ctx_extp G G' -> ctx_ext G G'.
Proof. induction 1; econstructor; eauto. Qed.

Lemma ctx_extp_trans : forall G1 G2 G3, ctx_extp G1 G2 -> ctx_extp G2 G3 -> ctx_extp G1 G3.
Proof. introv H1 H2. induction H2; eauto using ctx_extp. Qed.

Lemma ctx_extp_vis : forall G G', ctx_extp G G' -> forall v, ctx_vis G v -> ctx_vis G' v.
Proof.
  induction 1; intros; auto. apply ctx_vis_n; auto. intro; subst. apply H0.
  apply (ctx_ext_dom (ctx_extp_ext H)). apply ctx_vis_dom; auto.
Qed.

Definition env_ext (e e': env var) := forall v1 v2, binds v1 v2 e -> binds v1 v2 e'.

Lemma env_ext_refl : forall e, env_ext e e.
Proof. unfold env_ext. auto. Qed.

Lemma env_ext_trans : forall e1 e2 e3, env_ext e1 e2 -> env_ext e2 e3 -> env_ext e1 e3.
Proof. unfold env_ext. auto. Qed.

Lemma env_ext_push : forall (e: env var) w y, w \notin dom e -> env_ext e (e & w ~ y).
Proof. unfold env_ext. intros. apply binds_push_neq; auto. intro; subst. apply H. eapply binds_in_dom; eauto. Qed.

Section Weak.
Context {typing_mode: Mode}.

Lemma HB_id : forall G G' e', ctx_ext G G' -> HB (fun x => x) G G' e'.
Proof.
  unfold HB. intros. rewrite rn_id_typ. apply ty_var_var. eapply ctx_ext_binds; eauto.
  eapply ctx_ext_binds; eauto.
Qed.

Lemma HE_id : forall e e', env_ext e e' -> HE (fun x => x) e e'.
Proof. unfold HE. intros. apply tyq_var_binds. auto. Qed.

Lemma HV_id : forall G G', ctx_extp G G' -> HV (fun x => x) G G'.
Proof. unfold HV. intros. eapply ctx_extp_vis; eauto. Qed.

Lemma weaken_var : forall G e (x: var) T G' e', G ⁏ e ⊢ x ∶ T -> ctx_ext G G' -> env_ext e e' -> G' ⁏ e' ⊢ x ∶ T.
Proof.
  intros. pose proof (morph_var H (HB_id e' H0) (HE_id H1)). rewrite rn_id_typ in H2. auto.
Qed.

Lemma weaken_sub : forall G e T U G' e', G ⁏ e ⊢ T <: U -> ctx_ext G G' -> env_ext e e' -> G' ⁏ e' ⊢ T <: U.
Proof.
  intros. pose proof (morph_sub H (HB_id e' H0) (HE_id H1)). rewrite !rn_id_typ in H2. auto.
Qed.

Lemma weaken_incap : forall G e T U G' e', G ⁏ e ⊢ T ∶icp U -> ctx_ext G G' -> env_ext e e' -> G' ⁏ e' ⊢ T ∶icp U.
Proof.
  intros. pose proof (morph_incap H (HB_id e' H0) (HE_id H1)). rewrite !rn_id_typ in H2. auto.
Qed.

Lemma weaken_capbnd : forall C G e T U G' e', G ⁏ e ⊢ T ∶cpb⟦C⟧ U -> ctx_ext G G' -> env_ext e e' ->
  G' ⁏ e' ⊢ T ∶cpb⟦C⟧ U.
Proof.
  intros. pose proof (morph_capbnd H (HB_id e' H0) (HE_id H1)). rewrite !rn_id_typ in H2. auto.
Qed.

Lemma weaken_vpa : forall G e (x: var) T U G' e', G ⁏ e ⊢ x ▷ T ⟶ U -> ctx_ext G G' -> env_ext e e' ->
  G' ⁏ e' ⊢ x ▷ T ⟶ U.
Proof.
  intros. pose proof (@morph_vpa _ G e x T U H (fun x => x) G' e' (HB_id e' H0) (HE_id H1)). rewrite !rn_id_typ in H2. auto.
Qed.

Lemma weaken_trm : forall G e (t: trm) T G' e', G ⁏ e ⊢ t ∶ T -> ctx_extp G G' -> env_ext e e' -> G' ⁏ e' ⊢ t ∶ T.
Proof.
  intros. pose proof ((proj1 morph_trm_all) _ _ _ _ _ H (fun x => x) G' e'
    (HB_id e' (ctx_extp_ext H0)) (HE_id H1) (HV_id H0) I).
  rewrite rn_id_typ, rn_id_trm in H2. auto.
Qed.

Lemma weaken_defs : forall G Go e (ds: defs) T G' e', G §§ Go ⁏ e ⊢ ds ∶ T -> ctx_extp G G' -> env_ext e e' ->
  Gok (fun x => x) Go G' -> G' §§ Go ⁏ e' ⊢ ds ∶ T.
Proof.
  intros. pose proof ((proj2 (proj2 (proj2 morph_trm_all))) _ _ _ _ _ H (fun x => x) G' e'
    (HB_id e' (ctx_extp_ext H0)) (HE_id H1) (HV_id H0) H2).
  rewrite rn_id_typ, rn_id_defs, rn_id_objctx in H3. auto.
Qed.

Lemma weaken_tyq : forall e T U e', e ⊢ T ≈ U -> env_ext e e' -> e' ⊢ T ≈ U.
Proof.
  intros. pose proof (tyq_typ_rn H (HE_id H0)). rewrite !rn_id_typ in H1. auto.
Qed.

End Weak.
(* ---------------- part D ---------------- *)

Section Modes.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma mm_fun : mode_has_fun' typing_mode = false.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
Lemma mm_refcaps : mode_refcaps' typing_mode = mode_refcaps_mutability.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
Lemma mm_corr : mode_refcap_corr' typing_mode = mode_refcap_corr_ref_mutability.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
Lemma mm_vpa : mode_viewpoint_adaptation' typing_mode = mode_viewpoint_adapt_mutability.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
Lemma mm_objlit : mode_objlit_refcaps' typing_mode = mode_objlit_refcaps_mutable.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
Lemma mm_vis : mode_visibility' typing_mode = mode_visibility_hide_method.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
Lemma mm_incap : mode_has_incap' typing_mode = true.
Proof. destruct typing_mode; simpl in *; try congruence; reflexivity. Qed.
Lemma mm_mut_top : mode_mut_top' typing_mode = mode_mut_top_subtype ->
  mode_top_nm' typing_mode <> mode_top_nm_none.
Proof. destruct typing_mode; simpl in *; congruence. Qed.
End Modes.

Lemma ctx_binds_func : forall G v T1 T2, ctx_binds v T1 G -> ctx_binds v T2 G -> T1 = T2.
Proof.
  induction G; intros; inversion H; inversion H0; subst; auto; try congruence.
  eapply IHG; eauto. eapply IHG; eauto.
Qed.

Lemma ctx_binds_push_inv : forall G x vk T v U, ctx_binds v U (ctx_push G x vk T) ->
  (v = x /\ U = T) \/ (v <> x /\ ctx_binds v U G).
Proof. intros. inversion H; subst; auto. Qed.

(* record types *)
Lemma record_dec_open : forall D k x, record_dec D -> record_dec (open_rec_dec k x D).
Proof. intros. inversion H; subst; simpl; constructor. Qed.

Lemma label_open_dec : forall D k x, label_of (open_rec_dec k x D) = label_of D.
Proof. destruct D; reflexivity. Qed.

Lemma record_typ_open : forall T ls k x, record_typ T ls -> record_typ (open_rec k x T) ls.
Proof.
  induction 1; simpl.
  - apply rt_one. apply record_dec_open; auto. rewrite label_open_dec; auto.
  - apply rt_cons; auto. apply record_dec_open; auto. rewrite label_open_dec; auto.
Qed.

Lemma record_type_open : forall T k x, record_type T -> record_type (open_rec k x T).
Proof. unfold record_type. intros. destruct H. eexists. apply record_typ_open; eauto. Qed.

(* components of a record type *)
Inductive rcomp : typ -> typ -> Prop :=
| rc_refl : forall T, rcomp T T
| rc_l : forall T1 T2 U, rcomp T1 U -> rcomp (typ_and T1 T2) U
| rc_r : forall T1 T2 U, rcomp T2 U -> rcomp (typ_and T1 T2) U.

Lemma rcomp_rcd : forall D U, rcomp (typ_rcd D) U -> U = typ_rcd D.
Proof. intros. inversion H; auto. Qed.

Lemma rcomp_and : forall T1 T2 U, rcomp (typ_and T1 T2) U -> U = typ_and T1 T2 \/ rcomp T1 U \/ rcomp T2 U.
Proof. intros. inversion H; subst; auto. Qed.

Lemma rcomp_trans : forall T U V, rcomp T U -> rcomp U V -> rcomp T V.
Proof. induction 1; intros; eauto using rcomp. Qed.

Lemma record_typ_comp_dec : forall T ls D, record_typ T ls -> rcomp T (typ_rcd D) ->
  record_dec D /\ label_of D \in ls.
Proof.
  induction 1; intros Hc.
  - apply rcomp_rcd in Hc. inversion Hc; subst. split; auto. apply in_singleton_self.
  - apply rcomp_and in Hc. destruct Hc as [Hc | [Hc | Hc]]; [discriminate | | ].
    + destruct (IHrecord_typ Hc). split; auto. rewrite in_union. auto.
    + apply rcomp_rcd in Hc. inversion Hc; subst. split; auto. rewrite in_union. right. apply in_singleton_self.
Qed.

Lemma record_typ_comp_uniq : forall T ls D1 D2, record_typ T ls -> rcomp T (typ_rcd D1) -> rcomp T (typ_rcd D2) ->
  label_of D1 = label_of D2 -> D1 = D2.
Proof.
  induction 1; intros Ha Hb Hl.
  - apply rcomp_rcd in Ha. apply rcomp_rcd in Hb. inversion Ha; inversion Hb; subst; auto.
  - rename H2 into Hnl. apply rcomp_and in Ha. apply rcomp_and in Hb.
    destruct Ha as [Ha | [Ha | Ha]]; [discriminate | | ];
    destruct Hb as [Hb | [Hb | Hb]]; try discriminate.
    + auto.
    + apply rcomp_rcd in Hb. inversion Hb; subst. exfalso. apply Hnl. rewrite <- Hl. eapply record_typ_comp_dec; eauto.
    + apply rcomp_rcd in Ha. inversion Ha; subst. exfalso. apply Hnl. rewrite Hl. eapply record_typ_comp_dec; eauto.
    + apply rcomp_rcd in Ha. apply rcomp_rcd in Hb. inversion Ha; inversion Hb; subst; auto.
Qed.

Lemma record_typ_comp_shape : forall T ls U, record_typ T ls -> rcomp T U ->
  (exists D, U = typ_rcd D) \/ (exists ls', record_typ U ls').
Proof.
  induction 1; intros Hc.
  - apply rcomp_rcd in Hc. subst. eauto.
  - apply rcomp_and in Hc. destruct Hc as [Hc | [Hc | Hc]].
    + subst. right. eexists. apply rt_cons; eauto.
    + apply IHrecord_typ; auto.
    + apply rcomp_rcd in Hc. subst. eauto.
Qed.

Section Prec.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Inductive prec (G: ctx) (x: var) : typ -> Prop :=
| pr_binds : forall T, ctx_binds x T G -> prec G x T
| pr_and1 : forall T U, prec G x (typ_and T U) -> prec G x T
| pr_and2 : forall T U, prec G x (typ_and T U) -> prec G x U
| pr_bnd : forall T, prec G x (typ_bnd T) -> prec G x (open_rec 0 x T).

Definition objref U Tb := typ_and (typ_bnd U) (typ_mut_marker Tb).

Lemma inert_binds : forall G x T, inert G -> ctx_binds x T G ->
  exists U Tb, T = objref U Tb /\ record_type U /\ typ_indep_b 0 U /\ x \notin fv T.
Proof.
  induction 1; intros Hb.
  - inversion Hb.
  - apply ctx_binds_push_inv in Hb. destruct Hb as [[? ?] | [? ?]]; subst; auto.
    inversion H1; subst.
    + match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end.
    + match goal with H: refcap_inert_type _ _ |- _ =>
        unfold refcap_inert_type in H; rewrite mm_refcaps in H; auto; inversion H; subst end;
      do 2 eexists; splits; eauto; reflexivity.
Qed.

Lemma inert_binds_loc : forall G x U Tb G2, inert G -> ctx_binds_k_after x v_loc (objref U Tb) G G2 -> Tb = typ_bot.
Proof.
  induction 1; intros Hb; inversion Hb; subst; auto.
  inversion H1; subst;
  try (match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end);
  match goal with H: refcap_inert_type _ _ |- _ =>
      unfold refcap_inert_type in H; rewrite mm_refcaps in H; auto; inversion H; subst end;
    unfold objref in *; congruence.
Qed.

Lemma ctx_binds_k_after_binds : forall x vk T G G2, ctx_binds_k_after x vk T G G2 -> ctx_binds x T G.
Proof. induction 1; constructor; auto. Qed.

Lemma prec_char : forall G x T, inert G -> prec G x T ->
  exists U Tb, ctx_binds x (objref U Tb) G /\ record_type U /\ typ_indep_b 0 U /\
    (T = objref U Tb \/ T = typ_bnd U \/ T = typ_mut_marker Tb \/ rcomp (open_rec 0 x U) T).
Proof.
  intros G x T Hi. induction 1.
  - destruct (inert_binds Hi H) as [U0 [Tb0 [? [? [? ?]]]]]. subst. exists U0 Tb0. splits; auto.
  - destruct IHprec as [U0 [Tb0 [? [? [? Hd]]]]]. exists U0 Tb0. splits; auto.
    destruct Hd as [Hd | [Hd | [Hd | Hd]]]; try discriminate.
    + unfold objref in Hd. inversion Hd; subst. auto.
    + right. right. right. eapply rcomp_trans; eauto. apply rc_l. apply rc_refl.
  - destruct IHprec as [U0 [Tb0 [? [? [? Hd]]]]]. exists U0 Tb0. splits; auto.
    destruct Hd as [Hd | [Hd | [Hd | Hd]]]; try discriminate.
    + unfold objref in Hd. inversion Hd; subst. auto.
    + right. right. right. eapply rcomp_trans; eauto. apply rc_r. apply rc_refl.
  - destruct IHprec as [U0 [Tb0 [? [? [? Hd]]]]]. exists U0 Tb0. splits; auto.
    destruct Hd as [Hd | [Hd | [Hd | Hd]]]; try discriminate.
    + inversion Hd; subst. right. right. right. apply rc_refl.
    + exfalso. destruct H1 as [ls Hr]. apply record_typ_open with (k := 0) (x := x) in Hr.
      destruct (record_typ_comp_shape Hr Hd) as [[D ?] | [ls' Hr']]; try discriminate.
      inversion Hr'.
Qed.

Lemma prec_dec_char : forall G x D, inert G -> prec G x (typ_rcd D) ->
  exists U Tb, ctx_binds x (objref U Tb) G /\ record_type U /\ typ_indep_b 0 U /\
    ((D = dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot Tb) \/
     (rcomp (open_rec 0 x U) (typ_rcd D) /\ record_dec D)).
Proof.
  intros. destruct (prec_char H H0) as [U [Tb [? [? [? Hd]]]]]. exists U Tb. splits; auto.
  destruct Hd as [Hd | [Hd | [Hd | Hd]]]; try discriminate.
  - inversion Hd; auto.
  - right. split; auto. destruct H2 as [ls Hr]. apply record_typ_open with (k := 0) (x := x) in Hr.
    eapply record_typ_comp_dec; eauto.
Qed.

Lemma prec_dec_uniq : forall G x D1 D2, inert G -> prec G x (typ_rcd D1) -> prec G x (typ_rcd D2) ->
  label_of D1 = label_of D2 -> D1 = D2.
Proof.
  intros. destruct (prec_dec_char H H0) as [U1 [Tb1 [Hb1 [Hr1 [_ H1']]]]].
  destruct (prec_dec_char H H1) as [U2 [Tb2 [Hb2 [_ [_ H2']]]]].
  pose proof (ctx_binds_func Hb1 Hb2) as Heq. unfold objref in Heq. inversion Heq; subst.
  destruct H1' as [? | [? ?]]; destruct H2' as [? | [? ?]]; subst; auto.
  - exfalso. match goal with Hr: record_dec _ |- _ => inversion Hr; subst; simpl in *; discriminate end.
  - exfalso. match goal with Hr: record_dec _ |- _ => inversion Hr; subst; simpl in *; discriminate end.
  - destruct Hr1 as [ls Hr]. apply record_typ_open with (k := 0) (x := x) in Hr.
    eapply record_typ_comp_uniq; eauto.
Qed.

Lemma prec_typ_shape : forall G x L S U, inert G -> prec G x (typ_rcd (dec_typ L S U)) ->
  S = U \/ S = typ_bot.
Proof.
  intros. destruct (prec_dec_char H H0) as [? [? [_ [_ [_ [Hd | [_ Hd]]]]]]].
  - inversion Hd; auto.
  - inversion Hd; auto.
Qed.

Lemma prec_fld_shape : forall G x a S U, inert G -> prec G x (typ_rcd (dec_fld a S U)) -> S = U.
Proof.
  intros. destruct (prec_dec_char H H0) as [? [? [_ [_ [_ [Hd | [_ Hd]]]]]]].
  - inversion Hd.
  - inversion Hd; auto.
Qed.

Lemma prec_mut : forall G x U Tb, ctx_binds x (objref U Tb) G -> prec G x (typ_mut_marker Tb).
Proof. intros. eapply pr_and2. apply pr_binds. eauto. Qed.

Lemma prec_rcomp : forall G x U Tb T, ctx_binds x (objref U Tb) G -> rcomp (open_rec 0 x U) T -> prec G x T.
Proof.
  intros. assert (prec G x (open_rec 0 x U)).
  { apply pr_bnd. eapply pr_and1. apply pr_binds. eauto. }
  clear H. induction H0; auto.
  - apply IHrcomp. eapply pr_and1; eauto.
  - apply IHrcomp. eapply pr_and2; eauto.
Qed.

Lemma prec_typing : forall G e x T, inert G -> prec G x T -> G ⁏ e ⊢ x ∶ T.
Proof.
  intros. induction H0.
  - apply ty_var_var; auto.
  - eapply ty_var_sub; eauto. apply subtyp_and11.
  - eapply ty_var_sub; eauto. apply subtyp_and12.
  - apply ty_rec_elim; auto.
    destruct (prec_char H H0) as [U [Tb [? [? [? Hd]]]]].
    destruct Hd as [Hd | [Hd | [Hd | Hd]]]; try discriminate.
    + inversion Hd; subst; auto.
    + exfalso. destruct H2 as [ls Hr]. apply record_typ_open with (k := 0) (x := x) in Hr.
      destruct (record_typ_comp_shape Hr Hd) as [[D ?] | [ls' Hr']]; try discriminate. inversion Hr'.
Qed.

End Prec.
(* ---------------- part E ---------------- *)

(* ------------------------------------------------------------------ *)
(* sizes and opening *)

Fixpoint typ_size (T: typ) : nat :=
  match T with
  | typ_rcd D => S (dec_size D)
  | typ_and T1 T2 | typ_or T1 T2 | typ_fun T1 T2 => S (typ_size T1 + typ_size T2)
  | typ_bnd T => S (typ_size T)
  | _ => 1
  end
with dec_size (D: dec) : nat :=
  match D with
  | dec_typ _ T U | dec_fld _ T U => S (typ_size T + typ_size U)
  | dec_met _ T1 T2 T3 => S (typ_size T1 + typ_size T2 + typ_size T3)
  end.

Lemma size_open_all : forall x,
  (forall T k, typ_size (open_rec k x T) = typ_size T) /\
  (forall D k, dec_size (open_rec_dec k x D) = dec_size D).
Proof.
  intros x. apply typ_dec_mutind; intros; simpl; auto;
    repeat match goal with H: forall _, _ = _ |- _ => rewrite H end; auto.
Qed.

Lemma size_open : forall T k x, typ_size (open_rec k x T) = typ_size T.
Proof. intros. apply size_open_all. Qed.

Lemma size_pos : forall T, 1 <= typ_size T.
Proof. destruct T; simpl; lia. Qed.

Lemma open_avar_comm : forall i j x y (a: avar), i <> j ->
  open_rec i x (open_rec j y a) = open_rec j y (open_rec i x a).
Proof. intros. destruct a; simpl; auto. repeat (case_if; simpl); auto; congruence. Qed.

Lemma open_comm_all : forall x y,
  (forall (T: typ) i j, i <> j -> open_rec i x (open_rec j y T) = open_rec j y (open_rec i x T)) /\
  (forall D i j, i <> j -> open_rec_dec i x (open_rec_dec j y D) = open_rec_dec j y (open_rec_dec i x D)).
Proof.
  intros x y. apply typ_dec_mutind; intros; simpl; auto; f_equal;
    try apply open_avar_comm; auto;
    match goal with H: forall _ _, _ -> _ = _ |- _ => apply H end; lia.
Qed.

Lemma open_comm : forall (T: typ) i j x y, i <> j -> open_rec i x (open_rec j y T) = open_rec j y (open_rec i x T).
Proof. intros. apply open_comm_all; auto. Qed.

Lemma indep_open_all : forall x,
  (forall T m k, m <> k -> typ_indep (avar_b m) T -> typ_indep (avar_b m) (open_rec k x T)) /\
  (forall D m k, m <> k -> typ_indep (avar_b m) (typ_rcd D) -> typ_indep (avar_b m) (typ_rcd (open_rec_dec k x D))).
Proof.
  intros x. apply typ_dec_mutind; intros; simpl;
  try (match goal with IH: forall m k, m <> k -> typ_indep _ (typ_rcd ?D) -> _ |- typ_indep _ (typ_rcd (open_rec_dec _ _ ?D)) =>
         apply IH; auto end);
  match goal with H: typ_indep _ _ |- _ => inversion H; subst; clear H end;
  try (match goal with H: typ_nulary _ |- _ => inversion H; subst; constructor; constructor end);
  try solve [ apply typ_indep_sel; destruct a; destruct a0; simpl in *; repeat case_if; auto; intro Hc; inversion Hc; subst; congruence
            | apply typ_indep_sel_normal; destruct a0; simpl in *; repeat case_if; auto; intro Hc; inversion Hc; subst; congruence ];
  first [apply typ_indep_and | apply typ_indep_or | apply typ_indep_bnd_b | apply typ_indep_fun_b
        | apply typ_indep_typ_b | apply typ_indep_fld | apply typ_indep_met_b];
  match goal with
  | IH: forall m k, m <> k -> typ_indep _ ?A -> _ |- typ_indep _ (open_rec _ _ ?A) => apply IH; [lia | assumption]
  | IH: forall m k, m <> k -> typ_indep _ ?A -> _ |- typ_indep _ (open_rec_typ _ _ ?A) => apply IH; [lia | assumption]
  end.
Qed.

Lemma indep_open : forall T m k x, m <> k -> typ_indep (avar_b m) T -> typ_indep (avar_b m) (open_rec k x T).
Proof. intros. apply indep_open_all; auto. Qed.

Lemma size_open2 : forall T k1 k2 x y, typ_size (open_rec k1 x (open_rec k2 y T)) = typ_size T.
Proof. intros. rewrite !size_open. auto. Qed.

Ltac sz := simpl in *; repeat rewrite size_open in *; lia.

Lemma tyq_typ_refl_n : forall e n T, typ_size T <= n -> e ⊢ T ≈ T.
Proof.
  intros e n. induction n; intros T Hs.
  - pose proof (size_pos T). lia.
  - destruct T; simpl in Hs.
    + apply tyq_typ_nulary; constructor.
    + apply tyq_typ_nulary; constructor.
    + destruct d; simpl in Hs.
      * apply tyq_typ_typ; intros; apply IHn; sz.
      * apply tyq_typ_fld; apply IHn; sz.
      * apply tyq_typ_met; intros; apply IHn; sz.
    + apply tyq_typ_andor; [constructor | apply IHn; lia | apply IHn; lia].
    + apply tyq_typ_andor; [constructor | apply IHn; lia | apply IHn; lia].
    + apply tyq_typ_sel.
    + apply tyq_typ_bnd; intros; apply IHn; sz.
    + apply tyq_typ_fun; intros; apply IHn; sz.
    + apply tyq_typ_nulary; constructor.
Qed.

Lemma tyq_typ_refl : forall e T, e ⊢ T ≈ T.
Proof. intros. eapply tyq_typ_refl_n; eauto. Qed.

Lemma tyq_typ_sym : forall e T U, e ⊢ T ≈ U -> e ⊢ U ≈ T.
Proof.
  induction 1.
  - apply tyq_typ_nulary; auto.
  - apply tyq_typ_andor; auto.
  - apply tyq_typ_fun; auto.
  - apply tyq_typ_fld; auto.
  - apply tyq_typ_typ; auto.
  - apply tyq_typ_sel_normal. apply tyq_var_sym; auto.
  - apply tyq_typ_sel.
  - apply tyq_typ_bnd; auto.
  - apply tyq_typ_met; auto.
Qed.

Ltac tyqinv H := inversion H; subst;
  try (match goal with Ha: typ_andor _ |- _ => destruct Ha; discriminate end);
  try (match goal with Hn: typ_nulary _ |- _ => inversion Hn end).

Lemma tyq_inv_and : forall e A B V, e ⊢ typ_and A B ≈ V ->
  exists A' B', V = typ_and A' B' /\ e ⊢ A ≈ A' /\ e ⊢ B ≈ B'.
Proof.
  intros. inversion H; subst.
  - inversion H0.
  - match goal with Ha: typ_andor _ |- _ => destruct Ha end;
    match goal with Heq: _ = typ_and _ _ |- _ => inversion Heq; subst end; eauto.
Qed.

Lemma tyq_inv_or : forall e A B V, e ⊢ typ_or A B ≈ V ->
  exists A' B', V = typ_or A' B' /\ e ⊢ A ≈ A' /\ e ⊢ B ≈ B'.
Proof.
  intros. inversion H; subst.
  - inversion H0.
  - match goal with Ha: typ_andor _ |- _ => destruct Ha end;
    match goal with Heq: _ = typ_or _ _ |- _ => inversion Heq; subst end; eauto.
Qed.

Lemma tyq_typ_trans : forall e T U, e ⊢ T ≈ U -> forall V, e ⊢ U ≈ V -> e ⊢ T ≈ V.
Proof.
  induction 1; intros V HV.
  - auto.
  - destruct H.
    + destruct (tyq_inv_and HV) as [A [B [? [? ?]]]]; subst. apply tyq_typ_andor; auto; constructor.
    + destruct (tyq_inv_or HV) as [A [B [? [? ?]]]]; subst. apply tyq_typ_andor; auto; constructor.
  - tyqinv HV. apply tyq_typ_fun; eauto.
  - tyqinv HV. apply tyq_typ_fld; eauto.
  - tyqinv HV. apply tyq_typ_typ; eauto.
  - tyqinv HV.
    + apply tyq_typ_sel_normal. eapply tyq_var_trans; eauto.
    + apply tyq_typ_sel_normal. auto.
  - auto.
  - tyqinv HV. apply tyq_typ_bnd; eauto.
  - tyqinv HV. apply tyq_typ_met; eauto.
Qed.

Lemma tyq_open_n : forall e n T, typ_size T <= n -> forall m z z',
  typ_indep (avar_b m) T -> e ⊢ z ≈ z' -> e ⊢ open_rec m z T ≈ open_rec m z' T.
Proof.
  intros e n. induction n; intros T Hs m z z' Hi Hz.
  - pose proof (size_pos T). lia.
  - destruct T; simpl in Hs; simpl.
    + apply tyq_typ_refl.
    + apply tyq_typ_refl.
    + destruct d; simpl in Hs; simpl; inversion Hi; subst;
        try (match goal with H: typ_nulary _ |- _ => inversion H end).
      * apply tyq_typ_typ; intros x;
        rewrite (@open_comm _ 0 (S m) _ _) by lia; rewrite (@open_comm _ 0 (S m) _ _) by lia;
        apply IHn; try sz; try apply indep_open; auto.
      * apply tyq_typ_fld; apply IHn; auto; lia.
      * apply tyq_typ_met.
        -- intros x. rewrite (@open_comm _ 0 (S m) _ _) by lia; rewrite (@open_comm _ 0 (S m) _ _) by lia.
           apply IHn; try sz; try apply indep_open; auto.
        -- apply IHn; auto; lia.
        -- intros x y.
           rewrite (@open_comm _ 1 (S (S m)) _ _) by lia; rewrite (@open_comm _ 1 (S (S m)) _ _) by lia.
           rewrite (@open_comm _ 0 (S (S m)) _ _) by lia; rewrite (@open_comm _ 0 (S (S m)) _ _) by lia.
           apply IHn; try (rewrite !size_open; lia); repeat apply indep_open; auto.
    + inversion Hi; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
      apply tyq_typ_andor; try constructor; apply IHn; auto; lia.
    + inversion Hi; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
      apply tyq_typ_andor; try constructor; apply IHn; auto; lia.
    + inversion Hi; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
      * destruct a; destruct a0; simpl; repeat case_if; try congruence; apply tyq_typ_sel.
      * destruct a0; simpl; repeat case_if; try congruence;
        (destruct a; simpl; repeat case_if; [apply tyq_typ_sel_normal; auto | apply tyq_typ_sel | apply tyq_typ_sel]).
    + inversion Hi; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
      apply tyq_typ_bnd; intros x.
      rewrite (@open_comm _ 0 (S m) _ _) by lia; rewrite (@open_comm _ 0 (S m) _ _) by lia.
      apply IHn; try sz; try apply indep_open; auto.
    + inversion Hi; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
      apply tyq_typ_fun.
      * apply IHn; auto; lia.
      * intros x. rewrite (@open_comm _ 0 (S m) _ _) by lia; rewrite (@open_comm _ 0 (S m) _ _) by lia.
        apply IHn; try sz; try apply indep_open; auto.
    + apply tyq_typ_refl.
Qed.

Lemma tyq_open : forall e T m z z', typ_indep (avar_b m) T -> e ⊢ z ≈ z' -> e ⊢ open_rec m z T ≈ open_rec m z' T.
Proof. intros. eapply tyq_open_n; eauto. Qed.
(* ---------------- part F ---------------- *)

Section Corr.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma ctx_k_after_dom : forall x vk T G1 G2, ctx_binds_k_after x vk T G1 G2 ->
  forall y, y \in ctx_dom G2 -> y \in ctx_dom G1.
Proof. induction 1; intros; simpl; rewrite in_union; auto. Qed.

Lemma ctx_k_after_lift : forall x vk T G1 G2, ctx_binds_k_after x vk T G1 G2 -> inert G1 ->
  forall y U, ctx_binds y U G2 -> ctx_binds y U G1.
Proof.
  induction 1; intros Hi y U Hb; inversion Hi; subst.
  - apply ctx_binds_n; auto. intro; subst. match goal with H: v §# G |- _ => apply H end.
    eapply ctx_binds_dom; eauto.
  - apply ctx_binds_n; [ | apply IHctx_binds_k_after; auto].
    intro; subst. match goal with H: v2 §# G1 |- _ => apply H end.
    eapply ctx_k_after_dom; eauto. eapply ctx_binds_dom; eauto.
Qed.

Lemma ctx_k_after_lift2 : forall x vk T G1 G2, ctx_binds_k_after x vk T G1 G2 -> inert G1 ->
  forall y vk' U G3, ctx_binds_k_after y vk' U G2 G3 -> ctx_binds_k_after y vk' U G1 G3.
Proof.
  induction 1; intros Hi y vk' U G3 Hb; inversion Hi; subst.
  - apply ctx_binds_k_n; auto. intro; subst. match goal with H: v §# G |- _ => apply H end.
    eapply ctx_binds_dom. eapply ctx_binds_k_after_binds; eauto.
  - apply ctx_binds_k_n; [ | apply IHctx_binds_k_after; auto].
    intro; subst. match goal with H: v2 §# G1 |- _ => apply H end.
    eapply ctx_k_after_dom; eauto. eapply ctx_binds_dom. eapply ctx_binds_k_after_binds; eauto.
Qed.

Lemma renv_corr_binds : forall G e w y, inert G -> renv_corr G e -> binds w y e ->
  exists U Tb, ctx_binds w (objref U Tb) G /\ ctx_binds y (objref U typ_bot) G /\
    ctx_k G w v_ref /\ ctx_k G y v_loc.
Proof.
  intros G e w y Hi. induction 1; intros Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb. destruct Hb as [[? ?] | [? Hb]]; subst; auto.
    match goal with Hc: typ_corr _ _ |- _ => inversion Hc; subst end.
    + rewrite mm_corr in *; auto.
      match goal with Hc: exists Tbnd, _ |- _ => destruct Hc as [Tbnd [? ?]]; subst end.
      exists T Tbnd. splits.
      * eapply ctx_binds_k_after_binds; eauto.
      * eapply ctx_k_after_lift; eauto. eapply ctx_binds_k_after_binds; eauto.
      * repeat eexists; eauto.
      * repeat eexists. eapply ctx_k_after_lift2; eauto.
    + rewrite mm_fun in *; auto. discriminate.
Qed.


Definition same_obj G z z' := exists U Tb Tb', ctx_binds z (objref U Tb) G /\ ctx_binds z' (objref U Tb') G.

Lemma tyq_var_corr : forall G e z z', inert G -> renv_corr G e -> e ⊢ z ≈ z' -> z = z' \/ same_obj G z z'.
Proof.
  intros G e z z' Hi Hr. induction 1;
    repeat match goal with IH: renv_corr _ _ -> _ |- _ => specialize (IH Hr) end; auto.
  - right. destruct (renv_corr_binds Hi Hr H) as [U [Tb [? [? _]]]]. unfold same_obj. eauto.
  - destruct IHtyq_var as [? | [U [Tb [Tb' [? ?]]]]]; subst; auto. right. unfold same_obj. eauto.
  - destruct IHtyq_var as [? | [U [Tb [Tb' [Hb1 Hb2]]]]]; subst; auto.
    destruct IHtyq_var0 as [? | [U2 [Tb2 [Tb2' [Hc1 Hc2]]]]]; subst; auto.
    + right. unfold same_obj. eauto.
    + right. pose proof (ctx_binds_func Hb2 Hc1) as Heq. unfold objref in Heq. inversion Heq; subst.
      unfold same_obj. eauto.
Qed.

Lemma rcomp_tyq : forall e R R' T, e ⊢ R ≈ R' -> rcomp R T -> exists T', rcomp R' T' /\ e ⊢ T ≈ T'.
Proof.
  intros e R R' T Hq Hc. revert R' Hq. induction Hc; intros R' Hq.
  - eexists; split; eauto. apply rc_refl.
  - destruct (tyq_inv_and Hq) as [A [B [? [? ?]]]]; subst.
    destruct (IHHc _ H0) as [T' [? ?]]. exists T'. split; auto. apply rc_l; auto.
  - destruct (tyq_inv_and Hq) as [A [B [? [? ?]]]]; subst.
    destruct (IHHc _ H1) as [T' [? ?]]. exists T'. split; auto. apply rc_r; auto.
Qed.

Lemma tyq_rcd_label : forall e D T', e ⊢ typ_rcd D ≈ T' -> exists D', T' = typ_rcd D' /\ label_of D' = label_of D.
Proof. intros. tyqinv H; eexists; split; eauto. Qed.

Lemma prec_corr : forall G e z z' D, inert G -> renv_corr G e -> e ⊢ z ≈ z' -> prec G z (typ_rcd D) ->
  record_dec D -> exists D', prec G z' (typ_rcd D') /\ e ⊢ typ_rcd D ≈ typ_rcd D' /\ label_of D' = label_of D.
Proof.
  intros. destruct (tyq_var_corr H H0 H1) as [? | [U [Tb [Tb' [Hb Hb']]]]].
  - subst. exists D. splits; auto. apply tyq_typ_refl.
  - destruct (prec_dec_char Hmm H H2) as [U0 [Tb0 [Hb0 [Hr [Hind Hd]]]]].
    pose proof (ctx_binds_func Hb Hb0). unfold objref in H4. inversion H4; subst.
    destruct Hd as [Hd | [Hd _]].
    + subst. inversion H3.
    + assert (e ⊢ open_rec 0 z U0 ≈ open_rec 0 z' U0) by (apply tyq_open; auto).
      destruct (rcomp_tyq H5 Hd) as [T' [Hc' Hq]].
      destruct (tyq_rcd_label Hq) as [D' [? ?]]; subst.
      exists D'. splits; auto. eapply prec_rcomp; eauto.
Qed.

End Corr.
(* ---------------- part G ---------------- *)

Section Tight.
Context {typing_mode: Mode}.

Definition met_sub' G e TC1 TZ1 TR1 TC2 TZ2 TR2 :=
  exists L, G ⁏ e ⊢ TZ2 <: TZ1 /\
   (forall x, x \notin L -> ctx_push G x v_par TZ2 ⁏ e ⊢ open_rec 0 x TC2 <: open_rec 0 x TC1) /\
   (forall x, x \notin L -> forall y, y <> x -> y \notin L ->
      ctx_met G x TZ2 y TC2 ⁏ e ⊢ open_rec 0 x (open_rec 1 y TR1) <: open_rec 0 x (open_rec 1 y TR2)).

Definition met_sub G e TC1 TZ1 TR1 TC2 TZ2 TR2 := met_sub' G e TC1 TZ1 TR1 TC2 TZ2 TR2 /\
   (mode_sef' typing_mode = mode_sef_guarantee -> typ_indep_b 0 TC2 -> typ_indep_b 0 TC1).

Definition M := typ_label_refcap typ_refcap_mutability.

Inductive tsub (G: ctx) (e: env var) : typ -> typ -> Prop :=
| ts_top : forall T, tsub G e T typ_top
| ts_bot : forall T, tsub G e typ_bot T
| ts_refl : forall T, tsub G e T T
| ts_trans : forall S T U, tsub G e S T -> tsub G e T U -> tsub G e S U
| ts_and11 : forall T U, tsub G e (typ_and T U) T
| ts_and12 : forall T U, tsub G e (typ_and T U) U
| ts_and2 : forall S T U, tsub G e S T -> tsub G e S U -> tsub G e S (typ_and T U)
| ts_or11 : forall T U, tsub G e T (typ_or T U)
| ts_or12 : forall T U, tsub G e U (typ_or T U)
| ts_or2 : forall S T U, tsub G e S T -> tsub G e U T -> tsub G e (typ_or S U) T
| ts_fld : forall a T1 T2 U1 U2, tsub G e T1 T2 -> tsub G e U1 U2 ->
    tsub G e (typ_rcd (dec_fld a T2 U1)) (typ_rcd (dec_fld a T1 U2))
| ts_typ : forall A S1 T1 S2 T2, (forall x, tsub G e (open_rec 0 x S2) (open_rec 0 x S1)) ->
    (forall x, tsub G e (open_rec 0 x T1) (open_rec 0 x T2)) ->
    tsub G e (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
| ts_sel2 : forall x A y S T, prec G x (typ_rcd (dec_typ A S T)) ->
    tsub G e (open_rec 0 y S) (typ_sel (avar_f x) A (avar_f y))
| ts_sel1 : forall x A y S T, prec G x (typ_rcd (dec_typ A S T)) ->
    tsub G e (typ_sel (avar_f x) A (avar_f y)) (open_rec 0 y T)
| ts_met : forall m TC1 TZ1 TR1 TC2 TZ2 TR2, met_sub G e TC1 TZ1 TR1 TC2 TZ2 TR2 ->
    tsub G e (typ_rcd (dec_met m TC1 TZ1 TR1)) (typ_rcd (dec_met m TC2 TZ2 TR2))
| ts_tyq : forall T1 T2, e ⊢ T1 ≈ T2 -> tsub G e T1 T2
| ts_typ_and : forall A S1 T1 S2 T2,
    tsub G e (typ_and (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2)))
             (typ_rcd (dec_typ A (typ_or S1 S2) (typ_and T1 T2)))
| ts_dist : forall T1 T2 T3,
    tsub G e (typ_and T1 (typ_or T2 T3)) (typ_or (typ_and T1 T2) (typ_and T1 T3))
| ts_nocap_bnd : forall T, tsub G e typ_nocap (typ_bnd T)
| ts_nocap_typ : forall A T1 T2, tsub G e typ_nocap (typ_rcd (dec_typ (typ_label_normal A) T1 T2))
| ts_nocap_fld : forall a T1 T2, tsub G e typ_nocap (typ_rcd (dec_fld a T1 T2))
| ts_nocap_met : forall a TC TZ TR, tsub G e typ_nocap (typ_rcd (dec_met a TC TZ TR))
| ts_boundless : forall T1 T2, mode_top_nm' typing_mode = mode_top_nm_subtype ->
    tsub G e typ_top (typ_or typ_nocap (typ_rcd (dec_typ M T1 T2)))
| ts_compl : mode_top_nm' typing_mode = mode_top_nm_complement ->
    tsub G e typ_top (typ_or typ_nocap (typ_mut_marker typ_bot))
| ts_compl_bot : mode_top_nm' typing_mode = mode_top_nm_complement ->
    tsub G e (typ_and typ_nocap (typ_mut_marker typ_bot)) typ_bot
| ts_mut_top : mode_mut_top' typing_mode = mode_mut_top_subtype ->
    tsub G e typ_top (typ_mut_marker typ_top).

Inductive view := vN | vC.

Definition mutable G e x := exists Tb, prec G x (typ_mut_marker Tb) /\ forall y, tsub G e (open_rec 0 y Tb) typ_bot.

Definition has_view G e x v := match v with
  | vC => True
  | vN => match mode_top_nm' typing_mode with
          | mode_top_nm_none => False
          | mode_top_nm_subtype => True
          | mode_top_nm_complement => ~ mutable G e x
          end
  end.

Definition mreal G e x S T := exists Tb, prec G x (typ_mut_marker Tb) /\
  (forall y, tsub G e (open_rec 0 y S) typ_bot) /\ (forall y, tsub G e (open_rec 0 y Tb) (open_rec 0 y T)).

Definition msat G e x v S T := match v with
  | vN => mreal G e x S T
  | vC => match mode_top_nm' typing_mode with
          | mode_top_nm_none => mreal G e x S T
          | mode_top_nm_subtype => True
          | mode_top_nm_complement => forall y, tsub G e (open_rec 0 y S) typ_bot
          end
  end.

Inductive inv (G: ctx) (e: env var) (x: var) : view -> typ -> Prop :=
| iv_top : forall v, inv G e x v typ_top
| iv_and : forall v A B, inv G e x v A -> inv G e x v B -> inv G e x v (typ_and A B)
| iv_or1 : forall v A B, inv G e x v A -> inv G e x v (typ_or A B)
| iv_or2 : forall v A B, inv G e x v B -> inv G e x v (typ_or A B)
| iv_sel : forall v z L y S U, prec G z (typ_rcd (dec_typ L S U)) -> inv G e x v (open_rec 0 y S) ->
    inv G e x v (typ_sel (avar_f z) L (avar_f y))
| iv_nocap : inv G e x vN typ_nocap
| iv_N_typ : forall A S T, inv G e x vN (typ_rcd (dec_typ (typ_label_normal A) S T))
| iv_N_fld : forall a S T, inv G e x vN (typ_rcd (dec_fld a S T))
| iv_N_met : forall m TC TZ TR, inv G e x vN (typ_rcd (dec_met m TC TZ TR))
| iv_N_bnd : forall T, inv G e x vN (typ_bnd T)
| iv_C_typ : forall A S T L U, prec G x (typ_rcd (dec_typ (typ_label_normal A) L U)) ->
    (forall y, tsub G e (open_rec 0 y S) (open_rec 0 y L)) ->
    (forall y, tsub G e (open_rec 0 y U) (open_rec 0 y T)) ->
    inv G e x vC (typ_rcd (dec_typ (typ_label_normal A) S T))
| iv_C_fld : forall a S T U1 U2, prec G x (typ_rcd (dec_fld a U1 U2)) ->
    tsub G e S U1 -> tsub G e U2 T -> inv G e x vC (typ_rcd (dec_fld a S T))
| iv_C_met : forall m TC TZ TR TC' TZ' TR', prec G x (typ_rcd (dec_met m TC' TZ' TR')) ->
    met_sub' G e TC' TZ' TR' TC TZ TR ->
    G ⁏ e ⊢ typ_rcd (dec_met m TC' TZ' TR') <: typ_rcd (dec_met m TC TZ TR) ->
    inv G e x vC (typ_rcd (dec_met m TC TZ TR))
| iv_M : forall v S T, msat G e x v S T -> inv G e x v (typ_rcd (dec_typ M S T))
| iv_C_bnd : forall T T0, (forall y, e ⊢ open_rec 0 y T0 ≈ open_rec 0 y T) -> typ_indep_b 0 T0 ->
    (mode_has_incap' typing_mode = true -> G ⁏ e ⊢ open_rec 0 x T0 ∶icp open_rec 0 x T0) ->
    (forall v, has_view G e x v -> inv G e x v (open_rec 0 x T)) ->
    inv G e x vC (typ_bnd T).



Lemma indep_open_inv_all : forall x,
  (forall T m k, m <> k -> typ_indep (avar_b m) (open_rec k x T) -> typ_indep (avar_b m) T) /\
  (forall D m k, m <> k -> typ_indep (avar_b m) (typ_rcd (open_rec_dec k x D)) -> typ_indep (avar_b m) (typ_rcd D)).
Proof.
  intros x. apply typ_dec_mutind; intros; simpl in *;
  try (match goal with IH: forall m k, m <> k -> typ_indep _ (typ_rcd (open_rec_dec _ _ ?D)) -> _ |- typ_indep _ (typ_rcd ?D) =>
         eapply IH; eauto end);
  try (solve [constructor; constructor]);
  match goal with H: typ_indep _ _ |- _ => inversion H; subst; clear H end;
  try (match goal with H: typ_nulary _ |- _ => inversion H end);
  try solve [ apply typ_indep_sel; destruct a; destruct a0; simpl in *; repeat case_if; auto; intro Hc; inversion Hc; subst; congruence
            | apply typ_indep_sel_normal; destruct a; destruct a0; simpl in *; repeat case_if; auto; intro Hc; inversion Hc; subst; congruence ];
  first [apply typ_indep_and | apply typ_indep_or | apply typ_indep_bnd_b | apply typ_indep_fun_b
        | apply typ_indep_typ_b | apply typ_indep_fld | apply typ_indep_met_b];
  match goal with
  | IH: forall m k, m <> k -> typ_indep _ (open_rec _ _ ?A) -> _ |- typ_indep _ ?A => eapply IH; [ | eassumption]; lia
  | IH: forall m k, m <> k -> typ_indep _ (open_rec _ _ ?A) -> _ |- typ_indep _ ?A => eapply IH; [ | eassumption]; lia
  end.
Qed.

Lemma indep_open_inv : forall T m k x, m <> k -> typ_indep (avar_b m) (open_rec k x T) -> typ_indep (avar_b m) T.
Proof. intros. eapply indep_open_inv_all; eauto. Qed.

Ltac indep_hinv := match goal with H: typ_indep _ _ |- _ => inversion H; subst; clear H end;
  try (match goal with H: typ_nulary _ |- _ => inversion H end).

Lemma tyq_indep : forall e T T', e ⊢ T ≈ T' -> forall n, typ_indep (avar_b n) T -> typ_indep (avar_b n) T'.
Proof.
  induction 1; intros n Hi; auto.
  - destruct H; indep_hinv; first [apply typ_indep_and | apply typ_indep_or]; auto.
  - indep_hinv. apply typ_indep_fun_b; auto.
    destruct (var_fresh \{}) as [x _].
    apply (@indep_open_inv _ _ 0 x); [lia | ]. apply H1. apply indep_open; auto.
  - indep_hinv. apply typ_indep_fld; auto.
  - indep_hinv. apply typ_indep_typ_b; destruct (var_fresh \{}) as [x _];
      apply (@indep_open_inv _ _ 0 x); try lia;
      first [apply H0 | apply H2]; apply indep_open; auto.
  - indep_hinv.
    + apply typ_indep_sel; auto. intro Hc; inversion Hc.
    + apply typ_indep_sel_normal; auto.
  - indep_hinv. apply typ_indep_bnd_b. destruct (var_fresh \{}) as [x _].
    apply (@indep_open_inv _ _ 0 x); [lia | ]. apply H0. apply indep_open; auto.
  - indep_hinv. apply typ_indep_met_b; auto.
    + destruct (var_fresh \{}) as [x _].
      apply (@indep_open_inv _ _ 0 x); [lia | ]. apply H0. apply indep_open; auto.
    + destruct (var_fresh \{}) as [x _].
      apply (@indep_open_inv _ _ 1 x); [lia | ]. apply (@indep_open_inv _ _ 0 x); [lia | ].
      apply H3. apply indep_open; [lia | ]. apply indep_open; auto.
Qed.

Lemma notin_ctx_push : forall y x G vk T, y <> x -> y \notin ctx_dom G -> y \notin ctx_dom (ctx_push G x vk T).
Proof. intros. simpl. intro Hc. rewrite in_union, in_singleton in Hc. destruct Hc; auto. Qed.

Lemma narrow1 : forall G x vk T T' e A B, ctx_push G x vk T ⁏ e ⊢ A <: B -> G ⁏ e ⊢ T' <: T ->
  x \notin ctx_dom G -> ctx_push G x vk T' ⁏ e ⊢ A <: B.
Proof.
  intros. assert (HB (fun x => x) (ctx_push G x vk T) (ctx_push G x vk T') e).
  { unfold HB. intros. rewrite rn_id_typ. apply ctx_binds_push_inv in H2.
    destruct H2 as [[? ?] | [? ?]]; subst.
    - eapply ty_var_sub. apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_e.
      eapply weaken_sub; eauto. eapply ctx_ext_trans; eauto. apply ctx_ext_push; auto. apply env_ext_refl.
    - apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_n; auto. }
  pose proof (morph_sub H H2 (HE_id (@env_ext_refl e))). rewrite !rn_id_typ in H3. auto.
Qed.

Lemma narrow2 : forall G x y TZ TC TZ2 TC2 e A B,
  ctx_push (ctx_push G x v_par TZ) y v_recv TC ⁏ e ⊢ A <: B ->
  G ⁏ e ⊢ TZ2 <: TZ -> ctx_push G x v_par TZ2 ⁏ e ⊢ TC2 <: TC ->
  x \notin ctx_dom G -> y \notin ctx_dom G -> y <> x ->
  ctx_push (ctx_push G x v_par TZ2) y v_recv TC2 ⁏ e ⊢ A <: B.
Proof.
  intros. assert (HB (fun x => x) (ctx_push (ctx_push G x v_par TZ) y v_recv TC)
                     (ctx_push (ctx_push G x v_par TZ2) y v_recv TC2) e).
  { unfold HB. intros. rewrite rn_id_typ. apply ctx_binds_push_inv in H5.
    destruct H5 as [[? ?] | [? H5]]; subst.
    - eapply ty_var_sub. apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_e.
      eapply weaken_sub; eauto. eapply ctx_ext_trans; eauto. apply ctx_ext_push; auto.
      apply notin_ctx_push; auto. apply env_ext_refl.
    - apply ctx_binds_push_inv in H5. destruct H5 as [[? ?] | [? ?]]; subst.
      + eapply ty_var_sub. apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_n; auto. apply ctx_binds_e.
        eapply weaken_sub; eauto; [ | apply env_ext_refl]. eapply ctx_ext_trans; [ | eauto].
        eapply ctx_ext_trans; [apply (@ctx_ext_push G x v_par TZ2 H2) | apply ctx_ext_push; apply notin_ctx_push; auto].
      + apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_n; auto. apply ctx_binds_n; auto. }
  pose proof (morph_sub H H5 (HE_id (@env_ext_refl e))). rewrite !rn_id_typ in H6. auto.
Qed.

Lemma met_sub_gen : forall G e m TC1 TZ1 TR1 TC2 TZ2 TR2, met_sub G e TC1 TZ1 TR1 TC2 TZ2 TR2 ->
  G ⁏ e ⊢ typ_rcd (dec_met m TC1 TZ1 TR1) <: typ_rcd (dec_met m TC2 TZ2 TR2).
Proof.
  intros. destruct H as [[L [? [? ?]]] ?]. apply subtyp_met with (L := L); auto.
Qed.

Lemma met_sub'_trans : forall G e TC1 TZ1 TR1 TC2 TZ2 TR2 TC3 TZ3 TR3,
  met_sub' G e TC1 TZ1 TR1 TC2 TZ2 TR2 -> met_sub' G e TC2 TZ2 TR2 TC3 TZ3 TR3 ->
  met_sub' G e TC1 TZ1 TR1 TC3 TZ3 TR3.
Proof.
  intros. destruct H as [L1 [H1 [H2 H3]]]. destruct H0 as [L2 [H4 [H5 H6]]].
  exists (L1 \u L2 \u ctx_dom G). splits.
  - eapply subtyp_trans; eauto.
  - intros. eapply subtyp_trans. apply H5; fr. apply narrow1 with (T := TZ2); auto; fr.
  - intros. eapply subtyp_trans; [ | apply H6; fr]. apply narrow2 with (TZ := TZ2) (TC := open_rec 0 x TC2); try (apply H5); fr.
Qed.

Lemma met_sub'_tyq : forall G e TC' TZ' TR' TC TZ TR TC2 TZ2 TR2,
  met_sub' G e TC' TZ' TR' TC TZ TR ->
  (forall x, e ⊢ open_rec 0 x TC ≈ open_rec 0 x TC2) -> e ⊢ TZ ≈ TZ2 ->
  (forall x y, e ⊢ open_rec 0 x (open_rec 1 y TR) ≈ open_rec 0 x (open_rec 1 y TR2)) ->
  met_sub' G e TC' TZ' TR' TC2 TZ2 TR2.
Proof.
  intros. destruct H as [L [H3 [H4 H5]]].
  assert (G ⁏ e ⊢ TZ2 <: TZ) by (apply subtyp_tyq; apply tyq_typ_sym; auto).
  exists (L \u ctx_dom G). splits.
  - eapply subtyp_trans; eauto.
  - intros. eapply subtyp_trans; [ apply subtyp_tyq; apply tyq_typ_sym; auto | ].
    apply narrow1 with (T := TZ); auto; fr.
  - intros. eapply subtyp_trans; [ | apply subtyp_tyq; auto ].
    apply narrow2 with (TZ := TZ) (TC := open_rec 0 x TC); try (apply H4); try fr.
    apply subtyp_tyq; apply tyq_typ_sym; auto.
Qed.

(* inversion lemmas for inv *)
Lemma inv_bot : forall G e x v, ~ inv G e x v typ_bot.
Proof. intros. intro H. inversion H. Qed.

Lemma inv_and : forall G e x v A B, inv G e x v (typ_and A B) -> inv G e x v A /\ inv G e x v B.
Proof. intros. inversion H; subst; auto. Qed.

Lemma inv_or : forall G e x v A B, inv G e x v (typ_or A B) -> inv G e x v A \/ inv G e x v B.
Proof. intros. inversion H; subst; auto. Qed.

Lemma inv_sel : forall G e x v z L y, inv G e x v (typ_sel (avar_f z) L (avar_f y)) ->
  exists S U, prec G z (typ_rcd (dec_typ L S U)) /\ inv G e x v (open_rec 0 y S).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma inv_nocap : forall G e x v, inv G e x v typ_nocap -> v = vN.
Proof. intros. inversion H; auto. Qed.

Lemma inv_C_typ : forall G e x A S T, inv G e x vC (typ_rcd (dec_typ (typ_label_normal A) S T)) ->
  exists L U, prec G x (typ_rcd (dec_typ (typ_label_normal A) L U)) /\
    (forall y, tsub G e (open_rec 0 y S) (open_rec 0 y L)) /\ (forall y, tsub G e (open_rec 0 y U) (open_rec 0 y T)).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma inv_C_fld : forall G e x a S T, inv G e x vC (typ_rcd (dec_fld a S T)) ->
  exists U1 U2, prec G x (typ_rcd (dec_fld a U1 U2)) /\ tsub G e S U1 /\ tsub G e U2 T.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma inv_C_met : forall G e x m TC TZ TR, inv G e x vC (typ_rcd (dec_met m TC TZ TR)) ->
  exists TC' TZ' TR', prec G x (typ_rcd (dec_met m TC' TZ' TR')) /\ met_sub' G e TC' TZ' TR' TC TZ TR /\
    G ⁏ e ⊢ typ_rcd (dec_met m TC' TZ' TR') <: typ_rcd (dec_met m TC TZ TR).
Proof. intros. inversion H; subst; eauto 10. Qed.

Lemma inv_M : forall G e x v S T, inv G e x v (typ_rcd (dec_typ M S T)) -> msat G e x v S T.
Proof. intros. inversion H; subst; auto. Qed.

Lemma inv_C_bnd : forall G e x T, inv G e x vC (typ_bnd T) ->
  exists T0, (forall y, e ⊢ open_rec 0 y T0 ≈ open_rec 0 y T) /\ typ_indep_b 0 T0 /\
    (mode_has_incap' typing_mode = true -> G ⁏ e ⊢ open_rec 0 x T0 ∶icp open_rec 0 x T0) /\
    (forall v, has_view G e x v -> inv G e x v (open_rec 0 x T)).
Proof. intros. inversion H; subst; eauto 10. Qed.

Lemma tyq_inv_rcd_typ : forall e L S U T', e ⊢ typ_rcd (dec_typ L S U) ≈ T' ->
  exists S' U', T' = typ_rcd (dec_typ L S' U') /\ (forall x, e ⊢ open_rec 0 x S ≈ open_rec 0 x S') /\
    (forall x, e ⊢ open_rec 0 x U ≈ open_rec 0 x U').
Proof. intros. tyqinv H. eauto. Qed.

Lemma tyq_inv_rcd_fld : forall e a S U T', e ⊢ typ_rcd (dec_fld a S U) ≈ T' ->
  exists S' U', T' = typ_rcd (dec_fld a S' U') /\ e ⊢ S ≈ S' /\ e ⊢ U ≈ U'.
Proof. intros. tyqinv H. eauto. Qed.

Lemma tyq_inv_rcd_met : forall e m TC TZ TR T', e ⊢ typ_rcd (dec_met m TC TZ TR) ≈ T' ->
  exists TC' TZ' TR', T' = typ_rcd (dec_met m TC' TZ' TR') /\ (forall x, e ⊢ open_rec 0 x TC ≈ open_rec 0 x TC') /\
    e ⊢ TZ ≈ TZ' /\ (forall x y, e ⊢ open_rec 0 x (open_rec 1 y TR) ≈ open_rec 0 x (open_rec 1 y TR')).
Proof. intros. tyqinv H. eauto 10. Qed.

Lemma tyq_inv_bnd : forall e T T', e ⊢ typ_bnd T ≈ T' ->
  exists T2, T' = typ_bnd T2 /\ (forall x, e ⊢ open_rec 0 x T ≈ open_rec 0 x T2).
Proof. intros. tyqinv H. eauto. Qed.

Lemma tyq_inv_nulary : forall e T T', typ_nulary T -> e ⊢ T ≈ T' -> T' = T.
Proof. intros. inversion H; subst; tyqinv H0; auto. Qed.

Lemma tyq_inv_sel : forall e z L y T', e ⊢ typ_sel (avar_f z) L (avar_f y) ≈ T' ->
  T' = typ_sel (avar_f z) L (avar_f y) \/
  exists l z', L = typ_label_normal l /\ T' = typ_sel (avar_f z') L (avar_f y) /\ e ⊢ z ≈ z'.
Proof. intros. tyqinv H; eauto 10. Qed.

Context (Hmm: mode_has_mutability typing_mode).

Lemma inv_tyq : forall G e x, inert G -> renv_corr G e -> forall v T, inv G e x v T ->
  forall T', e ⊢ T ≈ T' -> inv G e x v T'.
Proof.
  intros G e x Hi Hr. induction 1; intros T' Hq.
  - apply tyq_inv_nulary in Hq; [subst; apply iv_top | constructor].
  - destruct (tyq_inv_and Hq) as [A' [B' [? [? ?]]]]; subst. apply iv_and; auto.
  - destruct (tyq_inv_or Hq) as [A' [B' [? [? ?]]]]; subst. apply iv_or1; auto.
  - destruct (tyq_inv_or Hq) as [A' [B' [? [? ?]]]]; subst. apply iv_or2; auto.
  - destruct (tyq_inv_sel Hq) as [? | [l [z' [? [? Hz]]]]]; subst.
    + eapply iv_sel; eauto.
    + destruct (prec_dec_char Hmm Hi H) as [U0 [Tb0 [_ [_ [_ [Hd | [_ Hrd]]]]]]].
      { inversion Hd. }
      destruct (prec_corr Hmm Hi Hr Hz H Hrd) as [D' [Hp' [Hq' Hl']]].
      destruct (tyq_inv_rcd_typ Hq') as [S' [U' [Heq [? ?]]]]. rewrite Heq in Hp'.
      eapply iv_sel with (S := S') (U := U'); eauto.
  - apply tyq_inv_nulary in Hq; [subst; apply iv_nocap | constructor].
  - destruct (tyq_inv_rcd_typ Hq) as [S' [U' [? [? ?]]]]; subst. apply iv_N_typ.
  - destruct (tyq_inv_rcd_fld Hq) as [S' [U' [? [? ?]]]]; subst. apply iv_N_fld.
  - destruct (tyq_inv_rcd_met Hq) as [? [? [? [? _]]]]; subst. apply iv_N_met.
  - destruct (tyq_inv_bnd Hq) as [? [? _]]; subst. apply iv_N_bnd.
  - destruct (tyq_inv_rcd_typ Hq) as [S' [U' [? [? ?]]]]; subst. eapply iv_C_typ; eauto.
    + intros. eapply ts_trans; [apply ts_tyq; apply tyq_typ_sym; eauto | eauto].
    + intros. eapply ts_trans; [eauto | apply ts_tyq; eauto].
  - destruct (tyq_inv_rcd_fld Hq) as [S' [U' [? [? ?]]]]; subst. eapply iv_C_fld; eauto.
    + eapply ts_trans; [apply ts_tyq; apply tyq_typ_sym; eauto | eauto].
    + eapply ts_trans; [eauto | apply ts_tyq; eauto].
  - destruct (tyq_inv_rcd_met Hq) as [TC2 [TZ2 [TR2 [? [? [? ?]]]]]]; subst. eapply iv_C_met; eauto.
    + eapply met_sub'_tyq; eauto.
    + eapply subtyp_trans; eauto. apply subtyp_tyq. auto.
  - destruct (tyq_inv_rcd_typ Hq) as [S' [U' [? [? ?]]]]; subst. apply iv_M.
    unfold msat, mreal in *. destruct v.
    + destruct H as [Tb [? [? ?]]]. exists Tb. splits; auto.
      * intros. eapply ts_trans; [apply ts_tyq; apply tyq_typ_sym; eauto | eauto].
      * intros. eapply ts_trans; [eauto | apply ts_tyq; eauto].
    + destruct (mode_top_nm' typing_mode); auto.
      * destruct H as [Tb [? [? ?]]]. exists Tb. splits; auto.
        -- intros. eapply ts_trans; [apply ts_tyq; apply tyq_typ_sym; eauto | eauto].
        -- intros. eapply ts_trans; [eauto | apply ts_tyq; eauto].
      * intros. eapply ts_trans; [apply ts_tyq; apply tyq_typ_sym; eauto | eauto].
  - destruct (tyq_inv_bnd Hq) as [T2 [? Hq2]]; subst. apply iv_C_bnd with (T0 := T0); auto.
    intros. eapply tyq_typ_trans; eauto.
Qed.



Lemma inv_N_fld_inv : forall G e x a S T, inv G e x vN (typ_rcd (dec_fld a S T)) -> True.
Proof. auto. Qed.

Lemma prec_mut_uniq : forall G x Tb1 Tb2, inert G -> prec G x (typ_mut_marker Tb1) -> prec G x (typ_mut_marker Tb2) -> Tb1 = Tb2.
Proof. intros. pose proof (prec_dec_uniq Hmm H H0 H1 eq_refl). inversion H2; auto. Qed.

Lemma inv_sub : forall G e x, inert G -> renv_corr G e -> (exists U0 Tb0, ctx_binds x (objref U0 Tb0) G) ->
  forall S U, tsub G e S U -> forall v, has_view G e x v -> inv G e x v S -> inv G e x v U.
Proof.
  intros G e x Hi Hr Hx. induction 1; intros v Hv Hs.
  - apply iv_top.
  - exfalso. eapply inv_bot; eauto.
  - auto.
  - auto.
  - apply inv_and in Hs. tauto.
  - apply inv_and in Hs. tauto.
  - apply iv_and; auto.
  - apply iv_or1; auto.
  - apply iv_or2; auto.
  - apply inv_or in Hs. destruct Hs; auto.
  - destruct v.
    + apply iv_N_fld.
    + apply inv_C_fld in Hs. destruct Hs as [U1' [U2' [? [? ?]]]].
      eapply iv_C_fld; eauto; eapply ts_trans; eauto.
  - destruct A as [l | c].
    + destruct v.
      * apply iv_N_typ.
      * apply inv_C_typ in Hs. destruct Hs as [L [U [? [? ?]]]].
        eapply iv_C_typ; eauto; intros; eapply ts_trans; eauto.
    + destruct c. apply iv_M. apply inv_M in Hs. unfold msat, mreal in *. destruct v.
      * destruct Hs as [Tb [? [? ?]]]. exists Tb. splits; auto; intros; eapply ts_trans; eauto.
      * destruct (mode_top_nm' typing_mode); auto.
        -- destruct Hs as [Tb [? [? ?]]]. exists Tb. splits; auto; intros; eapply ts_trans; eauto.
        -- intros; eapply ts_trans; eauto.
  - eapply iv_sel; eauto.
  - apply inv_sel in Hs. destruct Hs as [S' [U' [Hp Hs]]].
    pose proof (prec_dec_uniq Hmm Hi H Hp eq_refl) as Heq. inversion Heq; subst.
    destruct (prec_typ_shape Hmm Hi H); subst; auto.
    exfalso. eapply inv_bot; eauto.
  - destruct v.
    + apply iv_N_met.
    + apply inv_C_met in Hs. destruct Hs as [TC' [TZ' [TR' [? [? ?]]]]].
      eapply iv_C_met; eauto.
      * eapply met_sub'_trans; eauto. apply H.
      * eapply subtyp_trans; eauto. apply met_sub_gen; auto.
  - eapply inv_tyq; eauto.
  - apply inv_and in Hs. destruct Hs as [Hs1 Hs2]. destruct A as [l | c].
    + destruct v.
      * apply iv_N_typ.
      * apply inv_C_typ in Hs1. apply inv_C_typ in Hs2.
        destruct Hs1 as [L1 [U1 [Hp1 [? ?]]]]. destruct Hs2 as [L2 [U2 [Hp2 [? ?]]]].
        pose proof (prec_dec_uniq Hmm Hi Hp1 Hp2 eq_refl) as Heq. inversion Heq; subst.
        eapply iv_C_typ; eauto; intros; simpl.
        -- apply ts_or2; eauto.
        -- apply ts_and2; eauto.
    + destruct c. apply iv_M. apply inv_M in Hs1. apply inv_M in Hs2. unfold msat, mreal in *. destruct v.
      * destruct Hs1 as [Tb [Hp1 [? ?]]]. destruct Hs2 as [Tb2 [Hp2 [? ?]]].
        pose proof (prec_mut_uniq Hi Hp1 Hp2); subst.
        exists Tb2. splits; auto; intros; simpl. apply ts_or2; eauto. apply ts_and2; eauto.
      * destruct (mode_top_nm' typing_mode); auto.
        -- destruct Hs1 as [Tb [Hp1 [? ?]]]. destruct Hs2 as [Tb2 [Hp2 [? ?]]].
           pose proof (prec_mut_uniq Hi Hp1 Hp2); subst.
           exists Tb2. splits; auto; intros; simpl. apply ts_or2; eauto. apply ts_and2; eauto.
        -- intros; simpl. apply ts_or2; eauto.
  - apply inv_and in Hs. destruct Hs as [Hs1 Hs2]. apply inv_or in Hs2. destruct Hs2.
    + apply iv_or1. apply iv_and; auto.
    + apply iv_or2. apply iv_and; auto.
  - apply inv_nocap in Hs. subst. apply iv_N_bnd.
  - apply inv_nocap in Hs. subst. apply iv_N_typ.
  - apply inv_nocap in Hs. subst. apply iv_N_fld.
  - apply inv_nocap in Hs. subst. apply iv_N_met.
  - destruct v.
    + apply iv_or1. apply iv_nocap.
    + apply iv_or2. apply iv_M. simpl. rewrite H. auto.
  - destruct v.
    + apply iv_or1. apply iv_nocap.
    + apply iv_or2. apply iv_M. simpl. rewrite H. intros. simpl. apply ts_refl.
  - apply inv_and in Hs. destruct Hs as [Hs1 Hs2]. apply inv_nocap in Hs1. subst.
    apply inv_M in Hs2. simpl in Hs2. simpl in Hv. rewrite H in Hv. exfalso. apply Hv.
    destruct Hs2 as [Tb [? [? ?]]]. exists Tb. split; auto.
  - destruct Hx as [U0 [Tb0 Hb]]. apply iv_M. unfold msat, mreal. destruct v.
    + exists Tb0. splits; intros; simpl; try apply ts_refl; try apply ts_top. eapply prec_mut; eauto.
    + destruct (mode_top_nm' typing_mode); auto.
      * exists Tb0. splits; intros; simpl; try apply ts_refl; try apply ts_top. eapply prec_mut; eauto.
      * intros. simpl. apply ts_refl.
Qed.

End Tight.
(* ---------------- part H ---------------- *)

Section GenTight.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma record_icp : forall G e R ls, record_typ R ls -> G ⁏ e ⊢ R ∶icp R.
Proof.
  induction 1.
  - inversion H; subst; [apply ty_incap_typ | apply ty_incap_typ | apply ty_incap_fld | apply ty_incap_met].
  - apply ty_incap_and; auto.
    inversion H0; subst; [apply ty_incap_typ | apply ty_incap_typ | apply ty_incap_fld | apply ty_incap_met].
Qed.

Lemma met_sub'_refl : forall G e TC TZ TR, met_sub' G e TC TZ TR TC TZ TR.
Proof.
  intros. exists (\{}: fset var). splits; intros; apply subtyp_refl.
Qed.

Lemma inv_record : forall G e x U Tb, inert G -> ctx_binds x (objref U Tb) G ->
  forall R ls, record_typ R ls -> rcomp (open_rec 0 x U) R -> forall v, inv G e x v R.
Proof.
  intros G e x U Tb Hi Hb. induction 1; intros Hc v.
  - assert (Hp: prec G x (typ_rcd D)) by (eapply prec_rcomp; eauto).
    inversion H; subst; destruct v.
    + apply iv_N_typ.
    + eapply iv_C_typ; eauto; intros; apply ts_refl.
    + apply iv_N_typ.
    + eapply iv_C_typ; eauto; intros; apply ts_refl.
    + apply iv_N_fld.
    + eapply iv_C_fld; eauto; apply ts_refl.
    + apply iv_N_met.
    + eapply iv_C_met; eauto. apply met_sub'_refl. apply subtyp_refl.
  - apply iv_and.
    + apply IHrecord_typ. eapply rcomp_trans; eauto. apply rc_l. apply rc_refl.
    + assert (Hp: prec G x (typ_rcd D)) by (eapply prec_rcomp; eauto; eapply rcomp_trans; eauto; apply rc_r; apply rc_refl).
      inversion H0; subst; destruct v.
      * apply iv_N_typ.
      * eapply iv_C_typ; eauto; intros; apply ts_refl.
      * apply iv_N_typ.
      * eapply iv_C_typ; eauto; intros; apply ts_refl.
      * apply iv_N_fld.
      * eapply iv_C_fld; eauto; apply ts_refl.
      * apply iv_N_met.
      * eapply iv_C_met; eauto. apply met_sub'_refl. apply subtyp_refl.
Qed.

Lemma inv_mut_self : forall G e x U Tb v, ctx_binds x (objref U Tb) G -> inv G e x v (typ_mut_marker Tb).
Proof.
  intros. apply iv_M. unfold msat, mreal. destruct v.
  - exists Tb. splits; intros; simpl; try apply ts_refl. eapply prec_mut; eauto.
  - destruct (mode_top_nm' typing_mode); auto.
    + exists Tb. splits; intros; simpl; try apply ts_refl. eapply prec_mut; eauto.
    + intros. simpl. apply ts_refl.
Qed.

Lemma inv_bnd_self : forall G e x U Tb v, inert G -> ctx_binds x (objref U Tb) G -> record_type U -> typ_indep_b 0 U ->
  inv G e x v (typ_bnd U).
Proof.
  intros. destruct v.
  - apply iv_N_bnd.
  - destruct H1 as [ls Hr]. pose proof (record_typ_open 0 x Hr).
    eapply iv_C_bnd with (T0 := U); auto.
    + intros. apply tyq_typ_refl.
    + intros. eapply record_icp; eauto.
    + intros. eapply inv_record; eauto. apply rc_refl.
Qed.

Lemma prec_inv : forall G e x T v, inert G -> prec G x T -> inv G e x v T.
Proof.
  intros. destruct (prec_char Hmm H H0) as [U [Tb [Hb [Hr [Hind Hd]]]]].
  destruct Hd as [Hd | [Hd | [Hd | Hd]]]; subst.
  - apply iv_and. eapply inv_bnd_self; eauto. eapply inv_mut_self; eauto.
  - eapply inv_bnd_self; eauto.
  - eapply inv_mut_self; eauto.
  - destruct Hr as [ls Hr]. pose proof (record_typ_open 0 x Hr).
    destruct (record_typ_comp_shape H1 Hd) as [[D ?] | [ls' Hr']]; subst.
    + destruct (record_typ_comp_dec H1 Hd).
      eapply inv_record; eauto. apply rt_one; eauto.
    + eapply inv_record; eauto.
Qed.

Lemma var_typing_bound : forall G e (x: var) T, G ⁏ e ⊢ x ∶ T -> exists T', ctx_binds x T' G.
Proof.
  intros. remember objctx_empty as Go. induction H; subst; eauto.
Qed.


Lemma x_bound : forall G e (x: var) T, inert G -> G ⁏ e ⊢ x ∶ T -> exists U0 Tb0, ctx_binds x (objref U0 Tb0) G.
Proof.
  intros. destruct (var_typing_bound H0) as [T' Hb].
  destruct (inert_binds Hmm H Hb) as [U [Tb [? _]]]. subst. eauto.
Qed.

Ltac get_v := match goal with |- forall v, _ => intros v Hv end.

Lemma gen_tight :
  (forall G Go e x T, G §§ Go ⁏ e ⊢ x ∶ T -> inert G -> renv_corr G e ->
     forall v, has_view G e x v -> inv G e x v T) /\
  (forall G Go e T U, subtyping G Go e T U -> inert G -> renv_corr G e ->
     tsub G e T U) /\
  (forall G Go e T U, obj_ref_incap G Go e T U -> True).
Proof.
  apply ty_var_subtyp_mutind; intros; auto.
  (* ty_var *)
  - apply prec_inv; auto. apply pr_binds; auto.
  - destruct v.
    + apply iv_N_bnd.
    + apply iv_C_bnd with (T0 := T); auto. intros; apply tyq_typ_refl.
  - specialize (H ltac:(assumption) ltac:(assumption) vC I). apply inv_C_bnd in H.
    destruct H as [T0 [? [? [? ?]]]]. auto.
  - apply iv_and; eauto.
  - eapply inv_sub; eauto. eapply x_bound; eauto.
  - assert (Hxb: exists U0 Tb0, ctx_binds x (objref U0 Tb0) G) by (eapply x_bound; eauto).
    destruct Hxb as [U0 [Tb0 Hb]]. apply iv_M. unfold msat, mreal. destruct v.
    + exists Tb0. splits; intros; simpl; try apply ts_refl; try apply ts_top. eapply prec_mut; eauto.
    + destruct (mode_top_nm' typing_mode); auto.
      * exists Tb0. splits; intros; simpl; try apply ts_refl; try apply ts_top. eapply prec_mut; eauto.
      * intros. simpl. apply ts_refl.
  (* subtyp *)
  - apply ts_top.
  - apply ts_bot.
  - apply ts_refl.
  - eapply ts_trans; eauto.
  - apply ts_and11.
  - apply ts_and12.
  - apply ts_and2; eauto.
  - apply ts_or11.
  - apply ts_or12.
  - apply ts_or2; eauto.
  - apply ts_fld; eauto.
  - apply ts_typ; intros; eauto.
  - (* sel2 *)
    destruct A as [l | c].
    + specialize (H ltac:(assumption) ltac:(assumption) vC I). apply inv_C_typ in H.
      destruct H as [L [U [? [? ?]]]]. eapply ts_trans; [eauto | eapply ts_sel2; eauto].
    + destruct c.
      assert (Hm: forall v, has_view G e x v -> msat G e x v S T) by (intros; apply inv_M; eauto).
      remember (mode_top_nm' typing_mode) as md. destruct md.
      * specialize (Hm vC I). unfold msat in Hm. rewrite <- Heqmd in Hm.
        destruct Hm as [Tb [? [? ?]]]. eapply ts_trans; [eauto | apply ts_bot].
      * specialize (Hm vN). unfold has_view in Hm. rewrite <- Heqmd in Hm. specialize (Hm I).
        destruct Hm as [Tb [? [? ?]]]. eapply ts_trans; [eauto | apply ts_bot].
      * destruct (classic (mutable G e x)).
        -- specialize (Hm vC I). unfold msat in Hm. rewrite <- Heqmd in Hm.
           eapply ts_trans; [eauto | apply ts_bot].
        -- specialize (Hm vN). unfold has_view in Hm. rewrite <- Heqmd in Hm. specialize (Hm ltac:(assumption)).
           destruct Hm as [Tb [? [? ?]]]. eapply ts_trans; [eauto | apply ts_bot].
  - (* sel1 *)
    destruct A as [l | c].
    + specialize (H ltac:(assumption) ltac:(assumption) vC I). apply inv_C_typ in H.
      destruct H as [L [U [? [? ?]]]]. eapply ts_trans; [eapply ts_sel1; eauto | eauto].
    + destruct c.
      assert (Hm: forall v, has_view G e x v -> msat G e x v S T) by (intros; apply inv_M; eauto).
      remember (mode_top_nm' typing_mode) as md. destruct md.
      * specialize (Hm vC I). unfold msat in Hm. rewrite <- Heqmd in Hm.
        destruct Hm as [Tb [? [? ?]]]. eapply ts_trans; [eapply ts_sel1; eauto | eauto].
      * specialize (Hm vN). unfold has_view in Hm. rewrite <- Heqmd in Hm. specialize (Hm I).
        destruct Hm as [Tb [? [? ?]]]. eapply ts_trans; [eapply ts_sel1; eauto | eauto].
      * destruct (classic (mutable G e x)).
        -- match goal with Hmu: mutable _ _ _ |- _ => destruct Hmu as [Tb [? ?]] end.
           eapply ts_trans; [eapply ts_sel1; eauto | ].
           eapply ts_trans; [eauto | apply ts_bot].
        -- specialize (Hm vN). unfold has_view in Hm. rewrite <- Heqmd in Hm. specialize (Hm ltac:(assumption)).
           destruct Hm as [Tb [? [? ?]]]. eapply ts_trans; [eapply ts_sel1; eauto | eauto].
  - rewrite mm_fun in e0; auto. discriminate.
  - apply ts_met. split; auto. exists L. splits; auto.
  - apply ts_tyq; auto.
  - apply ts_typ_and.
  - apply ts_dist.
  - apply ts_nocap_bnd.
  - apply ts_nocap_typ.
  - apply ts_nocap_fld.
  - apply ts_nocap_met.
  - rewrite mm_fun in e0; auto. discriminate.
  - apply ts_boundless; auto.
  - apply ts_compl; auto.
  - apply ts_compl_bot; auto.
  - apply ts_mut_top; auto.
Qed.

End GenTight.
(* ---------------- part I ---------------- *)

Section CF.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma gen_inv : forall G e (x: var) T v, inert G -> renv_corr G e -> G ⁏ e ⊢ x ∶ T -> has_view G e x v -> inv G e x v T.
Proof. intros. eapply (proj1 (gen_tight Hmm)); eauto. Qed.

Lemma gen_tsub : forall G e T U, inert G -> renv_corr G e -> G ⁏ e ⊢ T <: U -> tsub G e T U.
Proof. intros. eapply (proj1 (proj2 (gen_tight Hmm))); eauto. Qed.

Lemma tight_gen : forall G e T U, inert G -> tsub G e T U -> G ⁏ e ⊢ T <: U.
Proof.
  induction 2.
  - apply subtyp_top.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - eapply subtyp_trans; eauto.
  - apply subtyp_and11.
  - apply subtyp_and12.
  - apply subtyp_and2; auto.
  - apply subtyp_or11.
  - apply subtyp_or12.
  - apply subtyp_or2; auto.
  - apply subtyp_fld; auto.
  - apply subtyp_typ; auto.
  - eapply subtyp_sel2. eapply prec_typing; eauto.
  - eapply subtyp_sel1. eapply prec_typing; eauto.
  - apply met_sub_gen; auto.
  - apply subtyp_tyq; auto.
  - apply subtyp_typ_and.
  - apply subtyp_dist.
  - apply subtyp_nocap_bnd.
  - apply subtyp_nocap_typ.
  - apply subtyp_nocap_fld.
  - apply subtyp_nocap_met.
  - apply subtyp_nocap_mut_top_boundless; auto.
  - apply subtyp_nocap_mut_top_complement; auto.
  - apply subtyp_nocap_mut_bot; auto.
  - apply subtyp_mut_top; auto.
Qed.

Lemma cf_fld : forall G e x a S T, inert G -> renv_corr G e -> G ⁏ e ⊢ x ∶ typ_rcd (dec_fld a S T) ->
  exists U, prec G x (typ_rcd (dec_fld a U U)) /\ G ⁏ e ⊢ S <: U /\ G ⁏ e ⊢ U <: T.
Proof.
  intros. pose proof (@gen_inv _ _ _ _ vC H H0 H1 I). apply inv_C_fld in H2.
  destruct H2 as [U1 [U2 [? [? ?]]]]. pose proof (prec_fld_shape Hmm H H2). subst.
  exists U2. splits; auto; apply tight_gen; auto.
Qed.

Lemma cf_met : forall G e x m TC TZ TR, inert G -> renv_corr G e -> G ⁏ e ⊢ x ∶ typ_rcd (dec_met m TC TZ TR) ->
  exists TC' TZ' TR', prec G x (typ_rcd (dec_met m TC' TZ' TR')) /\ met_sub' G e TC' TZ' TR' TC TZ TR.
Proof.
  intros. pose proof (@gen_inv _ _ _ _ vC H H0 H1 I). apply inv_C_met in H2.
  destruct H2 as [TC' [TZ' [TR' [? [? ?]]]]]. eauto.
Qed.

Lemma cf_mut : forall G e x, inert G -> renv_corr G e -> G ⁏ e ⊢ x ∶ typ_mut_marker typ_bot -> mutable G e x.
Proof.
  intros. remember (mode_top_nm' typing_mode) as md. destruct md.
  - pose proof (@gen_inv _ _ _ _ vC H H0 H1 I). apply inv_M in H2. unfold msat in H2. rewrite <- Heqmd in H2.
    destruct H2 as [Tb [? [? ?]]]. exists Tb. split; auto.
  - assert (has_view G e x vN) by (simpl; rewrite <- Heqmd; auto).
    pose proof (@gen_inv _ _ _ _ vN H H0 H1 H2). apply inv_M in H3. destruct H3 as [Tb [? [? ?]]]. exists Tb. split; auto.
  - destruct (classic (mutable G e x)); auto.
    assert (has_view G e x vN) by (simpl; rewrite <- Heqmd; auto).
    pose proof (@gen_inv _ _ _ _ vN H H0 H1 H3). apply inv_M in H4. destruct H4 as [Tb [? [? ?]]]. exists Tb. split; auto.
Qed.

End CF.
(* ---------------- part J ---------------- *)

Section Sound.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Definition B_C := match mode_top_nm' typing_mode with
  | mode_top_nm_none => typ_top
  | mode_top_nm_subtype => typ_rcd (dec_typ M typ_top typ_bot)
  | mode_top_nm_complement => typ_mut_marker typ_bot
  end.

Definition sP G e (x: var) P v T := match v with
  | vN => G ⁏ e ⊢ typ_and P typ_nocap <: T
  | vC => exists Q, G ⁏ e ⊢ x ∶ Q /\ G ⁏ e ⊢ typ_and (typ_and P B_C) Q <: T
  end.

Lemma sub_and_l : forall G e A B C, G ⁏ e ⊢ A <: C -> G ⁏ e ⊢ typ_and A B <: C.
Proof. intros. eapply subtyp_trans; [apply subtyp_and11 | auto]. Qed.
Lemma sub_and_r : forall G e A B C, G ⁏ e ⊢ B <: C -> G ⁏ e ⊢ typ_and A B <: C.
Proof. intros. eapply subtyp_trans; [apply subtyp_and12 | auto]. Qed.

Lemma tight_bot_gen : forall G e S, inert G -> (forall y, tsub G e (open_rec 0 y S) typ_bot) ->
  G ⁏ e ⊢ typ_rcd (dec_typ M typ_bot typ_bot) <: typ_rcd (dec_typ M S typ_bot).
Proof.
  intros. apply subtyp_typ; intros; simpl.
  - apply tight_gen; auto.
  - apply subtyp_refl.
Qed.

Lemma combine : forall G e (x: var) U Tb T, inert G -> ctx_binds x (objref U Tb) G ->
  (forall v, has_view G e x v -> sP G e x (objref U Tb) v T) -> G ⁏ e ⊢ x ∶ T.
Proof.
  intros G e x U Tb T Hi Hb Hs.
  assert (HP: G ⁏ e ⊢ x ∶ objref U Tb) by (apply ty_var_var; auto).
  assert (HT: G ⁏ e ⊢ x ∶ typ_top) by (eapply ty_var_sub; eauto; apply subtyp_top).
  destruct (Hs vC I) as [Q [HQ HC]].
  remember (mode_top_nm' typing_mode) as md. unfold B_C in HC. rewrite <- Heqmd in HC. destruct md.
  - eapply ty_var_sub; [ | apply HC]. apply ty_var_and; auto. apply ty_var_and; auto.
  - assert (HN: sP G e x (objref U Tb) vN T) by (apply Hs; simpl; rewrite <- Heqmd; auto). simpl in HN.
    assert (G ⁏ e ⊢ x ∶ typ_or typ_nocap (typ_rcd (dec_typ M typ_top typ_bot))).
    { eapply ty_var_sub; [apply HT | ]. apply subtyp_nocap_mut_top_boundless; auto. }
    eapply ty_var_sub. apply ty_var_and. apply ty_var_and. apply HP. apply HQ. apply H.
    eapply subtyp_trans. apply subtyp_dist. apply subtyp_or2.
    + eapply subtyp_trans; [ | apply HN]. apply subtyp_and2.
      * apply sub_and_l. apply subtyp_and11.
      * apply subtyp_and12.
    + eapply subtyp_trans; [ | apply HC]. apply subtyp_and2.
      * apply subtyp_and2. apply sub_and_l. apply subtyp_and11. apply subtyp_and12.
      * apply sub_and_l. apply subtyp_and12.
  - destruct (classic (mutable G e x)) as [Hm | Hm].
    + destruct Hm as [Tb' [Hp Hbot]].
      assert (G ⁏ e ⊢ x ∶ typ_mut_marker typ_bot).
      { eapply ty_var_sub. eapply prec_typing; eauto. apply subtyp_typ; intros; simpl.
        apply subtyp_refl. apply tight_gen; auto. }
      eapply ty_var_sub; [ | apply HC]. apply ty_var_and; auto. apply ty_var_and; auto.
    + assert (HN: sP G e x (objref U Tb) vN T) by (apply Hs; simpl; rewrite <- Heqmd; auto). simpl in HN.
      assert (G ⁏ e ⊢ x ∶ typ_or typ_nocap (typ_mut_marker typ_bot)).
      { eapply ty_var_sub; [apply HT | ]. apply subtyp_nocap_mut_top_complement; auto. }
      eapply ty_var_sub. apply ty_var_and. apply ty_var_and. apply HP. apply HQ. apply H.
      eapply subtyp_trans. apply subtyp_dist. apply subtyp_or2.
      * eapply subtyp_trans; [ | apply HN]. apply subtyp_and2.
        -- apply sub_and_l. apply subtyp_and11.
        -- apply subtyp_and12.
      * eapply subtyp_trans; [ | apply HC]. apply subtyp_and2.
        -- apply subtyp_and2. apply sub_and_l. apply subtyp_and11. apply subtyp_and12.
        -- apply sub_and_l. apply subtyp_and12.
Qed.


Lemma inv_sound_view : forall G e x U Tb, inert G -> renv_corr G e -> ctx_binds x (objref U Tb) G ->
  forall v T, inv G e x v T -> sP G e x (objref U Tb) v T.
Proof.
  intros G e x U Tb Hi Hr Hb. induction 1; simpl in *.
  - destruct v; simpl.
    + apply subtyp_top.
    + exists typ_top. split. eapply ty_var_sub. apply ty_var_var; eauto. apply subtyp_top. apply subtyp_top.
  - destruct v; simpl in *.
    + apply subtyp_and2; auto.
    + destruct IHinv1 as [Q1 [? ?]]. destruct IHinv2 as [Q2 [? ?]].
      exists (typ_and Q1 Q2). split. apply ty_var_and; auto.
      apply subtyp_and2.
      * eapply subtyp_trans; [ | eauto]. apply subtyp_and2. apply subtyp_and11. apply sub_and_r. apply subtyp_and11.
      * eapply subtyp_trans; [ | eauto]. apply subtyp_and2. apply subtyp_and11. apply sub_and_r. apply subtyp_and12.
  - destruct v; simpl in *.
    + eapply subtyp_trans; eauto. apply subtyp_or11.
    + destruct IHinv as [Q [? ?]]. exists Q. split; auto. eapply subtyp_trans; eauto. apply subtyp_or11.
  - destruct v; simpl in *.
    + eapply subtyp_trans; eauto. apply subtyp_or12.
    + destruct IHinv as [Q [? ?]]. exists Q. split; auto. eapply subtyp_trans; eauto. apply subtyp_or12.
  - assert (Hs: G ⁏ e ⊢ open_rec 0 y S <: typ_sel (avar_f z) L (avar_f y)).
    { eapply subtyp_sel2. eapply prec_typing; eauto. }
    destruct v; simpl in *.
    + eapply subtyp_trans; eauto.
    + destruct IHinv as [Q [? ?]]. exists Q. split; auto. eapply subtyp_trans; eauto.
  - apply subtyp_and12.
  - apply sub_and_r. apply subtyp_nocap_typ.
  - apply sub_and_r. apply subtyp_nocap_fld.
  - apply sub_and_r. apply subtyp_nocap_met.
  - apply sub_and_r. apply subtyp_nocap_bnd.
  - exists (typ_rcd (dec_typ (typ_label_normal A) L U0)). split. eapply prec_typing; eauto.
    apply sub_and_r. apply subtyp_typ; intros; apply tight_gen; auto.
  - exists (typ_rcd (dec_fld a U1 U2)). split. eapply prec_typing; eauto.
    apply sub_and_r. apply subtyp_fld; apply tight_gen; auto.
  - exists (typ_rcd (dec_met m TC' TZ' TR')). split. eapply prec_typing; eauto.
    apply sub_and_r. auto.
  - assert (Hreal: mreal G e x S T -> G ⁏ e ⊢ objref U Tb <: typ_rcd (dec_typ M S T)).
    { intros [Tb' [Hp [H1 H2]]].
      assert (Tb' = Tb) by (eapply prec_mut_uniq; eauto; eapply prec_mut; eauto). subst.
      eapply subtyp_trans. apply subtyp_and12. apply subtyp_typ; intros; simpl; apply tight_gen; auto. }
    destruct v; simpl in *.
    + apply sub_and_l. auto.
    + exists typ_top. split. eapply ty_var_sub. apply ty_var_var; eauto. apply subtyp_top.
      unfold B_C. remember (mode_top_nm' typing_mode) as md. destruct md.
      * apply sub_and_l. apply sub_and_l. auto.
      * apply sub_and_l. apply sub_and_r. apply subtyp_typ; intros; simpl. apply subtyp_top. apply subtyp_bot.
      * apply sub_and_l. apply sub_and_r. apply subtyp_typ; intros; simpl. apply tight_gen; auto. apply subtyp_bot.
  - exists (typ_bnd T0). split.
    + apply ty_rec_intro; auto.
      eapply ty_var_sub. eapply combine; eauto. apply subtyp_tyq. apply tyq_typ_sym. auto.
    + apply sub_and_r. apply subtyp_tyq. apply tyq_typ_bnd. auto.
Qed.

Lemma inv_sound : forall G e (x: var) T, inert G -> renv_corr G e -> (exists U Tb, ctx_binds x (objref U Tb) G) ->
  (forall v, has_view G e x v -> inv G e x v T) -> G ⁏ e ⊢ x ∶ T.
Proof.
  intros. destruct H1 as [U [Tb Hb]]. eapply combine; eauto. intros. eapply inv_sound_view; eauto.
Qed.

End Sound.
(* ---------------- part K ---------------- *)

Section Swap.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma icp_sel_out : forall G e T1 T2, G ⁏ e ⊢ T1 ∶icp T2 -> forall z B q, T2 = typ_sel z B q ->
  mode_incap' typing_mode = mode_incap_nocap /\ G ⁏ e ⊢ typ_nocap <: T2.
Proof.
  intros G e T1 T2 H. remember objctx_empty as Go. induction H; intros; subst; try discriminate; eauto.
Qed.

Lemma icp_fixed_tyq : forall G e T1 T2, G ⁏ e ⊢ T1 ∶icp T2 -> T1 = T2 -> forall T', e ⊢ T1 ≈ T' -> G ⁏ e ⊢ T' ∶icp T'.
Proof.
  intros G e T1 T2 H. remember objctx_empty as Go. induction H; intros Heq T2' Hq; subst; try discriminate.
  - apply tyq_inv_nulary in Hq; [subst; apply ty_incap_top | constructor].
  - destruct (tyq_inv_rcd_typ Hq) as [? [? [? _]]]; subst. apply ty_incap_typ.
  - destruct (tyq_inv_rcd_met Hq) as [? [? [? [? _]]]]; subst. apply ty_incap_met.
  - destruct (tyq_inv_rcd_fld Hq) as [? [? [? _]]]; subst. apply ty_incap_fld.
  - assert (Hs: G ⁏ e ⊢ typ_sel (avar_f x) B (avar_f y) ∶icp typ_sel (avar_f x) B (avar_f y)) by (eapply ty_incap_sel; eauto).
    destruct (icp_sel_out Hs (eq_refl _)) as [Hm Hn].
    apply ty_incap_nocap; auto. eapply subtyp_trans; eauto. apply subtyp_tyq; auto.
  - destruct (tyq_inv_bnd Hq) as [? [? _]]; subst. apply ty_incap_rec.
  - inversion Heq; subst. destruct (tyq_inv_and Hq) as [A [B [? [? ?]]]]; subst. apply ty_incap_and; eauto.
  - inversion Heq; subst. destruct (tyq_inv_or Hq) as [A [B [? [? ?]]]]; subst. apply ty_incap_or; eauto.
  - match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end.
  - apply ty_incap_nocap; auto. eapply subtyp_trans; eauto. apply subtyp_tyq; auto.
Qed.



Lemma met_sub'_tyq_l : forall G e TC0 TZ0 TR0 TC1 TZ1 TR1 TC TZ TR,
  met_sub' G e TC0 TZ0 TR0 TC TZ TR ->
  (forall x, e ⊢ open_rec 0 x TC0 ≈ open_rec 0 x TC1) -> e ⊢ TZ0 ≈ TZ1 ->
  (forall x y, e ⊢ open_rec 0 x (open_rec 1 y TR0) ≈ open_rec 0 x (open_rec 1 y TR1)) ->
  met_sub' G e TC1 TZ1 TR1 TC TZ TR.
Proof.
  intros. destruct H as [L [H3 [H4 H5]]]. exists L. splits.
  - eapply subtyp_trans; eauto. apply subtyp_tyq; auto.
  - intros. eapply subtyp_trans; eauto. apply subtyp_tyq; auto.
  - intros. eapply subtyp_trans; [ | apply H5; auto]. apply subtyp_tyq. apply tyq_typ_sym. auto.
Qed.

Section SameObj.
Variables (G: ctx) (e: env var) (y w: var) (U Tby Tbw: typ).
Hypothesis Hi : inert G.
Hypothesis Hr : renv_corr G e.
Hypothesis Hyw : e ⊢ y ≈ w.
Hypothesis Hby : ctx_binds y (objref U Tby) G.
Hypothesis Hbw : ctx_binds w (objref U Tbw) G.

Lemma prec_normal_record : forall x L S T, inert G -> prec G x (typ_rcd (dec_typ (typ_label_normal L) S T)) ->
  record_dec (dec_typ (typ_label_normal L) S T).
Proof.
  intros. destruct (prec_dec_char Hmm H H0) as [? [? [_ [_ [_ [Hd | [_ Hd]]]]]]]; auto. inversion Hd.
Qed.

Lemma prec_fld_record : forall x a S T, inert G -> prec G x (typ_rcd (dec_fld a S T)) -> record_dec (dec_fld a S T).
Proof.
  intros. destruct (prec_dec_char Hmm H H0) as [? [? [_ [_ [_ [Hd | [_ Hd]]]]]]]; auto. inversion Hd.
Qed.

Lemma prec_met_record : forall x m TC TZ TR, inert G -> prec G x (typ_rcd (dec_met m TC TZ TR)) ->
  record_dec (dec_met m TC TZ TR).
Proof.
  intros. destruct (prec_dec_char Hmm H H0) as [? [? [_ [_ [_ [Hd | [_ Hd]]]]]]]; auto. inversion Hd.
Qed.

Lemma swap_C_typ : forall A S T, inv G e y vC (typ_rcd (dec_typ (typ_label_normal A) S T)) ->
  inv G e w vC (typ_rcd (dec_typ (typ_label_normal A) S T)).
Proof.
  intros. apply inv_C_typ in H. destruct H as [L [U0 [Hp [? ?]]]].
  destruct (prec_corr Hmm Hi Hr Hyw Hp (prec_normal_record Hi Hp)) as [D' [Hp' [Hq Hl]]].
  destruct (tyq_inv_rcd_typ Hq) as [L' [U' [Heq [? ?]]]]. rewrite Heq in Hp'.
  eapply iv_C_typ; eauto; intros; eapply ts_trans; eauto; apply ts_tyq; auto. apply tyq_typ_sym; auto.
Qed.

Lemma swap_C_fld : forall a S T, inv G e y vC (typ_rcd (dec_fld a S T)) -> inv G e w vC (typ_rcd (dec_fld a S T)).
Proof.
  intros. apply inv_C_fld in H. destruct H as [U1 [U2 [Hp [? ?]]]].
  destruct (prec_corr Hmm Hi Hr Hyw Hp (prec_fld_record Hi Hp)) as [D' [Hp' [Hq Hl]]].
  destruct (tyq_inv_rcd_fld Hq) as [U1' [U2' [Heq [? ?]]]]. rewrite Heq in Hp'.
  eapply iv_C_fld; eauto; eapply ts_trans; eauto; apply ts_tyq; auto. apply tyq_typ_sym; auto.
Qed.

Lemma swap_C_met : forall m TC TZ TR, inv G e y vC (typ_rcd (dec_met m TC TZ TR)) ->
  inv G e w vC (typ_rcd (dec_met m TC TZ TR)).
Proof.
  intros. apply inv_C_met in H. destruct H as [TC' [TZ' [TR' [Hp [? ?]]]]].
  destruct (prec_corr Hmm Hi Hr Hyw Hp (prec_met_record Hi Hp)) as [D' [Hp' [Hq Hl]]].
  destruct (tyq_inv_rcd_met Hq) as [TC1 [TZ1 [TR1 [Heq [? [? ?]]]]]]. rewrite Heq in Hp'.
  eapply iv_C_met; eauto.
  - eapply met_sub'_tyq_l; eauto.
  - eapply subtyp_trans; eauto. apply subtyp_tyq. apply tyq_typ_sym. rewrite <- Heq. auto.
Qed.

End SameObj.


Lemma none_not_nocap : mode_top_nm' typing_mode = mode_top_nm_none -> mode_incap' typing_mode <> mode_incap_nocap.
Proof. destruct typing_mode; simpl in *; congruence. Qed.

Lemma icp_N : forall G e x, inert G -> renv_corr G e -> (exists U0 Tb0, ctx_binds x (objref U0 Tb0) G) ->
  has_view G e x vN -> forall T Ts, G ⁏ e ⊢ T ∶icp Ts -> inv G e x vN Ts.
Proof.
  intros G e x Hi Hr Hx Hv T Ts H. remember objctx_empty as Go. induction H; subst.
  - apply iv_top.
  - apply iv_nocap.
  - apply iv_N_typ.
  - apply iv_top.
  - apply iv_N_met.
  - apply iv_N_fld.
  - auto.
  - apply iv_N_bnd.
  - apply iv_and; auto.
  - apply iv_or1; auto.
  - match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end.
  - apply (inv_sub Hmm Hi Hr Hx (gen_tsub Hmm Hi Hr H0) Hv (iv_nocap _ _ _)).
Qed.

Section SameObj2.
Variables (G: ctx) (e: env var) (y w: var) (U Tby Tbw: typ).
Hypothesis Hi : inert G.
Hypothesis Hr : renv_corr G e.
Hypothesis Hyw : e ⊢ y ≈ w.
Hypothesis Hby : ctx_binds y (objref U Tby) G.
Hypothesis Hbw : ctx_binds w (objref U Tbw) G.

Lemma open_same : forall T0, typ_indep_b 0 T0 -> e ⊢ open_rec 0 y T0 ≈ open_rec 0 w T0.
Proof. intros. apply tyq_open; auto. Qed.

Lemma bnd_transfer : forall T T0, (forall z, e ⊢ open_rec 0 z T0 ≈ open_rec 0 z T) -> typ_indep_b 0 T0 ->
  e ⊢ open_rec 0 y T ≈ open_rec 0 w T.
Proof.
  intros. eapply tyq_typ_trans. apply tyq_typ_sym. apply H.
  eapply tyq_typ_trans. apply open_same; auto. apply H.
Qed.

Lemma swapC_nn : mode_top_nm' typing_mode <> mode_top_nm_none ->
  forall v T, inv G e y v T -> v = vC -> inv G e w vC T.
Proof.
  intros Hm. induction 1; intros Hv; subst; try discriminate.
  - apply iv_top.
  - apply iv_and; auto.
  - apply iv_or1; auto.
  - apply iv_or2; auto.
  - eapply iv_sel; eauto.
  - eapply swap_C_typ; eauto. eapply iv_C_typ; eauto.
  - eapply swap_C_fld; eauto. eapply iv_C_fld; eauto.
  - eapply swap_C_met; eauto. eapply iv_C_met; eauto.
  - apply iv_M. unfold msat in *. destruct (mode_top_nm' typing_mode); auto. congruence.
  - apply iv_C_bnd with (T0 := T0); auto.
    + intros. eapply icp_fixed_tyq; eauto. apply open_same; auto.
    + intros v Hv2. destruct v.
      * apply inv_tyq with (T := open_rec 0 w T0) (v := vN); auto.
        apply (@icp_N G e w Hi Hr (ex_intro _ U (ex_intro _ Tbw Hbw)) Hv2 (open_rec 0 w T0)).
        eapply icp_fixed_tyq. apply H1. apply mm_incap; auto. auto. apply open_same; auto.
      * apply inv_tyq with (T := open_rec 0 y T) (v := vC); auto. apply (H3 vC I eq_refl). apply bnd_transfer with (T0 := T0); auto.
Qed.

Lemma bnd_transfer_yw : forall T T0, (forall z, e ⊢ open_rec 0 z T0 ≈ open_rec 0 z T) -> typ_indep_b 0 T0 ->
  e ⊢ open_rec 0 y T ≈ open_rec 0 w T.
Proof. intros. eapply bnd_transfer; eauto. Qed.

Lemma icp_inv_and : forall A B C, G ⁏ e ⊢ typ_and A B ∶icp C ->
  (exists A' B', C = typ_and A' B' /\ G ⁏ e ⊢ A ∶icp A' /\ G ⁏ e ⊢ B ∶icp B') \/
  (mode_incap' typing_mode = mode_incap_nocap /\ C = typ_and A B).
Proof. intros. inversion H; subst; eauto 10. Qed.

Lemma icp_inv_or : forall A B C, G ⁏ e ⊢ typ_or A B ∶icp C ->
  (exists A' B', C = typ_or A' B' /\ G ⁏ e ⊢ A ∶icp A' /\ G ⁏ e ⊢ B ∶icp B') \/
  (mode_incap' typing_mode = mode_incap_nocap /\ C = typ_or A B).
Proof. intros. inversion H; subst; eauto 10. Qed.

Lemma icp_inv_M : forall S T C, G ⁏ e ⊢ typ_rcd (dec_typ M S T) ∶icp C ->
  C = typ_top \/ mode_incap' typing_mode = mode_incap_nocap.
Proof. intros. inversion H; subst; auto. Qed.

Lemma fixed_swap_none : mode_top_nm' typing_mode = mode_top_nm_none ->
  forall v T, inv G e y v T -> v = vC -> G ⁏ e ⊢ T ∶icp T -> inv G e w vC T.
Proof.
  intros Hm. pose proof (none_not_nocap Hm) as Hn. induction 1; intros Hv Hc; subst; try discriminate.
  - apply iv_top.
  - apply icp_inv_and in Hc. destruct Hc as [[A' [B' [Heq [? ?]]]] | [? _]]; [ | congruence].
    inversion Heq; subst. apply iv_and; auto.
  - apply icp_inv_or in Hc. destruct Hc as [[A' [B' [Heq [? ?]]]] | [? _]]; [ | congruence].
    inversion Heq; subst. apply iv_or1; auto.
  - apply icp_inv_or in Hc. destruct Hc as [[A' [B' [Heq [? ?]]]] | [? _]]; [ | congruence].
    inversion Heq; subst. apply iv_or2; auto.
  - exfalso. destruct (icp_sel_out Hc eq_refl). congruence.
  - eapply swap_C_typ; eauto. eapply iv_C_typ; eauto.
  - eapply swap_C_fld; eauto. eapply iv_C_fld; eauto.
  - eapply swap_C_met; eauto. eapply iv_C_met; eauto.
  - exfalso. destruct (icp_inv_M Hc); [discriminate | congruence].
  - apply iv_C_bnd with (T0 := T0); auto.
    + intros. eapply icp_fixed_tyq; [apply H1; auto | reflexivity | apply open_same; auto].
    + intros v Hv2. destruct v.
      * simpl in Hv2. rewrite Hm in Hv2. contradiction.
      * apply inv_tyq with (T := open_rec 0 y T) (v := vC); auto.
        -- apply (H3 vC I eq_refl). eapply icp_fixed_tyq. apply H1. apply mm_incap; auto. auto. apply H.
        -- apply bnd_transfer with (T0 := T0); auto.
Qed.

Lemma swapC : forall T, inv G e y vC T -> G ⁏ e ⊢ T ∶icp T -> inv G e w vC T.
Proof.
  intros. remember (mode_top_nm' typing_mode) as md. destruct md.
  - eapply fixed_swap_none; eauto.
  - eapply swapC_nn; eauto. congruence.
  - eapply swapC_nn; eauto. congruence.
Qed.

Lemma icp_C : forall T Ts, G ⁏ e ⊢ T ∶icp Ts -> inv G e y vC T -> inv G e w vC Ts.
Proof.
  intros T Ts H. remember objctx_empty as Go. remember G as G1. remember e as e1.
  induction H; intros Hy; subst.
  - apply iv_top.
  - exfalso. eapply inv_bot; eauto.
  - eapply swap_C_typ; eauto.
  - apply iv_top.
  - eapply swap_C_met; eauto.
  - eapply swap_C_fld; eauto.
  - apply IHty_incap; auto. eapply inv_sub; eauto; try exact I. apply gen_tsub; auto. eapply subtyp_sel1; eauto.
  - eapply swapC; eauto. apply ty_incap_rec.
  - apply inv_and in Hy. destruct Hy. apply iv_and; auto.
  - apply inv_or in Hy. destruct Hy; [apply iv_or1 | apply iv_or2]; auto.
  - match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end.
  - eapply swapC; eauto. apply ty_incap_nocap; auto.
Qed.

Hypothesis Hcap : forall z, tsub G e (open_rec 0 z Tbw) (open_rec 0 z Tby).

Lemma views_more_cap : forall v, has_view G e w v -> has_view G e y v.
Proof.
  intros. destruct v; simpl in *; auto. destruct (mode_top_nm' typing_mode); auto.
  intro Hmu. apply H. destruct Hmu as [Tb0 [Hp Hb]].
  assert (Tb0 = Tby) by (eapply prec_mut_uniq; eauto; eapply prec_mut; eauto). subst.
  exists Tbw. split. eapply prec_mut; eauto. intros. eapply ts_trans; eauto.
Qed.

Lemma mimic : forall v T, inv G e y v T -> has_view G e w v -> inv G e w v T.
Proof.
  induction 1; intros Hv.
  - apply iv_top.
  - apply iv_and; auto.
  - apply iv_or1; auto.
  - apply iv_or2; auto.
  - eapply iv_sel; eauto.
  - apply iv_nocap.
  - apply iv_N_typ.
  - apply iv_N_fld.
  - apply iv_N_met.
  - apply iv_N_bnd.
  - eapply swap_C_typ; eauto. eapply iv_C_typ; eauto.
  - eapply swap_C_fld; eauto. eapply iv_C_fld; eauto.
  - eapply swap_C_met; eauto. eapply iv_C_met; eauto.
  - apply iv_M. unfold msat, mreal in *.
    assert (Hr2: forall S T, (exists Tb, prec G y (typ_mut_marker Tb) /\ (forall z, tsub G e (open_rec 0 z S) typ_bot) /\
               (forall z, tsub G e (open_rec 0 z Tb) (open_rec 0 z T))) ->
             (exists Tb, prec G w (typ_mut_marker Tb) /\ (forall z, tsub G e (open_rec 0 z S) typ_bot) /\
               (forall z, tsub G e (open_rec 0 z Tb) (open_rec 0 z T)))).
    { intros S0 T1 [Tb0 [Hp [H1 H2]]].
      assert (Tb0 = Tby) by (eapply prec_mut_uniq; eauto; eapply prec_mut; eauto). subst.
      exists Tbw. splits; auto. eapply prec_mut; eauto. intros. eapply ts_trans; eauto. }
    destruct v; auto. destruct (mode_top_nm' typing_mode); auto.
  - apply iv_C_bnd with (T0 := T0); auto.
    + intros. eapply icp_fixed_tyq; eauto. apply open_same; auto.
    + intros v Hv2. apply inv_tyq with (T := open_rec 0 y T) (v := v); auto.
      * apply H3; auto. apply views_more_cap; auto.
      * apply bnd_transfer with (T0 := T0); auto.
Qed.

End SameObj2.

Lemma ref_to_loc : forall G e w y T, inert G -> renv_corr G e -> binds w y e ->
  G ⁏ e ⊢ w ∶ T -> G ⁏ e ⊢ y ∶ T.
Proof.
  intros. destruct (renv_corr_binds Hmm H H0 H1) as [U [Tb [Hbw [Hby _]]]].
  eapply inv_sound; eauto. intros.
  eapply (@mimic G e w y U Tb typ_bot); eauto.
  - apply tyq_var_binds; auto.
  - intros. simpl. apply ts_bot.
  - apply gen_inv; auto. eapply (@views_more_cap G e w y U Tb typ_bot); eauto.
    intros. simpl. apply ts_bot.
Qed.

Lemma icp_lemma : forall G e y w U Tby Tbw T Ts, inert G -> renv_corr G e -> e ⊢ y ≈ w ->
  ctx_binds y (objref U Tby) G -> ctx_binds w (objref U Tbw) G ->
  G ⁏ e ⊢ y ∶ T -> G ⁏ e ⊢ T ∶icp Ts -> G ⁏ e ⊢ w ∶ Ts.
Proof.
  intros. eapply inv_sound; eauto. intros. destruct v.
  - eapply icp_N; eauto.
  - eapply (@icp_C G e y w U Tby Tbw); eauto. apply gen_inv; auto.
Qed.

End Swap.
(* ---------------- part L ---------------- *)
Open Scope list_scope.

Fixpoint lin (T: typ) (l: list typ) : Prop :=
  match l with nil => False | X :: l' => X = T \/ lin T l' end.

Fixpoint lmap (f: typ -> typ) (l: list typ) : list typ :=
  match l with nil => nil | X :: l' => f X :: lmap f l' end.

Fixpoint mbounds (l: list typ) : list typ :=
  match l with
  | nil => nil
  | X :: l' => match X with
               | typ_rcd (dec_typ (typ_label_refcap _) _ U) => U :: mbounds l'
               | _ => mbounds l'
               end
  end.

Definition lsub (l l': list typ) := forall X, lin X l -> lin X l'.

Lemma lsub_refl : forall l, lsub l l.
Proof. unfold lsub. auto. Qed.

Lemma lsub_cons : forall X l l', lsub l l' -> lsub (X :: l) (X :: l').
Proof. unfold lsub. simpl. intros. destruct H0; auto. Qed.

Lemma lsub_cons_r : forall X l l', lsub l l' -> lsub l (X :: l').
Proof. unfold lsub. simpl. intros. auto. Qed.

Lemma lsub_trans : forall l1 l2 l3, lsub l1 l2 -> lsub l2 l3 -> lsub l1 l3.
Proof. unfold lsub. auto. Qed.

Lemma lin_map : forall f X l, lin X l -> lin (f X) (lmap f l).
Proof. induction l; simpl; intros; auto. destruct H; subst; auto. Qed.

Lemma lin_map_inv : forall f Y l, lin Y (lmap f l) -> exists X, lin X l /\ Y = f X.
Proof. induction l; simpl; intros; try contradiction. destruct H; subst; eauto.
  destruct (IHl H) as [X [? ?]]; eauto. Qed.

Lemma lsub_map : forall f l l', lsub l l' -> lsub (lmap f l) (lmap f l').
Proof.
  unfold lsub. intros. apply lin_map_inv in H0. destruct H0 as [X0 [? ?]]; subst. apply lin_map. auto.
Qed.

Lemma lin_mbounds : forall U l, lin U (mbounds l) <-> exists S c, lin (typ_rcd (dec_typ (typ_label_refcap c) S U)) l.
Proof.
  induction l; simpl; split; intros; try contradiction.
  - destruct H as [? [? []]].
  - destruct a; try (apply IHl in H; destruct H as [S [c ?]]; eauto; fail).
    destruct d; try (apply IHl in H; destruct H as [S [c ?]]; eauto; fail).
    destruct t; try (apply IHl in H; destruct H as [S [c ?]]; eauto; fail).
    simpl in H. destruct H; subst; eauto. apply IHl in H. destruct H as [S [c ?]]; eauto.
  - destruct H as [S [c [? | ?]]]; subst.
    + simpl. auto.
    + assert (lin U (mbounds l)) by (apply IHl; eauto).
      destruct a; auto. destruct d; auto. destruct t; auto. simpl. auto.
Qed.

Lemma lsub_mbounds : forall l l', lsub l l' -> lsub (mbounds l) (mbounds l').
Proof.
  unfold lsub. intros. apply lin_mbounds in H0. destruct H0 as [S [c ?]]. apply lin_mbounds. eauto.
Qed.

Section Emp.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).
Variable G: ctx.

Inductive Emp : list typ -> Prop :=
| E_bot : forall l, lin typ_bot l -> Emp l
| E_and : forall l A B, lin (typ_and A B) l -> Emp (A :: B :: l) -> Emp l
| E_or : forall l A B, lin (typ_or A B) l -> Emp (A :: l) -> Emp (B :: l) -> Emp l
| E_sel : forall l z L y S U, lin (typ_sel (avar_f z) L (avar_f y)) l -> prec G z (typ_rcd (dec_typ L S U)) ->
    Emp (open_rec 0 y U :: l) -> Emp l
| E_compl : forall l, mode_top_nm' typing_mode = mode_top_nm_complement -> lin typ_nocap l -> Mut l -> Emp l
with Mut : list typ -> Prop :=
| M_emp : forall l, Emp l -> Mut l
| M_and : forall l A B, lin (typ_and A B) l -> Mut (A :: B :: l) -> Mut l
| M_or : forall l A B, lin (typ_or A B) l -> Mut (A :: l) -> Mut (B :: l) -> Mut l
| M_sel : forall l z L y S U, lin (typ_sel (avar_f z) L (avar_f y)) l -> prec G z (typ_rcd (dec_typ L S U)) ->
    Mut (open_rec 0 y U :: l) -> Mut l
| M_decl : forall l L, (forall z, z \notin L -> Emp (lmap (open_rec 0 z) (mbounds l))) -> Mut l.

Scheme Emp_mut := Induction for Emp Sort Prop with Mut_mut := Induction for Mut Sort Prop.
Combined Scheme Emp_Mut_ind from Emp_mut, Mut_mut.

Lemma Emp_mono_all : (forall l, Emp l -> forall l', lsub l l' -> Emp l') /\
                     (forall l, Mut l -> forall l', lsub l l' -> Mut l').
Proof.
  apply Emp_Mut_ind; intros.
  - apply E_bot; auto.
  - apply E_and with (A := A) (B := B); auto. apply H. apply lsub_cons. apply lsub_cons. auto.
  - apply E_or with (A := A) (B := B); auto; [apply H | apply H0]; apply lsub_cons; auto.
  - apply E_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. apply lsub_cons. auto.
  - apply E_compl; auto.
  - apply M_emp; auto.
  - apply M_and with (A := A) (B := B); auto. apply H. apply lsub_cons. apply lsub_cons. auto.
  - apply M_or with (A := A) (B := B); auto; [apply H | apply H0]; apply lsub_cons; auto.
  - apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. apply lsub_cons. auto.
  - apply M_decl with (L := L). intros z Hz. apply (H z Hz). apply lsub_map. apply lsub_mbounds. auto.
Qed.

Lemma Emp_mono : forall l l', Emp l -> lsub l l' -> Emp l'.
Proof. intros. eapply (proj1 Emp_mono_all); eauto. Qed.
Lemma Mut_mono : forall l l', Mut l -> lsub l l' -> Mut l'.
Proof. intros. eapply (proj2 Emp_mono_all); eauto. Qed.

Lemma Emp_nil : ~ Emp nil.
Proof. intro H. inversion H; simpl in *; contradiction. Qed.



Fixpoint lapp (l1 l2: list typ) : list typ := match l1 with nil => l2 | X :: l => X :: lapp l l2 end.

Lemma lin_app : forall X l1 l2, lin X (lapp l1 l2) <-> lin X l1 \/ lin X l2.
Proof. induction l1; simpl; intros; try tauto. rewrite IHl1. tauto. Qed.

Lemma lmap_app : forall f l1 l2, lmap f (lapp l1 l2) = lapp (lmap f l1) (lmap f l2).
Proof. induction l1; simpl; intros; auto. rewrite IHl1. auto. Qed.

Lemma mbounds_cons : forall X l, lsub (mbounds (X :: l)) (lapp (mbounds (X :: nil)) (mbounds l)) /\
                                  lsub (lapp (mbounds (X :: nil)) (mbounds l)) (mbounds (X :: l)).
Proof.
  intros. destruct X; simpl; split; try apply lsub_refl.
  all: destruct d; simpl; try apply lsub_refl; destruct t; simpl; apply lsub_refl.
Qed.

Definition isM (X: typ) := exists c S U, X = typ_rcd (dec_typ (typ_label_refcap c) S U).

Lemma mbounds_nonM : forall X l, ~ isM X -> mbounds (X :: l) = mbounds l.
Proof.
  intros. destruct X; simpl; auto. destruct d; auto. destruct t; auto. exfalso. apply H. unfold isM. eauto.
Qed.

Definition passive (X: typ) :=
  X = typ_top \/ X = typ_nocap /\ mode_top_nm' typing_mode <> mode_top_nm_complement \/
  (exists l S U, X = typ_rcd (dec_typ (typ_label_normal l) S U)) \/
  (exists a S U, X = typ_rcd (dec_fld a S U)) \/ (exists m A B C, X = typ_rcd (dec_met m A B C)) \/
  (exists T, X = typ_bnd T) \/ (exists A B, X = typ_fun A B).

Definition red (X: typ) (l': list typ) :=
  ~ isM X /\
  (passive X \/
   (exists A B, X = typ_and A B /\ lin A l' /\ lin B l') \/
   (exists A B, X = typ_or A B /\ (lin A l' \/ lin B l')) \/
   (exists z L y S U, X = typ_sel (avar_f z) L (avar_f y) /\ prec G z (typ_rcd (dec_typ L S U)) /\
      lin (open_rec 0 y U) l')).

Definition Rel (l l': list typ) :=
  (forall X, lin X l -> lin X l' \/ red X l') /\ lsub (mbounds l) (mbounds l').

Lemma Rel_cons : forall X l l', Rel l l' -> Rel (X :: l) (X :: l').
Proof.
  unfold Rel. intros. destruct H. split.
  - simpl. intros. destruct H1; auto. destruct (H X0 H1); auto. right.
    destruct H2 as [? [? | [[A [B [? [? ?]]]] | [[A [B [? [? | ?]]]] | [z [L [y [S [U [? [? ?]]]]]]]]]]].
    + split; auto.
    + split; auto. right. left. exists A B. simpl. auto.
    + split; auto. right. right. left. exists A B. simpl. auto.
    + split; auto. right. right. left. exists A B. simpl. auto.
    + split; auto. right. right. right. exists z L y S U. simpl. auto.
  - eapply lsub_trans. apply (proj1 (mbounds_cons _ _)). eapply lsub_trans; [ | apply (proj2 (mbounds_cons _ _))].
    unfold lsub in *. intros. apply lin_app in H1. apply lin_app. destruct H1; auto.
Qed.

Context (Hi: inert G).

Lemma mb_in : forall X l, lin X l -> lsub (mbounds (X :: nil)) (mbounds l).
Proof.
  unfold lsub. intros. apply lin_mbounds in H0. destruct H0 as [S [c Hc]]. simpl in Hc.
  destruct Hc as [Hc | []]; subst. apply lin_mbounds. eauto.
Qed.

Lemma mb_cons_sub : forall X l m, lsub (mbounds (X :: nil)) m -> lsub (mbounds l) m -> lsub (mbounds (X :: l)) m.
Proof.
  intros. eapply lsub_trans. apply (proj1 (mbounds_cons _ _)). unfold lsub in *. intros.
  apply lin_app in H1. destruct H1; auto.
Qed.

Lemma passive_not : forall X, passive X ->
  X <> typ_bot /\ (forall A B, X <> typ_and A B) /\ (forall A B, X <> typ_or A B) /\
  (forall z L y, X <> typ_sel z L y) /\ (X = typ_nocap -> mode_top_nm' typing_mode <> mode_top_nm_complement).
Proof.
  unfold passive. intros.
  destruct H as [? | [[? ?] | [[? [? [? ?]]] | [[? [? [? ?]]] | [[? [? [? [? ?]]]] | [[? ?] | [? [? ?]]]]]]]]; subst;
    splits; intros; try discriminate; auto.
Qed.

Lemma red_bot : forall l', ~ red typ_bot l'.
Proof.
  unfold red. intros l' [_ H]. destruct H as [Hp | [[A [B [? _]]] | [[A [B [? _]]] | [z [L [y [S [U [? _]]]]]]]]];
    try discriminate. apply passive_not in Hp. destruct Hp; auto.
Qed.

Lemma red_and : forall A B l', red (typ_and A B) l' -> lin A l' /\ lin B l'.
Proof.
  unfold red. intros A B l' [_ H]. destruct H as [Hp | [[A' [B' [Heq [? ?]]]] | [[A' [B' [? _]]] | [z [L [y [S [U [? _]]]]]]]]];
    try discriminate.
  - apply passive_not in Hp. destruct Hp as [_ [Hp _]]. exfalso. eapply Hp; eauto.
  - inversion Heq; subst; auto.
Qed.

Lemma red_or : forall A B l', red (typ_or A B) l' -> lin A l' \/ lin B l'.
Proof.
  unfold red. intros A B l' [_ H]. destruct H as [Hp | [[A' [B' [? _]]] | [[A' [B' [Heq ?]]] | [z [L [y [S [U [? _]]]]]]]]];
    try discriminate.
  - apply passive_not in Hp. destruct Hp as [_ [_ [Hp _]]]. exfalso. eapply Hp; eauto.
  - inversion Heq; subst; auto.
Qed.

Lemma red_sel : forall z L y l', red (typ_sel (avar_f z) L (avar_f y)) l' ->
  exists S U, prec G z (typ_rcd (dec_typ L S U)) /\ lin (open_rec 0 y U) l'.
Proof.
  unfold red. intros z L y l' [_ H]. destruct H as [Hp | [[A' [B' [? _]]] | [[A' [B' [? _]]] | [z' [L' [y' [S [U [Heq [? ?]]]]]]]]]];
    try discriminate.
  - apply passive_not in Hp. destruct Hp as [_ [_ [_ [Hp _]]]]. exfalso. eapply Hp; eauto.
  - inversion Heq; subst. eauto.
Qed.

Lemma red_nocap : forall l', red typ_nocap l' -> mode_top_nm' typing_mode <> mode_top_nm_complement.
Proof.
  unfold red. intros l' [_ H]. destruct H as [Hp | [[A' [B' [? _]]] | [[A' [B' [? _]]] | [z' [L' [y' [S [U [? _]]]]]]]]];
    try discriminate.
  apply passive_not in Hp. destruct Hp as [_ [_ [_ [_ Hp]]]]. auto.
Qed.


Lemma Rel_lin : forall l l' A, Rel l l' -> lin A l' -> Rel (A :: l) l'.
Proof.
  unfold Rel. intros. destruct H. split.
  - simpl. intros. destruct H2; subst; auto.
  - apply mb_cons_sub; auto. apply mb_in; auto.
Qed.

Lemma Emp_rel_all : (forall l, Emp l -> forall l', Rel l l' -> Emp l') /\
                    (forall l, Mut l -> forall l', Rel l l' -> Mut l').
Proof.
  apply Emp_Mut_ind; intros.
  - destruct H as [H _]. destruct (H _ l0) as [? | Hr].
    + apply E_bot; auto.
    + exfalso. eapply red_bot; eauto.
  - destruct (proj1 H0 _ l0) as [? | Hr].
    + apply E_and with (A := A) (B := B); auto. apply H. apply Rel_cons. apply Rel_cons. auto.
    + apply red_and in Hr. destruct Hr. apply H. apply Rel_lin; auto. apply Rel_lin; auto.
  - destruct (proj1 H1 _ l0) as [? | Hr].
    + apply E_or with (A := A) (B := B); auto; [apply H | apply H0]; apply Rel_cons; auto.
    + apply red_or in Hr. destruct Hr; [apply H | apply H0]; apply Rel_lin; auto.
  - destruct (proj1 H0 _ l0) as [? | Hr].
    + apply E_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. apply Rel_cons. auto.
    + apply red_sel in Hr. destruct Hr as [S' [U' [Hp ?]]].
      pose proof (prec_dec_uniq Hmm Hi p Hp eq_refl) as Heq. inversion Heq; subst.
      apply H. apply Rel_lin; auto.
  - destruct (proj1 H0 _ l0) as [? | Hr].
    + apply E_compl; auto.
    + exfalso. apply red_nocap in Hr. auto.
  - apply M_emp; auto.
  - destruct (proj1 H0 _ l0) as [? | Hr].
    + apply M_and with (A := A) (B := B); auto. apply H. apply Rel_cons. apply Rel_cons. auto.
    + apply red_and in Hr. destruct Hr. apply H. apply Rel_lin; auto. apply Rel_lin; auto.
  - destruct (proj1 H1 _ l0) as [? | Hr].
    + apply M_or with (A := A) (B := B); auto; [apply H | apply H0]; apply Rel_cons; auto.
    + apply red_or in Hr. destruct Hr; [apply H | apply H0]; apply Rel_lin; auto.
  - destruct (proj1 H0 _ l0) as [? | Hr].
    + apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. apply Rel_cons. auto.
    + apply red_sel in Hr. destruct Hr as [S' [U' [Hp ?]]].
      pose proof (prec_dec_uniq Hmm Hi p Hp eq_refl) as Heq. inversion Heq; subst.
      apply H. apply Rel_lin; auto.
  - apply M_decl with (L := L). intros z Hz. eapply Emp_mono. apply (e z Hz).
    apply lsub_map. apply (proj2 H0).
Qed.

Lemma Emp_rel : forall l l', Emp l -> Rel l l' -> Emp l'.
Proof. intros. eapply (proj1 Emp_rel_all); eauto. Qed.
Lemma Mut_rel : forall l l', Mut l -> Rel l l' -> Mut l'.
Proof. intros. eapply (proj2 Emp_rel_all); eauto. Qed.



Lemma passive_nonM : forall X, passive X -> ~ isM X.
Proof.
  unfold passive, isM. intros X Hp [c [S [U ?]]]; subst.
  destruct Hp as [? | [[? ?] | [[? [? [? ?]]] | [[? [? [? ?]]] | [[? [? [? [? ?]]]] | [[? ?] | [? [? ?]]]]]]]];
    discriminate.
Qed.

Lemma Rel_drop : forall X l, red X l -> Rel (X :: l) l.
Proof.
  intros. split.
  - simpl. intros. destruct H0; subst; auto.
  - rewrite mbounds_nonM. apply lsub_refl. apply H.
Qed.

Lemma Emp_drop : forall X l, Emp (X :: l) -> red X l -> Emp l.
Proof. intros. eapply Emp_rel; eauto. apply Rel_drop; auto. Qed.
Lemma Mut_drop : forall X l, Mut (X :: l) -> red X l -> Mut l.
Proof. intros. eapply Mut_rel; eauto. apply Rel_drop; auto. Qed.

Lemma red_passive : forall X l, passive X -> red X l.
Proof. intros. split. apply passive_nonM; auto. left; auto. Qed.

Lemma Rel_weak : forall l l', lsub l l' -> Rel l l'.
Proof. intros. split. intros. left. auto. apply lsub_mbounds. auto. Qed.

Lemma Emp_and_inv : forall A B l, Emp (typ_and A B :: l) -> Emp (A :: B :: l).
Proof.
  intros. eapply Emp_rel; eauto. split.
  - simpl. intros. destruct H0 as [? | ?]; subst; auto. right. split.
    + intros [c [S [U ?]]]; discriminate.
    + right. left. exists A B. simpl. auto.
  - change (mbounds (typ_and A B :: l)) with (mbounds l). apply lsub_mbounds.
    apply lsub_cons_r. apply lsub_cons_r. apply lsub_refl.
Qed.

Ltac relsplit := split; [ simpl; intros X0 HX0; destruct HX0 as [HX0 | HX0]; [subst | auto] | ].

Lemma Rel_or_l : forall A B l, Rel (typ_or A B :: l) (A :: l).
Proof.
  intros. relsplit.
  - right. split. intros [c [S [U ?]]]; discriminate. right. right. left. exists A B. simpl. auto.
  - change (mbounds (typ_or A B :: l)) with (mbounds l). apply lsub_mbounds. apply lsub_cons_r. apply lsub_refl.
Qed.

Lemma Rel_or_r : forall A B l, Rel (typ_or A B :: l) (B :: l).
Proof.
  intros. relsplit.
  - right. split. intros [c [S [U ?]]]; discriminate. right. right. left. exists A B. simpl. auto.
  - change (mbounds (typ_or A B :: l)) with (mbounds l). apply lsub_mbounds. apply lsub_cons_r. apply lsub_refl.
Qed.

Lemma Rel_and : forall A B l, Rel (typ_and A B :: l) (A :: B :: l).
Proof.
  intros. relsplit.
  - right. split. intros [c [S [U ?]]]; discriminate. right. left. exists A B. simpl. auto.
  - change (mbounds (typ_and A B :: l)) with (mbounds l). apply lsub_mbounds.
    apply lsub_cons_r. apply lsub_cons_r. apply lsub_refl.
Qed.

Lemma Rel_sel : forall z L y S U l, prec G z (typ_rcd (dec_typ L S U)) ->
  Rel (typ_sel (avar_f z) L (avar_f y) :: l) (open_rec 0 y U :: l).
Proof.
  intros. relsplit.
  - right. split. intros [c [S' [U' ?]]]; discriminate. right. right. right. exists z L y S U. simpl. auto.
  - change (mbounds (typ_sel (avar_f z) L (avar_f y) :: l)) with (mbounds l). apply lsub_mbounds.
    apply lsub_cons_r. apply lsub_refl.
Qed.

Lemma Rel_passive : forall X l, passive X -> Rel (X :: l) l.
Proof. intros. apply Rel_drop. apply red_passive; auto. Qed.

Lemma lsub_swap : forall X Y l, lsub (X :: Y :: l) (Y :: X :: l).
Proof. unfold lsub. simpl. intros. tauto. Qed.

Lemma lsub_contr : forall X l, lsub (X :: X :: l) (X :: l).
Proof. unfold lsub. simpl. intros. tauto. Qed.

Lemma Emp_swap : forall X Y l, Emp (X :: Y :: l) -> Emp (Y :: X :: l).
Proof. intros. eapply Emp_mono; eauto. apply lsub_swap. Qed.
Lemma Mut_swap : forall X Y l, Mut (X :: Y :: l) -> Mut (Y :: X :: l).
Proof. intros. eapply Mut_mono; eauto. apply lsub_swap. Qed.
Lemma Emp_contr : forall X l, Emp (X :: X :: l) -> Emp (X :: l).
Proof. intros. eapply Emp_mono; eauto. apply lsub_contr. Qed.
Lemma Mut_contr : forall X l, Mut (X :: X :: l) -> Mut (X :: l).
Proof. intros. eapply Mut_mono; eauto. apply lsub_contr. Qed.
Lemma Emp_weak : forall X l, Emp l -> Emp (X :: l).
Proof. intros. eapply Emp_mono; eauto. apply lsub_cons_r. apply lsub_refl. Qed.
Lemma Mut_weak : forall X l, Mut l -> Mut (X :: l).
Proof. intros. eapply Mut_mono; eauto. apply lsub_cons_r. apply lsub_refl. Qed.

(* replacement of the mutability bounds *)
Definition MRB (m m': list typ) :=
  forall z Γ, Emp (lapp (lmap (open_rec 0 z) m) Γ) -> Emp (lapp (lmap (open_rec 0 z) m') Γ).

Lemma lsub_app_comm : forall l1 l2, lsub (lapp l1 l2) (lapp l2 l1).
Proof. unfold lsub. intros. apply lin_app. apply lin_app in H. tauto. Qed.

Lemma Emp_app_comm : forall l1 l2, Emp (lapp l1 l2) -> Emp (lapp l2 l1).
Proof. intros. eapply Emp_mono; eauto. apply lsub_app_comm. Qed.

Lemma mbounds_app : forall l1 l2, mbounds (lapp l1 l2) = lapp (mbounds l1) (mbounds l2).
Proof.
  induction l1; simpl; intros; auto. rewrite IHl1.
  destruct a; auto. destruct d; auto. destruct t; auto.
Qed.

Lemma MR_mono : forall m m' l1 l2, MRB m m' -> lsub m l1 -> lsub l2 m' -> MRB l1 l2 -> True.
Proof. auto. Qed.

Definition nonM_sub (l l': list typ) := forall X, lin X l -> ~ isM X -> lin X l'.

Lemma lapp_nil : forall l, lapp l nil = l.
Proof. induction l; simpl; auto. rewrite IHl; auto. Qed.

Lemma lapp_assoc : forall l1 l2 l3, lapp (lapp l1 l2) l3 = lapp l1 (lapp l2 l3).
Proof. induction l1; simpl; intros; auto. rewrite IHl1; auto. Qed.

Lemma MR_app : forall k m m', MRB m m' -> MRB (lapp k m) (lapp k m').
Proof.
  unfold MRB. intros. rewrite lmap_app, lapp_assoc in *.
  apply Emp_app_comm. rewrite lapp_assoc. apply H.
  apply Emp_app_comm in H0. rewrite lapp_assoc in H0. auto.
Qed.

Lemma nonM_sub_cons : forall X l l', nonM_sub l l' -> nonM_sub (X :: l) (X :: l').
Proof. unfold nonM_sub. simpl. intros. destruct H0; auto. Qed.

Lemma Emp_Mrep_all : (forall l, Emp l -> forall l', nonM_sub l l' -> MRB (mbounds l) (mbounds l') -> Emp l') /\
                     (forall l, Mut l -> forall l', nonM_sub l l' -> MRB (mbounds l) (mbounds l') -> Mut l').
Proof.
  apply Emp_Mut_ind; intros.
  - apply E_bot. apply H; auto. intros [c [S [U ?]]]; discriminate.
  - apply E_and with (A := A) (B := B).
    + apply H0; auto. intros [c [S [U ?]]]; discriminate.
    + apply H. apply nonM_sub_cons. apply nonM_sub_cons. auto.
      change (A :: B :: l) with (lapp (A :: B :: nil) l). change (A :: B :: l') with (lapp (A :: B :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
  - apply E_or with (A := A) (B := B).
    + apply H1; auto. intros [c [S [U ?]]]; discriminate.
    + apply H. apply nonM_sub_cons; auto.
      change (A :: l) with (lapp (A :: nil) l). change (A :: l') with (lapp (A :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
    + apply H0. apply nonM_sub_cons; auto.
      change (B :: l) with (lapp (B :: nil) l). change (B :: l') with (lapp (B :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
  - apply E_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto.
    + apply H0; auto. intros [c [S' [U' ?]]]; discriminate.
    + apply H. apply nonM_sub_cons; auto.
      change (open_rec 0 y U :: l) with (lapp (open_rec 0 y U :: nil) l).
      change (open_rec 0 y U :: l') with (lapp (open_rec 0 y U :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
  - apply E_compl; auto. apply H0; auto. intros [c [S [U ?]]]; discriminate.
  - apply M_emp; auto.
  - apply M_and with (A := A) (B := B).
    + apply H0; auto. intros [c [S [U ?]]]; discriminate.
    + apply H. apply nonM_sub_cons. apply nonM_sub_cons. auto.
      change (A :: B :: l) with (lapp (A :: B :: nil) l). change (A :: B :: l') with (lapp (A :: B :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
  - apply M_or with (A := A) (B := B).
    + apply H1; auto. intros [c [S [U ?]]]; discriminate.
    + apply H. apply nonM_sub_cons; auto.
      change (A :: l) with (lapp (A :: nil) l). change (A :: l') with (lapp (A :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
    + apply H0. apply nonM_sub_cons; auto.
      change (B :: l) with (lapp (B :: nil) l). change (B :: l') with (lapp (B :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
  - apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto.
    + apply H0; auto. intros [c [S' [U' ?]]]; discriminate.
    + apply H. apply nonM_sub_cons; auto.
      change (open_rec 0 y U :: l) with (lapp (open_rec 0 y U :: nil) l).
      change (open_rec 0 y U :: l') with (lapp (open_rec 0 y U :: nil) l').
      rewrite !mbounds_app. apply MR_app; auto.
  - apply M_decl with (L := L). intros z Hz. rewrite <- (lapp_nil (lmap _ (mbounds l'))).
    apply H1. rewrite lapp_nil. auto.
Qed.

Lemma Emp_Mrep : forall l l', Emp l -> nonM_sub l l' -> MRB (mbounds l) (mbounds l') -> Emp l'.
Proof. intros. eapply (proj1 Emp_Mrep_all); eauto. Qed.
Lemma Mut_Mrep : forall l l', Mut l -> nonM_sub l l' -> MRB (mbounds l) (mbounds l') -> Mut l'.
Proof. intros. eapply (proj2 Emp_Mrep_all); eauto. Qed.



Lemma nocap_rm_all : (forall l, Emp l -> forall l', (forall X, lin X l -> X = typ_nocap \/ lin X l') -> Mut l') /\
                     (forall l, Mut l -> forall l', (forall X, lin X l -> X = typ_nocap \/ lin X l') -> Mut l').
Proof.
  apply Emp_Mut_ind; intros.
  - apply M_emp. apply E_bot. destruct (H _ l0); auto. discriminate.
  - destruct (H0 _ l0) as [? | ?]; [discriminate | ].
    apply M_and with (A := A) (B := B); auto. apply H. simpl. intros X [? | [? | ?]]; subst; auto.
    destruct (H0 _ H2); auto.
  - destruct (H1 _ l0) as [? | ?]; [discriminate | ].
    apply M_or with (A := A) (B := B); auto; [apply H | apply H0]; simpl; intros X [? | ?]; subst; auto;
      destruct (H1 _ H3); auto.
  - destruct (H0 _ l0) as [? | ?]; [discriminate | ].
    apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. simpl. intros X [? | ?]; subst; auto.
    destruct (H0 _ H2); auto.
  - auto.
  - auto.
  - destruct (H0 _ l0) as [? | ?]; [discriminate | ].
    apply M_and with (A := A) (B := B); auto. apply H. simpl. intros X [? | [? | ?]]; subst; auto.
    destruct (H0 _ H2); auto.
  - destruct (H1 _ l0) as [? | ?]; [discriminate | ].
    apply M_or with (A := A) (B := B); auto; [apply H | apply H0]; simpl; intros X [? | ?]; subst; auto;
      destruct (H1 _ H3); auto.
  - destruct (H0 _ l0) as [? | ?]; [discriminate | ].
    apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. simpl. intros X [? | ?]; subst; auto.
    destruct (H0 _ H2); auto.
  - apply M_decl with (L := L). intros z Hz. eapply Emp_mono. apply (e z Hz). apply lsub_map.
    unfold lsub. intros. apply lin_mbounds in H1. destruct H1 as [S [c ?]]. apply lin_mbounds.
    exists S c. destruct (H0 _ H1); auto. discriminate.
Qed.

Lemma Emp_nocap_Mut : forall l, Emp (typ_nocap :: l) -> Mut l.
Proof. intros. eapply (proj1 nocap_rm_all); eauto. simpl. intros X [? | ?]; auto. Qed.
Lemma Mut_nocap_Mut : forall l, Mut (typ_nocap :: l) -> Mut l.
Proof. intros. eapply (proj2 nocap_rm_all); eauto. simpl. intros X [? | ?]; auto. Qed.

Lemma cut_mut : mode_top_nm' typing_mode = mode_top_nm_complement ->
  forall l1, Emp l1 -> forall l, (forall X, lin X l1 -> X = typ_mut_marker typ_bot \/ lin X l) -> Mut l -> Emp l.
Proof.
  intros Hc l1 H. induction H using Emp_mut with (P0 := fun _ _ => True); try (intros l' Hs Hm); auto.
  - destruct (Hs _ l0); [discriminate | ]. apply E_bot; auto.
  - destruct (Hs _ l0) as [? | ?]; [discriminate | ].
    apply E_and with (A := A) (B := B); auto. apply IHEmp; [ | apply Mut_weak; apply Mut_weak; auto].
    simpl. intros X [? | [? | ?]]; subst; auto. destruct (Hs _ H1); auto.
  - destruct (Hs _ l0) as [? | ?]; [discriminate | ].
    apply E_or with (A := A) (B := B); auto; [apply IHEmp1 | apply IHEmp2]; try (apply Mut_weak; auto);
      simpl; intros X [? | ?]; subst; auto; destruct (Hs _ H2); auto.
  - destruct (Hs _ l0) as [? | ?]; [discriminate | ].
    apply E_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply IHEmp; [ | apply Mut_weak; auto].
    simpl. intros X [? | ?]; subst; auto. destruct (Hs _ H1); auto.
  - destruct (Hs _ l0) as [? | ?]; [discriminate | ]. apply E_compl; auto.
Qed.



Definition Qrel (e: env var) (l l': list typ) := forall Y, lin Y l -> exists X, lin X l' /\ e ⊢ Y ≈ X.

Lemma Qrel_cons : forall e Y X l l', e ⊢ Y ≈ X -> Qrel e l l' -> Qrel e (Y :: l) (X :: l').
Proof.
  unfold Qrel. simpl. intros. destruct H1; subst.
  - exists X. auto.
  - destruct (H0 _ H1) as [X' [? ?]]. exists X'. auto.
Qed.

Lemma Qrel_mbounds : forall e l l' z, Qrel e l l' -> Qrel e (lmap (open_rec 0 z) (mbounds l)) (lmap (open_rec 0 z) (mbounds l')).
Proof.
  unfold Qrel. intros. apply lin_map_inv in H0. destruct H0 as [U [HU ?]]; subst.
  apply lin_mbounds in HU. destruct HU as [S [c HU]].
  destruct (H _ HU) as [X [HX Hq]]. destruct (tyq_inv_rcd_typ Hq) as [S' [U' [? [? ?]]]]; subst.
  exists (open_rec 0 z U'). split; auto. apply lin_map. apply lin_mbounds. eauto.
Qed.

Lemma Emp_tyq_all : forall e, renv_corr G e ->
  (forall l, Emp l -> forall l', Qrel e l l' -> Emp l') /\ (forall l, Mut l -> forall l', Qrel e l l' -> Mut l').
Proof.
  intros e Hr. apply Emp_Mut_ind; intros.
  - destruct (H _ l0) as [X [? Hq]]. apply tyq_inv_nulary in Hq; [subst | constructor]. apply E_bot; auto.
  - destruct (H0 _ l0) as [X [? Hq]]. destruct (tyq_inv_and Hq) as [A' [B' [? [? ?]]]]; subst.
    apply E_and with (A := A') (B := B'); auto. apply H. apply Qrel_cons; auto. apply Qrel_cons; auto.
  - destruct (H1 _ l0) as [X [? Hq]]. destruct (tyq_inv_or Hq) as [A' [B' [? [? ?]]]]; subst.
    apply E_or with (A := A') (B := B'); auto; [apply H | apply H0]; apply Qrel_cons; auto.
  - destruct (H0 _ l0) as [X [? Hq]]. destruct (tyq_inv_sel Hq) as [? | [l1 [z' [? [? Hz]]]]]; subst.
    + apply E_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. apply Qrel_cons; auto.
      apply tyq_typ_refl.
    + destruct (prec_corr Hmm Hi Hr Hz p (prec_normal_record Hmm Hi p)) as [D' [Hp' [Hq' _]]].
      destruct (tyq_inv_rcd_typ Hq') as [S' [U' [Heq [? ?]]]]. rewrite Heq in Hp'.
      apply E_sel with (z := z') (L := typ_label_normal l1) (y := y) (S := S') (U := U'); auto.
      apply H. apply Qrel_cons; auto.
  - destruct (H0 _ l0) as [X [? Hq]]. apply tyq_inv_nulary in Hq; [subst | constructor]. apply E_compl; auto.
  - apply M_emp; auto.
  - destruct (H0 _ l0) as [X [? Hq]]. destruct (tyq_inv_and Hq) as [A' [B' [? [? ?]]]]; subst.
    apply M_and with (A := A') (B := B'); auto. apply H. apply Qrel_cons; auto. apply Qrel_cons; auto.
  - destruct (H1 _ l0) as [X [? Hq]]. destruct (tyq_inv_or Hq) as [A' [B' [? [? ?]]]]; subst.
    apply M_or with (A := A') (B := B'); auto; [apply H | apply H0]; apply Qrel_cons; auto.
  - destruct (H0 _ l0) as [X [? Hq]]. destruct (tyq_inv_sel Hq) as [? | [l1 [z' [? [? Hz]]]]]; subst.
    + apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto. apply H. apply Qrel_cons; auto.
      apply tyq_typ_refl.
    + destruct (prec_corr Hmm Hi Hr Hz p (prec_normal_record Hmm Hi p)) as [D' [Hp' [Hq' _]]].
      destruct (tyq_inv_rcd_typ Hq') as [S' [U' [Heq [? ?]]]]. rewrite Heq in Hp'.
      apply M_sel with (z := z') (L := typ_label_normal l1) (y := y) (S := S') (U := U'); auto.
      apply H. apply Qrel_cons; auto.
  - apply M_decl with (L := L). intros z Hz. apply (H z Hz). apply Qrel_mbounds; auto.
Qed.



Fixpoint conj (l: list typ) : typ := match l with nil => typ_top | X :: l' => typ_and X (conj l') end.

Lemma conj_in : forall e X l, lin X l -> G ⁏ e ⊢ conj l <: X.
Proof.
  induction l; simpl; intros; try contradiction. destruct H; subst.
  - apply subtyp_and11.
  - eapply subtyp_trans; [apply subtyp_and12 | auto].
Qed.

Lemma conj_open : forall z m, open_rec 0 z (conj m) = conj (lmap (open_rec 0 z) m).
Proof. induction m; simpl; auto. rewrite <- IHm. auto. Qed.

Lemma sub_comm : forall e A B, G ⁏ e ⊢ typ_and A B <: typ_and B A.
Proof. intros. apply subtyp_and2. apply subtyp_and12. apply subtyp_and11. Qed.

Lemma conj_mbounds : forall e l, mbounds l <> nil ->
  G ⁏ e ⊢ conj l <: typ_rcd (dec_typ M typ_bot (conj (mbounds l))).
Proof.
  induction l; simpl; intros; try congruence.
  destruct a; try (eapply subtyp_trans; [apply subtyp_and12 | apply IHl; auto]; fail).
  destruct d; try (eapply subtyp_trans; [apply subtyp_and12 | apply IHl; auto]; fail).
  destruct t; try (eapply subtyp_trans; [apply subtyp_and12 | apply IHl; auto]; fail).
  destruct t. simpl.
  assert (Hx: G ⁏ e ⊢ typ_rcd (dec_typ M t0 t1) <: typ_rcd (dec_typ M typ_bot t1)).
  { apply subtyp_typ; intros; simpl; [apply subtyp_bot | apply subtyp_refl]. }
  destruct (mbounds l) eqn:Hm.
  - simpl. eapply subtyp_trans. apply subtyp_and11. eapply subtyp_trans. apply Hx.
    apply subtyp_typ; intros; simpl. apply subtyp_refl. apply subtyp_and2. apply subtyp_refl. apply subtyp_top.
  - specialize (IHl ltac:(congruence)). simpl in IHl.
    eapply subtyp_trans. apply subtyp_and2. eapply subtyp_trans. apply subtyp_and11. apply Hx.
    eapply subtyp_trans. apply subtyp_and12. apply IHl.
    eapply subtyp_trans. apply subtyp_typ_and. apply subtyp_typ; intros; simpl.
    + apply subtyp_or11.
    + apply subtyp_refl.
Qed.

Lemma Emp_sound_all : forall e,
  (forall l, Emp l -> G ⁏ e ⊢ conj l <: typ_bot) /\ (forall l, Mut l -> G ⁏ e ⊢ conj l <: typ_mut_marker typ_bot).
Proof.
  intros e. apply Emp_Mut_ind; intros; simpl in *.
  - apply conj_in; auto.
  - eapply subtyp_trans; [ | apply H]. pose proof (@conj_in e _ _ l0).
    apply subtyp_and2. eapply subtyp_trans; eauto. apply subtyp_and11.
    apply subtyp_and2. eapply subtyp_trans; eauto. apply subtyp_and12. apply subtyp_refl.
  - pose proof (@conj_in e _ _ l0).
    eapply subtyp_trans. apply subtyp_and2. apply subtyp_refl. apply H1.
    eapply subtyp_trans. apply subtyp_dist. apply subtyp_or2.
    + eapply subtyp_trans; [apply sub_comm | auto].
    + eapply subtyp_trans; [apply sub_comm | auto].
  - pose proof (@conj_in e _ _ l0).
    eapply subtyp_trans; [ | apply H]. apply subtyp_and2; [ | apply subtyp_refl].
    eapply subtyp_trans; eauto. eapply subtyp_sel1. eapply prec_typing; eauto.
  - pose proof (@conj_in e _ _ l0). eapply subtyp_trans; [ | apply subtyp_nocap_mut_bot; auto].
    apply subtyp_and2; auto.
  - eapply subtyp_trans; eauto. apply subtyp_bot.
  - eapply subtyp_trans; [ | apply H]. pose proof (@conj_in e _ _ l0).
    apply subtyp_and2. eapply subtyp_trans; eauto. apply subtyp_and11.
    apply subtyp_and2. eapply subtyp_trans; eauto. apply subtyp_and12. apply subtyp_refl.
  - pose proof (@conj_in e _ _ l0).
    eapply subtyp_trans. apply subtyp_and2. apply subtyp_refl. apply H1.
    eapply subtyp_trans. apply subtyp_dist. apply subtyp_or2.
    + eapply subtyp_trans; [apply sub_comm | auto].
    + eapply subtyp_trans; [apply sub_comm | auto].
  - pose proof (@conj_in e _ _ l0).
    eapply subtyp_trans; [ | apply H]. apply subtyp_and2; [ | apply subtyp_refl].
    eapply subtyp_trans; eauto. eapply subtyp_sel1. eapply prec_typing; eauto.
  - destruct (mbounds l) eqn:Hm.
    + exfalso. destruct (var_fresh L) as [z Hz]. specialize (e0 z Hz). simpl in e0. eapply Emp_nil; eauto.
    + eapply subtyp_trans. apply conj_mbounds. rewrite Hm. congruence. rewrite Hm.
      apply subtyp_typ; intros x; simpl; [apply subtyp_refl | ].
      pick_x0 (L \u ctx_vars G \u env_vars e \u fv (conj (t :: l0))) x0.
      assert (G ⁏ e ⊢ open_rec 0 x0 (conj (t :: l0)) <: typ_bot).
      { rewrite conj_open. apply H. auto. }
      assert (HB (upd (fun v => v) x0 x) G G e).
      { apply HB_upd; auto. apply HB_id. apply ce_refl. }
      assert (HE (upd (fun v => v) x0 x) e e).
      { apply HE_upd; auto. apply HE_id. apply env_ext_refl. }
      pose proof (morph_sub H0 H1 H2).
      rewrite rn_open_typ, upd_eq, rn_typ_upd_notin, rn_id_typ in H3 by auto.
      change (G ⁏ e ⊢ open_rec 0 x (conj (t :: l0)) <: typ_bot). exact H3.
Qed.



Lemma passive_top : passive typ_top.
Proof. left. auto. Qed.
Lemma passive_fld : forall a S U, passive (typ_rcd (dec_fld a S U)).
Proof. intros. right. right. right. left. eauto. Qed.
Lemma passive_met : forall m A B C, passive (typ_rcd (dec_met m A B C)).
Proof. intros. right. right. right. right. left. eauto 6. Qed.
Lemma passive_typ : forall l S U, passive (typ_rcd (dec_typ (typ_label_normal l) S U)).
Proof. intros. right. right. left. eauto. Qed.
Lemma passive_bnd : forall T, passive (typ_bnd T).
Proof. intros. right. right. right. right. right. left. eauto. Qed.
Lemma passive_nocap : mode_top_nm' typing_mode <> mode_top_nm_complement -> passive typ_nocap.
Proof. intros. right. left. auto. Qed.

Lemma EM_drop : forall X l, passive X -> (Emp (X :: l) -> Emp l) /\ (Mut (X :: l) -> Mut l).
Proof. intros. split; intros; [eapply Emp_rel | eapply Mut_rel]; eauto; apply Rel_passive; auto. Qed.

Lemma EM_weak_passive : forall X Y l, passive Y -> (Emp (Y :: l) -> Emp (X :: l)) /\ (Mut (Y :: l) -> Mut (X :: l)).
Proof.
  intros. split; intros.
  - apply Emp_weak. eapply EM_drop; eauto.
  - apply Mut_weak. eapply EM_drop; eauto.
Qed.

Lemma Emp_Mrep1 : forall Y X l, isM Y -> isM X ->
  (forall z Γ, Emp (open_rec 0 z (match Y with typ_rcd (dec_typ _ _ U) => U | _ => typ_top end) :: Γ) ->
               Emp (open_rec 0 z (match X with typ_rcd (dec_typ _ _ U) => U | _ => typ_top end) :: Γ)) ->
  (Emp (Y :: l) -> Emp (X :: l)) /\ (Mut (Y :: l) -> Mut (X :: l)).
Proof.
  intros Y X l [c [S [U HY]]] [c' [S' [U' HX]]] Hrep; subst. destruct c, c'. simpl in Hrep.
  assert (Hn: nonM_sub (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S U) :: l)
                       (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S' U') :: l)).
  { unfold nonM_sub. simpl. intros X0 HX0 HnM. destruct HX0; subst; auto. exfalso. apply HnM. unfold isM. eauto. }
  assert (Hm: MRB (mbounds (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S U) :: l))
                 (mbounds (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S' U') :: l))).
  { unfold MRB. simpl. intros. auto. }
  split; intros; [eapply Emp_Mrep | eapply Mut_Mrep]; eauto.
Qed.

Context (e: env var) (Hr: renv_corr G e).

Lemma EM_tsub : forall X Y, tsub G e X Y -> forall l, (Emp (Y :: l) -> Emp (X :: l)) /\ (Mut (Y :: l) -> Mut (X :: l)).
Proof.
  induction 1; intros l.
  - apply EM_weak_passive. apply passive_top.
  - split; intros. apply E_bot. simpl; auto. apply M_emp. apply E_bot. simpl; auto.
  - auto.
  - split; intros; apply IHtsub1; apply IHtsub2; auto.
  - split; intros.
    + apply E_and with (A := T) (B := U). simpl; auto. eapply Emp_mono; eauto. unfold lsub; simpl; tauto.
    + apply M_and with (A := T) (B := U). simpl; auto. eapply Mut_mono; eauto. unfold lsub; simpl; tauto.
  - split; intros.
    + apply E_and with (A := T) (B := U). simpl; auto. eapply Emp_mono; eauto. unfold lsub; simpl; tauto.
    + apply M_and with (A := T) (B := U). simpl; auto. eapply Mut_mono; eauto. unfold lsub; simpl; tauto.
  - split; intros.
    + eapply Emp_rel in H1; [ | apply Rel_and]. apply (IHtsub1 (U :: l)) in H1. apply Emp_swap in H1.
      apply (IHtsub2 (S :: l)) in H1. apply Emp_contr. auto.
    + eapply Mut_rel in H1; [ | apply Rel_and]. apply (IHtsub1 (U :: l)) in H1. apply Mut_swap in H1.
      apply (IHtsub2 (S :: l)) in H1. apply Mut_contr. auto.
  - split; intros; [eapply Emp_rel | eapply Mut_rel]; eauto; apply Rel_or_l.
  - split; intros; [eapply Emp_rel | eapply Mut_rel]; eauto; apply Rel_or_r.
  - split; intros.
    + apply E_or with (A := S) (B := U). simpl; auto.
      * eapply Emp_mono. apply (IHtsub1 l); eauto. unfold lsub; simpl; tauto.
      * eapply Emp_mono. apply (IHtsub2 l); eauto. unfold lsub; simpl; tauto.
    + apply M_or with (A := S) (B := U). simpl; auto.
      * eapply Mut_mono. apply (IHtsub1 l); eauto. unfold lsub; simpl; tauto.
      * eapply Mut_mono. apply (IHtsub2 l); eauto. unfold lsub; simpl; tauto.
  - apply EM_weak_passive. apply passive_fld.
  - destruct A as [n | c].
    + apply EM_weak_passive. apply passive_typ.
    + apply Emp_Mrep1; try (unfold isM; eauto). intros. apply (proj1 (H2 z Γ)). auto.
  - destruct (prec_typ_shape Hmm Hi H); subst.
    + split; intros; [eapply Emp_rel | eapply Mut_rel]; eauto; eapply Rel_sel; eauto.
    + simpl. split; intros. apply E_bot. simpl; auto. apply M_emp. apply E_bot. simpl; auto.
  - split; intros.
    + apply E_sel with (z := x) (L := A) (y := y) (S := S) (U := T); simpl; auto.
      eapply Emp_mono; eauto. unfold lsub; simpl; tauto.
    + apply M_sel with (z := x) (L := A) (y := y) (S := S) (U := T); simpl; auto.
      eapply Mut_mono; eauto. unfold lsub; simpl; tauto.
  - apply EM_weak_passive. apply passive_met.
  - split; intros.
    + eapply (proj1 (Emp_tyq_all Hr)); eauto. apply Qrel_cons. apply tyq_typ_sym; auto.
      unfold Qrel. intros. exists Y. split; auto. apply tyq_typ_refl.
    + eapply (proj2 (Emp_tyq_all Hr)); eauto. apply Qrel_cons. apply tyq_typ_sym; auto.
      unfold Qrel. intros. exists Y. split; auto. apply tyq_typ_refl.
  - destruct A as [n | c].
    + apply EM_weak_passive. apply passive_typ.
    + destruct c. split; intros.
      * apply E_and with (A := typ_rcd (dec_typ M S1 T1)) (B := typ_rcd (dec_typ M S2 T2)). simpl; auto.
        eapply Emp_Mrep; eauto.
        -- unfold nonM_sub. simpl. intros X [? | ?]; subst; auto. intros Hc. exfalso. apply Hc. unfold isM; eauto.
        -- unfold MRB. simpl. intros. eapply Emp_rel; eauto. apply Rel_and.
      * apply M_and with (A := typ_rcd (dec_typ M S1 T1)) (B := typ_rcd (dec_typ M S2 T2)). simpl; auto.
        eapply Mut_Mrep; eauto.
        -- unfold nonM_sub. simpl. intros X [? | ?]; subst; auto. intros Hc. exfalso. apply Hc. unfold isM; eauto.
        -- unfold MRB. simpl. intros. eapply Emp_rel; eauto. apply Rel_and.
  - split; intros.
    + assert (H1: Emp (typ_and T1 T2 :: l)) by (eapply Emp_rel; [apply H | apply Rel_or_l]).
      assert (H2: Emp (typ_and T1 T3 :: l)) by (eapply Emp_rel; [apply H | apply Rel_or_r]).
      eapply Emp_rel in H1; [ | apply Rel_and]. eapply Emp_rel in H2; [ | apply Rel_and].
      apply E_and with (A := T1) (B := typ_or T2 T3). simpl; auto.
      apply E_or with (A := T2) (B := T3). simpl; auto.
      * eapply Emp_mono; [apply H1 | unfold lsub; simpl; tauto].
      * eapply Emp_mono; [apply H2 | unfold lsub; simpl; tauto].
    + assert (H1: Mut (typ_and T1 T2 :: l)) by (eapply Mut_rel; [apply H | apply Rel_or_l]).
      assert (H2: Mut (typ_and T1 T3 :: l)) by (eapply Mut_rel; [apply H | apply Rel_or_r]).
      eapply Mut_rel in H1; [ | apply Rel_and]. eapply Mut_rel in H2; [ | apply Rel_and].
      apply M_and with (A := T1) (B := typ_or T2 T3). simpl; auto.
      apply M_or with (A := T2) (B := T3). simpl; auto.
      * eapply Mut_mono; [apply H1 | unfold lsub; simpl; tauto].
      * eapply Mut_mono; [apply H2 | unfold lsub; simpl; tauto].
  - apply EM_weak_passive. apply passive_bnd.
  - apply EM_weak_passive. apply passive_typ.
  - apply EM_weak_passive. apply passive_fld.
  - apply EM_weak_passive. apply passive_met.
  - assert (Hp: passive typ_nocap) by (apply passive_nocap; congruence).
    split; intros.
    + apply Emp_weak. eapply EM_drop; eauto. eapply Emp_rel; eauto. apply Rel_or_l.
    + apply Mut_weak. eapply EM_drop; eauto. eapply Mut_rel; eauto. apply Rel_or_l.
  - split; intros.
    + apply Emp_weak. eapply (@cut_mut H (typ_mut_marker typ_bot :: l));
        [eapply Emp_rel; [apply H0 | apply Rel_or_r] | simpl; intros X [? | ?]; auto
        | apply Emp_nocap_Mut; eapply Emp_rel; [apply H0 | apply Rel_or_l]].
    + apply Mut_weak. apply Mut_nocap_Mut. eapply Mut_rel; eauto. apply Rel_or_l.
  - assert (Emp (typ_and typ_nocap (typ_mut_marker typ_bot) :: l)).
    { apply E_and with (A := typ_nocap) (B := typ_mut_marker typ_bot). simpl; auto.
      apply E_compl; auto. simpl; auto. apply M_decl with (L := \{}). intros. simpl. apply E_bot. simpl. auto. }
    split; intros; auto. apply M_emp; auto.
  - assert (Hm: MRB (mbounds (typ_mut_marker typ_top :: l)) (mbounds l)).
    { unfold MRB. simpl. intros. eapply EM_drop; eauto. apply passive_top. }
    assert (Hn: nonM_sub (typ_mut_marker typ_top :: l) l).
    { unfold nonM_sub. simpl. intros X [? | ?] Hc; subst; auto. exfalso. apply Hc. unfold isM; eauto. }
    split; intros; [apply Emp_weak; eapply Emp_Mrep | apply Mut_weak; eapply Mut_Mrep]; eauto.
Qed.

End Emp.

Lemma fv_open_avar : forall k y (a: avar) x, x \in fv (open_rec k y a) -> x \in fv a \/ x = y.
Proof. intros. destruct a; simpl in *; repeat case_if; simpl in *; rewrite ?in_singleton in *; auto;
  rewrite in_empty in H; contradiction. Qed.

Lemma fv_open_all : forall y x,
  (forall (T: typ) k, x \in fv (open_rec k y T) -> x \in fv T \/ x = y) /\
  (forall D k, x \in fv_dec (open_rec_dec k y D) -> x \in fv_dec D \/ x = y).
Proof.
  intros y x. apply typ_dec_mutind; intros; simpl in *; repeat rewrite in_union in *; auto;
  repeat match goal with
         | H: _ \/ _ |- _ => destruct H
         | H: x \in fv (open_rec _ _ (_: avar)) |- _ => apply fv_open_avar in H
         | IH: forall k, x \in fv (open_rec k y ?T) -> _, H: x \in fv_typ (open_rec_typ _ y ?T) |- _ =>
             apply IH in H
         | IH: forall k, x \in fv (open_rec k y ?T) -> _, H: x \in fv (open_rec _ y ?T) |- _ =>
             apply IH in H
         | IH: forall k, x \in fv_dec (open_rec_dec k y ?D) -> _, H: x \in fv_dec (open_rec_dec _ y ?D) |- _ =>
             apply IH in H
         end; tauto.
Qed.

Lemma fv_open_typ : forall (T: typ) k y x, x \in fv (open_rec k y T) -> x \in fv T \/ x = y.
Proof. intros. apply (proj1 (fv_open_all y x) T k); auto. Qed.

Section Stab.
Context {typing_mode: Mode}.
Variables (K F: ctx) (D: fset var).
Hypothesis P1 : forall z T, prec K z T -> z \notin D -> prec F z T.
Hypothesis P2 : forall z T, prec F z T -> forall v, v \in fv T -> v \notin D.

Definition fvok (l: list typ) := forall X, lin X l -> forall v, v \in fv X -> v \notin D.

Lemma fvok_cons : forall X l, fvok l -> (forall v, v \in fv X -> v \notin D) -> fvok (X :: l).
Proof. unfold fvok. simpl. intros. destruct H1; subst; eauto. Qed.

Lemma stab_all : (forall l, Emp K l -> fvok l -> Emp F l) /\ (forall l, Mut K l -> fvok l -> Mut F l).
Proof.
  apply Emp_Mut_ind; intros.
  - apply E_bot; auto.
  - apply E_and with (A := A) (B := B); auto. apply H. apply fvok_cons. apply fvok_cons; auto.
    + intros. apply (H0 _ l0). simpl. rewrite in_union. auto.
    + intros. apply (H0 _ l0). simpl. rewrite in_union. auto.
  - apply E_or with (A := A) (B := B); auto; [apply H | apply H0]; apply fvok_cons; auto;
      intros; apply (H1 _ l0); simpl; rewrite in_union; auto.
  - assert (Hz: z \notin D) by (apply (H0 _ l0); simpl; rewrite in_union; left; apply in_singleton_self).
    apply E_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto.
    apply H. apply fvok_cons; auto. intros. apply fv_open_typ in H1. destruct H1; subst.
    + eapply P2; eauto. simpl. rewrite in_union. auto.
    + apply (H0 _ l0). simpl. rewrite !in_union. right. apply in_singleton_self.
  - apply E_compl; auto.
  - apply M_emp; auto.
  - apply M_and with (A := A) (B := B); auto. apply H. apply fvok_cons. apply fvok_cons; auto.
    + intros. apply (H0 _ l0). simpl. rewrite in_union. auto.
    + intros. apply (H0 _ l0). simpl. rewrite in_union. auto.
  - apply M_or with (A := A) (B := B); auto; [apply H | apply H0]; apply fvok_cons; auto;
      intros; apply (H1 _ l0); simpl; rewrite in_union; auto.
  - assert (Hz: z \notin D) by (apply (H0 _ l0); simpl; rewrite in_union; left; apply in_singleton_self).
    apply M_sel with (z := z) (L := L) (y := y) (S := S) (U := U); auto.
    apply H. apply fvok_cons; auto. intros. apply fv_open_typ in H1. destruct H1; subst.
    + eapply P2; eauto. simpl. rewrite in_union. auto.
    + apply (H0 _ l0). simpl. rewrite !in_union. right. apply in_singleton_self.
  - apply M_decl with (L := L \u D). intros z Hz. apply H; [fr | ].
    unfold fvok. intros. apply lin_map_inv in H1. destruct H1 as [U [HU ?]]; subst.
    apply fv_open_typ in H2. destruct H2; subst; [ | fr].
    apply lin_mbounds in HU. destruct HU as [S [c HU]]. apply (H0 _ HU). simpl. rewrite in_union. auto.
Qed.

End Stab.
(* ---------------- part M ---------------- *)

Section TrmInv.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Ltac vis_tac := match goal with H: mode_visibility' _ = _ -> ctx_vis ?G ?x |- ctx_vis ?G ?x => apply H; apply mm_vis; auto end.
Ltac mut_tac := match goal with H: mode_has_mutability' _ = true -> ?P |- ?P => apply H; auto end.

Lemma inv_trm_var : forall G e x T, G ⁏ e ⊢ trm_var (avar_f x) ∶ T -> ctx_vis G x /\ G ⁏ e ⊢ x ∶ T.
Proof.
  intros. remember (trm_var (avar_f x)) as t. remember objctx_empty as Go. induction H; inversion Heqt; subst.
  - split; auto. vis_tac.
  - destruct IHty_trm; auto. split; auto. eapply ty_var_sub; eauto.
Qed.

Lemma inv_trm_read : forall G e x a T, G ⁏ e ⊢ trm_read (avar_f x) a ∶ T ->
  exists S T' U, ctx_vis G x /\ G ⁏ e ⊢ x ∶ typ_rcd (dec_fld a S T') /\ G ⁏ e ⊢ x ▷ T' ⟶ U /\ G ⁏ e ⊢ U <: T.
Proof.
  intros. remember (trm_read (avar_f x) a) as t. remember objctx_empty as Go. induction H; inversion Heqt; subst.
  - exists S T U. splits; auto. vis_tac. apply subtyp_refl.
  - destruct IHty_trm as [S' [T' [U' [? [? [? ?]]]]]]; auto. exists S' T' U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_trm_write : forall G e x a y T, G ⁏ e ⊢ trm_write (avar_f x) a (avar_f y) ∶ T ->
  exists S T', ctx_vis G x /\ ctx_vis G y /\ G ⁏ e ⊢ x ∶ typ_mut_marker typ_bot /\
    G ⁏ e ⊢ x ∶ typ_rcd (dec_fld a S T') /\ G ⁏ e ⊢ y ∶ S /\ G ⁏ e ⊢ T' <: T.
Proof.
  intros. remember (trm_write (avar_f x) a (avar_f y)) as t. remember objctx_empty as Go.
  induction H; inversion Heqt; subst.
  - exists S T. splits; auto; try vis_tac; try mut_tac. apply subtyp_refl.
  - destruct IHty_trm as [S' [T' [? [? [? [? [? ?]]]]]]]; auto. exists S' T'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_trm_call : forall G e x m y T, G ⁏ e ⊢ trm_call (avar_f x) m (avar_f y) ∶ T ->
  exists TC TZ TR, ctx_vis G x /\ ctx_vis G y /\ G ⁏ e ⊢ x ∶ typ_rcd (dec_met m TC TZ TR) /\
    G ⁏ e ⊢ y ∶ TZ /\ G ⁏ e ⊢ x ∶ open_rec 0 y TC /\ G ⁏ e ⊢ open_rec 0 y (open_rec 1 x TR) <: T.
Proof.
  intros. remember (trm_call (avar_f x) m (avar_f y)) as t. remember objctx_empty as Go.
  induction H; inversion Heqt; subst.
  - exists TC TZ TR. splits; auto; try vis_tac. apply subtyp_refl.
  - destruct IHty_trm as [TC [TZ [TR [? [? [? [? [? ?]]]]]]]]; auto. exists TC TZ TR. splits; auto.
    eapply subtyp_trans; eauto.
Qed.

Lemma inv_trm_let : forall G e s t T, G ⁏ e ⊢ trm_let s t ∶ T ->
  exists L T1 U, G ⁏ e ⊢ s ∶ T1 /\ (forall x, x \notin L -> ctx_push G x v_let T1 ⁏ e ⊢ open_rec 0 x t ∶ U) /\
    G ⁏ e ⊢ U <: T.
Proof.
  intros. remember (trm_let s t) as t0. remember objctx_empty as Go. induction H; inversion Heqt0; subst.
  - exists L T U. splits; auto. apply subtyp_refl.
  - destruct IHty_trm as [L [T1 [U' [? [? ?]]]]]; auto. exists L T1 U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_trm_lit : forall G e l t T, G ⁏ e ⊢ trm_lit l t ∶ T ->
  exists L T1 U, G ⁏ e ⊢ l ∶ T1 /\ (forall x, x \notin L -> ctx_push G x v_let T1 ⁏ e ⊢ open_rec 0 x t ∶ U) /\
    G ⁏ e ⊢ U <: T.
Proof.
  intros. remember (trm_lit l t) as t0. remember objctx_empty as Go. induction H; inversion Heqt0; subst.
  - exists L T U. splits; auto. apply subtyp_refl.
  - destruct IHty_trm as [L [T1 [U' [? [? ?]]]]]; auto. exists L T1 U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_trm_apply : forall G e x y T, ~ G ⁏ e ⊢ trm_apply x y ∶ T.
Proof.
  intros G e x y T H. remember (trm_apply x y) as t0. remember objctx_empty as Go.
  induction H; inversion Heqt0; subst; auto.
  match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end.
Qed.

Lemma inv_lit_fun : forall G e T t U, ~ G ⁏ e ⊢ lit_fun T t ∶ U.
Proof. intros G e T t U H. inversion H; subst.
  match goal with H: mode_has_fun' _ = true |- _ => rewrite mm_fun in H; auto; discriminate end. Qed.

Lemma inv_lit_obj : forall G e T ds U, G ⁏ e ⊢ lit_obj T ds ∶ U ->
  U = objref T typ_bot /\ typ_indep_b 0 T /\
  exists L, forall x, x \notin L -> G §§ objctx_lit x T ⁏ e ⊢ open_rec 0 x ds ∶ open_rec 0 x T.
Proof.
  intros. inversion H; subst. unfold objref. rewrite mm_objlit; auto. splits; eauto.
Qed.

End TrmInv.

Lemma push_cons : forall A (e: env A) w y, e & w ~ y = (w, y) :: e.
Proof. intros. rewrite concat_def, single_def. reflexivity. Qed.

Lemma dom_cons : forall A (e: env A) w y, dom ((w, y) :: e) = \{w} \u dom e.
Proof. intros. rewrite dom_def. reflexivity. Qed.

Lemma deref_notin : forall (e: env var) x, x \notin dom e -> deref_base AvarSubstVar e (avar_f x) = avar_f x.
Proof.
  induction e as [| [w y] e]; simpl; intros; auto.
  rewrite dom_cons in H. unfold subst_var, AvarSubstVar. case_if.
  - subst. exfalso. apply H. rewrite in_union. left. apply in_singleton_self.
  - apply IHe. intro. apply H. rewrite in_union. auto.
Qed.

Lemma deref_binds : forall (e: env var) x y, ok e -> (forall a b, binds a b e -> b \notin dom e) -> binds x y e ->
  deref_base AvarSubstVar e (avar_f x) = avar_f y.
Proof.
  induction e as [| [w y'] e]; simpl; intros x y Hok Hr Hb.
  - exfalso. eapply binds_empty_inv. rewrite <- empty_def in Hb. eauto.
  - rewrite <- push_cons in *. unfold subst_var, AvarSubstVar. case_if.
    + subst. apply binds_push_eq_inv in Hb. subst. apply deref_notin.
      intro. eapply Hr. apply binds_push_eq. rewrite dom_push. rewrite in_union. right. eauto.
    + apply binds_push_neq_inv in Hb; auto. apply ok_push_inv in Hok. destruct Hok.
      apply IHe; auto. intros. intro. apply (Hr a b). apply binds_push_neq; auto.
      intro; subst. apply H0. eapply binds_in_dom; eauto.
      rewrite dom_push. rewrite in_union. auto.
Qed.

(* tfree *)
Scheme tfree_trm_mut := Induction for tfree_trm Sort Prop
with tfree_lit_mut := Induction for tfree_lit Sort Prop
with tfree_def_mut := Induction for tfree_def Sort Prop
with tfree_defs_mut := Induction for tfree_defs Sort Prop.
Combined Scheme tfree_mutind from tfree_trm_mut, tfree_lit_mut, tfree_def_mut, tfree_defs_mut.

Lemma avar_open_f : forall k x a v, open_rec k x a = avar_f v -> a = avar_f v \/ (a = avar_b k /\ v = x).
Proof. intros. destruct a; simpl in H; repeat case_if; inversion H; subst; auto. Qed.

Ltac avo := repeat match goal with
  | H: open_rec _ _ ?a = avar_f _ |- _ => apply avar_open_f in H; destruct H as [? | [? ?]]; subst
  | H: avar_f _ = open_rec _ _ ?a |- _ => symmetry in H; apply avar_open_f in H; destruct H as [? | [? ?]]; subst
  end.
Ltac tf_c := first [ solve [apply tfree_trm_let_l; auto] | solve [apply tfree_trm_let_r; auto]
  | solve [apply tfree_trm_lit_l; auto] | solve [apply tfree_trm_lit_r; auto]
  | solve [apply tfree_defs_cons_l; auto] | solve [apply tfree_defs_cons_r; auto] | solve [constructor; auto] ].

Lemma tfree_open_all : forall x,
  (forall v t', tfree_trm v t' -> forall t k, t' = open_rec_trm k x t -> v = x \/ tfree_trm v t) /\
  (forall v l', tfree_lit v l' -> forall l k, l' = open_rec_lit k x l -> v = x \/ tfree_lit v l) /\
  (forall v d', tfree_def v d' -> forall d k, d' = open_rec_def k x d -> v = x \/ tfree_def v d) /\
  (forall v ds', tfree_defs v ds' -> forall ds k, ds' = open_rec_defs k x ds -> v = x \/ tfree_defs v ds).
Proof.
  intros x. apply tfree_mutind; intros;
    match goal with
    | _: _ = open_rec_trm _ _ ?t |- _ => destruct t
    | _: _ = open_rec_lit _ _ ?t |- _ => destruct t
    | _: _ = open_rec_def _ _ ?t |- _ => destruct t
    | _: _ = open_rec_defs _ _ ?t |- _ => destruct t
    end;
    simpl in *; try discriminate;
    match goal with H: _ = _ |- _ => inversion H; subst; clear H end;
    avo; auto;
    try (right; tf_c);
    try (match goal with IH: forall t k, ?a = _ -> _ |- _ =>
           edestruct IH as [? | ?]; [reflexivity | left; auto | right; tf_c] end).
Qed.

Lemma tfree_open : forall v (t: trm) k x, tfree v (open_rec k x t) -> v = x \/ tfree v t.
Proof. intros. eapply (proj1 (tfree_open_all x)); eauto. Qed.

Lemma tfree_open_defs : forall v (ds: defs) k x, tfree v (open_rec k x ds) -> v = x \/ tfree v ds.
Proof. intros. eapply (proj2 (proj2 (proj2 (tfree_open_all x)))); eauto. Qed.

Lemma tfree_open_r_all : forall x,
  (forall v t, tfree_trm v t -> forall k, tfree_trm v (open_rec_trm k x t)) /\
  (forall v l, tfree_lit v l -> forall k, tfree_lit v (open_rec_lit k x l)) /\
  (forall v d, tfree_def v d -> forall k, tfree_def v (open_rec_def k x d)) /\
  (forall v ds, tfree_defs v ds -> forall k, tfree_defs v (open_rec_defs k x ds)).
Proof.
  intros x. apply tfree_mutind; intros; simpl; try (constructor; auto; fail);
  first [ solve [apply tfree_trm_let_l; auto] | solve [apply tfree_trm_let_r; auto]
  | solve [apply tfree_trm_lit_l; auto] | solve [apply tfree_trm_lit_r; auto]
  | solve [apply tfree_defs_cons_l; auto] | solve [apply tfree_defs_cons_r; auto]
  | solve [apply tfree_trm_apply_r] | solve [apply tfree_trm_write_r] | solve [apply tfree_trm_call_r] ].
Qed.

Lemma tfree_open_r : forall v (t: trm) k x, tfree v t -> tfree v (open_rec k x t).
Proof. intros. apply (proj1 (tfree_open_r_all x)); auto. Qed.

Lemma tfree_fv_all :
  (forall v t, tfree_trm v t -> v \in fv_trm t) /\ (forall v l, tfree_lit v l -> v \in fv_lit l) /\
  (forall v d, tfree_def v d -> v \in fv_def d) /\ (forall v ds, tfree_defs v ds -> v \in fv_defs ds).
Proof.
  apply tfree_mutind; intros; simpl; repeat rewrite in_union; auto; try apply in_singleton_self;
    try (left; apply in_singleton_self); try (right; apply in_singleton_self).
Qed.

Lemma tfree_fv : forall v (t: trm), tfree v t -> v \in fv t.
Proof. intros. apply (proj1 tfree_fv_all); auto. Qed.

Lemma tfree_stack_fv : forall v (s: stack), tfree v s -> v \in fv s.
Proof.
  induction 1; simpl; rewrite in_union; auto. left. apply tfree_fv. auto.
Qed.

Lemma tfree_defs_fv : forall v (ds: defs), tfree v ds -> v \in fv ds.
Proof. intros. apply (proj2 (proj2 (proj2 tfree_fv_all))); auto. Qed.

Section Vis.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma ctx_vis_push_inv : forall G x vk T v, ctx_vis (ctx_push G x vk T) v -> v = x \/ ctx_vis G v.
Proof. intros. inversion H; subst; auto. Qed.

Lemma vis_all :
  (forall G Go e (t: trm) T, G §§ Go ⁏ e ⊢ t ∶ T -> forall v, tfree v t -> ctx_vis G v) /\
  (forall G Go e (l: lit) T, G §§ Go ⁏ e ⊢ l ∶ T -> forall v, tfree v l -> ctx_vis G v) /\
  (forall G Go e d D, G §§ Go ⁏ e ⊢ d ∶d D -> forall v, tfree v d -> ctx_vis (ctx_obj G Go) v) /\
  (forall G Go e (ds: defs) T, G §§ Go ⁏ e ⊢ ds ∶ T -> forall v, tfree v ds -> ctx_vis (ctx_obj G Go) v).
Proof.
  pose proof (mm_vis Hmm) as Hv.
  apply ty_trm_mutind; intros.
  - inversion H; subst. auto.
  - rewrite mm_fun in e0; auto. discriminate.
  - inversion H; subst. auto.
  - inversion H; subst; auto.
  - inversion H; subst; auto.
  - inversion H1; subst; auto.
    pick_x0 (L \u \{v}) x0.
    match goal with Ht: tfree_trm v u |- _ => pose proof (@tfree_open_r v u 0 x0 Ht) as Ho end.
    destruct (ctx_vis_push_inv (H0 x0 ltac:(fr) v Ho)); auto.
    subst. exfalso. fr. match goal with H: x0 \notin \{x0} |- _ => apply H; apply in_singleton_self end.
  - inversion H1; subst; auto.
    pick_x0 (L \u \{v}) x0.
    match goal with Ht: tfree_trm v u |- _ => pose proof (@tfree_open_r v u 0 x0 Ht) as Ho end.
    destruct (ctx_vis_push_inv (H0 x0 ltac:(fr) v Ho)); auto.
    subst. exfalso. fr. match goal with H: x0 \notin \{x0} |- _ => apply H; apply in_singleton_self end.
  - auto.
  - rewrite mm_fun in e0; auto. discriminate.
  - inversion H0; subst.
    pick_x0 (L \u \{v}) x0.
    assert (tfree v (open_rec 0 x0 ds)) by (apply (proj2 (proj2 (proj2 (tfree_open_r_all x0)))); auto).
    destruct (ctx_vis_push_inv (H x0 ltac:(fr) v H1)); auto.
    subst. exfalso. fr. match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end.
  - inversion H.
  - inversion H; subst. auto.
  - inversion H0; subst. exfalso.
    pick_x0 (L \u \{v}) x0. pick_x0 (L \u \{v} \u \{x0}) y0.
    assert (tfree v (open_rec 0 x0 (open_rec 1 y0 t))) by (do 2 apply tfree_open_r; auto).
    pose proof (H x0 ltac:(fr) y0 ltac:(fr) ltac:(fr) v H1).
    rewrite ctx_obj_met_eq in H2. unfold vh in H2. rewrite Hv in H2.
    apply ctx_vis_push_inv in H2. destruct H2 as [? | H2]; [subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end | ].
    apply ctx_vis_push_inv in H2. destruct H2 as [? | H2]; [subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end | ].
    inversion H2.
  - inversion H0; subst; auto. match goal with H: tfree_defs _ defs_nil |- _ => inversion H end.
  - inversion H1; subst; auto.
Qed.

Lemma vis_trm : forall G e (t: trm) T v, G ⁏ e ⊢ t ∶ T -> tfree v t -> ctx_vis G v.
Proof. intros. eapply (proj1 vis_all); eauto. Qed.

End Vis.
(* ---------------- part N ---------------- *)

Section NN.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma defs_has_typing : forall G Go e (ds: defs) T, G §§ Go ⁏ e ⊢ ds ∶ T -> forall d, defs_has ds d ->
  exists D, G §§ Go ⁏ e ⊢ d ∶d D /\ rcomp T (typ_rcd D) /\ label_of D = label_of d.
Proof.
  intros G Go e ds T H. remember Go as Go'. induction H; intros d0 Hd; unfold defs_has in Hd; simpl in Hd; subst.
  - case_if; inversion Hd; subst. exists D. splits; auto. apply rc_refl.
    inversion H; subst; reflexivity.
  - case_if.
    + inversion Hd; subst. exists D. splits; auto. apply rc_r. apply rc_refl.
      inversion H0; subst; reflexivity.
    + destruct (IHty_defs eq_refl d0 Hd) as [D' [? [? ?]]]. exists D'. splits; auto. apply rc_l; auto.
Qed.

Lemma met_body_no_tfree : forall G Go e m t D v, G §§ Go ⁏ e ⊢ def_met m t ∶d D -> ~ tfree v t.
Proof.
  intros. intro Ht. inversion H; subst.
  pick_x0 (L \u \{v}) x0. pick_x0 (L \u \{v} \u \{x0}) y0.
  assert (tfree v (open_rec 0 x0 (open_rec 1 y0 t))) by (do 2 apply tfree_open_r; auto).
  pose proof (vis_trm Hmm (H6 x0 ltac:(fr) y0 ltac:(fr) ltac:(fr)) H0).
  rewrite ctx_obj_met_eq in H1. unfold vh in H1. rewrite mm_vis in H1; auto.
  apply ctx_vis_push_inv in H1. destruct H1 as [? | H1]; [subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end | ].
  apply ctx_vis_push_inv in H1. destruct H1 as [? | H1]; [subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end | ].
  inversion H1.
Qed.

(* stack typing *)
Lemma ty_stack_weaken : forall G e T s U G' e', ty_stack G e T s U -> ctx_extp G G' -> env_ext e e' ->
  ty_stack G' e' T s U.
Proof.
  induction 1; intros.
  - apply ty_stack_nil. eapply weaken_sub; eauto. apply ctx_extp_ext; auto.
  - apply ty_stack_let with (L := L \u ctx_dom G') (T := T); auto. intros x Hx.
    assert (HB (fun x => x) (ctx_push G x v_let S) (ctx_push G' x v_let S) e').
    { rewrite <- (rn_id_typ S) at 2. apply HB_push; auto. apply HB_id. apply ctx_extp_ext; auto. }
    assert (HV (fun x => x) (ctx_push G x v_let S) (ctx_push G' x v_let S)).
    { apply HV_push; auto. apply HV_id; auto. }
    pose proof ((proj1 morph_trm_all) _ _ _ _ _ (H0 x ltac:(fr)) (fun x => x) _ _ H3 (HE_id H2) H4 I).
    simpl in H5. rewrite rn_id_trm, rn_id_typ in H5. auto.
Qed.

Lemma ty_stack_sub : forall G e T T' s U, ty_stack G e T s U -> G ⁏ e ⊢ T' <: T -> ty_stack G e T' s U.
Proof.
  induction 1; intros.
  - apply ty_stack_nil. eapply subtyp_trans; eauto.
  - apply ty_stack_let with (L := L \u ctx_dom G) (T := T); auto. intros x Hx.
    assert (HB (fun x => x) (ctx_push G x v_let S) (ctx_push G x v_let T') e).
    { unfold HB. intros v T0 Hb G2' Hx2. rewrite rn_id_typ. apply ctx_binds_push_inv in Hb. destruct Hb as [[? ?] | [? ?]]; subst.
      - eapply ty_var_sub. apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_e.
        eapply weaken_sub; eauto. eapply ctx_ext_trans; eauto. apply ctx_ext_push. fr. apply env_ext_refl.
      - apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_n; auto. }
    assert (HV (fun x => x) (ctx_push G x v_let S) (ctx_push G x v_let T')).
    { apply HV_push; auto. apply HV_id; auto. apply cp_refl. }
    pose proof ((proj1 morph_trm_all) _ _ _ _ _ (H0 x ltac:(fr)) (fun x => x) _ _ H2 (HE_id (@env_ext_refl e)) H3 I).
    simpl in H4. rewrite rn_id_trm, rn_id_typ in H4. auto.
Qed.

End NN.
(* ---------------- part O ---------------- *)

Section Inv.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Definition Inv (G: ctx) (C: config) (U: typ) : Prop :=
  match C with config_mk t s Sigma e Lv =>
    inert G /\ heap_correspond G e Sigma /\
    (exists T, ty_stack G e T s U /\ G ⁏ e ⊢ t ∶ T) /\
    all_tfree_k G t v_ref /\ all_tfree_k_stack G s v_ref /\
    (forall x, x \in ctx_dom G \u ctx_fv G \u fv U -> x \in fv_config C)
  end.

Lemma ctx_k_after_extp : forall G G', ctx_extp G G' -> forall x vk T G2, ctx_binds_k_after x vk T G G2 ->
  ctx_binds_k_after x vk T G' G2.
Proof.
  induction 1; intros; auto. apply ctx_binds_k_n; auto. intro; subst. apply H0.
  apply (ctx_ext_dom (ctx_extp_ext H)). eapply ctx_binds_dom. eapply ctx_binds_k_after_binds; eauto.
Qed.

Lemma ctx_k_extp : forall G G' x vk, ctx_extp G G' -> ctx_k G x vk -> ctx_k G' x vk.
Proof. unfold ctx_k. intros. destruct H0 as [T [G2 ?]]. exists T G2. eapply ctx_k_after_extp; eauto. Qed.

Lemma all_tfree_k_extp : forall A (TF: TFree A) G G' (t: A) vk, ctx_extp G G' -> all_tfree_k G t vk -> all_tfree_k G' t vk.
Proof. unfold all_tfree_k. intros. eapply ctx_k_extp; eauto. Qed.

Lemma defs_varkinds_extp : forall G G' ds, ctx_extp G G' -> defs_varkinds G ds -> defs_varkinds G' ds.
Proof.
  induction 2; constructor; auto. inversion H1; subst; constructor.
  - eapply ctx_k_extp; eauto.
  - eapply all_tfree_k_extp; eauto.
Qed.

Lemma renv_corr_extp : forall G G' e, ctx_extp G G' -> renv_corr G e -> renv_corr G' e.
Proof.
  intros. induction H0.
  - apply renv_corr_empty.
  - eapply renv_corr_ref; eauto. eapply ctx_k_after_extp; eauto.
Qed.

Lemma ty_item_extp : forall G G' e e' S S' x, inert G -> ty_item_s typing_mode G e S x -> ctx_extp G G' -> env_ext e e' ->
  (forall y i, binds y i S -> binds y i S') -> ty_item_s typing_mode G' e' S' x.
Proof.
  intros. inversion H0; subst.
  - rewrite mm_fun in H4; auto. discriminate.
  - eapply ty_item_obj_s; eauto.
    + eapply ctx_ext_binds; eauto. apply ctx_extp_ext; auto.
    + eapply weaken_defs; eauto. simpl. auto.
    + eapply defs_varkinds_extp; eauto.
Qed.

Inductive MR (K: ctx) (eK: env var) : config -> var -> Prop :=
| mr_trm : forall t s Sigma e Lv y w, (tfree w t \/ tfree w s) -> binds w y e ->
    K ⁏ eK ⊢ w ∶ typ_mut_marker typ_bot -> MR K eK (config_mk t s Sigma e Lv) y
| mr_fld : forall t s Sigma e Lv y1 y2 ds a, MR K eK (config_mk t s Sigma e Lv) y1 ->
    binds y1 (item_obj ds) Sigma -> defs_has ds (def_fld a (avar_f y2)) ->
    K ⁏ eK ⊢ y1 ∶ typ_rcd (dec_fld a typ_bot (typ_mut_marker typ_bot)) -> MR K eK (config_mk t s Sigma e Lv) y2.

Lemma init_inv : forall F C U, ty_config F C U -> Inv F C U.
Proof.
  intros. inversion H; subst. simpl. splits; eauto.
  destruct H6 as [[Hd Hf] Hu]. unfold nothing_fresh_in_config in *. intros x Hx.
  repeat rewrite in_union in Hx. destruct Hx as [? | [? | ?]]; [apply Hd | apply Hf | apply Hu]; auto.
Qed.

End Inv.
(* ---------------- part P ---------------- *)

Section Pres.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma subst_trm : forall G z vk S e (t: trm) T x,
  ctx_push G z vk S ⁏ e ⊢ t ∶ T -> z \notin ctx_vars G \u env_vars e \u fv S ->
  G ⁏ e ⊢ x ∶ S -> ctx_vis G x -> G ⁏ e ⊢ rn_trm (upd (fun v => v) z x) t ∶ rn_typ (upd (fun v => v) z x) T.
Proof.
  intros. assert (Hz: z \notin ctx_vars G /\ z \notin env_vars e /\ z \notin fv S) by (repeat split; fr).
  destruct Hz as [Hz1 [Hz2 Hz3]].
  pose proof ((proj1 morph_trm_all) _ _ _ _ _ H (upd (fun v => v) z x) G e). simpl in H3. apply H3; auto.
  - unfold HB. intros. apply ctx_binds_push_inv in H4. destruct H4 as [[? ?] | [? ?]]; subst.
    + rewrite upd_eq, rn_typ_upd_notin, rn_id_typ; auto. eapply weaken_var; eauto. apply env_ext_refl.
    + rewrite upd_neq; auto. rewrite rn_typ_upd_notin, rn_id_typ.
      * apply ty_var_var. eapply ctx_ext_binds; eauto.
      * intro. apply Hz1. unfold ctx_vars. rewrite in_union. right. eapply ctx_binds_fv; eauto.
  - apply HE_upd; auto. apply HE_id. apply env_ext_refl.
  - unfold HV. intros. apply ctx_vis_push_inv in H4. destruct H4; subst.
    + rewrite upd_eq. auto.
    + rewrite upd_neq; auto. intro; subst. apply Hz1. unfold ctx_vars. rewrite in_union. left. apply ctx_vis_dom; auto.
Qed.

Definition BackP K eK (C C': config) :=
  forall y, MR K eK C' y -> MR K eK C y \/ y \notin dom (match C with config_mk _ _ Sg _ _ => Sg end).

Lemma back_same_heap : forall K eK t s Sigma e Lv t' s' e' Lv',
  (forall w y, (tfree w t' \/ tfree w s') -> binds w y e' -> K ⁏ eK ⊢ w ∶ typ_mut_marker typ_bot ->
     MR K eK (config_mk t s Sigma e Lv) y \/ y \notin dom Sigma) ->
  BackP K eK (config_mk t s Sigma e Lv) (config_mk t' s' Sigma e' Lv').
Proof.
  unfold BackP. intros. remember (config_mk t' s' Sigma e' Lv') as C'. induction H0; inversion HeqC'; subst.
  - eapply H; eauto.
  - destruct IHMR as [? | ?]; auto.
    + left. eapply mr_fld; eauto.
    + right. intro. apply H4. eapply binds_in_dom; eauto.
Qed.

Lemma stack_let_inv : forall G e T t fs U, ty_stack G e T (stack_cons (frame_let t) fs) U ->
  exists L T2, ty_stack G e T2 fs U /\ (forall x, x \notin L -> ctx_push G x v_let T ⁏ e ⊢ open_rec 0 x t ∶ T2).
Proof. intros. inversion H; subst. eauto. Qed.

Lemma in_Lv : forall t s Sigma e (L: fset var) x, x \in L -> x \in fv_config (config_mk t s Sigma e L).
Proof. intros. simpl. rewrite !in_union. tauto. Qed.

Lemma fv_config_mono : forall t s Sigma e Lv t' s' Sigma' e' x,
  x \in fv_config (config_mk t s Sigma e Lv) ->
  x \in fv_config (config_mk t' s' Sigma' e' (fv_config (config_mk t s Sigma e Lv))).
Proof. intros. apply in_Lv. exact H. Qed.

(* let_push *)
Lemma step_let_push : forall G s0 t fs Sigma e Lv U,
  Inv G (config_mk (trm_let s0 t) fs Sigma e Lv) U ->
  let C := config_mk (trm_let s0 t) fs Sigma e Lv in
  let C' := config_mk s0 (stack_cons (frame_let t) fs) Sigma e (fv_config C) in
  Inv G C' U /\ forall K eK, BackP K eK C C'.
Proof.
  intros. destruct H as [Hi [Hh [[T [Hs Ht]] [Hf1 [Hf2 Hfv]]]]].
  destruct (inv_trm_let Ht) as [L [T1 [U0 [? [? ?]]]]].
  split.
  - simpl. splits; auto.
    + exists T1. split; auto. apply ty_stack_let with (L := L \u ctx_dom G) (T := T); auto.
      intros. eapply ty_trm_sub. apply H0; fr. eapply weaken_sub; eauto. apply ctx_ext_push; fr. apply env_ext_refl.
    + unfold all_tfree_k in *. intros. apply Hf1. apply tfree_trm_let_l. auto.
    + unfold all_tfree_k in *. intros. inversion H2; subst.
      * apply Hf1. apply tfree_trm_let_r. auto.
      * apply Hf2. auto.
    + intros. apply (@in_Lv s0 (stack_cons (frame_let t) fs) Sigma e). apply Hfv. auto.
  - intros. apply back_same_heap. intros. left. eapply mr_trm; eauto.
    destruct H2.
    + left. apply tfree_trm_let_l; auto.
    + inversion H2; subst; auto. left. apply tfree_trm_let_r; auto.
Qed.


Lemma step_let_var : forall G x t fs Sigma e Lv U,
  Inv G (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) fs) Sigma e Lv) U ->
  let C := config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) fs) Sigma e Lv in
  let C' := config_mk (open_rec 0 x t) fs Sigma e (fv_config C) in
  Inv G C' U /\ forall K eK, BackP K eK C C'.
Proof.
  intros. destruct H as [Hi [Hh [[T [Hs Ht]] [Hf1 [Hf2 Hfv]]]]].
  destruct (inv_trm_var Hmm Ht) as [Hvis Hx].
  destruct (stack_let_inv Hs) as [L [T2 [Hs2 Ho]]].
  assert (Hxk: ctx_k G x v_ref) by (apply Hf1; constructor).
  split.
  - simpl. splits; auto.
    + exists T2. split; auto.
      pick_x0 (L \u ctx_vars G \u env_vars e \u fv t \u fv T \u fv T2) z.
      pose proof (@subst_trm G z v_let T e (open_rec 0 z t) T2 x (Ho z ltac:(fr)) ltac:(fr) Hx Hvis).
      rewrite rn_open_trm, upd_eq, rn_trm_upd_notin, rn_id_trm, rn_typ_upd_notin, rn_id_typ in H by fr. auto.
    + unfold all_tfree_k in *. intros. apply tfree_open in H. destruct H; subst; auto.
      apply Hf2. constructor. auto.
    + unfold all_tfree_k in *. intros. apply Hf2. apply tfree_stack_cons_r. auto.
    + intros. apply (@in_Lv (open_rec 0 x t) fs Sigma e). apply Hfv. auto.
  - intros. apply back_same_heap. intros. left. eapply mr_trm; eauto.
    destruct H.
    + apply tfree_open in H. destruct H; subst.
      * left. constructor.
      * right. constructor. auto.
    + right. apply tfree_stack_cons_r. auto.
Qed.



Lemma prec_extp : forall G G' x T, ctx_extp G G' -> prec G x T -> prec G' x T.
Proof.
  intros. induction H0.
  - apply pr_binds. eapply ctx_ext_binds; eauto. apply ctx_extp_ext; auto.
  - eapply pr_and1; eauto.
  - eapply pr_and2; eauto.
  - apply pr_bnd; auto.
Qed.

Lemma defs_update_get : forall ds m y ds', defs_update ds m y ds' ->
  get_def (label_fld m) ds' = Some (def_fld m (avar_f y)) /\
  forall l, l <> label_fld m -> get_def l ds' = get_def l ds.
Proof.
  induction 1; simpl; split; intros.
  - case_if; auto; congruence.
  - repeat case_if; auto; simpl in *; congruence.
  - destruct IHdefs_update. case_if; auto; congruence.
  - destruct IHdefs_update. repeat case_if; auto.
Qed.

Lemma defs_update_typing : forall G Go e m y ds T, G §§ Go ⁏ e ⊢ ds ∶ T -> forall ds', defs_update ds m y ds' ->
  (forall D, rcomp T (typ_rcd D) -> label_of D = label_fld m ->
     exists Tf, D = dec_fld m Tf Tf /\ ctx_vis (ctx_obj G Go) y /\ ctx_obj G Go ⁏ e ⊢ y ∶ Tf) ->
  G §§ Go ⁏ e ⊢ ds' ∶ T.
Proof.
  intros G Go e m y ds T H. remember Go as Go0. induction H; intros ds' Hu Hd; subst; inversion Hu; subst.
  - inversion H; subst. match goal with |- context[typ_rcd (dec_fld m ?T0 ?T0)] =>
      destruct (Hd (dec_fld m T0 T0) (rc_refl _) eq_refl) as [Tf [Heq [? ?]]] end.
    inversion Heq; subst. apply ty_defs_one. apply ty_def_fld; auto.
  - match goal with H: defs_update defs_nil _ _ _ |- _ => inversion H end.
  - inversion H0; subst. match goal with |- context[typ_rcd (dec_fld m ?T0 ?T0)] =>
      destruct (Hd (dec_fld m T0 T0) (rc_r _ (rc_refl _)) eq_refl) as [Tf [Heq [? ?]]] end.
    inversion Heq; subst. apply ty_defs_cons; auto. apply ty_def_fld; auto.
  - apply ty_defs_cons; auto.
    + apply IHty_defs; auto. intros. apply Hd; auto. apply rc_l; auto.
    + unfold defs_hasnt in *. match goal with Hup: defs_update ds _ _ _ |- _ => destruct (defs_update_get Hup) as [_ Hg] end. rewrite Hg; auto.
Qed.



Lemma inert_vis : forall G x T, inert G -> ctx_binds x T G -> ctx_vis G x.
Proof.
  induction 1; intros Hb; inversion Hb; subst.
  - apply ctx_vis_e.
  - apply ctx_vis_n; eauto.
Qed.

Lemma defs_update_varkinds : forall G ds m y ds', defs_update ds m y ds' -> defs_varkinds G ds ->
  ctx_k G y v_loc -> defs_varkinds G ds'.
Proof.
  induction 1; intros Hv Hk; inversion Hv; subst; constructor; auto. constructor; auto.
Qed.

Lemma ty_item_inv : forall G e Sigma x, inert G -> ty_item_s typing_mode G e Sigma x ->
  exists U Tb ds, ctx_binds x (objref U Tb) G /\ binds x (item_obj ds) Sigma /\
    G §§ objctx_heap x U ⁏ e ⊢ ds ∶ open_rec 0 x U /\ defs_varkinds G ds.
Proof.
  intros. inversion H0; subst.
  - rewrite mm_fun in H1; auto. discriminate.
  - destruct (inert_binds Hmm H H1) as [U0 [Tb0 [Heq _]]]. unfold objref in Heq. inversion Heq; subst.
    exists U0 Tb0 ds. splits; auto.
Qed.

Lemma prec_fld_of_obj : forall G e w y a U1, inert G -> renv_corr G e -> e ⊢ w ≈ y ->
  prec G w (typ_rcd (dec_fld a U1 U1)) ->
  exists U2, prec G y (typ_rcd (dec_fld a U2 U2)) /\ e ⊢ U1 ≈ U2.
Proof.
  intros. assert (Hr: record_dec (dec_fld a U1 U1)) by constructor.
  destruct (prec_corr Hmm H H0 H1 H2 Hr) as [D' [Hp [Hq _]]].
  destruct (tyq_inv_rcd_fld Hq) as [A [B [Heq [? ?]]]]. rewrite Heq in Hp.
  pose proof (prec_fld_shape Hmm H Hp). subst. eauto.
Qed.



Definition KOK (G K: ctx) (e eK: env var) := ctx_extp G K /\ inert K /\ renv_corr K eK /\ env_ext e eK.

Lemma step_write : forall G yObj wObj m Sigma e Lv yArg wArg Sigma' fs U,
  Inv G (config_mk (trm_write (avar_f wObj) m (avar_f wArg)) fs Sigma e Lv) U ->
  heap_update Sigma yObj m yArg Sigma' -> binds wObj yObj e -> binds wArg yArg e ->
  let C := config_mk (trm_write (avar_f wObj) m (avar_f wArg)) fs Sigma e Lv in
  let C' := config_mk (trm_var (avar_f wArg)) fs Sigma' e (fv_config C) in
  Inv G C' U /\ (forall K eK, KOK G K e eK -> BackP K eK C C') /\ G ⁏ e ⊢ wObj ∶ typ_mut_marker typ_bot.
Proof.
  intros G yObj wObj m Sigma e Lv yArg wArg Sigma' fs U HI Hu Hbo Hba C C'.
  destruct HI as [Hi [Hh [[T [Hs Ht]] [Hf1 [Hf2 Hfv]]]]].
  destruct (inv_trm_write Hmm Ht) as [S [T' [Hvo [Hva [Hmut [Hfo [Hya Hsub]]]]]]].
  pose proof Hh as Hh'. destruct Hh' as [Hok [Hwk [HokS [Hoke [Hkl [Hkr [Hrc Hitems]]]]]]].
  destruct (renv_corr_binds Hmm Hi Hrc Hbo) as [Uo [Tb [Hbwo [Hbyo _]]]].
  destruct (renv_corr_binds Hmm Hi Hrc Hba) as [Ua [Tba [_ [Hbya [_ Hkya]]]]].
  destruct (cf_fld Hmm Hi Hrc Hfo) as [Uw [Hpw [HSU HUT]]].
  destruct (prec_fld_of_obj Hi Hrc (tyq_var_binds Hbo) Hpw) as [Tf [Hpy HqUT]].
  assert (Hyarg: G ⁏ e ⊢ yArg ∶ Tf).
  { eapply ref_to_loc; eauto. eapply ty_var_sub. eapply ty_var_sub; eauto. apply subtyp_tyq; auto. }
  destruct Hu as [HokS' [HokS'' [Hdom [Hpres [ds [ds' [Hbds [Hupd Hbds']]]]]]]].
  assert (Hds0: forall x, x \in dom Sigma -> x <> yObj -> forall i, binds x i Sigma' -> binds x i Sigma).
  { intros. destruct (get_some H) as [v Hv]. pose proof (Hpres _ _ H0 Hv). unfold binds in *. congruence. }
  split; [ | split].
  - simpl. splits; auto.
    + unfold heap_correspond. splits; auto. rewrite <- Hdom; auto.
      intros x Hx. rewrite <- Hdom in Hx. destruct (classic (x = yObj)).
      * subst. destruct (ty_item_inv Hi (Hitems _ Hx)) as [U0 [Tb0 [ds0 [Hb0 [Hbs0 [Hty0 Hvk0]]]]]].
        pose proof (binds_functional Hbs0 Hbds) as Hq. inversion Hq; subst.
        pose proof (ctx_binds_func Hb0 Hbyo) as Hq2. unfold objref in Hq2. inversion Hq2; subst.
        eapply ty_item_obj_s; [exact Hb0 | exact Hbds' | reflexivity | | ].
        -- eapply defs_update_typing; eauto. intros D Hc Hl.
           assert (Hp: prec G yObj (typ_rcd D)) by (eapply prec_rcomp; eauto).
           pose proof (prec_dec_uniq Hmm Hi Hp Hpy Hl). subst. exists Tf. splits; auto.
           simpl. eapply inert_vis; eauto.
        -- eapply defs_update_varkinds; eauto.
      * destruct (ty_item_inv Hi (Hitems _ Hx)) as [U0 [Tb0 [ds0 [Hb0 [Hbs0 [Hty0 Hvk0]]]]]].
        eapply ty_item_obj_s; eauto. reflexivity.
    + exists T. split; auto. apply ty_trm_var. intros; auto.
      eapply ty_var_sub; eauto. eapply subtyp_trans; eauto. eapply subtyp_trans; eauto.
    + unfold all_tfree_k in *. intros v Hv. inversion Hv; subst. apply Hf1. apply tfree_trm_write_r.
    + intros. apply (@in_Lv (trm_var (avar_f wArg)) fs Sigma' e). apply Hfv. auto.
  - intros K eK [HK1 [HK2 [HK3 HK4]]] y HMR. remember C' as C0. unfold C' in HeqC0.
    induction HMR; inversion HeqC0; subst.
    + left. eapply mr_trm; eauto. destruct H.
      * inversion H; subst. left. apply tfree_trm_write_r.
      * right. auto.
    + assert (Hy1: y1 \in dom Sigma) by (rewrite Hdom; eapply binds_in_dom; eauto).
      destruct (IHHMR eq_refl) as [Hm1 | Hm1]; [ | contradiction].
      left. destruct (classic (y1 = yObj)).
      * subst. pose proof (binds_functional H Hbds') as Hq. inversion Hq; subst.
        destruct (defs_update_get Hupd) as [Hg1 Hg2]. unfold defs_has in H0. simpl in H0.
        destruct (classic (a = m)).
        -- subst. rewrite Hg1 in H0. inversion H0; subst.
           eapply mr_trm with (w := wArg); eauto. left. apply tfree_trm_write_r.
           destruct (cf_fld Hmm HK2 HK3 H1) as [Uk [Hpk [_ HUk]]].
           pose proof (prec_dec_uniq Hmm HK2 Hpk (prec_extp HK1 Hpy) eq_refl) as Hq3. inversion Hq3; subst.
           eapply ty_var_sub; [ | apply HUk]. eapply ty_var_sub.
           ++ eapply weaken_var; [eapply ty_var_sub; eauto | apply ctx_extp_ext; auto | auto].
           ++ apply subtyp_tyq. eapply weaken_tyq; eauto.
        -- rewrite Hg2 in H0 by congruence. eapply mr_fld; eauto.
      * eapply mr_fld; eauto.
  - apply Hmut; auto.
Qed.
End Pres.
(* ---------------- part R ---------------- *)

Lemma fv_rn_avar : forall s (a: avar) x, x \in fv (rn_avar s a) -> exists v, v \in fv a /\ x = s v.
Proof. intros. destruct a; simpl in *. rewrite in_empty in H. contradiction.
  rewrite in_singleton in H. subst. exists v. split; auto. apply in_singleton_self. Qed.

Lemma fv_rn_all : forall s x,
  (forall T, x \in fv (rn_typ s T) -> exists v, v \in fv T /\ x = s v) /\
  (forall D, x \in fv_dec (rn_dec s D) -> exists v, v \in fv_dec D /\ x = s v).
Proof.
  intros s x. apply typ_dec_mutind; intros; simpl in *; repeat rewrite in_union in *;
    try (rewrite in_empty in H; contradiction);
    repeat match goal with
    | H: _ \/ _ |- _ => destruct H
    | H: x \in fv (rn_avar _ _) |- _ => apply fv_rn_avar in H; destruct H as [? [? ?]]
    | IH: x \in fv (rn_typ s ?T) -> _, H: x \in fv_typ (rn_typ s ?T) |- _ => apply IH in H; destruct H as [? [? ?]]
    | IH: x \in fv (rn_typ s ?T) -> _, H: x \in fv (rn_typ s ?T) |- _ => apply IH in H; destruct H as [? [? ?]]
    | IH: x \in fv_dec (rn_dec s ?T) -> _, H: x \in fv_dec (rn_dec s ?T) |- _ => apply IH in H; destruct H as [? [? ?]]
    end;
    eexists; split; eauto; repeat rewrite in_union; tauto.
Qed.

Lemma fv_rn_typ : forall s (T: typ) x, x \in fv (rn_typ s T) -> exists v, v \in fv T /\ x = s v.
Proof. intros. apply (proj1 (fv_rn_all s x)); auto. Qed.

Section RN.
Context {typing_mode: Mode}.

Definition fixes (s: var -> var) (L: fset var) := forall v, v \in L -> s v = v.

Lemma HB_fix : forall s G e, fixes s (ctx_vars G) -> HB s G G e.
Proof.
  unfold HB, fixes, ctx_vars. intros. rewrite H, rn_typ_id.
  - apply ty_var_var. eapply ctx_ext_binds; eauto.
  - intros. apply H. rewrite in_union. right. eapply ctx_binds_fv; eauto.
  - rewrite in_union. left. eapply ctx_binds_dom; eauto.
Qed.

Lemma HE_fix : forall s e, fixes s (env_vars e) -> HE s e e.
Proof.
  unfold HE, fixes, env_vars. intros.
  assert (s v1 = v1) by (apply H; rewrite in_union; left; eapply binds_in_dom; eauto).
  assert (s v2 = v2) by (apply H; rewrite in_union; right; eapply binds_in_fv_env; eauto).
  rewrite H1, H2. apply tyq_var_binds; auto.
Qed.

Lemma HV_fix : forall s G, fixes s (ctx_vars G) -> HV s G G.
Proof.
  unfold HV, fixes, ctx_vars. intros. rewrite H; auto. rewrite in_union. left. apply ctx_vis_dom; auto.
Qed.

Ltac in_tac := simpl in *; repeat rewrite in_union in *; tauto.

Lemma ty_stack_rn : forall G e T s U, ty_stack G e T s U -> forall sg, fixes sg (ctx_vars G \u env_vars e \u fv s \u fv U) ->
  ty_stack G e (rn_typ sg T) s U.
Proof.
  induction 1; intros sg Hf.
  - apply ty_stack_nil.
    assert (HB sg G G e) by (apply HB_fix; intros v Hv; apply Hf; in_tac).
    assert (HE sg e e) by (apply HE_fix; intros v Hv; apply Hf; in_tac).
    pose proof (morph_sub H H0 H1). rewrite (rn_typ_id sg U) in H2; auto. intros. apply Hf. in_tac.
  - apply ty_stack_let with (L := L \u ctx_dom G \u fv S \u fv T \u ctx_vars G \u env_vars e \u fv t) (T := rn_typ sg T).
    + apply IHty_stack. intros v Hv. apply Hf. in_tac.
    + intros x Hx.
      assert (Hfx: fixes (upd sg x x) (ctx_vars G \u env_vars e \u fv t)).
      { intros v Hv. destruct (classic (v = x)). subst. apply upd_eq. rewrite upd_neq; auto. apply Hf. in_tac. }
      assert (HB (upd sg x x) (ctx_push G x v_let S) (ctx_push G x v_let (rn_typ sg S)) e).
      { rewrite <- (@rn_typ_upd_notin sg x x S) by fr. apply HB_push;
        [apply HB_fix; intros v Hv; apply Hfx; in_tac | apply upd_eq | fr]. }
      assert (HE (upd sg x x) e e) by (apply HE_fix; intros v Hv; apply Hfx; in_tac).
      assert (HV (upd sg x x) (ctx_push G x v_let S) (ctx_push G x v_let (rn_typ sg S))).
      { apply HV_push; [apply HV_fix; intros v Hv; apply Hfx; in_tac | apply upd_eq | fr]. }
      pose proof ((proj1 morph_trm_all) _ _ _ _ _ (H0 x ltac:(fr)) _ _ _ H1 H2 H3 I).
      simpl in H4. rewrite rn_open_trm, upd_eq, rn_typ_upd_notin, rn_trm_id in H4; auto;
        first [solve [fr] | intros; apply Hfx; in_tac].
Qed.


Lemma cpb_mut_top : forall G e T Tc, G ⁏ e ⊢ T ∶cpb⟦typ_refcap_mutability⟧ Tc ->
  G ⁏ e ⊢ typ_and T (typ_mut_marker typ_top) <: typ_rcd (dec_typ M typ_bot Tc).
Proof.
  intros. remember objctx_empty as Go. induction H; subst.
  - apply subtyp_and12.
  - eapply subtyp_trans. apply subtyp_and11. apply subtyp_bot.
  - apply subtyp_and12.
  - eapply subtyp_trans. apply subtyp_and11. apply subtyp_typ; intros; simpl. apply subtyp_bot. apply subtyp_refl.
  - match goal with H: ?a <> ?b |- _ => destruct a; destruct b; congruence end.
  - apply subtyp_and12.
  - apply subtyp_and12.
  - eapply subtyp_trans; [ | apply IHty_capbnd; auto]. apply subtyp_and2.
    + eapply subtyp_trans. apply subtyp_and11. eapply subtyp_sel1; eauto.
    + apply subtyp_and12.
  - apply subtyp_and12.
  - specialize (IHty_capbnd eq_refl). specialize (IHty_capbnd0 eq_refl).
    eapply subtyp_trans; [ | eapply subtyp_trans; [apply subtyp_typ_and | ]].
    + apply subtyp_and2.
      * eapply subtyp_trans; [ | apply IHty_capbnd]. apply subtyp_and2.
        eapply subtyp_trans; [apply subtyp_and11 | apply subtyp_and11]. apply subtyp_and12.
      * eapply subtyp_trans; [ | apply IHty_capbnd0]. apply subtyp_and2.
        eapply subtyp_trans; [apply subtyp_and11 | apply subtyp_and12]. apply subtyp_and12.
    + apply subtyp_typ; intros; simpl. apply subtyp_or11. apply subtyp_refl.
  - specialize (IHty_capbnd eq_refl). specialize (IHty_capbnd0 eq_refl).
    eapply subtyp_trans. apply subtyp_and2. apply subtyp_and12. apply subtyp_and11.
    eapply subtyp_trans. apply subtyp_dist. apply subtyp_or2.
    + eapply subtyp_trans. apply sub_comm. eapply subtyp_trans. apply IHty_capbnd.
      apply subtyp_typ; intros; simpl. apply subtyp_refl. apply subtyp_or11.
    + eapply subtyp_trans. apply sub_comm. eapply subtyp_trans. apply IHty_capbnd0.
      apply subtyp_typ; intros; simpl. apply subtyp_refl. apply subtyp_or12.
  - apply subtyp_and12.
Qed.
End RN.
(* ---------------- part S ---------------- *)
Ltac in_tac := simpl in *; repeat rewrite in_union in *; tauto.

Section Read.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma defs_varkinds_has_fld : forall G ds a y, defs_varkinds G ds -> defs_has ds (def_fld a (avar_f y)) -> ctx_k G y v_loc.
Proof.
  induction 1; unfold defs_has; simpl; intros; try discriminate.
  case_if.
  - inversion H1; subst. inversion H0; auto.
  - apply IHdefs_varkinds. auto.
Qed.

Lemma fresh1 : forall L x, fresh L 1 (x :: nil) -> x \notin L.
Proof. intros. simpl in H. destruct H. auto. Qed.

Lemma sg_props : forall (L: fset var) w0, w0 \in L ->
  let sg := fun v => If v \in L then v else w0 in
  fixes sg L /\ (forall v, sg v \in L).
Proof.
  intros. split.
  - intros v Hv. subst sg. simpl. case_if; auto; contradiction.
  - intros v. subst sg. simpl. case_if; auto.
Qed.

Lemma fv_rn_in : forall sg (L: fset var) T x, (forall v, sg v \in L) -> x \in fv (rn_typ sg T) -> x \in L.
Proof. intros. apply fv_rn_typ in H0. destruct H0 as [v [_ ?]]. subst. auto. Qed.

Lemma Mut_drop_muttop : forall G T, inert G -> Mut G (T :: typ_mut_marker typ_top :: nil) -> Mut G (T :: nil).
Proof.
  intros G T H H0. eapply Mut_Mrep; eauto.
  - unfold nonM_sub. simpl. intros X [? | [? | []]] Hn; subst; auto. exfalso. apply Hn. unfold isM; eauto.
  - unfold MRB. intros z Γ HE. apply (proj1 (@EM_drop _ Hmm G H typ_top _ passive_top)).
    eapply Emp_mono; eauto. unfold lsub. intros Y HY. apply lin_app in HY. simpl. rewrite lin_app.
    destruct HY as [HY | HY]; auto. apply lin_map_inv in HY. destruct HY as [U [HU ?]]; subst.
    apply lin_mbounds in HU. destruct HU as [S [c HU]]. simpl in HU. destruct HU as [HU | [HU | []]].
    + subst. right. left. destruct c. simpl. left. reflexivity.
    + inversion HU; subst. left. reflexivity.
Qed.



Lemma in_fvc : forall t s Sigma e Lv x,
  x \in fv t \/ x \in fv s \/ x \in dom Sigma \/ x \in fv_env Sigma \/ x \in dom e \/ x \in fv_env e \/ x \in Lv ->
  x \in fv_config (config_mk t s Sigma e Lv).
Proof. intros. simpl. repeat rewrite in_union. tauto. Qed.

Lemma step_read : forall G yObj wObj m Sigma e Lv yVal wVal ds fs U,
  Inv G (config_mk (trm_read (avar_f wObj) m) fs Sigma e Lv) U ->
  wVal \notin fv_config (config_mk (trm_read (avar_f wObj) m) fs Sigma e Lv) ->
  binds wObj yObj e -> binds yObj (item_obj ds) Sigma -> defs_has ds (def_fld m (avar_f yVal)) ->
  let C := config_mk (trm_read (avar_f wObj) m) fs Sigma e Lv in
  let C' := config_mk (trm_var (avar_f wVal)) fs Sigma (e & wVal ~ yVal) (fv_config C) in
  exists G', ctx_extp G G' /\ (forall v, v \in ctx_dom G' -> v \notin ctx_dom G -> v \notin ctx_fv G) /\
    Inv G' C' U /\ (forall K eK, KOK G' K (e & wVal ~ yVal) eK -> BackP K eK C C').
Proof.
  intros G yObj wObj m Sigma e Lv yVal wVal ds fs U HI Hfr Hbo Hbs Hds C C'.
  destruct HI as [Hi [Hh [[T [Hs Ht]] [Hf1 [Hf2 Hfv]]]]].
  pose proof Hh as Hh'. destruct Hh' as [Hok [Hwk [HokS [Hoke [Hkl [Hkr [Hrc Hitems]]]]]]].
  destruct (inv_trm_read Hmm Ht) as [S [T' [U' [Hvo [Hfo [Hvpa Hsub]]]]]].
  set (L0 := fv_config C).
  assert (HwL: wObj \in L0) by (apply in_fvc; left; simpl; apply in_singleton_self).
  destruct (sg_props HwL) as [Hfix Hin]. set (sg := fun v => If v \in L0 then v else wObj) in *.
  assert (HfG: fixes sg (ctx_vars G)) by (intros v Hv; apply Hfix; apply Hfv; unfold ctx_vars in Hv; in_tac).
  assert (Hfe: fixes sg (env_vars e)) by (intros v Hv; apply Hfix; apply in_fvc; unfold env_vars in Hv; in_tac).
  assert (HB0: HB sg G G e) by (apply HB_fix; auto).
  assert (HE0: HE sg e e) by (apply HE_fix; auto).
  assert (Hsw: sg wObj = wObj) by (apply Hfix; auto).
  pose proof (morph_var Hfo HB0 HE0) as Hfo'. rewrite Hsw in Hfo'. simpl in Hfo'.
  pose proof (@morph_vpa _ G e wObj T' U' Hvpa sg G e HB0 HE0) as Hvpa'. rewrite Hsw in Hvpa'.
  pose proof (morph_sub Hsub HB0 HE0) as Hsub'.
  assert (Hs': ty_stack G e (rn_typ sg T) fs U).
  { apply ty_stack_rn; auto. intros v Hv. apply Hfix. unfold ctx_vars, env_vars in Hv. repeat rewrite in_union in Hv.
    repeat destruct Hv as [Hv | Hv];
      first [ apply Hfv; in_tac | apply in_fvc; simpl; tauto ]. }
  set (T1 := rn_typ sg T') in *. set (U1 := rn_typ sg U') in *. set (T0 := rn_typ sg T) in *.
  unfold viewpoint_adapt in Hvpa'. rewrite mm_vpa in Hvpa'; auto. inversion Hvpa'; subst.
  rename Tstrip into Ts. rename Tcap into Tc. rename H0 into Hicp. rename H7 into Hcpb. rename H into HU1.
  assert (HfvU1: forall x, x \in fv U1 -> x \in L0) by (intros x Hx; apply (@fv_rn_in sg L0 U' x Hin Hx)).
  assert (HfvTc: forall x, x \in fv Tc -> x \in L0).
  { intros. apply HfvU1. rewrite <- HU1. simpl. repeat rewrite in_union. tauto. }
  (* canonical forms and heap object *)
  destruct (renv_corr_binds Hmm Hi Hrc Hbo) as [Uo [Tbw [Hbwo [Hbyo _]]]].
  destruct (cf_fld Hmm Hi Hrc Hfo') as [Uw [Hpw [HSU HUT]]].
  destruct (prec_fld_of_obj Hmm Hi Hrc (tyq_var_binds Hbo) Hpw) as [Tf [Hpy HqUT]].
  assert (HyObj: yObj \in dom Sigma) by (eapply binds_in_dom; eauto).
  destruct (ty_item_inv Hmm Hi (Hitems _ HyObj)) as [U0 [Tb0 [ds0 [Hb0 [Hbs0 [Hty0 Hvk0]]]]]].
  pose proof (binds_functional Hbs0 Hbs) as Hq. inversion Hq; subst ds0. clear Hq.
  pose proof (ctx_binds_func Hb0 Hbyo) as Hq2. unfold objref in Hq2. inversion Hq2; subst U0 Tb0. clear Hq2.
  destruct (defs_has_typing Hty0 Hds) as [D [HtyD [HcD HlD]]].
  inversion HtyD; subst.
  cbn [ctx_obj] in *.
  match goal with H: G ⁏ e ⊢ yVal ∶ ?X |- _ => rename H into HyV; rename X into Tf2 end.
  assert (Hp2: prec G yObj (typ_rcd (dec_fld m Tf2 Tf2))) by (eapply prec_rcomp; eauto).
  pose proof (prec_dec_uniq Hmm Hi Hp2 Hpy eq_refl) as Hq3. inversion Hq3; subst Tf2. clear Hq3.
  assert (HyT1: G ⁏ e ⊢ yVal ∶ T1).
  { eapply ty_var_sub; [exact HyV | ]. eapply subtyp_trans; [ | exact HUT]. apply subtyp_tyq. apply tyq_typ_sym. auto. }
  destruct (defs_varkinds_has_fld Hvk0 Hds) as [Ty [G3 HkV]].
  pose proof (ctx_binds_k_after_binds HkV) as HbV.
  destruct (inert_binds Hmm Hi HbV) as [Uv [Tbv [HTy [HrUv [HiUv HnUv]]]]]. subst Ty.
  pose proof (inert_binds_loc Hmm Hi HkV) as HTbv. subst Tbv.
  set (Tbn := typ_or Tc (typ_sel (avar_f wObj) M (avar_b 0))).
  assert (HnL: forall x, x \in L0 -> x <> wVal) by (intros x Hx Heq; subst; apply Hfr; auto).
  assert (HnG: wVal \notin ctx_dom G) by (intro Hx; apply (HnL wVal); auto; apply Hfv; in_tac).
  assert (HnGf: wVal \notin ctx_fv G) by (intro Hx; apply (HnL wVal); auto; apply Hfv; in_tac).
  assert (Hne: wVal \notin dom e) by (intro Hx; apply (HnL wVal); auto; apply in_fvc; in_tac).
  assert (HwO: wObj <> wVal) by (apply HnL; auto).
  assert (HyV2: yVal <> wVal) by (intro; subst; apply HnG; eapply ctx_binds_dom; eauto).
  assert (HnT: wVal \notin fv (objref Uv Tbn)).
  { intro Hx. simpl in Hx. repeat rewrite in_union in Hx. repeat destruct Hx as [Hx | Hx];
    first [ rewrite in_empty in Hx; contradiction | rewrite in_singleton in Hx; auto
          | solve [apply HnGf; apply (ctx_binds_fv HbV); simpl; repeat rewrite in_union; auto]
          | solve [apply (HnL wVal (HfvTc _ Hx)); reflexivity] ]. }
  set (G' := ctx_push G wVal v_ref (objref Uv Tbn)).
  assert (Hext: ctx_extp G G') by (apply cp_push; auto; apply cp_refl).
  assert (Hee: env_ext e (e & wVal ~ yVal)) by (apply env_ext_push; auto).
  assert (Hi': inert G').
  { apply inert_push; auto. constructor. apply inert_typ_obj; auto.
    unfold refcap_inert_type. rewrite mm_refcaps; auto. constructor. }
  assert (Hrc': renv_corr G' (e & wVal ~ yVal)).
  { eapply renv_corr_ref with (G2 := G); [apply ctx_binds_k_e | exact HkV | | eapply renv_corr_extp; eauto].
    unfold objref. apply typ_corr_obj. rewrite mm_corr; auto. exists Tbn. split; reflexivity. }
  assert (HbwG: ctx_binds wVal (objref Uv Tbn) G') by apply ctx_binds_e.
  assert (HbyG: ctx_binds yVal (objref Uv typ_bot) G') by (apply ctx_binds_n; auto).
  exists G'. split; [exact Hext | split; [ | split]].
  - intros v Hv Hn. simpl in Hv. rewrite in_union in Hv. destruct Hv as [Hv | Hv]; [ | contradiction].
    rewrite in_singleton in Hv. subst. auto.
  - unfold C'. simpl. splits; auto.
    + hnf. splits;
        [ apply ctx_ok_push; auto | constructor; auto | auto | apply ok_push; auto
        | simpl; case_if; try discriminate; auto
        | simpl; case_if; try congruence; rewrite Hkr, dom_push; auto
        | auto | intros x Hx; apply (@ty_item_extp _ Hmm G G' e (e & wVal ~ yVal) Sigma Sigma x Hi (Hitems x Hx) Hext Hee); auto ].
    + exists T0. split.
      * eapply ty_stack_weaken; eauto.
      * apply ty_trm_var. intros; apply ctx_vis_e.
        eapply ty_var_sub; [ | eapply weaken_sub; [exact Hsub' | apply ctx_extp_ext; auto | auto]].
        rewrite <- HU1. apply ty_var_and.
        -- apply (@icp_lemma _ Hmm G' (e & wVal ~ yVal) yVal wVal Uv typ_bot Tbn T1 Ts); auto.
           ++ apply tyq_var_sym. apply tyq_var_binds. apply binds_push_eq.
           ++ eapply weaken_var; eauto. apply ctx_extp_ext; auto.
           ++ eapply weaken_incap; eauto. apply ctx_extp_ext; auto.
        -- eapply ty_var_sub. apply ty_var_var. exact HbwG. apply subtyp_and12.
    + unfold all_tfree_k. intros v Hv. inversion Hv; subst. exists (objref Uv Tbn) G. apply ctx_binds_k_e.
    + eapply all_tfree_k_extp; eauto.
    + intros x Hx. assert (Hx2: x = wVal \/ x \in L0).
      { simpl in Hx. repeat rewrite in_union in Hx. repeat destruct Hx as [Hx | Hx];
        first [ solve [rewrite in_singleton in Hx; subst; auto]
              | solve [rewrite in_singleton in Hx; subst; right; auto]
              | solve [rewrite in_empty in Hx; contradiction]
              | solve [right; apply Hfv; in_tac]
              | solve [right; apply HfvTc; auto]
              | solve [right; apply Hfv; apply (ctx_binds_fv HbV) in Hx; in_tac]
              | solve [right; apply Hfv; assert (x \in ctx_fv G) by (apply (ctx_binds_fv HbV); simpl; rewrite in_union; auto); in_tac] ]. }
      change (x \in fv_config (config_mk (trm_var (avar_f wVal)) fs Sigma (e & wVal ~ yVal) L0)).
      destruct Hx2 as [? | ?].
      * subst. apply in_fvc. left. simpl. apply in_singleton_self.
      * apply in_Lv. auto.
  - intros K eK [HK1 [HK2 [HK3 HK4]]]. apply back_same_heap. intros w y Htf Hb Hmw.
    destruct Htf as [Htf | Htf].
    + inversion Htf; subst. apply binds_push_eq_inv in Hb. subst y. left.
      assert (HKw: ctx_binds wVal (objref Uv Tbn) K) by (eapply ctx_ext_binds; [apply ctx_extp_ext; eauto | auto]).
      destruct (cf_mut Hmm HK2 HK3 Hmw) as [Tb [HpT Htb]].
      assert (Tb = Tbn) by (eapply prec_mut_uniq; eauto; eapply prec_mut; eauto). subst Tb.
      assert (HEz: forall z, Emp K (typ_or (open_rec 0 z Tc) (typ_sel (avar_f wObj) M (avar_f z)) :: nil)).
      { intros z. assert (Hbot0: Emp K (typ_bot :: nil)) by (apply E_bot; simpl; auto).
        pose proof (proj1 (EM_tsub Hmm HK2 HK3 (Htb z) nil) Hbot0) as Hz.
        assert (Heqo: open_rec 0 z Tbn = typ_or (open_rec 0 z Tc) (typ_sel (avar_f wObj) M (avar_f z)))
          by (unfold Tbn; simpl; case_if; auto; congruence).
        rewrite Heqo in Hz. exact Hz. }
      assert (HKG: ctx_extp G K) by (eapply ctx_extp_trans; eauto).
      assert (HpO: prec K wObj (typ_mut_marker Tbw)) by (eapply prec_extp; eauto; eapply prec_mut; eauto).
      assert (HmO: K ⁏ eK ⊢ wObj ∶ typ_mut_marker typ_bot).
      { eapply ty_var_sub. eapply prec_typing; eauto. apply subtyp_typ; intros z; simpl. apply subtyp_refl.
        assert (Emp K (open_rec 0 z Tbw :: nil)).
        { eapply (Emp_rel Hmm HK2); [ | eapply Rel_sel; eauto].
          eapply (Emp_rel Hmm HK2); [apply (HEz z) | apply Rel_or_r]. }
        pose proof ((proj1 (Emp_sound_all Hmm HK2 eK)) _ H). simpl in H0.
        eapply subtyp_trans; [ | exact H0]. apply subtyp_and2. apply subtyp_refl. apply subtyp_top. }
      assert (HMRo: MR K eK C yObj) by (eapply mr_trm; eauto; left; apply tfree_trm_read).
      eapply mr_fld; eauto.
      assert (HmT: Mut K (typ_rcd (dec_typ M typ_bot Tc) :: nil)).
      { apply M_decl with (L := \{}). intros z _. simpl.
        eapply (Emp_rel Hmm HK2); [apply (HEz z) | apply Rel_or_l]. }
      assert (Hc1: tsub K eK (typ_and T1 (typ_mut_marker typ_top)) (typ_rcd (dec_typ M typ_bot Tc))).
      { apply gen_tsub; auto. apply cpb_mut_top. eapply weaken_capbnd; eauto. apply ctx_extp_ext; auto. eapply env_ext_trans; eauto. }
      pose proof (proj2 (EM_tsub Hmm HK2 HK3 Hc1 nil) HmT) as Hm1.
      eapply (Mut_rel Hmm HK2) in Hm1; [ | apply Rel_and]. apply Mut_drop_muttop in Hm1; auto.
      assert (Hc2: tsub K eK Tf T1).
      { apply gen_tsub; auto. eapply weaken_sub; [ | apply ctx_extp_ext; eauto | ].
        eapply subtyp_trans; [ | exact HUT]. apply subtyp_tyq. apply tyq_typ_sym. exact HqUT.
        eapply env_ext_trans; eauto. }
      pose proof (proj2 (EM_tsub Hmm HK2 HK3 Hc2 nil) Hm1) as Hm2.
      pose proof ((proj2 (Emp_sound_all Hmm HK2 eK)) _ Hm2) as Hs2. simpl in Hs2.
      eapply ty_var_sub. eapply prec_typing; eauto. eapply prec_extp; eauto.
      apply subtyp_fld. apply subtyp_bot.
      eapply subtyp_trans; [ | exact Hs2]. apply subtyp_and2. apply subtyp_refl. apply subtyp_top.
    + assert (w <> wVal) by (apply HnL; apply in_fvc; right; left; apply tfree_stack_fv; auto).
      apply binds_push_neq_inv in Hb; auto. left. eapply mr_trm; eauto.
Qed.
End Read.
(* ---------------- part T ---------------- *)

Section Call.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Definition sg2 (x a y b: var) := upd (upd (fun v => v) x a) y b.

Lemma sg2_x : forall x a y b, x <> y -> sg2 x a y b x = a.
Proof. intros. unfold sg2. rewrite upd_neq, upd_eq; auto. Qed.
Lemma sg2_y : forall x a y b, sg2 x a y b y = b.
Proof. intros. unfold sg2. rewrite upd_eq; auto. Qed.
Lemma sg2_o : forall x a y b v, v <> x -> v <> y -> sg2 x a y b v = v.
Proof. intros. unfold sg2. rewrite !upd_neq; auto. Qed.

Lemma rn_sg2_typ : forall x a y b T, x \notin fv T -> y \notin fv T -> rn_typ (sg2 x a y b) T = T.
Proof. intros. unfold sg2. rewrite !rn_typ_upd_notin, rn_id_typ; auto. Qed.

Lemma rn_sg2_trm : forall x a y b (t: trm), x \notin fv t -> y \notin fv t -> rn_trm (sg2 x a y b) t = t.
Proof. intros. unfold sg2. rewrite !rn_trm_upd_notin, rn_id_trm; auto. Qed.

(* substitution of one variable in subtyping *)
Lemma subst_sub1 : forall G x vk S e A B y, ctx_push G x vk S ⁏ e ⊢ A <: B ->
  x \notin ctx_vars G \u env_vars e \u fv S -> G ⁏ e ⊢ y ∶ S ->
  G ⁏ e ⊢ rn_typ (upd (fun v => v) x y) A <: rn_typ (upd (fun v => v) x y) B.
Proof.
  intros. eapply morph_sub; eauto.
  - unfold HB. intros. apply ctx_binds_push_inv in H2. destruct H2 as [[? ?] | [? ?]]; subst.
    + rewrite upd_eq, rn_typ_upd_notin, rn_id_typ by fr. eapply weaken_var; eauto. apply env_ext_refl.
    + rewrite upd_neq; auto. rewrite rn_typ_upd_notin, rn_id_typ.
      * apply ty_var_var. eapply ctx_ext_binds; eauto.
      * intro. assert (x \in ctx_vars G) by (unfold ctx_vars; rewrite in_union; right; eapply ctx_binds_fv; eauto). fr.
  - apply HE_upd. fr. apply HE_id. apply env_ext_refl.
Qed.

(* substitution of the two method variables *)
Lemma subst_sub2 : forall G x y TZ TC e A B a b,
  ctx_push (ctx_push G x v_par TZ) y v_recv TC ⁏ e ⊢ A <: B ->
  x \notin ctx_vars G \u env_vars e \u fv TZ -> y \notin ctx_vars G \u env_vars e \u fv TZ \u \{x} ->
  G ⁏ e ⊢ a ∶ TZ -> G ⁏ e ⊢ b ∶ rn_typ (sg2 x a y b) TC ->
  G ⁏ e ⊢ rn_typ (sg2 x a y b) A <: rn_typ (sg2 x a y b) B.
Proof.
  intros. assert (Hxy: x <> y) by (intro; subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end).
  eapply morph_sub; eauto.
  - unfold HB. intros. apply ctx_binds_push_inv in H4. destruct H4 as [[? ?] | [? H4]]; subst.
    + rewrite sg2_y. eapply weaken_var; eauto. apply env_ext_refl.
    + apply ctx_binds_push_inv in H4. destruct H4 as [[? ?] | [? H4]]; subst.
      * rewrite sg2_x, rn_sg2_typ by (auto; fr). eapply weaken_var; eauto. apply env_ext_refl.
      * rewrite sg2_o by auto. rewrite rn_sg2_typ.
        -- apply ty_var_var. eapply ctx_ext_binds; eauto.
        -- intro. assert (x \in ctx_vars G) by (unfold ctx_vars; rewrite in_union; right; eapply ctx_binds_fv; eauto). fr.
        -- intro. assert (y \in ctx_vars G) by (unfold ctx_vars; rewrite in_union; right; eapply ctx_binds_fv; eauto). fr.
  - unfold sg2. apply HE_upd. fr. apply HE_upd. fr. apply HE_id. apply env_ext_refl.
Qed.



Lemma subst_body : forall G x y TZ TC e (t: trm) T a b,
  ctx_push (ctx_push (ctx_hide G) x v_par TZ) y v_recv TC ⁏ e ⊢ t ∶ T ->
  x \notin ctx_vars G \u env_vars e \u fv TZ -> y \notin ctx_vars G \u env_vars e \u fv TZ \u \{x} ->
  G ⁏ e ⊢ a ∶ TZ -> G ⁏ e ⊢ b ∶ rn_typ (sg2 x a y b) TC -> ctx_vis G a -> ctx_vis G b ->
  G ⁏ e ⊢ rn_trm (sg2 x a y b) t ∶ rn_typ (sg2 x a y b) T.
Proof.
  intros. assert (Hxy: x <> y) by (intro; subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end).
  pose proof ((proj1 morph_trm_all) _ _ _ _ _ H (sg2 x a y b) G e). simpl in H6. apply H6; auto.
  - unfold HB. intros. apply ctx_binds_push_inv in H7. destruct H7 as [[? ?] | [? H7]]; subst.
    + rewrite sg2_y. eapply weaken_var; eauto. apply env_ext_refl.
    + apply ctx_binds_push_inv in H7. destruct H7 as [[? ?] | [? H7]]; subst.
      * rewrite sg2_x, rn_sg2_typ by (auto; fr). eapply weaken_var; eauto. apply env_ext_refl.
      * inversion H7; subst. rewrite sg2_o by auto. rewrite rn_sg2_typ.
        -- apply ty_var_var. eapply ctx_ext_binds; eauto.
        -- intro. assert (x \in ctx_vars G) by (unfold ctx_vars; rewrite in_union; right; eapply ctx_binds_fv; eauto). fr.
        -- intro. assert (y \in ctx_vars G) by (unfold ctx_vars; rewrite in_union; right; eapply ctx_binds_fv; eauto). fr.
  - unfold sg2. apply HE_upd. fr. apply HE_upd. fr. apply HE_id. apply env_ext_refl.
  - unfold HV. intros. apply ctx_vis_push_inv in H7. destruct H7 as [? | H7]; subst.
    + rewrite sg2_y. auto.
    + apply ctx_vis_push_inv in H7. destruct H7 as [? | H7]; subst.
      * rewrite sg2_x; auto.
      * inversion H7.
Qed.



Lemma tfree_open2 : forall v (t: trm) a b, tfree v (open_rec 0 a (open_rec 1 b t)) -> v = a \/ v = b \/ tfree v t.
Proof.
  intros. apply tfree_open in H. destruct H; auto. apply tfree_open in H. destruct H; auto.
Qed.

Lemma step_call : forall G yObj wObj m Sigma e Lv wArg t ds fs U,
  Inv G (config_mk (trm_call (avar_f wObj) m (avar_f wArg)) fs Sigma e Lv) U ->
  binds yObj (item_obj ds) Sigma -> defs_has ds (def_met m t) -> binds wObj yObj e ->
  let C := config_mk (trm_call (avar_f wObj) m (avar_f wArg)) fs Sigma e Lv in
  let C' := config_mk (open_rec 0 wArg (open_rec 1 wObj t)) fs Sigma e (fv_config C) in
  Inv G C' U /\ forall K eK, BackP K eK C C'.
Proof.
  intros G yObj wObj m Sigma e Lv wArg t ds fs U HI Hbs Hds Hbo C C'.
  destruct HI as [Hi [Hh [[T [Hs Ht]] [Hf1 [Hf2 Hfv]]]]].
  pose proof Hh as Hh'. destruct Hh' as [Hok [Hwk [HokS [Hoke [Hkl [Hkr [Hrc Hitems]]]]]]].
  destruct (inv_trm_call Hmm Ht) as [TC [TZ [TR [Hvo [Hva [Hmo [HwA [HTC Hres]]]]]]]].
  destruct (renv_corr_binds Hmm Hi Hrc Hbo) as [Uo [Tbw [Hbwo [Hbyo _]]]].
  destruct (cf_met Hmm Hi Hrc Hmo) as [TC' [TZ' [TR' [Hpw [L1 [HZ [HC HR]]]]]]].
  destruct (prec_corr Hmm Hi Hrc (tyq_var_binds Hbo) Hpw (prec_met_record Hmm Hi Hpw)) as [D' [HpD' [HqD' _]]].
  destruct (tyq_inv_rcd_met HqD') as [TC2 [TZ2 [TR2 [HeqD [Hq1 [Hq2 Hq3]]]]]]. rewrite HeqD in HpD'.
  assert (HyObj: yObj \in dom Sigma) by (eapply binds_in_dom; eauto).
  destruct (ty_item_inv Hmm Hi (Hitems _ HyObj)) as [U0 [Tb0 [ds0 [Hb0 [Hbs0 [Hty0 Hvk0]]]]]].
  pose proof (binds_functional Hbs0 Hbs) as Hq. inversion Hq; subst ds0. clear Hq.
  pose proof (ctx_binds_func Hb0 Hbyo) as Hq2'. unfold objref in Hq2'. inversion Hq2'; subst U0 Tb0. clear Hq2'.
  destruct (defs_has_typing Hty0 Hds) as [D [HtyD [HcD HlD]]].
  assert (HpD: prec G yObj (typ_rcd D)) by (eapply prec_rcomp; eauto).
  pose proof (prec_dec_uniq Hmm Hi HpD HpD' HlD) as HeqD2. subst D.
  assert (Hnt: forall v, ~ tfree v t) by (intros; eapply met_body_no_tfree; eauto).
  inversion HtyD; subst.
  match goal with H: forall xz, xz \notin ?L2 -> _ |- _ => rename H into Hbody end. rename L into L2.
  pick_x0 (L1 \u L2 \u ctx_vars G \u env_vars e \u fv t \u fv TC2 \u fv TZ2 \u fv TR2 \u fv Uo \u fv TC \u fv TZ \u fv TR
           \u fv TC' \u fv TR' \u \{wObj} \u \{wArg} \u \{yObj}) xz.
  pick_x0 (L1 \u L2 \u ctx_vars G \u env_vars e \u fv t \u fv TC2 \u fv TZ2 \u fv TR2 \u fv Uo \u fv TC \u fv TZ \u fv TR
           \u fv TC' \u fv TR' \u \{wObj} \u \{wArg} \u \{yObj} \u \{xz}) xc.
  assert (Hxy: xz <> xc) by (intro; subst; fr; match goal with H: ?z \notin \{?z} |- _ => apply H; apply in_singleton_self end).
  assert (HwTZ: G ⁏ e ⊢ wArg ∶ TZ) by auto.
  assert (HwTZ2: G ⁏ e ⊢ wArg ∶ TZ2).
  { eapply ty_var_sub; eauto. eapply subtyp_trans; eauto. apply subtyp_tyq; auto. }
  assert (HTCC: G ⁏ e ⊢ open_rec 0 wArg TC <: open_rec 0 wArg TC').
  { pose proof (@subst_sub1 G xz v_par TZ e (open_rec 0 xz TC) (open_rec 0 xz TC') wArg (HC xz ltac:(fr)) ltac:(fr) HwTZ).
    rewrite !rn_open_typ, upd_eq, !rn_typ_upd_notin, !rn_id_typ in H by fr. auto. }
  assert (Hindo: typ_indep_b 0 Uo) by (destruct (inert_binds Hmm Hi Hbwo) as [? [? [Heq [_ [? _]]]]]; inversion Heq; subst; auto).
  assert (HoW: G ⁏ e ⊢ wObj ∶ open_rec 0 wObj Uo).
  { apply prec_typing; auto. apply pr_bnd. eapply pr_and1. apply pr_binds. eauto. }
  assert (HoY: G ⁏ e ⊢ wObj ∶ open_rec 0 yObj Uo).
  { eapply ty_var_sub; eauto. apply subtyp_tyq. apply tyq_open; auto. apply tyq_var_binds; auto. }
  pose proof (Hbody xz ltac:(fr) xc ltac:(auto) ltac:(fr)) as Hb.
  rewrite ctx_obj_met_eq in Hb. unfold vh in Hb. rewrite mm_vis in Hb; auto. simpl in Hb.
  pose proof (@subst_body G xz xc TZ2 _ e _ _ wArg wObj Hb ltac:(fr) ltac:(fr) HwTZ2) as Hsb.
  assert (Heq1: rn_typ (sg2 xz wArg xc wObj) (typ_and (open_rec 0 xz TC2) (typ_and (open_rec 0 yObj Uo) (open_rec 0 xc Uo)))
               = typ_and (open_rec 0 wArg TC2) (typ_and (open_rec 0 yObj Uo) (open_rec 0 wObj Uo))).
  { simpl. rewrite !rn_open_typ, sg2_x, sg2_y, (@sg2_o xz wArg xc wObj yObj), !rn_sg2_typ; auto; fr. }
  rewrite Heq1 in Hsb.
  assert (Hw2: G ⁏ e ⊢ wObj ∶ typ_and (open_rec 0 wArg TC2) (typ_and (open_rec 0 yObj Uo) (open_rec 0 wObj Uo))).
  { apply ty_var_and; [ | apply ty_var_and; auto].
    eapply ty_var_sub; [exact HTC | ]. eapply subtyp_trans; [exact HTCC | ]. apply subtyp_tyq; auto. }
  specialize (Hsb Hw2 Hva Hvo).
  rewrite !rn_open_trm, !rn_open_typ, sg2_x, sg2_y, rn_sg2_trm, rn_sg2_typ in Hsb by (auto; fr).
  assert (HRR: G ⁏ e ⊢ open_rec 0 wArg (open_rec 1 wObj TR') <: open_rec 0 wArg (open_rec 1 wObj TR)).
  { pose proof (@subst_sub2 G xz xc TZ (open_rec 0 xz TC) e _ _ wArg wObj (HR xz ltac:(fr) xc ltac:(auto) ltac:(fr)) ltac:(fr) ltac:(fr) HwTZ) as Hs2.
    rewrite !rn_open_typ, sg2_x, sg2_y, !rn_sg2_typ in Hs2 by (auto; fr). auto. }
  assert (Hnew: G ⁏ e ⊢ open_rec 0 wArg (open_rec 1 wObj t) ∶ T).
  { eapply ty_trm_sub; eauto. eapply subtyp_trans; [ | exact Hres]. eapply subtyp_trans; [ | exact HRR].
    apply subtyp_tyq. apply tyq_typ_sym. auto. }
  split.
  - unfold C'. simpl. splits; eauto.
    + unfold all_tfree_k in *. intros v Hv. apply tfree_open2 in Hv. destruct Hv as [? | [? | ?]]; subst.
      * apply Hf1. apply tfree_trm_call_r.
      * apply Hf1. apply tfree_trm_call_l.
      * exfalso. eapply Hnt; eauto.
    + intros. apply (@in_Lv (open_rec 0 wArg (open_rec 1 wObj t)) fs Sigma e). apply Hfv. auto.
  - intros K eK. apply back_same_heap. intros w y Htf Hbw Hm. left. eapply mr_trm; eauto.
    destruct Htf as [Htf | Htf]; auto. apply tfree_open2 in Htf. destruct Htf as [? | [? | ?]]; subst.
    + left. apply tfree_trm_call_r.
    + left. apply tfree_trm_call_l.
    + exfalso. eapply Hnt; eauto.
Qed.
End Call.
(* ---------------- part U ---------------- *)

Lemma open_avar_inj : forall k x (a b: avar), x \notin fv a -> x \notin fv b -> open_rec k x a = open_rec k x b -> a = b.
Proof.
  intros. destruct a; destruct b; simpl in *; repeat case_if; inversion H1; subst; auto.
  - exfalso. apply H0. apply in_singleton_self.
  - exfalso. apply H. apply in_singleton_self.
Qed.

Lemma open_inj_all : forall x,
  (forall (A: typ) k B, x \notin fv A -> x \notin fv B -> open_rec k x A = open_rec k x B -> A = B) /\
  (forall D k D', x \notin fv_dec D -> x \notin fv_dec D' -> open_rec_dec k x D = open_rec_dec k x D' -> D = D').
Proof.
  intros x. apply typ_dec_mutind; intros.
  all: match goal with |- _ = ?B => destruct B end; simpl in *; try discriminate; auto.
  all: match goal with H: _ = _ |- _ => injection H; intros; subst end.
  all: repeat rewrite notin_union in *; repeat match goal with H: _ /\ _ |- _ => destruct H end.
  all: f_equal.
  all: first [ eapply open_avar_inj; eauto
             | match goal with IH: forall k B, _ -> _ -> _ -> ?A = B |- ?A = _ => eapply IH; eauto end
             | match goal with IH: forall k D', _ -> _ -> _ -> ?A = D' |- ?A = _ => eapply IH; eauto end ].
Qed.

Lemma open_inj : forall (A B: typ) k x, x \notin fv A -> x \notin fv B -> open_rec k x A = open_rec k x B -> A = B.
Proof. intros. eapply open_inj_all; eauto. Qed.

Lemma record_dec_open_inv : forall D k x, record_dec (open_rec_dec k x D) -> x \notin fv_dec D -> record_dec D.
Proof.
  intros. destruct D; simpl in *; inversion H; subst; repeat rewrite notin_union in *;
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
  - assert (t0 = t1) by (eapply open_inj; eauto). subst. constructor.
  - destruct t0; simpl in *; try discriminate. constructor.
  - assert (t = t0) by (eapply open_inj; eauto). subst. constructor.
  - constructor.
Qed.

Lemma record_typ_open_inv0 : forall T' ls, record_typ T' ls -> forall T k x, T' = open_rec k x T -> x \notin fv T -> record_typ T ls.
Proof.
  induction 1; intros T0 k x Heq Hx.
  - destruct T0; simpl in Heq; try discriminate. inversion Heq; subst.
    apply rt_one. eapply record_dec_open_inv; eauto. rewrite label_open_dec. auto.
  - destruct T0; simpl in Heq; try discriminate. inversion Heq; subst.
    simpl in Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
    destruct T0_2; simpl in *; try discriminate.
    match goal with H: typ_rcd D = typ_rcd _ |- _ => inversion H; subst end.
    apply rt_cons; auto.
    + eapply IHrecord_typ; eauto.
    + eapply record_dec_open_inv; eauto.
    + rewrite label_open_dec. auto.
Qed.

Lemma record_typ_open_inv : forall T ls k x, record_typ (open_rec k x T) ls -> x \notin fv T -> record_typ T ls.
Proof. intros. eapply record_typ_open_inv0; eauto. Qed.

Section Lit.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma ty_def_record : forall G Go e d D, G §§ Go ⁏ e ⊢ d ∶d D -> record_dec D /\ label_of D = label_of d.
Proof. intros. inversion H; subst; split; auto; constructor. Qed.

Lemma defs_record : forall G Go e (ds: defs) R, G §§ Go ⁏ e ⊢ ds ∶ R ->
  exists ls, record_typ R ls /\ forall l, l \in ls -> get_def l ds <> None.
Proof.
  intros G Go e ds R H. remember Go as Go'. induction H; subst.
  - destruct (ty_def_record H). exists \{label_of D}. split.
    + apply rt_one; auto.
    + intros. rewrite in_singleton in H2. subst. simpl. case_if; congruence.
  - destruct (IHty_defs eq_refl) as [ls [Hr Hl]]. destruct (ty_def_record H0) as [Hrd Hld].
    exists (union ls \{label_of D}). split.
    + apply rt_cons; auto. intro Hc. apply (Hl _ Hc). rewrite Hld. auto.
    + intros l Hl2. simpl. rewrite in_union, in_singleton in Hl2. case_if; try congruence.
      destruct Hl2; subst; auto.
Qed.

End Lit.

Section LitHeap.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).
Variables (G G': ctx) (e e': env var) (w y: var) (T: typ).
Hypothesis Hi : inert G.
Hypothesis Hi' : inert G'.
Hypothesis Hr' : renv_corr G' e'.
Hypothesis HxG : ctx_extp G G'.
Hypothesis Hee : env_ext e e'.
Hypothesis Hbw : ctx_binds w (objref T typ_bot) G'.
Hypothesis Hwy : binds w y e'.
Hypothesis Hind : typ_indep_b 0 T.
Hypothesis Hwg : w \notin ctx_dom G.
Hypothesis Hderef : forall x, x = w \/ x \in dom e -> exists yx, deref_base AvarSubstVar e' (avar_f x) = avar_f yx /\ binds x yx e'.

Lemma Hwy_q : e' ⊢ w ≈ y.
Proof. apply tyq_var_binds; auto. Qed.

Lemma w_open : forall G'', ctx_ext G' G'' -> G'' ⁏ e' ⊢ w ∶ open_rec 0 w T.
Proof.
  intros. eapply weaken_var; [ | eauto | apply env_ext_refl]. apply prec_typing; auto.
  apply pr_bnd. eapply pr_and1. apply pr_binds. exact Hbw.
Qed.

Lemma HB_self : HB (fun v => v) (ctx_push G w v_self (open_rec 0 w T)) G' e'.
Proof.
  unfold HB. intros. rewrite rn_id_typ. apply ctx_binds_push_inv in H. destruct H as [[? ?] | [? ?]]; subst.
  - apply w_open; auto.
  - apply ty_var_var. eapply ctx_ext_binds; eauto. eapply ctx_ext_binds; eauto. apply ctx_extp_ext; auto.
Qed.

Lemma tyq_wy : forall X n, typ_indep (avar_b n) X -> e' ⊢ open_rec n w X ≈ open_rec n y X.
Proof. intros. apply tyq_open; auto. apply Hwy_q. Qed.



Lemma tyq_lvl1 : forall X x, typ_indep (avar_b 1) X ->
  e' ⊢ open_rec 0 x (open_rec_typ 1 w X) ≈ open_rec 0 x (open_rec_typ 1 y X).
Proof.
  intros. change (open_rec_typ 1 w X) with (@open_rec typ _ 1 w X). change (open_rec_typ 1 y X) with (@open_rec typ _ 1 y X).
  rewrite (@open_comm X 0 1 x w) by lia. rewrite (@open_comm X 0 1 x y) by lia.
  apply tyq_wy. apply indep_open; auto.
Qed.

Lemma tyq_lvl2 : forall X x z, typ_indep (avar_b 2) X ->
  e' ⊢ open_rec 0 x (open_rec 1 z (open_rec_typ 2 w X)) ≈ open_rec 0 x (open_rec 1 z (open_rec_typ 2 y X)).
Proof.
  intros. change (open_rec_typ 2 w X) with (@open_rec typ _ 2 w X). change (open_rec_typ 2 y X) with (@open_rec typ _ 2 y X).
  rewrite (@open_comm X 1 2 z w) by lia. rewrite (@open_comm X 1 2 z y) by lia.
  rewrite (@open_comm (open_rec 1 z X) 0 2 x w) by lia. rewrite (@open_comm (open_rec 1 z X) 0 2 x y) by lia.
  apply tyq_wy. apply indep_open; [lia | ]. apply indep_open; auto.
Qed.

Lemma lit_heap_def : forall d D0, G §§ objctx_lit w T ⁏ e ⊢ d ∶d open_rec_dec 0 w D0 ->
  typ_indep_b 0 (typ_rcd D0) -> w \notin fv_dec D0 -> y \notin fv_dec D0 ->
  (forall x, tfree x d -> x = w \/ x \in dom e) ->
  G' §§ objctx_heap y T ⁏ e' ⊢ deref_def e' d ∶d open_rec_dec 0 y D0 /\ def_varkinds G' (deref_def e' d) /\
  (forall a x, d = def_fld a (avar_f x) -> exists Tf0, D0 = dec_fld a Tf0 Tf0 /\ G' ⁏ e' ⊢ x ∶ open_rec 0 y Tf0).
Proof.
  intros d D0 Hd HiD Hw0 Hy0 Htf. destruct D0 as [L0 S0 U0 | a S0 U0 | m TC0 TZ0 TR0]; simpl in Hd;
    inversion Hd; subst; simpl in Hw0, Hy0; repeat rewrite notin_union in Hw0, Hy0;
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
  - (* typ *)
    match goal with H: open_rec_typ 1 w S0 = open_rec_typ 1 w U0 |- _ =>
      assert (S0 = U0) by (eapply open_inj; eauto); subst end.
    inversion HiD; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end). simpl. splits.
    + apply ty_def_typ with (L := L). intros x Hx.
      match goal with H: forall x, x \notin L -> e ⊢ _ ≈ _ |- _ => eapply tyq_typ_trans; [eapply weaken_tyq; [apply H; auto | auto] | ] end.
      change (open_rec_typ 1 w U0) with (@open_rec typ _ 1 w U0). change (open_rec_typ 1 y U0) with (@open_rec typ _ 1 y U0).
      rewrite (@open_comm U0 0 1 x w) by lia. rewrite (@open_comm U0 0 1 x y) by lia.
      apply tyq_wy. apply indep_open; auto.
    + constructor.
    + intros; discriminate.
  - (* fld *)
    assert (S0 = U0) by (eapply (@open_inj S0 U0 0 w); eauto). subst.
    inversion HiD; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
    cbn [ctx_obj] in *.
    match goal with H: ctx_push G w v_self _ ⁏ e ⊢ ?t ∶ _ |- _ => rename H into Hxt; rename t into x end.
    pose proof (morph_var Hxt HB_self (HE_id Hee)) as HxW. rewrite rn_id_typ in HxW. simpl in HxW.
    assert (HxY: G' ⁏ e' ⊢ x ∶ open_rec 0 y U0).
    { eapply ty_var_sub; [exact HxW | ]. apply subtyp_tyq. apply tyq_wy. auto. }
    destruct (Hderef (Htf x (tfree_def_trm _ _))) as [yx [Hdx Hbx]].
    destruct (renv_corr_binds Hmm Hi' Hr' Hbx) as [Ux [Tbx [_ [Hbyx [_ Hkyx]]]]].
    unfold deref_def, deref, deref_avar. rewrite Hdx. simpl. splits.
    + apply ty_def_fld. intros. simpl. eapply inert_vis; eauto. simpl. eapply ref_to_loc; eauto.
    + constructor. auto.
    + intros a' x' Heq. inversion Heq; subst. exists U0. split; auto.
  - (* met *)
    inversion HiD; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
    match goal with H: forall xz, xz \notin ?L -> _ |- _ => rename H into Hbody end.
    simpl. splits.
    + apply ty_def_met with (L := L \u ctx_dom G' \u \{w} \u \{y}).
      intros xz Hxz xc Hxc Hxc2.
      pose proof (Hbody xz ltac:(fr) xc Hxc ltac:(fr)) as Hb.
      rewrite ctx_obj_met_eq in Hb |- *. unfold vh in Hb |- *. rewrite mm_vis in Hb |- *; auto. simpl in Hb |- *.
      assert (HxzG: xz \notin ctx_dom G') by fr.
      assert (HxcG: xc \notin ctx_dom (ctx_push (ctx_hide G') xz v_par (open_rec_typ 0 y TZ0))).
      { simpl. intro Hc. rewrite in_union, in_singleton in Hc. destruct Hc; auto. fr. }
      assert (HextS: ctx_ext G' (ctx_push (ctx_push (ctx_hide G') xz v_par (open_rec_typ 0 y TZ0)) xc v_recv
                (typ_and (open_rec 0 xz (open_rec_typ 1 y TC0)) (typ_and (open_rec 0 y T) (open_rec 0 xc T))))).
      { apply ce_push; auto. apply ce_push; auto. apply ce_hide. apply ce_refl. }
      assert (HBm: HB (fun v => v)
        (ctx_push (ctx_push (ctx_hide (ctx_push G w v_self (open_rec 0 w T))) xz v_par (open_rec_typ 0 w TZ0)) xc v_recv
           (typ_and (open_rec 0 xz (open_rec_typ 1 w TC0)) (typ_and (open_rec 0 w T) (open_rec 0 xc T))))
        (ctx_push (ctx_push (ctx_hide G') xz v_par (open_rec_typ 0 y TZ0)) xc v_recv
           (typ_and (open_rec 0 xz (open_rec_typ 1 y TC0)) (typ_and (open_rec 0 y T) (open_rec 0 xc T)))) e').
      { unfold HB. intros v Tv Hbv S2 Hext. rewrite rn_id_typ.
        apply ctx_binds_push_inv in Hbv. destruct Hbv as [[? ?] | [? Hbv]]; subst.
        - eapply ty_var_sub. apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_e.
          eapply weaken_sub; [ | exact Hext | apply env_ext_refl]. apply subtyp_tyq.
          apply tyq_typ_andor; [constructor | apply tyq_typ_sym; apply tyq_lvl1; auto | ].
          apply tyq_typ_andor; [constructor | apply tyq_typ_sym; apply tyq_wy; auto | apply tyq_typ_refl].
        - apply ctx_binds_push_inv in Hbv. destruct Hbv as [[? ?] | [? Hbv]]; subst.
          + eapply ty_var_sub. apply ty_var_var. eapply ctx_ext_binds; eauto. apply ctx_binds_n; auto. apply ctx_binds_e.
            eapply weaken_sub; [ | eapply ctx_ext_trans; [ | exact Hext]; apply ce_push; [ | exact HxcG]; apply ce_refl | apply env_ext_refl].
            apply subtyp_tyq. apply tyq_typ_sym. apply tyq_wy. auto.
          + inversion Hbv as [| | v0 T00 G00 Hb00]; subst. apply ctx_binds_push_inv in Hb00. destruct Hb00 as [[? ?] | [? Hbv2]]; subst.
            * apply w_open. eapply ctx_ext_trans; eauto.
            * apply ty_var_var. eapply ctx_ext_binds; [eapply ctx_ext_trans; [ | exact Hext]; eauto | ].
              eapply ctx_ext_binds; eauto. apply ctx_extp_ext; auto. }
      assert (HVm: HV (fun v => v)
        (ctx_push (ctx_push (ctx_hide (ctx_push G w v_self (open_rec 0 w T))) xz v_par (open_rec_typ 0 w TZ0)) xc v_recv
           (typ_and (open_rec 0 xz (open_rec_typ 1 w TC0)) (typ_and (open_rec 0 w T) (open_rec 0 xc T))))
        (ctx_push (ctx_push (ctx_hide G') xz v_par (open_rec_typ 0 y TZ0)) xc v_recv
           (typ_and (open_rec 0 xz (open_rec_typ 1 y TC0)) (typ_and (open_rec 0 y T) (open_rec 0 xc T))))).
      { unfold HV. intros v Hv. apply ctx_vis_push_inv in Hv. destruct Hv as [? | Hv]; subst. apply ctx_vis_e.
        apply ctx_vis_push_inv in Hv. destruct Hv as [? | Hv]; subst.
        - apply ctx_vis_n; auto. apply ctx_vis_e.
        - inversion Hv. }
      pose proof ((proj1 morph_trm_all) _ _ _ _ _ Hb (fun v => v) _ _ HBm (HE_id Hee) HVm I) as Hm.
      simpl in Hm. rewrite rn_id_trm, rn_id_typ in Hm.
      eapply ty_trm_sub; [exact Hm | ]. apply subtyp_tyq. apply tyq_lvl2. auto.
    + constructor. intros v Hv. exfalso. eapply met_body_no_tfree; eauto.
    + intros; discriminate.
Qed.


Lemma label_deref_def : forall ee d, label_of (deref_def ee d) = label_of d.
Proof. destruct d; reflexivity. Qed.

Lemma get_def_deref : forall ee l ds, get_def l (deref_defs ee ds) =
  match get_def l ds with Some d => Some (deref_def ee d) | None => None end.
Proof.
  induction ds; simpl; auto. rewrite label_deref_def. case_if; auto.
Qed.

Lemma lit_heap_defs : forall ds' R, G §§ objctx_lit w T ⁏ e ⊢ ds' ∶ R -> forall R0, R = open_rec 0 w R0 ->
  typ_indep_b 0 R0 -> w \notin fv R0 -> y \notin fv R0 -> (forall x, tfree x ds' -> x = w \/ x \in dom e) ->
  G' §§ objctx_heap y T ⁏ e' ⊢ deref_defs e' ds' ∶ open_rec 0 y R0 /\ defs_varkinds G' (deref_defs e' ds') /\
  (forall a x, defs_has ds' (def_fld a (avar_f x)) ->
     exists Tf0, rcomp R0 (typ_rcd (dec_fld a Tf0 Tf0)) /\ G' ⁏ e' ⊢ x ∶ open_rec 0 y Tf0).
Proof.
  intros ds' R H. remember (objctx_lit w T) as Go. remember G as G1. remember e as e1.
  induction H; intros R0 HR Hi0 Hw0 Hy0 Htf; subst.
  - destruct R0; simpl in HR; try discriminate. inversion HR; subst.
    destruct (lit_heap_def H Hi0 Hw0 Hy0) as [Hd1 [Hd2 Hd3]].
    { intros. apply Htf. apply tfree_defs_cons_r. auto. }
    simpl. splits.
    + apply ty_defs_one. auto.
    + constructor; auto. constructor.
    + intros a x Hh. unfold defs_has in Hh. simpl in Hh. case_if; inversion Hh; subst.
      destruct (Hd3 a x eq_refl) as [Tf0 [? ?]]. subst. exists Tf0. split; auto. apply rc_refl.
  - destruct R0; simpl in HR; try discriminate. inversion HR; subst.
    destruct R0_2; simpl in *; try discriminate. inversion H4; subst.
    inversion Hi0; subst; try (match goal with H: typ_nulary _ |- _ => inversion H end).
    simpl in Hw0, Hy0. rewrite notin_union in Hw0, Hy0. destruct Hw0, Hy0.
    destruct (IHty_defs eq_refl Hi HxG eq_refl Hee Hwg Hderef eq_refl R0_1 eq_refl ltac:(auto) ltac:(auto) ltac:(auto)) as [He1 [He2 He3]].
    { intros. apply Htf. apply tfree_defs_cons_l. auto. }
    destruct (lit_heap_def H0 ltac:(auto) ltac:(auto) ltac:(auto)) as [Hd1 [Hd2 Hd3]].
    { intros. apply Htf. apply tfree_defs_cons_r. auto. }
    simpl. splits.
    + apply ty_defs_cons; auto. unfold defs_hasnt in *. rewrite get_def_deref, label_deref_def. rewrite H1. auto.
    + constructor; auto.
    + intros a x Hh. unfold defs_has in Hh. simpl in Hh. case_if.
      * inversion Hh; subst. destruct (Hd3 a x eq_refl) as [Tf0 [? ?]]. subst. exists Tf0. split; auto.
        apply rc_r. apply rc_refl.
      * destruct (He3 a x Hh) as [Tf0 [? ?]]. exists Tf0. split; auto. apply rc_l. auto.
Qed.

End LitHeap.

Section LetObj.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma ctx_k_after_kind : forall G x vk1 T1 G1, inert G -> ctx_binds_k_after x vk1 T1 G G1 ->
  forall vk2 T2 G2, ctx_binds_k_after x vk2 T2 G G2 -> vk1 = vk2.
Proof.
  induction 2; intros vk2' T2' G2' H2; inversion H2; subst; auto; try congruence.
  inversion H; subst. eapply IHctx_binds_k_after; eauto.
Qed.

Lemma loc_not_ref : forall G x, inert G -> ctx_k G x v_loc -> ctx_k G x v_ref -> False.
Proof.
  intros. destruct H0 as [T1 [G1 H0]]. destruct H1 as [T2 [G2 H1]].
  pose proof (ctx_k_after_kind H H0 H1). discriminate.
Qed.

Lemma deref_b : forall (e: env var) n, deref_base AvarSubstVar e (avar_b n) = avar_b n.
Proof. induction e as [| [a b] e]; simpl; auto. Qed.

Lemma rcomp_open : forall R X k x, rcomp R X -> rcomp (open_rec k x R) (open_rec k x X).
Proof. induction 1; simpl; intros; eauto using rcomp. Qed.

Lemma defs_has_tfree : forall ds a x, defs_has ds (def_fld a (avar_f x)) -> tfree x ds.
Proof.
  induction ds; unfold defs_has; simpl; intros; try discriminate. case_if.
  - inversion H; subst. apply tfree_defs_cons_r. constructor.
  - apply tfree_defs_cons_l. eapply IHds; eauto.
Qed.

Lemma kdom_ref_dom : forall G (e: env var) x, inert G -> ctx_kdom v_ref G = dom e -> ctx_k G x v_ref -> x \in dom e.
Proof.
  intros. rewrite <- H0. destruct H1 as [T0 [G2 H1]]. clear H0. induction H1; simpl.
  - case_if; auto. rewrite in_union. left. apply in_singleton_self.
  - inversion H; subst. case_if; auto. rewrite in_union. auto.
Qed.



Lemma weaken_under : forall G G' x vk S e e' (t: trm) U, ctx_push G x vk S ⁏ e ⊢ t ∶ U ->
  ctx_extp G G' -> env_ext e e' -> x \notin ctx_dom G' -> ctx_push G' x vk S ⁏ e' ⊢ t ∶ U.
Proof.
  intros. assert (HB (fun x => x) (ctx_push G x vk S) (ctx_push G' x vk S) e').
  { rewrite <- (rn_id_typ S) at 2. apply HB_push; auto. apply HB_id. apply ctx_extp_ext; auto. }
  assert (HV (fun x => x) (ctx_push G x vk S) (ctx_push G' x vk S)).
  { apply HV_push; auto. apply HV_id; auto. }
  pose proof ((proj1 morph_trm_all) _ _ _ _ _ H (fun x => x) _ _ H3 (HE_id H1) H4 I).
  simpl in H5. rewrite rn_id_trm, rn_id_typ in H5. auto.
Qed.

Lemma kdom_k : forall G vk x, inert G -> x \in ctx_kdom vk G -> ctx_k G x vk.
Proof.
  intros G vk x Hi. induction Hi; simpl; intros Hx.
  - rewrite in_empty in Hx. contradiction.
  - assert (Hgen: x \in ctx_kdom vk G -> ctx_k (ctx_push G x0 vk0 T) x vk).
    { intros Hx2. destruct (IHHi Hx2) as [T1 [G2 Hk]]. exists T1 G2. apply ctx_binds_k_n; auto.
      intro; subst. match goal with H: x0 §# G |- _ => apply H end.
      eapply ctx_binds_dom. eapply ctx_binds_k_after_binds; eauto. }
    case_if; auto. rewrite in_union, in_singleton in Hx. destruct Hx as [? | Hx]; subst; auto.
    exists T G. apply ctx_binds_k_e.
Qed.

Lemma step_letobj : forall G T ds t Sigma e Lv y w fs U,
  Inv G (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv) U ->
  y \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv) ->
  w \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv) -> w <> y ->
  let C := config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv in
  let C' := config_mk (open_rec 0 w t) fs (Sigma & y ~ item_obj (deref_defs (e & w ~ y) (open_rec 0 w ds)))
              (e & w ~ y) (fv_config C) in
  exists G', ctx_extp G G' /\ (forall v, v \in ctx_dom G' -> v \notin ctx_dom G -> v \notin ctx_fv G) /\
    Inv G' C' U /\ (forall K eK, KOK G' K (e & w ~ y) eK -> BackP K eK C C').
Proof.
  intros G T ds t Sigma e Lv y w fs U HI Hyf Hwf Hwy C C'.
  destruct HI as [Hi [Hh [[T0 [Hs Ht]] [Hf1 [Hf2 Hfv]]]]].
  pose proof Hh as Hh'. destruct Hh' as [Hok [Hwk [HokS [Hoke [Hkl [Hkr [Hrc Hitems]]]]]]].
  destruct (inv_trm_lit Ht) as [L [T1 [U0 [Hl [Hc HU0]]]]].
  destruct (inv_lit_obj Hmm Hl) as [HT1 [Hind [L' Hds]]]. subst T1.
  set (L0 := fv_config C) in *.
  assert (HnL: forall x, x \in L0 -> x <> y /\ x <> w) by (intros x Hx; split; intro; subst; auto).
  assert (HfT: forall x, x \in fv T -> x \in L0) by (intros; apply in_fvc; left; simpl; repeat rewrite in_union; auto).
  assert (Hfds: forall x, x \in fv ds -> x \in L0) by (intros; apply in_fvc; left; simpl; repeat rewrite in_union; auto).
  assert (Hft: forall x, x \in fv t -> x \in L0) by (intros; apply in_fvc; left; simpl; repeat rewrite in_union; auto).
  assert (HfG: forall x, x \in ctx_dom G \u ctx_fv G \u fv U -> x \in L0) by auto.
  assert (Hyd: y \notin ctx_dom G) by (intro; apply Hyf; apply HfG; in_tac).
  assert (Hwd: w \notin ctx_dom G) by (intro; apply Hwf; apply HfG; in_tac).
  assert (Hyv: y \notin ctx_fv G) by (intro; apply Hyf; apply HfG; in_tac).
  assert (Hwv: w \notin ctx_fv G) by (intro; apply Hwf; apply HfG; in_tac).
  assert (HyT: y \notin fv T) by (intro; apply Hyf; auto).
  assert (HwT: w \notin fv T) by (intro; apply Hwf; auto).
  assert (Hwds: w \notin fv ds) by (intro; apply Hwf; auto).
  assert (Hwt: w \notin fv t) by (intro; apply Hwf; auto).
  assert (Hye: y \notin dom e) by (intro; apply Hyf; apply in_fvc; in_tac).
  assert (Hwe: w \notin dom e) by (intro; apply Hwf; apply in_fvc; in_tac).
  assert (Hwe2: w \notin fv_env e) by (intro; apply Hwf; apply in_fvc; in_tac).
  assert (HyS: y \notin dom Sigma) by (intro; apply Hyf; apply in_fvc; in_tac).
  assert (Hwfs: w \notin fv fs) by (intro; apply Hwf; apply in_fvc; in_tac).
  (* defs typing at w *)
  pick_x0 (L' \u ctx_vars G \u env_vars e \u fv T \u fv ds \u \{w}) x0.
  assert (HdsW: G §§ objctx_lit w T ⁏ e ⊢ open_rec 0 w ds ∶ open_rec 0 w T).
  { pose proof ((proj2 (proj2 (proj2 morph_trm_all))) _ _ _ _ _ (Hds x0 ltac:(fr)) (upd (fun v => v) x0 w) G e) as Hm.
    simpl in Hm. rewrite rn_open_defs, rn_open_typ, upd_eq, rn_defs_upd_notin, rn_typ_upd_notin, rn_id_defs, rn_id_typ in Hm by fr.
    apply Hm.
    - apply HB_upd. fr. apply HB_id. apply ce_refl.
    - apply HE_upd. fr. apply HE_id. apply env_ext_refl.
    - apply HV_upd. fr. apply HV_id. apply cp_refl.
    - auto. }
  destruct (defs_record HdsW) as [ls [Hrls _]].
  assert (HrT: record_type T) by (exists ls; eapply record_typ_open_inv; eauto).
  set (G1 := ctx_push G y v_loc (objref T typ_bot)).
  set (G' := ctx_push G1 w v_ref (objref T typ_bot)).
  set (e' := e & w ~ y).
  assert (HnTb: forall v, v \in fv (objref T typ_bot) -> v \in fv T).
  { intros. simpl in H. repeat rewrite in_union in H. destruct H as [? | [? | ?]]; auto;
    rewrite in_empty in H; contradiction. }
  assert (Hi1: inert G1).
  { apply inert_push; auto. constructor. apply inert_typ_obj; auto.
    unfold refcap_inert_type. rewrite mm_refcaps; auto. constructor.
    intro Hq2. apply HyT. auto. }
  assert (Hwd1: w \notin ctx_dom G1) by (simpl; intro Hq; rewrite in_union, in_singleton in Hq; destruct Hq; auto).
  assert (Hi': inert G').
  { apply inert_push; auto. constructor. apply inert_typ_obj; auto.
    unfold refcap_inert_type. rewrite mm_refcaps; auto. constructor.
    simpl. intro Hq. rewrite in_union in Hq. destruct Hq as [Hq | Hq]; [apply HwT; auto | auto].
    intro Hq. apply HwT. auto. }
  assert (HxG: ctx_extp G G') by (apply cp_push; [apply cp_push; [apply cp_refl | auto] | auto]).
  assert (Hee: env_ext e e') by (apply env_ext_push; auto).
  assert (HbwG: ctx_binds w (objref T typ_bot) G') by apply ctx_binds_e.
  assert (HbyG: ctx_binds y (objref T typ_bot) G') by (apply ctx_binds_n; auto; apply ctx_binds_e).
  assert (Hrc': renv_corr G' e').
  { eapply renv_corr_ref with (G2 := G1) (G3 := G); [apply ctx_binds_k_e | apply ctx_binds_k_e | | ].
    - unfold objref. apply typ_corr_obj. rewrite mm_corr; auto. exists typ_bot. split; reflexivity.
    - eapply renv_corr_extp; eauto. }
  assert (Hwy': binds w y e') by apply binds_push_eq.
  assert (Hoke': ok e') by (apply ok_push; auto).
  assert (Hrange: forall a b, binds a b e' -> b \notin dom e').
  { intros a b Hab. unfold e' in *. rewrite dom_push. intro Hq. rewrite in_union, in_singleton in Hq.
    apply binds_push_inv in Hab. destruct Hab as [[? ?] | [? Hab]]; subst.
    - destruct Hq; auto.
    - destruct (renv_corr_binds Hmm Hi Hrc Hab) as [? [? [_ [_ [_ Hkb]]]]].
      destruct Hq as [Hq | Hq].
      + subst. apply Hwe2. eapply binds_in_fv_env; eauto.
      + assert (Hbk: b \in ctx_kdom v_ref G) by (rewrite Hkr; auto).
        eapply loc_not_ref; [exact Hi | exact Hkb | apply kdom_k; auto]. }
  assert (Hderef: forall x, x = w \/ x \in dom e -> exists yx, deref_base AvarSubstVar e' (avar_f x) = avar_f yx /\ binds x yx e').
  { intros x Hx. assert (Hb: exists yx, binds x yx e').
    { destruct Hx as [? | Hx]; subst; eauto. destruct (get_some Hx) as [yx Hg]. exists yx. apply Hee. auto. }
    destruct Hb as [yx Hb]. exists yx. split; auto. apply deref_binds; auto. }
  assert (Htfds: forall x, tfree x (open_rec 0 w ds) -> x = w \/ x \in dom e).
  { intros x Hx. apply tfree_open_defs in Hx. destruct Hx; auto. right.
    apply (@kdom_ref_dom G e x Hi Hkr). apply Hf1. apply tfree_trm_lit_l. apply tfree_lit_obj. auto. }
  destruct (@lit_heap_defs _ Hmm G G' e e' w y T Hi Hi' Hrc' HxG Hee HbwG Hwy' Hind Hwd Hderef _ _ HdsW T eq_refl Hind HwT HyT Htfds)
    as [Hheap [Hvk Hflds]].
  set (dsh := deref_defs e' (open_rec 0 w ds)) in *.
  assert (HyS': y \notin dom Sigma) by auto.
  (* continuation typing *)
  pick_x0 (L \u ctx_vars G' \u env_vars e' \u fv t \u fv U0 \u fv T) z.
  assert (Hcz: ctx_push G' z v_let (objref T typ_bot) ⁏ e' ⊢ open_rec 0 z t ∶ U0).
  { eapply weaken_under; eauto. unfold ctx_vars in *. fr. }
  assert (Hcw: G' ⁏ e' ⊢ open_rec 0 w t ∶ U0).
  { pose proof (@subst_trm _ G' z v_let (objref T typ_bot) e' (open_rec 0 z t) U0 w Hcz) as Hst.
    rewrite rn_open_trm, upd_eq, rn_trm_upd_notin, rn_id_trm, rn_typ_upd_notin, rn_id_typ in Hst by fr.
    apply Hst.
    - unfold ctx_vars in *. repeat rewrite notin_union. splits; try fr. intro Hq. apply HnTb in Hq. fr.
    - apply ty_var_var. auto.
    - apply ctx_vis_e. }
  exists G'. splits; auto.
  - intros v Hv Hn. simpl in Hv. repeat rewrite in_union, in_singleton in Hv.
    destruct Hv as [? | [? | ?]]; subst; auto. contradiction.
  - unfold C'. simpl. splits; auto.
    + hnf. splits.
      * apply ctx_ok_push; auto. apply ctx_ok_push; auto.
      * repeat constructor; auto.
      * apply ok_push; auto.
      * auto.
      * simpl. repeat case_if; try congruence. rewrite Hkl, dom_push. auto.
      * simpl. repeat case_if; try congruence. rewrite Hkr. unfold e'. rewrite dom_push. auto.
      * auto.
      * intros x Hx. rewrite dom_push, in_union, in_singleton in Hx. destruct (classic (x = y)).
        -- subst. eapply ty_item_obj_s; [exact HbyG | apply binds_push_eq | reflexivity | exact Hheap | exact Hvk].
        -- destruct Hx as [Hx | Hx]; [contradiction | ].
           apply (@ty_item_extp _ Hmm G G' e e' Sigma _ x Hi (Hitems x Hx) HxG Hee).
           intros y0 i Hb0. apply binds_push_neq; auto. intro; subst. apply HyS. eapply binds_in_dom; eauto.
    + exists T0. split.
      * eapply ty_stack_weaken; eauto.
      * eapply ty_trm_sub; eauto. eapply weaken_sub; eauto. apply ctx_extp_ext; auto.
    + unfold all_tfree_k in *. intros v Hv. apply tfree_open in Hv. destruct Hv as [? | Hv]; subst.
      * exists (objref T typ_bot) G1. apply ctx_binds_k_e.
      * eapply ctx_k_extp; eauto. apply Hf1. apply tfree_trm_lit_r. auto.
    + eapply all_tfree_k_extp; eauto.
    + intros x Hx.
      change (x \in fv_config (config_mk (open_rec 0 w t) fs (Sigma & y ~ item_obj dsh) e' L0)).
      assert (Hx2: x = w \/ x = y \/ x \in L0).
      { simpl in Hx. repeat rewrite in_union in Hx. repeat destruct Hx as [Hx | Hx];
        first [ solve [rewrite in_singleton in Hx; auto]
              | solve [rewrite in_empty in Hx; contradiction]
              | solve [right; right; apply HfG; in_tac]
              | solve [right; right; apply HfT; apply HnTb; simpl; in_tac]
              | solve [right; right; apply HfT; auto] ]. }
      destruct Hx2 as [? | [? | ?]]; subst.
      * apply in_fvc. right. right. right. right. left. unfold e'. rewrite dom_push. rewrite in_union. left. apply in_singleton_self.
      * apply in_fvc. right. right. left. rewrite dom_push. rewrite in_union. left. apply in_singleton_self.
      * apply in_Lv. auto.
  - intros K eK [HK1 [HK2 [HK3 HK4]]] y0 HMR. remember C' as C0. unfold C' in HeqC0.
    induction HMR; inversion HeqC0; subst.
    + destruct H as [Htf | Htf].
      * apply tfree_open in Htf. destruct Htf as [? | Htf]; subst.
        -- unfold e' in H0. apply binds_push_eq_inv in H0. subst. right. auto.
        -- assert (w0 <> w) by (intro; subst; apply Hwt; apply tfree_fv; auto).
           apply binds_push_neq_inv in H0; auto. left. eapply mr_trm; eauto. left. apply tfree_trm_lit_r. auto.
      * assert (w0 <> w) by (intro; subst; apply Hwfs; apply tfree_stack_fv; auto).
        apply binds_push_neq_inv in H0; auto. left. eapply mr_trm; eauto.
    + destruct (classic (y1 = y)).
      * subst. apply binds_push_eq_inv in H. inversion H; subst ds0. clear H.
        unfold defs_has in H0. rewrite get_def_deref in H0.
        match type of H0 with context[get_def ?l ?dd] => destruct (get_def l dd) as [d|] eqn:Hg end; try discriminate.
        inversion H0 as [Hd]. destruct d as [l0 T00 | l0 v | l0 t0]; simpl in Hd; try discriminate.
        destruct v as [n0 | x].
        { exfalso. unfold deref, deref_avar in Hd. rewrite deref_b in Hd. discriminate. }
        inversion Hd; subst l0.
        assert (Hhas: defs_has (open_rec 0 w ds) (def_fld a (avar_f x))) by (unfold defs_has; simpl; auto).
        destruct (Htfds x (defs_has_tfree Hhas)) as [? | Hxe].
        -- subst x. destruct (Hderef w (or_introl eq_refl)) as [yx [Hdx Hbx]].
           unfold e' in Hbx. apply binds_push_eq_inv in Hbx. subst yx.
           unfold deref, deref_avar in H3. unfold e' in Hdx. rewrite Hdx in H3. inversion H3; subst. right. auto.
        -- destruct (Hderef x (or_intror Hxe)) as [yx [Hdx Hbx]].
           unfold deref, deref_avar in H3. unfold e' in Hdx. rewrite Hdx in H3. inversion H3; subst yx.
           assert (Hxw: x <> w) by (intro; subst; auto).
           unfold e' in Hbx. apply binds_push_neq_inv in Hbx; auto.
           left. eapply mr_trm with (w := x); eauto.
           ++ left. apply tfree_trm_lit_l. apply tfree_lit_obj.
              pose proof (defs_has_tfree Hhas) as Htx. apply tfree_open_defs in Htx. destruct Htx; auto. contradiction.
           ++ destruct (Hflds a x Hhas) as [Tf0 [Hrc0 HxT]].
              assert (HpY: prec G' y (typ_rcd (dec_fld a (open_rec 0 y Tf0) (open_rec 0 y Tf0)))).
              { eapply prec_rcomp; eauto. apply (rcomp_open 0 y) in Hrc0. simpl in Hrc0. exact Hrc0. }
              destruct (cf_fld Hmm HK2 HK3 H1) as [Uk [Hpk [_ HUk]]].
              pose proof (prec_dec_uniq Hmm HK2 Hpk (prec_extp HK1 HpY) eq_refl) as Hq. inversion Hq; subst Uk.
              eapply ty_var_sub; [ | exact HUk]. eapply weaken_var; eauto. apply ctx_extp_ext; auto.
      * apply binds_push_neq_inv in H; auto.
        assert (Hy1: y1 \in dom Sigma) by (eapply binds_in_dom; eauto).
        destruct (IHHMR eq_refl) as [? | ?]; [ | contradiction].
        left. eapply mr_fld; eauto.
Qed.

End LetObj.
(* ---------------- part V ---------------- *)

Definition cenv (C: config) := match C with config_mk _ _ _ e _ => e end.
Definition cheap (C: config) := match C with config_mk _ _ Sg _ _ => Sg end.

Section Main.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Definition StepOK G C C' U := exists G', ctx_extp G G' /\ Inv G' C' U /\ env_ext (cenv C) (cenv C') /\
  (forall v, v \in ctx_dom G' -> v \notin ctx_dom G -> v \notin ctx_fv G) /\
  (forall y, y \in dom (cheap C) -> y \in dom (cheap C')) /\
  (forall y ds, binds y (item_obj ds) (cheap C) ->
     binds y (item_obj ds) (cheap C') \/ (forall K eK, KOK G' K (cenv C') eK -> MR K eK C y)) /\
  (forall K eK, KOK G' K (cenv C') eK -> BackP K eK C C').

Lemma KOK_mono : forall G G' K e e' eK, ctx_extp G G' -> env_ext e e' -> KOK G' K e' eK -> KOK G K e eK.
Proof.
  unfold KOK. intros. destruct H1 as [? [? [? ?]]]. splits; auto.
  eapply ctx_extp_trans; eauto. eapply env_ext_trans; eauto.
Qed.

Lemma extp_dom_new : forall G G', ctx_extp G G' -> forall v, v \in ctx_dom G -> v \in ctx_dom G'.
Proof. intros. apply (ctx_ext_dom (ctx_extp_ext H)). auto. Qed.

Lemma step_ok_same : forall G t s Sigma e Lv t' s' Lv' U,
  Inv G (config_mk t' s' Sigma e Lv') U ->
  (forall K eK, KOK G K e eK -> BackP K eK (config_mk t s Sigma e Lv) (config_mk t' s' Sigma e Lv')) ->
  StepOK G (config_mk t s Sigma e Lv) (config_mk t' s' Sigma e Lv') U.
Proof.
  intros. exists G. splits; simpl; auto.
  - apply cp_refl.
  - apply env_ext_refl.
  - intros. contradiction.
Qed.



Lemma step_ok_letobj : forall G T ds t Sigma e Lv y w fs U,
  Inv G (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv) U ->
  fresh_in_config (y :: w :: nil) (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv) -> w <> y ->
  StepOK G (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv)
    (config_mk (open_rec 0 w t) fs (Sigma & y ~ item_obj (deref_defs (e & w ~ y) (open_rec 0 w ds))) (e & w ~ y)
      (fv_config (config_mk (trm_lit (lit_obj T ds) t) fs Sigma e Lv))) U.
Proof.
  intros G T ds t Sigma e Lv y w fs U HI Hfr Hwy.
  simpl in Hfr. destruct Hfr as [Hy [Hw _]]. rewrite notin_union in Hw. destruct Hw as [Hw Hwy2].
  destruct (step_letobj Hmm HI Hy Hw Hwy) as [G' [Hx [Hnew [HI' HB]]]].
  exists G'. splits; simpl; auto.
  - apply env_ext_push. intro. apply Hw. repeat rewrite in_union. tauto.
  - intros y0 Hy0. rewrite dom_push, in_union. auto.
  - intros y0 ds0 Hb. left. apply binds_push_neq; auto. intro; subst. apply Hy. repeat rewrite in_union.
    assert (y \in dom Sigma) by (eapply binds_in_dom; eauto). tauto.
Qed.

Lemma step_ok : forall G C C' U, Inv G C U -> C ↦ C' -> StepOK G C C' U.
Proof.
  intros G C C' U HI Hr. destruct Hr.
  - (* read *)
    destruct (step_read Hmm HI (fresh1 H) H0 H1 H2) as [G' [Hx [Hnew [HI' HB]]]].
    pose proof (fresh1 H) as Hf.
    exists G'. splits; simpl; auto.
    + apply env_ext_push. intro. apply Hf. apply in_fvc. in_tac.
  - (* write *)
    destruct (step_write Hmm HI H H0 H1) as [HI' [HB Hmut]].
    exists G. splits; simpl; auto.
    + apply cp_refl.
    + apply env_ext_refl.
    + intros. contradiction.
    + destruct H as [_ [_ [Hd _]]]. intros. rewrite <- Hd. auto.
    + intros y ds Hb. destruct (classic (y = yObj)).
      * subst. right. intros K eK [HK1 [HK2 [HK3 HK4]]]. eapply mr_trm; eauto.
        -- left. apply tfree_trm_write_l.
        -- eapply weaken_var; eauto. apply ctx_extp_ext; auto.
      * left. destruct H as [_ [_ [_ [Hp _]]]]. auto.
  - (* call *)
    destruct (step_call Hmm HI H H0 H1) as [HI' HB]. apply step_ok_same; auto.
  - (* apply *)
    exfalso. destruct HI as [_ [_ [[T [_ Ht]] _]]]. eapply inv_trm_apply; eauto.
  - (* let fun *)
    exfalso. destruct HI as [_ [_ [[T0 [_ Ht]] _]]]. destruct (inv_trm_lit Ht) as [L [T1 [U1 [Hl _]]]].
    eapply inv_lit_fun; eauto.
  - (* let obj *)
    apply step_ok_letobj; auto.
  - (* let var *)
    destruct (step_let_var Hmm HI) as [HI' HB]. apply step_ok_same; auto.
  - (* let push *)
    destruct (step_let_push HI) as [HI' HB]. apply step_ok_same; auto.
Qed.


Definition MultiOK G0 C0 Gn Cn U :=
  ctx_extp G0 Gn /\ Inv Gn Cn U /\ env_ext (cenv C0) (cenv Cn) /\
  (forall v, v \in ctx_dom Gn -> v \notin ctx_dom G0 -> v \notin ctx_fv G0) /\
  (forall y, y \in dom (cheap C0) -> y \in dom (cheap Cn)) /\
  (forall K eK, KOK Gn K (cenv Cn) eK ->
     (forall y ds, binds y (item_obj ds) (cheap C0) -> binds y (item_obj ds) (cheap Cn) \/ MR K eK C0 y) /\
     (forall y, y \in dom (cheap C0) -> MR K eK Cn y -> MR K eK C0 y)).

Lemma ctx_fv_extp : forall G G', ctx_extp G G' -> forall v, v \in ctx_fv G -> v \in ctx_fv G'.
Proof. induction 1; simpl; intros; auto. rewrite in_union. auto. Qed.

Lemma multi : forall C0 n Cn, C0 ⊣ n ↦* Cn -> forall G0 U, Inv G0 C0 U -> exists Gn, MultiOK G0 C0 Gn Cn U.
Proof.
  induction 1; intros G0 U HI.
  - exists G0. unfold MultiOK. splits; auto; try apply cp_refl; try apply env_ext_refl;
      try (intros; contradiction); try (intros K eK HK; split; auto).
  - destruct (IHred_closure G0 U HI) as [G2 [Hx2 [HI2 [He2 [Hn2 [Hd2 HM2]]]]]].
    destruct (@step_ok G2 C2 C3 U HI2 H0) as [G3 [Hx3 [HI3 [He3 [Hn3 [Hd3 [Hb3 HB3]]]]]]].
    exists G3. unfold MultiOK. splits.
    + eapply ctx_extp_trans; eauto.
    + auto.
    + eapply env_ext_trans; eauto.
    + intros v Hv Hv0. destruct (classic (v \in ctx_dom G2)).
      * apply Hn2; auto.
      * intro Hc. apply (Hn3 v Hv H1). eapply ctx_fv_extp; eauto.
    + intros. apply Hd3. apply Hd2. auto.
    + intros K eK HK. assert (HK2: KOK G2 K (cenv C2) eK) by (eapply KOK_mono; eauto).
      destruct (HM2 K eK HK2) as [HM2a HM2b]. split.
      * intros y ds Hb. destruct (HM2a y ds Hb) as [Hb2 | Hm]; auto.
        destruct (Hb3 y ds Hb2) as [? | Hm3]; auto. right. apply HM2b.
        -- eapply binds_in_dom; eauto.
        -- apply Hm3; auto.
      * intros y Hy Hm. destruct (HB3 K eK HK y Hm) as [Hm2 | Hn]; auto.
        exfalso. apply Hn. destruct C2. apply Hd2. auto.
Qed.

End Main.
(* ---------------- part W ---------------- *)

Section Final.
Context {typing_mode: Mode}.
Context (Hmm: mode_has_mutability typing_mode).

Lemma extp_binds_back : forall F K, ctx_extp F K -> forall z T, z \in ctx_dom F -> ctx_binds z T K -> ctx_binds z T F.
Proof.
  induction 1; intros; auto. apply ctx_binds_push_inv in H2. destruct H2 as [[? ?] | [? ?]]; subst; auto.
  exfalso. apply H0. eapply ctx_ext_dom; [apply ctx_extp_ext; eauto | auto].
Qed.

Lemma rcomp_fv : forall R T, rcomp R T -> forall v, v \in fv T -> v \in fv R.
Proof. induction 1; simpl; intros; auto; rewrite in_union; auto. Qed.

Section S1.
Variables (F K: ctx) (e0 eK: env var).
Hypothesis HiF : inert F.
Hypothesis HiK : inert K.
Hypothesis Hx : ctx_extp F K.
Hypothesis HrK : renv_corr K eK.
Hypothesis Hnew : forall v, v \in ctx_dom K -> v \notin ctx_dom F -> v \notin ctx_fv F.

Definition Dn := ctx_dom K \- ctx_dom F.

Lemma P1 : forall z T, prec K z T -> z \notin Dn -> prec F z T.
Proof.
  intros. induction H.
  - apply pr_binds. eapply extp_binds_back; eauto.
    destruct (classic (z \in ctx_dom F)); auto. exfalso. apply H0. unfold Dn. rewrite in_remove. split; auto.
    eapply ctx_binds_dom; eauto.
  - eapply pr_and1; eauto.
  - eapply pr_and2; eauto.
  - apply pr_bnd; auto.
Qed.

Lemma P2 : forall z T, prec F z T -> forall v, v \in fv T -> v \notin Dn.
Proof.
  intros. unfold Dn. intro Hc. rewrite in_remove in Hc. destruct Hc as [Hk Hf]. apply (Hnew Hk Hf).
  destruct (prec_char Hmm HiF H) as [U [Tb [Hb [_ [_ Hd]]]]].
  assert (Hz: z \in ctx_dom F) by (eapply ctx_binds_dom; eauto).
  assert (HU: forall x, x \in fv (objref U Tb) -> x \in ctx_fv F) by (intros; eapply ctx_binds_fv; eauto).
  destruct Hd as [? | [? | [? | Hc]]]; subst.
  - apply HU. auto.
  - apply HU. simpl. rewrite in_union. auto.
  - apply HU. simpl. rewrite in_union. auto.
  - apply rcomp_fv with (v := v) in Hc; auto. apply fv_open_typ in Hc. destruct Hc; subst.
    + apply HU. simpl. rewrite in_union. auto.
    + contradiction.
Qed.

Lemma prec_K_F : forall z T, z \in ctx_dom F -> prec K z T -> prec F z T.
Proof. intros. apply P1; auto. unfold Dn. intro Hc. rewrite in_remove in Hc. destruct Hc as [_ Hc]. apply Hc. auto. Qed.




Lemma stab_emp : forall l, Emp K l -> fvok Dn l -> Emp F l.
Proof. intros. eapply (proj1 (stab_all (D := Dn) P1 P2)); eauto. Qed.
Lemma stab_mut : forall l, Mut K l -> fvok Dn l -> Mut F l.
Proof. intros. eapply (proj2 (stab_all (D := Dn) P1 P2)); eauto. Qed.

Lemma strengthen_mut : forall w U Tb, ctx_binds w (objref U Tb) F ->
  K ⁏ eK ⊢ w ∶ typ_mut_marker typ_bot -> F ⁏ e0 ⊢ w ∶ typ_mut_marker typ_bot.
Proof.
  intros w U Tb Hb Hm.
  destruct (cf_mut Hmm HiK HrK Hm) as [Tb' [Hp Htb]].
  assert (HbK: ctx_binds w (objref U Tb) K) by (eapply ctx_ext_binds; eauto; apply ctx_extp_ext; auto).
  assert (Tb' = Tb) by (eapply prec_mut_uniq; eauto; eapply prec_mut; eauto). subst Tb'.
  assert (Hz: forall z, z \notin Dn -> F ⁏ e0 ⊢ open_rec 0 z Tb <: typ_bot).
  { intros z Hz. assert (Hbot0: Emp K (typ_bot :: nil)) by (apply E_bot; simpl; auto).
    pose proof (proj1 (EM_tsub Hmm HiK HrK (Htb z) nil) Hbot0) as HE.
    apply stab_emp in HE.
    - pose proof ((proj1 (Emp_sound_all Hmm HiF e0)) _ HE). simpl in H.
      eapply subtyp_trans; [ | exact H]. apply subtyp_and2. apply subtyp_refl. apply subtyp_top.
    - unfold fvok. simpl. intros X [? | []] v Hv; subst. apply fv_open_typ in Hv. destruct Hv; subst; auto.
      eapply P2. apply (prec_mut (U := U)). exact Hb. simpl. rewrite in_union. auto. }
  eapply ty_var_sub. apply ty_var_var. eauto. eapply subtyp_trans. apply subtyp_and12.
  apply subtyp_typ; intros z; simpl. apply subtyp_refl.
  pick_x0 (Dn \u ctx_vars F \u env_vars e0 \u fv Tb) z0.
  pose proof (Hz z0 ltac:(fr)) as H0.
  assert (HB (upd (fun v => v) z0 z) F F e0) by (apply HB_upd; [fr | apply HB_id; apply ce_refl]).
  assert (HE (upd (fun v => v) z0 z) e0 e0) by (apply HE_upd; [fr | apply HE_id; apply env_ext_refl]).
  pose proof (morph_sub H0 H H1).
  rewrite rn_open_typ, upd_eq, rn_typ_upd_notin, rn_id_typ in H2 by fr. exact H2.
Qed.

Lemma strengthen_fld : forall y1 a U Tb, ctx_binds y1 (objref U Tb) F ->
  K ⁏ eK ⊢ y1 ∶ typ_rcd (dec_fld a typ_bot (typ_mut_marker typ_bot)) ->
  F ⁏ e0 ⊢ y1 ∶ typ_rcd (dec_fld a typ_bot (typ_mut_marker typ_bot)).
Proof.
  intros y1 a U Tb Hb Hm.
  destruct (cf_fld Hmm HiK HrK Hm) as [Uf [Hp [_ HUf]]].
  assert (Hy: y1 \in ctx_dom F) by (eapply ctx_binds_dom; eauto).
  pose proof (prec_K_F Hy Hp) as HpF.
  assert (HmB: Mut K (typ_mut_marker typ_bot :: nil)).
  { apply M_decl with (L := \{}). intros. simpl. apply E_bot. simpl. auto. }
  pose proof (proj2 (EM_tsub Hmm HiK HrK (gen_tsub Hmm HiK HrK HUf) nil) HmB) as HM.
  apply stab_mut in HM.
  - pose proof ((proj2 (Emp_sound_all Hmm HiF e0)) _ HM). simpl in H.
    eapply ty_var_sub. eapply prec_typing; eauto. apply subtyp_fld. apply subtyp_bot.
    eapply subtyp_trans; [ | exact H]. apply subtyp_and2. apply subtyp_refl. apply subtyp_top.
  - unfold fvok. simpl. intros X [? | []] v Hv; subst. eapply P2; eauto. simpl. rewrite in_union. auto.
Qed.

End S1.

Lemma inert_extp_vars : forall G, inert G -> True.
Proof. auto. Qed.



Lemma kdom_binds : forall G vk x, inert G -> x \in ctx_kdom vk G -> exists T, ctx_binds x T G.
Proof.
  intros G vk x Hi. induction Hi; simpl; intros Hx.
  - rewrite in_empty in Hx. contradiction.
  - assert (Hgen: x \in ctx_kdom vk G -> exists T0, ctx_binds x T0 (ctx_push G x0 vk0 T)).
    { intros Hx'. destruct (IHHi Hx') as [T0 ?]. exists T0. apply ctx_binds_n; auto.
      intro; subst. match goal with H: x0 §# G |- _ => apply H end. eapply ctx_binds_dom; eauto. }
    case_if; auto. rewrite in_union, in_singleton in Hx. destruct Hx as [? | Hx]; subst; auto.
    eexists. apply ctx_binds_e.
Qed.

Lemma MR_mreach : forall F K e0 eK Sigma0 t0 s0 Lv0 y,
  inert F -> inert K -> ctx_extp F K -> renv_corr K eK ->
  (forall v, v \in ctx_dom K -> v \notin ctx_dom F -> v \notin ctx_fv F) ->
  heap_correspond F e0 Sigma0 ->
  MR K eK (config_mk t0 s0 Sigma0 e0 Lv0) y -> F ⊢ config_mk t0 s0 Sigma0 e0 Lv0 mreach y.
Proof.
  intros F K e0 eK Sigma0 t0 s0 Lv0 y HiF HiK Hx HrK Hnew Hh HM.
  destruct Hh as [Hok [Hwk [HokS [Hoke [Hkl [Hkr [Hrc Hitems]]]]]]].
  remember (config_mk t0 s0 Sigma0 e0 Lv0) as C0. induction HM; inversion HeqC0; subst.
  - assert (Hw: w \in ctx_kdom v_ref F) by (rewrite Hkr; eapply binds_in_dom; eauto).
    destruct (@kdom_binds F v_ref w HiF Hw) as [T0 Hb]. destruct (inert_binds Hmm HiF Hb) as [U [Tb [? _]]]. subst T0.
    eapply mreach_trm; eauto. apply ty_trm_var.
    + intros. eapply inert_vis; eauto.
    + eapply strengthen_mut; eauto.
  - assert (Hy: y1 \in ctx_kdom v_loc F) by (rewrite Hkl; eapply binds_in_dom; eauto).
    destruct (@kdom_binds F v_loc y1 HiF Hy) as [T0 Hb]. destruct (inert_binds Hmm HiF Hb) as [U [Tb [? _]]]. subst T0.
    eapply mreach_fld; eauto. apply ty_trm_var.
    + intros. eapply inert_vis; eauto.
    + eapply strengthen_fld; eauto.
Qed.

End Final.

Close Scope list_scope.

Section WithRodotMode.
Context (typing_mode: Mode).
Context (Hmm: mode_has_mutability typing_mode).

Theorem immutability_guarantee t1 s1 S1 e1 Lv1 F T n t2 s2 S2 e2 Lv2 y ds:
    binds y (item_obj ds) S1 ->
    ty_config F (t1 ; s1 ; S1 ; e1; Lv1) T ->
    (t1 ; s1 ; S1 ; e1; Lv1) ⊣ n ↦* (t2 ; s2 ; S2 ; e2; Lv2) -> (
      binds y (item_obj ds) S2 \/
      F ⊢ (t1 ; s1 ; S1 ; e1; Lv1) mreach y
    ).

Proof.
  intros Hb Hc Hred.
  pose proof (init_inv Hc) as HI.
  destruct (multi Hmm Hred F T HI) as [Gn [Hx [HIn [He [Hnew [Hd HM]]]]]].
  destruct HIn as [HiN [HhN _]].
  pose proof HhN as HhN'. destruct HhN' as [_ [_ [_ [_ [_ [_ [HrN _]]]]]]].
  assert (HK: KOK Gn Gn e2 e2).
  { unfold KOK. splits; auto. apply cp_refl. apply env_ext_refl. }
  destruct (HM Gn e2 HK) as [HMa _]. destruct (HMa y ds Hb) as [? | HMR]; [left; auto | right].
  assert (HhF: heap_correspond F e1 S1) by (inversion Hc; auto).
  assert (HiF: inert F) by (inversion Hc; auto).
  apply (@MR_mreach _ Hmm F Gn e1 e2 S1 t1 s1 Lv1 y HiF HiN Hx HrN Hnew HhF HMR).
Qed.
End WithRodotMode.
