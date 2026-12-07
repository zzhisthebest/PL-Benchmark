Require Import Infrastructure.

Require Import Coq.Program.Equality.

Require Import List.

Import ListNotations.

Require Import Arith Lia.

(* ===== D0a ===== *)

(* ================= Layer 0: definitions ================= *)

Fixpoint fv_typ (A:typ) : atoms :=
  match A with
  | t_tvar_b _ => {}
  | t_tvar_f X => {{X}}
  | t_int => {}
  | t_top => {}
  | t_bot => {}
  | t_forall A B => fv_typ A `union` fv_typ B
  | t_arrow A B => fv_typ A `union` fv_typ B
  | t_and A B => fv_typ A `union` fv_typ B
  | t_rcd _ A => fv_typ A
  end.

Fixpoint subst_typ (X:atom) (C:typ) (A:typ) : typ :=
  match A with
  | t_tvar_b n => t_tvar_b n
  | t_tvar_f Y => if Y == X then C else t_tvar_f Y
  | t_int => t_int
  | t_top => t_top
  | t_bot => t_bot
  | t_forall A B => t_forall (subst_typ X C A) (subst_typ X C B)
  | t_arrow A B => t_arrow (subst_typ X C A) (subst_typ X C B)
  | t_and A B => t_and (subst_typ X C A) (subst_typ X C B)
  | t_rcd l A => t_rcd l (subst_typ X C A)
  end.

Fixpoint size_typ (A:typ) : nat :=
  match A with
  | t_tvar_b _ => 1
  | t_tvar_f _ => 1
  | t_int => 1
  | t_top => 1
  | t_bot => 1
  | t_forall A B => S (size_typ A + size_typ B)
  | t_arrow A B => S (size_typ A + size_typ B)
  | t_and A B => S (size_typ A + size_typ B)
  | t_rcd _ A => S (size_typ A)
  end.

(* close: replace free X by bound index k *)
Fixpoint close_typ_rec (k:nat) (X:atom) (A:typ) : typ :=
  match A with
  | t_tvar_b n => t_tvar_b n
  | t_tvar_f Y => if Y == X then t_tvar_b k else t_tvar_f Y
  | t_int => t_int
  | t_top => t_top
  | t_bot => t_bot
  | t_forall A B => t_forall (close_typ_rec k X A) (close_typ_rec (S k) X B)
  | t_arrow A B => t_arrow (close_typ_rec k X A) (close_typ_rec k X B)
  | t_and A B => t_and (close_typ_rec k X A) (close_typ_rec k X B)
  | t_rcd l A => t_rcd l (close_typ_rec k X A)
  end.
Definition close_typ (X:atom) (A:typ) : typ := close_typ_rec 0 X A.

(* free term variables *)
Fixpoint fv_exp (e:exp) : atoms :=
  match e with
  | e_var_b _ => {}
  | e_var_f x => {{x}}
  | e_top => {}
  | e_lit _ => {}
  | e_abs _ e => fv_exp e
  | e_fixpoint _ e => fv_exp e
  | e_app e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_merge e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_anno e _ => fv_exp e
  | e_rcd _ e => fv_exp e
  | e_proj e _ => fv_exp e
  | e_tabs e => fv_exp e
  | e_tapp e _ => fv_exp e
  end.

(* free type variables occurring in an expression *)
Fixpoint fv_tvar_exp (e:exp) : atoms :=
  match e with
  | e_var_b _ => {}
  | e_var_f _ => {}
  | e_top => {}
  | e_lit _ => {}
  | e_abs A e => fv_typ A `union` fv_tvar_exp e
  | e_fixpoint A e => fv_typ A `union` fv_tvar_exp e
  | e_app e1 e2 => fv_tvar_exp e1 `union` fv_tvar_exp e2
  | e_merge e1 e2 => fv_tvar_exp e1 `union` fv_tvar_exp e2
  | e_anno e A => fv_tvar_exp e `union` fv_typ A
  | e_rcd _ e => fv_tvar_exp e
  | e_proj e _ => fv_tvar_exp e
  | e_tabs e => fv_tvar_exp e
  | e_tapp e A => fv_tvar_exp e `union` fv_typ A
  end.

(* substitute term variable x by v *)
Fixpoint subst_exp (x:atom) (v:exp) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f y => if y == x then v else e_var_f y
  | e_top => e_top
  | e_lit i => e_lit i
  | e_abs A e => e_abs A (subst_exp x v e)
  | e_fixpoint A e => e_fixpoint A (subst_exp x v e)
  | e_app e1 e2 => e_app (subst_exp x v e1) (subst_exp x v e2)
  | e_merge e1 e2 => e_merge (subst_exp x v e1) (subst_exp x v e2)
  | e_anno e A => e_anno (subst_exp x v e) A
  | e_rcd l e => e_rcd l (subst_exp x v e)
  | e_proj e l => e_proj (subst_exp x v e) l
  | e_tabs e => e_tabs (subst_exp x v e)
  | e_tapp e A => e_tapp (subst_exp x v e) A
  end.

(* substitute type variable X by C inside an expression *)
Fixpoint subst_exp_typ (X:atom) (C:typ) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f y => e_var_f y
  | e_top => e_top
  | e_lit i => e_lit i
  | e_abs A e => e_abs (subst_typ X C A) (subst_exp_typ X C e)
  | e_fixpoint A e => e_fixpoint (subst_typ X C A) (subst_exp_typ X C e)
  | e_app e1 e2 => e_app (subst_exp_typ X C e1) (subst_exp_typ X C e2)
  | e_merge e1 e2 => e_merge (subst_exp_typ X C e1) (subst_exp_typ X C e2)
  | e_anno e A => e_anno (subst_exp_typ X C e) (subst_typ X C A)
  | e_rcd l e => e_rcd l (subst_exp_typ X C e)
  | e_proj e l => e_proj (subst_exp_typ X C e) l
  | e_tabs e => e_tabs (subst_exp_typ X C e)
  | e_tapp e A => e_tapp (subst_exp_typ X C e) (subst_typ X C A)
  end.

(* substitute X by C in all the types of a context (tctx and ctx are both lists of (atom*typ)) *)
Definition subst_ctx (X:atom) (C:typ) (D:list (atom * typ)) : list (atom * typ) :=
  List.map (fun p => (fst p, subst_typ X C (snd p))) D.

(* ---- helpers: closedness degree ---- *)
Fixpoint d0a_cl (k:nat) (A:typ) : Prop :=
  match A with
  | t_tvar_b n => n < k
  | t_tvar_f _ => True
  | t_int => True
  | t_top => True
  | t_bot => True
  | t_forall A B => d0a_cl k A /\ d0a_cl (S k) B
  | t_arrow A B => d0a_cl k A /\ d0a_cl k B
  | t_and A B => d0a_cl k A /\ d0a_cl k B
  | t_rcd _ A => d0a_cl k A
  end.

Lemma d0a_size_open_rec : forall A k X, size_typ (open_typ_wrt_typ_rec k (t_tvar_f X) A) = size_typ A.
Proof.
  induction A; intros; simpl; try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; fail); try (rewrite ?IHA1, ?IHA2, ?IHA; auto).
Qed.

Lemma d0a_cl_mono : forall A k l, k <= l -> d0a_cl k A -> d0a_cl l A.
Proof.
  induction A; simpl; intros; auto.
  - lia.
  - destruct H0; split; [eapply IHA1; eauto | eapply IHA2 with (k:=S k); [lia | eauto]].
  - destruct H0; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct H0; split; [eapply IHA1 | eapply IHA2]; eauto.
  - eapply IHA; eauto.
Qed.

Lemma d0a_cl_open_inv : forall A j k X, j <= k ->
  d0a_cl k (open_typ_wrt_typ_rec j (t_tvar_f X) A) -> d0a_cl (S k) A.
Proof.
  induction A; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n j) as [[?|?]|?]; simpl in *; lia.
  - destruct H0; split; [eapply IHA1; eauto | eapply IHA2 with (j:=S j) (k:=S k); [lia | eauto]].
  - destruct H0; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct H0; split; [eapply IHA1 | eapply IHA2]; eauto.
  - eapply IHA; eauto.
Qed.

Lemma d0a_cl_open : forall A j k X, j <= k ->
  d0a_cl (S k) A -> d0a_cl k (open_typ_wrt_typ_rec j (t_tvar_f X) A).
Proof.
  induction A; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n j) as [[?|?]|?]; simpl in *; lia.
  - destruct H0; split; [eapply IHA1; eauto | eapply IHA2 with (j:=S j) (k:=S k); [lia | eauto]].
  - destruct H0; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct H0; split; [eapply IHA1 | eapply IHA2]; eauto.
Qed.

Lemma d0a_cl_open_typ : forall A k C, d0a_cl (S k) A -> d0a_cl k C ->
  d0a_cl k (open_typ_wrt_typ_rec k C A).
Proof.
  induction A; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; try lia; auto.
  - destruct H; split; [eapply IHA1 | eapply IHA2]; eauto.
    eapply d0a_cl_mono with (k:=k); [lia | auto].
  - destruct H; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct H; split; [eapply IHA1 | eapply IHA2]; eauto.
Qed.

Lemma d0a_lc_cl : forall A, lc_typ A -> d0a_cl 0 A.
Proof.
  intros A H. induction H; simpl; auto.
  - split; auto.
    pick fresh X.
    eapply d0a_cl_open_inv with (j:=0) (X:=X); [auto | exact (H1 X)].
Qed.

Lemma d0a_cl_lc : forall n A, size_typ A <= n -> d0a_cl 0 A -> lc_typ A.
Proof.
  induction n; intros A Hs Hc.
  - destruct A; simpl in Hs; lia.
  - destruct A; simpl in Hs, Hc; try (constructor; fail).
    + lia.
    + destruct Hc as [H1 H2]. constructor.
      * eapply IHn; [|exact H1]; lia.
      * intros X. unfold open_typ_wrt_typ. eapply IHn.
        -- rewrite d0a_size_open_rec. lia.
        -- apply d0a_cl_open; auto.
    + destruct Hc as [H1 H2]. constructor; eapply IHn; try eassumption; lia.
    + destruct Hc as [H1 H2]. constructor; eapply IHn; try eassumption; lia.
    + constructor. eapply IHn; try eassumption; lia.
Qed.

Lemma d0a_lc_iff : forall A, lc_typ A <-> d0a_cl 0 A.
Proof.
  split; [apply d0a_lc_cl | intros; eapply d0a_cl_lc; eauto].
Qed.

Lemma d0a_open_rec_cl : forall A k, d0a_cl k A -> forall j C, k <= j ->
  open_typ_wrt_typ_rec j C A = A.
Proof.
  induction A; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n j) as [[?|?]|?]; auto; lia.
  - destruct H; rewrite (IHA1 k H j C H0); rewrite (IHA2 (S k) H1 (S j) C); auto; lia.
  - destruct H; rewrite (IHA1 k H j C H0); rewrite (IHA2 k H1 j C H0); auto.
  - destruct H; rewrite (IHA1 k H j C H0); rewrite (IHA2 k H1 j C H0); auto.
  - rewrite (IHA k H j C H0); auto.
Qed.

Lemma d0a_subst_cl : forall A k X C, d0a_cl k A -> d0a_cl 0 C -> d0a_cl k (subst_typ X C A).
Proof.
  induction A; simpl; intros; auto.
  - match goal with |- context[?a == ?b] => destruct (a == b) end; simpl; [eapply d0a_cl_mono with (k:=0); [lia | auto] | auto].
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Ltac d0a_vcase :=
  match goal with |- context[if ?s then _ else _] => destruct s end; simpl.

Lemma d0a_subst_open_rec : forall A k B X C, lc_typ C ->
  subst_typ X C (open_typ_wrt_typ_rec k B A) =
  open_typ_wrt_typ_rec k (subst_typ X C B) (subst_typ X C A).
Proof.
  induction A; simpl; intros; try (rewrite ?IHA1, ?IHA2, ?IHA; auto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - d0a_vcase; simpl; auto.
    rewrite d0a_open_rec_cl with (k:=0); auto.
    + apply d0a_lc_cl; auto.
    + lia.
Qed.

Lemma d0a_fv_open_sub1 : forall A k B, fv_typ A [<=] fv_typ (open_typ_wrt_typ_rec k B A).
Proof.
  induction A as [n|Y| | | |A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|l A IHA]; simpl; intros.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - specialize (IHA1 k B); specialize (IHA2 (S k) B); fsetdec.
  - specialize (IHA1 k B); specialize (IHA2 k B); fsetdec.
  - specialize (IHA1 k B); specialize (IHA2 k B); fsetdec.
  - apply IHA.
Qed.

Lemma d0a_fv_open_sub2 : forall A k B, fv_typ (open_typ_wrt_typ_rec k B A) [<=] fv_typ A `union` fv_typ B.
Proof.
  induction A as [n|Y| | | |A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|l A IHA]; simpl; intros.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - specialize (IHA1 k B); specialize (IHA2 (S k) B); fsetdec.
  - specialize (IHA1 k B); specialize (IHA2 k B); fsetdec.
  - specialize (IHA1 k B); specialize (IHA2 k B); fsetdec.
  - apply IHA.
Qed.

Lemma d0a_open_inj : forall A B k X, X `notin` fv_typ A -> X `notin` fv_typ B ->
  open_typ_wrt_typ_rec k (t_tvar_f X) A = open_typ_wrt_typ_rec k (t_tvar_f X) B -> A = B.
Proof.
  induction A as [n|Y| | | |A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|l A IHA];
    intros B k X HA HB H;
    destruct B as [m|Z| | | |B1 B2|B1 B2|B1 B2|l' B]; simpl in HA, HB, H;
    try reflexivity; try discriminate;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; discriminate);
    try (destruct (lt_eq_lt_dec m k) as [[?|?]|?]; discriminate).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; destruct (lt_eq_lt_dec m k) as [[?|?]|?];
      try discriminate; try (inversion H; f_equal; lia); try congruence; try lia.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try discriminate.
    inversion H; subst. fsetdec.
  - destruct (lt_eq_lt_dec m k) as [[?|?]|?]; try discriminate.
    inversion H; subst. fsetdec.
  - inversion H; subst; reflexivity.
  - inversion H. f_equal.
    + eapply IHA1; eauto; fsetdec.
    + eapply IHA2; eauto; fsetdec.
  - inversion H. f_equal.
    + eapply IHA1; eauto; fsetdec.
    + eapply IHA2; eauto; fsetdec.
  - inversion H. f_equal.
    + eapply IHA1; eauto; fsetdec.
    + eapply IHA2; eauto; fsetdec.
  - inversion H. f_equal. eapply IHA; eauto.
Qed.

(* ---- types ---- *)
Lemma open_typ_rec_lc : forall A, lc_typ A -> forall k B, open_typ_wrt_typ_rec k B A = A.
Proof.
  intros. eapply d0a_open_rec_cl with (k:=0); [apply d0a_lc_cl; auto | lia].
Qed.

Lemma open_typ_lc : forall A B, lc_typ A -> open_typ_wrt_typ A B = A.
Proof.
  intros. unfold open_typ_wrt_typ. apply open_typ_rec_lc; auto.
Qed.

Lemma subst_typ_fresh : forall A X C, X `notin` fv_typ A -> subst_typ X C A = A.
Proof.
  induction A; simpl; intros; try reflexivity.
  - d0a_vcase; [fsetdec | reflexivity].
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
Qed.

Lemma subst_typ_lc : forall A X C, lc_typ A -> lc_typ C -> lc_typ (subst_typ X C A).
Proof.
  intros. apply d0a_lc_iff. apply d0a_subst_cl.
  - apply d0a_lc_cl; auto.
  - apply d0a_lc_cl; auto.
Qed.

Lemma subst_typ_open : forall A B X C, lc_typ C ->
  subst_typ X C (open_typ_wrt_typ A B) = open_typ_wrt_typ (subst_typ X C A) (subst_typ X C B).
Proof.
  intros. unfold open_typ_wrt_typ. apply d0a_subst_open_rec; auto.
Qed.

Lemma subst_typ_open_var : forall A X Y C, Y <> X -> lc_typ C ->
  subst_typ X C (open_typ_wrt_typ A (t_tvar_f Y)) = open_typ_wrt_typ (subst_typ X C A) (t_tvar_f Y).
Proof.
  intros. rewrite subst_typ_open; auto.
  assert (E: subst_typ X C (t_tvar_f Y) = t_tvar_f Y).
  { simpl. d0a_vcase; [congruence | reflexivity]. }
  rewrite E. reflexivity.
Qed.

Lemma subst_typ_intro : forall A X C, X `notin` fv_typ A -> lc_typ C ->
  open_typ_wrt_typ A C = subst_typ X C (open_typ_wrt_typ A (t_tvar_f X)).
Proof.
  intros. rewrite subst_typ_open; auto. rewrite subst_typ_fresh; auto.
  simpl. d0a_vcase; [reflexivity | congruence].
Qed.

Lemma subst_typ_rename : forall A X Y, X `notin` fv_typ A ->
  subst_typ X (t_tvar_f Y) (open_typ_wrt_typ A (t_tvar_f X)) = open_typ_wrt_typ A (t_tvar_f Y).
Proof.
  intros. symmetry. apply subst_typ_intro; auto. constructor.
Qed.

Lemma fv_typ_open_notin : forall A B X, X `notin` fv_typ A -> X `notin` fv_typ B ->
  X `notin` fv_typ (open_typ_wrt_typ A B).
Proof.
  intros. unfold open_typ_wrt_typ.
  pose proof (d0a_fv_open_sub2 A 0 B). fsetdec.
Qed.

Lemma fv_typ_open_inv : forall A B X, X `notin` fv_typ (open_typ_wrt_typ A B) ->
  X `notin` fv_typ A.
Proof.
  intros. unfold open_typ_wrt_typ in H.
  pose proof (d0a_fv_open_sub1 A 0 B). fsetdec.
Qed.

Lemma fv_typ_open_var_inv : forall A X Y, X `notin` fv_typ (open_typ_wrt_typ A (t_tvar_f Y)) -> X <> Y ->
  X `notin` fv_typ A.
Proof.
  intros. eapply fv_typ_open_inv; eauto.
Qed.

Lemma fv_typ_subst : forall A X C Y, Y `notin` fv_typ A -> Y `notin` fv_typ C ->
  Y `notin` fv_typ (subst_typ X C A).
Proof.
  induction A; simpl; intros;
    try (apply notin_union; [eapply IHA1 | eapply IHA2]; eauto; fail);
    try (eapply IHA; eauto; fail); auto.
  d0a_vcase; auto.
Qed.

Lemma open_typ_inj : forall A B X, X `notin` fv_typ A -> X `notin` fv_typ B ->
  open_typ_wrt_typ A (t_tvar_f X) = open_typ_wrt_typ B (t_tvar_f X) -> A = B.
Proof.
  intros. eapply d0a_open_inj; eauto.
Qed.

Lemma lc_typ_open_cof : forall B L, (forall X, X `notin` L -> lc_typ (open_typ_wrt_typ B (t_tvar_f X))) ->
  forall Y, lc_typ (open_typ_wrt_typ B (t_tvar_f Y)).
Proof.
  intros B L H Y. pick fresh X for L.
  apply d0a_lc_iff. unfold open_typ_wrt_typ.
  apply d0a_cl_open; [lia|].
  apply d0a_cl_open_inv with (j:=0) (X:=X); [lia|].
  apply d0a_lc_iff. apply H. auto.
Qed.

Lemma lc_typ_forall_open : forall A B C, lc_typ (t_forall A B) -> lc_typ C ->
  lc_typ (open_typ_wrt_typ B C).
Proof.
  intros. apply d0a_lc_iff in H. apply d0a_lc_iff in H0. simpl in H. destruct H.
  apply d0a_lc_iff. unfold open_typ_wrt_typ. apply d0a_cl_open_typ; auto.
Qed.

Lemma lc_typ_open_lc : forall B C, (forall Y, lc_typ (open_typ_wrt_typ B (t_tvar_f Y))) -> lc_typ C ->
  lc_typ (open_typ_wrt_typ B C).
Proof.
  intros. pick fresh X.
  assert (d0a_cl 1 B).
  { apply d0a_cl_open_inv with (j:=0) (k:=0) (X:=X); [lia|].
    apply d0a_lc_iff. apply H. }
  apply d0a_lc_iff in H0. apply d0a_lc_iff. unfold open_typ_wrt_typ.
  apply d0a_cl_open_typ; auto.
Qed.

Lemma size_open_var : forall A X, size_typ (open_typ_wrt_typ A (t_tvar_f X)) = size_typ A.
Proof.
  intros. apply d0a_size_open_rec.
Qed.

Lemma size_typ_pos : forall A, 0 < size_typ A.
Proof.
  destruct A; simpl; lia.
Qed.

Lemma d0a_close_open : forall A k X, d0a_cl k A ->
  open_typ_wrt_typ_rec k (t_tvar_f X) (close_typ_rec k X A) = A.
Proof.
  induction A as [n|Y| | | |A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|l A IHA]; simpl; intros.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - d0a_vcase; simpl.
    + destruct (lt_eq_lt_dec k k) as [[?|?]|?]; [lia | subst; reflexivity | lia].
    + reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct H. rewrite IHA1, IHA2; auto.
  - destruct H. rewrite IHA1, IHA2; auto.
  - destruct H. rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
Qed.

Lemma close_typ_open_var : forall A X, lc_typ A ->
  open_typ_wrt_typ (close_typ X A) (t_tvar_f X) = A.
Proof.
  intros. apply d0a_close_open. apply d0a_lc_cl; auto.
Qed.

Lemma d0a_close_fresh : forall A k X, X `notin` fv_typ (close_typ_rec k X A).
Proof.
  induction A; simpl; intros;
    try (apply notin_union; auto; fail); auto.
  d0a_vcase; auto.
Qed.

Lemma close_typ_fresh : forall A X, X `notin` fv_typ (close_typ X A).
Proof.
  intros. apply d0a_close_fresh.
Qed.

Lemma d0a_close_fv : forall A k X Y, Y `notin` fv_typ A -> Y `notin` fv_typ (close_typ_rec k X A).
Proof.
  induction A; simpl; intros;
    try (apply notin_union; [eapply IHA1 | eapply IHA2]; eauto; fail);
    try (eapply IHA; eauto; fail); auto.
  d0a_vcase; auto.
Qed.

Lemma close_typ_fv : forall A X Y, Y `notin` fv_typ A -> Y `notin` fv_typ (close_typ X A).
Proof.
  intros. apply d0a_close_fv; auto.
Qed.

(* ---- contexts ---- *)
Lemma subst_exp_typ_subst_exp : forall e x v X C, lc_exp v ->
  subst_exp_typ X C (subst_exp x v e) = subst_exp x (subst_exp_typ X C v) (subst_exp_typ X C e).
Proof.
  induction e; simpl; intros; try (rewrite ?IHe, ?IHe1, ?IHe2; auto; fail).
  - d0a_vcase; simpl; auto.
Qed.

Lemma subst_ctx_app : forall X C D1 D2, subst_ctx X C (D1 ++ D2) = subst_ctx X C D1 ++ subst_ctx X C D2.
Proof.
  intros. unfold subst_ctx. apply List.map_app.
Qed.

Lemma subst_ctx_cons : forall X C Y A D, subst_ctx X C ((Y,A)::D) = (Y, subst_typ X C A) :: subst_ctx X C D.
Proof.
  intros. reflexivity.
Qed.

Lemma subst_ctx_dom : forall X C D, dom (subst_ctx X C D) [=] dom D.
Proof.
  induction D as [|[Y A] D IH]; simpl; intros; try fsetdec.
Qed.

Lemma subst_ctx_binds : forall X C D Y A, binds Y A D -> binds Y (subst_typ X C A) (subst_ctx X C D).
Proof.
  intros. unfold binds in *. unfold subst_ctx.
  apply (List.in_map (fun p => (fst p, subst_typ X C (snd p)))) in H. exact H.
Qed.

Lemma subst_ctx_binds_inv : forall X C D Y A', binds Y A' (subst_ctx X C D) ->
  exists A, binds Y A D /\ A' = subst_typ X C A.
Proof.
  intros. unfold binds, subst_ctx in *.
  apply List.in_map_iff in H. destruct H as [[Y' A] [H1 H2]]. simpl in H1.
  inversion H1; subst. exists A; split; auto.
Qed.

Lemma subst_ctx_uniq : forall X C D, uniq D -> uniq (subst_ctx X C D).
Proof.
  intros. induction H.
  - constructor.
  - replace (x ~ a ++ E) with ((x,a)::E) by reflexivity.
    rewrite subst_ctx_cons.
    replace ((x, subst_typ X C a) :: subst_ctx X C E) with (x ~ subst_typ X C a ++ subst_ctx X C E) by reflexivity.
    constructor; auto.
    unfold "#". rewrite subst_ctx_dom. auto.
Qed.

Lemma subst_ctx_uniq_inv : forall X C D, uniq (subst_ctx X C D) -> uniq D.
Proof.
  intros X C D. induction D as [|[Y A] D IH]; intros H.
  - constructor.
  - rewrite subst_ctx_cons in H.
    replace ((Y, subst_typ X C A) :: subst_ctx X C D) with (Y ~ subst_typ X C A ++ subst_ctx X C D) in H by reflexivity.
    inversion H; subst.
    replace ((Y, A) :: D) with (Y ~ A ++ D) by reflexivity.
    constructor; auto.
    unfold "#" in *. rewrite subst_ctx_dom in *. auto.
Qed.

(* ===== D0b ===== *)

(* ================= helpers (group D0b) ================= *)

Ltac d0b_dest := repeat match goal with
   | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[|]|]
   | |- context [@eq_dec ?T ?I ?a ?b] => destruct (@eq_dec T I a b)
  end.

Fixpoint d0b_size (e:exp) : nat :=
  match e with
  | e_abs _ e => S (d0b_size e)
  | e_fixpoint _ e => S (d0b_size e)
  | e_app e1 e2 => S (d0b_size e1 + d0b_size e2)
  | e_merge e1 e2 => S (d0b_size e1 + d0b_size e2)
  | e_anno e _ => S (d0b_size e)
  | e_rcd _ e => S (d0b_size e)
  | e_proj e _ => S (d0b_size e)
  | e_tabs e => S (d0b_size e)
  | e_tapp e _ => S (d0b_size e)
  | _ => 1
  end.

Lemma d0b_size_oe : forall e k x,
  d0b_size (open_exp_wrt_exp_rec k (e_var_f x) e) = d0b_size e.
Proof.
  induction e; intros; simpl; d0b_dest; simpl; auto.
Qed.

Lemma d0b_size_ot : forall e k A,
  d0b_size (open_exp_wrt_typ_rec k A e) = d0b_size e.
Proof.
  induction e; intros; simpl; auto.
Qed.

Lemma d0b_size_subst_typ : forall e X C,
  d0b_size (subst_exp_typ X C e) = d0b_size e.
Proof.
  induction e; intros; simpl; auto.
Qed.

Lemma d0b_size_subst : forall e x y,
  d0b_size (subst_exp x (e_var_f y) e) = d0b_size e.
Proof.
  induction e; intros; simpl; d0b_dest; simpl; auto.
Qed.

(* ---- degrees ---- *)
Inductive d0b_dgt : nat -> typ -> Prop :=
 | d0b_dgt_b : forall k n, n < k -> d0b_dgt k (t_tvar_b n)
 | d0b_dgt_f : forall k X, d0b_dgt k (t_tvar_f X)
 | d0b_dgt_int : forall k, d0b_dgt k t_int
 | d0b_dgt_top : forall k, d0b_dgt k t_top
 | d0b_dgt_bot : forall k, d0b_dgt k t_bot
 | d0b_dgt_forall : forall k A B, d0b_dgt k A -> d0b_dgt (S k) B -> d0b_dgt k (t_forall A B)
 | d0b_dgt_arrow : forall k A B, d0b_dgt k A -> d0b_dgt k B -> d0b_dgt k (t_arrow A B)
 | d0b_dgt_and : forall k A B, d0b_dgt k A -> d0b_dgt k B -> d0b_dgt k (t_and A B)
 | d0b_dgt_rcd : forall k l A, d0b_dgt k A -> d0b_dgt k (t_rcd l A).

Lemma d0b_dgt_open : forall k A, d0b_dgt k A -> forall j B, k <= j ->
  open_typ_wrt_typ_rec j B A = A.
Proof.
  intros k A H. induction H; intros j C Hj; simpl; auto.
  - destruct (lt_eq_lt_dec n j) as [[|]|]; auto; lia.
  - rewrite IHd0b_dgt1, IHd0b_dgt2; auto. lia.
  - rewrite IHd0b_dgt1, IHd0b_dgt2; auto.
  - rewrite IHd0b_dgt1, IHd0b_dgt2; auto.
  - rewrite IHd0b_dgt; auto.
Qed.

Lemma d0b_dgt_inv : forall A k Z,
  d0b_dgt k (open_typ_wrt_typ_rec k (t_tvar_f Z) A) -> d0b_dgt (S k) A.
Proof.
  induction A; intros k Z H; simpl in H.
  - destruct (lt_eq_lt_dec n k) as [[|]|]; inversion H; subst; constructor; lia.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
Qed.

Lemma d0b_dgt_of_lc : forall A, lc_typ A -> d0b_dgt 0 A.
Proof.
  intros A H. induction H; try constructor; auto.
  destruct (atom_fresh empty) as [X _].
  apply (d0b_dgt_inv B 0 X). apply H1.
Qed.

Inductive d0b_dg : nat -> nat -> exp -> Prop :=
 | d0b_dg_b : forall n m i, i < n -> d0b_dg n m (e_var_b i)
 | d0b_dg_f : forall n m x, d0b_dg n m (e_var_f x)
 | d0b_dg_top : forall n m, d0b_dg n m e_top
 | d0b_dg_lit : forall n m i, d0b_dg n m (e_lit i)
 | d0b_dg_abs : forall n m A e, d0b_dgt m A -> d0b_dg (S n) m e -> d0b_dg n m (e_abs A e)
 | d0b_dg_fix : forall n m A e, d0b_dgt m A -> d0b_dg (S n) m e -> d0b_dg n m (e_fixpoint A e)
 | d0b_dg_app : forall n m e1 e2, d0b_dg n m e1 -> d0b_dg n m e2 -> d0b_dg n m (e_app e1 e2)
 | d0b_dg_merge : forall n m e1 e2, d0b_dg n m e1 -> d0b_dg n m e2 -> d0b_dg n m (e_merge e1 e2)
 | d0b_dg_anno : forall n m e A, d0b_dg n m e -> d0b_dgt m A -> d0b_dg n m (e_anno e A)
 | d0b_dg_rcd : forall n m l e, d0b_dg n m e -> d0b_dg n m (e_rcd l e)
 | d0b_dg_proj : forall n m l e, d0b_dg n m e -> d0b_dg n m (e_proj e l)
 | d0b_dg_tabs : forall n m e, d0b_dg n (S m) e -> d0b_dg n m (e_tabs e)
 | d0b_dg_tapp : forall n m e A, d0b_dg n m e -> d0b_dgt m A -> d0b_dg n m (e_tapp e A).

Lemma d0b_dg_oe : forall n m e, d0b_dg n m e -> forall j v, n <= j ->
  open_exp_wrt_exp_rec j v e = e.
Proof.
  intros n m e H. induction H; intros j v Hj; simpl; auto.
  - destruct (lt_eq_lt_dec i j) as [[|]|]; auto; lia.
  - rewrite IHd0b_dg; auto. lia.
  - rewrite IHd0b_dg; auto. lia.
  - rewrite IHd0b_dg1, IHd0b_dg2; auto.
  - rewrite IHd0b_dg1, IHd0b_dg2; auto.
  - rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto.
Qed.

Lemma d0b_dg_ot : forall n m e, d0b_dg n m e -> forall j A, m <= j ->
  open_exp_wrt_typ_rec j A e = e.
Proof.
  intros n m e H. induction H; intros j C Hj; simpl; auto.
  - rewrite (d0b_dgt_open _ _ H j C); auto. rewrite IHd0b_dg; auto.
  - rewrite (d0b_dgt_open _ _ H j C); auto. rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg1, IHd0b_dg2; auto.
  - rewrite IHd0b_dg1, IHd0b_dg2; auto.
  - rewrite (d0b_dgt_open _ _ H0 j C); auto. rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto.
  - rewrite IHd0b_dg; auto. lia.
  - rewrite (d0b_dgt_open _ _ H0 j C); auto. rewrite IHd0b_dg; auto.
Qed.

Lemma d0b_dg_oe_inv : forall e n m z,
  d0b_dg n m (open_exp_wrt_exp_rec n (e_var_f z) e) -> d0b_dg (S n) m e.
Proof.
  induction e; intros p q z H; simpl in H.
  - destruct (lt_eq_lt_dec n p) as [[|]|]; inversion H; subst; constructor; lia.
  - constructor.
  - constructor.
  - constructor.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
Qed.

Lemma d0b_dg_ot_inv : forall e n m Z,
  d0b_dg n m (open_exp_wrt_typ_rec m (t_tvar_f Z) e) -> d0b_dg n (S m) e.
Proof.
  induction e; intros p q Z H; simpl in H.
  - inversion H; subst. constructor; auto.
  - constructor.
  - constructor.
  - constructor.
  - inversion H; subst. constructor; eauto using d0b_dgt_inv.
  - inversion H; subst. constructor; eauto using d0b_dgt_inv.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto using d0b_dgt_inv.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto.
  - inversion H; subst. constructor; eauto using d0b_dgt_inv.
Qed.

Lemma d0b_dg_of_lc : forall e, lc_exp e -> d0b_dg 0 0 e.
Proof.
  intros e H. induction H; try constructor; auto using d0b_dgt_of_lc.
  - destruct (atom_fresh empty) as [x _].
    apply (d0b_dg_oe_inv e 0 0 x). apply H1.
  - destruct (atom_fresh empty) as [x _].
    apply (d0b_dg_oe_inv e 0 0 x). apply H1.
  - destruct (atom_fresh empty) as [X _].
    apply (d0b_dg_ot_inv e 0 0 X). apply H0.
Qed.

Lemma d0b_oe_lc : forall e, lc_exp e -> forall k v, open_exp_wrt_exp_rec k v e = e.
Proof.
  intros. eapply d0b_dg_oe; [apply d0b_dg_of_lc; eauto | lia].
Qed.

Lemma d0b_ot_lc : forall e, lc_exp e -> forall k A, open_exp_wrt_typ_rec k A e = e.
Proof.
  intros. eapply d0b_dg_ot; [apply d0b_dg_of_lc; eauto | lia].
Qed.

(* ---- rec versions of substitution / opening lemmas ---- *)
Lemma d0b_subst_oe : forall e1 e2 x v k, lc_exp v ->
  subst_exp x v (open_exp_wrt_exp_rec k e2 e1) =
  open_exp_wrt_exp_rec k (subst_exp x v e2) (subst_exp x v e1).
Proof.
  induction e1; intros e2 x0 v k Hv; simpl; d0b_dest; simpl; auto;
    try (f_equal; auto; fail).
  - symmetry. apply d0b_oe_lc; auto.
Qed.

Lemma d0b_subst_ot : forall e x v k A, lc_exp v ->
  subst_exp x v (open_exp_wrt_typ_rec k A e) =
  open_exp_wrt_typ_rec k A (subst_exp x v e).
Proof.
  induction e; intros x0 v k A0 Hv; simpl; d0b_dest; simpl; auto;
    try (f_equal; auto; fail).
  symmetry. apply d0b_ot_lc; auto.
Qed.

Lemma d0b_subst_typ_oe : forall e1 e2 X C k,
  subst_exp_typ X C (open_exp_wrt_exp_rec k e2 e1) =
  open_exp_wrt_exp_rec k (subst_exp_typ X C e2) (subst_exp_typ X C e1).
Proof.
  induction e1; intros e2 X0 C k; simpl; d0b_dest; simpl; auto;
    try (f_equal; auto; fail).
Qed.

Lemma d0b_subst_typ_open_rec : forall B A X C k, lc_typ C ->
  subst_typ X C (open_typ_wrt_typ_rec k A B) =
  open_typ_wrt_typ_rec k (subst_typ X C A) (subst_typ X C B).
Proof.
  induction B; intros A0 X0 C k Hc; simpl; d0b_dest; simpl; auto;
    try (f_equal; auto; fail).
  symmetry. apply open_typ_rec_lc; auto.
Qed.

Lemma d0b_subst_typ_ot : forall e A X C k, lc_typ C ->
  subst_exp_typ X C (open_exp_wrt_typ_rec k A e) =
  open_exp_wrt_typ_rec k (subst_typ X C A) (subst_exp_typ X C e).
Proof.
  induction e; intros A0 X C k Hc; simpl; auto;
    try (f_equal; auto using d0b_subst_typ_open_rec; fail).
Qed.

Lemma d0b_subst_fresh : forall e x v, x `notin` fv_exp e -> subst_exp x v e = e.
Proof.
  induction e; intros x0 v H; simpl in *; auto;
    try (f_equal; auto; fail).
  - destruct (x == x0); auto. subst. exfalso. apply H. fsetdec.
Qed.

Lemma d0b_subst_typ_fresh : forall e X C, X `notin` fv_tvar_exp e -> subst_exp_typ X C e = e.
Proof.
  induction e; intros X0 C H; simpl in *; auto;
    repeat (rewrite subst_typ_fresh by auto);
    try (rewrite IHe by auto); try (rewrite IHe1 by auto); try (rewrite IHe2 by auto); auto.
Qed.

Lemma d0b_subst_intro : forall e x v k, x `notin` fv_exp e -> lc_exp v ->
  open_exp_wrt_exp_rec k v e = subst_exp x v (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  intros. rewrite d0b_subst_oe by auto.
  assert (Hs : subst_exp x v (e_var_f x) = v) by (simpl; d0b_dest; [reflexivity | congruence]).
  rewrite Hs. rewrite d0b_subst_fresh by auto. reflexivity.
Qed.

Lemma d0b_subst_typ_intro : forall e X C k, X `notin` fv_tvar_exp e -> lc_typ C ->
  open_exp_wrt_typ_rec k C e = subst_exp_typ X C (open_exp_wrt_typ_rec k (t_tvar_f X) e).
Proof.
  intros. rewrite d0b_subst_typ_ot by auto.
  assert (Hs : subst_typ X C (t_tvar_f X) = C) by (simpl; d0b_dest; [reflexivity | congruence]).
  rewrite Hs. rewrite d0b_subst_typ_fresh by auto. reflexivity.
Qed.

(* ---- fv facts ---- *)
Lemma d0b_fv_oe_notin : forall e v x k, x `notin` fv_exp e -> x `notin` fv_exp v ->
  x `notin` fv_exp (open_exp_wrt_exp_rec k v e).
Proof.
  induction e; intros v x0 k H1 H2; simpl in *; d0b_dest; simpl; auto.
Qed.

Lemma d0b_fv_oe_inv : forall e v x k, x `notin` fv_exp (open_exp_wrt_exp_rec k v e) ->
  x `notin` fv_exp e.
Proof.
  induction e; intros v x0 k H; simpl in *; auto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
  - apply notin_union; [eapply IHe1 | eapply IHe2]; eauto.
  - apply notin_union; [eapply IHe1 | eapply IHe2]; eauto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
Qed.

Lemma d0b_fv_typ_oe_inv : forall A B X k, X `notin` fv_typ (open_typ_wrt_typ_rec k B A) ->
  X `notin` fv_typ A.
Proof.
  induction A; intros B X0 k H; simpl in *; auto.
  - apply notin_union; [eapply IHA1 | eapply IHA2]; eauto.
  - apply notin_union; [eapply IHA1 | eapply IHA2]; eauto.
  - apply notin_union; [eapply IHA1 | eapply IHA2]; eauto.
  - eapply IHA; eauto.
Qed.

Lemma d0b_fv_typ_oe_notin : forall A B X k, X `notin` fv_typ A -> X `notin` fv_typ B ->
  X `notin` fv_typ (open_typ_wrt_typ_rec k B A).
Proof.
  induction A; intros B X0 k H1 H2; simpl in *; d0b_dest; simpl; auto.
Qed.

Lemma d0b_fv_tvar_ot_inv : forall e B X k, X `notin` fv_tvar_exp (open_exp_wrt_typ_rec k B e) ->
  X `notin` fv_tvar_exp e.
Proof.
  induction e; intros B X0 k H; simpl in *; auto.
  - apply notin_union; [eapply d0b_fv_typ_oe_inv | eapply IHe]; eauto.
  - apply notin_union; [eapply d0b_fv_typ_oe_inv | eapply IHe]; eauto.
  - apply notin_union; [eapply IHe1 | eapply IHe2]; eauto.
  - apply notin_union; [eapply IHe1 | eapply IHe2]; eauto.
  - apply notin_union; [eapply IHe | eapply d0b_fv_typ_oe_inv]; eauto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
  - eapply IHe; eauto.
  - apply notin_union; [eapply IHe | eapply d0b_fv_typ_oe_inv]; eauto.
Qed.

Lemma d0b_fv_tvar_ot_notin : forall e B X k, X `notin` fv_tvar_exp e -> X `notin` fv_typ B ->
  X `notin` fv_tvar_exp (open_exp_wrt_typ_rec k B e).
Proof.
  induction e; intros B X0 k H1 H2; simpl in *; auto.
  all: repeat (first [ apply notin_union | apply d0b_fv_typ_oe_notin | apply IHe | apply IHe1 | apply IHe2 | assumption | eauto using notin_union_1, notin_union_2 ]).
Qed.

Lemma d0b_fv_tvar_oe_inv : forall e v X k, X `notin` fv_tvar_exp (open_exp_wrt_exp_rec k v e) ->
  X `notin` fv_tvar_exp e.
Proof.
  induction e; intros v X0 k H; simpl in *; auto.
  all: repeat (first [ apply notin_union | eapply IHe | eapply IHe1 | eapply IHe2 | eauto using notin_union_1, notin_union_2 ]).
Qed.

Lemma d0b_fv_tvar_oe_notin : forall e v X k, X `notin` fv_tvar_exp e -> X `notin` fv_tvar_exp v ->
  X `notin` fv_tvar_exp (open_exp_wrt_exp_rec k v e).
Proof.
  induction e; intros v X0 k H1 H2; simpl in *; d0b_dest; simpl; auto.
  all: repeat (first [ apply notin_union | apply IHe | apply IHe1 | apply IHe2 | assumption | eauto using notin_union_1, notin_union_2 ]).
Qed.

Lemma d0b_fv_exp_ot : forall e k A, fv_exp (open_exp_wrt_typ_rec k A e) [=] fv_exp e.
Proof.
  induction e; intros k A0; simpl; try reflexivity;
    try (rewrite IHe; reflexivity);
    try (rewrite IHe1, IHe2; reflexivity).
Qed.

Lemma d0b_fv_subst : forall e x v z, z `notin` fv_exp e -> z `notin` fv_exp v ->
  z `notin` fv_exp (subst_exp x v e).
Proof.
  induction e; intros x0 v z H1 H2; simpl in *; d0b_dest; simpl; auto.
  all: repeat (first [ apply notin_union | apply IHe | apply IHe1 | apply IHe2 | assumption | eauto using notin_union_1, notin_union_2 ]).
Qed.

Lemma d0b_fv_subst_typ : forall e X C Z, Z `notin` fv_tvar_exp e -> Z `notin` fv_typ C ->
  Z `notin` fv_tvar_exp (subst_exp_typ X C e).
Proof.
  induction e; intros X0 C Z H1 H2; simpl in *; auto.
  all: repeat (first [ apply notin_union | apply fv_typ_subst | apply IHe | apply IHe1 | apply IHe2 | assumption | eauto using notin_union_1, notin_union_2 ]).
Qed.

Lemma d0b_subst_open_var : forall e x y v, y <> x -> lc_exp v ->
  subst_exp x v (open_exp_wrt_exp e (e_var_f y)) = open_exp_wrt_exp (subst_exp x v e) (e_var_f y).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite d0b_subst_oe by auto. simpl.
  d0b_dest; [congruence | reflexivity].
Qed.

Lemma d0b_subst_typ_open_var : forall e X Y C, Y <> X -> lc_typ C ->
  subst_exp_typ X C (open_exp_wrt_typ e (t_tvar_f Y)) =
  open_exp_wrt_typ (subst_exp_typ X C e) (t_tvar_f Y).
Proof.
  intros. unfold open_exp_wrt_typ. rewrite d0b_subst_typ_ot by auto. simpl.
  d0b_dest; [congruence | reflexivity].
Qed.

Lemma d0b_ren_exp_body : forall n e0,
  (forall e, d0b_size e <= n -> lc_exp e -> forall x y, lc_exp (subst_exp x (e_var_f y) e)) ->
  d0b_size e0 <= n ->
  (forall w, lc_exp (open_exp_wrt_exp e0 (e_var_f w))) ->
  forall x y w, lc_exp (open_exp_wrt_exp (subst_exp x (e_var_f y) e0) (e_var_f w)).
Proof.
  intros n e0 IH Hs H x y w.
  assert (Hz : forall z, z <> x -> lc_exp (open_exp_wrt_exp (subst_exp x (e_var_f y) e0) (e_var_f z))).
  { intros z Hzx. rewrite <- d0b_subst_open_var by auto using lc_e_var_f.
    apply IH; auto. unfold open_exp_wrt_exp. rewrite d0b_size_oe. auto. }
  destruct (w == x) as [->|Hn]; [|auto].
  pick fresh z for (fv_exp e0 `union` {{x}} `union` {{y}}).
  assert (Hzn : z `notin` fv_exp (subst_exp x (e_var_f y) e0)).
  { apply d0b_fv_subst; auto. }
  unfold open_exp_wrt_exp at 1. rewrite (d0b_subst_intro _ z (e_var_f x) 0) by auto using lc_e_var_f.
  apply IH.
  - rewrite d0b_size_oe, d0b_size_subst. auto.
  - apply Hz. auto.
Qed.

Lemma d0b_ren_exp : forall n e, d0b_size e <= n -> lc_exp e ->
  forall x y, lc_exp (subst_exp x (e_var_f y) e).
Proof.
  induction n; intros e Hs Hlc x y.
  - destruct e; simpl in Hs; lia.
  - inversion Hlc; subst; simpl in Hs; simpl.
    + d0b_dest; constructor.
    + constructor.
    + constructor.
    + constructor; auto. intro w. eapply d0b_ren_exp_body; eauto; lia.
    + constructor; auto. intro w. eapply d0b_ren_exp_body; eauto; lia.
    + constructor; apply IHn; auto; lia.
    + constructor; apply IHn; auto; lia.
    + constructor; [apply IHn; auto; lia | auto].
    + constructor; apply IHn; auto; lia.
    + constructor; apply IHn; auto; lia.
    + constructor. intro X. unfold open_exp_wrt_typ.
      rewrite <- d0b_subst_ot by auto using lc_e_var_f.
      apply IHn; [rewrite d0b_size_ot; lia | exact (H X)].
    + constructor; [apply IHn; auto; lia | auto].
Qed.

Lemma d0b_subst_typ_oe_var : forall e X C w,
  open_exp_wrt_exp (subst_exp_typ X C e) (e_var_f w) =
  subst_exp_typ X C (open_exp_wrt_exp e (e_var_f w)).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite d0b_subst_typ_oe. reflexivity.
Qed.

Lemma d0b_ren_typ_body : forall n e0,
  (forall e, d0b_size e <= n -> lc_exp e -> forall X Y, lc_exp (subst_exp_typ X (t_tvar_f Y) e)) ->
  d0b_size e0 <= n ->
  (forall W, lc_exp (open_exp_wrt_typ e0 (t_tvar_f W))) ->
  forall X Y W, lc_exp (open_exp_wrt_typ (subst_exp_typ X (t_tvar_f Y) e0) (t_tvar_f W)).
Proof.
  intros n e0 IH Hs H X Y W.
  assert (Hz : forall Z, Z <> X -> lc_exp (open_exp_wrt_typ (subst_exp_typ X (t_tvar_f Y) e0) (t_tvar_f Z))).
  { intros Z HZ. rewrite <- d0b_subst_typ_open_var by auto using lc_t_tvar_f.
    apply IH; auto. unfold open_exp_wrt_typ. rewrite d0b_size_ot. auto. }
  destruct (W == X) as [->|Hn]; [|auto].
  pick fresh Z for (fv_tvar_exp e0 `union` {{X}} `union` {{Y}}).
  assert (Hzn : Z `notin` fv_tvar_exp (subst_exp_typ X (t_tvar_f Y) e0)).
  { apply d0b_fv_subst_typ; simpl; auto. }
  unfold open_exp_wrt_typ at 1.
  rewrite (d0b_subst_typ_intro _ Z (t_tvar_f X) 0) by auto using lc_t_tvar_f.
  apply IH.
  - rewrite d0b_size_ot, d0b_size_subst_typ. auto.
  - apply Hz. auto.
Qed.

Lemma d0b_ren_typ : forall n e, d0b_size e <= n -> lc_exp e ->
  forall X Y, lc_exp (subst_exp_typ X (t_tvar_f Y) e).
Proof.
  induction n; intros e Hs Hlc X Y.
  - destruct e; simpl in Hs; lia.
  - inversion Hlc; subst; simpl in Hs; simpl.
    + constructor.
    + constructor.
    + constructor.
    + constructor; [apply subst_typ_lc; auto using lc_t_tvar_f | ].
      intro w. rewrite d0b_subst_typ_oe_var. apply IHn; auto.
      unfold open_exp_wrt_exp. rewrite d0b_size_oe. lia.
    + constructor; [apply subst_typ_lc; auto using lc_t_tvar_f | ].
      intro w. rewrite d0b_subst_typ_oe_var. apply IHn; auto.
      unfold open_exp_wrt_exp. rewrite d0b_size_oe. lia.
    + constructor; apply IHn; auto; lia.
    + constructor; apply IHn; auto; lia.
    + constructor; [apply IHn; auto; lia | apply subst_typ_lc; auto using lc_t_tvar_f].
    + constructor; apply IHn; auto; lia.
    + constructor; apply IHn; auto; lia.
    + constructor. intro W. eapply d0b_ren_typ_body; eauto; lia.
    + constructor; [apply IHn; auto; lia | apply subst_typ_lc; auto using lc_t_tvar_f].
Qed.

Lemma d0b_subst_lc_body : forall e x v,
  (forall w, lc_exp (subst_exp x v (open_exp_wrt_exp e (e_var_f w)))) -> lc_exp v ->
  forall w, lc_exp (open_exp_wrt_exp (subst_exp x v e) (e_var_f w)).
Proof.
  intros e x v H Hv w.
  pick fresh z for (fv_exp e `union` fv_exp v `union` {{x}}).
  assert (Hz : lc_exp (open_exp_wrt_exp (subst_exp x v e) (e_var_f z))).
  { rewrite <- d0b_subst_open_var by auto. apply H. }
  assert (Hzn : z `notin` fv_exp (subst_exp x v e)).
  { apply d0b_fv_subst; auto. }
  unfold open_exp_wrt_exp at 1.
  rewrite (d0b_subst_intro _ z (e_var_f w) 0) by auto using lc_e_var_f.
  eapply d0b_ren_exp; [apply le_n | exact Hz].
Qed.

Lemma d0b_subst_typ_lc : forall e X C, lc_exp e -> lc_typ C -> lc_exp (subst_exp_typ X C e).
Proof.
  intros e X C H Hc. induction H; simpl.
  - constructor.
  - constructor.
  - constructor.
  - constructor; [apply subst_typ_lc; auto | ].
    intro w. rewrite d0b_subst_typ_oe_var. apply H1.
  - constructor; [apply subst_typ_lc; auto | ].
    intro w. rewrite d0b_subst_typ_oe_var. apply H1.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto. apply subst_typ_lc; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor. intro Y.
    pick fresh Z for (fv_tvar_exp e `union` fv_typ C `union` {{X}}).
    assert (Hz : lc_exp (open_exp_wrt_typ (subst_exp_typ X C e) (t_tvar_f Z))).
    { rewrite <- d0b_subst_typ_open_var by auto. apply H0. }
    assert (Hzn : Z `notin` fv_tvar_exp (subst_exp_typ X C e)).
    { apply d0b_fv_subst_typ; auto. }
    unfold open_exp_wrt_typ at 1.
    rewrite (d0b_subst_typ_intro _ Z (t_tvar_f Y) 0) by auto using lc_t_tvar_f.
    eapply d0b_ren_typ; [apply le_n | exact Hz].
  - constructor; auto. apply subst_typ_lc; auto.
Qed.

(* ================= statements ================= *)

(* ---- expressions ---- *)
Lemma open_exp_wrt_exp_lc : forall e v, lc_exp e -> open_exp_wrt_exp e v = e.
Proof.
  intros. unfold open_exp_wrt_exp. apply d0b_oe_lc; auto.
Qed.

Lemma open_exp_wrt_typ_lc : forall e A, lc_exp e -> open_exp_wrt_typ e A = e.
Proof.
  intros. unfold open_exp_wrt_typ. apply d0b_ot_lc; auto.
Qed.

Lemma subst_exp_fresh : forall e x v, x `notin` fv_exp e -> subst_exp x v e = e.
Proof. exact d0b_subst_fresh. Qed.

Lemma subst_exp_lc : forall e x v, lc_exp e -> lc_exp v -> lc_exp (subst_exp x v e).
Proof.
  intros e x v H Hv. induction H; simpl.
  - d0b_dest; auto using lc_e_var_f.
  - constructor.
  - constructor.
  - constructor; auto. apply d0b_subst_lc_body; auto.
  - constructor; auto. apply d0b_subst_lc_body; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor. intro Y. unfold open_exp_wrt_typ.
    rewrite <- d0b_subst_ot by auto. apply H0.
  - constructor; auto.
Qed.

Lemma subst_exp_open_exp : forall e1 e2 x v, lc_exp v ->
  subst_exp x v (open_exp_wrt_exp e1 e2) = open_exp_wrt_exp (subst_exp x v e1) (subst_exp x v e2).
Proof.
  intros. unfold open_exp_wrt_exp. apply d0b_subst_oe; auto.
Qed.

Lemma subst_exp_open_var : forall e x y v, y <> x -> lc_exp v ->
  subst_exp x v (open_exp_wrt_exp e (e_var_f y)) = open_exp_wrt_exp (subst_exp x v e) (e_var_f y).
Proof. exact d0b_subst_open_var. Qed.

Lemma subst_exp_intro : forall e x v, x `notin` fv_exp e -> lc_exp v ->
  open_exp_wrt_exp e v = subst_exp x v (open_exp_wrt_exp e (e_var_f x)).
Proof.
  intros. unfold open_exp_wrt_exp. apply d0b_subst_intro; auto.
Qed.

Lemma subst_exp_open_typ : forall e x v A, lc_exp v ->
  subst_exp x v (open_exp_wrt_typ e A) = open_exp_wrt_typ (subst_exp x v e) A.
Proof.
  intros. unfold open_exp_wrt_typ. apply d0b_subst_ot; auto.
Qed.

Lemma lc_exp_open_cof : forall e L, (forall x, x `notin` L -> lc_exp (open_exp_wrt_exp e (e_var_f x))) ->
  forall y, lc_exp (open_exp_wrt_exp e (e_var_f y)).
Proof.
  intros e L H y.
  pick fresh z for (L `union` fv_exp e).
  rewrite (subst_exp_intro e z (e_var_f y)) by auto using lc_e_var_f.
  eapply d0b_ren_exp; [apply le_n | apply H; auto].
Qed.

Lemma lc_exp_open_exp : forall e v, (forall y, lc_exp (open_exp_wrt_exp e (e_var_f y))) -> lc_exp v ->
  lc_exp (open_exp_wrt_exp e v).
Proof.
  intros e v H Hv.
  pick fresh x for (fv_exp e).
  rewrite (subst_exp_intro e x v) by auto.
  apply subst_exp_lc; auto.
Qed.

Lemma lc_exp_open_typ_cof : forall e L, (forall X, X `notin` L -> lc_exp (open_exp_wrt_typ e (t_tvar_f X))) ->
  forall Y, lc_exp (open_exp_wrt_typ e (t_tvar_f Y)).
Proof.
  intros e L H Y.
  pick fresh Z for (L `union` fv_tvar_exp e).
  unfold open_exp_wrt_typ.
  rewrite (d0b_subst_typ_intro e Z (t_tvar_f Y) 0) by auto using lc_t_tvar_f.
  eapply d0b_ren_typ; [apply le_n | apply H; auto].
Qed.

Lemma lc_exp_open_typ : forall e A, (forall Y, lc_exp (open_exp_wrt_typ e (t_tvar_f Y))) -> lc_typ A ->
  lc_exp (open_exp_wrt_typ e A).
Proof.
  intros e A H Hc.
  pick fresh X for (fv_tvar_exp e).
  unfold open_exp_wrt_typ.
  rewrite (d0b_subst_typ_intro e X A 0) by auto.
  apply d0b_subst_typ_lc; [exact (H X) | auto].
Qed.

Lemma fv_exp_open_notin : forall e v x, x `notin` fv_exp e -> x `notin` fv_exp v ->
  x `notin` fv_exp (open_exp_wrt_exp e v).
Proof.
  intros. unfold open_exp_wrt_exp. apply d0b_fv_oe_notin; auto.
Qed.

Lemma fv_exp_open_var_inv : forall e x y, x `notin` fv_exp (open_exp_wrt_exp e (e_var_f y)) -> x <> y ->
  x `notin` fv_exp e.
Proof.
  intros. unfold open_exp_wrt_exp in H. eapply d0b_fv_oe_inv; eauto.
Qed.

Lemma fv_exp_open_typ : forall e A, fv_exp (open_exp_wrt_typ e A) [=] fv_exp e.
Proof.
  intros. unfold open_exp_wrt_typ. apply d0b_fv_exp_ot.
Qed.

Lemma fv_tvar_exp_open_var_inv : forall e X Y, X `notin` fv_tvar_exp (open_exp_wrt_typ e (t_tvar_f Y)) -> X <> Y ->
  X `notin` fv_tvar_exp e.
Proof.
  intros. unfold open_exp_wrt_typ in H. eapply d0b_fv_tvar_ot_inv; eauto.
Qed.

Lemma fv_tvar_exp_open_exp_var_inv : forall e X y, X `notin` fv_tvar_exp (open_exp_wrt_exp e (e_var_f y)) ->
  X `notin` fv_tvar_exp e.
Proof.
  intros. unfold open_exp_wrt_exp in H. eapply d0b_fv_tvar_oe_inv; eauto.
Qed.

Lemma fv_tvar_exp_open_exp : forall e v X, X `notin` fv_tvar_exp e -> X `notin` fv_tvar_exp v ->
  X `notin` fv_tvar_exp (open_exp_wrt_exp e v).
Proof.
  intros. unfold open_exp_wrt_exp. apply d0b_fv_tvar_oe_notin; auto.
Qed.

Lemma subst_exp_typ_fresh : forall e X C, X `notin` fv_tvar_exp e -> subst_exp_typ X C e = e.
Proof. exact d0b_subst_typ_fresh. Qed.

Lemma subst_exp_typ_lc : forall e X C, lc_exp e -> lc_typ C -> lc_exp (subst_exp_typ X C e).
Proof. exact d0b_subst_typ_lc. Qed.

Lemma subst_exp_typ_open_exp : forall e1 e2 X C,
  subst_exp_typ X C (open_exp_wrt_exp e1 e2) =
  open_exp_wrt_exp (subst_exp_typ X C e1) (subst_exp_typ X C e2).
Proof.
  intros. unfold open_exp_wrt_exp. apply d0b_subst_typ_oe.
Qed.

Lemma subst_exp_typ_open_typ : forall e A X C, lc_typ C ->
  subst_exp_typ X C (open_exp_wrt_typ e A) =
  open_exp_wrt_typ (subst_exp_typ X C e) (subst_typ X C A).
Proof.
  intros. unfold open_exp_wrt_typ. apply d0b_subst_typ_ot; auto.
Qed.

Lemma subst_exp_typ_open_typ_var : forall e X Y C, Y <> X -> lc_typ C ->
  subst_exp_typ X C (open_exp_wrt_typ e (t_tvar_f Y)) =
  open_exp_wrt_typ (subst_exp_typ X C e) (t_tvar_f Y).
Proof. exact d0b_subst_typ_open_var. Qed.

Lemma subst_exp_typ_intro : forall e X C, X `notin` fv_tvar_exp e -> lc_typ C ->
  open_exp_wrt_typ e C = subst_exp_typ X C (open_exp_wrt_typ e (t_tvar_f X)).
Proof.
  intros. unfold open_exp_wrt_typ. apply d0b_subst_typ_intro; auto.
Qed.

(* ===== D1a ===== *)

Lemma TWell_lc : forall D A, TWell D A -> lc_typ A.
Proof.
  intros D A H. induction H; eauto using lc_t_tvar_f, lc_t_int, lc_t_top, lc_t_bot, lc_t_arrow, lc_t_and, lc_t_rcd.
  apply lc_t_forall; auto.
  eapply lc_typ_open_cof. intros X HX. eauto.
Qed.

Lemma TWell_fv : forall D A, TWell D A -> fv_typ A [<=] dom D.
Proof.
  intros D A H. induction H; simpl.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - match goal with h : binds _ _ (_ : tctx) |- _ => apply binds_In in h; intros Z HZ; apply AtomSetImpl.singleton_1 in HZ; subst; exact h end.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - intros Z HZ. apply AtomSetImpl.union_1 in HZ. destruct HZ as [HZ | HZ].
    + apply IHTWell. exact HZ.
    + pick fresh X for (L `union` {{Z}}).
      assert (Hn: Z `in` fv_typ (open_typ_wrt_typ B (t_tvar_f X))).
      { destruct (AtomSetProperties.In_dec Z (fv_typ (open_typ_wrt_typ B (t_tvar_f X)))) as [h|h]; auto.
        exfalso. apply fv_typ_open_var_inv in h; auto. }
      assert (Hd := H1 X ltac:(auto) Z Hn). simpl in Hd.
      apply AtomSetImpl.add_3 in Hd; auto.
Qed.

Lemma d1a_mono_cons : forall (D D' : tctx) X A,
  (forall Y B, binds Y B D -> exists B', binds Y B' D') ->
  forall Y B, binds Y B ((X,A)::D) -> exists B', binds Y B' ((X,A)::D').
Proof.
  intros D D' X A H Y B Hb. apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
  - subst. exists A. apply binds_cons_2; auto.
  - destruct (H _ _ Hb) as [B' HB']. exists B'. apply binds_cons; auto.
Qed.

Lemma TWell_dom_mono : forall D A, TWell D A -> forall D',
  (forall X B, binds X B D -> exists B', binds X B' D') -> TWell D' A.
Proof.
  intros D A H. induction H; intros D' Hm.
  - constructor.
  - constructor.
  - constructor.
  - destruct (Hm _ _ H) as [B' HB']. eauto using TW_var.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply TW_all with (L := L); auto.
    intros X HX. apply H1; auto. apply d1a_mono_cons; auto.
Qed.

Lemma TWell_weaken : forall D1 D2 D3 A, TWell (D1 ++ D3) A -> TWell (D1 ++ D2 ++ D3) A.
Proof.
  intros D1 D2 D3 A H. eapply TWell_dom_mono; [exact H|].
  intros X B Hb. exists B. apply binds_app_iff in Hb. apply binds_app_iff.
  destruct Hb as [Hb|Hb]; [left; auto| right; apply binds_app_iff; right; auto].
Qed.

Lemma TWell_subst : forall D2 X B D1 A C, TWell (D2 ++ (X,B) :: D1) A -> TWell D1 C ->
  TWell (subst_ctx X C D2 ++ D1) (subst_typ X C A).
Proof.
  intros D2 X B D1 A C H HC.
  remember (D2 ++ (X,B) :: D1) as D eqn:E. revert D2 E.
  induction H; intros D2 E; subst; simpl.
  - constructor.
  - constructor.
  - constructor.
  - destruct (X0 == X).
    + subst. eapply TWell_dom_mono; [exact HC|].
      intros Z B' Hb. exists B'. apply binds_app_iff. right; auto.
    + apply binds_app_iff in H. destruct H as [H|H].
      * eapply TW_var. apply binds_app_iff. left. apply subst_ctx_binds. exact H.
      * apply binds_cons_iff in H. destruct H as [[? ?]|H]; [congruence|].
        eapply TW_var. apply binds_app_iff. right. exact H.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply TW_all with (L := L `union` {{X}}).
    + auto.
    + intros Y HY.
      assert (HlcC := TWell_lc _ _ HC).
      rewrite <- subst_typ_open_var; [|auto|exact HlcC].
      specialize (H1 Y ltac:(auto) ((Y,A)::D2) eq_refl).
      rewrite subst_ctx_cons in H1. simpl in H1. exact H1.
Qed.

Lemma TWell_open : forall D A B C, TWell D (t_forall A B) -> TWell D C ->
  TWell D (open_typ_wrt_typ B C).
Proof.
  intros D A B C H HC. inversion H as [| | | | | | | L D0 A0 B0 HA HB]; subst.
  pick fresh Y for (L `union` fv_typ B).
  rewrite (subst_typ_intro B Y C); [|auto|eapply TWell_lc; eauto].
  assert (Hs := TWell_subst nil Y A D _ C (HB Y ltac:(auto)) HC).
  simpl in Hs. exact Hs.
Qed.

Lemma TWell_forall_inv : forall D A B, TWell D (t_forall A B) ->
  TWell D A /\ forall X, X `notin` dom D -> TWell ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)).
Proof.
  intros D A B H. inversion H as [| | | | | | | L D0 A0 B0 HA HB]; subst. split; auto.
  intros X HX.
  pick fresh Y for (L `union` fv_typ B).
  assert (H1 := HB Y ltac:(auto)).
  assert (H2 : TWell ((Y,A) :: (X,A) :: D) (open_typ_wrt_typ B (t_tvar_f Y))).
  { apply (TWell_weaken ((Y,A)::nil) ((X,A)::nil) D). simpl. exact H1. }
  assert (Hs := TWell_subst nil Y A ((X,A)::D) _ (t_tvar_f X) H2).
  simpl in Hs. rewrite subst_typ_rename in Hs; auto.
  apply Hs. eapply TW_var. apply binds_cons_2; auto.
Qed.

Lemma TWell_forall_intro : forall D A B X, TWell D A -> X `notin` dom D -> X `notin` fv_typ B ->
  TWell ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)) -> TWell D (t_forall A B).
Proof.
  intros D A B X HA HX HB H.
  apply TW_all with (L := {{X}}); auto.
  intros Y HY.
  assert (H2 : TWell ((X,A) :: (Y,A) :: D) (open_typ_wrt_typ B (t_tvar_f X))).
  { apply (TWell_weaken ((X,A)::nil) ((Y,A)::nil) D). simpl. exact H. }
  assert (Hs := TWell_subst nil X A ((Y,A)::D) _ (t_tvar_f Y) H2).
  simpl in Hs. rewrite subst_typ_rename in Hs; auto.
  apply Hs. eapply TW_var. apply binds_cons_2; auto.
Qed.

Lemma TCWell_uniq : forall D, TCWell D -> uniq D.
Proof.
  intros D H. induction H; auto.
Qed.

Lemma TCWell_cons_inv : forall D X A, TCWell ((X,A) :: D) -> TCWell D /\ TWell D A /\ X `notin` dom D.
Proof.
  intros D X A H. inversion H; subst. repeat split; auto.
  apply uniq_cons_iff in H5. tauto.
Qed.

Lemma TCWell_cons : forall D X A, TCWell D -> TWell D A -> X `notin` dom D -> TCWell ((X,A) :: D).
Proof.
  intros. constructor; auto.
  apply uniq_cons_iff. split; auto. apply TCWell_uniq; auto.
Qed.

Lemma TCWell_binds : forall D X A, TCWell D -> binds X A D -> TWell D A.
Proof.
  intros D X A H. induction H; intros Hb.
  - inversion Hb.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
    + subst. eapply TWell_dom_mono; [eauto|].
      intros Z B Hz. exists B. apply binds_cons; auto.
    + eapply TWell_dom_mono; [apply IHTCWell; exact Hb|].
      intros Z B Hz. exists B. apply binds_cons; auto.
Qed.

Lemma TCWell_suffix : forall D1 D2, TCWell (D1 ++ D2) -> TCWell D2.
Proof.
  induction D1 as [|[Y A] D1 IH]; intros D2 H; simpl in H; auto.
  apply IH. inversion H; subst. auto.
Qed.

Lemma d1a_dom_app_cons : forall (D2 D1 : list (atom * typ)) X B B',
  dom (D2 ++ (X,B) :: D1) [=] dom (D2 ++ (X,B') :: D1).
Proof.
  induction D2 as [|[Y A] D2 IH]; intros; simpl; [fsetdec|].
  specialize (IH D1 X B B'). fsetdec.
Qed.

Lemma TCWell_subst : forall D2 X B D1 C, TCWell (D2 ++ (X,B) :: D1) -> TWell D1 C ->
  TCWell (subst_ctx X C D2 ++ D1).
Proof.
  induction D2 as [|[Y A] D2 IH]; intros X B D1 C H HC; simpl in *.
  - apply TCWell_cons_inv in H. tauto.
  - apply TCWell_cons_inv in H. destruct H as [H1 [H2 H3]].
    specialize (IH _ _ _ _ H1 HC).
    apply TCWell_cons; auto.
    + apply (TWell_subst _ _ _ _ _ _ H2 HC).
    + rewrite dom_app in H3. rewrite dom_app. rewrite subst_ctx_dom. simpl in H3. auto.
Qed.

Lemma d1a_narrow_mono : forall (D2 D1 : list (atom * typ)) X B B',
  forall Z C, binds Z C (D2 ++ (X,B) :: D1) -> exists C', binds Z C' (D2 ++ (X,B') :: D1).
Proof.
  intros D2 D1 X B B' Z C Hz.
  apply binds_app_iff in Hz. destruct Hz as [Hz|Hz].
  - exists C. apply binds_app_iff. left; auto.
  - apply binds_cons_iff in Hz. destruct Hz as [[? ?]|Hz].
    + subst. exists B'. apply binds_app_iff. right. apply binds_cons_2; auto.
    + exists C. apply binds_app_iff. right. apply binds_cons; auto.
Qed.

Lemma TCWell_narrow : forall D2 X B D1 B', TCWell (D2 ++ (X,B) :: D1) -> TWell D1 B' ->
  TCWell (D2 ++ (X,B') :: D1).
Proof.
  induction D2 as [|[Y A] D2 IH]; intros X B D1 B' H HB; simpl in *.
  - apply TCWell_cons_inv in H. destruct H as [H1 [H2 H3]].
    apply TCWell_cons; auto.
  - apply TCWell_cons_inv in H. destruct H as [H1 [H2 H3]].
    apply TCWell_cons.
    + eapply IH; eauto.
    + eapply TWell_dom_mono; [exact H2|]. apply d1a_narrow_mono.
    + pose proof (d1a_dom_app_cons D2 D1 X B B') as Hd. fsetdec.
Qed.

Lemma CWell_binds : forall D G x A, CWell D G -> binds x A G -> TWell D A.
Proof.
  intros D G x A H. induction H; intros Hb.
  - inversion Hb.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb]; [subst; auto|auto].
Qed.

Lemma CWell_cons_inv : forall D G x A, CWell D ((x,A) :: G) -> CWell D G /\ TWell D A.
Proof.
  intros. inversion H; subst. auto.
Qed.

Lemma CWell_remove : forall D G1 x A G2, CWell D (G1 ++ (x,A) :: G2) -> CWell D (G1 ++ G2).
Proof.
  induction G1 as [|[y B] G1 IH]; intros x A G2 H; simpl in *.
  - apply CWell_cons_inv in H. tauto.
  - apply CWell_cons_inv in H. destruct H as [H1 H2].
    constructor; eauto.
Qed.

Lemma CWell_ins : forall D G1 x A G2, CWell D (G1 ++ G2) -> TWell D A -> CWell D (G1 ++ (x,A) :: G2).
Proof.
  induction G1 as [|[y B] G1 IH]; intros x A G2 H HA; simpl in *.
  - constructor; auto.
  - apply CWell_cons_inv in H. destruct H as [H1 H2].
    constructor; eauto.
Qed.

Lemma CWell_dom_mono : forall D G D', CWell D G ->
  (forall X B, binds X B D -> exists B', binds X B' D') -> CWell D' G.
Proof.
  intros D G D' H Hm. induction H; constructor; auto.
  eapply TWell_dom_mono; eauto.
Qed.

Lemma CWell_weaken : forall D1 D2 D3 G, CWell (D1 ++ D3) G -> CWell (D1 ++ D2 ++ D3) G.
Proof.
  intros D1 D2 D3 G H. eapply CWell_dom_mono; [exact H|].
  intros X B Hb. exists B. apply binds_app_iff in Hb. apply binds_app_iff.
  destruct Hb as [Hb|Hb]; [left; auto| right; apply binds_app_iff; right; auto].
Qed.

Lemma CWell_narrow : forall D2 X B D1 B' G, CWell (D2 ++ (X,B) :: D1) G -> CWell (D2 ++ (X,B') :: D1) G.
Proof.
  intros D2 X B D1 B' G H. eapply CWell_dom_mono; [exact H|]. apply d1a_narrow_mono.
Qed.

Lemma CWell_subst : forall D2 X B D1 G C, CWell (D2 ++ (X,B) :: D1) G -> TWell D1 C ->
  CWell (subst_ctx X C D2 ++ D1) (subst_ctx X C G).
Proof.
  intros D2 X B D1 G C H HC. remember (D2 ++ (X,B) :: D1) as D eqn:E.
  induction H; subst.
  - constructor.
  - rewrite subst_ctx_cons. constructor; auto.
    eapply TWell_subst; eauto.
Qed.

Lemma CWell_app_inv : forall D G1 G2, CWell D (G1 ++ G2) -> CWell D G1 /\ CWell D G2.
Proof.
  induction G1 as [|[y B] G1 IH]; intros G2 H; simpl in *.
  - split; auto. constructor.
  - apply CWell_cons_inv in H. destruct H as [H1 H2].
    destruct (IH _ H1). split; auto. constructor; auto.
Qed.

Lemma CWell_fv : forall D G x A, CWell D G -> binds x A G -> fv_typ A [<=] dom D.
Proof.
  intros. eapply TWell_fv. eapply CWell_binds; eauto.
Qed.

Lemma CWell_subst_ctx_fresh : forall D G X C, CWell D G -> X `notin` dom D -> subst_ctx X C G = G.
Proof.
  intros D G X C H HX. induction H.
  - reflexivity.
  - rewrite subst_ctx_cons. rewrite (IHCWell HX). assert (Hf : X `notin` fv_typ A).
  { pose proof (TWell_fv _ _ H0). fsetdec. }
  rewrite (subst_typ_fresh A X C Hf). reflexivity.
Qed.

(* ===== D1b ===== *)


Lemma ord_lc : forall A, ord A -> lc_typ A.
Proof.
  intros A H. induction H; try constructor; auto.
  - eapply lc_typ_open_cof. eauto.
Qed.

Lemma spl_lc : forall A B C, spl A B C -> lc_typ A /\ lc_typ B /\ lc_typ C.
Proof.
  intros A B C H. induction H.
  - destruct IHspl as [? [? ?]]. repeat split; constructor; auto.
  - repeat split; constructor; auto;
      eapply lc_typ_open_cof; intros X HX; destruct (H1 X HX) as [? [? ?]]; eauto.
  - destruct IHspl as [? [? ?]]. repeat split; constructor; auto.
  - repeat split; try constructor; auto.
Qed.

Lemma botLike_lc : forall A, botLike A -> lc_typ A.
Proof.
  intros A H. induction H; constructor; auto.
Qed.

Lemma ord_spl_excl : forall A B C, ord A -> spl A B C -> False.
Proof.
  intros A B C H. revert B C. induction H; intros B' C' Hs; inversion Hs; subst; eauto.
  pick fresh X for (L `union` L0). eapply H1 with (X := X); eauto.
Qed.

Lemma spl_det : forall A B C B' C', spl A B C -> spl A B' C' -> B = B' /\ C = C'.
Proof.
  intros A B C B' C' H. revert B' C'. induction H; intros B' C' Hs; inversion Hs; subst.
  - edestruct IHspl as [E1 E2]; [eassumption|]; subst; auto.
  - pick fresh X for (L `union` L0 `union` fv_typ C1 `union` fv_typ C2 `union` fv_typ C0 `union` fv_typ C3).
    match goal with Hx : forall Y, Y `notin` L0 -> spl _ _ _ |- _ => destruct (H1 X ltac:(auto) _ _ (Hx X ltac:(auto))) as [E1 E2] end.
    split; f_equal; eapply open_typ_inj; eauto.
  - edestruct IHspl as [E1 E2]; [eassumption|]; subst; auto.
  - auto.
Qed.

Lemma spl_and_inv : forall A B C D, spl (t_and A B) C D -> C = A /\ D = B.
Proof.
  intros. inversion H; subst; auto.
Qed.

Lemma spl_size : forall A B C, spl A B C -> size_typ B < size_typ A /\ size_typ C < size_typ A.
Proof.
  intros A B C H. induction H; simpl in *; try lia.
  pick fresh X for L. specialize (H1 X ltac:(auto)).
  rewrite !size_open_var in H1. lia.
Qed.


Lemma d1b_ord_subst_var : forall A X Y, ord A -> ord (subst_typ X (t_tvar_f Y) A).
Proof.
  intros A X Y H. induction H; simpl.
  - destruct (X0 == X); constructor.
  - constructor.
  - constructor.
  - constructor.
  - constructor; auto. apply subst_typ_lc; auto. constructor.
  - apply O_all with (L := L `union` {{X}}).
    + apply subst_typ_lc; auto. constructor.
    + intros Z HZ.
      rewrite <- subst_typ_open_var by (auto; constructor).
      eapply H1. auto.
  - constructor; auto.
Qed.

Lemma d1b_spl_subst : forall A B C X D, spl A B C -> lc_typ D ->
  spl (subst_typ X D A) (subst_typ X D B) (subst_typ X D C).
Proof.
  intros A B C X D H HD. induction H; simpl.
  - constructor; auto. apply subst_typ_lc; auto.
  - apply Sp_all with (L := L `union` {{X}}).
    + apply subst_typ_lc; auto.
    + intros Z HZ.
      rewrite <- !subst_typ_open_var by (auto; constructor; auto).
      apply H1. auto.
  - constructor; auto.
  - constructor; apply subst_typ_lc; auto.
Qed.

Lemma d1b_ord_rename : forall B X Y, ord (open_typ_wrt_typ B (t_tvar_f X)) ->
  X `notin` fv_typ B -> ord (open_typ_wrt_typ B (t_tvar_f Y)).
Proof.
  intros. rewrite <- (subst_typ_rename B X Y) by auto.
  apply d1b_ord_subst_var. auto.
Qed.

Lemma d1b_ord_forall_intro : forall A B X, lc_typ A -> X `notin` fv_typ B ->
  ord (open_typ_wrt_typ B (t_tvar_f X)) -> ord (t_forall A B).
Proof.
  intros. apply O_all with (L := {}); auto.
  intros. eapply d1b_ord_rename; eauto.
Qed.

Lemma d1b_spl_forall_intro : forall A B B1 B2 X, lc_typ A ->
  X `notin` fv_typ B `union` fv_typ B1 `union` fv_typ B2 ->
  spl (open_typ_wrt_typ B (t_tvar_f X)) (open_typ_wrt_typ B1 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X)) ->
  spl (t_forall A B) (t_forall A B1) (t_forall A B2).
Proof.
  intros. apply Sp_all with (L := {}); auto.
  intros Y HY.
  rewrite <- (subst_typ_rename B X Y) by auto.
  rewrite <- (subst_typ_rename B1 X Y) by auto.
  rewrite <- (subst_typ_rename B2 X Y) by auto.
  apply d1b_spl_subst; auto. constructor.
Qed.

Lemma ord_or_spl : forall A, lc_typ A -> ord A \/ exists B C, spl A B C.
Proof.
  intros A H. induction H.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - pick fresh X for (fv_typ B).
    destruct (H1 X) as [Ho | [D1 [D2 Hs]]].
    + left. eapply d1b_ord_forall_intro; eauto.
    + right. destruct (spl_lc _ _ _ Hs) as [_ [L1 L2]].
      exists (t_forall A (close_typ X D1)), (t_forall A (close_typ X D2)).
      eapply d1b_spl_forall_intro with (X := X); eauto.
      * pose proof (close_typ_fresh D1 X). pose proof (close_typ_fresh D2 X). auto.
      * rewrite !close_typ_open_var by auto. auto.
  - destruct IHlc_typ2 as [Ho | [C1 [C2 Hs]]].
    + left. constructor; auto.
    + right. exists (t_arrow A C1), (t_arrow A C2). constructor; auto.
  - right. exists A, B. constructor; auto.
  - destruct IHlc_typ as [Ho | [C1 [C2 Hs]]].
    + left. constructor; auto.
    + right. exists (t_rcd l C1), (t_rcd l C2). constructor; auto.
Qed.

Lemma ord_subst_var : forall A X Y, ord A -> ord (subst_typ X (t_tvar_f Y) A).
Proof. exact d1b_ord_subst_var. Qed.

Lemma spl_subst : forall A B C X D, spl A B C -> lc_typ D ->
  spl (subst_typ X D A) (subst_typ X D B) (subst_typ X D C).
Proof. exact d1b_spl_subst. Qed.

Lemma ord_forall_inv : forall A B, ord (t_forall A B) ->
  lc_typ A /\ forall X, ord (open_typ_wrt_typ B (t_tvar_f X)).
Proof.
  intros A B H. inversion H; subst. split; auto.
  intros X. pick fresh Y for (L `union` fv_typ B).
  eapply d1b_ord_rename with (X := Y); auto.
Qed.

Lemma ord_forall_intro : forall A B X, lc_typ A -> X `notin` fv_typ B ->
  ord (open_typ_wrt_typ B (t_tvar_f X)) -> ord (t_forall A B).
Proof. exact d1b_ord_forall_intro. Qed.

Lemma spl_forall_inv : forall A B C1 C2, spl (t_forall A B) C1 C2 ->
  exists B1 B2, C1 = t_forall A B1 /\ C2 = t_forall A B2 /\ lc_typ A /\
    forall X, spl (open_typ_wrt_typ B (t_tvar_f X)) (open_typ_wrt_typ B1 (t_tvar_f X))
                  (open_typ_wrt_typ B2 (t_tvar_f X)).
Proof.
  intros A B C1 C2 H. inversion H; subst.
  exists C0, C3. repeat split; auto.
  intros X. pick fresh Y for (L `union` fv_typ B `union` fv_typ C0 `union` fv_typ C3).
  rewrite <- (subst_typ_rename B Y X) by auto.
  rewrite <- (subst_typ_rename C0 Y X) by auto.
  rewrite <- (subst_typ_rename C3 Y X) by auto.
  apply d1b_spl_subst; auto. constructor.
Qed.

Lemma spl_forall_intro : forall A B B1 B2 X, lc_typ A ->
  X `notin` fv_typ B `union` fv_typ B1 `union` fv_typ B2 ->
  spl (open_typ_wrt_typ B (t_tvar_f X)) (open_typ_wrt_typ B1 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X)) ->
  spl (t_forall A B) (t_forall A B1) (t_forall A B2).
Proof. exact d1b_spl_forall_intro. Qed.

Lemma spl_open : forall B B1 B2 A0,
  (forall X, spl (open_typ_wrt_typ B (t_tvar_f X)) (open_typ_wrt_typ B1 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) ->
  lc_typ A0 ->
  spl (open_typ_wrt_typ B A0) (open_typ_wrt_typ B1 A0) (open_typ_wrt_typ B2 A0).
Proof.
  intros B B1 B2 A0 H HA.
  pick fresh X for (fv_typ B `union` fv_typ B1 `union` fv_typ B2).
  rewrite (subst_typ_intro B X A0) by auto.
  rewrite (subst_typ_intro B1 X A0) by auto.
  rewrite (subst_typ_intro B2 X A0) by auto.
  apply d1b_spl_subst; auto.
Qed.

Lemma spl_twell : forall A B C D, spl A B C -> TWell D A -> TWell D B /\ TWell D C.
Proof.
  intros A B C D H. revert D. induction H; intros D HW.
  - inversion HW; subst. edestruct IHspl as [? ?]; [eassumption|]. split; constructor; auto.
  - destruct (TWell_forall_inv _ _ _ HW) as [HA HB].
    split; apply TW_all with (L := L `union` dom D); auto;
      intros X HX; destruct (H1 X ltac:(auto) ((X,A)::D) (HB X ltac:(auto))); auto.
  - inversion HW; subst. edestruct IHspl as [? ?]; [eassumption|]. split; constructor; auto.
  - inversion HW; subst. split; auto.
Qed.

Lemma spl_twell_rev : forall A B C D, spl A B C -> TWell D B -> TWell D C -> TWell D A.
Proof.
  intros A B C D H. revert D. induction H; intros D HB HC.
  - inversion HB; subst. inversion HC; subst. constructor; auto.
  - destruct (TWell_forall_inv _ _ _ HB) as [HA HB'].
    destruct (TWell_forall_inv _ _ _ HC) as [_ HC'].
    apply TW_all with (L := L `union` dom D); auto.
  - inversion HB; subst. inversion HC; subst. constructor; auto.
  - constructor; auto.
Qed.

Lemma botLike_subst : forall A X C, botLike A -> lc_typ C -> botLike (subst_typ X C A).
Proof.
  intros A X C H HC. induction H; simpl.
  - constructor.
  - apply BL_andl; auto. apply subst_typ_lc; auto.
  - apply BL_andr; auto. apply subst_typ_lc; auto.
Qed.

Lemma botLike_inv_shape : forall A, botLike A -> A = t_bot \/ exists B C, A = t_and B C.
Proof.
  intros A H. inversion H; subst; eauto.
Qed.

Lemma topLike_TCWell : forall D A, topLike D A -> TCWell D.
Proof.
  intros D A H. induction H; auto.
  pick fresh X for L. specialize (H0 X ltac:(auto)).
  apply TCWell_cons_inv in H0. tauto.
Qed.

Lemma topLike_TWell : forall D A, topLike D A -> TWell D A.
Proof.
  intros D A H. induction H.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - assert (HA : TWell D A).
    { pick fresh X for L. specialize (H X ltac:(auto)).
      apply topLike_TCWell in H. apply TCWell_cons_inv in H. tauto. }
    apply TW_all with (L := L); auto.
  - econstructor; eauto.
Qed.

Lemma botLike_topLike_excl : forall D A, botLike A -> topLike D A -> False.
Proof.
  intros D A H. revert D. induction H; intros D HT; inversion HT; subst; eauto.
Qed.

Lemma topLike_weaken : forall D1 D2 D3 A, topLike (D1 ++ D3) A -> TCWell (D1 ++ D2 ++ D3) ->
  topLike (D1 ++ D2 ++ D3) A.
Proof.
  intros D1 D2 D3 A H. remember (D1 ++ D3) as D eqn:E.
  revert D1 D2 D3 E. induction H; intros D1 D2 D3 E HC; subst.
  - constructor; auto.
  - constructor; eauto.
  - constructor; eauto. apply TWell_weaken; auto.
  - constructor; eauto.
  - assert (HA : TWell (D1 ++ D3) A).
    { assert (TWell (D1 ++ D3) (t_forall A B)) by
        (eapply topLike_TWell; eapply TL_all; eauto).
      apply TWell_forall_inv in H1. tauto. }
    apply TL_all with (L := L `union` dom (D1 ++ D2 ++ D3)).
    intros X HX.
    assert (HX' : X `notin` dom (D1 ++ D2 ++ D3)) by auto.
    apply (H0 X ltac:(auto) ((X,A) :: D1) D2 D3 eq_refl).
    simpl. apply TCWell_cons; auto. apply TWell_weaken; auto.
  - apply binds_app_1 in H0. destruct H0.
    + econstructor; eauto using binds_app_2, binds_app_3.
    + econstructor; eauto using binds_app_2, binds_app_3.
Qed.

Lemma d1b_binds_narrow : forall (D2 : tctx) (X : atom) (B : typ) (D1 : tctx) (B' : typ) (Y : atom) (C : typ),
  binds Y C (D2 ++ (X,B) :: D1) ->
  exists C' : typ, binds Y C' (D2 ++ (X,B') :: D1).
Proof.
  intros D2 X B D1 B' Y C H.
  apply binds_app_1 in H. destruct H as [H | H].
  - exists C. apply binds_app_2; auto.
  - apply binds_cons_iff in H. destruct H as [[? ?] | H]; subst.
    + exists B'. apply binds_app_3. apply binds_cons_iff; auto.
    + exists C. apply binds_app_3. apply binds_cons_iff; auto.
Qed.

Lemma d1b_TWell_narrow : forall D2 X B D1 B' A, TWell (D2 ++ (X,B) :: D1) A ->
  TWell (D2 ++ (X,B') :: D1) A.
Proof.
  intros. eapply TWell_dom_mono; eauto.
  intros. eapply d1b_binds_narrow; eauto.
Qed.

Lemma topLike_narrow : forall D2 X B D1 B' T, topLike (D2 ++ (X,B) :: D1) T ->
  TWell D1 B' -> (botLike B -> botLike B') -> topLike (D2 ++ (X,B') :: D1) T.
Proof.
  intros D2 X B D1 B' T H. remember (D2 ++ (X,B) :: D1) as D eqn:E.
  revert D2 E. induction H; intros D2 E HB Hb; subst.
  - constructor. eapply TCWell_narrow; eauto.
  - constructor; eauto.
  - constructor; eauto. eapply d1b_TWell_narrow; eauto.
  - constructor; eauto.
  - apply TL_all with (L := L). intros Y HY.
    apply (H0 Y HY ((Y,A) :: D2) eq_refl HB Hb).
  - assert (HC : TCWell (D2 ++ (X,B') :: D1)) by (eapply TCWell_narrow; eauto).
    apply binds_app_1 in H0. destruct H0 as [H0 | H0].
    + econstructor; eauto using binds_app_2.
    + apply binds_cons_iff in H0. destruct H0 as [[? ?] | H0]; subst.
      * eapply TL_var with (A := B'); [exact HC | | apply Hb; auto].
        apply binds_app_3. apply binds_cons_iff; auto.
      * eapply TL_var with (A := A); [exact HC | | auto].
        apply binds_app_3. apply binds_cons_iff; auto.
Qed.

Lemma topLike_subst : forall D2 X B D1 T C, topLike (D2 ++ (X,B) :: D1) T ->
  TWell D1 C -> (botLike B -> topLike D1 C) ->
  topLike (subst_ctx X C D2 ++ D1) (subst_typ X C T).
Proof.
  intros D2 X B D1 T C H. remember (D2 ++ (X,B) :: D1) as D eqn:E.
  revert D2 E. induction H; intros D2 E HC Hb; subst; simpl.
  - constructor. eapply TCWell_subst; eauto.
  - constructor; eauto.
  - constructor; eauto. eapply TWell_subst; eauto.
  - constructor; eauto.
  - assert (HlcC : lc_typ C) by (eapply TWell_lc; eauto).
    apply TL_all with (L := L `union` {{X}}). intros Y HY.
    rewrite <- subst_typ_open_var by auto.
    specialize (H0 Y ltac:(auto) ((Y,A) :: D2) eq_refl HC Hb).
    rewrite subst_ctx_cons in H0. simpl in H0. auto.
  - assert (HlcC : lc_typ C) by (eapply TWell_lc; eauto).
    assert (HT : TCWell (subst_ctx X C D2 ++ D1)) by (eapply TCWell_subst; eauto).
    destruct (X0 == X).
    + subst.
      assert (Hu : uniq (D2 ++ (X,B) :: D1)) by (apply TCWell_uniq; auto).
      assert (Hb' : binds X B (D2 ++ (X,B) :: D1)) by
        (apply binds_app_3; apply binds_cons_iff; auto).
      rewrite (binds_unique _ _ _ _ _ H0 Hb' Hu) in *.
      specialize (Hb H1).
      pose proof (topLike_weaken nil (subst_ctx X C D2) D1 C) as Hw.
      simpl in Hw. apply Hw; auto.
    + apply binds_app_1 in H0. destruct H0 as [H0 | H0].
      * eapply TL_var with (A := subst_typ X C A); eauto.
        -- apply binds_app_2. apply subst_ctx_binds; eauto.
        -- apply botLike_subst; auto.
      * apply binds_cons_iff in H0. destruct H0 as [[? ?] | H0]; [congruence|].
        eapply TL_var; eauto using binds_app_3.
Qed.

Lemma topLike_spl : forall A B C D, spl A B C -> (topLike D A <-> topLike D B /\ topLike D C).
Proof.
  intros A B C D H. revert D. induction H; intros D.
  - split.
    + intros HT. inversion HT; subst. apply IHspl in H5. destruct H5.
      split; constructor; auto.
    + intros [HT1 HT2]. inversion HT1; subst. inversion HT2; subst.
      constructor; auto. apply IHspl; auto.
  - split.
    + intros HT. inversion HT; subst.
      split; apply TL_all with (L := L `union` L0); intros X HX;
        destruct (H1 X ltac:(auto) ((X,A) :: D)) as [HI _]; 
        edestruct HI as [? ?]; eauto.
    + intros [HT1 HT2]. inversion HT1; subst. inversion HT2; subst.
      apply TL_all with (L := L `union` L0 `union` L1). intros X HX.
      destruct (H1 X ltac:(auto) ((X,A) :: D)) as [_ HI]. apply HI.
      split; auto.
  - split.
    + intros HT. inversion HT; subst. edestruct (proj1 (IHspl D)) as [? ?]; [eassumption|].
      split; constructor; auto.
    + intros [HT1 HT2]. inversion HT1; subst. inversion HT2; subst.
      constructor; auto. apply IHspl; auto.
  - split.
    + intros HT. inversion HT; subst. auto.
    + intros [HT1 HT2]. constructor; auto.
Qed.

Lemma d1b_botLike_dec : forall A, lc_typ A -> botLike A \/ ~ botLike A.
Proof.
  intros A H. induction H.
  - right. intro Hb. inversion Hb.
  - right. intro Hb. inversion Hb.
  - right. intro Hb. inversion Hb.
  - left. constructor.
  - right. intro Hb. inversion Hb.
  - right. intro Hb. inversion Hb.
  - destruct IHlc_typ1 as [H1 | H1].
    + left. apply BL_andl; auto.
    + destruct IHlc_typ2 as [H2 | H2].
      * left. apply BL_andr; auto.
      * right. intro Hb. inversion Hb; subst; contradiction.
  - right. intro Hb. inversion Hb.
Qed.

(* renaming of the bound variable of a forall *)
Lemma d1b_topLike_rename : forall D A B Y X, topLike ((Y,A) :: D) (open_typ_wrt_typ B (t_tvar_f Y)) ->
  Y `notin` fv_typ B -> X `notin` dom D -> X <> Y ->
  topLike ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)).
Proof.
  intros D A B Y X H HY HX Hne.
  pose proof (topLike_TCWell _ _ H) as HC.
  apply TCWell_cons_inv in HC. destruct HC as [HC [HA HYD]].
  assert (HC1 : TCWell ((X,A) :: D)) by (apply TCWell_cons; auto).
  assert (HA1 : TWell ((X,A) :: D) A).
  { pose proof (TWell_weaken nil [(X,A)] D A) as Hw. simpl in Hw. apply Hw; auto. }
  assert (HC2 : TCWell ((Y,A) :: (X,A) :: D)) by (apply TCWell_cons; auto).
  pose proof (topLike_weaken [(Y,A)] [(X,A)] D (open_typ_wrt_typ B (t_tvar_f Y))) as Hw.
  simpl in Hw. specialize (Hw H HC2).
  pose proof (topLike_subst nil Y A ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f Y)) (t_tvar_f X)) as Hs.
  simpl in Hs.
  rewrite subst_typ_rename in Hs by auto.
  apply Hs; auto.
  - apply TW_var with (A := A). apply binds_cons_iff; left; auto.
  - intros Hb. apply TL_var with (A := A); auto.
Qed.

Lemma d1b_topLike_forall_inv : forall D A B, topLike D (t_forall A B) ->
  forall X, X `notin` dom D -> topLike ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)).
Proof.
  intros D A B H X HX. inversion H; subst.
  pick fresh Y for (L `union` fv_typ B `union` {{X}}).
  eapply d1b_topLike_rename with (Y := Y); auto.
Qed.

Lemma d1b_topLike_forall_intro : forall D A B X, X `notin` dom D -> X `notin` fv_typ B ->
  topLike ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)) -> topLike D (t_forall A B).
Proof.
  intros D A B X HX HB H.
  apply TL_all with (L := dom D `union` {{X}}). intros Y HY.
  eapply d1b_topLike_rename with (Y := X); auto.
Qed.

Lemma topLike_dec_aux : forall n D A, size_typ A <= n -> TCWell D -> TWell D A -> topLike D A \/ ~ topLike D A.
Proof.
  induction n; intros D A Hs HC HW.
  - pose proof (size_typ_pos A). lia.
  - destruct A; simpl in Hs.
    + inversion HW.
    + inversion HW; subst.
      destruct (d1b_botLike_dec A) as [Hb | Hb].
      * eapply TWell_lc, TCWell_binds; eauto.
      * left. eapply TL_var; eauto.
      * right. intro HT. inversion HT; subst.
        assert (A0 = A) by (eapply binds_unique; eauto using TCWell_uniq). subst. contradiction.
    + right. intro HT. inversion HT.
    + left. constructor; auto.
    + right. intro HT. inversion HT.
    + inversion HW; subst.
      pick fresh X for (L `union` dom D `union` fv_typ A2).
      assert (HW2 : TWell ((X,A1) :: D) (open_typ_wrt_typ A2 (t_tvar_f X))) by auto.
      assert (HC2 : TCWell ((X,A1) :: D)) by (apply TCWell_cons; auto).
      destruct (IHn ((X,A1) :: D) (open_typ_wrt_typ A2 (t_tvar_f X))) as [HT | HT]; auto.
      * rewrite size_open_var. lia.
      * left. eapply d1b_topLike_forall_intro; eauto.
      * right. intro HT'. apply HT. apply d1b_topLike_forall_inv; auto.
    + inversion HW; subst.
      destruct (IHn D A2) as [HT | HT]; auto; try lia.
      * left. constructor; auto.
      * right. intro HT'. inversion HT'; subst. contradiction.
    + inversion HW; subst.
      destruct (IHn D A1) as [HT1 | HT1]; try lia; auto.
      destruct (IHn D A2) as [HT2 | HT2]; try lia; auto.
      * left. constructor; auto.
      * right. intro HT'. inversion HT'; subst. contradiction.
      * right. intro HT'. inversion HT'; subst. contradiction.
    + inversion HW; subst.
      destruct (IHn D A) as [HT | HT]; try lia; auto.
      * left. constructor; auto.
      * right. intro HT'. inversion HT'; subst. contradiction.
Qed.

Lemma topLike_dec : forall D A, TCWell D -> TWell D A -> topLike D A \/ ~ topLike D A.
Proof.
  intros. eapply topLike_dec_aux; eauto.
Qed.

Lemma topLike_forall_inv : forall D A B, topLike D (t_forall A B) ->
  forall X, X `notin` dom D -> topLike ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)).
Proof. exact d1b_topLike_forall_inv. Qed.

Lemma topLike_forall_intro : forall D A B X, X `notin` dom D -> X `notin` fv_typ B ->
  topLike ((X,A) :: D) (open_typ_wrt_typ B (t_tvar_f X)) -> topLike D (t_forall A B).
Proof. exact d1b_topLike_forall_intro. Qed.

(* ===== D2a ===== *)


Lemma d2a_binds_cons_mono : forall (X:atom) (A A':typ) (D D':tctx), 
  (forall Y B, binds Y B D -> exists B', binds Y B' D') ->
  forall Y B, binds Y B ((X,A)::D) -> exists B', binds Y B' ((X,A')::D').
Proof.
  intros X A A' D D' H Y B Hb.
  apply binds_cons_iff in Hb.
  destruct Hb as [[-> ->] | Hb].
  - exists A'. auto.
  - destruct (H _ _ Hb) as [B' HB']. exists B'. auto.
Qed.

Lemma asub_wf : forall D A B, algo_sub D A B -> TCWell D /\ TWell D A /\ TWell D B.
Proof.
  induction 1.
  - repeat split; auto.
  - repeat split; auto using TW_int.
  - repeat split; eauto using topLike_TCWell, topLike_TWell.
  - repeat split; auto using TW_bot.
  - destruct IHalgo_sub as [? [? ?]]. repeat split; auto using TW_and.
  - destruct IHalgo_sub as [? [? ?]]. repeat split; auto using TW_and.
  - destruct IHalgo_sub1 as [? [? ?]]. destruct IHalgo_sub2 as [? [? ?]].
    repeat split; auto using TW_arrow.
  - destruct IHalgo_sub as [? [? ?]].
    repeat split; auto.
    + apply TW_all with (L := L); auto.
      intros X HX. destruct (H2 X HX) as [? [? ?]].
      eapply TWell_dom_mono; eauto.
      intros. eapply d2a_binds_cons_mono with (D := D); eauto.
    + apply TW_all with (L := L); auto.
      intros X HX. destruct (H2 X HX) as [? [? ?]]. auto.
  - destruct IHalgo_sub as [? [? ?]]. repeat split; auto using TW_rcd.
  - destruct IHalgo_sub1 as [? [? ?]]. destruct IHalgo_sub2 as [? [? ?]].
    repeat split; auto.
    eapply spl_twell_rev; eauto.
Qed.

Lemma asub_weaken : forall D1 D2 D3 A B, algo_sub (D1 ++ D3) A B -> TCWell (D1 ++ D2 ++ D3) ->
  algo_sub (D1 ++ D2 ++ D3) A B.
Proof.
  intros D1 D2 D3 A B H.
  remember (D1 ++ D3) as D eqn:E.
  revert D1 D3 E.
  induction H; intros D1 D3 E HW; subst.
  - apply S_var; auto. apply TWell_weaken; auto.
  - apply S_int; auto.
  - apply S_top; auto using TWell_weaken, topLike_weaken.
  - apply S_bot; auto using TWell_weaken.
  - apply S_andl; auto using TWell_weaken.
  - apply S_andr; auto using TWell_weaken.
  - apply S_arrow; auto.
  - assert (Hb : algo_sub (D1 ++ D2 ++ D3) B1 A1) by auto.
    destruct (asub_wf _ _ _ Hb) as [_ [HB1 _]].
    apply S_all with (L := L `union` dom (D1 ++ D2 ++ D3)); auto.
    intros X HX.
    assert (HXL : X `notin` L) by auto.
    assert (HXD : X `notin` dom (D1 ++ D2 ++ D3)) by auto.
    apply (H2 X HXL ((X,B1) :: D1) D3 eq_refl).
    simpl. apply TCWell_cons; auto.
  - apply S_rcd; auto.
  - eapply S_and; eauto.
Qed.

Lemma d2a_binds_narrow : forall (D2 D1 : tctx) (X:atom) (B B' C : typ) Y,
  binds Y C (D2 ++ (X,B) :: D1) -> exists C', binds Y C' (D2 ++ (X,B') :: D1).
Proof.
  intros D2 D1 X B B' C Y H.
  apply binds_app_iff in H. destruct H as [H | H].
  - exists C. apply binds_app_l; auto.
  - apply binds_cons_iff in H. destruct H as [[-> ->] | H].
    + exists B'. apply binds_app_r. auto.
    + exists C. apply binds_app_r. auto.
Qed.

Lemma d2a_TWell_narrow : forall D2 X B D1 B' A, TWell (D2 ++ (X,B) :: D1) A ->
  TWell (D2 ++ (X,B') :: D1) A.
Proof.
  intros. eapply TWell_dom_mono; eauto.
  intros. eapply d2a_binds_narrow; eauto.
Qed.

Lemma asub_botLike : forall D A B, algo_sub D A B -> botLike B -> botLike A.
Proof.
  induction 1; intros HB; auto.
  - exfalso. eapply botLike_topLike_excl; eauto.
  - constructor.
  - apply BL_andl; auto. eapply TWell_lc; eauto.
  - apply BL_andr; auto. eapply TWell_lc; eauto.
  - inversion HB.
  - inversion HB.
  - inversion HB.
  - destruct (botLike_inv_shape _ HB) as [E | [X [Y E]]]; subst.
    + inversion H.
    + apply spl_and_inv in H. destruct H; subst.
      inversion HB; subst; auto.
Qed.

Lemma asub_narrow : forall D2 X B D1 B' S T, algo_sub (D2 ++ (X,B) :: D1) S T -> algo_sub D1 B' B ->
  algo_sub (D2 ++ (X,B') :: D1) S T.
Proof.
  intros D2 X B D1 B' S T H Hs.
  destruct (asub_wf _ _ _ Hs) as [_ [HW _]].
  pose proof (asub_botLike _ _ _ Hs) as HB.
  remember (D2 ++ (X,B) :: D1) as D eqn:E.
  revert D2 E.
  induction H; intros D2 E; subst.
  - apply S_var; [eapply TCWell_narrow; eauto | eapply d2a_TWell_narrow; eauto].
  - apply S_int; eapply TCWell_narrow; eauto.
  - apply S_top; [eapply d2a_TWell_narrow; eauto | auto | eapply topLike_narrow; eauto].
  - apply S_bot; [eapply TCWell_narrow; eauto | eapply d2a_TWell_narrow; eauto | auto].
  - apply S_andl; [eapply d2a_TWell_narrow; eauto | auto | auto].
  - apply S_andr; [eapply d2a_TWell_narrow; eauto | auto | auto].
  - apply S_arrow; auto.
  - apply S_all with (L := L); auto.
    intros X0 HX0.
    apply (H2 X0 HX0 ((X0,B1) :: D2) eq_refl).
  - apply S_rcd; auto.
  - eapply S_and; eauto.
Qed.

Lemma asub_topLike : forall D A B, algo_sub D A B -> topLike D A -> topLike D B.
Proof.
  induction 1; intros HT; auto.
  - inversion HT.
  - inversion HT; subst. auto.
  - inversion HT; subst. auto.
  - inversion HT; subst.
    destruct (asub_wf _ _ _ H0) as [_ [HW _]].
    apply TL_arrow; auto.
  - pose proof (topLike_forall_inv _ _ _ HT) as HT'.
    destruct (asub_wf _ _ _ H0) as [_ [HW _]].
    pose proof (asub_botLike _ _ _ H0) as HBL.
    apply TL_all with (L := L `union` dom D).
    intros X HX.
    assert (HXL : X `notin` L) by auto.
    assert (HXD : X `notin` dom D) by auto.
    apply (H2 X HXL).
    apply (topLike_narrow nil X A1 D B1); auto.
    apply HT'; auto.
  - inversion HT; subst. apply TL_rcd; auto.
  - apply (proj2 (topLike_spl _ _ _ D H)). split; auto.
Qed.

Lemma d2a_asub_ord_nonand : forall D A B, algo_sub D A B ->
  ord B \/ exists B1 B2, spl B B1 B2 /\ algo_sub D A B1 /\ algo_sub D A B2.
Proof.
  induction 1; try (left; constructor; fail).
  - left; auto.
  - left; auto.
  - left; auto.
  - left; auto.
  - left. apply O_arrow; auto. destruct (asub_wf _ _ _ H0) as [_ [? _]]. eapply TWell_lc; eauto.
  - left. destruct (asub_wf _ _ _ H0) as [_ [? _]].
    apply O_all with (L := L); auto. eapply TWell_lc; eauto.
  - left. apply O_rcd; auto.
  - right. exists B1, B2. auto.
Qed.

Lemma asub_ord_or_spl : forall D A B, algo_sub D A B -> ord B \/ exists B1 B2, spl B B1 B2.
Proof.
  intros D A B H. destruct (d2a_asub_ord_nonand _ _ _ H) as [H1 | [B1 [B2 [H1 _]]]].
  - left; auto.
  - right; eauto.
Qed.

Lemma asub_spl_inv : forall D A B B1 B2, algo_sub D A B -> spl B B1 B2 ->
  algo_sub D A B1 /\ algo_sub D A B2.
Proof.
  intros D A B B1 B2 H Hs.
  destruct (d2a_asub_ord_nonand _ _ _ H) as [H1 | [C1 [C2 [H1 [H2 H3]]]]].
  - exfalso. eapply ord_spl_excl; eauto.
  - destruct (spl_det _ _ _ _ _ Hs H1) as [-> ->]. auto.
Qed.

Lemma asub_and_inv : forall D A1 A2 B, algo_sub D (t_and A1 A2) B -> ord B ->
  topLike D B \/ algo_sub D A1 B \/ algo_sub D A2 B.
Proof.
  intros D A1 A2 B H Ho.
  inversion H; subst; auto.
  exfalso. eapply ord_spl_excl; eauto.
Qed.

Lemma d2a_size_ind : forall (P : typ -> Prop),
  (forall B, (forall C, size_typ C < size_typ B -> P C) -> P B) -> forall B, P B.
Proof.
  intros P H B.
  remember (size_typ B) as n eqn:E. revert B E.
  induction n as [n IH] using lt_wf_ind.
  intros B E. apply H. intros C HC. eapply IH; [| reflexivity]. lia.
Qed.

Lemma sub_top_gen : forall D A B, TWell D A -> topLike D B -> algo_sub D A B.
Proof.
  intros D A B HA.
  induction B as [B IH] using d2a_size_ind. intros HT.
  destruct (ord_or_spl B (TWell_lc _ _ (topLike_TWell _ _ HT))) as [Ho | [B1 [B2 Hs]]].
  - apply S_top; auto.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    apply (topLike_spl _ _ _ D Hs) in HT. destruct HT as [T1 T2].
    eapply S_and; eauto.
Qed.

Lemma sub_bot_gen : forall D B, TCWell D -> TWell D B -> algo_sub D t_bot B.
Proof.
  intros D B HC. 
  induction B as [B IH] using d2a_size_ind. intros HW.
  destruct (ord_or_spl B (TWell_lc _ _ HW)) as [Ho | [B1 [B2 Hs]]].
  - apply S_bot; auto using TW_bot.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    destruct (spl_twell _ _ _ D Hs HW) as [W1 W2].
    eapply S_and; eauto.
Qed.

Lemma sub_andl_gen : forall D A B C, TWell D B -> algo_sub D A C -> algo_sub D (t_and A B) C.
Proof.
  intros D A B C HB. induction C as [C IH] using d2a_size_ind. intros H.
  destruct (asub_ord_or_spl _ _ _ H) as [Ho | [C1 [C2 Hs]]].
  - apply S_andl; auto.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    destruct (asub_spl_inv _ _ _ _ _ H Hs) as [H1 H2].
    eapply S_and; eauto.
Qed.

Lemma sub_andr_gen : forall D A B C, TWell D A -> algo_sub D B C -> algo_sub D (t_and A B) C.
Proof.
  intros D A B C HA. induction C as [C IH] using d2a_size_ind. intros H.
  destruct (asub_ord_or_spl _ _ _ H) as [Ho | [C1 [C2 Hs]]].
  - apply S_andr; auto.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    destruct (asub_spl_inv _ _ _ _ _ H Hs) as [H1 H2].
    eapply S_and; eauto.
Qed.

Lemma botLike_sub : forall D A C, botLike A -> TCWell D -> TWell D A -> TWell D C -> algo_sub D A C.
Proof.
  intros D A C HB. induction HB; intros HC HA HC'.
  - apply sub_bot_gen; auto.
  - inversion HA; subst. apply sub_andl_gen; auto.
  - inversion HA; subst. apply sub_andr_gen; auto.
Qed.

Lemma sub_arrow_gen : forall D A1 B1 A2 B2, algo_sub D A2 A1 -> algo_sub D B1 B2 ->
  algo_sub D (t_arrow A1 B1) (t_arrow A2 B2).
Proof.
  intros D A1 B1 A2 B2 H1.
  destruct (asub_wf _ _ _ H1) as [_ [HA2 _]].
  revert B1. induction B2 as [B2 IH] using d2a_size_ind. intros B1 H.
  destruct (asub_ord_or_spl _ _ _ H) as [Ho | [C1 [C2 Hs]]].
  - apply S_arrow; auto.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    destruct (asub_spl_inv _ _ _ _ _ H Hs) as [H3 H4].
    eapply S_and.
    + apply Sp_arrow; [eapply TWell_lc; eauto | exact Hs].
    + exact (IH C1 S1 _ H3).
    + exact (IH C2 S2 _ H4).
Qed.

Lemma sub_rcd_gen : forall D l A B, algo_sub D A B -> algo_sub D (t_rcd l A) (t_rcd l B).
Proof.
  intros D l A B. revert A.
  induction B as [B IH] using d2a_size_ind. intros A H.
  destruct (asub_ord_or_spl _ _ _ H) as [Ho | [C1 [C2 Hs]]].
  - apply S_rcd; auto.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    destruct (asub_spl_inv _ _ _ _ _ H Hs) as [H3 H4].
    eapply S_and.
    + apply Sp_rcd. exact Hs.
    + exact (IH C1 S1 _ H3).
    + exact (IH C2 S2 _ H4).
Qed.

Lemma sub_all_gen : forall L D A1 A2 B1 B2, algo_sub D B1 A1 ->
  (forall X, X `notin` L -> algo_sub ((X,B1) :: D) (open_typ_wrt_typ A2 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) ->
  algo_sub D (t_forall A1 A2) (t_forall B1 B2).
Proof.
  intros L D A1 A2 B1 B2 H1.
  destruct (asub_wf _ _ _ H1) as [_ [HB1 _]].
  revert L A2. induction B2 as [B2 IH] using d2a_size_ind. intros L A2 H2.
  assert (Hlc : lc_typ (t_forall B1 B2)).
  { apply lc_t_forall; [eapply TWell_lc; eauto |].
    apply lc_typ_open_cof with (L := L). intros X HX.
    destruct (asub_wf _ _ _ (H2 X HX)) as [_ [_ ?]]. eapply TWell_lc; eauto. }
  destruct (ord_or_spl _ Hlc) as [Ho | [C1 [C2 Hs]]].
  - destruct (ord_forall_inv _ _ Ho) as [_ Hb].
    apply S_all with (L := L); auto.
  - pose proof (spl_size _ _ _ Hs) as [S1 S2].
    destruct (spl_forall_inv _ _ _ _ Hs) as [B1' [B2' [E1 [E2 [Hlc' Hsp]]]]].
    subst C1 C2. simpl in S1, S2.
    eapply S_and; [exact Hs | |].
    + apply (IH B1' ltac:(lia) L A2).
      intros X HX. destruct (asub_spl_inv _ _ _ _ _ (H2 X HX) (Hsp X)) as [? _]. auto.
    + apply (IH B2' ltac:(lia) L A2).
      intros X HX. destruct (asub_spl_inv _ _ _ _ _ (H2 X HX) (Hsp X)) as [_ ?]. auto.
Qed.

Lemma asub_refl : forall D A, TCWell D -> TWell D A -> algo_sub D A A.
Proof.
  intros D A. revert D.
  induction A as [A IH] using d2a_size_ind. intros D HC HW.
  destruct A.
  - inversion HW.
  - apply S_var; auto.
  - apply S_int; auto.
  - apply S_top; [exact HW | apply O_top | apply TL_top; exact HC].
  - apply S_bot; [exact HC | exact HW | apply O_bot].
  - destruct (TWell_forall_inv _ _ _ HW) as [HW1 HW2].
    simpl in IH.
    apply sub_all_gen with (L := dom D).
    + apply IH; auto. lia.
    + intros X HX.
      rewrite <- (size_open_var A2 X) in *.
      apply IH.
      * rewrite size_open_var. lia.
      * apply TCWell_cons; auto.
      * apply HW2; auto.
  - assert (W1 : TWell D A1) by (inversion HW; assumption).
    assert (W2 : TWell D A2) by (inversion HW; assumption).
    simpl in IH.
    apply sub_arrow_gen; [apply (IH A1 ltac:(simpl; lia) D HC W1) | apply (IH A2 ltac:(simpl; lia) D HC W2)].
  - assert (W1 : TWell D A1) by (inversion HW; assumption).
    assert (W2 : TWell D A2) by (inversion HW; assumption).
    simpl in IH.
    pose proof (TWell_lc _ _ W1). pose proof (TWell_lc _ _ W2).
    eapply S_and.
    + apply Sp_and; auto.
    + apply sub_andl_gen; [exact W2 | exact (IH A1 ltac:(simpl; lia) D HC W1)].
    + apply sub_andr_gen; [exact W1 | exact (IH A2 ltac:(simpl; lia) D HC W2)].
  - assert (W1 : TWell D A) by (inversion HW; assumption).
    simpl in IH.
    apply sub_rcd_gen. exact (IH A ltac:(simpl; lia) D HC W1).
Qed.

Lemma asub_int_inv : forall D A, algo_sub D t_int A -> ord A -> ~ topLike D A -> A = t_int.
Proof.
  intros D A H Ho Hn.
  inversion H; subst; auto.
  - exfalso; auto.
  - exfalso. eapply ord_spl_excl; eauto.
Qed.

Lemma asub_top_inv : forall D A, algo_sub D t_top A -> ord A -> topLike D A.
Proof.
  intros D A H Ho.
  inversion H; subst; auto.
  exfalso. eapply ord_spl_excl; eauto.
Qed.

Lemma asub_arrow_inv : forall D A1 A2 T, algo_sub D (t_arrow A1 A2) T -> ord T ->
  topLike D T \/ exists T1 T2, T = t_arrow T1 T2 /\ algo_sub D T1 A1 /\ algo_sub D A2 T2 /\ ord T2.
Proof.
  intros D A1 A2 T H Ho.
  inversion H; subst.
  - left; auto.
  - right. eexists _, _. repeat split; eauto.
  - exfalso. eapply ord_spl_excl; eauto.
Qed.

Lemma asub_rcd_inv : forall D l A T, algo_sub D (t_rcd l A) T -> ord T ->
  topLike D T \/ exists T1, T = t_rcd l T1 /\ algo_sub D A T1 /\ ord T1.
Proof.
  intros D l A T H Ho.
  inversion H; subst.
  - left; auto.
  - right. eexists _. repeat split; eauto.
  - exfalso. eapply ord_spl_excl; eauto.
Qed.

Lemma asub_all_inv : forall D A1 A2 T, algo_sub D (t_forall A1 A2) T -> ord T ->
  topLike D T \/ exists B1 B2 L, T = t_forall B1 B2 /\ algo_sub D B1 A1 /\
    (forall X, X `notin` L -> algo_sub ((X,B1) :: D) (open_typ_wrt_typ A2 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X)) /\
                              ord (open_typ_wrt_typ B2 (t_tvar_f X))).
Proof.
  intros D A1 A2 T H Ho.
  inversion H; subst.
  - left; auto.
  - right. eexists _, _, L. repeat split; eauto.
  - exfalso. eapply ord_spl_excl; eauto.
Qed.

(* variable-for-variable substitution (a special case of asub_subst, proved here to be usable in asub_spl_l) *)
Lemma d2a_asub_subst_var : forall D2 X B D1 S T Y,
  algo_sub (D2 ++ (X,B) :: D1) S T ->
  TWell D1 (t_tvar_f Y) -> (botLike B -> topLike D1 (t_tvar_f Y)) ->
  algo_sub (subst_ctx X (t_tvar_f Y) D2 ++ D1) (subst_typ X (t_tvar_f Y) S) (subst_typ X (t_tvar_f Y) T).
Proof.
  intros D2 X B D1 S T Y H HY HT.
  remember (D2 ++ (X,B) :: D1) as D eqn:E.
  revert D2 E.
  induction H; intros D2 E; subst.
  - pose proof (TCWell_subst _ _ _ _ _ H HY) as HC.
    pose proof (TWell_subst _ _ _ _ _ _ H0 HY) as HW.
    simpl in HW |- *. destruct (X0 == X).
    + apply asub_refl; auto.
    + apply S_var; auto.
  - apply S_int. eapply TCWell_subst; eauto.
  - apply S_top.
    + eapply TWell_subst; eauto.
    + apply ord_subst_var; auto.
    + eapply topLike_subst; eauto.
  - apply S_bot.
    + eapply TCWell_subst; eauto.
    + eapply TWell_subst; eauto.
    + apply ord_subst_var; auto.
  - simpl. apply S_andl.
    + eapply TWell_subst; eauto.
    + apply ord_subst_var; auto.
    + auto.
  - simpl. apply S_andr.
    + eapply TWell_subst; eauto.
    + apply ord_subst_var; auto.
    + auto.
  - simpl. apply S_arrow.
    + apply ord_subst_var; auto.
    + auto.
    + auto.
  - simpl. apply S_all with (L := L `union` singleton X).
    + intros X0 HX0.
      rewrite <- subst_typ_open_var; auto using lc_t_tvar_f.
      apply ord_subst_var; auto.
    + auto.
    + intros X0 HX0.
      assert (HXL : X0 `notin` L) by auto.
      assert (HXX : X0 <> X) by auto.
      pose proof (H2 X0 HXL ((X0,B1) :: D2) eq_refl) as H3.
      rewrite subst_ctx_cons in H3.
      rewrite !subst_typ_open_var in H3; auto using lc_t_tvar_f.
  - simpl. apply S_rcd.
    + apply ord_subst_var; auto.
    + auto.
  - eapply S_and.
    + apply spl_subst; eauto using lc_t_tvar_f.
    + auto.
    + auto.
Qed.

Lemma d2a_asub_rename : forall D B1 X Z S T,
  algo_sub ((X,B1) :: D) (open_typ_wrt_typ S (t_tvar_f X)) (open_typ_wrt_typ T (t_tvar_f X)) ->
  X `notin` fv_typ S -> X `notin` fv_typ T -> Z `notin` dom D -> X <> Z ->
  algo_sub ((Z,B1) :: D) (open_typ_wrt_typ S (t_tvar_f Z)) (open_typ_wrt_typ T (t_tvar_f Z)).
Proof.
  intros D B1 X Z S T H HS HT HZ HXZ.
  destruct (asub_wf _ _ _ H) as [HC _].
  destruct (TCWell_cons_inv _ _ _ HC) as [HC1 [HB1 HXD]].
  assert (HC2 : TCWell ((Z,B1) :: D)) by (apply TCWell_cons; auto).
  assert (HC3 : TCWell ((X,B1) :: (Z,B1) :: D)).
  { apply TCWell_cons; [exact HC2 | exact (TWell_weaken nil ((Z,B1)::nil) D B1 HB1) | simpl; auto]. }
  pose proof (asub_weaken ((X,B1)::nil) ((Z,B1)::nil) D _ _ H HC3) as H1.
  simpl in H1.
  assert (HY : TWell ((Z,B1) :: D) (t_tvar_f Z)).
  { apply TW_var with (A := B1). auto. }
  pose proof (d2a_asub_subst_var nil X B1 ((Z,B1)::D) _ _ Z H1 HY) as H2.
  assert (HY2 : botLike B1 -> topLike ((Z,B1) :: D) (t_tvar_f Z)).
  { intros. apply TL_var with (A := B1); auto. }
  pose proof (H2 HY2) as H3.
  simpl in H3.
  rewrite !subst_typ_rename in H3; auto.
Qed.

(* a split subtype: if [B] is split into [B1],[B2] and [B <: C] with [C] ordinary, then one half is a subtype of [C] *)
Lemma asub_spl_l : forall D B C B1 B2, algo_sub D B C -> ord C -> spl B B1 B2 ->
  topLike D C \/ algo_sub D B1 C \/ algo_sub D B2 C.
Proof.
  intros D B C B1 B2 H Ho Hs. revert D C H Ho.
  induction Hs; intros D C Hsub Ho.
  - (* arrow *)
    destruct (asub_arrow_inv _ _ _ _ Hsub Ho) as [HT | [T1 [T2 [-> [H1 [H2 H3]]]]]].
    + left; auto.
    + destruct (IHHs _ _ H2 H3) as [HT | [H4 | H4]].
      * left. destruct (asub_wf _ _ _ H1) as [_ [W _]].
        apply TL_arrow; auto.
      * right; left. apply sub_arrow_gen; auto.
      * right; right. apply sub_arrow_gen; auto.
  - (* forall *)
    destruct (asub_all_inv _ _ _ _ Hsub Ho) as [HT | [B1' [B2' [L' [-> [Hd Hb]]]]]].
    + left; auto.
    + pick fresh X0 for (L `union` L' `union` dom D `union` fv_typ B `union` fv_typ C1 `union` fv_typ C2 `union` fv_typ B2').
      destruct (Hb X0 ltac:(auto)) as [H3 H4].
      destruct (H1 X0 ltac:(auto) _ _ H3 H4) as [HT | [H6 | H6]].
      * left. apply topLike_forall_intro with (X := X0); auto.
      * right; left.
        apply S_all with (L := L' `union` singleton X0 `union` dom D); auto.
        { intros X HX. apply Hb. auto. }
        { intros X HX.
          apply d2a_asub_rename with (X := X0); auto. }
      * right; right.
        apply S_all with (L := L' `union` singleton X0 `union` dom D); auto.
        { intros X HX. apply Hb. auto. }
        { intros X HX.
          apply d2a_asub_rename with (X := X0); auto. }
  - (* record *)
    destruct (asub_rcd_inv _ _ _ _ Hsub Ho) as [HT | [T1 [-> [H1 H2]]]].
    + left; auto.
    + destruct (IHHs _ _ H1 H2) as [HT | [H4 | H4]].
      * left. apply TL_rcd; auto.
      * right; left. apply sub_rcd_gen; auto.
      * right; right. apply sub_rcd_gen; auto.
  - (* and *)
    exact (asub_and_inv _ _ _ _ Hsub Ho).
Qed.

(* ===== D2b ===== *)


Lemma d2b_trans_aux : forall n B, size_typ B < n -> forall D A C,
  algo_sub D A B -> algo_sub D B C -> algo_sub D A C.
Proof.
  induction n as [|n IHn]; [intros; lia|].
  intros B Hs.
  assert (Hord : forall C, ord C -> forall m A, size_typ A < m -> forall D,
    algo_sub D A B -> algo_sub D B C -> algo_sub D A C).
  { intros C HC m.
    induction m as [|m IHm]; [intros; lia|].
    intros A Hm D HAB HBC.
    destruct (asub_wf _ _ _ HAB) as [HT [HWA HWB]].
    destruct (asub_wf _ _ _ HBC) as [_ [_ HWC]].
    inversion HAB as [D0 X H1 H2 | D0 H1 | D0 A0 B0 H1 H2 H3 | D0 A0 H1 H2 H3
      | D0 A0 B0 C0 H1 H2 H3 | D0 A0 B0 C0 H1 H2 H3 | D0 A1 B1 A2 B2 H1 H2 H3
      | L D0 A1 A2 B1 B2 H1 H2 H3 | D0 l A0 B0 H1 H2 | D0 A0 B0 B1 B2 H1 H2 H3]; subst.
    - exact HBC.
    - exact HBC.
    - apply sub_top_gen; auto.
      eapply asub_topLike; eauto.
    - apply sub_bot_gen; auto.
    - (* andl *)
      apply sub_andl_gen; auto.
      eapply IHm; eauto. simpl in Hm. lia.
    - apply sub_andr_gen; auto.
      eapply IHm; eauto. simpl in Hm. lia.
    - (* arrow *)
      destruct (asub_arrow_inv _ _ _ _ HBC HC) as [Ht | [T1 [T2 [-> [HT1 [HT2 Hord2]]]]]].
      + apply sub_top_gen; auto.
      + simpl in Hs.
        apply S_arrow; auto.
        * eapply (IHn A2); [lia | auto | auto].
        * eapply (IHn B2); [lia | auto | auto].
    - (* all *)
      destruct (asub_all_inv _ _ _ _ HBC HC) as [Ht | [C1 [C2 [L2 [-> [HC1 HC2]]]]]].
      + apply sub_top_gen; auto.
      + simpl in Hs.
        apply S_all with (L := L `union` L2 `union` dom D `union` fv_typ A2 `union` fv_typ B2 `union` fv_typ C2).
        * intros X HX. apply HC2. auto.
        * eapply (IHn B1); [lia | auto | auto].
        * intros X HX.
          assert (HN : algo_sub ((X,C1) :: D) (open_typ_wrt_typ A2 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))).
          { apply (asub_narrow nil X B1 D C1) with (T := open_typ_wrt_typ B2 (t_tvar_f X)) ; auto.
            simpl. apply H3. auto. }
          destruct (HC2 X) as [HC2a HC2b]; [auto|].
          assert (Hsz : size_typ (open_typ_wrt_typ B2 (t_tvar_f X)) < n).
          { rewrite size_open_var. lia. }
          eapply (IHn _ Hsz); eauto.
    - (* rcd *)
      destruct (asub_rcd_inv _ _ _ _ HBC HC) as [Ht | [T1 [-> [HT1 Hord2]]]].
      + apply sub_top_gen; auto.
      + simpl in Hs.
        apply S_rcd; auto.
        eapply (IHn B0); [lia | auto | auto].
    - (* and *)
      destruct (asub_spl_l _ _ _ _ _ HBC HC H1) as [Ht | [Hl | Hr]].
      + apply sub_top_gen; auto.
      + destruct (spl_size _ _ _ H1) as [S1 S2].
        eapply (IHn B1); [lia | auto | auto].
      + destruct (spl_size _ _ _ H1) as [S1 S2].
        eapply (IHn B2); [lia | auto | auto]. }
  assert (Hall : forall m C, size_typ C < m -> forall D A,
    algo_sub D A B -> algo_sub D B C -> algo_sub D A C).
  { induction m as [|m IHm]; [intros; lia|].
    intros C Hm D A HAB HBC.
    destruct (asub_wf _ _ _ HBC) as [_ [_ HWC]].
    destruct (ord_or_spl C (TWell_lc _ _ HWC)) as [HC | [C1 [C2 Hsp]]].
    - eapply Hord; eauto.
    - destruct (asub_spl_inv _ _ _ _ _ HBC Hsp) as [H1 H2].
      destruct (spl_size _ _ _ Hsp) as [S1 S2].
      eapply S_and; eauto.
      + eapply IHm; eauto. lia.
      + eapply IHm; eauto. lia. }
  intros D A C. eapply Hall; eauto.
Qed.

Lemma asub_trans : forall D A B C, algo_sub D A B -> algo_sub D B C -> algo_sub D A C.
Proof.
  intros. eapply d2b_trans_aux; eauto.
Qed.

(* ===== D2c ===== *)

Lemma d2c_main : forall D S T, algo_sub D S T -> forall D2 X B D1 C, D = D2 ++ (X,B) :: D1 ->
  TWell D1 C -> (botLike B -> topLike D1 C) ->
  algo_sub (subst_ctx X C D2 ++ D1) (subst_typ X C S) (subst_typ X C T).
Proof.
  intros D S T H.
  induction H; intros D2' X0 B0 D1 C0 Heq HC Hbot; subst.
  - (* S_var *)
    assert (HT : TCWell (subst_ctx X0 C0 D2' ++ D1)) by (eapply TCWell_subst; eauto).
    simpl. destruct (X == X0).
    + subst. apply asub_refl; auto.
      pose proof (TWell_weaken nil (subst_ctx X0 C0 D2') D1 C0) as W.
      simpl in W. apply W. exact HC.
    + apply S_var; auto.
      pose proof (TWell_subst _ _ _ _ _ _ H0 HC) as W. simpl in W.
      destruct (X == X0); [congruence|]. exact W.
  - apply S_int. eapply TCWell_subst; eauto.
  - apply sub_top_gen.
    + eapply TWell_subst; eauto.
    + eapply topLike_subst; eauto.
  - apply sub_bot_gen.
    + eapply TCWell_subst; eauto.
    + eapply TWell_subst; eauto.
  - apply sub_andl_gen.
    + eapply TWell_subst; eauto.
    + eapply IHalgo_sub; eauto.
  - apply sub_andr_gen.
    + eapply TWell_subst; eauto.
    + eapply IHalgo_sub; eauto.
  - simpl. apply sub_arrow_gen; [eapply IHalgo_sub1 | eapply IHalgo_sub2]; eauto.
  - simpl. apply sub_all_gen with (L := L `union` {{X0}} `union` fv_typ C0).
    + eapply IHalgo_sub; eauto.
    + intros Y HY.
      assert (HYL : Y `notin` L) by auto.
      assert (HYX : Y <> X0) by auto.
      assert (Hlc : lc_typ C0) by (eapply TWell_lc; eauto).
      pose proof (H2 Y HYL ((Y,B1)::D2') X0 B0 D1 C0 eq_refl HC Hbot) as R.
      rewrite subst_ctx_cons in R. simpl in R.
      rewrite !subst_typ_open_var in R; auto.
  - simpl. apply sub_rcd_gen. eapply IHalgo_sub; eauto.
  - eapply S_and.
    + apply spl_subst; eauto. eapply TWell_lc; eauto.
    + eapply IHalgo_sub1; eauto.
    + eapply IHalgo_sub2; eauto.
Qed.

Lemma asub_subst : forall D2 X B D1 S T C, algo_sub (D2 ++ (X,B) :: D1) S T ->
  TWell D1 C -> (botLike B -> topLike D1 C) ->
  algo_sub (subst_ctx X C D2 ++ D1) (subst_typ X C S) (subst_typ X C T).
Proof.
  intros. eapply d2c_main; eauto.
Qed.

(* ===== D3a ===== *)

Lemma d3a_binds_narrow : forall (D2 : tctx) X (B : typ) (D1 : tctx) B' Y (C : typ),
  binds Y C (D2 ++ (X,B) :: D1) -> exists C', binds Y C' (D2 ++ (X,B') :: D1).
Proof.
  intros. apply binds_app_iff in H. destruct H as [H | H].
  - exists C. apply binds_app_iff. auto.
  - apply binds_cons_iff in H. destruct H as [[-> ->] | H].
    + exists B'. apply binds_app_iff. right. simpl. auto.
    + exists C. apply binds_app_iff. right. simpl. auto.
Qed.

Lemma d3a_twell_narrow : forall D2 X B D1 B' A,
  TWell (D2 ++ (X,B) :: D1) A -> TWell (D2 ++ (X,B') :: D1) A.
Proof.
  intros. eapply TWell_dom_mono; eauto. intros. eapply d3a_binds_narrow; eauto.
Qed.

Lemma d3a_twell_dom_cons : forall D X A1 A2 A B,
  TWell ((X, A1 & A2) :: D) A -> TWell ((X, B) :: D) A.
Proof.
  intros. eapply TWell_dom_mono; eauto. intros Y C Hb.
  apply binds_cons_iff in Hb. destruct Hb as [[-> ->] | Hb].
  - exists B. auto.
  - exists C. auto.
Qed.

Lemma disj_wf : forall D A B, disjoint D A B -> TCWell D /\ TWell D A /\ TWell D B.
Proof.
  induction 1.
  - auto.
  - repeat split; eauto using topLike_TCWell, topLike_TWell.
  - repeat split; eauto using topLike_TCWell, topLike_TWell.
  - destruct IHdisjoint as [? _]. auto.
  - destruct IHdisjoint as (? & ? & ?). repeat split; auto using TW_rcd.
  - pick fresh Y for (L `union` dom D `union` fv_typ B1 `union` fv_typ B2).
    destruct (H2 Y ltac:(auto)) as (Hc & Hw1 & Hw2).
    apply TCWell_cons_inv in Hc as (Hc & _ & _).
    repeat split; auto.
    + eapply TW_all with (L := L `union` dom D); auto. intros Z HZ.
      eapply d3a_twell_dom_cons.
      destruct (H2 Z ltac:(auto)) as (_ & Hz & _). eauto.
    + eapply TW_all with (L := L `union` dom D); auto. intros Z HZ.
      eapply d3a_twell_dom_cons.
      destruct (H2 Z ltac:(auto)) as (_ & _ & Hz). eauto.
  - destruct (asub_wf _ _ _ H0) as (? & ? & ?).
    repeat split; auto. eapply TW_var; eauto.
  - destruct (asub_wf _ _ _ H0) as (? & ? & ?).
    repeat split; auto. eapply TW_var; eauto.
  - destruct IHdisjoint1 as (? & ? & ?). destruct IHdisjoint2 as (? & ? & ?).
    repeat split; auto. eapply spl_twell_rev; eauto.
  - destruct IHdisjoint1 as (? & ? & ?). destruct IHdisjoint2 as (? & ? & ?).
    repeat split; auto. eapply spl_twell_rev; eauto.
Qed.

Lemma d3a_weaken : forall D A B, disjoint D A B -> forall D1 D2 D3, D = D1 ++ D3 ->
  TCWell (D1 ++ D2 ++ D3) -> disjoint (D1 ++ D2 ++ D3) A B.
Proof.
  induction 1; intros D1 D2 D3 -> Hc.
  - apply D_ax; auto using TWell_weaken.
  - apply D_topl; auto using TWell_weaken, topLike_weaken.
  - apply D_topr; auto using TWell_weaken, topLike_weaken.
  - apply D_arrow; auto using TWell_weaken.
  - apply D_rcdEq; auto.
  - eapply D_all with (L := L `union` dom (D1 ++ D2 ++ D3)); auto using TWell_weaken.
    intros X HX.
    assert (Hw : TWell (D1 ++ D2 ++ D3) (t_and A1 A2)) by auto using TWell_weaken, TW_and.
    pose proof (H2 X ltac:(auto) ((X, A1 & A2) :: D1) D2 D3 eq_refl) as H3.
    simpl in H3. apply H3. apply TCWell_cons; auto.
  - eapply D_varl; [apply binds_weaken; eauto | apply asub_weaken; auto].
  - eapply D_varr; [apply binds_weaken; eauto | apply asub_weaken; auto].
  - eapply D_andl; eauto.
  - eapply D_andr; eauto.
Qed.

Lemma disj_weaken : forall D1 D2 D3 A B, disjoint (D1 ++ D3) A B -> TCWell (D1 ++ D2 ++ D3) ->
  disjoint (D1 ++ D2 ++ D3) A B.
Proof.
  intros. eapply d3a_weaken; eauto.
Qed.

Lemma d3a_narrow_bound : forall D2 X C D1 C' T,
  algo_sub (D2 ++ (X,C) :: D1) C T -> algo_sub D1 C' C ->
  algo_sub (D2 ++ (X,C') :: D1) C' T.
Proof.
  intros D2 X C D1 C' T H1 H2.
  pose proof (asub_narrow _ _ _ _ _ _ _ H1 H2) as H3.
  destruct (asub_wf _ _ _ H3) as (Hc & _).
  assert (H4 : algo_sub (nil ++ (D2 ++ [(X,C')]) ++ D1) C' C).
  { apply asub_weaken; simpl; auto.
    replace ((D2 ++ [(X, C')]) ++ D1) with (D2 ++ (X,C') :: D1) by (rewrite <- app_assoc; auto). auto. }
  simpl in H4. rewrite <- app_assoc in H4. simpl in H4.
  eapply asub_trans; eauto.
Qed.

Lemma d3a_narrow : forall D A B, disjoint D A B -> forall D2 X C D1 C', D = D2 ++ (X,C) :: D1 ->
  algo_sub D1 C' C -> disjoint (D2 ++ (X,C') :: D1) A B.
Proof.
  induction 1; intros D2 X0 C D1 C' -> Hs.
  - destruct (asub_wf _ _ _ Hs) as (? & ? & ?).
    apply D_ax; eauto using d3a_twell_narrow.
    eapply TCWell_narrow; eauto.
  - apply D_topl; eauto using d3a_twell_narrow.
    destruct (asub_wf _ _ _ Hs) as (? & ? & ?).
    eapply topLike_narrow; eauto.
    intros. eapply asub_botLike; eauto.
  - apply D_topr; eauto using d3a_twell_narrow.
    destruct (asub_wf _ _ _ Hs) as (? & ? & ?).
    eapply topLike_narrow; eauto.
    intros. eapply asub_botLike; eauto.
  - apply D_arrow; eauto using d3a_twell_narrow.
  - apply D_rcdEq; eauto.
  - eapply D_all with (L := L); eauto using d3a_twell_narrow.
    intros X HX.
    pose proof (H2 X HX ((X, A1 & A2) :: D2) X0 C D1 C' eq_refl Hs) as H3.
    simpl in H3. auto.
  - apply binds_app_iff in H. destruct H as [H | H].
    + eapply D_varl; [apply binds_app_2; eauto|].
      eapply asub_narrow; eauto.
    + apply binds_cons_iff in H. destruct H as [[-> ->] | H].
      * eapply D_varl; [apply binds_app_3; apply binds_cons_iff; left; auto|].
        eapply d3a_narrow_bound; eauto.
      * eapply D_varl; [apply binds_app_3; apply binds_cons_iff; right; eauto|].
        eapply asub_narrow; eauto.
  - apply binds_app_iff in H. destruct H as [H | H].
    + eapply D_varr; [apply binds_app_2; eauto|].
      eapply asub_narrow; eauto.
    + apply binds_cons_iff in H. destruct H as [[-> ->] | H].
      * eapply D_varr; [apply binds_app_3; apply binds_cons_iff; left; auto|].
        eapply d3a_narrow_bound; eauto.
      * eapply D_varr; [apply binds_app_3; apply binds_cons_iff; right; eauto|].
        eapply asub_narrow; eauto.
  - eapply D_andl; eauto.
  - eapply D_andr; eauto.
Qed.

Lemma disj_narrow : forall D2 X B D1 B' S T, disjoint (D2 ++ (X,B) :: D1) S T -> algo_sub D1 B' B ->
  disjoint (D2 ++ (X,B') :: D1) S T.
Proof.
  intros. eapply d3a_narrow; eauto.
Qed.

Ltac d3a_lc_inv :=
  repeat match goal with
  | H : lc_typ (t_arrow _ _) |- _ => inversion H; subst; clear H
  | H : lc_typ (t_rcd _ _) |- _ => inversion H; subst; clear H
  end.

Lemma d3a_ax_spl_r : forall A B B1 B2, disjoint_axiom A B -> spl B B1 B2 ->
  disjoint_axiom A B1 /\ disjoint_axiom A B2.
Proof.
  intros A B B1 B2 H Hs.
  pose proof (spl_lc _ _ _ Hs) as (Hl & Hl1 & Hl2).
  inversion H; subst; inversion Hs; subst; d3a_lc_inv;
    split; constructor; auto.
Qed.

Lemma d3a_ax_spl_l : forall A A1 A2 B, disjoint_axiom A B -> spl A A1 A2 ->
  disjoint_axiom A1 B /\ disjoint_axiom A2 B.
Proof.
  intros A A1 A2 B H Hs.
  pose proof (spl_lc _ _ _ Hs) as (Hl & Hl1 & Hl2).
  inversion H; subst; inversion Hs; subst; d3a_lc_inv;
    split; constructor; auto.
Qed.

Lemma disj_spl_r : forall D A B B1 B2, disjoint D A B -> spl B B1 B2 ->
  disjoint D A B1 /\ disjoint D A B2.
Proof.
  intros D A B B1 B2 H. revert B1 B2.
  induction H; intros B1' B2' Hs.
  - destruct (d3a_ax_spl_r _ _ _ _ H2 Hs) as [? ?].
    destruct (spl_twell _ _ _ _ Hs H1) as [? ?].
    split; apply D_ax; auto.
  - destruct (spl_twell _ _ _ _ Hs H) as [? ?].
    split; apply D_topl; auto.
  - destruct (topLike_spl _ _ _ D Hs) as [Ht _]. destruct (Ht H0).
    destruct (spl_twell _ _ _ _ Hs (topLike_TWell _ _ H0)).
    split; apply D_topr; auto.
  - inversion Hs; subst.
    destruct (IHdisjoint _ _ ltac:(eassumption)) as [? ?].
    destruct (spl_twell _ _ _ _ Hs H0).
    split; apply D_arrow; auto.
  - inversion Hs; subst.
    destruct (IHdisjoint _ _ ltac:(eassumption)) as [? ?].
    split; apply D_rcdEq; auto.
  - destruct (spl_forall_inv _ _ _ _ Hs) as (C1 & C2 & -> & -> & Hlc & Hsp).
    pose proof (disj_wf _ _ _ (D_all L D A1 B1 A2 B2 H H0 H1)) as (_ & _ & Hw).
    destruct (spl_twell _ _ _ _ Hs Hw) as [? ?].
    split.
    + eapply D_all with (L := L); auto. intros X HX.
      destruct (H2 X HX _ _ (Hsp X)) as [? ?]. auto.
    + eapply D_all with (L := L); auto. intros X HX.
      destruct (H2 X HX _ _ (Hsp X)) as [? ?]. auto.
  - destruct (asub_spl_inv _ _ _ _ _ H0 Hs). split; eapply D_varl; eauto.
  - inversion Hs.
  - destruct (IHdisjoint1 _ _ Hs) as [? ?]. destruct (IHdisjoint2 _ _ Hs) as [? ?].
    split; eapply D_andl; eauto.
  - destruct (spl_det _ _ _ _ _ H Hs) as [-> ->]. auto.
Qed.

Lemma disj_spl_l : forall D A B A1 A2, disjoint D A B -> spl A A1 A2 ->
  disjoint D A1 B /\ disjoint D A2 B.
Proof.
  intros D A B A1 A2 H. revert A1 A2.
  induction H; intros A1' A2' Hs.
  - destruct (d3a_ax_spl_l _ _ _ _ H2 Hs) as [? ?].
    destruct (spl_twell _ _ _ _ Hs H0) as [? ?].
    split; apply D_ax; auto.
  - destruct (topLike_spl _ _ _ D Hs) as [Ht _]. destruct (Ht H0).
    destruct (spl_twell _ _ _ _ Hs (topLike_TWell _ _ H0)).
    split; apply D_topl; auto.
  - destruct (spl_twell _ _ _ _ Hs H) as [? ?].
    split; apply D_topr; auto.
  - inversion Hs; subst.
    destruct (IHdisjoint _ _ ltac:(eassumption)) as [? ?].
    destruct (spl_twell _ _ _ _ Hs H).
    split; apply D_arrow; auto.
  - inversion Hs; subst.
    destruct (IHdisjoint _ _ ltac:(eassumption)) as [? ?].
    split; apply D_rcdEq; auto.
  - destruct (spl_forall_inv _ _ _ _ Hs) as (C1 & C2 & -> & -> & Hlc & Hsp).
    pose proof (disj_wf _ _ _ (D_all L D A1 B1 A2 B2 H H0 H1)) as (_ & Hw & _).
    destruct (spl_twell _ _ _ _ Hs Hw) as [? ?].
    split.
    + eapply D_all with (L := L); auto. intros X HX.
      destruct (H2 X HX _ _ (Hsp X)) as [? ?]. auto.
    + eapply D_all with (L := L); auto. intros X HX.
      destruct (H2 X HX _ _ (Hsp X)) as [? ?]. auto.
  - inversion Hs.
  - destruct (asub_spl_inv _ _ _ _ _ H0 Hs). split; eapply D_varr; eauto.
  - destruct (spl_det _ _ _ _ _ H Hs) as [-> ->]. auto.
  - destruct (IHdisjoint1 _ _ Hs) as [? ?]. destruct (IHdisjoint2 _ _ Hs) as [? ?].
    split; eapply D_andr; eauto.
Qed.

Lemma disj_and_r : forall D A B1 B2, disjoint D A B1 -> disjoint D A B2 -> disjoint D A (t_and B1 B2).
Proof.
  intros. destruct (disj_wf _ _ _ H) as (_ & _ & W1). destruct (disj_wf _ _ _ H0) as (_ & _ & W2).
  eapply D_andr with (B1 := B1) (B2 := B2); auto. apply Sp_and; eauto using TWell_lc.
Qed.

Lemma disj_and_l : forall D A1 A2 B, disjoint D A1 B -> disjoint D A2 B -> disjoint D (t_and A1 A2) B.
Proof.
  intros. destruct (disj_wf _ _ _ H) as (_ & W1 & _). destruct (disj_wf _ _ _ H0) as (_ & W2 & _).
  eapply D_andl with (A1 := A1) (A2 := A2); auto. apply Sp_and; eauto using TWell_lc.
Qed.

Lemma disj_botLike : forall D A B, disjoint D A B -> botLike B -> topLike D A.
Proof.
  induction 1; intros Hb.
  - exfalso. destruct (botLike_inv_shape _ Hb) as [-> | (? & ? & ->)]; inversion H2.
  - auto.
  - exfalso. eapply botLike_topLike_excl; eauto.
  - inversion Hb.
  - inversion Hb.
  - inversion Hb.
  - pose proof (asub_botLike _ _ _ H0 Hb).
    destruct (asub_wf _ _ _ H0) as (? & ? & ?).
    eapply TL_var; eauto.
  - inversion Hb.
  - apply (proj2 (topLike_spl _ _ _ D H)). split; auto.
  - inversion H; subst; inversion Hb; subst; eauto.
Qed.

Lemma disj_weaken_one : forall D A B X C, disjoint D A B -> TWell D C -> X `notin` dom D ->
  disjoint ((X,C) :: D) A B.
Proof.
  intros.
  destruct (disj_wf _ _ _ H) as (? & _).
  assert (Hc : TCWell ((X,C) :: D)) by (apply TCWell_cons; auto).
  exact (disj_weaken nil [(X,C)] D A B H Hc).
Qed.


(* ===== D3b ===== *)

(* ---------- symmetry ---------- *)

Lemma d3b_ax_sym : forall A B, disjoint_axiom A B -> disjoint_axiom B A.
Proof.
  intros A B H. inversion H; subst; constructor; auto.
Qed.

Lemma disj_sym : forall D A B, disjoint D A B -> disjoint D B A.
Proof.
  intros D A B H. induction H.
  - apply D_ax; auto. apply d3b_ax_sym; auto.
  - apply D_topr; auto.
  - apply D_topl; auto.
  - apply D_arrow; auto.
  - apply D_rcdEq; auto.
  - apply D_all with (L := L \u dom D); auto.
    intros X HX.
    assert (HX1 : X `notin` L) by auto.
    assert (HX2 : X `notin` dom D) by auto.
    pose proof (H1 X HX1) as H1'.
    pose proof (disj_wf _ _ _ H1') as Hwf.
    destruct Hwf as [Hc _].
    destruct (TCWell_cons_inv _ _ _ Hc) as [Hc' _].
    pose proof (TWell_lc _ _ H) as Hl1.
    pose proof (TWell_lc _ _ H0) as Hl2.
    assert (Hs : algo_sub D (t_and A2 A1) (t_and A1 A2)).
    { apply S_and with (B1 := A1) (B2 := A2); [apply Sp_and; auto | | ].
      - apply sub_andr_gen; [auto | apply asub_refl; auto].
      - apply sub_andl_gen; [auto | apply asub_refl; auto]. }
    pose proof (IH := H2 X HX1).
    apply (disj_narrow nil X (t_and A1 A2) D (t_and A2 A1) _ _ IH Hs).
  - apply D_varr with (A := A); auto.
  - apply D_varl with (A := A); auto.
  - apply D_andr with (B1 := A1) (B2 := A2); auto.
  - apply D_andl with (A1 := B1) (A2 := B2); auto.
Qed.

(* ---------- axiom pairs are stable under supertypes of the right component ---------- *)

Lemma d3b_ax_sub : forall D A B B', disjoint_axiom A B -> algo_sub D B B' -> ord B' ->
  ~ topLike D B' -> disjoint_axiom A B'.
Proof.
  intros D A B B' Hax Hs Ho Hn.
  assert (Hlc : lc_typ B') by (apply ord_lc; auto).
  destruct B as [? | ? | | | | Q1 Q2 | Q1 Q2 | Q1 Q2 | ? Q1]; try solve [inversion Hax].
  - assert (B' = t_int) by (eapply asub_int_inv; eauto). subst. exact Hax.
  - destruct (asub_all_inv _ _ _ _ Hs Ho) as [T | [R1 [R2 [L [-> [_ _]]]]]];
      [contradiction |].
    inversion Hax; subst; inversion Hlc; subst; constructor; auto.
  - destruct (asub_arrow_inv _ _ _ _ Hs Ho) as [T | [T1 [T2 [-> [_ [_ _]]]]]];
      [contradiction |].
    inversion Hax; subst; inversion Hlc; subst; constructor; auto.
  - destruct (asub_rcd_inv _ _ _ _ Hs Ho) as [T | [T1 [-> [_ _]]]];
      [contradiction |].
    inversion Hax; subst; inversion Hlc; subst; constructor; auto.
Qed.

Lemma d3b_main : forall n D A B, size_typ A + size_typ B <= n -> disjoint D A B ->
  forall B', ord B' -> algo_sub D B B' -> disjoint D A B'.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros D A B Hn H B' Ho Hs.
  pose proof (disj_wf _ _ _ H) as Hwf. destruct Hwf as [HC [HWA HWB]].
  pose proof (asub_wf _ _ _ Hs) as Hw'. destruct Hw' as [_ [_ HWB']].
  destruct (topLike_dec D B' HC HWB') as [Htl | Hntl].
  { apply D_topr; auto. }
  pose proof (size_typ_pos A) as PA. pose proof (size_typ_pos B) as PB.
  destruct H as [D A B Hc HA HB Hax | D A B HB HT | D A B HA HT
    | D E1 E2 F1 F2 HW1 HW2 Hd | D l A B Hd | L D A1 B1 A2 B2 HA1 HA2 Hd
    | D X B A Hb Hsb | D B X A Hb Hsb | D A B G1 G2 Hsp H1 H2 | D A B C1 C2 Hsp H1 H2].
  - apply D_ax; auto. eapply d3b_ax_sub; eauto.
  - apply D_topl; auto.
  - exfalso. apply Hntl. eapply asub_topLike; eauto.
  - destruct (asub_arrow_inv _ _ _ _ Hs Ho) as [T | [T1 [T2 [-> [s1 [s2 o2]]]]]];
      [contradiction |].
    apply D_arrow; auto.
    eapply IH; [ | apply le_n | exact Hd | exact o2 | exact s2]; [simpl in Hn; lia].
  - destruct (asub_rcd_inv _ _ _ _ Hs Ho) as [T | [T1 [-> [s1 o1]]]];
      [contradiction |].
    apply D_rcdEq.
    eapply IH; [ | apply le_n | exact Hd | exact o1 | exact s1]; [simpl in Hn; lia].
  - destruct (asub_all_inv _ _ _ _ Hs Ho) as [T | [T1 [T2 [L0 [-> [sT1 Hb]]]]]];
      [contradiction |].
    pose proof (asub_wf _ _ _ sT1) as [_ [HWT1 _]].
    apply (D_all (L \u L0 \u dom D)); [exact HA1 | exact HWT1 | ].
    intros X HX.
    assert (HX1 : X `notin` L) by auto.
    assert (HX2 : X `notin` L0) by auto.
    assert (Hnar : algo_sub D (t_and A1 T1) (t_and A1 A2)).
    { apply S_and with (B1 := A1) (B2 := A2); [apply Sp_and; eauto using TWell_lc | | ].
      - apply sub_andl_gen; [auto | apply asub_refl; auto].
      - apply sub_andr_gen; [auto | auto]. }
    assert (Hnar2 : algo_sub D (t_and A1 T1) T1).
    { apply sub_andr_gen; [auto | apply asub_refl; auto]. }
    pose proof (disj_narrow nil X (t_and A1 A2) D (t_and A1 T1) _ _ (Hd X HX1) Hnar) as Hd'.
    destruct (Hb X HX2) as [Hb1 Hb2].
    pose proof (asub_narrow nil X T1 D (t_and A1 T1) _ _ Hb1 Hnar2) as Hb1'.
    eapply IH; [ | apply le_n | exact Hd' | exact Hb2 | exact Hb1'].
    rewrite !size_open_var. simpl in Hn. lia.
  - apply D_varl with (A := A); auto. eapply asub_trans; eauto.
  - inversion Hs; subst.
    + apply D_varr with (A := A); auto.
    + exfalso. apply Hntl. auto.
    + exfalso. eapply ord_spl_excl; eauto.
  - apply D_andl with (A1 := G1) (A2 := G2); auto.
    + eapply IH; [ | apply le_n | exact H1 | exact Ho | exact Hs];
        [pose proof (spl_size _ _ _ Hsp); simpl in Hn; lia].
    + eapply IH; [ | apply le_n | exact H2 | exact Ho | exact Hs];
        [pose proof (spl_size _ _ _ Hsp); simpl in Hn; lia].
  - destruct (asub_spl_l _ _ _ _ _ Hs Ho Hsp) as [T | [s | s]].
    + contradiction.
    + eapply IH; [ | apply le_n | exact H1 | exact Ho | exact s];
        [pose proof (spl_size _ _ _ Hsp); simpl in Hn; lia].
    + eapply IH; [ | apply le_n | exact H2 | exact Ho | exact s];
        [pose proof (spl_size _ _ _ Hsp); simpl in Hn; lia].
Qed.

Lemma d3b_lift : forall D A B,
  (forall B', ord B' -> algo_sub D B B' -> disjoint D A B') ->
  forall n B', size_typ B' <= n -> algo_sub D B B' -> disjoint D A B'.
Proof.
  intros D A B Hord n. induction n as [n IH] using lt_wf_ind.
  intros B' Hn Hs.
  pose proof (asub_wf _ _ _ Hs) as [_ [_ HW]].
  destruct (ord_or_spl B' (TWell_lc _ _ HW)) as [Ho | [B1 [B2 Hsp]]].
  - apply Hord; auto.
  - destruct (asub_spl_inv _ _ _ _ _ Hs Hsp) as [s1 s2].
    pose proof (spl_size _ _ _ Hsp) as [Z1 Z2].
    apply D_andr with (B1 := B1) (B2 := B2); auto.
    + eapply IH; [ | apply le_n | exact s1]; lia.
    + eapply IH; [ | apply le_n | exact s2]; lia.
Qed.

Lemma disj_sub_r : forall D A B B', disjoint D A B -> algo_sub D B B' -> disjoint D A B'.
Proof.
  intros D A B B' H Hs.
  eapply d3b_lift; [ | apply le_n | exact Hs].
  intros B'' Ho Hs'. eapply d3b_main; [apply le_n | exact H | exact Ho | exact Hs'].
Qed.

Lemma disj_sub_l : forall D A B A', disjoint D A B -> algo_sub D A A' -> disjoint D A' B.
Proof.
  intros D A B A' H Hs.
  apply disj_sym. eapply disj_sub_r; [ | exact Hs]. apply disj_sym. exact H.
Qed.

(* ===== D3c ===== *)


Lemma d3c_lc_forall : forall X C A B, lc_typ (t_forall A B) -> lc_typ C ->
  lc_typ (t_forall (subst_typ X C A) (subst_typ X C B)).
Proof.
  intros. apply (subst_typ_lc _ X C) in H; auto.
Qed.

Lemma d3c_ctx_facts : forall D2 X B D1, TCWell (D2 ++ (X,B) :: D1) ->
  TCWell D1 /\ X `notin` dom D1 /\ X `notin` fv_typ B.
Proof.
  intros D2 X B D1 H.
  apply TCWell_suffix in H.
  apply TCWell_cons_inv in H. destruct H as [H1 [H2 H3]].
  repeat split; auto.
  apply TWell_fv in H2. intro Hin. apply H3. apply H2. auto.
Qed.

Lemma d3c_binds : forall D2 X B D1 Y A C, TCWell (D2 ++ (X,B) :: D1) ->
  binds Y A (D2 ++ (X,B) :: D1) -> Y <> X ->
  binds Y (subst_typ X C A) (subst_ctx X C D2 ++ D1).
Proof.
  intros D2 X B D1 Y A C Hw Hb Hne.
  destruct (d3c_ctx_facts _ _ _ _ Hw) as [W1 [W2 W3]].
  apply binds_app_1 in Hb. destruct Hb as [Hb | Hb].
  - apply binds_app_l. apply subst_ctx_binds. auto.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb]; [congruence|].
    pose proof (TCWell_binds _ _ _ W1 Hb) as HA.
    apply TWell_fv in HA.
    rewrite subst_typ_fresh.
    + apply binds_app_r. auto.
    + intro Hin. apply HA in Hin. auto.
Qed.

Lemma d3c_ax : forall A B X C, disjoint_axiom A B -> lc_typ C ->
  disjoint_axiom (subst_typ X C A) (subst_typ X C B).
Proof.
  intros A B X C Hax HC.
  inversion Hax; subst; simpl;
    constructor; auto;
    first [ apply d3c_lc_forall; auto | apply subst_typ_lc; auto ].
Qed.

Lemma d3c_var_eq : forall X C, subst_typ X C (t_tvar_f X) = C.
Proof. intros. simpl.
  match goal with |- context [if ?c then _ else _] => destruct c as [|n] end.
  - reflexivity.
  - exfalso; apply n; reflexivity.
Qed.

Lemma d3c_var_neq : forall X Y C, Y <> X -> subst_typ X C (t_tvar_f Y) = t_tvar_f Y.
Proof. intros. simpl.
  match goal with |- context [if ?c then _ else _] => destruct c as [|n] end.
  - congruence.
  - reflexivity.
Qed.

Lemma disj_subst : forall D2 X B D1 S T C, disjoint D1 C B -> disjoint (D2 ++ (X,B) :: D1) S T ->
  disjoint (subst_ctx X C D2 ++ D1) (subst_typ X C S) (subst_typ X C T).
Proof.
  intros D2 X B D1 S T C H HD.
  pose proof (disj_wf _ _ _ H) as [_ [HC _]].
  pose proof (disj_botLike _ _ _ H) as H'.
  pose proof (TWell_lc _ _ HC) as lcC.
  remember (D2 ++ (X,B) :: D1) as G eqn:HG.
  revert D2 HG.
  induction HD; intros D2' HG; subst.
  - (* ax *)
    apply D_ax.
    + eapply TCWell_subst; eauto.
    + eapply TWell_subst; eauto.
    + eapply TWell_subst; eauto.
    + apply d3c_ax; auto.
  - apply D_topl.
    + eapply TWell_subst; eauto.
    + eapply topLike_subst; eauto.
  - apply D_topr.
    + eapply TWell_subst; eauto.
    + eapply topLike_subst; eauto.
  - simpl. apply D_arrow.
    + pose proof (TWell_subst _ _ _ _ _ _ H0 HC) as Hq; exact Hq.
    + pose proof (TWell_subst _ _ _ _ _ _ H1 HC) as Hq; exact Hq.
    + apply IHHD; auto.
  - simpl. apply D_rcdEq. apply IHHD; auto.
  - simpl. 
    apply (D_all (L `union` singleton X)).
    + eapply TWell_subst; eauto.
    + eapply TWell_subst; eauto.
    + intros Y HY.
      assert (Y <> X) by fsetdec.
      assert (Y `notin` L) by fsetdec.
      specialize (H3 Y H5 ((Y, t_and A1 A2) :: D2') eq_refl).
      rewrite subst_ctx_cons in H3. simpl in H3.
      rewrite !subst_typ_open_var in H3; auto.
  - (* varl *)
    pose proof (disj_wf _ _ _ (D_varl _ _ _ _ H0 H1)) as [Hw _].
    destruct (X0 == X).
    + subst X0.
      destruct (d3c_ctx_facts _ _ _ _ Hw) as [W1 [W2 W3]].
      assert (A = B).
      { eapply binds_unique; [exact H0 | apply binds_app_r; apply binds_cons_iff; auto | eapply TCWell_uniq; exact Hw]. }
      subst A.
      rewrite d3c_var_eq.
      pose proof (asub_subst _ _ _ _ _ _ C H1 HC H') as Hs.
      rewrite (subst_typ_fresh B X C W3) in Hs.
      eapply disj_sub_r; [|exact Hs].
      pose proof (TCWell_subst _ _ _ _ _ Hw HC) as Hw'.
      apply (disj_weaken nil (subst_ctx X C D2') D1); auto.
    + rewrite (d3c_var_neq X X0 C n); eapply D_varl.
      * eapply d3c_binds; eauto.
      * eapply asub_subst; eauto.
  - (* varr *)
    pose proof (disj_wf _ _ _ (D_varr _ _ _ _ H0 H1)) as [Hw _].
    destruct (X0 == X).
    + subst X0.
      destruct (d3c_ctx_facts _ _ _ _ Hw) as [W1 [W2 W3]].
      assert (A = B).
      { eapply binds_unique; [exact H0 | apply binds_app_r; apply binds_cons_iff; auto | eapply TCWell_uniq; exact Hw]. }
      subst A.
      rewrite d3c_var_eq.
      pose proof (asub_subst _ _ _ _ _ _ C H1 HC H') as Hs.
      rewrite (subst_typ_fresh B X C W3) in Hs.
      apply disj_sym.
      eapply disj_sub_r; [|exact Hs].
      pose proof (TCWell_subst _ _ _ _ _ Hw HC) as Hw'.
      apply (disj_weaken nil (subst_ctx X C D2') D1); auto.
    + rewrite (d3c_var_neq X X0 C n); eapply D_varr.
      * eapply d3c_binds; eauto.
      * eapply asub_subst; eauto.
  - eapply D_andl.
    + eapply spl_subst; eauto.
    + apply IHHD1; auto.
    + apply IHHD2; auto.
  - eapply D_andr.
    + eapply spl_subst; eauto.
    + apply IHHD1; auto.
    + apply IHHD2; auto.
Qed.

(* ===== D4a ===== *)

(* [dist A A'] : A' is obtained from A by (repeatedly) splitting it with [spl] and re-joining
   with intersections.  Types of cast / wrapped terms are related to the requested type this way. *)
Inductive dist : typ -> typ -> Prop :=
  | dist_refl : forall A, dist A A
  | dist_spl : forall A B C B' C', spl A B C -> dist B B' -> dist C C' -> dist A (t_and B' C').

(* [up B B'] : every term checkable at B is checkable at B' *)
Inductive up : typ -> typ -> Prop :=
  | up_refl : forall A, up A A
  | up_dup : forall A B1 B2, up A B1 -> up A B2 -> up A (t_and B1 B2)
  | up_and : forall A1 A2 B1 B2, up A1 B1 -> up A2 B2 -> up (t_and A1 A2) (t_and B1 B2).

Lemma appDist_lc : forall A B, appDist A B -> lc_typ A /\ lc_typ B.
Proof.
  induction 1.
  - destruct IHappDist1 as [H1 H2], IHappDist2 as [H3 H4].
    inversion H2; inversion H4; subst. repeat constructor; auto.
  - destruct IHappDist1 as [H1 H2], IHappDist2 as [H3 H4].
    inversion H2; inversion H4; subst. repeat constructor; auto.
  - destruct IHappDist1 as [H1 H2], IHappDist2 as [H3 H4].
    inversion H2; inversion H4; subst. split; [constructor; auto|].
    constructor; [constructor; auto|]. intros X. unfold open_typ_wrt_typ in *. simpl. constructor; auto.
  - split; auto.
Qed.

Lemma appDist_arrow_inv : forall A B C, appDist A (t_arrow B C) ->
  A = t_arrow B C \/
  exists A1 A2 B1 B2 C1 C2, A = t_and A1 A2 /\ B = t_and B1 B2 /\ C = t_and C1 C2 /\
    appDist A1 (t_arrow B1 C1) /\ appDist A2 (t_arrow B2 C2).
Proof.
  intros. inversion H; subst.
  - right. repeat eexists; eauto.
  - auto.
Qed.

Lemma appDist_rcd_inv : forall A l C, appDist A (t_rcd l C) ->
  A = t_rcd l C \/
  exists A1 A2 C1 C2, A = t_and A1 A2 /\ C = t_and C1 C2 /\
    appDist A1 (t_rcd l C1) /\ appDist A2 (t_rcd l C2).
Proof.
  intros. inversion H; subst.
  - right. repeat eexists; eauto.
  - auto.
Qed.

Lemma appDist_forall_inv : forall A B C, appDist A (t_forall B C) ->
  A = t_forall B C \/
  exists A1 A2 B1 B2 C1 C2, A = t_and A1 A2 /\ B = t_and B1 B2 /\ C = t_and C1 C2 /\
    appDist A1 (t_forall B1 C1) /\ appDist A2 (t_forall B2 C2).
Proof.
  intros. inversion H; subst.
  - right. repeat eexists; eauto.
  - auto.
Qed.


Lemma appDist_arrow_det : forall A B C B' C', appDist A (t_arrow B C) -> appDist A (t_arrow B' C') ->
  B = B' /\ C = C'.
Proof.
  induction A; intros B C B' C' H1 H2;
  apply appDist_arrow_inv in H1 as [E1|(P1&P2&B1&B2&C1&C2&E1&F1&G1&Ha1&Ha2)];
  apply appDist_arrow_inv in H2 as [E2|(Q1&Q2&B1'&B2'&C1'&C2'&E2&F2&G2&Hb1&Hb2)];
  try (discriminate E1); try (discriminate E2); try (rewrite E1 in E2; discriminate E2).
  all: first [ (rewrite E1 in E2; injection E2; intros; subst; split; reflexivity)
    | (injection E1; intros; subst; injection E2; intros; subst;
       destruct (IHA1 _ _ _ _ Ha1 Hb1), (IHA2 _ _ _ _ Ha2 Hb2); subst; auto) ].
Qed.

Lemma appDist_rcd_det : forall A l C l' C', appDist A (t_rcd l C) -> appDist A (t_rcd l' C') ->
  l = l' /\ C = C'.
Proof.
  induction A; intros m C m' C' H1 H2;
  apply appDist_rcd_inv in H1 as [E1|(P1&P2&C1&C2&E1&G1&Ha1&Ha2)];
  apply appDist_rcd_inv in H2 as [E2|(Q1&Q2&C1'&C2'&E2&G2&Hb1&Hb2)];
  try (discriminate E1); try (discriminate E2); try (rewrite E1 in E2; discriminate E2).
  all: first [ (rewrite E1 in E2; injection E2; intros; subst; split; reflexivity)
    | (injection E1; intros; subst; injection E2; intros; subst;
       destruct (IHA1 _ _ _ _ Ha1 Hb1), (IHA2 _ _ _ _ Ha2 Hb2); subst; auto) ].
Qed.

Lemma appDist_forall_det : forall A B C B' C', appDist A (t_forall B C) -> appDist A (t_forall B' C') ->
  B = B' /\ C = C'.
Proof.
  induction A; intros B C B' C' H1 H2;
  apply appDist_forall_inv in H1 as [E1|(P1&P2&B1&B2&C1&C2&E1&F1&G1&Ha1&Ha2)];
  apply appDist_forall_inv in H2 as [E2|(Q1&Q2&B1'&B2'&C1'&C2'&E2&F2&G2&Hb1&Hb2)];
  try (discriminate E1); try (discriminate E2); try (rewrite E1 in E2; discriminate E2).
  all: first [ (rewrite E1 in E2; injection E2; intros; subst; split; reflexivity)
    | (injection E1; intros; subst; injection E2; intros; subst;
       destruct (IHA1 _ _ _ _ Ha1 Hb1), (IHA2 _ _ _ _ Ha2 Hb2); subst; auto) ].
Qed.

Lemma appDist_arrow_rcd : forall A B C l C', appDist A (t_arrow B C) -> appDist A (t_rcd l C') -> False.
Proof.
  induction A; intros B C m C' H1 H2;
  apply appDist_arrow_inv in H1 as [E1|(P1&P2&B1&B2&C1&C2&E1&F1&G1&Ha1&Ha2)];
  apply appDist_rcd_inv in H2 as [E2|(Q1&Q2&C1'&C2'&E2&G2&Hb1&Hb2)];
  try (discriminate E1); try (discriminate E2); try (rewrite E1 in E2; discriminate E2).
  injection E1; intros; subst. injection E2; intros; subst. eauto.
Qed.

Lemma appDist_arrow_forall : forall A B C B' C', appDist A (t_arrow B C) -> appDist A (t_forall B' C') -> False.
Proof.
  induction A; intros B C B' C' H1 H2;
  apply appDist_arrow_inv in H1 as [E1|(P1&P2&B1&B2&C1&C2&E1&F1&G1&Ha1&Ha2)];
  apply appDist_forall_inv in H2 as [E2|(Q1&Q2&B1'&B2'&C1'&C2'&E2&F2&G2&Hb1&Hb2)];
  try (discriminate E1); try (discriminate E2); try (rewrite E1 in E2; discriminate E2).
  injection E1; intros; subst. injection E2; intros; subst. eauto.
Qed.

Lemma appDist_rcd_forall : forall A l C B' C', appDist A (t_rcd l C) -> appDist A (t_forall B' C') -> False.
Proof.
  induction A; intros m C B' C' H1 H2;
  apply appDist_rcd_inv in H1 as [E1|(P1&P2&C1&C2&E1&G1&Ha1&Ha2)];
  apply appDist_forall_inv in H2 as [E2|(Q1&Q2&B1'&B2'&C1'&C2'&E2&F2&G2&Hb1&Hb2)];
  try (discriminate E1); try (discriminate E2); try (rewrite E1 in E2; discriminate E2).
  injection E1; intros; subst. injection E2; intros; subst. eauto.
Qed.

Lemma appDist_top_arrow : forall B C, appDist t_top (t_arrow B C) -> False.
Proof. intros. inversion H. Qed.

Lemma appDist_int_arrow : forall B C, appDist t_int (t_arrow B C) -> False.
Proof. intros. inversion H. Qed.

Lemma appDist_wf_arrow : forall D A B C, appDist A (t_arrow B C) -> TWell D A -> TWell D B /\ TWell D C.
Proof.
  intros D A. revert D. induction A; intros D B C H W;
  apply appDist_arrow_inv in H as [E1|(P1&P2&B1&B2&C1&C2&E1&F1&G1&Ha1&Ha2)];
  try discriminate E1.
  - injection E1; intros; subst. inversion W as [ | | | | | ? ? ? W1 W2 | | ]; subst. split; assumption.
  - injection E1; intros; subst. inversion W as [ | | | | | | ? ? ? W1 W2 | ]; subst.
    destruct (IHA1 _ _ _ Ha1 W1), (IHA2 _ _ _ Ha2 W2).
    split; constructor; auto.
Qed.

Lemma appDist_wf_rcd : forall D A l C, appDist A (t_rcd l C) -> TWell D A -> TWell D C.
Proof.
  intros D A. revert D. induction A; intros D m C H W;
  apply appDist_rcd_inv in H as [E1|(P1&P2&C1&C2&E1&G1&Ha1&Ha2)];
  try discriminate E1.
  - injection E1; intros; subst. inversion W as [ | | | | | | ? ? ? W1 W2 | ]; subst.
    constructor; eauto.
  - injection E1; intros; subst. inversion W as [ | | | | ? ? ? W1 | | | ]; subst; auto.
Qed.

Lemma appDist_wf_forall : forall D A B C, appDist A (t_forall B C) -> TWell D A -> TWell D (t_forall B C).
Proof.
  intros D A. revert D. induction A; intros D B C H W;
  apply appDist_forall_inv in H as [E1|(P1&P2&B1&B2&C1&C2&E1&F1&G1&Ha1&Ha2)];
  try discriminate E1.
  - injection E1; intros; subst. auto.
  - injection E1; intros; subst. inversion W as [ | | | | | | ? ? ? V1 V2 | ]; subst.
    pose proof (IHA1 _ _ _ Ha1 V1) as W1.
    pose proof (IHA2 _ _ _ Ha2 V2) as W2.
    apply TWell_forall_inv in W1 as [W1a W1b].
    apply TWell_forall_inv in W2 as [W2a W2b].
    apply TW_all with (L := dom D).
    + constructor; auto.
    + intros X Hx. unfold open_typ_wrt_typ in *. simpl.
      constructor.
      * eapply TWell_dom_mono; [apply W1b; auto|].
        intros Y B0 Hb. simpl in Hb. destruct Hb as [Hb|Hb].
        { exists (t_and B1 B2). simpl. left. congruence. }
        { exists B0. simpl; auto. }
      * eapply TWell_dom_mono; [apply W2b; auto|].
        intros Y B0 Hb. simpl in Hb. destruct Hb as [Hb|Hb].
        { exists (t_and B1 B2). simpl. left. congruence. }
        { exists B0. simpl; auto. }
Qed.

Lemma appDist_subst : forall A B X C, appDist A B -> lc_typ C ->
  appDist (subst_typ X C A) (subst_typ X C B).
Proof.
  induction 1; intros; simpl; try (constructor; auto).
  apply subst_typ_lc; auto.
Qed.

(* ===== D4b ===== *)

Lemma dist_twell : forall A A' D, dist A A' -> TWell D A -> TWell D A'.
Proof.
  intros A A' D H. induction H; intros HW.
  - auto.
  - destruct (spl_twell _ _ _ D H HW) as [W1 W2].
    apply TW_and; auto.
Qed.

Lemma dist_sub : forall D A A', dist A A' -> TCWell D -> TWell D A -> algo_sub D A' A.
Proof.
  intros D A A' H. induction H; intros HC HW.
  - apply asub_refl; auto.
  - destruct (spl_twell _ _ _ D H HW) as [W1 W2].
    apply S_and with (B1 := B) (B2 := C); auto.
    + apply sub_andl_gen; auto. eapply dist_twell; eauto.
    + apply sub_andr_gen; auto. eapply dist_twell; eauto.
Qed.

Lemma up_twell : forall B B' D, up B B' -> TWell D B -> TWell D B'.
Proof.
  intros B B' D H. induction H; intros HW.
  - auto.
  - apply TW_and; auto.
  - inversion HW; subst. apply TW_and; auto.
Qed.

Lemma up_disj : forall D A B B', up B B' -> disjoint D A B -> disjoint D A B'.
Proof.
  intros D A B B' H. induction H; intros HD.
  - auto.
  - apply disj_and_r; auto.
  - destruct (disj_wf _ _ _ HD) as [_ [_ HW]].
    inversion HW; subst.
    match goal with Ha : TWell _ A1, Hb : TWell _ A2 |- _ => pose proof (TWell_lc _ _ Ha) as L1; pose proof (TWell_lc _ _ Hb) as L2 end.
    destruct (disj_spl_r _ _ _ _ _ HD (Sp_and _ _ L1 L2)) as [D1 D2].
    apply disj_and_r; auto.
Qed.

Lemma appDist_dist_arrow : forall A A' B C, dist A A' -> appDist A (t_arrow B C) ->
  exists B' C', appDist A' (t_arrow B' C') /\ up B B' /\ dist C C'.
Proof.
  intros A A' B C H. revert B C.
  induction H as [A | A P Q P' Q' Hs HP IHP HQ IHQ]; intros B C HA.
  - exists B, C. repeat split; try constructor; auto.
  - destruct (appDist_arrow_inv _ _ _ HA) as [E | [A1 [A2 [B1 [B2 [C1 [C2 [E1 [E2 [E3 [H1 H2]]]]]]]]]]].
    + subst A. inversion Hs; subst.
      destruct (spl_lc _ _ _ Hs) as [Lc [Lp Lq]].
      destruct (IHP B C1 (AD_refl _ Lp)) as [B1' [C1' [X1 [X2 X3]]]].
      destruct (IHQ B C2 (AD_refl _ Lq)) as [B2' [C2' [Y1 [Y2 Y3]]]].
      exists (t_and B1' B2'), (t_and C1' C2'). repeat split.
      * apply AD_andArrow; auto.
      * apply up_dup; auto.
      * eapply dist_spl; eauto.
    + subst. destruct (spl_and_inv _ _ _ _ Hs) as [E1 E2]. subst P Q.
      destruct (IHP _ _ H1) as [B1' [C1' [X1 [X2 X3]]]].
      destruct (IHQ _ _ H2) as [B2' [C2' [Y1 [Y2 Y3]]]].
      destruct (appDist_lc _ _ H1) as [_ L1]. destruct (appDist_lc _ _ H2) as [_ L2].
      inversion L1; subst. inversion L2; subst.
      exists (t_and B1' B2'), (t_and C1' C2'). repeat split.
      * apply AD_andArrow; auto.
      * apply up_and; auto.
      * eapply dist_spl; eauto. apply Sp_and; auto.
Qed.

Lemma appDist_dist_rcd : forall A A' l C, dist A A' -> appDist A (t_rcd l C) ->
  exists C', appDist A' (t_rcd l C') /\ dist C C'.
Proof.
  intros A A' l C H. revert C.
  induction H as [A | A P Q P' Q' Hs HP IHP HQ IHQ]; intros C HA.
  - exists C. repeat split; try constructor; auto.
  - destruct (appDist_rcd_inv _ _ _ HA) as [E | [A1 [A2 [C1 [C2 [E1 [E2 [H1 H2]]]]]]]].
    + subst A. inversion Hs; subst.
      destruct (spl_lc _ _ _ Hs) as [Lc [Lp Lq]].
      destruct (IHP C1 (AD_refl _ Lp)) as [C1' [X1 X3]].
      destruct (IHQ C2 (AD_refl _ Lq)) as [C2' [Y1 Y3]].
      exists (t_and C1' C2'). repeat split.
      * apply AD_andRcd; auto.
      * eapply dist_spl; eauto.
    + subst. destruct (spl_and_inv _ _ _ _ Hs) as [E1 E2]. subst P Q.
      destruct (IHP _ H1) as [C1' [X1 X3]].
      destruct (IHQ _ H2) as [C2' [Y1 Y3]].
      destruct (appDist_lc _ _ H1) as [_ L1]. destruct (appDist_lc _ _ H2) as [_ L2].
      inversion L1; subst. inversion L2; subst.
      exists (t_and C1' C2'). repeat split.
      * apply AD_andRcd; auto.
      * eapply dist_spl; eauto. apply Sp_and; auto.
Qed.

Lemma appDist_dist_forall : forall A A' B C, dist A A' -> appDist A (t_forall B C) ->
  exists B' C', appDist A' (t_forall B' C') /\ up B B' /\
    forall A0, lc_typ A0 -> dist (open_typ_wrt_typ C A0) (open_typ_wrt_typ C' A0).
Proof.
  intros A A' B C H. revert B C.
  induction H as [A | A P Q P' Q' Hs HP IHP HQ IHQ]; intros B C HA.
  - exists B, C. repeat split; try constructor; auto.
  - destruct (appDist_forall_inv _ _ _ HA) as [E | [A1 [A2 [B1 [B2 [C1 [C2 [E1 [E2 [E3 [H1 H2]]]]]]]]]]].
    + subst A.
      destruct (spl_lc _ _ _ Hs) as [Lc [Lp Lq]].
      destruct (spl_forall_inv _ _ _ _ Hs) as [D1 [D2 [E1 [E2 [LB Hsp]]]]].
      subst P Q.
      destruct (IHP B D1 (AD_refl _ Lp)) as [B1' [C1' [X1 [X2 X3]]]].
      destruct (IHQ B D2 (AD_refl _ Lq)) as [B2' [C2' [Y1 [Y2 Y3]]]].
      exists (t_and B1' B2'), (t_and C1' C2'). repeat split.
      * apply AD_andAll; auto.
      * apply up_dup; auto.
      * intros A0 LA0. simpl.
        eapply dist_spl; eauto.
        apply spl_open; auto.
    + subst. destruct (spl_and_inv _ _ _ _ Hs) as [E1 E2]. subst P Q.
      destruct (IHP _ _ H1) as [B1' [C1' [X1 [X2 X3]]]].
      destruct (IHQ _ _ H2) as [B2' [C2' [Y1 [Y2 Y3]]]].
      destruct (appDist_lc _ _ H1) as [_ L1]. destruct (appDist_lc _ _ H2) as [_ L2].
      exists (t_and B1' B2'), (t_and C1' C2'). repeat split.
      * apply AD_andAll; auto.
      * apply up_and; auto.
      * intros A0 LA0. simpl.
        eapply dist_spl; eauto.
        apply Sp_and; [eapply lc_typ_forall_open | eapply lc_typ_forall_open]; eauto.
Qed.

(* ===== D5a ===== *)

(* ================= Layer 5: the auxiliary typing relation [Ty] ================= *)
(* [Ty] is [Typing] without the disjointness premise of [Typ_merge] and without [Typ_mergev]
   (merge of closed terms is handled by weakening in [Ty_embed]). *)

Inductive Ty : tctx -> ctx -> exp -> dirflag -> typ -> Prop :=
 | Ty_top : forall (D:tctx) (G:ctx),
     TCWell D -> CWell D G -> uniq G ->
     Ty D G e_top Inf t_top
 | Ty_lit : forall (D:tctx) (G:ctx) (i:int),
     TCWell D -> CWell D G -> uniq G ->
     Ty D G (e_lit i) Inf t_int
 | Ty_var : forall (D:tctx) (G:ctx) (x:termvar) (A:typ),
     TCWell D -> CWell D G -> binds x A G -> uniq G ->
     Ty D G (e_var_f x) Inf A
 | Ty_abs : forall (L:vars) (D:tctx) (G:ctx) (A:typ) (e:exp) (B1 B2:typ),
     algo_sub D B1 A ->
     (forall x, x \notin L -> Ty D ((x,A) :: G) (open_exp_wrt_exp e (e_var_f x)) Chk B2) ->
     Ty D G (e_abs A e) Chk (t_arrow B1 B2)
 | Ty_app : forall (D:tctx) (G:ctx) (e1 e2:exp) (C A B:typ),
     Ty D G e1 Inf A -> appDist A (t_arrow B C) -> Ty D G e2 Chk B ->
     Ty D G (e_app e1 e2) Inf C
 | Ty_tabs : forall (L:vars) (D:tctx) (G:ctx) (e:exp) (A B:typ),
     CWell D G ->
     (forall X, X \notin L -> Ty ((X,A) :: D) G (open_exp_wrt_typ e (t_tvar_f X)) Chk (open_typ_wrt_typ B (t_tvar_f X))) ->
     Ty D G (e_tabs e) Chk (t_forall A B)
 | Ty_tapp : forall (D:tctx) (G:ctx) (e:exp) (A C2 B C1:typ),
     Ty D G e Inf B -> appDist B (t_forall C1 C2) -> disjoint D A C1 ->
     Ty D G (e_tapp e A) Inf (open_typ_wrt_typ C2 A)
 | Ty_proj : forall (D:tctx) (G:ctx) (e:exp) (l:label) (C A:typ),
     Ty D G e Inf A -> appDist A (t_rcd l C) ->
     Ty D G (e_proj e l) Inf C
 | Ty_rcd : forall (D:tctx) (G:ctx) (l:label) (e:exp) (A:typ),
     Ty D G e Chk A ->
     Ty D G (e_rcd l e) Chk (t_rcd l A)
 | Ty_merge : forall (D:tctx) (G:ctx) (e1 e2:exp) (A B:typ),
     Ty D G e1 Inf A -> Ty D G e2 Inf B ->
     Ty D G (e_merge e1 e2) Inf (t_and A B)
 | Ty_inter : forall (D:tctx) (G:ctx) (e:exp) (A B:typ),
     Ty D G e Chk A -> Ty D G e Chk B ->
     Ty D G e Chk (t_and A B)
 | Ty_anno : forall (D:tctx) (G:ctx) (e:exp) (A:typ),
     Ty D G e Chk A ->
     Ty D G (e_anno e A) Inf A
 | Ty_fix : forall (L:vars) (D:tctx) (G:ctx) (A:typ) (e:exp),
     (forall x, x \notin L -> Ty D ((x,A) :: G) (open_exp_wrt_exp e (e_var_f x)) Chk A) ->
     Ty D G (e_fixpoint A e) Inf A
 | Ty_sub : forall (D:tctx) (G:ctx) (e:exp) (B A:typ),
     Ty D G e Inf A -> algo_sub D A B ->
     Ty D G e Chk B.

Lemma Ty_wf : forall D G e d A, Ty D G e d A -> TCWell D /\ CWell D G /\ uniq G /\ TWell D A.
Proof.
  intros D G e d A H. induction H.
  - repeat split; auto using TW_top.
  - repeat split; auto using TW_int.
  - repeat split; auto. eapply CWell_binds; eauto.
  - pick fresh x for (L `union` dom G).
    destruct (H1 x ltac:(auto)) as (T1 & T2 & T3 & T4).
    apply CWell_cons_inv in T2. destruct T2 as [T2 T5].
    destruct (asub_wf _ _ _ H) as (? & ? & ?).
    inversion T3; subst.
    repeat split; auto using TW_arrow.
  - destruct IHTy1 as (T1 & T2 & T3 & T4). destruct (appDist_wf_arrow D A B C H0 T4).
    repeat split; auto.
  - pick fresh X for (L `union` dom D).
    destruct (H1 X ltac:(auto)) as (T1 & T2 & T3 & T4).
    apply TCWell_cons_inv in T1. destruct T1 as (T1 & T5 & T6).
    repeat split; auto.
    eapply TW_all; auto.
    intros Y HY. destruct (H1 Y HY) as (? & ? & ? & ?). auto.
  - destruct IHTy as (T1 & T2 & T3 & T4).
    destruct (disj_wf _ _ _ H1) as (? & ? & ?).
    repeat split; auto.
    eapply TWell_open; [eapply appDist_wf_forall; eauto | auto].
  - destruct IHTy as (T1 & T2 & T3 & T4).
    repeat split; auto. eapply appDist_wf_rcd; eauto.
  - destruct IHTy as (T1 & T2 & T3 & T4). repeat split; auto using TW_rcd.
  - destruct IHTy1 as (T1 & T2 & T3 & T4). destruct IHTy2 as (? & ? & ? & ?).
    repeat split; auto using TW_and.
  - destruct IHTy1 as (T1 & T2 & T3 & T4). destruct IHTy2 as (? & ? & ? & ?).
    repeat split; auto using TW_and.
  - destruct IHTy as (T1 & T2 & T3 & T4). repeat split; auto.
  - pick fresh x for (L `union` dom G).
    destruct (H0 x ltac:(auto)) as (T1 & T2 & T3 & T4).
    apply CWell_cons_inv in T2. destruct T2 as [T2 T5].
    inversion T3; subst.
    repeat split; auto.
  - destruct IHTy as (T1 & T2 & T3 & T4).
    destruct (asub_wf _ _ _ H0) as (? & ? & ?).
    repeat split; auto.
Qed.

Lemma Ty_lc : forall D G e d A, Ty D G e d A -> lc_exp e.
Proof.
  intros D G e d A H. induction H.
  - constructor.
  - constructor.
  - constructor.
  - pick fresh x for (L `union` dom G).
    destruct (Ty_wf _ _ _ _ _ (H0 x ltac:(auto))) as (T1 & T2 & T3 & T4).
    apply CWell_cons_inv in T2. destruct T2 as [T2 T5].
    constructor; [eauto using TWell_lc|].
    eapply lc_exp_open_cof. intros. eapply H1; eauto.
  - constructor; auto.
  - constructor. eapply lc_exp_open_typ_cof. intros. eapply H1; eauto.
  - destruct (disj_wf _ _ _ H1) as (? & ? & ?). constructor; eauto using TWell_lc.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - auto.
  - destruct (Ty_wf _ _ _ _ _ H) as (? & ? & ? & ?). constructor; eauto using TWell_lc.
  - pick fresh x for (L `union` dom G).
    destruct (Ty_wf _ _ _ _ _ (H x ltac:(auto))) as (T1 & T2 & T3 & T4).
    constructor; [eauto using TWell_lc|].
    eapply lc_exp_open_cof. intros. eapply H0; eauto.
  - auto.
Qed.

Lemma d5a_weaken : forall D G e d A, Ty D G e d A ->
  forall D1 D2 D3 G1 G2 G3, D = D1 ++ D3 -> G = G1 ++ G3 ->
  TCWell (D1 ++ D2 ++ D3) -> CWell (D1 ++ D2 ++ D3) (G1 ++ G2 ++ G3) -> uniq (G1 ++ G2 ++ G3) ->
  Ty (D1 ++ D2 ++ D3) (G1 ++ G2 ++ G3) e d A.
Proof.
  intros D G e d A H. induction H; intros D1 D2 D3 G1 G2 G3 ED EG W1 W2 W3; subst.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply Ty_abs with (L := L `union` dom (G1 ++ G2 ++ G3)).
    + apply asub_weaken; auto.
    + intros x Hx.
      assert (Hb := Ty_wf _ _ _ _ _ (H0 x ltac:(auto))).
      destruct Hb as (T1 & T2 & T3 & T4).
      apply CWell_cons_inv in T2. destruct T2 as [T2 T5].
      change ((x,A)::(G1++G3)) with (((x,A)::G1)++G3) in *.
      assert (HH := H1 x ltac:(auto) D1 D2 D3 ((x,A)::G1) G2 G3 eq_refl eq_refl W1).
      simpl in HH. apply HH.
      * constructor; auto. apply TWell_weaken; auto.
      * constructor; auto.
  - eapply Ty_app; eauto.
  - apply Ty_tabs with (L := L `union` dom (D1 ++ D2 ++ D3)); auto.
    intros X HX.
    assert (Hb := Ty_wf _ _ _ _ _ (H0 X ltac:(auto))).
    destruct Hb as (T1 & T2 & T3 & T4).
    apply TCWell_cons_inv in T1. destruct T1 as (T1 & T5 & T6).
    change ((X,A)::(D1++D3)) with (((X,A)::D1)++D3) in *.
    assert (HH := H1 X ltac:(auto) ((X,A)::D1) D2 D3 G1 G2 G3 eq_refl eq_refl).
    simpl in HH. apply HH.
    + apply TCW_cons; auto. apply TWell_weaken; auto.
      apply uniq_cons; [apply TCWell_uniq; auto | auto].
    + apply (CWell_weaken nil [(X,A)] (D1++D2++D3)); auto.
    + auto.
  - eapply Ty_tapp; eauto. apply disj_weaken; auto.
  - eapply Ty_proj; eauto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply Ty_fix with (L := L `union` dom (G1 ++ G2 ++ G3)).
    intros x Hx.
    assert (Hb := Ty_wf _ _ _ _ _ (H x ltac:(auto))).
    destruct Hb as (T1 & T2 & T3 & T4).
    apply CWell_cons_inv in T2. destruct T2 as [T2 T5].
    change ((x,A)::(G1++G3)) with (((x,A)::G1)++G3) in *.
    assert (HH := H0 x ltac:(auto) D1 D2 D3 ((x,A)::G1) G2 G3 eq_refl eq_refl W1).
    simpl in HH. apply HH.
    + constructor; auto. apply TWell_weaken; auto.
    + constructor; auto.
  - eapply Ty_sub; eauto. apply asub_weaken; auto.
Qed.

Lemma Ty_weaken : forall D1 D3 G1 G3 e d A, Ty (D1 ++ D3) (G1 ++ G3) e d A ->
  forall D2 G2, TCWell (D1 ++ D2 ++ D3) -> CWell (D1 ++ D2 ++ D3) (G1 ++ G2 ++ G3) -> uniq (G1 ++ G2 ++ G3) ->
  Ty (D1 ++ D2 ++ D3) (G1 ++ G2 ++ G3) e d A.
Proof.
  intros. eapply d5a_weaken; eauto.
Qed.

Lemma Ty_weaken_closed : forall e d A, Ty nil nil e d A -> forall D G,
  TCWell D -> CWell D G -> uniq G -> Ty D G e d A.
Proof.
  intros e d A H D G H1 H2 H3.
  assert (HH := Ty_weaken nil nil nil nil e d A H D G).
  rewrite !app_nil_r in HH. apply HH; auto.
Qed.

Lemma d5a_narrow : forall D G e d A, Ty D G e d A ->
  forall D2 X B D1, D = D2 ++ (X,B) :: D1 -> forall B', algo_sub D1 B' B ->
  Ty (D2 ++ (X,B') :: D1) G e d A.
Proof.
  intros D G e d A H. induction H; intros D2 X0 B0 D1 ED B' Hs; subst.
  - destruct (asub_wf _ _ _ Hs) as (? & ? & ?).
    constructor; [eapply TCWell_narrow; eauto | eapply CWell_narrow; eauto | auto].
  - destruct (asub_wf _ _ _ Hs) as (? & ? & ?).
    constructor; [eapply TCWell_narrow; eauto | eapply CWell_narrow; eauto | auto].
  - destruct (asub_wf _ _ _ Hs) as (? & ? & ?).
    constructor; [eapply TCWell_narrow; eauto | eapply CWell_narrow; eauto | auto | auto].
  - apply Ty_abs with (L := L).
    + eapply asub_narrow; eauto.
    + intros x Hx. eapply H1; eauto.
  - eapply Ty_app; eauto.
  - apply Ty_tabs with (L := L); [eapply CWell_narrow; eauto |].
    intros X HX.
    exact (H1 X HX ((X,A)::D2) X0 B0 D1 eq_refl B' Hs).
  - eapply Ty_tapp; eauto. eapply disj_narrow; eauto.
  - eapply Ty_proj; eauto.
  - constructor; eapply IHTy; eauto.
  - constructor; [eapply IHTy1; eauto | eapply IHTy2; eauto].
  - constructor; [eapply IHTy1; eauto | eapply IHTy2; eauto].
  - constructor; eapply IHTy; eauto.
  - apply Ty_fix with (L := L). intros x Hx. eapply H0; eauto.
  - eapply Ty_sub; eauto. eapply asub_narrow; eauto.
Qed.

Lemma Ty_narrow : forall D2 X B D1 G e d A, Ty (D2 ++ (X,B) :: D1) G e d A -> forall B', algo_sub D1 B' B ->
  Ty (D2 ++ (X,B') :: D1) G e d A.
Proof.
  intros. eapply d5a_narrow; eauto.
Qed.

(* ===== D5b ===== *)

Lemma Ty_embed : forall D G e d A, Typing D G e d A -> Ty D G e d A.
Proof.
  intros D G e d A H. induction H.
  - apply Ty_top; auto.
  - apply Ty_lit; auto.
  - apply Ty_var; auto.
  - eapply Ty_abs; eauto.
  - eapply Ty_app; eauto.
  - eapply Ty_tabs; eauto.
  - eapply Ty_tapp; eauto.
  - eapply Ty_proj; eauto.
  - apply Ty_rcd; auto.
  - apply Ty_merge; auto.
  - apply Ty_inter; auto.
  - apply Ty_anno; auto.
  - eapply Ty_fix; eauto.
  - apply Ty_merge.
    + apply Ty_weaken_closed; auto.
    + apply Ty_weaken_closed; auto.
  - eapply Ty_sub; eauto.
Qed.

Lemma d5b_inf_unique_aux : forall D G e d A, Ty D G e d A -> d = Inf ->
  forall B, Ty D G e Inf B -> A = B.
Proof.
  intros D G e d A H. induction H; intros Hd B' H'; try discriminate Hd; subst; inversion H'; subst.
  - reflexivity.
  - reflexivity.
  - eapply binds_unique; eauto.
  - specialize (IHTy1 eq_refl _ H4); subst.
    destruct (appDist_arrow_det _ _ _ _ _ H0 H7); auto.
  - specialize (IHTy eq_refl _ H4); subst.
    destruct (appDist_forall_det _ _ _ _ _ H0 H7); subst; auto.
  - specialize (IHTy eq_refl _ H5); subst.
    destruct (appDist_rcd_det _ _ _ _ _ H0 H6); subst; auto.
  - rewrite (IHTy1 eq_refl _ H5). rewrite (IHTy2 eq_refl _ H6). reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma Ty_inf_unique : forall D G e A B, Ty D G e Inf A -> Ty D G e Inf B -> A = B.
Proof.
  intros. eapply d5b_inf_unique_aux; eauto.
Qed.

Lemma Ty_inf_abs_false : forall D G A e T, Ty D G (e_abs A e) Inf T -> False.
Proof.
  intros. inversion H.
Qed.

Lemma Ty_inf_tabs_false : forall D G e T, Ty D G (e_tabs e) Inf T -> False.
Proof.
  intros. inversion H.
Qed.

Lemma Ty_inf_rcd_false : forall D G l e T, Ty D G (e_rcd l e) Inf T -> False.
Proof.
  intros. inversion H.
Qed.

Lemma Ty_inf_anno_inv : forall D G e A T, Ty D G (e_anno e A) Inf T -> T = A /\ Ty D G e Chk A.
Proof.
  intros. inversion H; subst. auto.
Qed.

Lemma Ty_chk_and_inv : forall D G e A B, Ty D G e Chk (t_and A B) -> Ty D G e Chk A /\ Ty D G e Chk B.
Proof.
  intros D G e A B H. remember (t_and A B) as T eqn:HT. remember Chk as d eqn:Hd.
  revert A B HT Hd. induction H; intros A' B' HT Hd; try discriminate Hd; try discriminate HT.
  - inversion HT; subst. auto.
  - subst. destruct (asub_wf _ _ _ H0) as [_ [_ Hw]].
    pose proof (TWell_lc _ _ Hw) as Hlc. inversion Hlc; subst.
    destruct (asub_spl_inv _ _ _ _ _ H0 (Sp_and _ _ H3 H4)) as [S1 S2].
    split; eapply Ty_sub; eauto.
Qed.

Lemma Ty_chk_up : forall D G e A A', Ty D G e Chk A -> up A A' -> Ty D G e Chk A'.
Proof.
  intros D G e A A' H Hu. induction Hu.
  - auto.
  - apply Ty_inter; auto.
  - destruct (Ty_chk_and_inv _ _ _ _ _ H). apply Ty_inter; auto.
Qed.

Lemma Ty_chk_abs_wf : forall D G A0 e1 T, Ty D G (e_abs A0 e1) Chk T -> TWell D A0.
Proof.
  intros D G A0 e1 T H. remember (e_abs A0 e1) as e eqn:He. remember Chk as d eqn:Hd.
  revert A0 e1 He Hd. induction H; intros A0' e1' He Hd; try discriminate Hd; try discriminate He.
  - inversion He; subst. destruct (asub_wf _ _ _ H) as [_ [_ ?]]. auto.
  - eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_abs_inv : forall D G A0 e1 T C1 C2, Ty D G (e_abs A0 e1) Chk T -> appDist T (t_arrow C1 C2) ->
  algo_sub D C1 A0 /\
  exists L, forall x, x `notin` L -> Ty D ((x,A0) :: G) (open_exp_wrt_exp e1 (e_var_f x)) Chk C2.
Proof.
  intros D G A0 e1 T C1 C2 H. remember (e_abs A0 e1) as e eqn:He. remember Chk as d eqn:Hd.
  revert A0 e1 C1 C2 He Hd. induction H; intros A0' e1' c1 c2 He Hd HA; try discriminate Hd; try discriminate He.
  - inversion He; subst.
    destruct (appDist_arrow_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E _]]]]]]]]; try discriminate E.
    inversion E; subst. split; auto. exists L; auto.
  - subst. destruct (appDist_arrow_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E [E1 [E2 [HA1 HA2]]]]]]]]]]]; try discriminate E.
    inversion E; subst.
    destruct (IHTy1 _ _ _ _ eq_refl eq_refl HA1) as [S1 [L1 HL1]].
    destruct (IHTy2 _ _ _ _ eq_refl eq_refl HA2) as [S2 [L2 HL2]].
    split.
    + destruct (asub_wf _ _ _ S2) as [_ [W _]].
      apply sub_andl_gen; auto.
    + exists (L1 `union` L2). intros x Hx. apply Ty_inter; [apply HL1 | apply HL2]; auto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_abs_not_rcd : forall D G A0 e1 T l C, Ty D G (e_abs A0 e1) Chk T -> appDist T (t_rcd l C) -> False.
Proof.
  intros D G A0 e1 T l C H. remember (e_abs A0 e1) as e eqn:He. remember Chk as d eqn:Hd.
  revert l C He Hd. induction H; intros l' C' He Hd HA; try discriminate Hd; try discriminate He.
  - destruct (appDist_rcd_inv _ _ _ HA) as [E | [qa1 [qa2 [qc1 [qc2 [E _]]]]]]; discriminate E.
  - subst. destruct (appDist_rcd_inv _ _ _ HA) as [E | [qa1 [qa2 [qc1 [qc2 [E [E1 [HA1 HA2]]]]]]]]; try discriminate E.
    inversion E; subst. eapply IHTy1; eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_abs_not_forall : forall D G A0 e1 T B C, Ty D G (e_abs A0 e1) Chk T -> appDist T (t_forall B C) -> False.
Proof.
  intros D G A0 e1 T B C H. remember (e_abs A0 e1) as e eqn:He. remember Chk as d eqn:Hd.
  revert B C He Hd. induction H; intros B' C' He Hd HA; try discriminate Hd; try discriminate He.
  - destruct (appDist_forall_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E _]]]]]]]]; discriminate E.
  - subst. destruct (appDist_forall_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E [E1 [E2 [HA1 HA2]]]]]]]]]]]; try discriminate E.
    inversion E; subst. eapply IHTy1; eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_tabs_not_arrow : forall D G e T B C, Ty D G (e_tabs e) Chk T -> appDist T (t_arrow B C) -> False.
Proof.
  intros D G e T B C H. remember (e_tabs e) as e0 eqn:He. remember Chk as d eqn:Hd.
  revert B C He Hd. induction H; intros B' C' He Hd HA; try discriminate Hd; try discriminate He.
  - destruct (appDist_arrow_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E _]]]]]]]]; discriminate E.
  - subst. destruct (appDist_arrow_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E [E1 [E2 [HA1 HA2]]]]]]]]]]]; try discriminate E.
    inversion E; subst. eapply IHTy1; eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_tabs_not_rcd : forall D G e T l C, Ty D G (e_tabs e) Chk T -> appDist T (t_rcd l C) -> False.
Proof.
  intros D G e T l C H. remember (e_tabs e) as e0 eqn:He. remember Chk as d eqn:Hd.
  revert l C He Hd. induction H; intros l' C' He Hd HA; try discriminate Hd; try discriminate He.
  - destruct (appDist_rcd_inv _ _ _ HA) as [E | [qa1 [qa2 [qc1 [qc2 [E _]]]]]]; discriminate E.
  - subst. destruct (appDist_rcd_inv _ _ _ HA) as [E | [qa1 [qa2 [qc1 [qc2 [E [E1 [HA1 HA2]]]]]]]]; try discriminate E.
    inversion E; subst. eapply IHTy1; eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_rcd_not_arrow : forall D G l e T B C, Ty D G (e_rcd l e) Chk T -> appDist T (t_arrow B C) -> False.
Proof.
  intros D G l e T B C H. remember (e_rcd l e) as e0 eqn:He. remember Chk as d eqn:Hd.
  revert B C He Hd. induction H; intros B' C' He Hd HA; try discriminate Hd; try discriminate He.
  - destruct (appDist_arrow_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E _]]]]]]]]; discriminate E.
  - subst. destruct (appDist_arrow_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E [E1 [E2 [HA1 HA2]]]]]]]]]]]; try discriminate E.
    inversion E; subst. eapply IHTy1; eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_rcd_not_forall : forall D G l e T B C, Ty D G (e_rcd l e) Chk T -> appDist T (t_forall B C) -> False.
Proof.
  intros D G l e T B C H. remember (e_rcd l e) as e0 eqn:He. remember Chk as d eqn:Hd.
  revert B C He Hd. induction H; intros B' C' He Hd HA; try discriminate Hd; try discriminate He.
  - destruct (appDist_forall_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E _]]]]]]]]; discriminate E.
  - subst. destruct (appDist_forall_inv _ _ _ HA) as [E | [qa1 [qa2 [qb1 [qb2 [qc1 [qc2 [E [E1 [E2 [HA1 HA2]]]]]]]]]]]; try discriminate E.
    inversion E; subst. eapply IHTy1; eauto.
  - subst. inversion H.
Qed.

Lemma Ty_chk_rcd_inv : forall D G l e T l' C, Ty D G (e_rcd l e) Chk T -> appDist T (t_rcd l' C) ->
  l = l' /\ Ty D G e Chk C.
Proof.
  intros D G l e T l' C H. remember (e_rcd l e) as e0 eqn:He. remember Chk as d eqn:Hd.
  revert l' C He Hd. induction H; intros l'' C' He Hd HA; try discriminate Hd; try discriminate He.
  - inversion He; subst.
    destruct (appDist_rcd_inv _ _ _ HA) as [E | [qa1 [qa2 [qc1 [qc2 [E _]]]]]]; try discriminate E.
    inversion E; subst. auto.
  - subst. destruct (appDist_rcd_inv _ _ _ HA) as [E | [qa1 [qa2 [qc1 [qc2 [E [E1 [HA1 HA2]]]]]]]]; try discriminate E.
    inversion E; subst.
    destruct (IHTy1 _ _ eq_refl eq_refl HA1) as [? ?].
    destruct (IHTy2 _ _ eq_refl eq_refl HA2) as [? ?].
    split; auto. apply Ty_inter; auto.
  - subst. inversion H.
Qed.

Lemma Ty_inf_value_prevalue : forall D G v A, Ty D G v Inf A -> value v -> prevalue v.
Proof.
  intros D G v A H Hv. revert D G A H. induction Hv; intros D G A' HT.
  - constructor.
  - constructor.
  - constructor; auto.
  - inversion HT.
  - constructor; auto.
  - inversion HT.
  - constructor; auto using lc_e_rcd.
  - inversion HT.
  - inversion HT; subst. constructor; eauto.
Qed.

Lemma Ty_pType : forall D G v A, Ty D G v Inf A -> prevalue v -> pType v A.
Proof.
  intros D G v A H Hp. revert D G A H. induction Hp; intros D G A' HT.
  - inversion HT; subst. constructor.
  - inversion HT; subst. constructor.
  - inversion HT; subst. constructor; auto.
  - inversion HT; subst. constructor; eauto.
Qed.

(* ===== D5c ===== *)

Lemma d5c_uniq_rm : forall (G1 G2 : ctx) x A, uniq (G1 ++ (x,A) :: G2) -> uniq (G1 ++ G2).
Proof. intros. eapply (uniq_remove_mid _ G1 ((x,A)::nil) G2). exact H. Qed.

Lemma d5c_main : forall D G e d T, Ty D G e d T -> forall G1 x A G2, G = G1 ++ (x,A) :: G2 ->
  forall v A', Ty nil nil v Inf A' -> dist A A' ->
  match d with
  | Inf => exists T', Ty D (G1 ++ G2) (subst_exp x v e) Inf T' /\ dist T T'
  | Chk => Ty D (G1 ++ G2) (subst_exp x v e) Chk T
  end.
Proof.
  intros D G e d T H. induction H; intros G1 x0 A0 G2 -> v A' Hv Hd; simpl.
  - exists t_top. split; [|apply dist_refl]. constructor; auto.
    + eapply CWell_remove; eauto.
    + eapply d5c_uniq_rm; eauto.
  - exists t_int. split; [|apply dist_refl]. constructor; auto.
    + eapply CWell_remove; eauto.
    + eapply d5c_uniq_rm; eauto.
  - destruct (x == x0).
    + subst x0. assert (A = A0) by (apply (binds_mid_eq _ x A A0 G2 G1); eauto). subst A0.
      exists A'. split; [|exact Hd].
      apply Ty_weaken_closed; auto.
      * eapply CWell_remove; eauto.
      * eapply d5c_uniq_rm; eauto.
    + exists A. split; [|apply dist_refl].
      constructor; auto.
      * eapply CWell_remove; eauto.
      * apply (binds_remove_mid _ x x0 A A0 G1 G2); auto.
      * eapply d5c_uniq_rm; eauto.
  - assert (Hlc := Ty_lc _ _ _ _ _ Hv).
    apply (Ty_abs (L `union` singleton x0)); auto.
    intros y Hy.
    assert (Hy1 : y `notin` L) by auto.
    assert (Hy2 : y <> x0) by auto.
    specialize (H1 y Hy1 ((y,A)::G1) x0 A0 G2 eq_refl v A' Hv Hd).
    simpl in H1. rewrite <- subst_exp_open_var; auto.
  - destruct (IHTy1 G1 x0 A0 G2 eq_refl v A' Hv Hd) as [T1' [HT1 Hd1]].
    destruct (appDist_dist_arrow _ _ _ _ Hd1 H0) as [B' [C' [Hap [Hup Hdc]]]].
    exists C'. split; [|exact Hdc].
    eapply Ty_app; [exact HT1|exact Hap|].
    eapply Ty_chk_up; [|exact Hup].
    apply (IHTy2 G1 x0 A0 G2 eq_refl v A' Hv Hd).
  - assert (Hlc := Ty_lc _ _ _ _ _ Hv).
    apply (Ty_tabs L).
    + eapply CWell_remove; eauto.
    + intros X HX.
      specialize (H1 X HX G1 x0 A0 G2 eq_refl v A' Hv Hd).
      rewrite <- subst_exp_open_typ; auto.
  - assert (Hlc := Ty_lc _ _ _ _ _ (Ty_tapp _ _ _ _ _ _ _ H H0 H1)).
    inversion Hlc; subst.
    destruct (IHTy G1 x0 A0 G2 eq_refl v A' Hv Hd) as [T1' [HT1 Hd1]].
    destruct (appDist_dist_forall _ _ _ _ Hd1 H0) as [B' [C' [Hap [Hup Hdc]]]].
    exists (open_typ_wrt_typ C' A). split.
    + eapply Ty_tapp; eauto. eapply up_disj; eauto.
    + apply Hdc; auto.
  - destruct (IHTy G1 x0 A0 G2 eq_refl v A' Hv Hd) as [T1' [HT1 Hd1]].
    destruct (appDist_dist_rcd _ _ _ _ Hd1 H0) as [C' [Hap Hdc]].
    exists C'. split; [|exact Hdc].
    eapply Ty_proj; eauto.
  - constructor. apply (IHTy G1 x0 A0 G2 eq_refl v A' Hv Hd).
  - destruct (IHTy1 G1 x0 A0 G2 eq_refl v A' Hv Hd) as [T1' [HT1 Hd1]].
    destruct (IHTy2 G1 x0 A0 G2 eq_refl v A' Hv Hd) as [T2' [HT2 Hd2]].
    destruct (Ty_wf _ _ _ _ _ H) as [_ [_ [_ W1]]].
    destruct (Ty_wf _ _ _ _ _ H0) as [_ [_ [_ W2]]].
    exists (t_and T1' T2'). split.
    + constructor; auto.
    + eapply dist_spl; eauto. constructor; eapply TWell_lc; eauto.
  - constructor.
    + apply (IHTy1 G1 x0 A0 G2 eq_refl v A' Hv Hd).
    + apply (IHTy2 G1 x0 A0 G2 eq_refl v A' Hv Hd).
  - exists A. split; [|apply dist_refl].
    constructor. apply (IHTy G1 x0 A0 G2 eq_refl v A' Hv Hd).
  - assert (Hlc := Ty_lc _ _ _ _ _ Hv).
    exists A. split; [|apply dist_refl].
    apply (Ty_fix (L `union` singleton x0)); auto.
    intros y Hy.
    assert (Hy1 : y `notin` L) by auto.
    assert (Hy2 : y <> x0) by auto.
    specialize (H0 y Hy1 ((y,A)::G1) x0 A0 G2 eq_refl v A' Hv Hd).
    simpl in H0. rewrite <- subst_exp_open_var; auto.
  - destruct (IHTy G1 x0 A0 G2 eq_refl v A' Hv Hd) as [T1' [HT1 Hd1]].
    destruct (Ty_wf _ _ _ _ _ H) as [W0 [_ [_ W1]]].
    eapply Ty_sub; eauto.
    eapply asub_trans; [|exact H0].
    apply dist_sub; auto.
Qed.

Lemma Ty_subst_exp_inf : forall D G e T, Ty D G e Inf T -> forall G1 x A G2, G = G1 ++ (x,A) :: G2 ->
  forall v A', Ty nil nil v Inf A' -> dist A A' ->
  exists T', Ty D (G1 ++ G2) (subst_exp x v e) Inf T' /\ dist T T'.
Proof.
  intros. exact (d5c_main _ _ _ _ _ H _ _ _ _ H0 _ _ H1 H2).
Qed.

Lemma Ty_subst_exp_chk : forall D G e T, Ty D G e Chk T -> forall G1 x A G2, G = G1 ++ (x,A) :: G2 ->
  forall v A', Ty nil nil v Inf A' -> dist A A' ->
  Ty D (G1 ++ G2) (subst_exp x v e) Chk T.
Proof.
  intros. exact (d5c_main _ _ _ _ _ H _ _ _ _ H0 _ _ H1 H2).
Qed.

(* ===== D5d ===== *)


Lemma d5d_disj_facts : forall D1 C B, disjoint D1 C B ->
  TWell D1 C /\ lc_typ C /\ (botLike B -> topLike D1 C).
Proof.
  intros D1 C B H.
  destruct (disj_wf _ _ _ H) as [_ [HC _]].
  split; [exact HC|].
  split; [eapply TWell_lc; eauto|].
  intro Hb. eapply disj_botLike; eauto.
Qed.

Lemma Ty_subst_typ : forall D G e d T, Ty D G e d T -> forall D2 X B D1, D = D2 ++ (X,B) :: D1 ->
  forall Cs, disjoint D1 Cs B ->
  Ty (subst_ctx X Cs D2 ++ D1) (subst_ctx X Cs G) (subst_exp_typ X Cs e) d (subst_typ X Cs T).
Proof.
  intros D G e d T H.
  induction H; intros D2 X0 B0 D1 Heq Cs HD; subst;
    destruct (d5d_disj_facts _ _ _ HD) as [HWC [HlcC HbotC]].
  - (* top *)
    simpl. constructor.
    + eapply TCWell_subst; eauto.
    + eapply CWell_subst; eauto.
    + apply subst_ctx_uniq; auto.
  - simpl. constructor.
    + eapply TCWell_subst; eauto.
    + eapply CWell_subst; eauto.
    + apply subst_ctx_uniq; auto.
  - simpl. constructor.
    + eapply TCWell_subst; eauto.
    + eapply CWell_subst; eauto.
    + apply subst_ctx_binds; auto.
    + apply subst_ctx_uniq; auto.
  - (* abs *)
    simpl.
    apply Ty_abs with (L := L).
    + eapply asub_subst; eauto.
    + intros x Hx.
      specialize (H1 x Hx D2 X0 B0 D1 eq_refl Cs HD).
      rewrite subst_ctx_cons in H1.
      rewrite subst_exp_typ_open_exp in H1. simpl in H1. exact H1.
  - (* app *)
    simpl. eapply Ty_app.
    + eapply IHTy1; [reflexivity|exact HD].
    + exact (appDist_subst _ _ X0 Cs H0 HlcC).
    + eapply IHTy2; [reflexivity|exact HD].
  - (* tabs *)
    simpl.
    apply Ty_tabs with (L := L `union` {{X0}}).
    + eapply CWell_subst; eauto.
    + intros Y HY.
      assert (HYL : Y `notin` L) by fsetdec.
      assert (HYX : Y <> X0) by fsetdec.
      specialize (H1 Y HYL ((Y,A)::D2) X0 B0 D1 eq_refl Cs HD).
      rewrite subst_ctx_cons in H1. simpl in H1.
      rewrite subst_exp_typ_open_typ_var in H1 by auto.
      rewrite subst_typ_open_var in H1 by auto.
      exact H1.
  - (* tapp *)
    rewrite subst_typ_open by auto.
    simpl. eapply Ty_tapp.
    + eapply IHTy; [reflexivity|exact HD].
    + exact (appDist_subst _ _ X0 Cs H0 HlcC).
    + eapply disj_subst; eauto.
  - (* proj *)
    simpl. eapply Ty_proj.
    + eapply IHTy; [reflexivity|exact HD].
    + exact (appDist_subst _ _ X0 Cs H0 HlcC).
  - simpl. constructor. eapply IHTy; [reflexivity|exact HD].
  - simpl. constructor; [eapply IHTy1 | eapply IHTy2]; [reflexivity|exact HD|reflexivity|exact HD].
  - simpl. constructor; [eapply IHTy1 | eapply IHTy2]; [reflexivity|exact HD|reflexivity|exact HD].
  - simpl. constructor. eapply IHTy; [reflexivity|exact HD].
  - (* fix *)
    simpl. apply Ty_fix with (L := L).
    intros x Hx.
    specialize (H0 x Hx D2 X0 B0 D1 eq_refl Cs HD).
    rewrite subst_ctx_cons in H0.
    rewrite subst_exp_typ_open_exp in H0. simpl in H0. exact H0.
  - (* sub *)
    eapply Ty_sub.
    + eapply IHTy; [reflexivity|exact HD].
    + eapply asub_subst; eauto.
Qed.

Lemma d5d_lc_forall_inv : forall A B, lc_typ (t_forall A B) -> lc_typ A.
Proof. intros A B H. inversion H; auto. Qed.

Lemma Ty_chk_tabs_inst : forall D G e T C1 C2, Ty D G (e_tabs e) Chk T -> appDist T (t_forall C1 C2) ->
  forall Cc, disjoint D Cc C1 ->
  Ty D G (open_exp_wrt_typ e Cc) Chk (open_typ_wrt_typ C2 Cc).
Proof.
  intros D G e T C1 C2 H.
  remember (e_tabs e) as ee eqn:Hee.
  remember Chk as d eqn:Hd.
  revert e C1 C2 Hee Hd.
  induction H; intros e0 C1' C2' Hee Hd HA Cc HD; try discriminate.
  - (* tabs *)
    inversion Hee; subst; clear Hee. inversion Hd; subst; clear Hd.
    assert (Hlc : lc_typ (t_forall A B)).
    { destruct (Ty_wf _ _ _ _ _ (Ty_tabs L D G e0 A B H H0)) as [_ [_ [_ Hw]]].
      eapply TWell_lc; eauto. }
    destruct (appDist_forall_det _ _ _ _ _ HA (AD_refl _ Hlc)) as [E1 E2].
    subst C1' C2'.
    destruct (disj_wf _ _ _ HD) as [_ [HWC _]].
    pose proof (TWell_lc _ _ HWC) as HlcC.
    destruct (Ty_wf _ _ _ _ _ (Ty_tabs L D G e0 A B H H0)) as [HT [_ [_ _]]].
    pick fresh X for (L `union` dom D `union` fv_tvar_exp e0 `union` fv_typ B).
    pose proof (H0 X ltac:(auto)) as Hx1.
    pose proof (Ty_subst_typ _ _ _ _ _ Hx1 nil X A D eq_refl Cc HD) as Hx2.
    simpl in Hx2.
    rewrite (CWell_subst_ctx_fresh D G X Cc H ltac:(auto)) in Hx2.
    rewrite <- subst_exp_typ_intro in Hx2 by auto.
    rewrite <- subst_typ_intro in Hx2 by auto.
    exact Hx2.
  - (* inter *)
    inversion Hd; subst; clear Hd.
    destruct (appDist_forall_inv _ _ _ HA) as [E | [A1 [A2 [B1 [B2 [C3 [C4 [E1 [E2 [E3 [HA1 HA2]]]]]]]]]]].
    + discriminate.
    + inversion E1; subst; clear E1.
      destruct (appDist_lc _ _ HA1) as [_ Hl1].
      destruct (appDist_lc _ _ HA2) as [_ Hl2].
      apply d5d_lc_forall_inv in Hl1.
      apply d5d_lc_forall_inv in Hl2.
      destruct (disj_spl_r _ _ _ _ _ HD (Sp_and _ _ Hl1 Hl2)) as [HD1 HD2].
      unfold open_typ_wrt_typ. simpl.
      constructor.
      * eapply IHTy1; [reflexivity|reflexivity|exact HA1|exact HD1].
      * eapply IHTy2; [reflexivity|reflexivity|exact HA2|exact HD2].
  - (* sub *)
    exfalso. subst. eapply Ty_inf_tabs_false; eauto.
Qed.

(* ===== D5e ===== *)


Lemma d5e_main : forall n B, size_typ B <= n -> forall D G e, Ty D G e Chk B ->
  forall A, algo_sub D B A -> ord A -> ~ topLike D A -> Ty D G e Chk A.
Proof.
  induction n as [|n IH]; intros B Hsz D G e H A Hs Ho Hnt.
  - pose proof (size_typ_pos B). lia.
  - inversion H; subst.
    + (* Ty_abs *)
      match goal with H0 : algo_sub _ _ _, H1 : forall x, x \notin _ -> _ |- _ => rename H0 into Hb1; rename H1 into Hbody end.
      destruct (asub_arrow_inv _ _ _ _ Hs Ho) as [Htl | (T1 & T2 & -> & HT1 & HT2 & HoT2)].
      * exfalso; apply Hnt; exact Htl.
      * simpl in Hsz.
        eapply Ty_abs with (L := L).
        -- eapply asub_trans; [exact HT1|exact Hb1].
        -- intros x Hx.
           refine (IH _ _ _ _ _ (Hbody x Hx) _ HT2 HoT2 _); [lia|].
           intro Htl. apply Hnt. apply TL_arrow; [|exact Htl].
           destruct (asub_wf _ _ _ HT1) as (_ & HW & _). exact HW.
    + (* Ty_tabs *)
      match goal with H0 : CWell _ _, H1 : forall X, X \notin _ -> _ |- _ => rename H0 into Hcw; rename H1 into Hbody end.
      destruct (asub_all_inv _ _ _ _ Hs Ho) as [Htl | (T1 & T2 & L' & -> & HT1 & HT2)].
      * exfalso; apply Hnt; exact Htl.
      * simpl in Hsz.
        pose (L2 := L `union` L' `union` dom D `union` fv_typ T2).
        eapply Ty_tabs with (L := L2); [exact Hcw|].
        intros X HX.
        assert (HXL : X `notin` L) by fsetdec.
        assert (HXL' : X `notin` L') by fsetdec.
        assert (HXD : X `notin` dom D) by fsetdec.
        assert (HXT : X `notin` fv_typ T2) by fsetdec.
        destruct (HT2 X HXL') as [Hsub Hord].
        pose proof (Hbody X HXL) as Hb.
        assert (Hn : Ty ((X,T1) :: D) G (open_exp_wrt_typ e0 (t_tvar_f X)) Chk (open_typ_wrt_typ B0 (t_tvar_f X))).
        { change ((X,T1) :: D) with (nil ++ (X,T1) :: D).
          eapply Ty_narrow; [exact Hb | exact HT1]. }
        refine (IH _ _ _ _ _ Hn _ Hsub Hord _).
        -- rewrite size_open_var. lia.
        -- intro Htl. apply Hnt. eapply topLike_forall_intro; [exact HXD|exact HXT|exact Htl].
    + (* Ty_rcd *)
      destruct (asub_rcd_inv _ _ _ _ Hs Ho) as [Htl | (T1 & -> & HT1 & HoT1)].
      * exfalso; apply Hnt; exact Htl.
      * simpl in Hsz.
        apply Ty_rcd. refine (IH _ _ _ _ _ _ _ HT1 HoT1 _); [lia|eassumption|].  
        intro Htl. apply Hnt. apply TL_rcd; exact Htl.
    + (* Ty_inter *)
      simpl in Hsz.
      destruct (asub_and_inv _ _ _ _ Hs Ho) as [Htl | [Hs1 | Hs2]].
      * exfalso; apply Hnt; exact Htl.
      * refine (IH _ _ _ _ _ _ _ Hs1 Ho Hnt); [lia|eassumption].
      * refine (IH _ _ _ _ _ _ _ Hs2 Ho Hnt); [lia|eassumption].
    + (* Ty_sub *)
      match goal with Hi : Ty _ _ _ Inf ?A0, Hb : algo_sub _ ?A0 _ |- _ => apply (Ty_sub _ _ _ _ A0 Hi); eapply asub_trans; [exact Hb|exact Hs] end.
Qed.

Lemma Ty_chk_subsumption : forall D G e B, Ty D G e Chk B -> forall A, algo_sub D B A -> ord A ->
  ~ topLike D A -> Ty D G e Chk A.
Proof.
  intros. eapply d5e_main; [apply le_n|eassumption|eassumption|eassumption|eassumption].
Qed.

Lemma Ty_chk_prevalue : forall D G v A, Ty D G v Chk A -> prevalue v ->
  exists B, Ty D G v Inf B /\ algo_sub D B A.
Proof.
  intros D G v A H. remember Chk as d eqn:Hd.
  induction H; intros Hp; try discriminate Hd.
  - (* Ty_abs *) inversion Hp.
  - (* Ty_tabs *) inversion Hp.
  - (* Ty_rcd *) inversion Hp.
  - (* Ty_inter *)
    destruct (IHTy1 Hd Hp) as (B1 & HB1 & Hs1).
    destruct (IHTy2 Hd Hp) as (B2 & HB2 & Hs2).
    pose proof (Ty_inf_unique _ _ _ _ _ HB1 HB2) as ->.
    exists B2. split; [exact HB2|].
    destruct (Ty_wf _ _ _ _ _ H) as (_ & _ & _ & HW1).
    destruct (Ty_wf _ _ _ _ _ H0) as (_ & _ & _ & HW2).
    eapply S_and; [|exact Hs1|exact Hs2].
    apply Sp_and; eapply TWell_lc; eassumption.
  - exists A. split; assumption.
Qed.

(* ===== D6a ===== *)

Lemma d6a_PV_merge_inv : forall u1 u2, prevalue (e_merge u1 u2) -> prevalue u1 /\ prevalue u2.
Proof. intros u1 u2 H; inversion H; subst; auto. Qed.

Lemma d6a_Ty_merge_inv : forall e1 e2 B, Ty nil nil (e_merge e1 e2) Inf B ->
  exists B1 B2, B = t_and B1 B2 /\ Ty nil nil e1 Inf B1 /\ Ty nil nil e2 Inf B2.
Proof. intros e1 e2 B H; inversion H; subst; eauto. Qed.

Lemma d6a_Ty_lit_inv : forall i B, Ty nil nil (e_lit i) Inf B -> B = t_int.
Proof. intros i B H; inversion H; subst; auto. Qed.

Lemma d6a_Ty_top_inv : forall B, Ty nil nil e_top Inf B -> B = t_top.
Proof. intros B H; inversion H; subst; auto. Qed.

Lemma d6a_topLike_arrow_inv : forall D A B, topLike D (t_arrow A B) -> TWell D A /\ topLike D B.
Proof. intros D A B H; inversion H; subst; auto. Qed.

Lemma d6a_topLike_rcd_inv : forall D l B, topLike D (t_rcd l B) -> topLike D B.
Proof. intros D l B H; inversion H; subst; auto. Qed.

Lemma d6a_ord_arrow_inv : forall A B, ord (t_arrow A B) -> ord B.
Proof. intros A B H; inversion H; subst; auto. Qed.

Lemma d6a_ord_rcd_inv : forall l B, ord (t_rcd l B) -> ord B.
Proof. intros l B H; inversion H; subst; auto. Qed.

Lemma d6a_cast_top : forall v, lc_exp v -> forall A, ord A -> topLike nil A ->
  exists v', casting v A v'.
Proof.
  intros v Hv A HO HL.
  inversion HO; subst.
  - inversion HL; subst. match goal with H : binds _ _ nil |- _ => inversion H end.
  - eauto using Cast_top.
  - inversion HL.
  - inversion HL.
  - eexists. apply Cast_topArrow; auto.
  - eexists. apply Cast_topAll; auto.
  - eexists. apply Cast_topRcd; auto.
Qed.

Lemma cast_sub : forall v B, Ty nil nil v Inf B -> prevalue v -> forall A v', casting v A v' ->
  algo_sub nil B A.
Proof.
  intros v B HT HP A v' HC. revert B HT HP.
  induction HC; intros B0 HT HP.
  - rewrite (d6a_Ty_lit_inv _ _ HT). apply S_int. constructor.
  - apply sub_top_gen; [ | constructor; constructor ]. apply Ty_wf in HT; tauto.
  - apply sub_top_gen; [ | assumption ]. apply Ty_wf in HT; tauto.
  - apply sub_top_gen; [ | assumption ]. apply Ty_wf in HT; tauto.
  - apply sub_top_gen; [ | assumption ]. apply Ty_wf in HT; tauto.
  - apply Ty_inf_anno_inv in HT. destruct HT as [-> _]. assumption.
  - destruct (d6a_Ty_merge_inv _ _ _ HT) as (B1 & B2 & -> & H1 & H2).
    destruct (d6a_PV_merge_inv _ _ HP) as [P1 P2].
    apply sub_andl_gen; [ | eapply IHHC; eauto ].
    apply Ty_wf in H2; tauto.
  - destruct (d6a_Ty_merge_inv _ _ _ HT) as (B1 & B2 & -> & H1 & H2).
    destruct (d6a_PV_merge_inv _ _ HP) as [P1 P2].
    apply sub_andr_gen; [ | eapply IHHC; eauto ].
    apply Ty_wf in H1; tauto.
  - eapply S_and; eauto.
Qed.

Lemma d6a_Ty_top_chk : forall D G A, TCWell D -> CWell D G -> uniq G -> ord A -> topLike D A ->
  Ty D G e_top Chk A.
Proof.
  intros D G A H1 H2 H3 H4 H5.
  eapply Ty_sub; [ apply Ty_top; auto | ].
  apply S_top; auto. constructor.
Qed.

Lemma cast_typing : forall v B, Ty nil nil v Inf B -> prevalue v -> forall A v', casting v A v' ->
  exists A', Ty nil nil v' Inf A' /\ dist A A'.
Proof.
  intros v B HT HP A v' HC. revert B HT HP.
  induction HC; intros B0 HT HP.
  - exists t_int. split; [ apply Ty_lit; auto using TCW_empty, CW_empty | apply dist_refl ].
  - exists t_top. split; [ apply Ty_top; auto using TCW_empty, CW_empty | apply dist_refl ].
  - exists (t_arrow A1 A2). split; [ | apply dist_refl ].
    destruct (d6a_topLike_arrow_inv _ _ _ H1) as [HW HL].
    apply Ty_anno.
    eapply Ty_abs with (L := {}).
    + apply S_top; [ assumption | constructor | constructor; constructor ].
    + intros y Hy. simpl.
      apply d6a_Ty_top_chk.
      * apply TCW_empty.
      * constructor; [ constructor | constructor ].
      * solve_uniq.
      * apply d6a_ord_arrow_inv in H0. assumption.
      * assumption.
  - exists (t_forall A1 A2). split; [ | apply dist_refl ].
    apply Ty_anno.
    eapply Ty_tabs with (L := {}).
    + constructor.
    + intros X HX. simpl.
      pose proof (topLike_forall_inv _ _ _ H1 X ltac:(simpl; auto)) as HL.
      pose proof (topLike_TCWell _ _ HL) as HTC.
      apply d6a_Ty_top_chk; [ assumption | constructor | constructor | | assumption ].
      destruct (ord_forall_inv _ _ H0) as [_ HO]. apply HO.
  - exists (t_rcd l A). split; [ | apply dist_refl ].
    apply Ty_anno. apply Ty_rcd. simpl.
    apply d6a_Ty_top_chk; [ apply TCW_empty | constructor | constructor | | ].
    + apply d6a_ord_rcd_inv in H0. assumption.
    + apply d6a_topLike_rcd_inv in H1. assumption.
  - apply Ty_inf_anno_inv in HT. destruct HT as [-> HT].
    exists B. split; [ | apply dist_refl ].
    apply Ty_anno.
    eapply Ty_chk_subsumption; [ exact HT | exact H2 | exact H0 | ].
    inversion H1; assumption.
  - destruct (d6a_Ty_merge_inv _ _ _ HT) as (B1 & B2 & -> & H1 & H2).
    destruct (d6a_PV_merge_inv _ _ HP) as [P1 P2].
    destruct (IHHC _ H1 P1) as (A' & ? & ?). eauto.
  - destruct (d6a_Ty_merge_inv _ _ _ HT) as (B1 & B2 & -> & H1 & H2).
    destruct (d6a_PV_merge_inv _ _ HP) as [P1 P2].
    destruct (IHHC _ H2 P2) as (A' & ? & ?). eauto.
  - destruct (IHHC1 _ HT HP) as (A1 & ? & ?).
    destruct (IHHC2 _ HT HP) as (A2 & ? & ?).
    exists (t_and A1 A2). split.
    + apply Ty_merge; auto.
    + eapply dist_spl; eauto.
Qed.

Lemma d6a_cast_ord : forall v, prevalue v -> forall T B, ord T ->
  Ty nil nil v Inf B -> algo_sub nil B T -> exists v', casting v T v'.
Proof.
  intros v HP. induction HP; intros T B HO HT HS.
  all: destruct (topLike_dec nil T TCW_empty) as [HL | HNL];
    [ apply asub_wf in HS; tauto
    | eapply d6a_cast_top; [ eapply Ty_lc; eauto | auto | auto ]
    | ].
  - rewrite (d6a_Ty_lit_inv _ _ HT) in HS.
    rewrite (asub_int_inv _ _ HS HO HNL). eauto using Cast_int.
  - rewrite (d6a_Ty_top_inv _ HT) in HS.
    apply asub_top_inv in HS; [ contradiction | assumption ].
  - apply Ty_inf_anno_inv in HT. destruct HT as [-> _].
    eexists. apply Cast_anno; auto.
    constructor; [ constructor | | assumption ].
    apply asub_wf in HS; tauto.
  - destruct (d6a_Ty_merge_inv _ _ _ HT) as (B1 & B2 & -> & H1 & H2).
    destruct (asub_and_inv _ _ _ _ HS HO) as [HL | [HS1 | HS2]].
    + contradiction.
    + destruct (IHHP1 _ _ HO H1 HS1) as [v' Hc].
      exists v'. apply Cast_mergel; auto. eapply Ty_lc; eauto.
    + destruct (IHHP2 _ _ HO H2 HS2) as [v' Hc].
      exists v'. apply Cast_merger; auto. eapply Ty_lc; eauto.
Qed.

Lemma d6a_cast_exists : forall n A, size_typ A <= n -> forall v B,
  Ty nil nil v Inf B -> prevalue v -> algo_sub nil B A -> exists v', casting v A v'.
Proof.
  induction n as [n IH] using lt_wf_ind.
  intros A Hsz v B HT HP HS.
  destruct (asub_ord_or_spl _ _ _ HS) as [HO | (A1 & A2 & Hs)].
  - eapply d6a_cast_ord; eauto.
  - destruct (asub_spl_inv _ _ _ _ _ HS Hs) as [HS1 HS2].
    destruct (spl_size _ _ _ Hs) as [Z1 Z2].
    destruct n as [|n]; [ pose proof (size_typ_pos A); lia | ].
    destruct (IH n ltac:(lia) A1 ltac:(lia) v B HT HP HS1) as [v1 ?].
    destruct (IH n ltac:(lia) A2 ltac:(lia) v B HT HP HS2) as [v2 ?].
    eexists. eapply Cast_and; eauto.
Qed.

Lemma cast_exists : forall v B, Ty nil nil v Inf B -> prevalue v -> forall A, algo_sub nil B A ->
  exists v', casting v A v'.
Proof.
  intros v B HT HP A HS. eapply d6a_cast_exists; eauto.
Qed.

(* ===== D6b ===== *)


Lemma d6b_wrapping_exists_aux : forall n A, size_typ A <= n -> TWell nil A ->
  forall e, lc_exp e -> exists e', wrapping e A e'.
Proof.
  induction n; intros A Hsz HW e Hlc.
  - destruct A; simpl in Hsz; lia.
  - pose proof (TWell_lc _ _ HW) as Hl.
    destruct (ord_or_spl A Hl) as [Ho | (B & C & Hs)].
    + destruct (topLike_dec nil A TCW_empty HW) as [Ht | Hnt].
      * inversion Ho; subst.
        -- inversion HW; subst. match goal with Hb : binds _ _ nil |- _ => inversion Hb end.
        -- exists e_top. apply EW_top; auto.
        -- inversion Ht.
        -- inversion Ht.
        -- eexists. apply EW_topArrow; auto.
        -- eexists. eapply EW_topAll; eauto.
        -- eexists. apply EW_topRcd; auto.
      * exists (e_anno e A). apply EW_anno; auto.
        apply NTL; auto. constructor.
    + pose proof (spl_size _ _ _ Hs) as [H1 H2].
      destruct (spl_twell _ _ _ nil Hs HW) as [HB HC].
      destruct (IHn B ltac:(lia) HB e Hlc) as [e1 W1].
      destruct (IHn C ltac:(lia) HC e Hlc) as [e2 W2].
      exists (e_merge e1 e2). eapply EW_and; eauto.
Qed.

Lemma wrapping_exists : forall e A, lc_exp e -> TWell nil A -> exists e', wrapping e A e'.
Proof.
  intros e A Hlc HW. eapply d6b_wrapping_exists_aux; eauto.
Qed.

Lemma wrapping_typing : forall e B, Ty nil nil e Chk B -> forall A, algo_sub nil B A ->
  forall e', wrapping e A e' -> exists A', Ty nil nil e' Inf A' /\ dist A A'.
Proof.
  intros e B HT A Hs e' Hw. revert B HT Hs.
  induction Hw; intros B0 HT Hs.
  - exists t_top. split; [apply Ty_top; constructor | apply dist_refl].
  - exists (t_arrow A1 A2). split; [|apply dist_refl].
    assert (HW1 : TWell nil A1) by (inversion H1; auto).
    assert (HO2 : ord A2) by (inversion H0; auto).
    assert (HL2 : topLike nil A2) by (inversion H1; auto).
    apply Ty_anno.
    eapply Ty_abs with (L := empty).
    + apply S_top; auto using TW_top, O_top, TL_top, TCW_empty.
    + intros x Hx. simpl. eapply Ty_sub.
      * apply Ty_top; [constructor | | ].
        -- constructor; [constructor | constructor].
        -- constructor; [constructor | ]. simpl; auto.
      * apply S_top; auto using TW_top.
  - exists (t_forall A1 A2). split; [|apply dist_refl].
    pose proof (ord_forall_inv _ _ H0) as [HL HO].
    pose proof (topLike_TWell _ _ H1) as HW.
    assert (HW1 : TWell nil A1) by (inversion HW; auto).
    apply Ty_anno.
    eapply Ty_tabs with (L := empty).
    + constructor.
    + intros X HX. simpl.
      pose proof (topLike_forall_inv _ _ _ H1 X ltac:(simpl; auto)) as HTL.
      pose proof (topLike_TCWell _ _ HTL) as HTC.
      eapply Ty_sub.
      * apply Ty_top; [exact HTC | constructor | constructor].
      * apply S_top; auto using TW_top.
  - exists (t_rcd l A). split; [|apply dist_refl].
    assert (HO : ord A) by (inversion H0; auto).
    assert (HL : topLike nil A) by (inversion H1; auto).
    apply Ty_anno. apply Ty_rcd. eapply Ty_sub.
    + apply Ty_top; constructor.
    + apply S_top; auto using TW_top.
  - exists A. split; [|apply dist_refl].
    apply Ty_anno.
    inversion H1; subst.
    eapply Ty_chk_subsumption; eauto.
  - destruct (asub_spl_inv _ _ _ _ _ Hs H) as [Hs1 Hs2].
    destruct (IHHw1 _ HT Hs1) as (A1 & T1 & D1).
    destruct (IHHw2 _ HT Hs2) as (A2 & T2 & D2).
    exists (t_and A1 A2). split.
    + apply Ty_merge; auto.
    + eapply dist_spl; eauto.
Qed.

(* ===== D6c ===== *)

Lemma papp_exists_exp : forall v A, value v -> Ty nil nil v Inf A -> forall B C, appDist A (t_arrow B C) ->
  forall e, lc_exp e -> exists e', papp v (arg_exp e) e'.
Proof.
  intros v A Hv. revert A.
  induction Hv; intros A0 HT B0 C0 HA e0 He.
  - inversion HT; subst. exfalso. eapply appDist_top_arrow; eauto.
  - inversion HT; subst. exfalso. eapply appDist_int_arrow; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    pose proof (Ty_chk_abs_wf _ _ _ _ _ HT) as HW.
    destruct (wrapping_exists e0 A He HW) as [e2' Hw].
    eexists. eapply PApp_abs; eauto.
  - exfalso. eapply Ty_inf_abs_false; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    exfalso. eapply Ty_chk_tabs_not_arrow; eauto.
  - exfalso. eapply Ty_inf_tabs_false; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    exfalso. eapply Ty_chk_rcd_not_arrow; eauto.
  - exfalso. eapply Ty_inf_rcd_false; eauto.
  - inversion HT; subst.
    destruct (appDist_arrow_inv _ _ _ HA) as [H | (A1' & A2' & B1 & B2 & C1 & C2 & H1 & K2 & K3 & K4 & K5)].
    + discriminate.
    + inversion H1; subst.
      edestruct IHHv1 as [e1 ?]; try solve [eauto].
      edestruct IHHv2 as [e2 ?]; try solve [eauto].
      eexists. apply PApp_merge; eauto.
Qed.

Lemma papp_exists_la : forall v A, value v -> Ty nil nil v Inf A -> forall l C, appDist A (t_rcd l C) ->
  exists e', papp v (arg_la l) e'.
Proof.
  intros v A Hv. revert A.
  induction Hv; intros A0 HT l0 C0 HA.
  - inversion HT; subst. exfalso. inversion HA; discriminate.
  - inversion HT; subst. exfalso. inversion HA; discriminate.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    exfalso. eapply Ty_chk_abs_not_rcd; eauto.
  - exfalso. eapply Ty_inf_abs_false; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    exfalso. eapply Ty_chk_tabs_not_rcd; eauto.
  - exfalso. eapply Ty_inf_tabs_false; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    destruct (Ty_chk_rcd_inv _ _ _ _ _ _ _ HT HA) as [? _]; subst.
    eexists. eapply PApp_proj; eauto.
  - exfalso. eapply Ty_inf_rcd_false; eauto.
  - inversion HT; subst.
    destruct (appDist_rcd_inv _ _ _ HA) as [H | (A1' & A2' & C1 & C2 & K1 & K2 & K3 & K4)].
    + discriminate.
    + inversion K1; subst.
      edestruct IHHv1 as [e1 ?]; try solve [eauto].
      edestruct IHHv2 as [e2 ?]; try solve [eauto].
      eexists. apply PApp_merge; eauto.
Qed.

Lemma papp_exists_ty : forall v A, value v -> Ty nil nil v Inf A -> forall B1 B2, appDist A (t_forall B1 B2) ->
  forall A0, lc_typ A0 -> exists e', papp v (arg_typ A0) e'.
Proof.
  intros v A Hv. revert A.
  induction Hv; intros A1 HT B1 B2 HA A0 HL.
  - inversion HT; subst. exfalso. inversion HA; discriminate.
  - inversion HT; subst. exfalso. inversion HA; discriminate.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    exfalso. eapply Ty_chk_abs_not_forall; eauto.
  - exfalso. eapply Ty_inf_abs_false; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    eexists. eapply PApp_tabs; eauto.
  - exfalso. eapply Ty_inf_tabs_false; eauto.
  - apply Ty_inf_anno_inv in HT as [? HT]; subst.
    exfalso. eapply Ty_chk_rcd_not_forall; eauto.
  - exfalso. eapply Ty_inf_rcd_false; eauto.
  - inversion HT; subst.
    destruct (appDist_forall_inv _ _ _ HA) as [H | (A1' & A2' & B1' & B2' & C1 & C2 & H1 & K2 & K3 & K4 & K5)].
    + discriminate.
    + inversion H1; subst.
      edestruct IHHv1 as [e1 ?]; try solve [eauto].
      edestruct IHHv2 as [e2 ?]; try solve [eauto].
      eexists. apply PApp_merge; eauto.
Qed.

(* ===== D6d ===== *)

Lemma papp_typing_exp : forall v A, value v -> Ty nil nil v Inf A -> forall B C, appDist A (t_arrow B C) ->
  forall e, Ty nil nil e Chk B -> forall e', papp v (arg_exp e) e' -> Ty nil nil e' Inf C.
Proof.
  intros v A Hv Hty B C Had e He e' Hp.
  revert A Hv Hty B C Had He.
  remember (arg_exp e) as ar eqn:Har.
  induction Hp; intros A0 Hv Hty B0 C0 Had He; try discriminate.
  - (* abs *)
    inversion Har; subst.
    apply Ty_inf_anno_inv in Hty. destruct Hty as [-> Hchk].
    destruct (appDist_arrow_det _ _ _ _ _ H0 Had) as [-> ->].
    destruct (Ty_chk_abs_inv _ _ _ _ _ _ _ Hchk H0) as [Hsub [L HL]].
    destruct (wrapping_typing _ _ He _ Hsub _ H1) as [A' [Hw Hd]].
    pick fresh x for (L `union` fv_exp e1).
    assert (Hx : x `notin` L) by auto.
    specialize (HL x Hx).
    pose proof (Ty_subst_exp_chk _ _ _ _ HL nil x _ nil eq_refl _ _ Hw Hd) as Hs.
    simpl in Hs.
    rewrite <- subst_exp_intro in Hs; auto.
    + apply Ty_anno. exact Hs.
    + eapply Ty_lc; eauto.
  - (* merge *)
    inversion Hty; subst.
    inversion Hv; subst.
    destruct (appDist_arrow_inv _ _ _ Had) as [Heq | [A1 [A2 [B1 [B2 [C1 [C2 [K1 [K2 [K3 [K4 K5]]]]]]]]]]].
    + discriminate.
    + injection K1 as E1 E2; subst; subst.
      apply Ty_chk_and_inv in He. destruct He as [He1 He2].
      apply Ty_merge.
      * refine (IHHp1 eq_refl _ _ _ _ _ K4 _); eauto.
      * refine (IHHp2 eq_refl _ _ _ _ _ K5 _); eauto.
Qed.

Lemma papp_typing_la : forall v A, value v -> Ty nil nil v Inf A -> forall l C, appDist A (t_rcd l C) ->
  forall e', papp v (arg_la l) e' -> Ty nil nil e' Inf C.
Proof.
  intros v A Hv Hty l C Had e' Hp.
  revert A Hv Hty C Had.
  remember (arg_la l) as ar eqn:Har.
  induction Hp; intros A0 Hv Hty C0 Had; try discriminate.
  - (* proj *)
    inversion Har; subst.
    apply Ty_inf_anno_inv in Hty. destruct Hty as [-> Hchk].
    destruct (appDist_rcd_det _ _ _ _ _ H0 Had) as [_ ->].
    destruct (Ty_chk_rcd_inv _ _ _ _ _ _ _ Hchk H0) as [_ Hc].
    apply Ty_anno. exact Hc.
  - inversion Hty; subst.
    inversion Hv; subst.
    destruct (appDist_rcd_inv _ _ _ Had) as [Heq | [A1 [A2 [C1 [C2 [K1 [K2 [K4 K5]]]]]]]].
    + discriminate.
    + injection K1 as E1 E2; subst; subst.
      apply Ty_merge.
      * eapply IHHp1; eauto.
      * eapply IHHp2; eauto.
Qed.

Lemma papp_typing_ty : forall v A, value v -> Ty nil nil v Inf A -> forall B1 B2, appDist A (t_forall B1 B2) ->
  forall A0, disjoint nil A0 B1 -> forall e', papp v (arg_typ A0) e' ->
  Ty nil nil e' Inf (open_typ_wrt_typ B2 A0).
Proof.
  intros v A Hv Hty B1 B2 Had A0 Hd e' Hp.
  revert A Hv Hty B1 B2 Had Hd.
  remember (arg_typ A0) as ar eqn:Har.
  induction Hp; intros A1 Hv Hty D1 D2 Had Hd; try discriminate.
  - (* tabs *)
    inversion Har; subst.
    apply Ty_inf_anno_inv in Hty. destruct Hty as [-> Hchk].
    destruct (appDist_forall_det _ _ _ _ _ H1 Had) as [-> ->].
    pose proof (Ty_chk_tabs_inst _ _ _ _ _ _ Hchk H1 _ Hd) as Hc.
    apply Ty_anno. exact Hc.
  - inversion Hty; subst.
    inversion Hv; subst.
    destruct (appDist_forall_inv _ _ _ Had) as [Heq | [A1' [A2' [B1 [B2 [C1 [C2 [K1 [K2 [K3 [K4 K5]]]]]]]]]]].
    + discriminate.
    + injection K1 as E1 E2; subst; subst.
      destruct (disj_wf _ _ _ Hd) as [_ [_ Hw]].
      apply TWell_lc in Hw. inversion Hw; subst.
      assert (Hsp : spl (t_and B1 B2) B1 B2) by (apply Sp_and; auto).
      destruct (disj_spl_r _ _ _ _ _ Hd Hsp) as [Hd1 Hd2].
      simpl.
      apply Ty_merge.
      * refine (IHHp1 eq_refl _ _ _ _ _ K4 _); eauto.
      * refine (IHHp2 eq_refl _ _ _ _ _ K5 _); eauto.
Qed.

(* ===== D7a ===== *)


Lemma d7a_chk_value : forall D G e d A, Ty D G e d A -> d = Chk -> value e ->
  (exists A0 e1, e = e_abs A0 e1) \/ (exists e1, e = e_tabs e1) \/ (exists l e1, e = e_rcd l e1) \/ prevalue e.
Proof.
  induction 1; intros Hd Hv; try discriminate.
  - left. eauto.
  - right; left. eauto.
  - right; right; left. eauto.
  - eapply IHTy1; auto.
  - right; right; right. eapply Ty_inf_value_prevalue; eauto.
Qed.

Lemma d7a_progress : forall D G e d A, Ty D G e d A -> D = nil -> G = nil ->
  value e \/ exists e', step e e'.
Proof.
  induction 1; intros HD HG; subst.
  - left. constructor.
  - left. constructor.
  - inversion H1.
  - (* abs *)
    left.
    pose proof (Ty_lc _ _ _ _ _ (Ty_abs L nil nil A e B1 B2 H H0)) as Hlc.
    pose proof (Ty_chk_abs_wf _ _ _ _ _ (Ty_abs L nil nil A e B1 B2 H H0)) as Hw.
    apply TWell_lc in Hw. constructor; auto.
  - (* app *)
    destruct (IHTy1 eq_refl eq_refl) as [Hv | [e1' Hs]].
    + right. pose proof (Ty_lc _ _ _ _ _ H1) as Hlc2.
      destruct (papp_exists_exp e1 A Hv H _ _ H0 e2 Hlc2) as [e' Hp].
      exists e'. apply Step_papp; auto.
    + right. pose proof (Ty_lc _ _ _ _ _ H1) as Hlc2.
      exists (e_app e1' e2). apply Step_appl; auto.
  - (* tabs *)
    left. pose proof (Ty_lc _ _ _ _ _ (Ty_tabs L nil nil e A B H H0)) as Hlc.
    constructor; auto.
  - (* tapp *)
    right. destruct (disj_wf _ _ _ H1) as [_ [Hw _]]. apply TWell_lc in Hw.
    destruct (IHTy eq_refl eq_refl) as [Hv | [e1' Hs]].
    + destruct (papp_exists_ty e B Hv H _ _ H0 A Hw) as [e' Hp].
      exists e'. apply Step_ptapp; auto.
    + exists (e_tapp e1' A). apply Step_tapp; auto.
  - (* proj *)
    right. destruct (IHTy eq_refl eq_refl) as [Hv | [e1' Hs]].
    + destruct (papp_exists_la e A Hv H _ _ H0) as [e' Hp].
      exists e'. apply Step_pproj; auto.
    + exists (e_proj e1' l). apply Step_proj; auto.
  - (* rcd *)
    left. pose proof (Ty_lc _ _ _ _ _ H) as Hlc. constructor; auto.
  - (* merge *)
    destruct (IHTy1 eq_refl eq_refl) as [Hv1 | [e1' Hs1]];
    destruct (IHTy2 eq_refl eq_refl) as [Hv2 | [e2' Hs2]].
    + left. constructor; auto.
    + right. exists (e_merge e1 e2'). apply Step_merger; auto.
    + right. exists (e_merge e1' e2). apply Step_mergel; auto.
    + right. exists (e_merge e1' e2'). apply Step_merge; auto.
  - (* inter *)
    eapply IHTy1; auto.
  - (* anno *)
    pose proof (Ty_anno nil nil e A H) as Hwhole.
    destruct (Ty_wf _ _ _ _ _ Hwhole) as [_ [_ [_ Hw]]]. apply TWell_lc in Hw.
    pose proof (Ty_lc _ _ _ _ _ H) as Hlce.
    destruct (IHTy eq_refl eq_refl) as [Hv | [e' Hs]].
    + destruct (d7a_chk_value _ _ _ _ _ H eq_refl Hv) as [[A0 [e1 ->]] | [[e1 ->] | [[l [e1 ->]] | Hpv]]].
      * left. pose proof (Ty_chk_abs_wf _ _ _ _ _ H) as Hw0. apply TWell_lc in Hw0.
        constructor; auto.
      * left. constructor; auto.
      * left. inversion Hlce; subst. constructor; auto.
      * right. destruct (Ty_chk_prevalue _ _ _ _ H Hpv) as [B [HB HBA]].
        destruct (cast_exists e B HB Hpv A HBA) as [v' Hc].
        exists v'. apply Step_annov; auto.
    + right. exists (e_anno e' A). apply Step_anno; auto.
  - (* fix *)
    right. pose proof (Ty_fix L nil nil A e H) as Hwhole.
    destruct (Ty_wf _ _ _ _ _ Hwhole) as [_ [_ [_ Hw]]]. apply TWell_lc in Hw.
    pose proof (Ty_lc _ _ _ _ _ Hwhole) as Hlc.
    eexists. apply Step_fix; auto.
  - (* sub *)
    eapply IHTy; auto.
Qed.

Lemma progress_inf : forall e A, Ty nil nil e Inf A -> value e \/ exists e', step e e'.
Proof. intros. eapply d7a_progress; eauto. Qed.
Lemma progress_chk : forall e A, Ty nil nil e Chk A -> value e \/ exists e', step e e'.
Proof. intros. eapply d7a_progress; eauto. Qed.

(* ===== D7b ===== *)

Lemma d7b_chk_gen : forall D G e d A, Ty D G e d A -> forall e', step e e' ->
  (forall A, Ty nil nil e Inf A -> exists A', Ty nil nil e' Inf A' /\ dist A A') ->
  D = nil -> G = nil -> d = Chk -> Ty D G e' Chk A.
Proof.
  intros D G e d A H.
  induction H; intros e' Hs HI HD HG Hd; try discriminate; subst.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs.
  - apply Ty_inter; auto.
  - destruct (HI _ H) as [A' [H1 H2]].
    eapply Ty_sub; [exact H1|].
    eapply asub_trans; [|exact H0].
    destruct (Ty_wf _ _ _ _ _ H) as [? [? [? ?]]].
    apply dist_sub; auto.
Qed.

Lemma d7b_chk_from_inf : forall e e', step e e' ->
  (forall A, Ty nil nil e Inf A -> exists A', Ty nil nil e' Inf A' /\ dist A A') ->
  forall A, Ty nil nil e Chk A -> Ty nil nil e' Chk A.
Proof.
  intros. eapply d7b_chk_gen; eauto.
Qed.

Lemma d7b_inf : forall e e', step e e' ->
  forall A, Ty nil nil e Inf A -> exists A', Ty nil nil e' Inf A' /\ dist A A'.
Proof.
  intros e e' Hs. induction Hs; intros T HT.
  - (* papp *)
    inversion HT; subst.
    exists T. split; [|apply dist_refl].
    eapply papp_typing_exp; eauto.
  - inversion HT; subst.
    exists T. split; [|apply dist_refl].
    eapply papp_typing_la; eauto.
  - inversion HT; subst.
    eexists. split; [|apply dist_refl].
    eapply papp_typing_ty; eauto.
  - apply Ty_inf_anno_inv in HT. destruct HT as [-> HT].
    destruct (Ty_chk_prevalue _ _ _ _ HT H0) as [B [HB _]].
    eapply cast_typing; eauto.
  - inversion HT; subst.
    match goal with
    | [ H1 : Ty _ _ e1 Inf ?A1, H2 : appDist ?A1 _, H3 : Ty _ _ e2 Chk _ |- _ ] =>
      destruct (IHHs _ H1) as [A1' [HA1 HD]];
      destruct (appDist_dist_arrow _ _ _ _ HD H2) as [B' [C' [HAD [Hup Hdc]]]];
      exists C'; split; [|assumption];
      eapply Ty_app; [exact HA1|exact HAD|];
      eapply Ty_chk_up; [exact H3|exact Hup]
    end.
  - inversion HT; subst.
    match goal with
    | [ H1 : Ty _ _ e1 Inf ?A, H2 : Ty _ _ e2 Inf ?B |- _ ] =>
      destruct (IHHs1 _ H1) as [A1 [? ?]];
      destruct (IHHs2 _ H2) as [B1 [? ?]];
      exists (t_and A1 B1); split; [apply Ty_merge; auto|];
      destruct (Ty_wf _ _ _ _ _ H1) as [_ [_ [_ W1]]];
      destruct (Ty_wf _ _ _ _ _ H2) as [_ [_ [_ W2]]];
      eapply dist_spl; [|eauto|eauto];
      apply Sp_and; eapply TWell_lc; eauto
    end.
  - inversion HT; subst.
    match goal with
    | [ H1 : Ty _ _ e1 Inf ?A, H2 : Ty _ _ v2 Inf ?B |- _ ] =>
      destruct (IHHs _ H1) as [A1 [? ?]];
      exists (t_and A1 B); split; [apply Ty_merge; auto|];
      destruct (Ty_wf _ _ _ _ _ H1) as [_ [_ [_ W1]]];
      destruct (Ty_wf _ _ _ _ _ H2) as [_ [_ [_ W2]]];
      eapply dist_spl; [|eauto|apply dist_refl];
      apply Sp_and; eapply TWell_lc; eauto
    end.
  - inversion HT; subst.
    match goal with
    | [ H1 : Ty _ _ v1 Inf ?A, H2 : Ty _ _ e2 Inf ?B |- _ ] =>
      destruct (IHHs _ H2) as [A1 [? ?]];
      exists (t_and A A1); split; [apply Ty_merge; auto|];
      destruct (Ty_wf _ _ _ _ _ H1) as [_ [_ [_ W1]]];
      destruct (Ty_wf _ _ _ _ _ H2) as [_ [_ [_ W2]]];
      eapply dist_spl; [|apply dist_refl|eauto];
      apply Sp_and; eapply TWell_lc; eauto
    end.
  - apply Ty_inf_anno_inv in HT. destruct HT as [-> HT].
    exists A. split; [|apply dist_refl].
    apply Ty_anno. eapply d7b_chk_from_inf; eauto.
  - inversion HT; subst.
    exists T. split; [|apply dist_refl].
    pick fresh x for (L `union` fv_exp e).
    assert (Hx : Ty nil (nil ++ nil) (subst_exp x (e_fixpoint T e) (open_exp_wrt_exp e (e_var_f x))) Chk T).
    { eapply Ty_subst_exp_chk with (G1 := nil) (A := T) (A' := T); eauto using dist_refl. }
    simpl in Hx.
    rewrite <- subst_exp_intro in Hx; [|auto|assumption].
    apply Ty_anno. exact Hx.
  - inversion HT; subst.
    match goal with
    | [ H1 : Ty _ _ e Inf ?A, H2 : appDist ?A _ |- _ ] =>
      destruct (IHHs _ H1) as [A1 [HA1 HDd]];
      destruct (appDist_dist_rcd _ _ _ _ HDd H2) as [C' [? ?]];
      exists C'; split; [|assumption];
      eapply Ty_proj; eauto
    end.
  - inversion HT; subst.
    match goal with
    | [ H1 : Ty _ _ e Inf ?B0, H2 : appDist ?B0 _, H3 : disjoint _ _ _ |- _ ] =>
      destruct (IHHs _ H1) as [A1 [HA1 HDd]];
      destruct (appDist_dist_forall _ _ _ _ HDd H2) as [B' [C' [HAD [Hup HH]]]];
      exists (open_typ_wrt_typ C' A); split;
      [ eapply Ty_tapp; [exact HA1|exact HAD|]; eapply up_disj; [exact Hup|exact H3]
      | apply HH; assumption ]
    end.
Qed.

Lemma preservation_inf : forall e A, Ty nil nil e Inf A -> forall e', step e e' ->
  exists A', Ty nil nil e' Inf A' /\ dist A A'.
Proof.
  intros e A H e' Hs. eapply d7b_inf; eauto.
Qed.

Lemma preservation_chk : forall e A, Ty nil nil e Chk A -> forall e', step e e' ->
  Ty nil nil e' Chk A.
Proof.
  intros e A H e' Hs. eapply d7b_chk_from_inf; eauto. intros. eapply d7b_inf; eauto.
Qed.

Lemma d7b_safety : forall e e', e ->* e' -> forall A, Ty nil nil e Inf A ->
  value e' \/ exists e'', step e' e''.
Proof.
  intros e e' Hst. induction Hst; intros A HT.
  - eapply progress_inf; eauto.
  - destruct (preservation_inf _ _ HT _ H) as [A' [? ?]].
    eauto.
Qed.

Theorem type_safety_D : forall e e' A,
    Typing nil nil e Inf A ->
    e ->* e' ->
    value e' \/ exists e'', step e' e''.
Proof.
  intros e e' A H Hs.
  eapply d7b_safety; eauto using Ty_embed.
Qed.

Theorem type_safety : forall e e' A,
    Typing nil nil e Inf A ->
    e ->* e' ->
    value e' \/ exists e'', step e' e''.
Proof.
  intros e e' A H Hs.
  eapply type_safety_D; eauto.
Qed.
