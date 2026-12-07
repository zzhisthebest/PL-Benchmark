Require Import Infrastructure.

Require Import Coq.Program.Equality.

Require Import List.

Import ListNotations.

Require Import Arith Lia.

(* ===== LN0 ===== *)

(* ------------------------------------------------------------------ *)
(* Locally nameless infrastructure                                     *)

Fixpoint ftv (A:typ) : atoms :=
  match A with
  | t_tvar_b _ => {}
  | t_tvar_f X => {{X}}
  | t_int | t_top | t_bot => {}
  | t_forall A B | t_arrow A B | t_and A B => ftv A \u ftv B
  | t_rcd _ A => ftv A
  end.

Fixpoint ftv_e (e:exp) : atoms :=
  match e with
  | e_var_b _ | e_var_f _ | e_top | e_lit _ => {}
  | e_abs A e | e_fixpoint A e => ftv A \u ftv_e e
  | e_app e1 e2 | e_merge e1 e2 => ftv_e e1 \u ftv_e e2
  | e_anno e A | e_tapp e A => ftv_e e \u ftv A
  | e_rcd _ e | e_proj e _ | e_tabs e => ftv_e e
  end.

Fixpoint fv_e (e:exp) : atoms :=
  match e with
  | e_var_b _ | e_top | e_lit _ => {}
  | e_var_f x => {{x}}
  | e_abs A e | e_fixpoint A e => fv_e e
  | e_app e1 e2 | e_merge e1 e2 => fv_e e1 \u fv_e e2
  | e_anno e A | e_tapp e A => fv_e e
  | e_rcd _ e | e_proj e _ | e_tabs e => fv_e e
  end.

Fixpoint tsubst (Z:atom) (C:typ) (A:typ) : typ :=
  match A with
  | t_tvar_b n => t_tvar_b n
  | t_tvar_f X => if X == Z then C else t_tvar_f X
  | t_int => t_int | t_top => t_top | t_bot => t_bot
  | t_forall A B => t_forall (tsubst Z C A) (tsubst Z C B)
  | t_arrow A B => t_arrow (tsubst Z C A) (tsubst Z C B)
  | t_and A B => t_and (tsubst Z C A) (tsubst Z C B)
  | t_rcd l A => t_rcd l (tsubst Z C A)
  end.

Fixpoint tsubst_e (Z:atom) (C:typ) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f x => e_var_f x
  | e_top => e_top
  | e_lit i => e_lit i
  | e_abs A e => e_abs (tsubst Z C A) (tsubst_e Z C e)
  | e_fixpoint A e => e_fixpoint (tsubst Z C A) (tsubst_e Z C e)
  | e_app e1 e2 => e_app (tsubst_e Z C e1) (tsubst_e Z C e2)
  | e_merge e1 e2 => e_merge (tsubst_e Z C e1) (tsubst_e Z C e2)
  | e_anno e A => e_anno (tsubst_e Z C e) (tsubst Z C A)
  | e_rcd l e => e_rcd l (tsubst_e Z C e)
  | e_proj e l => e_proj (tsubst_e Z C e) l
  | e_tabs e => e_tabs (tsubst_e Z C e)
  | e_tapp e A => e_tapp (tsubst_e Z C e) (tsubst Z C A)
  end.

Fixpoint esubst (z:atom) (u:exp) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f x => if x == z then u else e_var_f x
  | e_top => e_top
  | e_lit i => e_lit i
  | e_abs A e => e_abs A (esubst z u e)
  | e_fixpoint A e => e_fixpoint A (esubst z u e)
  | e_app e1 e2 => e_app (esubst z u e1) (esubst z u e2)
  | e_merge e1 e2 => e_merge (esubst z u e1) (esubst z u e2)
  | e_anno e A => e_anno (esubst z u e) A
  | e_rcd l e => e_rcd l (esubst z u e)
  | e_proj e l => e_proj (esubst z u e) l
  | e_tabs e => e_tabs (esubst z u e)
  | e_tapp e A => e_tapp (esubst z u e) A
  end.

Fixpoint tsize (A:typ) : nat :=
  match A with
  | t_forall A B | t_arrow A B | t_and A B => S (tsize A + tsize B)
  | t_rcd _ A => S (tsize A)
  | _ => 1
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : typ => ftv x) in
  let D := gather_atoms_with (fun x : exp => ftv_e x) in
  let E := gather_atoms_with (fun x : exp => fv_e x) in
  let F := gather_atoms_with (fun x : list (atom * typ) => dom x) in
  constr:(A \u B \u C \u D \u E \u F).

Notation otr := open_typ_wrt_typ_rec.
Notation oetr := open_exp_wrt_typ_rec.
Notation oeer := open_exp_wrt_exp_rec.

Lemma tsize_pos : forall A, tsize A > 0.
Proof. destruct A; simpl; lia. Qed.

Lemma tsize_open : forall A k X, tsize (otr k (t_tvar_f X) A) = tsize A.
Proof.
  induction A; intros; simpl; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; auto.
Qed.

Lemma tsize_open0 : forall A X, tsize (open_typ_wrt_typ A (t_tvar_f X)) = tsize A.
Proof. intros. apply tsize_open. Qed.


(* ===== LN1 ===== *)


#[export] Hint Constructors lc_typ lc_exp : core.

Ltac eqd := repeat (match goal with |- context [@eq_dec ?T ?i ?a ?b] => let H := fresh "Heq" in destruct (@eq_dec T i a b) as [H|H]; unfold equiv, complement in H; try subst end).

Fixpoint tdeg (n:nat) (A:typ) : Prop :=
  match A with
  | t_tvar_b m => m < n
  | t_tvar_f _ | t_int | t_top | t_bot => True
  | t_forall A B => tdeg n A /\ tdeg (S n) B
  | t_arrow A B | t_and A B => tdeg n A /\ tdeg n B
  | t_rcd _ A => tdeg n A
  end.

Fixpoint edt (n:nat) (e:exp) : Prop :=
  match e with
  | e_var_b _ | e_var_f _ | e_top | e_lit _ => True
  | e_abs A e | e_fixpoint A e => tdeg n A /\ edt n e
  | e_app e1 e2 | e_merge e1 e2 => edt n e1 /\ edt n e2
  | e_anno e A | e_tapp e A => edt n e /\ tdeg n A
  | e_rcd _ e | e_proj e _ => edt n e
  | e_tabs e => edt (S n) e
  end.

Fixpoint ede (n:nat) (e:exp) : Prop :=
  match e with
  | e_var_b m => m < n
  | e_var_f _ | e_top | e_lit _ => True
  | e_abs A e | e_fixpoint A e => ede (S n) e
  | e_app e1 e2 | e_merge e1 e2 => ede n e1 /\ ede n e2
  | e_anno e A | e_tapp e A => ede n e
  | e_rcd _ e | e_proj e _ | e_tabs e => ede n e
  end.

Fixpoint esize (e:exp) : nat :=
  match e with
  | e_abs _ e | e_fixpoint _ e | e_anno e _ | e_tapp e _ | e_rcd _ e
  | e_proj e _ | e_tabs e => S (esize e)
  | e_app e1 e2 | e_merge e1 e2 => S (esize e1 + esize e2)
  | _ => 1
  end.

Ltac dec_lt := match goal with
  | |- context [lt_eq_lt_dec ?n ?k] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
  | H: context [lt_eq_lt_dec ?n ?k] |- _ => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
  end.

(* ---------- types ---------- *)

Lemma tdeg_mono : forall A n m, tdeg n A -> n <= m -> tdeg m A.
Proof. induction A; simpl; intros; intuition eauto; try lia. eapply IHA2; eauto; lia. Qed.

Lemma otr_deg : forall A n k U, tdeg n A -> n <= k -> otr k U A = A.
Proof.
  induction A; simpl; intros; intuition; try (f_equal; eauto; fail).
  - dec_lt; auto; lia.
  - f_equal; eauto. eapply IHA2; eauto; lia.
Qed.

Lemma tdeg_open : forall A k U, tdeg (S k) A -> tdeg k U -> tdeg k (otr k U A).
Proof.
  induction A; simpl; intros; intuition eauto.
  - dec_lt; simpl; auto; lia.
  - apply IHA2; auto. eapply tdeg_mono; eauto.
Qed.

Lemma tdeg_open_inv : forall A k U, tdeg k (otr k U A) -> tdeg (S k) A.
Proof.
  induction A; simpl; intros; intuition eauto.
  dec_lt; simpl in *; lia.
Qed.

Lemma tdeg_lc : forall n A, tsize A <= n -> tdeg 0 A -> lc_typ A.
Proof.
  induction n; intros A Hs H; [destruct A; simpl in Hs; lia|].
  destruct A; simpl in *; intuition; try lia; constructor; try (apply IHn; auto; lia).
  intros X. apply IHn. unfold open_typ_wrt_typ. rewrite tsize_open. lia.
  apply tdeg_open; simpl; auto.
Qed.

Lemma lc_tdeg : forall A, lc_typ A -> tdeg 0 A.
Proof.
  induction 1; simpl; intuition.
  apply tdeg_open_inv with (U := t_tvar_f (fresh nil)). apply H1.
Qed.

Lemma lc_iff : forall A, lc_typ A <-> tdeg 0 A.
Proof. split. apply lc_tdeg. intros. eapply tdeg_lc; eauto. Qed.

Lemma tdeg_lc_any : forall A n, lc_typ A -> tdeg n A.
Proof. intros. eapply tdeg_mono. apply lc_tdeg; auto. lia. Qed.

Lemma otr_lc : forall A k U, lc_typ A -> otr k U A = A.
Proof. intros. eapply otr_deg. apply lc_tdeg; auto. lia. Qed.

Lemma tsubst_deg : forall A n X C, tdeg n A -> lc_typ C -> tdeg n (tsubst X C A).
Proof.
  induction A; simpl; intros; intuition.
  eqd; simpl; auto. apply tdeg_lc_any; auto.
Qed.

Lemma tsubst_lc : forall A X C, lc_typ A -> lc_typ C -> lc_typ (tsubst X C A).
Proof. intros. apply lc_iff. apply tsubst_deg; auto. apply lc_iff; auto. Qed.

Lemma tsubst_otr : forall A X C k U, lc_typ C ->
  tsubst X C (otr k U A) = otr k (tsubst X C U) (tsubst X C A).
Proof.
  induction A; simpl; intros; try (f_equal; eauto; fail).
  - dec_lt; simpl; auto.
  - eqd; simpl; auto. rewrite otr_lc; auto.
Qed.

Lemma tsubst_fresh : forall A X C, X `notin` ftv A -> tsubst X C A = A.
Proof.
  induction A; simpl; intros; try (f_equal; eauto; fail).
  eqd; subst; auto. fsetdec.
Qed.

Lemma tsubst_intro : forall A X k U, X `notin` ftv A ->
  otr k U A = tsubst X U (otr k (t_tvar_f X) A).
Proof.
  induction A; simpl; intros; try (f_equal; eauto; fail).
  - dec_lt; simpl; auto. match goal with |- context [@eq_dec ?T ?i ?a ?b] => destruct (@eq_dec T i a b) as [?|Hn] end; [auto | exfalso; apply Hn; reflexivity].
  - eqd; subst; auto. fsetdec.
Qed.

Lemma tsubst_open : forall A B X C, lc_typ C ->
  tsubst X C (open_typ_wrt_typ A B) = open_typ_wrt_typ (tsubst X C A) (tsubst X C B).
Proof. intros. unfold open_typ_wrt_typ. apply tsubst_otr; auto. Qed.

Lemma tsubst_open_var : forall A X C Y, lc_typ C -> Y <> X ->
  tsubst X C (open_typ_wrt_typ A (t_tvar_f Y)) = open_typ_wrt_typ (tsubst X C A) (t_tvar_f Y).
Proof.
  intros. rewrite tsubst_open; auto. simpl. eqd; congruence.
Qed.

Lemma open_lc : forall A B C, lc_typ (t_forall A B) -> lc_typ C -> lc_typ (open_typ_wrt_typ B C).
Proof.
  intros. apply lc_iff. apply lc_iff in H. apply lc_iff in H0. simpl in H.
  apply tdeg_open; intuition.
Qed.

Lemma open_lc_body : forall B C X, lc_typ (open_typ_wrt_typ B (t_tvar_f X)) -> lc_typ C ->
  lc_typ (open_typ_wrt_typ B C).
Proof.
  intros. apply lc_iff. apply lc_iff in H. apply lc_iff in H0.
  apply tdeg_open; auto. eapply tdeg_open_inv; eauto.
Qed.

Lemma lc_forall_cof : forall L A B, lc_typ A ->
  (forall X, X `notin` L -> lc_typ (open_typ_wrt_typ B (t_tvar_f X))) -> lc_typ (t_forall A B).
Proof.
  intros. pick fresh X. constructor; auto. intros. apply open_lc_body with (X:=X); auto.
Qed.

Lemma ftv_otr_upper : forall A k U, ftv (otr k U A) [<=] ftv A \u ftv U.
Proof.
  induction A; simpl; intros; try fsetdec.
  - dec_lt; simpl; fsetdec.
  - specialize (IHA1 k U); specialize (IHA2 (S k) U); fsetdec.
  - specialize (IHA1 k U); specialize (IHA2 k U); fsetdec.
  - specialize (IHA1 k U); specialize (IHA2 k U); fsetdec.
  - specialize (IHA k U); fsetdec.
Qed.

Lemma ftv_otr_lower : forall A k U, ftv A [<=] ftv (otr k U A).
Proof.
  induction A; simpl; intros; try fsetdec.
  - specialize (IHA1 k U); specialize (IHA2 (S k) U); fsetdec.
  - specialize (IHA1 k U); specialize (IHA2 k U); fsetdec.
  - specialize (IHA1 k U); specialize (IHA2 k U); fsetdec.
  - specialize (IHA k U); fsetdec.
Qed.
Lemma ftv_tsubst_upper : forall A X C, ftv (tsubst X C A) [<=] AtomSetImpl.remove X (ftv A) \u ftv C.
Proof.
  induction A; simpl; intros; try fsetdec.
  - eqd; subst; simpl; fsetdec.
  - specialize (IHA1 X C); specialize (IHA2 X C); fsetdec.
  - specialize (IHA1 X C); specialize (IHA2 X C); fsetdec.
  - specialize (IHA1 X C); specialize (IHA2 X C); fsetdec.
  - specialize (IHA X C); fsetdec.
Qed.

Lemma tsubst_same : forall A X, tsubst X (t_tvar_f X) A = A.
Proof.
  induction A; simpl; intros; f_equal; auto. eqd; subst; auto.
Qed.

(* ---------- expressions ---------- *)

Lemma edt_mono : forall e n m, edt n e -> n <= m -> edt m e.
Proof.
  induction e; simpl; intros; intuition eauto using tdeg_mono.
  eapply IHe; eauto; lia.
Qed.

Lemma ede_mono : forall e n m, ede n e -> n <= m -> ede m e.
Proof.
  induction e; simpl; intros; intuition eauto; try lia.
  eapply IHe; eauto; lia. eapply IHe; eauto; lia.
Qed.

Lemma oetr_deg : forall e n k U, edt n e -> n <= k -> oetr k U e = e.
Proof.
  induction e; simpl; intros; intuition; f_equal; eauto using otr_deg.
  eapply IHe; eauto; lia.
Qed.

Lemma oeer_deg : forall e n k u, ede n e -> n <= k -> oeer k u e = e.
Proof.
  induction e; simpl; intros; intuition; f_equal; eauto.
  - dec_lt; auto; lia.
  - eapply IHe; eauto; lia.
  - eapply IHe; eauto; lia.
Qed.

Lemma esize_oetr : forall e k U, esize (oetr k U e) = esize e.
Proof. induction e; simpl; intros; auto. Qed.

Lemma esize_oeer_var : forall e k x, esize (oeer k (e_var_f x) e) = esize e.
Proof. induction e; simpl; intros; auto. dec_lt; auto. Qed.

Lemma ede_oetr : forall e n k U, ede n (oetr k U e) <-> ede n e.
Proof. induction e; simpl; intros; try rewrite IHe; try rewrite IHe1; try rewrite IHe2; tauto. Qed.

Lemma edt_oeer : forall e n k u, edt n e -> edt n u -> edt n (oeer k u e).
Proof. induction e; simpl; intros; intuition. dec_lt; simpl; auto. apply IHe; auto. eapply edt_mono; eauto. Qed.

Lemma edt_oeer_inv : forall e n k u, edt n (oeer k u e) -> edt n e.
Proof. induction e; simpl; intros; intuition eauto. Qed.

Lemma edt_oetr : forall e k U, edt (S k) e -> tdeg k U -> edt k (oetr k U e).
Proof.
  induction e; simpl; intros; intuition eauto using tdeg_open.
  apply IHe; auto. eapply tdeg_mono; eauto.
Qed.

Lemma edt_oetr_inv : forall e k U, edt k (oetr k U e) -> edt (S k) e.
Proof. induction e; simpl; intros; intuition eauto using tdeg_open_inv. Qed.

Lemma ede_oeer : forall e k u, ede (S k) e -> ede k u -> ede k (oeer k u e).
Proof.
  induction e; simpl; intros; intuition eauto.
  - dec_lt; simpl; auto; lia.
  - apply IHe; auto. eapply ede_mono; eauto.
  - apply IHe; auto. eapply ede_mono; eauto.
Qed.

Lemma ede_oeer_inv : forall e k u, ede k (oeer k u e) -> ede (S k) e.
Proof.
  induction e; simpl; intros; intuition eauto.
  dec_lt; simpl in *; lia.
Qed.

Lemma deg_lc_exp : forall n e, esize e <= n -> edt 0 e -> ede 0 e -> lc_exp e.
Proof.
  induction n; intros e Hs H1 H2; [destruct e; simpl in Hs; lia|].
  destruct e; simpl in *; repeat match goal with H: _ /\ _ |- _ => destruct H end; try lia; auto.
  - constructor. apply lc_iff; auto. intros x. apply IHn.
    unfold open_exp_wrt_exp; rewrite esize_oeer_var; lia.
    apply edt_oeer; simpl; auto. apply ede_oeer; simpl; auto.
  - constructor. apply lc_iff; auto. intros x. apply IHn.
    unfold open_exp_wrt_exp; rewrite esize_oeer_var; lia.
    apply edt_oeer; simpl; auto. apply ede_oeer; simpl; auto.
  - constructor; apply IHn; auto; lia.
  - constructor; apply IHn; auto; lia.
  - constructor; [apply IHn; auto; lia|]. apply lc_iff; auto.
  - constructor; apply IHn; auto; lia.
  - constructor; apply IHn; auto; lia.
  - constructor. intros X. apply IHn.
    unfold open_exp_wrt_typ; rewrite esize_oetr; lia.
    apply edt_oetr; simpl; auto. apply ede_oetr; auto.
  - constructor; [apply IHn; auto; lia|]. apply lc_iff; auto.
Qed.

Lemma lc_exp_deg : forall e, lc_exp e -> edt 0 e /\ ede 0 e.
Proof.
  induction 1; simpl; intuition eauto using lc_tdeg.
  - eapply edt_oeer_inv. apply (H1 (fresh nil)).
  - eapply ede_oeer_inv. apply (H1 (fresh nil)).
  - eapply edt_oeer_inv. apply (H1 (fresh nil)).
  - eapply ede_oeer_inv. apply (H1 (fresh nil)).
  - eapply edt_oetr_inv. apply (H0 (fresh nil)).
  - eapply ede_oetr. apply (H0 (fresh nil)).
Qed.

Lemma lc_exp_iff : forall e, lc_exp e <-> edt 0 e /\ ede 0 e.
Proof. split. apply lc_exp_deg. intros []. eapply deg_lc_exp; eauto. Qed.

Lemma oetr_lc : forall e k U, lc_exp e -> oetr k U e = e.
Proof. intros. apply lc_exp_deg in H. eapply oetr_deg. apply H. lia. Qed.

Lemma oeer_lc : forall e k u, lc_exp e -> oeer k u e = e.
Proof. intros. apply lc_exp_deg in H. eapply oeer_deg. apply H. lia. Qed.

Lemma tsubst_e_edt : forall e n X C, edt n e -> lc_typ C -> edt n (tsubst_e X C e).
Proof. induction e; simpl; intros; intuition eauto using tsubst_deg. Qed.

Lemma tsubst_e_ede : forall e n X C, ede n (tsubst_e X C e) <-> ede n e.
Proof. induction e; simpl; intros; try rewrite IHe; try rewrite IHe1; try rewrite IHe2; tauto. Qed.

Lemma esubst_edt : forall e n x u, edt n e -> edt n u -> edt n (esubst x u e).
Proof.
  induction e; simpl; intros; intuition eauto.
  eqd; simpl; auto.
  apply IHe; auto. eapply edt_mono; eauto.
Qed.

Lemma esubst_ede : forall e n x u, ede n e -> ede 0 u -> ede n (esubst x u e).
Proof.
  induction e; simpl; intros; intuition eauto.
  eqd; simpl; auto. eapply ede_mono; eauto; lia.
Qed.

Lemma tsubst_e_lc : forall e X C, lc_exp e -> lc_typ C -> lc_exp (tsubst_e X C e).
Proof.
  intros. apply lc_exp_iff in H as []. apply lc_exp_iff. split.
  apply tsubst_e_edt; auto. apply tsubst_e_ede; auto.
Qed.

Lemma esubst_lc : forall e x u, lc_exp e -> lc_exp u -> lc_exp (esubst x u e).
Proof.
  intros. apply lc_exp_iff in H as []. apply lc_exp_iff in H0 as []. apply lc_exp_iff. split.
  apply esubst_edt; auto. apply esubst_ede; auto.
Qed.

Lemma tsubst_e_oetr : forall e X C k U, lc_typ C ->
  tsubst_e X C (oetr k U e) = oetr k (tsubst X C U) (tsubst_e X C e).
Proof. induction e; simpl; intros; f_equal; eauto using tsubst_otr. Qed.

Lemma tsubst_e_oeer : forall e X C k u,
  tsubst_e X C (oeer k u e) = oeer k (tsubst_e X C u) (tsubst_e X C e).
Proof. induction e; simpl; intros; f_equal; eauto. dec_lt; auto. Qed.

Lemma esubst_oeer : forall e x u k v, lc_exp u ->
  esubst x u (oeer k v e) = oeer k (esubst x u v) (esubst x u e).
Proof.
  induction e; simpl; intros; f_equal; eauto.
  - dec_lt; auto.
  - eqd; auto. rewrite oeer_lc; auto.
Qed.

Lemma esubst_oetr : forall e x u k U, lc_exp u ->
  esubst x u (oetr k U e) = oetr k U (esubst x u e).
Proof.
  induction e; simpl; intros; f_equal; eauto.
  eqd; auto. rewrite oetr_lc; auto.
Qed.

Lemma tsubst_e_fresh : forall e X C, X `notin` ftv_e e -> tsubst_e X C e = e.
Proof. induction e; simpl; intros; f_equal; eauto using tsubst_fresh. Qed.

Lemma esubst_fresh : forall e x u, x `notin` fv_e e -> esubst x u e = e.
Proof.
  induction e; simpl; intros; f_equal; eauto.
  eqd; subst; auto. fsetdec.
Qed.

Lemma tsubst_e_intro : forall e X k U, X `notin` ftv_e e ->
  oetr k U e = tsubst_e X U (oetr k (t_tvar_f X) e).
Proof. induction e; simpl; intros; f_equal; eauto using tsubst_intro. Qed.

Lemma esubst_intro : forall e x k u, x `notin` fv_e e ->
  oeer k u e = esubst x u (oeer k (e_var_f x) e).
Proof.
  induction e; simpl; intros; f_equal; eauto.
  - dec_lt; simpl; auto. eqd; congruence.
  - eqd; subst; auto. fsetdec.
Qed.

Lemma open_e_lc_body : forall e u x, lc_exp (open_exp_wrt_exp e (e_var_f x)) -> lc_exp u ->
  lc_exp (open_exp_wrt_exp e u).
Proof.
  intros. apply lc_exp_iff in H as []. apply lc_exp_iff in H0 as []. apply lc_exp_iff.
  unfold open_exp_wrt_exp in *. split.
  apply edt_oeer; auto. eapply edt_oeer_inv; eauto.
  apply ede_oeer; auto. eapply ede_oeer_inv; eauto.
Qed.

Lemma open_e_lc : forall A e u, lc_exp (e_abs A e) -> lc_exp u -> lc_exp (open_exp_wrt_exp e u).
Proof. intros. inversion H; subst. eapply open_e_lc_body; eauto. Unshelve. exact (fresh nil). Qed.

Lemma open_e_lc_fix : forall A e u, lc_exp (e_fixpoint A e) -> lc_exp u -> lc_exp (open_exp_wrt_exp e u).
Proof. intros. inversion H; subst. eapply open_e_lc_body; eauto. Unshelve. exact (fresh nil). Qed.

Lemma open_et_lc_body : forall e U X, lc_exp (open_exp_wrt_typ e (t_tvar_f X)) -> lc_typ U ->
  lc_exp (open_exp_wrt_typ e U).
Proof.
  intros. apply lc_exp_iff in H as []. apply lc_iff in H0. apply lc_exp_iff.
  unfold open_exp_wrt_typ in *. split.
  apply edt_oetr; auto. eapply edt_oetr_inv; eauto.
  apply ede_oetr. eapply ede_oetr; eauto.
Qed.

Lemma open_et_lc : forall e U, lc_exp (e_tabs e) -> lc_typ U -> lc_exp (open_exp_wrt_typ e U).
Proof. intros. inversion H; subst. eapply open_et_lc_body; eauto. Unshelve. exact (fresh nil). Qed.

Lemma lc_abs_cof : forall L A e, lc_typ A ->
  (forall x, x `notin` L -> lc_exp (open_exp_wrt_exp e (e_var_f x))) -> lc_exp (e_abs A e).
Proof. intros. pick fresh x. constructor; auto. intros. apply open_e_lc_body with (x:=x); auto. Qed.

Lemma lc_fix_cof : forall L A e, lc_typ A ->
  (forall x, x `notin` L -> lc_exp (open_exp_wrt_exp e (e_var_f x))) -> lc_exp (e_fixpoint A e).
Proof. intros. pick fresh x. constructor; auto. intros. apply open_e_lc_body with (x:=x); auto. Qed.

Lemma lc_tabs_cof : forall L e,
  (forall X, X `notin` L -> lc_exp (open_exp_wrt_typ e (t_tvar_f X))) -> lc_exp (e_tabs e).
Proof. intros. pick fresh X. constructor; auto. intros. apply open_et_lc_body with (X:=X); auto. Qed.

(* ===== S1 ===== *)

#[export] Hint Constructors TWell CWell TCWell botLike topLike notTopLike ord spl algo_sub
  disjoint_axiom disjoint appDist value casting wrapping papp prevalue pType Typing step : core.

Definition tsubst_env (X:atom) (C:typ) (D:tctx) : tctx := EnvImpl.map (tsubst X C) D.

Lemma tsubst_env_app : forall X C D1 D2,
  tsubst_env X C (D2 ++ D1) = tsubst_env X C D2 ++ tsubst_env X C D1.
Proof. intros. unfold tsubst_env. apply map_app. Qed.

Lemma tsubst_env_cons : forall X C Y A D,
  tsubst_env X C ((Y,A)::D) = (Y, tsubst X C A) :: tsubst_env X C D.
Proof. reflexivity. Qed.

Lemma dom_tsubst_env : forall X C D, dom (tsubst_env X C D) [=] dom D.
Proof. intros. unfold tsubst_env. apply dom_map. Qed.

Lemma binds_tsubst_env : forall Y A X C D, binds Y A D -> binds Y (tsubst X C A) (tsubst_env X C D).
Proof. intros. unfold tsubst_env. apply binds_map; auto. Qed.

Lemma uniq_tsubst_env : forall X C D, uniq D -> uniq (tsubst_env X C D).
Proof. intros. unfold tsubst_env. apply uniq_map_2; auto. Qed.

(* ---------------- splitting ---------------- *)

Fixpoint splitf (A:typ) : option (typ * typ) :=
  match A with
  | t_and A B => Some (A, B)
  | t_arrow A B => match splitf B with Some (C1, C2) => Some (t_arrow A C1, t_arrow A C2) | None => None end
  | t_forall A B => match splitf B with Some (C1, C2) => Some (t_forall A C1, t_forall A C2) | None => None end
  | t_rcd l B => match splitf B with Some (C1, C2) => Some (t_rcd l C1, t_rcd l C2) | None => None end
  | _ => None
  end.

Lemma splitf_otr_some : forall B k U C1 C2, splitf B = Some (C1, C2) ->
  splitf (otr k U B) = Some (otr k U C1, otr k U C2).
Proof.
  induction B; simpl; intros; try discriminate.
  - destruct (splitf B2) as [[]|] eqn:HE; inversion H; subst.
    erewrite IHB2 by eauto; reflexivity.
  - destruct (splitf B2) as [[]|] eqn:HE; inversion H; subst.
    erewrite IHB2 by eauto; reflexivity.
  - inversion H; subst; auto.
  - destruct (splitf B) as [[]|] eqn:HE; inversion H; subst.
    erewrite IHB by eauto; reflexivity.
Qed.

Lemma splitf_otr_none : forall B k X, splitf B = None ->
  splitf (otr k (t_tvar_f X) B) = None.
Proof.
  induction B; simpl; intros; try discriminate; auto.
  - dec_lt; auto.
  - destruct (splitf B2) as [[]|] eqn:HE; try discriminate. rewrite IHB2; auto.
  - destruct (splitf B2) as [[]|] eqn:HE; try discriminate. rewrite IHB2; auto.
  - destruct (splitf B) as [[]|] eqn:HE; try discriminate. rewrite IHB; auto.
Qed.

Lemma splitf_tsubst_some : forall B X U C1 C2, splitf B = Some (C1, C2) ->
  splitf (tsubst X U B) = Some (tsubst X U C1, tsubst X U C2).
Proof.
  induction B; simpl; intros; try discriminate.
  - destruct (splitf B2) as [[]|] eqn:HE; inversion H; subst.
    erewrite IHB2 by eauto; reflexivity.
  - destruct (splitf B2) as [[]|] eqn:HE; inversion H; subst.
    erewrite IHB2 by eauto; reflexivity.
  - inversion H; subst; auto.
  - destruct (splitf B) as [[]|] eqn:HE; inversion H; subst.
    erewrite IHB by eauto; reflexivity.
Qed.

Lemma splitf_tsubst_var_none : forall B X Y, splitf B = None ->
  splitf (tsubst X (t_tvar_f Y) B) = None.
Proof.
  induction B; simpl; intros; try discriminate; auto.
  - eqd; auto.
  - destruct (splitf B2) as [[]|] eqn:HE; try discriminate. rewrite IHB2; auto.
  - destruct (splitf B2) as [[]|] eqn:HE; try discriminate. rewrite IHB2; auto.
  - destruct (splitf B) as [[]|] eqn:HE; try discriminate. rewrite IHB; auto.
Qed.

Lemma otr_var_inj : forall A B k X, X `notin` ftv A -> X `notin` ftv B ->
  otr k (t_tvar_f X) A = otr k (t_tvar_f X) B -> A = B.
Proof.
  induction A; destruct B; simpl; intros k Z H1 H2 Heq; destruct_notin; repeat dec_lt; try discriminate;
    try (inversion Heq; subst; fsetdec); try (inversion Heq; f_equal; lia);
    try (inversion Heq; f_equal; eauto; fail).

Qed.

Lemma spl_lc_splitf : forall A, lc_typ A ->
  (splitf A = None -> ord A) /\ (forall B C, splitf A = Some (B, C) -> spl A B C).
Proof.
  induction 1; simpl; split; intros; try discriminate; auto.
  - destruct (splitf B) as [[]|] eqn:HE; try discriminate.
    apply O_all with (L := {}); auto. intros. apply H1.
    unfold open_typ_wrt_typ. apply splitf_otr_none; auto.
  - destruct (splitf B) as [[]|] eqn:HE; inversion H2; subst.
    apply Sp_all with (L := {}); auto. intros. apply H1.
    unfold open_typ_wrt_typ. apply splitf_otr_some; auto.
  - destruct (splitf B) as [[]|] eqn:HE; try discriminate. constructor; auto. apply IHlc_typ2; auto.
  - destruct (splitf B) as [[]|] eqn:HE; inversion H1; subst. constructor; auto. apply IHlc_typ2; auto.
  - inversion H1; subst; auto.
  - destruct (splitf A) as [[]|] eqn:HE; try discriminate. constructor; auto. apply IHlc_typ; auto.
  - destruct (splitf A) as [[]|] eqn:HE; inversion H0; subst. constructor; auto. apply IHlc_typ; auto.
Qed.

Lemma ord_lc : forall A, ord A -> lc_typ A.
Proof.
  induction 1; auto. apply lc_forall_cof with (L:=L); auto.
Qed.

Lemma spl_lc : forall A B C, spl A B C -> lc_typ A /\ lc_typ B /\ lc_typ C.
Proof.
  induction 1; intuition auto.
  - apply lc_forall_cof with (L:=L); intros; auto. apply H1; auto.
  - apply lc_forall_cof with (L:=L); intros; auto. apply H1; auto.
  - apply lc_forall_cof with (L:=L); intros; auto. apply H1; auto.
Qed.

Lemma ord_splitf : forall A, ord A -> splitf A = None.
Proof.
  induction 1; simpl; auto.
  - rewrite IHord; auto.
  - pick fresh X. specialize (H1 X ltac:(auto)).
    destruct (splitf B) as [[]|] eqn:HE; auto.
    unfold open_typ_wrt_typ in H1. erewrite splitf_otr_some in H1; eauto. discriminate.
  - rewrite IHord; auto.
Qed.

Lemma spl_splitf : forall A B C, spl A B C -> splitf A = Some (B, C).
Proof.
  induction 1; simpl; auto.
  - rewrite IHspl; auto.
  - destruct (splitf B) as [[D1 D2]|] eqn:HE;
    pick fresh X; specialize (H1 X ltac:(auto)).
    + unfold open_typ_wrt_typ in H1. rewrite (splitf_otr_some _ _ _ _ _ HE) in H1. inversion H1.
      apply otr_var_inj in H3; auto. apply otr_var_inj in H4; auto. subst; auto.
    + unfold open_typ_wrt_typ in H1. rewrite splitf_otr_none in H1; auto. discriminate.
  - rewrite IHspl; auto.
Qed.

Lemma spl_unique : forall A B C B' C', spl A B C -> spl A B' C' -> B = B' /\ C = C'.
Proof.
  intros. apply spl_splitf in H. apply spl_splitf in H0. rewrite H in H0. inversion H0; auto.
Qed.

Lemma ord_spl_false : forall A B C, ord A -> spl A B C -> False.
Proof.
  intros. apply ord_splitf in H. apply spl_splitf in H0. congruence.
Qed.

Lemma ord_or_spl : forall A, lc_typ A -> ord A \/ exists B C, spl A B C.
Proof.
  intros. destruct (spl_lc_splitf A H). destruct (splitf A) as [[]|] eqn:HE; eauto.
Qed.

Lemma spl_tsize : forall A B C, spl A B C -> tsize B < tsize A /\ tsize C < tsize A.
Proof.
  induction 1; simpl; try lia.
  pick fresh X. specialize (H1 X ltac:(auto)). rewrite !tsize_open0 in H1. lia.
Qed.

Lemma spl_tsubst : forall A B C X U, spl A B C -> lc_typ U ->
  spl (tsubst X U A) (tsubst X U B) (tsubst X U C).
Proof.
  intros. pose proof (spl_lc _ _ _ H) as (?&?&?).
  apply spl_splitf in H. apply (spl_lc_splitf (tsubst X U A)). apply tsubst_lc; auto.
  apply splitf_tsubst_some; auto.
Qed.

Lemma ord_tsubst_var : forall A X Y, ord A -> ord (tsubst X (t_tvar_f Y) A).
Proof.
  intros. pose proof (ord_lc _ H). apply ord_splitf in H.
  apply (spl_lc_splitf (tsubst X (t_tvar_f Y) A)). apply tsubst_lc; auto.
  apply splitf_tsubst_var_none; auto.
Qed.

Lemma spl_open : forall A B C1 C2 U, spl (t_forall A B) (t_forall A C1) (t_forall A C2) -> lc_typ U ->
  spl (open_typ_wrt_typ B U) (open_typ_wrt_typ C1 U) (open_typ_wrt_typ C2 U).
Proof.
  intros. pose proof (spl_lc _ _ _ H) as (?&?&?). apply spl_splitf in H. simpl in H.
  destruct (splitf B) as [[]|] eqn:HE; inversion H; subst.
  apply (spl_lc_splitf (open_typ_wrt_typ B U)). eapply open_lc; eauto.
  apply splitf_otr_some; auto.
Qed.

(* ---------------- well-formedness ---------------- *)

Lemma TWell_lc : forall D A, TWell D A -> lc_typ A.
Proof.
  induction 1; auto. apply lc_forall_cof with (L:=L); auto.
Qed.

Lemma TWell_ftv : forall D A, TWell D A -> ftv A [<=] dom D.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_In in H. fsetdec.
  - pick fresh X. specialize (H1 X ltac:(auto)). simpl in H1.
    pose proof (ftv_otr_lower B 0 (t_tvar_f X)). unfold open_typ_wrt_typ in H1.
    intros Y HY. apply AtomSetImpl.union_1 in HY. destruct HY; auto.
    assert (Y `in` add X (dom D)) by (apply H1; apply H2; auto).
    destruct (Y == X); subst; [fsetdec|]. fsetdec.
Qed.

Lemma TWell_weaken : forall D2 D3 D1 A, TWell (D2 ++ D1) A -> TWell (D2 ++ D3 ++ D1) A.
Proof.
  intros. remember (D2 ++ D1) as D. generalize dependent D2.
  induction H; intros; subst; try (econstructor; eauto using binds_weaken; fail).
  apply TW_all with (L:=L); auto. intros. rewrite_env (((X,A)::D2) ++ D3 ++ D1). apply H1; auto.
Qed.

Lemma TWell_weaken_head : forall D3 D1 A, TWell D1 A -> TWell (D3 ++ D1) A.
Proof. intros. apply (TWell_weaken nil D3 D1). auto. Qed.

Lemma TWell_narrow : forall D2 X B B' D1 A, TWell (D2 ++ (X,B)::D1) A -> TWell (D2 ++ (X,B')::D1) A.
Proof.
  intros. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  induction H; intros; subst; eauto.
  - apply binds_app_1 in H. destruct H. econstructor; apply binds_app_2; eauto.
    simpl in H. destruct H. inversion H; subst. econstructor. apply binds_app_3. simpl; auto.
    econstructor. apply binds_app_3. simpl; eauto.
  - apply TW_all with (L:=L); auto. intros. rewrite_env (((X0,A)::D2) ++ (X,B')::D1). apply H1; auto.
Qed.

Lemma TWell_subst : forall D2 X B D1 A C, TWell (D2 ++ (X,B)::D1) A -> TWell D1 C ->
  TWell (tsubst_env X C D2 ++ D1) (tsubst X C A).
Proof.
  intros. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  induction H; intros; subst; simpl; eauto.
  - eqd. apply TWell_weaken_head; auto.
    apply binds_app_1 in H. destruct H.
    + econstructor. apply binds_app_2. apply binds_tsubst_env; eauto.
    + simpl in H. destruct H. inversion H; subst. congruence. econstructor. apply binds_app_3; eauto.
  - apply TW_all with (L:=L \u {{X}}); auto. intros.
    rewrite <- tsubst_open_var; auto. rewrite_env (tsubst_env X C ((X0,A)::D2) ++ D1). apply H2; auto.
    eapply TWell_lc; eauto.
Qed.

Lemma TCWell_uniq : forall D, TCWell D -> uniq D.
Proof. induction 1; auto. Qed.

Lemma TCWell_tail : forall D2 D1, TCWell (D2 ++ D1) -> TCWell D1.
Proof. induction D2; simpl; intros; auto. inversion H; subst. auto. Qed.

Lemma TCWell_binds : forall D X A, TCWell D -> binds X A D -> TWell D A.
Proof.
  intros D Y B H. revert Y B. induction H; intros Y B Hb; simpl in *. inversion Hb.
  rewrite_env (((X,A)::nil) ++ D). apply TWell_weaken_head.
  destruct Hb as [Hb|Hb]. inversion Hb; subst; auto. eauto.
Qed.

Lemma TCWell_weaken_cons : forall D X A, TCWell D -> TWell D A -> X `notin` dom D -> TCWell ((X,A)::D).
Proof. intros. constructor; auto. constructor; auto. apply TCWell_uniq; auto. Qed.

Lemma TCWell_narrow : forall D2 X B B' D1, TCWell (D2 ++ (X,B)::D1) -> TWell D1 B' -> TCWell (D2 ++ (X,B')::D1).
Proof.
  induction D2; simpl; intros.
  - pose proof (TCWell_uniq _ H) as Hu. inversion Hu; subst. inversion H; subst. constructor; auto.
  - destruct a. inversion H; subst. constructor. eauto. apply TWell_narrow with (B:=B); auto.
    inversion H6; subst. constructor; auto. apply TCWell_uniq. eauto.
Qed.

Lemma TCWell_subst : forall D2 X B D1 C, TCWell (D2 ++ (X,B)::D1) -> TWell D1 C ->
  TCWell (tsubst_env X C D2 ++ D1).
Proof.
  induction D2; simpl; intros.
  - inversion H; subst. auto.
  - destruct a. inversion H; subst.
    assert (TCWell (tsubst_env X C D2 ++ D1)) by eauto.
    constructor; auto. eapply TWell_subst; eauto.
    constructor. apply TCWell_uniq; auto.
    match goal with Hu: uniq ((a,t) :: _) |- _ => inversion Hu; subst end.
    simpl_env in *. rewrite dom_tsubst_env. fsetdec.
Qed.

Lemma TCWell_cons_inv : forall D X A, TCWell ((X,A)::D) -> TCWell D /\ TWell D A /\ X `notin` dom D.
Proof. intros. inversion H; subst. inversion H5; subst. auto. Qed.

(* ---------------- botLike ---------------- *)

Lemma botLike_lc : forall A, botLike A -> lc_typ A.
Proof. induction 1; auto. Qed.

Lemma botLike_dec : forall A, lc_typ A -> botLike A \/ ~ botLike A.
Proof.
  induction 1; try (right; intro HH; inversion HH; fail); auto.
  destruct IHlc_typ1; auto. destruct IHlc_typ2; auto.
  right. intro HH; inversion HH; subst; auto.
Qed.

Lemma botLike_tsubst : forall A X C, botLike A -> lc_typ C -> botLike (tsubst X C A).
Proof. intros A X C H HC. induction H; simpl; [apply BL_bot | apply BL_andl | apply BL_andr]; auto using tsubst_lc. Qed.

Lemma botLike_spl : forall A B C, botLike A -> spl A B C -> botLike B \/ botLike C.
Proof. intros. inversion H0; subst; inversion H; subst; auto. Qed.

(* ===== S2 ===== *)

Lemma splitf_tsize : forall B C1 C2, splitf B = Some (C1, C2) -> tsize C1 < tsize B /\ tsize C2 < tsize B.
Proof.
  induction B; simpl; intros; try discriminate.
  - destruct (splitf B2) as [[]|] eqn:HE; inversion H; subst. simpl. edestruct IHB2; eauto. lia.
  - destruct (splitf B2) as [[]|] eqn:HE; inversion H; subst. simpl. edestruct IHB2; eauto. lia.
  - inversion H; subst. lia.
  - destruct (splitf B) as [[]|] eqn:HE; inversion H; subst. simpl. edestruct IHB; eauto. lia.
Qed.

Lemma spl_TWell : forall A B C D, spl A B C -> TWell D A -> TWell D B /\ TWell D C.
Proof.
  intros A B C D H. revert D. induction H; intros D HW; inversion HW; subst; auto.
  - edestruct IHspl; eauto.
  - split; apply TW_all with (L:=L \u L0); auto; intros; edestruct H1; eauto.
  - edestruct IHspl; eauto.
Qed.

Lemma spl_TWell_inv : forall A B C D, spl A B C -> TWell D B -> TWell D C -> TWell D A.
Proof.
  intros A B C D H. revert D. induction H; intros D HW1 HW2; inversion HW1; inversion HW2; subst; auto.
  try (apply TW_all with (L:=L \u L0 \u L1); auto; intros; eapply H1; eauto).
Qed.

(* ---------------- topLike ---------------- *)

Lemma topLike_regular : forall D A, topLike D A -> TCWell D /\ TWell D A.
Proof.
  induction 1; intuition eauto.
  - pick fresh X. destruct (H0 X ltac:(auto)) as [HC HW]. apply TCWell_cons_inv in HC. intuition.
  - pick fresh X. destruct (H0 X ltac:(auto)) as [HC HW]. apply TCWell_cons_inv in HC.
    apply TW_all with (L:=L); intuition. apply H0; auto.
Qed.

Lemma topLike_TCWell : forall D A, topLike D A -> TCWell D.
Proof. intros. apply topLike_regular in H; intuition. Qed.

Lemma topLike_TWell : forall D A, topLike D A -> TWell D A.
Proof. intros. apply topLike_regular in H; intuition. Qed.

Lemma topLike_botLike_false : forall D A, topLike D A -> botLike A -> False.
Proof. intros D A H Hb. induction Hb; inversion H; subst; auto. Qed.

Lemma topLike_weaken : forall D2 D3 D1 A, topLike (D2 ++ D1) A -> TCWell (D2 ++ D3 ++ D1) ->
  topLike (D2 ++ D3 ++ D1) A.
Proof.
  intros. remember (D2 ++ D1) as D. generalize dependent D2.
  induction H; intros; subst.
  - constructor; auto.
  - constructor; eauto.
  - constructor; eauto. apply TWell_weaken; auto.
  - constructor; eauto.
  - apply TL_all with (L:=L \u dom (D2 ++ D3 ++ D1)). intros.
    rewrite_env (((X,A)::D2) ++ D3 ++ D1). apply H0; auto.
    pose proof (topLike_TCWell _ _ (H X ltac:(auto))). apply TCWell_cons_inv in H3 as (?&?&?).
    simpl. apply TCWell_weaken_cons; auto. apply TWell_weaken; auto.
  - econstructor; eauto using binds_weaken.
Qed.

Lemma topLike_weaken_head : forall D3 D1 A, topLike D1 A -> TCWell (D3 ++ D1) -> topLike (D3 ++ D1) A.
Proof. intros. apply (topLike_weaken nil D3 D1); auto. Qed.

Lemma topLike_narrow : forall D2 X B B' D1 A, topLike (D2 ++ (X,B)::D1) A -> TWell D1 B' ->
  (botLike B -> botLike B') -> topLike (D2 ++ (X,B')::D1) A.
Proof.
  intros D2 X B B' D1 A H HW Hbl. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  induction H; intros; subst.
  - constructor. eapply TCWell_narrow; eauto.
  - constructor; eauto.
  - constructor; eauto. eapply TWell_narrow; eauto.
  - constructor; eauto.
  - apply TL_all with (L:=L). intros.
    rewrite_env (((X0,A)::D2) ++ (X,B')::D1). eauto.
  - rename H0 into Hb. apply binds_app_1 in Hb. destruct Hb as [Hb|Hb].
    + eapply TL_var. eapply TCWell_narrow; eauto. apply binds_app_2; eauto. auto.
    + simpl in Hb. destruct Hb as [Hb|Hb]. inversion Hb; subst.
      eapply TL_var. eapply TCWell_narrow; eauto. apply binds_app_3; simpl; eauto. auto.
      eapply TL_var. eapply TCWell_narrow; eauto. apply binds_app_3; simpl; eauto. auto.
Qed.

Lemma topLike_subst : forall D2 X B D1 A C, topLike (D2 ++ (X,B)::D1) A -> TWell D1 C ->
  (botLike B -> topLike D1 C) -> topLike (tsubst_env X C D2 ++ D1) (tsubst X C A).
Proof.
  intros D2 X B D1 A C H HW Hbl. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  assert (lc_typ C) by eauto using TWell_lc.
  induction H; intros; subst; simpl.
  - constructor. eapply TCWell_subst; eauto.
  - constructor; eauto.
  - constructor; eauto. eapply TWell_subst; eauto.
  - constructor; eauto.
  - apply TL_all with (L:=L \u {{X}}). intros.
    rewrite <- tsubst_open_var; auto. rewrite_env (tsubst_env X C ((X0,A)::D2) ++ D1). eauto.
  - match goal with HH: binds _ _ _ |- _ => rename HH into Hb end; match goal with HH: botLike _ |- _ => rename HH into Hb2 end.
    pose proof (TCWell_uniq _ H) as Hu. eqd.
    + apply binds_mid_eq in Hb; auto. subst. apply topLike_weaken_head; auto. eapply TCWell_subst; eauto.
    + apply binds_app_1 in Hb. destruct Hb as [Hb|Hb].
      * eapply TL_var. eapply TCWell_subst; eauto. apply binds_app_2. apply binds_tsubst_env; eauto.
        apply botLike_tsubst; auto.
      * simpl in Hb. destruct Hb as [Hb|Hb]. inversion Hb; subst; congruence.
        eapply TL_var. eapply TCWell_subst; eauto. apply binds_app_3; eauto.
        assert (TWell D1 A). 
        { eapply TCWell_binds; eauto. eapply TCWell_tail. rewrite_env ((D2 ++ [(X,B)]) ++ D1) in H. eauto. }
        apply botLike_tsubst with (X:=X) (C:=C) in Hb2; auto. rewrite tsubst_fresh in Hb2; auto.
        match goal with HH: TWell D1 A |- _ => apply TWell_ftv in HH end. apply uniq_app_2 in Hu. inversion Hu; subst. fsetdec.
Qed.

Lemma topLike_spl : forall D A B C, topLike D A -> spl A B C -> topLike D B /\ topLike D C.
Proof.
  intros D A B C H Hs. revert D H. induction Hs; intros D HT; inversion HT; subst; auto.
  - edestruct IHHs; eauto.
  - split; apply TL_all with (L:=L \u L0); intros; edestruct H1; eauto.
  - edestruct IHHs; eauto.
Qed.

Lemma topLike_spl_inv : forall D A B C, spl A B C -> topLike D B -> topLike D C -> topLike D A.
Proof.
  intros D A B C Hs. revert D. induction Hs; intros D HT1 HT2; inversion HT1; inversion HT2; subst; auto.
  apply TL_all with (L:=L \u L0 \u L1); intros. eapply H1; eauto.
Qed.

(* ---------------- subtyping: regularity / weakening ---------------- *)

Lemma sub_regular : forall D A B, algo_sub D A B -> TCWell D /\ TWell D A /\ TWell D B.
Proof.
  induction 1.
  - auto.
  - auto.
  - intuition eauto using topLike_TWell, topLike_TCWell.
  - auto.
  - intuition.
  - intuition.
  - intuition.
  - destruct IHalgo_sub as (?&?&?). split; auto. split.
    + apply TW_all with (L:=L); auto. intros. rewrite_env (nil ++ (X,A1)::D). eapply TWell_narrow.
      apply H2; auto.
    + apply TW_all with (L:=L); auto. intros. apply H2; auto.
  - intuition.
  - intuition. eapply spl_TWell_inv; eauto.
Qed.

Ltac sreg H := let a := fresh "Hr" in let b := fresh "Hr" in let c := fresh "Hr" in
  destruct (sub_regular _ _ _ H) as (a&b&c).

Lemma sub_weaken : forall D2 D3 D1 A B, algo_sub (D2 ++ D1) A B -> TCWell (D2 ++ D3 ++ D1) ->
  algo_sub (D2 ++ D3 ++ D1) A B.
Proof.
  intros. remember (D2 ++ D1) as D. generalize dependent D2.
  induction H; intros; subst; eauto using TWell_weaken, topLike_weaken.
  apply S_all with (L:=L \u dom (D2 ++ D3 ++ D1)); auto. intros.
  rewrite_env (((X,B1)::D2) ++ D3 ++ D1). eapply H2; eauto.
  simpl. apply TCWell_weaken_cons; auto. apply TWell_weaken. sreg H0; auto.
Qed.

Lemma sub_weaken_head : forall D3 D1 A B, algo_sub D1 A B -> TCWell (D3 ++ D1) -> algo_sub (D3 ++ D1) A B.
Proof. intros. apply (sub_weaken nil D3 D1); auto. Qed.

(* ---------------- subtyping: derived rules ---------------- *)

Lemma sub_inv_spl_r : forall D A B B1 B2, algo_sub D A B -> spl B B1 B2 ->
  algo_sub D A B1 /\ algo_sub D A B2.
Proof.
  intros. inversion H; subst; try (exfalso; eapply ord_spl_false; eauto; fail);
    try (inversion H0; fail);
    try (inversion H0; subst; exfalso; eapply ord_spl_false; eauto; fail).
  - inversion H0; subst. pick fresh X. exfalso. eapply ord_spl_false.
    match goal with Ho: forall X, X `notin` _ -> ord _ |- _ => apply (Ho X); auto end.
    match goal with Ho: forall X, X `notin` _ -> spl _ _ _ |- _ => apply (Ho X); auto end.
  - destruct (spl_unique _ _ _ _ _ H0 H1); subst; auto.
Qed.

Lemma lc_ord_or_spl_size : forall A, lc_typ A -> ord A \/ exists B C, spl A B C /\ tsize B < tsize A /\ tsize C < tsize A.
Proof.
  intros. destruct (ord_or_spl _ H) as [|(?&?&?)]; auto. right. do 2 eexists; split; eauto.
  apply spl_tsize; auto.
Qed.

Lemma sub_toplike : forall D A B, TWell D A -> topLike D B -> algo_sub D A B.
Proof.
  intros D A B. remember (tsize B) as n. assert (tsize B <= n) by lia. clear Heqn.
  revert B H. induction n; intros; [pose proof (tsize_pos B); lia|].
  destruct (lc_ord_or_spl_size B) as [|(B1&B2&?&?&?)]; eauto using TWell_lc, topLike_TWell.
  destruct (topLike_spl _ _ _ _ H1 H2). eapply S_and; eauto. apply IHn; auto; lia. apply IHn; auto; lia.
Qed.

Lemma sub_bot_any : forall D A, TCWell D -> TWell D A -> algo_sub D t_bot A.
Proof.
  intros D A. remember (tsize A) as n. assert (tsize A <= n) by lia. clear Heqn.
  revert A H. induction n; intros; [pose proof (tsize_pos A); lia|].
  destruct (lc_ord_or_spl_size A) as [|(B1&B2&?&?&?)]; eauto using TWell_lc.
  destruct (spl_TWell _ _ _ _ H2 H1). eapply S_and; eauto. apply IHn; auto; lia. apply IHn; auto; lia.
Qed.

Lemma sub_andl_any : forall D A B C, TWell D B -> algo_sub D A C -> algo_sub D (t_and A B) C.
Proof.
  intros D A B C. remember (tsize C) as n. assert (tsize C <= n) by lia. clear Heqn.
  revert C H. induction n; intros; [pose proof (tsize_pos C); lia|].
  sreg H1. destruct (lc_ord_or_spl_size C) as [|(B1&B2&?&?&?)]; eauto using TWell_lc.
  destruct (sub_inv_spl_r _ _ _ _ _ H1 H2). eapply S_and; eauto. apply IHn; auto; lia. apply IHn; auto; lia.
Qed.

Lemma sub_andr_any : forall D A B C, TWell D A -> algo_sub D B C -> algo_sub D (t_and A B) C.
Proof.
  intros D A B C. remember (tsize C) as n. assert (tsize C <= n) by lia. clear Heqn.
  revert C H. induction n; intros; [pose proof (tsize_pos C); lia|].
  sreg H1. destruct (lc_ord_or_spl_size C) as [|(B1&B2&?&?&?)]; eauto using TWell_lc.
  destruct (sub_inv_spl_r _ _ _ _ _ H1 H2). eapply S_and; eauto. apply IHn; auto; lia. apply IHn; auto; lia.
Qed.

Lemma sub_arrow_any : forall D A1 A2 B1 B2, algo_sub D B1 A1 -> algo_sub D A2 B2 ->
  algo_sub D (t_arrow A1 A2) (t_arrow B1 B2).
Proof.
  intros D A1 A2 B1 B2 H1. remember (tsize B2) as n. assert (tsize B2 <= n) by lia. clear Heqn.
  revert B2 H. induction n; intros; [pose proof (tsize_pos B2); lia|].
  sreg H0. sreg H1. destruct (lc_ord_or_spl_size B2) as [|(C1&C2&?&?&?)]; eauto using TWell_lc.
  destruct (sub_inv_spl_r _ _ _ _ _ H0 H2). eapply S_and. apply Sp_arrow; eauto using TWell_lc.
  apply IHn; auto; lia. apply IHn; auto; lia.
Qed.

Lemma sub_rcd_any : forall D l A B, algo_sub D A B -> algo_sub D (t_rcd l A) (t_rcd l B).
Proof.
  intros D l A B. remember (tsize B) as n. assert (tsize B <= n) by lia. clear Heqn.
  revert B H. induction n; intros; [pose proof (tsize_pos B); lia|].
  sreg H0. destruct (lc_ord_or_spl_size B) as [|(C1&C2&?&?&?)]; eauto using TWell_lc.
  destruct (sub_inv_spl_r _ _ _ _ _ H0 H1). eapply S_and. apply Sp_rcd; eauto.
  apply IHn; auto; lia. apply IHn; auto; lia.
Qed.

Lemma sub_all_any : forall L D A1 A2 B1 B2, algo_sub D B1 A1 ->
  (forall X, X `notin` L -> algo_sub ((X,B1)::D) (open_typ_wrt_typ A2 (t_tvar_f X)) (open_typ_wrt_typ B2 (t_tvar_f X))) ->
  algo_sub D (t_forall A1 A2) (t_forall B1 B2).
Proof.
  intros L D A1 A2 B1 B2 H1. remember (tsize B2) as n. assert (tsize B2 <= n) by lia. clear Heqn.
  revert B2 L H. induction n; intros; [pose proof (tsize_pos B2); lia|].
  sreg H1.
  assert (Hlc: lc_typ (t_forall B1 B2)).
  { apply lc_forall_cof with (L:=L); eauto using TWell_lc. intros. sreg (H0 X H2). eauto using TWell_lc. }
  destruct (splitf B2) as [[C1 C2]|] eqn:HE.
  - destruct (splitf_tsize _ _ _ HE).
    assert (Hs: spl (t_forall B1 B2) (t_forall B1 C1) (t_forall B1 C2)).
    { apply (spl_lc_splitf _ Hlc). simpl. rewrite HE. auto. }
    eapply S_and; eauto.
    + apply IHn with (L:=L); auto; try lia. intros X HX. destruct (sub_inv_spl_r _ _ _ _ _ (H0 X HX) (spl_open B1 B2 C1 C2 (t_tvar_f X) Hs ltac:(auto))); auto.
    + apply IHn with (L:=L); auto; try lia. intros X HX. destruct (sub_inv_spl_r _ _ _ _ _ (H0 X HX) (spl_open B1 B2 C1 C2 (t_tvar_f X) Hs ltac:(auto))); auto.
  - apply S_all with (L:=L); auto. intros.
    apply (spl_lc_splitf (open_typ_wrt_typ B2 (t_tvar_f X))). eapply open_lc; eauto.
    apply splitf_otr_none; auto.
Qed.

Lemma sub_refl : forall D A, TCWell D -> TWell D A -> algo_sub D A A.
Proof.
  intros D A. remember (tsize A) as n. assert (tsize A <= n) by lia. clear Heqn.
  revert D A H. induction n; intros; [pose proof (tsize_pos A); lia|].
  destruct A; simpl in H; inversion H1; subst; auto.
  all: try solve [apply S_top; auto | apply S_bot; auto].
  - apply sub_all_any with (L:=L \u dom D). apply IHn; auto; lia.
    intros. apply IHn; auto. rewrite tsize_open0; lia. apply TCWell_weaken_cons; auto.
  - apply sub_arrow_any; apply IHn; auto; lia.
  - eapply S_and. apply Sp_and; eauto using TWell_lc.
    apply sub_andl_any; auto. apply IHn; auto; lia.
    apply sub_andr_any; auto. apply IHn; auto; lia.
  - apply sub_rcd_any; apply IHn; auto; lia.
Qed.

(* ---------------- subtyping: substitution ---------------- *)

Lemma sub_subst : forall D2 X B D1 S T C, algo_sub (D2 ++ (X,B)::D1) S T -> TWell D1 C ->
  (botLike B -> topLike D1 C) -> algo_sub (tsubst_env X C D2 ++ D1) (tsubst X C S) (tsubst X C T).
Proof.
  intros. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  assert (lc_typ C) by eauto using TWell_lc.
  induction H; intros; subst; simpl.
  - eqd. apply sub_refl. eapply TCWell_subst; eauto. apply TWell_weaken_head; auto.
    apply S_var. eapply TCWell_subst; eauto.
    replace (t_tvar_f X0) with (tsubst X C (t_tvar_f X0)) by (simpl; eqd; auto; congruence).
    eapply TWell_subst; eauto.
  - apply S_int. eapply TCWell_subst; eauto.
  - apply sub_toplike. eapply TWell_subst; eauto. eapply topLike_subst; eauto.
  - apply sub_bot_any. eapply TCWell_subst; eauto. eapply TWell_subst; eauto.
  - apply sub_andl_any; eauto. eapply TWell_subst; eauto.
  - apply sub_andr_any; eauto. eapply TWell_subst; eauto.
  - apply sub_arrow_any; eauto.
  - apply sub_all_any with (L:=L \u {{X}}); eauto. intros.
    rewrite <- !tsubst_open_var; auto. rewrite_env (tsubst_env X C ((X0,B1)::D2) ++ D1). eauto.
  - apply sub_rcd_any; eauto.
  - eapply S_and. apply spl_tsubst; eauto. eauto. eauto.
Qed.


(* ===== S3 ===== *)

Lemma TCWell_cons_cons : forall D X Y B, TCWell D -> TWell D B -> X `notin` dom D -> Y `notin` dom D -> X <> Y ->
  TCWell ((X,B)::(Y,B)::D).
Proof.
  intros. apply TCWell_weaken_cons. apply TCWell_weaken_cons; auto.
  rewrite_env ([(Y,B)] ++ D). apply TWell_weaken_head; auto. simpl. fsetdec.
Qed.

Lemma sub_rename : forall D B A C X Y, algo_sub ((X,B)::D) (open_typ_wrt_typ A (t_tvar_f X)) (open_typ_wrt_typ C (t_tvar_f X)) ->
  X `notin` ftv A \u ftv C \u dom D -> Y `notin` dom D ->
  algo_sub ((Y,B)::D) (open_typ_wrt_typ A (t_tvar_f Y)) (open_typ_wrt_typ C (t_tvar_f Y)).
Proof.
  intros. destruct (X == Y). subst; auto.
  sreg H. apply TCWell_cons_inv in Hr as (?&?&?).
  unfold open_typ_wrt_typ. rewrite (tsubst_intro A X), (tsubst_intro C X) by fsetdec.
  rewrite_env (tsubst_env X (t_tvar_f Y) nil ++ ((Y,B)::D)).
  eapply sub_subst with (B:=B).
  - rewrite_env ([(X,B)] ++ [(Y,B)] ++ D). apply sub_weaken. simpl; auto.
    simpl. apply TCWell_cons_cons; auto.
  - econstructor. simpl; eauto.
  - intros. eapply TL_var; simpl; eauto. apply TCWell_weaken_cons; auto.
Qed.

Lemma topLike_rename : forall D B A X Y, topLike ((X,B)::D) (open_typ_wrt_typ A (t_tvar_f X)) ->
  X `notin` ftv A \u dom D -> Y `notin` dom D ->
  topLike ((Y,B)::D) (open_typ_wrt_typ A (t_tvar_f Y)).
Proof.
  intros. destruct (X == Y). subst; auto.
  pose proof (topLike_TCWell _ _ H). apply TCWell_cons_inv in H2 as (?&?&?).
  unfold open_typ_wrt_typ. rewrite (tsubst_intro A X) by fsetdec.
  rewrite_env (tsubst_env X (t_tvar_f Y) nil ++ ((Y,B)::D)).
  eapply topLike_subst with (B:=B).
  - rewrite_env ([(X,B)] ++ [(Y,B)] ++ D). apply topLike_weaken. simpl; auto.
    simpl. apply TCWell_cons_cons; auto.
  - econstructor. simpl; eauto.
  - intros. eapply TL_var; simpl; eauto. apply TCWell_weaken_cons; auto.
Qed.

Lemma TWell_rename : forall D B A X Y, TWell ((X,B)::D) (open_typ_wrt_typ A (t_tvar_f X)) ->
  X `notin` ftv A ->
  TWell ((Y,B)::D) (open_typ_wrt_typ A (t_tvar_f Y)).
Proof.
  intros. destruct (X == Y). subst; auto.
  unfold open_typ_wrt_typ. rewrite (tsubst_intro A X) by fsetdec.
  rewrite_env (tsubst_env X (t_tvar_f Y) nil ++ ((Y,B)::D)).
  eapply TWell_subst with (B:=B).
  - rewrite_env ([(X,B)] ++ [(Y,B)] ++ D). apply TWell_weaken. simpl; auto.
  - econstructor. simpl; eauto.
Qed.

Lemma sub_botLike : forall D A B, algo_sub D A B -> botLike B -> botLike A.
Proof.
  induction 1; intros Hb; try (inversion Hb; fail).
  - exfalso. eapply topLike_botLike_false; eauto.
  - auto.
  - apply BL_andl; auto. eapply TWell_lc; eauto.
  - apply BL_andr; auto. eapply TWell_lc; eauto.
  - destruct (botLike_spl _ _ _ Hb H); auto.
Qed.

Lemma sub_topLike : forall D A B, algo_sub D A B -> topLike D A -> topLike D B.
Proof.
  induction 1; intros Ht; auto; try solve [inversion Ht].
  all: try solve [inversion Ht; subst; auto].
  all: try solve [eapply topLike_spl_inv; eauto].
  - inversion Ht; subst. constructor; auto. sreg H0; auto.
  - inversion Ht; subst. apply TL_all with (L:=L \u L0). intros. apply H2; auto.
    rewrite_env (nil ++ (X,B1)::D). eapply topLike_narrow; eauto. sreg H0; auto.
    intros. eapply sub_botLike; eauto.
Qed.

Lemma sub_narrow : forall D2 X B B' D1 S T, algo_sub (D2 ++ (X,B)::D1) S T -> algo_sub D1 B' B ->
  algo_sub (D2 ++ (X,B')::D1) S T.
Proof.
  intros D2 X B B' D1 S T H Hs. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  sreg Hs.
  induction H; intros; subst.
  - apply S_var. eapply TCWell_narrow; eauto. eapply TWell_narrow; eauto.
  - apply S_int. eapply TCWell_narrow; eauto.
  - apply S_top; auto. eapply TWell_narrow; eauto. eapply topLike_narrow; eauto.
    intros. eapply sub_botLike; eauto.
  - apply S_bot; auto. eapply TCWell_narrow; eauto. eapply TWell_narrow; eauto.
  - apply S_andl; eauto. eapply TWell_narrow; eauto.
  - apply S_andr; eauto. eapply TWell_narrow; eauto.
  - apply S_arrow; eauto.
  - apply S_all with (L:=L); eauto. intros. rewrite_env (((X0,B1)::D2) ++ (X,B')::D1). eauto.
  - apply S_rcd; eauto.
  - eapply S_and; eauto.
Qed.

Lemma sub_inv_spl_l : forall D A A1 A2 B, spl A A1 A2 -> algo_sub D A B -> ord B ->
  algo_sub D A1 B \/ algo_sub D A2 B.
Proof.
  intros D A A1 A2 B Hs H. revert A1 A2 Hs. induction H; intros A1' A2' Hs Ho; try (inversion Hs; fail).
  - left. apply S_top; auto. destruct (spl_TWell _ _ _ _ Hs H); auto.
  - inversion Hs; subst; auto.
  - inversion Hs; subst; auto.
  - inversion Hs; subst. match goal with Hsp: spl B1 _ _ |- _ => destruct (IHalgo_sub2 _ _ Hsp H) end.
    left; apply S_arrow; auto. right; apply S_arrow; auto.
  - inversion Hs; subst. pick fresh X.
    match goal with Hsp: forall X, X `notin` _ -> spl _ _ _ |- _ => rename Hsp into HsX end.
    destruct (H2 X ltac:(auto) _ _ (HsX X ltac:(auto)) (H X ltac:(auto))).
    + left. apply S_all with (L:=L \u L0 \u dom D \u {{X}} \u ftv C1 \u ftv B2); auto. intros.
      eapply sub_rename; eauto.
    + right. apply S_all with (L:=L \u L0 \u dom D \u {{X}} \u ftv C2 \u ftv B2); auto. intros.
      eapply sub_rename; eauto.
  - inversion Hs; subst. match goal with Hsp: spl A _ _ |- _ => destruct (IHalgo_sub _ _ Hsp H) end.
    left; apply S_rcd; auto. right; apply S_rcd; auto.
  - exfalso. eapply ord_spl_false; eauto.
Qed.

Lemma sub_bot_l : forall D A C, algo_sub D A t_bot -> TWell D C -> algo_sub D A C.
Proof.
  intros D A C H. remember t_bot as B. induction H; intros; subst; try discriminate.
  - inversion H1.
  - apply sub_bot_any; auto.
  - apply sub_andl_any; auto.
  - apply sub_andr_any; auto.
  - inversion H.
Qed.

Lemma sub_trans_n : forall n A B C D, tsize A + tsize B + tsize C <= n ->
  algo_sub D A B -> algo_sub D B C -> algo_sub D A C.
Proof.
  induction n; intros A B C D Hn H1 H2; [pose proof (tsize_pos A); lia|].
  sreg H1. sreg H2.
  destruct (lc_ord_or_spl_size C) as [HoC|(C1&C2&HsC&?&?)]; eauto using TWell_lc.
  2:{ destruct (sub_inv_spl_r _ _ _ _ _ H2 HsC). eapply S_and; eauto; eapply IHn; eauto; lia. }
  destruct (lc_ord_or_spl_size B) as [HoB|(B1&B2&HsB&?&?)]; eauto using TWell_lc.
  2:{ destruct (sub_inv_spl_r _ _ _ _ _ H1 HsB) as [HA1 HA2].
      destruct (sub_inv_spl_l _ _ _ _ _ HsB H2 HoC) as [HB|HB].
      apply IHn with (B:=B1); auto; lia. apply IHn with (B:=B2); auto; lia. }
  inversion H2; subst; try (exfalso; eapply ord_spl_false; eauto; fail); try (inversion HoB; fail).
  - auto.
  - auto.
  - apply S_top; auto.
  - apply sub_bot_l; auto.
  - (* arrow *)
    inversion H1; subst; try (exfalso; eapply ord_spl_false; [exact HoB|eauto]; fail).
    + apply S_top; auto. eapply sub_topLike; eauto.
    + apply S_bot; auto.
    + apply S_andl; auto. apply IHn with (B := t_arrow A1 B1); auto. simpl in *; lia.
    + apply S_andr; auto. apply IHn with (B := t_arrow A1 B1); auto. simpl in *; lia.
    + apply S_arrow; auto; [apply IHn with (B:=A1) | apply IHn with (B:=B1)]; auto; simpl in *; lia.
  - (* forall *)
    inversion H1; subst; try (exfalso; eapply ord_spl_false; [exact HoB|eauto]; fail).
    + apply S_top; auto. eapply sub_topLike; eauto.
    + apply S_bot; auto.
    + apply S_andl; auto. apply IHn with (B := t_forall A1 A2); auto. simpl in *; lia.
    + apply S_andr; auto. apply IHn with (B := t_forall A1 A2); auto. simpl in *; lia.
    + rename L0 into L'. apply S_all with (L:=L \u L'); auto.
      apply IHn with (B:=A1); auto; simpl in *; lia.
      intros. apply IHn with (B := open_typ_wrt_typ A2 (t_tvar_f X)).
      simpl in *. rewrite !tsize_open0. lia.
      rewrite_env (nil ++ (X,B1)::D). eapply sub_narrow; eauto.
      eauto.
  - (* rcd *)
    inversion H1; subst; try (exfalso; eapply ord_spl_false; [exact HoB|eauto]; fail).
    + apply S_top; auto. eapply sub_topLike; eauto.
    + apply S_bot; auto.
    + apply S_andl; auto. apply IHn with (B := t_rcd l A0); auto. simpl in *; lia.
    + apply S_andr; auto. apply IHn with (B := t_rcd l A0); auto. simpl in *; lia.
    + apply S_rcd; auto. apply IHn with (B:=A0); auto; simpl in *; lia.
  - exfalso; eapply ord_spl_false; [exact HoC|eauto].
Qed.

Lemma sub_trans : forall D A B C, algo_sub D A B -> algo_sub D B C -> algo_sub D A C.
Proof. intros. eapply sub_trans_n; eauto. Qed.

(* ===== DJ ===== *)

Lemma topLike_dec_n : forall n D A, tsize A <= n -> TCWell D -> TWell D A -> topLike D A \/ ~ topLike D A.
Proof.
  induction n; intros D A Hs HC HW; [pose proof (tsize_pos A); lia|].
  inversion HW; subst; simpl in Hs.
  - left; auto.
  - right; intro HH; inversion HH.
  - right; intro HH; inversion HH.
  - assert (TWell D A0) by (eapply TCWell_binds; eauto).
    destruct (botLike_dec A0) as [Hb|Hb]. eapply TWell_lc; eauto.
    left; eauto.
    right; intro HH; inversion HH; subst.
    match goal with H1: binds X ?A1 D, H2: binds X ?A2 D |- _ => assert (A1 = A2) by (eapply binds_unique; eauto using TCWell_uniq) end. subst; auto.
  - destruct (IHn D A0) as [|Hn]; auto; try lia. right; intro HH; inversion HH; subst; auto.
  - destruct (IHn D B) as [|Hn]; auto; try lia. right; intro HH; inversion HH; subst; auto.
  - destruct (IHn D A0) as [|Hn]; auto; try lia. destruct (IHn D B) as [|Hn]; auto; try lia.
    right; intro HH; inversion HH; subst; auto. right; intro HH; inversion HH; subst; auto.
  - pick fresh X.
    destruct (IHn ((X,A0)::D) (open_typ_wrt_typ B (t_tvar_f X))) as [Ht|Hn].
    rewrite tsize_open0; lia. apply TCWell_weaken_cons; auto. apply H0; auto.
    + left. apply TL_all with (L:=dom D \u ftv B \u {{X}}). intros. eapply topLike_rename; eauto.
    + right; intro HH; inversion HH; subst. pick fresh Y. apply Hn.
      eapply topLike_rename with (X:=Y); eauto.
Qed.

Lemma topLike_dec : forall D A, TCWell D -> TWell D A -> topLike D A \/ ~ topLike D A.
Proof. intros. eapply topLike_dec_n; eauto. Qed.

Lemma sub_top_inv : forall D A, algo_sub D t_top A -> topLike D A.
Proof.
  intros D A H. remember t_top as T. induction H; subst; try discriminate; auto.
  eapply topLike_spl_inv; eauto.
Qed.

(* ---------------- disjointness ---------------- *)

Lemma dax_lc : forall A B, disjoint_axiom A B -> lc_typ A /\ lc_typ B.
Proof. induction 1; auto. Qed.

Lemma dax_symm : forall A B, disjoint_axiom A B -> disjoint_axiom B A.
Proof. induction 1; eauto. Qed.

Lemma dax_tsubst : forall A B X C, disjoint_axiom A B -> lc_typ C ->
  disjoint_axiom (tsubst X C A) (tsubst X C B).
Proof.
  induction 1; intros; simpl; constructor; auto using tsubst_lc;
  try (apply (tsubst_lc (t_forall _ _)); auto).
Qed.

Lemma disjoint_regular : forall D A B, disjoint D A B -> TCWell D /\ TWell D A /\ TWell D B.
Proof.
  induction 1.
  - auto.
  - pose proof (topLike_regular _ _ H0). intuition.
  - pose proof (topLike_regular _ _ H0). intuition.
  - intuition.
  - intuition.
  - split; [|split].
    + pick fresh X. destruct (H2 X ltac:(auto)) as (?&?&?). apply TCWell_cons_inv in H3; intuition.
    + apply TW_all with (L:=L); auto. intros. rewrite_env (nil ++ (X,A1)::D). eapply TWell_narrow.
      apply H2; auto.
    + apply TW_all with (L:=L); auto. intros. rewrite_env (nil ++ (X,A2)::D). eapply TWell_narrow.
      apply H2; auto.
  - sreg H0. intuition eauto.
  - sreg H0. intuition eauto.
  - intuition. eapply spl_TWell_inv; eauto.
  - intuition. eapply spl_TWell_inv; eauto.
Qed.

Ltac dreg H := let a := fresh "Hd" in let b := fresh "Hd" in let c := fresh "Hd" in
  destruct (disjoint_regular _ _ _ H) as (a&b&c).

Lemma disjoint_weaken : forall D2 D3 D1 A B, disjoint (D2 ++ D1) A B -> TCWell (D2 ++ D3 ++ D1) ->
  disjoint (D2 ++ D3 ++ D1) A B.
Proof.
  intros D2 D3 D1 A B H HC. remember (D2 ++ D1) as D. generalize dependent D2.
  induction H; intros; subst.
  - apply D_ax; auto using TWell_weaken.
  - apply D_topl; auto using TWell_weaken, topLike_weaken.
  - apply D_topr; auto using TWell_weaken, topLike_weaken.
  - apply D_arrow; auto using TWell_weaken.
  - apply D_rcdEq; auto.
  - apply D_all with (L:=L \u dom (D2 ++ D3 ++ D1)); auto using TWell_weaken. intros.
    rewrite_env (((X, t_and A1 A2)::D2) ++ D3 ++ D1).
    match goal with IH: forall X, X `notin` L -> forall D2, _ |- _ => apply IH end; auto.
    simpl. apply TCWell_weaken_cons; auto. apply TWell_weaken. constructor; auto.
  - eapply D_varl; eauto using binds_weaken, sub_weaken.
  - eapply D_varr; eauto using binds_weaken, sub_weaken.
  - eapply D_andl; eauto.
  - eapply D_andr; eauto.
Qed.

Lemma disjoint_weaken_head : forall D3 D1 A B, disjoint D1 A B -> TCWell (D3 ++ D1) -> disjoint (D3 ++ D1) A B.
Proof. intros. apply (disjoint_weaken nil D3 D1); auto. Qed.

Lemma sub_and_mono_r : forall D C1 B1 A1, algo_sub D B1 A1 -> TWell D C1 -> algo_sub D (t_and C1 B1) (t_and C1 A1).
Proof.
  intros. sreg H. eapply S_and. apply Sp_and; eauto using TWell_lc.
  apply sub_andl_any; auto. apply sub_refl; auto.
  apply sub_andr_any; auto.
Qed.

Lemma sub_and_swap : forall D A1 A2, TCWell D -> TWell D A1 -> TWell D A2 -> algo_sub D (t_and A2 A1) (t_and A1 A2).
Proof.
  intros. eapply S_and. apply Sp_and; eauto using TWell_lc.
  apply sub_andr_any; auto. apply sub_refl; auto.
  apply sub_andl_any; auto. apply sub_refl; auto.
Qed.

Lemma disjoint_narrow : forall D2 X B B' D1 S T, disjoint (D2 ++ (X,B)::D1) S T -> algo_sub D1 B' B ->
  disjoint (D2 ++ (X,B')::D1) S T.
Proof.
  intros D2 X B B' D1 S T H Hs. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  sreg Hs.
  assert (Hbl: botLike B -> botLike B') by (intros; eapply sub_botLike; eauto).
  induction H; intros; subst.
  - apply D_ax; eauto using TWell_narrow, TCWell_narrow.
  - apply D_topl; eauto using TWell_narrow, topLike_narrow.
  - apply D_topr; eauto using TWell_narrow, topLike_narrow.
  - apply D_arrow; eauto using TWell_narrow.
  - apply D_rcdEq; auto.
  - apply D_all with (L:=L); eauto using TWell_narrow. intros.
    rewrite_env (((X0, t_and A1 A2)::D2) ++ (X,B')::D1). eauto.
  - assert (TCWell (D2 ++ (X,B')::D1)) by (sreg H0; eapply TCWell_narrow; eauto).
    pose proof (TCWell_uniq _ (proj1 (sub_regular _ _ _ H0))).
    destruct (X0 == X); subst.
    + apply binds_mid_eq in H; auto. subst.
      eapply D_varl. apply binds_app_3. simpl; eauto.
      eapply sub_trans. rewrite_env ((D2 ++ [(X,B')]) ++ D1). apply sub_weaken_head. eauto.
      simpl_env; auto. eapply sub_narrow; eauto.
    + eapply D_varl. 2: eapply sub_narrow; eauto.
      apply binds_app_1 in H. destruct H. apply binds_app_2; auto.
      apply binds_app_3. simpl in *. destruct H. inversion H; subst; congruence. auto.
  - assert (TCWell (D2 ++ (X,B')::D1)) by (sreg H0; eapply TCWell_narrow; eauto).
    pose proof (TCWell_uniq _ (proj1 (sub_regular _ _ _ H0))).
    destruct (X0 == X); subst.
    + apply binds_mid_eq in H; auto. subst.
      eapply D_varr. apply binds_app_3. simpl; eauto.
      eapply sub_trans. rewrite_env ((D2 ++ [(X,B')]) ++ D1). apply sub_weaken_head. eauto.
      simpl_env; auto. eapply sub_narrow; eauto.
    + eapply D_varr. 2: eapply sub_narrow; eauto.
      apply binds_app_1 in H. destruct H. apply binds_app_2; auto.
      apply binds_app_3. simpl in *. destruct H. inversion H; subst; congruence. auto.
  - eapply D_andl; eauto.
  - eapply D_andr; eauto.
Qed.

Lemma disjoint_symm : forall D A B, disjoint D A B -> disjoint D B A.
Proof.
  induction 1.
  - apply D_ax; auto. apply dax_symm; auto.
  - apply D_topr; auto.
  - apply D_topl; auto.
  - apply D_arrow; auto.
  - apply D_rcdEq; auto.
  - apply D_all with (L:=L); auto. intros.
    rewrite_env (nil ++ (X, t_and A2 A1)::D). apply disjoint_narrow with (B := t_and A1 A2).
    apply H2; auto. apply sub_and_swap; auto. pick fresh Y. dreg (H1 Y ltac:(auto)).
    apply TCWell_cons_inv in Hd; intuition.
  - eapply D_varr; eauto.
  - eapply D_varl; eauto.
  - eapply D_andr; eauto.
  - eapply D_andl; eauto.
Qed.

Lemma disjoint_botLike : forall D A C, disjoint D A C -> botLike C -> topLike D A.
Proof.
  induction 1; intros Hb; try (inversion Hb; fail).
  - inversion H2; subst; inversion Hb.
  - auto.
  - exfalso. eapply topLike_botLike_false; eauto.
  - eapply TL_var; eauto. sreg H0; auto. eapply sub_botLike; eauto.
  - eapply topLike_spl_inv; eauto.
  - destruct (botLike_spl _ _ _ Hb H); auto.
Qed.

Lemma disjoint_spl_r : forall D C A A1 A2, disjoint D C A -> spl A A1 A2 ->
  disjoint D C A1 /\ disjoint D C A2.
Proof.
  intros D C A A1 A2 H. revert A1 A2. induction H; intros A1' A2' Hs.
  - destruct (spl_TWell _ _ _ _ Hs H1). destruct (spl_lc _ _ _ Hs) as (?&?&?).
    inversion H2; subst; inversion Hs; subst; split; apply D_ax; auto.
    all: constructor; auto;
      repeat match goal with H: lc_typ (?f _ _) |- _ => inversion H; subst; clear H end; auto.
  - destruct (spl_TWell _ _ _ _ Hs H). split; apply D_topl; auto.
  - destruct (topLike_spl _ _ _ _ H0 Hs). split; apply D_topr; auto.
  - inversion Hs; subst. match goal with Hsp: spl B2 _ _ |- _ => destruct (IHdisjoint _ _ Hsp) end.
    destruct (spl_TWell _ _ _ _ Hs H0). split; apply D_arrow; auto.
  - inversion Hs; subst. match goal with Hsp: spl B _ _ |- _ => destruct (IHdisjoint _ _ Hsp) end.
    split; apply D_rcdEq; auto.
  - inversion Hs; subst. split; apply D_all with (L:=L \u L0); auto; intros; edestruct H2; eauto.
  - destruct (sub_inv_spl_r _ _ _ _ _ H0 Hs). split; eapply D_varl; eauto.
  - inversion Hs.
  - destruct (IHdisjoint1 _ _ Hs). destruct (IHdisjoint2 _ _ Hs). split; eapply D_andl; eauto.
  - destruct (spl_unique _ _ _ _ _ H Hs); subst. auto.
Qed.

Lemma disjoint_spl_l : forall D C A A1 A2, disjoint D A C -> spl A A1 A2 ->
  disjoint D A1 C /\ disjoint D A2 C.
Proof.
  intros. apply disjoint_symm in H. destruct (disjoint_spl_r _ _ _ _ _ H H0).
  split; apply disjoint_symm; auto.
Qed.

Lemma dax_arrow_r : forall C A1 A2 B1 B2, disjoint_axiom C (t_arrow A1 A2) -> lc_typ (t_arrow B1 B2) ->
  disjoint_axiom C (t_arrow B1 B2).
Proof. intros. inversion H; subst; inversion H0; subst; constructor; auto. Qed.

Lemma dax_all_r : forall C A1 A2 B1 B2, disjoint_axiom C (t_forall A1 A2) -> lc_typ (t_forall B1 B2) ->
  disjoint_axiom C (t_forall B1 B2).
Proof. intros. inversion H; subst; inversion H0; subst; constructor; auto. Qed.

Lemma dax_rcd_r : forall C l A B, disjoint_axiom C (t_rcd l A) -> lc_typ B ->
  disjoint_axiom C (t_rcd l B).
Proof. intros. inversion H; subst; constructor; auto. Qed.

Lemma disjoint_sub_n : forall n D C A B, tsize C + tsize A + tsize B <= n ->
  disjoint D C A -> algo_sub D A B -> disjoint D C B.
Proof.
  induction n; intros D C A B Hn H1 H2; [pose proof (tsize_pos C); lia|].
  dreg H1. sreg H2.
  destruct (lc_ord_or_spl_size B) as [HoB|(B1&B2&HsB&?&?)]; eauto using TWell_lc.
  2:{ destruct (sub_inv_spl_r _ _ _ _ _ H2 HsB). eapply D_andr; eauto; eapply IHn; eauto; lia. }
  destruct (lc_ord_or_spl_size A) as [HoA|(A1&A2&HsA&?&?)]; eauto using TWell_lc.
  2:{ destruct (disjoint_spl_r _ _ _ _ _ H1 HsA) as [Hj1 Hj2].
      destruct (sub_inv_spl_l _ _ _ _ _ HsA H2 HoB) as [HB|HB].
      apply IHn with (A:=A1); auto; lia. apply IHn with (A:=A2); auto; lia. }
  destruct (lc_ord_or_spl_size C) as [HoC|(C1&C2&HsC&?&?)]; eauto using TWell_lc.
  2:{ destruct (disjoint_spl_l _ _ _ _ _ H1 HsC) as [Hj1 Hj2].
      eapply D_andl; eauto; [apply IHn with (A:=A) | apply IHn with (A:=A)]; auto; lia. }
  inversion H2; subst; try (exfalso; eapply ord_spl_false; [exact HoB|eauto]; fail); try (inversion HoA; fail).
  - auto.
  - auto.
  - apply D_topr; auto.
  - apply D_topl; auto. eapply disjoint_botLike; eauto.
  - (* arrow *)
    inversion H1; subst; try (exfalso; eapply ord_spl_false; [exact HoC|eauto]; fail);
      try (exfalso; eapply ord_spl_false; [exact HoA|eauto]; fail).
    + apply D_ax; auto. eapply dax_arrow_r; eauto. eapply TWell_lc; eauto.
    + apply D_topl; auto.
    + apply D_topr; auto. eapply sub_topLike; eauto.
    + apply D_arrow; auto. apply IHn with (A:=B1); auto. simpl in *; lia.
    + eapply D_varl; eauto. eapply sub_trans; eauto.
  - (* forall *)
    inversion H1; subst; try (exfalso; eapply ord_spl_false; [exact HoC|eauto]; fail);
      try (exfalso; eapply ord_spl_false; [exact HoA|eauto]; fail).
    + apply D_ax; auto. eapply dax_all_r; eauto. eapply TWell_lc; eauto.
    + apply D_topl; auto.
    + apply D_topr; auto. eapply sub_topLike; eauto.
    + assert (TWell D B1) by (inversion Hr1; auto).
      apply D_all with (L := L \u L0 \u dom D); auto.
      intros X HX. apply IHn with (A := open_typ_wrt_typ A2 (t_tvar_f X)).
      * simpl in Hn. rewrite !tsize_open0. lia.
      * rewrite_env (nil ++ (X, t_and A0 B1)::D). apply disjoint_narrow with (B := t_and A0 A1).
        simpl. apply H10; auto. apply sub_and_mono_r; auto.
      * rewrite_env (nil ++ (X, t_and A0 B1)::D). apply sub_narrow with (B := B1).
        simpl; auto. apply sub_andr_any; auto. apply sub_refl; auto.
    + eapply D_varl; eauto. eapply sub_trans; eauto.
  - (* rcd *)
    inversion H1; subst; try (exfalso; eapply ord_spl_false; [exact HoC|eauto]; fail);
      try (exfalso; eapply ord_spl_false; [exact HoA|eauto]; fail).
    + apply D_ax; auto. eapply dax_rcd_r; eauto. inversion Hr1; subst; eapply TWell_lc; eauto.
    + apply D_topl; auto.
    + apply D_topr; auto. eapply sub_topLike; eauto.
    + apply D_rcdEq; auto. apply IHn with (A:=A0); auto. simpl in *; lia.
    + eapply D_varl; eauto. eapply sub_trans; eauto.
Qed.

Lemma disjoint_sub : forall D C A B, disjoint D C A -> algo_sub D A B -> disjoint D C B.
Proof. intros. eapply disjoint_sub_n; eauto. Qed.

Lemma disjoint_sub_l : forall D C A B, disjoint D A C -> algo_sub D A B -> disjoint D B C.
Proof. intros. apply disjoint_symm. eapply disjoint_sub; eauto. apply disjoint_symm; auto. Qed.

Lemma binds_subst_ne : forall D2 X B D1 Y A C, TCWell (D2 ++ (X,B)::D1) -> binds Y A (D2 ++ (X,B)::D1) ->
  Y <> X -> binds Y (tsubst X C A) (tsubst_env X C D2 ++ D1).
Proof.
  intros. apply binds_app_1 in H0. destruct H0.
  - apply binds_app_2. apply binds_tsubst_env; auto.
  - simpl in H0. destruct H0. inversion H0; subst; congruence.
    apply binds_app_3. rewrite tsubst_fresh; auto.
    assert (TWell D1 A).
    { eapply TCWell_binds; eauto. eapply TCWell_tail. rewrite_env ((D2 ++ [(X,B)]) ++ D1) in H. eauto. }
    apply TWell_ftv in H2. pose proof (TCWell_uniq _ H) as Hu. apply uniq_app_2 in Hu.
    inversion Hu; subst. fsetdec.
Qed.

Lemma binds_subst_eq : forall D2 X B D1 A, TCWell (D2 ++ (X,B)::D1) -> binds X A (D2 ++ (X,B)::D1) ->
  A = B /\ TWell D1 B /\ X `notin` ftv B.
Proof.
  intros. pose proof (TCWell_uniq _ H) as Hu. apply binds_mid_eq in H0; auto. subst.
  assert (TCWell ((X,B)::D1)). eapply TCWell_tail. rewrite_env ((D2) ++ (X,B)::D1) in H. eauto.
  apply TCWell_cons_inv in H0 as (?&?&?). split; auto. split; auto.
  apply TWell_ftv in H1. fsetdec.
Qed.

Lemma disjoint_subst : forall D2 X B D1 S T C, disjoint (D2 ++ (X,B)::D1) S T -> disjoint D1 C B ->
  disjoint (tsubst_env X C D2 ++ D1) (tsubst X C S) (tsubst X C T).
Proof.
  intros D2 X B D1 S T C H Hd. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  dreg Hd. assert (lc_typ C) by eauto using TWell_lc.
  assert (Hbl: botLike B -> topLike D1 C) by (intros; eapply disjoint_botLike; eauto).
  induction H; intros; subst; simpl.
  - apply D_ax; eauto using TCWell_subst, TWell_subst, dax_tsubst.
  - apply D_topl; eauto using TWell_subst, topLike_subst.
  - apply D_topr; eauto using TWell_subst, topLike_subst.
  - apply D_arrow; auto.
    eapply (TWell_subst _ _ _ _ (t_arrow A1 A2)); eauto.
    eapply (TWell_subst _ _ _ _ (t_arrow B1 B2)); eauto.
  - apply D_rcdEq; auto.
  - apply D_all with (L := L \u {{X}}); eauto using TWell_subst. intros.
    rewrite <- !tsubst_open_var; auto.
    rewrite_env (tsubst_env X C ((X0, t_and A1 A2)::D2) ++ D1). eauto.
  - assert (HC: TCWell (D2 ++ (X,B)::D1)) by (match goal with Hs: algo_sub _ _ _ |- _ => sreg Hs; auto end).
    assert (HC': TCWell (tsubst_env X C D2 ++ D1)) by (eapply TCWell_subst; eauto).
    eqd.
    + destruct (binds_subst_eq _ _ _ _ _ HC H) as (?&?&?). subst.
      apply disjoint_sub with (A := B). apply disjoint_weaken_head; auto.
      rewrite <- (tsubst_fresh B X C); auto. eapply sub_subst; eauto.
    + eapply D_varl. eapply binds_subst_ne; eauto. eapply sub_subst; eauto.
  - assert (HC: TCWell (D2 ++ (X,B)::D1)) by (match goal with Hs: algo_sub _ _ _ |- _ => sreg Hs; auto end).
    assert (HC': TCWell (tsubst_env X C D2 ++ D1)) by (eapply TCWell_subst; eauto).
    eqd.
    + destruct (binds_subst_eq _ _ _ _ _ HC H) as (?&?&?). subst.
      apply disjoint_symm. apply disjoint_sub with (A := B). apply disjoint_weaken_head; auto.
      rewrite <- (tsubst_fresh B X C); auto. eapply sub_subst; eauto.
    + eapply D_varr. eapply binds_subst_ne; eauto. eapply sub_subst; eauto.
  - eapply D_andl; eauto using spl_tsubst.
  - eapply D_andr; eauto using spl_tsubst.
Qed.

(* ===== T1 ===== *)

(* A relaxed typing relation used as the invariant *)
Inductive Typ2 : tctx -> ctx -> exp -> dirflag -> typ -> Prop :=
 | T2_top : forall D G, TCWell D -> CWell D G -> uniq G -> Typ2 D G e_top Inf t_top
 | T2_lit : forall D G i, TCWell D -> CWell D G -> uniq G -> Typ2 D G (e_lit i) Inf t_int
 | T2_var : forall D G x A, TCWell D -> CWell D G -> binds x A G -> uniq G -> Typ2 D G (e_var_f x) Inf A
 | T2_abs : forall L D G A e B1 B2, algo_sub D B1 A ->
     (forall x, x `notin` L -> Typ2 D ((x,A)::G) (open_exp_wrt_exp e (e_var_f x)) Chk B2) ->
     Typ2 D G (e_abs A e) Chk (t_arrow B1 B2)
 | T2_app : forall D G e1 e2 C A B, Typ2 D G e1 Inf A -> appDist A (t_arrow B C) ->
     Typ2 D G e2 Chk B -> Typ2 D G (e_app e1 e2) Inf C
 | T2_tabs : forall L D G e A B, CWell D G ->
     (forall X, X `notin` L -> Typ2 ((X,A)::D) G (open_exp_wrt_typ e (t_tvar_f X)) Chk (open_typ_wrt_typ B (t_tvar_f X))) ->
     Typ2 D G (e_tabs e) Chk (t_forall A B)
 | T2_tapp : forall D G e A C2 B C1, Typ2 D G e Inf B -> appDist B (t_forall C1 C2) -> disjoint D A C1 ->
     Typ2 D G (e_tapp e A) Inf (open_typ_wrt_typ C2 A)
 | T2_proj : forall D G e l C A, Typ2 D G e Inf A -> appDist A (t_rcd l C) -> Typ2 D G (e_proj e l) Inf C
 | T2_rcd : forall D G l e A, Typ2 D G e Chk A -> Typ2 D G (e_rcd l e) Chk (t_rcd l A)
 | T2_merge : forall D G e1 e2 A B, Typ2 D G e1 Inf A -> Typ2 D G e2 Inf B -> Typ2 D G (e_merge e1 e2) Inf (t_and A B)
 | T2_mergespl : forall D G e1 e2 A B C, spl C A B -> Typ2 D G e1 Inf A -> Typ2 D G e2 Inf B ->
     Typ2 D G (e_merge e1 e2) Inf C
 | T2_inter : forall D G e A B, Typ2 D G e Chk A -> Typ2 D G e Chk B -> Typ2 D G e Chk (t_and A B)
 | T2_anno : forall D G e A, Typ2 D G e Chk A -> Typ2 D G (e_anno e A) Inf A
 | T2_fix : forall L D G A e,
     (forall x, x `notin` L -> Typ2 D ((x,A)::G) (open_exp_wrt_exp e (e_var_f x)) Chk A) ->
     Typ2 D G (e_fixpoint A e) Inf A
 | T2_sub : forall D G e B A, Typ2 D G e Inf A -> algo_sub D A B -> Typ2 D G e Chk B.

#[export] Hint Constructors Typ2 : core.

(* ---------- CWell ---------- *)

Lemma CWell_binds : forall D G x A, CWell D G -> binds x A G -> TWell D A.
Proof.
  induction 1; intros. inversion H. simpl in H1. destruct H1. inversion H1; subst; auto. auto.
Qed.

Lemma CWell_app : forall D G2 G1, CWell D (G2 ++ G1) <-> CWell D G2 /\ CWell D G1.
Proof.
  induction G2; simpl; intros. intuition auto.
  destruct a. split; intros.
  - inversion H; subst. match goal with HH: CWell D (G2 ++ G1) |- _ => apply IHG2 in HH end. intuition.
  - destruct H. inversion H; subst. constructor; auto. apply IHG2; auto.
Qed.

Lemma CWell_remove : forall D G2 x A G1, CWell D (G2 ++ (x,A)::G1) -> CWell D (G2 ++ G1).
Proof.
  intros. apply CWell_app in H as []. inversion H0; subst. apply CWell_app; auto.
Qed.

Lemma CWell_weaken : forall D2 D3 D1 G, CWell (D2 ++ D1) G -> CWell (D2 ++ D3 ++ D1) G.
Proof. induction G; intros; inversion H; subst; constructor; auto using TWell_weaken. Qed.

Lemma CWell_narrow : forall D2 X B B' D1 G, CWell (D2 ++ (X,B)::D1) G -> CWell (D2 ++ (X,B')::D1) G.
Proof. induction G; intros; inversion H; subst; constructor; eauto using TWell_narrow. Qed.

Lemma CWell_subst : forall D2 X B D1 G C, CWell (D2 ++ (X,B)::D1) G -> TWell D1 C ->
  CWell (tsubst_env X C D2 ++ D1) (tsubst_env X C G).
Proof. induction G; intros; inversion H; subst; simpl; constructor; eauto using TWell_subst. Qed.

Lemma appDist_TWell : forall A B D, appDist A B -> TWell D A -> TWell D B.
Proof.
  intros A B D H. induction H; intros; auto.
  - inversion H1; subst. assert (T1 := IHappDist1 ltac:(auto)). assert (T2 := IHappDist2 ltac:(auto)).
    inversion T1; inversion T2; subst. auto.
  - inversion H1; subst. assert (T1 := IHappDist1 ltac:(auto)). assert (T2 := IHappDist2 ltac:(auto)).
    inversion T1; inversion T2; subst. auto.
  - inversion H1; subst. assert (T1 := IHappDist1 ltac:(auto)). assert (T2 := IHappDist2 ltac:(auto)).
    inversion T1; inversion T2; subst. apply TW_all with (L:=L \u L0); auto.
    intros. unfold open_typ_wrt_typ. simpl. constructor.
    rewrite_env (nil ++ (X, t_and B1 B2)::D). eapply TWell_narrow. 
    match goal with HH: forall X, X `notin` L -> TWell _ (open_typ_wrt_typ C1 _) |- _ => apply HH; auto end.
    rewrite_env (nil ++ (X, t_and B1 B2)::D). eapply TWell_narrow.
    match goal with HH: forall X, X `notin` L0 -> TWell _ (open_typ_wrt_typ C2 _) |- _ => apply HH; auto end.
Qed.

Lemma appDist_lc : forall A B, appDist A B -> lc_typ A /\ lc_typ B.
Proof.
  induction 1.
  - destruct IHappDist1 as [? HA], IHappDist2 as [? HB]. inversion HA; inversion HB; subst. split; auto.
  - destruct IHappDist1 as [? HA], IHappDist2 as [? HB]. inversion HA; inversion HB; subst. split; auto.
  - destruct IHappDist1 as [? HA], IHappDist2 as [? HB]. inversion HA; inversion HB; subst. split; auto.
    constructor; auto. intros X. unfold open_typ_wrt_typ in *; simpl. constructor; eauto.
  - auto.
Qed.

Lemma TWell_open : forall D A B C, TWell D (t_forall A B) -> TWell D C -> TWell D (open_typ_wrt_typ B C).
Proof.
  intros. inversion H; subst. pick fresh X.
  unfold open_typ_wrt_typ. rewrite (tsubst_intro B X 0 C) by auto.
  rewrite_env (tsubst_env X C nil ++ D). eapply TWell_subst with (D2:=nil); eauto.
Qed.

Lemma Typ2_regular : forall D G e d A, Typ2 D G e d A ->
  TCWell D /\ CWell D G /\ uniq G /\ lc_exp e /\ TWell D A.
Proof.
  induction 1.
  - auto 7.
  - auto 7.
  - repeat split; eauto using CWell_binds.
  - pick fresh x. destruct (H1 x ltac:(auto)) as (?&HC&Hu&?&?). sreg H.
    inversion HC; inversion Hu; subst. repeat split; auto.
    apply lc_abs_cof with (L:=L); eauto using TWell_lc. intros. apply H1; auto.
  - destruct IHTyp2_1 as (?&?&?&?&?). destruct IHTyp2_2 as (?&?&?&?&?).
    repeat split; auto. apply appDist_TWell with (D:=D) in H0; auto. inversion H0; auto.
  - pick fresh X. destruct (H1 X ltac:(auto)) as (HC&?&?&?&?). apply TCWell_cons_inv in HC as (?&?&?).
    repeat split; auto. apply lc_tabs_cof with (L:=L). intros. apply H1; auto.
    apply TW_all with (L:=L); auto. intros. apply H1; auto.
  - destruct IHTyp2 as (?&?&?&?&?). dreg H1. repeat split; auto. constructor; eauto using TWell_lc.
    apply appDist_TWell with (D:=D) in H0; auto. eapply TWell_open; eauto.
  - destruct IHTyp2 as (?&?&?&?&?). repeat split; auto.
    apply appDist_TWell with (D:=D) in H0; auto. inversion H0; auto.
  - destruct IHTyp2 as (?&?&?&?&?). repeat split; auto.
  - destruct IHTyp2_1 as (?&?&?&?&?). destruct IHTyp2_2 as (?&?&?&?&?). repeat split; auto.
  - destruct IHTyp2_1 as (?&?&?&?&?). destruct IHTyp2_2 as (?&?&?&?&?). repeat split; auto.
    eapply spl_TWell_inv; eauto.
  - destruct IHTyp2_1 as (?&?&?&?&?). destruct IHTyp2_2 as (?&?&?&?&?). repeat split; auto.
  - destruct IHTyp2 as (?&?&?&?&?). repeat split; eauto using TWell_lc.
  - pick fresh x. destruct (H0 x ltac:(auto)) as (?&HC&Hu&?&?).
    inversion HC; inversion Hu; subst. repeat split; auto.
    apply lc_fix_cof with (L:=L); eauto using TWell_lc. intros. apply H0; auto.
  - destruct IHTyp2 as (?&?&?&?&?). sreg H0. repeat split; auto.
Qed.

Ltac treg H := let a := fresh "Ht" in let b := fresh "Ht" in let c := fresh "Ht" in
  let d := fresh "Ht" in let e := fresh "Ht" in
  destruct (Typ2_regular _ _ _ _ _ H) as (a&b&c&d&e).

Lemma Typ2_weaken_G : forall D G2 G3 G1 e d A, Typ2 D (G2 ++ G1) e d A -> uniq (G2 ++ G3 ++ G1) ->
  CWell D (G2 ++ G3 ++ G1) -> Typ2 D (G2 ++ G3 ++ G1) e d A.
Proof.
  intros D G2 G3 G1 e d A H. remember (G2 ++ G1) as G. generalize dependent G2.
  induction H; intros; subst.
  - eauto.
  - eauto.
  - eapply T2_var; eauto using binds_weaken.
  - apply T2_abs with (L:=L \u dom (G2 ++ G3 ++ G1)); auto. intros.
    rewrite_env (((x,A)::G2) ++ G3 ++ G1). apply H1; auto.
    all: sreg H; simpl; constructor; auto.
  - eauto.
  - apply T2_tabs with (L:=L); auto. intros. apply H1; auto.
    rewrite_env (nil ++ [(X,A)] ++ D). apply CWell_weaken. auto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - apply T2_fix with (L:=L \u dom (G2 ++ G3 ++ G1)); auto. intros.
    rewrite_env (((x,A)::G2) ++ G3 ++ G1). apply H0; auto.
    all: pick fresh y; treg (H y ltac:(auto)); inversion Ht0; subst; simpl; constructor; auto.
  - eauto.
Qed.

Lemma Typ2_weaken_G_head : forall D G3 G1 e d A, Typ2 D G1 e d A -> uniq (G3 ++ G1) ->
  CWell D (G3 ++ G1) -> Typ2 D (G3 ++ G1) e d A.
Proof. intros. apply (Typ2_weaken_G D nil G3 G1); auto. Qed.

Lemma Typ2_weaken_D : forall D2 D3 D1 G e d A, Typ2 (D2 ++ D1) G e d A -> TCWell (D2 ++ D3 ++ D1) ->
  Typ2 (D2 ++ D3 ++ D1) G e d A.
Proof.
  intros D2 D3 D1 G e d A H. remember (D2 ++ D1) as D. generalize dependent D2.
  induction H; intros; subst; eauto using CWell_weaken, sub_weaken, disjoint_weaken.
  - apply T2_tabs with (L:=L \u dom (D2 ++ D3 ++ D1)); auto using CWell_weaken. intros.
    rewrite_env (((X,A)::D2) ++ D3 ++ D1). apply H1; auto.
    treg (H0 X ltac:(auto)). apply TCWell_cons_inv in Ht as (?&?&?).
    simpl. apply TCWell_weaken_cons; auto. apply TWell_weaken; auto.
Qed.

Lemma Typ2_weaken_D_head : forall D3 D1 G e d A, Typ2 D1 G e d A -> TCWell (D3 ++ D1) ->
  Typ2 (D3 ++ D1) G e d A.
Proof. intros. apply (Typ2_weaken_D nil D3 D1); auto. Qed.

Lemma Typ2_narrow : forall D2 X B B' D1 G e d A, Typ2 (D2 ++ (X,B)::D1) G e d A -> algo_sub D1 B' B ->
  Typ2 (D2 ++ (X,B')::D1) G e d A.
Proof.
  intros D2 X B B' D1 G e d A H Hs. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  sreg Hs.
  induction H; intros; subst; eauto using CWell_narrow, sub_narrow, disjoint_narrow, TCWell_narrow.
  - apply T2_tabs with (L:=L); eauto using CWell_narrow. intros.
    rewrite_env (((X0,A)::D2) ++ (X,B')::D1). eauto.
Qed.

Lemma appDist_tsubst : forall A B X C, appDist A B -> lc_typ C -> appDist (tsubst X C A) (tsubst X C B).
Proof. induction 1; intros; simpl; eauto. constructor. apply tsubst_lc; auto. Qed.

Lemma tsubst_e_open_var : forall e X C x,
  tsubst_e X C (open_exp_wrt_exp e (e_var_f x)) = open_exp_wrt_exp (tsubst_e X C e) (e_var_f x).
Proof. intros. unfold open_exp_wrt_exp. rewrite tsubst_e_oeer. auto. Qed.

Lemma tsubst_e_open_tvar : forall e X C Y, lc_typ C -> Y <> X ->
  tsubst_e X C (open_exp_wrt_typ e (t_tvar_f Y)) = open_exp_wrt_typ (tsubst_e X C e) (t_tvar_f Y).
Proof.
  intros. unfold open_exp_wrt_typ. rewrite tsubst_e_oetr; auto. simpl. eqd; auto. congruence.
Qed.

Lemma Typ2_tsubst : forall D2 X B D1 G e d A C, Typ2 (D2 ++ (X,B)::D1) G e d A -> disjoint D1 C B ->
  Typ2 (tsubst_env X C D2 ++ D1) (tsubst_env X C G) (tsubst_e X C e) d (tsubst X C A).
Proof.
  intros D2 X B D1 G e d A C H Hd. remember (D2 ++ (X,B)::D1) as D. generalize dependent D2.
  dreg Hd. assert (Hlc: lc_typ C) by eauto using TWell_lc.
  assert (Hbl: botLike B -> topLike D1 C) by (intros; eapply disjoint_botLike; eauto).
  induction H; intros; subst; simpl.
  - apply T2_top; eauto using TCWell_subst, CWell_subst, uniq_tsubst_env.
  - apply T2_lit; eauto using TCWell_subst, CWell_subst, uniq_tsubst_env.
  - eapply T2_var; eauto using TCWell_subst, CWell_subst, uniq_tsubst_env, binds_tsubst_env.
  - apply T2_abs with (L:=L); eauto using sub_subst. intros.
    rewrite <- tsubst_e_open_var. rewrite_env (tsubst_env X C ((x,A)::G)). auto.
  - eapply T2_app; eauto. apply (appDist_tsubst _ (t_arrow _ _)); auto.
  - apply T2_tabs with (L:=L \u {{X}}); eauto using CWell_subst. intros.
    rewrite <- tsubst_e_open_tvar; auto. rewrite <- tsubst_open_var; auto.
    rewrite_env (tsubst_env X C ((X0,A)::D2) ++ D1). eauto.
  - rewrite tsubst_open; auto. eapply T2_tapp. apply IHTyp2; auto.
    apply (appDist_tsubst _ (t_forall C1 C2)); auto. eapply disjoint_subst; eauto.
  - eapply T2_proj; eauto. apply (appDist_tsubst _ (t_rcd _ _)); auto.
  - apply T2_rcd; auto.
  - apply T2_merge; auto.
  - eapply T2_mergespl; eauto. apply spl_tsubst; auto.
  - apply T2_inter; auto.
  - apply T2_anno; auto.
  - apply T2_fix with (L:=L); eauto. intros.
    rewrite <- tsubst_e_open_var. rewrite_env (tsubst_env X C ((x,A)::G)). auto.
  - eapply T2_sub; eauto. eapply sub_subst; eauto.
Qed.

Lemma esubst_open_var : forall e x u y, lc_exp u -> y <> x ->
  esubst x u (open_exp_wrt_exp e (e_var_f y)) = open_exp_wrt_exp (esubst x u e) (e_var_f y).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite esubst_oeer; auto. simpl. eqd; auto. congruence.
Qed.

Lemma esubst_open_tvar : forall e x u Y, lc_exp u ->
  esubst x u (open_exp_wrt_typ e (t_tvar_f Y)) = open_exp_wrt_typ (esubst x u e) (t_tvar_f Y).
Proof. intros. unfold open_exp_wrt_typ. rewrite esubst_oetr; auto. Qed.

Lemma uniq_rm : forall (G2 G1 : ctx) x A, uniq (G2 ++ (x,A)::G1) -> uniq (G2 ++ G1).
Proof. intros. apply uniq_remove_mid with (F := [(x,A)]). simpl_env in *. auto. Qed.

Lemma binds_rm : forall (G2 G1 : ctx) x A y B, binds y B (G2 ++ (x,A)::G1) -> y <> x -> binds y B (G2 ++ G1).
Proof. intros. apply binds_remove_mid with (y:=x) (b:=A). simpl_env in *. auto. auto. Qed.

Lemma Typ2_esubst :

 forall D G2 x A G1 e d T u, Typ2 D (G2 ++ (x,A)::G1) e d T -> Typ2 D G1 u Inf A ->
  Typ2 D (G2 ++ G1) (esubst x u e) d T.
Proof.
  intros D G2 x A G1 e d T u H. remember (G2 ++ (x,A)::G1) as G. generalize dependent G2.
  induction H; intros; subst; simpl.
  - apply T2_top; eauto using CWell_remove, uniq_rm.
  - apply T2_lit; eauto using CWell_remove, uniq_rm.
  - eqd.
    + apply binds_mid_eq in H1; auto. subst. apply Typ2_weaken_G_head; eauto using CWell_remove, uniq_rm.
    + eapply T2_var; eauto using CWell_remove, uniq_rm. eapply binds_rm; eauto.
  - match goal with Hu: Typ2 D G1 u Inf _ |- _ => treg Hu end. apply T2_abs with (L:=L \u {{x}}); eauto. intros.
        rewrite <- esubst_open_var; auto. rewrite_env (((x0,A0)::G2) ++ G1). eauto.
  - eapply T2_app; eauto.
  - match goal with Hu: Typ2 D G1 u Inf _ |- _ => treg Hu end. apply T2_tabs with (L:=L \u dom D); eauto using CWell_remove. intros.
    rewrite <- esubst_open_tvar; auto. apply H1; auto.
    rewrite_env ([(X,A0)] ++ D). apply Typ2_weaken_D_head; auto.
    treg (H0 X ltac:(auto)). auto.
  - eapply T2_tapp; eauto.
  - eapply T2_proj; eauto.
  - apply T2_rcd; auto.
  - apply T2_merge; auto.
  - eapply T2_mergespl; eauto.
  - apply T2_inter; auto.
  - apply T2_anno; auto.
  - match goal with Hu: Typ2 D G1 u Inf _ |- _ => treg Hu end. apply T2_fix with (L:=L \u {{x}}); eauto. intros.
    rewrite <- esubst_open_var; auto. rewrite_env (((x0,A0)::G2) ++ G1). eauto.
  - eapply T2_sub; eauto.
Qed.

(* ===== T2 ===== *)

Inductive le_ctx : tctx -> tctx -> Prop :=
 | le_nil : le_ctx nil nil
 | le_cons : forall D' D X B' B, le_ctx D' D -> algo_sub D' B' B -> le_ctx ((X,B')::D') ((X,B)::D).

Lemma le_refl : forall D, TCWell D -> le_ctx D D.
Proof.
  induction D; intros. constructor. destruct a. apply TCWell_cons_inv in H as (?&?&?).
  constructor; auto. apply sub_refl; auto.
Qed.

Lemma Typ2_le : forall D' D, le_ctx D' D -> forall E G e d A, Typ2 (E ++ D) G e d A -> Typ2 (E ++ D') G e d A.
Proof.
  induction 1; intros; auto.
  rewrite_env ((E ++ [(X,B)]) ++ D) in H1. apply IHle_ctx in H1. simpl_env in H1.
  eapply Typ2_narrow; [apply H1 | auto].
Qed.

Lemma sub_le : forall D' D, le_ctx D' D -> forall E S T, algo_sub (E ++ D) S T -> algo_sub (E ++ D') S T.
Proof.
  induction 1; intros; auto.
  rewrite_env ((E ++ [(X,B)]) ++ D) in H1. apply IHle_ctx in H1. simpl_env in H1.
  eapply sub_narrow; [apply H1 | auto].
Qed.

Lemma CWell_le : forall D' D, le_ctx D' D -> forall E G, CWell (E ++ D) G -> CWell (E ++ D') G.
Proof.
  induction 1; intros; auto.
  rewrite_env ((E ++ [(X,B)]) ++ D) in H1. apply IHle_ctx in H1. simpl_env in H1.
  eapply CWell_narrow; apply H1.
Qed.

Lemma chk_sub : forall D G e d A, Typ2 D G e d A -> d = Chk -> forall D' B, le_ctx D' D ->
  algo_sub D' A B -> ord B -> ~ topLike D' B -> Typ2 D' G e Chk B.
Proof.
  induction 1; intros Hd D' B' Hle Hs Ho Hn; try discriminate.
  - inversion Hs; subst; try (exfalso; eapply ord_spl_false; [exact Ho|eauto]; fail); try contradiction.
    apply T2_abs with (L:=L).
    + eapply sub_trans; eauto. rewrite_env (nil ++ D'). eapply sub_le; eauto.
    + intros. eapply H1; eauto. intro HT. apply Hn. constructor; auto. sreg H6; auto.
  - inversion Hs; subst; try (exfalso; eapply ord_spl_false; [exact Ho|eauto]; fail); try contradiction.
    rename L0 into L'. sreg Hs.
    apply T2_tabs with (L:=L \u L' \u dom D' \u ftv B2).
    + rewrite_env (nil ++ D'). eapply CWell_le; eauto.
    + intros. eapply H1; eauto. constructor; auto.
      intro HT. apply Hn. apply TL_all with (L:=dom D' \u ftv B2 \u {{X}}). intros.
      eapply topLike_rename; eauto.
  - inversion Hs; subst; try (exfalso; eapply ord_spl_false; [exact Ho|eauto]; fail); try contradiction.
    apply T2_rcd. eapply IHTyp2; eauto. all: intro HT; apply Hn; constructor; auto.
  - treg H. treg H0. destruct (sub_inv_spl_l _ _ _ _ _ (Sp_and A B ltac:(eauto using TWell_lc) ltac:(eauto using TWell_lc)) Hs Ho).
    eapply IHTyp2_1; eauto. eapply IHTyp2_2; eauto.
  - eapply T2_sub. rewrite_env (nil ++ D'). eapply Typ2_le; eauto.
    eapply sub_trans; eauto. rewrite_env (nil ++ D'). eapply sub_le; eauto.
Qed.

Lemma chk_sub_nil : forall e A B, Typ2 nil nil e Chk A -> algo_sub nil A B -> ord B -> ~ topLike nil B ->
  Typ2 nil nil e Chk B.
Proof. intros. eapply chk_sub; eauto. constructor. Qed.

Lemma chk_and_inv : forall D G e A B, Typ2 D G e Chk (t_and A B) -> Typ2 D G e Chk A /\ Typ2 D G e Chk B.
Proof.
  intros. inversion H; subst; auto.
  sreg H1. inversion Hr1; subst.
  destruct (sub_inv_spl_r _ _ _ _ _ H1 (Sp_and A B ltac:(eauto using TWell_lc) ltac:(eauto using TWell_lc))).
  split; eauto.
Qed.

Lemma Typing_Typ2 : forall D G e d A, Typing D G e d A -> Typ2 D G e d A.
Proof.
  induction 1; eauto.
  apply T2_merge.
  - rewrite_env (G ++ nil). apply Typ2_weaken_G_head; simpl_env; auto. rewrite_env (D ++ nil). apply Typ2_weaken_D_head; simpl_env; auto.
  - rewrite_env (G ++ nil). apply Typ2_weaken_G_head; simpl_env; auto. rewrite_env (D ++ nil). apply Typ2_weaken_D_head; simpl_env; auto.
Qed.

(* ===== T3 ===== *)

Lemma abs_no_inf : forall D G A e T, Typ2 D G (e_abs A e) Inf T -> False.
Proof. intros. inversion H. Qed.
Lemma tabs_no_inf : forall D G e T, Typ2 D G (e_tabs e) Inf T -> False.
Proof. intros. inversion H. Qed.
Lemma rcd_no_inf : forall D G l e T, Typ2 D G (e_rcd l e) Inf T -> False.
Proof. intros. inversion H. Qed.

Inductive arrows : typ -> Prop :=
 | ar_arrow : forall A B, arrows (t_arrow A B)
 | ar_and : forall A B, arrows A -> arrows B -> arrows (t_and A B).
Inductive foralls : typ -> Prop :=
 | fa_all : forall A B, foralls (t_forall A B)
 | fa_and : forall A B, foralls A -> foralls B -> foralls (t_and A B).
Inductive rcds (l:label) : typ -> Prop :=
 | rc_rcd : forall A, rcds l (t_rcd l A)
 | rc_and : forall A B, rcds l A -> rcds l B -> rcds l (t_and A B).

Lemma abs_arrows : forall D G A0 e d T, Typ2 D G (e_abs A0 e) d T -> arrows T.
Proof.
  intros. remember (e_abs A0 e) as v. induction H; inversion Heqv; subst.
  - constructor.
  - constructor; auto.
  - exfalso; eapply abs_no_inf; eauto.
Qed.

Lemma tabs_foralls : forall D G e d T, Typ2 D G (e_tabs e) d T -> foralls T.
Proof.
  intros. remember (e_tabs e) as v. induction H; inversion Heqv; subst.
  - constructor.
  - constructor; auto.
  - exfalso; eapply tabs_no_inf; eauto.
Qed.

Lemma rcd_rcds : forall D G l e d T, Typ2 D G (e_rcd l e) d T -> rcds l T.
Proof.
  intros. remember (e_rcd l e) as v. induction H; inversion Heqv; subst.
  - constructor.
  - constructor; auto.
  - exfalso; eapply rcd_no_inf; eauto.
Qed.

Lemma arrows_appDist_all : forall T U, appDist T U -> arrows T -> forall B C, U = t_forall B C -> False.
Proof. induction 1; intros Ha B0 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.
Lemma arrows_appDist_rcd : forall T U, appDist T U -> arrows T -> forall l B, U = t_rcd l B -> False.
Proof. induction 1; intros Ha l1 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.
Lemma foralls_appDist_arrow : forall T U, appDist T U -> foralls T -> forall B C, U = t_arrow B C -> False.
Proof. induction 1; intros Ha B0 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.
Lemma foralls_appDist_rcd : forall T U, appDist T U -> foralls T -> forall l B, U = t_rcd l B -> False.
Proof. induction 1; intros Ha l1 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.
Lemma rcds_appDist_arrow : forall l T U, appDist T U -> rcds l T -> forall B C, U = t_arrow B C -> False.
Proof. induction 1; intros Ha B0 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.
Lemma rcds_appDist_all : forall l T U, appDist T U -> rcds l T -> forall B C, U = t_forall B C -> False.
Proof. induction 1; intros Ha B0 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.
Lemma rcds_appDist_rcd : forall l T U, appDist T U -> rcds l T -> forall l' B, U = t_rcd l' B -> l = l'.
Proof. induction 1; intros Ha l1 C0 Heq; inversion Heq; subst; inversion Ha; subst; eauto. Qed.

Lemma appDist_arrow_det : forall A U, appDist A U -> forall B C B' C', U = t_arrow B C ->
  appDist A (t_arrow B' C') -> B = B' /\ C = C'.
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst.
    destruct (IHappDist1 _ _ _ _ eq_refl H6). destruct (IHappDist2 _ _ _ _ eq_refl H8). subst; auto.
  - subst. inversion H1; subst; auto.
Qed.

Lemma appDist_rcd_det : forall A U, appDist A U -> forall l B l' B', U = t_rcd l B ->
  appDist A (t_rcd l' B') -> l = l' /\ B = B'.
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst.
    destruct (IHappDist1 _ _ _ _ eq_refl H6). destruct (IHappDist2 _ _ _ _ eq_refl H8). subst; auto.
  - subst. inversion H1; subst; auto.
Qed.

Lemma appDist_all_det : forall A U, appDist A U -> forall B C B' C', U = t_forall B C ->
  appDist A (t_forall B' C') -> B = B' /\ C = C'.
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst.
    destruct (IHappDist1 _ _ _ _ eq_refl H6). destruct (IHappDist2 _ _ _ _ eq_refl H8). subst; auto.
  - subst. inversion H1; subst; auto.
Qed.

Lemma abs_chk_TWell : forall D G A0 e d T, Typ2 D G (e_abs A0 e) d T -> TWell D A0.
Proof.
  intros. remember (e_abs A0 e) as v. induction H; inversion Heqv; subst; auto.
  sreg H; auto.
Qed.

(* dummy values *)
Lemma dummy_abs_typ : forall A1 A2, topLike nil (t_arrow A1 A2) -> Typ2 nil nil (e_abs t_top e_top) Chk (t_arrow A1 A2).
Proof.
  intros. inversion H; subst. apply T2_abs with (L:={}).
  - apply S_top; auto.
  - intros. unfold open_exp_wrt_exp; simpl. eapply T2_sub. apply T2_top; auto.
    apply sub_toplike; auto.
Qed.

Lemma dummy_tabs_typ : forall A1 A2, topLike nil (t_forall A1 A2) -> Typ2 nil nil (e_tabs e_top) Chk (t_forall A1 A2).
Proof.
  intros. inversion H; subst. apply T2_tabs with (L:=L); auto. intros.
  unfold open_exp_wrt_typ; simpl. eapply T2_sub. apply T2_top; eauto using topLike_TCWell.
  apply sub_toplike; auto.
Qed.

Lemma dummy_rcd_typ : forall l A, topLike nil (t_rcd l A) -> Typ2 nil nil (e_rcd l e_top) Chk (t_rcd l A).
Proof.
  intros. inversion H; subst. apply T2_rcd. eapply T2_sub. apply T2_top; eauto using topLike_TCWell.
  apply sub_toplike; auto.
Qed.

Lemma notTopLike_not : forall D A, notTopLike D A -> ~ topLike D A.
Proof. intros. inversion H; auto. Qed.

Lemma wrap_typ : forall e A e', wrapping e A e' -> forall B, Typ2 nil nil e Chk B -> algo_sub nil B A ->
  Typ2 nil nil e' Inf A.
Proof.
  induction 1; intros.
  - auto.
  - apply T2_anno. apply dummy_abs_typ; auto.
  - apply T2_anno. apply dummy_tabs_typ; auto.
  - apply T2_anno. apply dummy_rcd_typ; auto.
  - apply T2_anno. eapply chk_sub_nil; eauto. apply notTopLike_not; auto.
  - destruct (sub_inv_spl_r _ _ _ _ _ H3 H). eapply T2_mergespl; eauto.
Qed.

Lemma merge_inf_inv : forall D G e1 e2 T, Typ2 D G (e_merge e1 e2) Inf T ->
  exists A B, Typ2 D G e1 Inf A /\ Typ2 D G e2 Inf B.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma cast_typ : forall v A v', casting v A v' -> forall B, Typ2 nil nil v Inf B -> Typ2 nil nil v' Inf A.
Proof.
  induction 1; intros.
  - auto.
  - auto.
  - apply T2_anno. apply dummy_abs_typ; auto.
  - apply T2_anno. apply dummy_tabs_typ; auto.
  - apply T2_anno. apply dummy_rcd_typ; auto.
  - inversion H3; subst. apply T2_anno. eapply chk_sub_nil; eauto. apply notTopLike_not; auto.
  - destruct (merge_inf_inv _ _ _ _ _ H2) as (?&?&?&?). eauto.
  - destruct (merge_inf_inv _ _ _ _ _ H2) as (?&?&?&?). eauto.
  - eapply T2_mergespl; eauto.
Qed.

(* ===== T4 ===== *)

Lemma merge_inf_spl : forall D G e1 e2 A, Typ2 D G (e_merge e1 e2) Inf A ->
  exists A1 A2, spl A A1 A2 /\ Typ2 D G e1 Inf A1 /\ Typ2 D G e2 Inf A2.
Proof.
  intros. inversion H; subst; eauto.
  match goal with H1: Typ2 _ _ e1 Inf ?A1, H2: Typ2 _ _ e2 Inf ?A2 |- _ =>
    treg H1; treg H2; exists A1, A2; split; auto; constructor; eauto using TWell_lc end.
Qed.

Ltac pick_ad K :=
  match goal with |- exists _ _ _ _, appDist ?X1 _ /\ appDist ?X2 _ /\ _ =>
    match goal with Ha1: appDist X1 (K ?b1 ?c1), Ha2: appDist X2 (K ?b2 ?c2) |- _ =>
      exists b1, c1, b2, c2; pose proof (appDist_lc _ _ Ha1) as [? HL1]; pose proof (appDist_lc _ _ Ha2) as [? HL2]
    end end.

Lemma spl_appDist_arrow : forall A A1 A2 B C, spl A A1 A2 -> appDist A (t_arrow B C) ->
  exists B1 C1 B2 C2, appDist A1 (t_arrow B1 C1) /\ appDist A2 (t_arrow B2 C2) /\ spl C C1 C2 /\
    (B = t_and B1 B2 \/ (B1 = B /\ B2 = B)).
Proof.
  intros. destruct (spl_lc _ _ _ H) as (?&?&?). inversion H; subst; inversion H0; subst.
  - exists B, C1, B, C2. repeat split; auto.
  - pick_ad t_arrow. inversion HL1; inversion HL2; subst. repeat split; auto.
Qed.

Lemma spl_appDist_rcd : forall A A1 A2 l C, spl A A1 A2 -> appDist A (t_rcd l C) ->
  exists C1 C2, appDist A1 (t_rcd l C1) /\ appDist A2 (t_rcd l C2) /\ spl C C1 C2.
Proof.
  intros. destruct (spl_lc _ _ _ H) as (?&?&?). inversion H; subst; inversion H0; subst.
  - exists C1, C2. repeat split; auto.
  - match goal with Ha1: appDist A1 (t_rcd l ?c1), Ha2: appDist A2 (t_rcd l ?c2) |- _ =>
      exists c1, c2; pose proof (appDist_lc _ _ Ha1) as [? HL1]; pose proof (appDist_lc _ _ Ha2) as [? HL2] end.
    inversion HL1; inversion HL2; subst. repeat split; auto.
Qed.

Lemma spl_appDist_all : forall A A1 A2 B C, spl A A1 A2 -> appDist A (t_forall B C) ->
  exists B1 C1 B2 C2, appDist A1 (t_forall B1 C1) /\ appDist A2 (t_forall B2 C2) /\
    (forall T, lc_typ T -> spl (open_typ_wrt_typ C T) (open_typ_wrt_typ C1 T) (open_typ_wrt_typ C2 T)) /\
    (B = t_and B1 B2 \/ (B1 = B /\ B2 = B)).
Proof.
  intros. destruct (spl_lc _ _ _ H) as (?&?&?). inversion H; subst; inversion H0; subst.
  - exists B, C1, B, C2. repeat split; auto. intros. eapply spl_open; [exact H | auto].
  - pick_ad t_forall. repeat split; auto. intros. unfold open_typ_wrt_typ. simpl.
    constructor; eapply open_lc; eauto.
Qed.

Lemma abs_app_typ : forall T U, appDist T U -> forall A0 e1 B C e2 e2', U = t_arrow B C ->
  Typ2 nil nil (e_abs A0 e1) Chk T -> Typ2 nil nil e2 Chk B -> wrapping e2 A0 e2' ->
  Typ2 nil nil (open_exp_wrt_exp e1 e2') Chk C.
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst; [|exfalso; eapply abs_no_inf; eauto].
    apply chk_and_inv in H3 as []. apply T2_inter; eauto.
  - subst. inversion H1; subst; [|exfalso; eapply abs_no_inf; eauto].
    pick fresh x. unfold open_exp_wrt_exp. rewrite (esubst_intro e1 x) by auto.
    rewrite_env (@nil (atom*typ) ++ nil). eapply Typ2_esubst with (A:=A0).
    simpl. match goal with Hb: forall x, x `notin` _ -> Typ2 _ _ (open_exp_wrt_exp e1 _) _ _ |- _ => apply Hb; auto end. eapply wrap_typ; eauto.
Qed.

Lemma rcd_proj_typ : forall T U, appDist T U -> forall l e C, U = t_rcd l C ->
  Typ2 nil nil (e_rcd l e) Chk T -> Typ2 nil nil e Chk C.
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst; [|exfalso; eapply rcd_no_inf; eauto]. apply T2_inter; eauto.
  - subst. inversion H1; subst; [|exfalso; eapply rcd_no_inf; eauto]. auto.
Qed.

Lemma tabs_inst_typ : forall T U, appDist T U -> forall e B1 B2 C, U = t_forall B1 B2 ->
  Typ2 nil nil (e_tabs e) Chk T -> disjoint nil C B1 ->
  Typ2 nil nil (open_exp_wrt_typ e C) Chk (open_typ_wrt_typ B2 C).
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst; [|exfalso; eapply tabs_no_inf; eauto].
    match goal with Hdj: disjoint nil C (t_and ?b1 ?b2) |- _ =>
      dreg Hdj; inversion Hd1; subst;
      destruct (disjoint_spl_r _ _ _ _ _ Hdj (Sp_and b1 b2 ltac:(eauto using TWell_lc) ltac:(eauto using TWell_lc))) end.
    unfold open_typ_wrt_typ. simpl. apply T2_inter; eauto.
  - subst. inversion H1; subst; [|exfalso; eapply tabs_no_inf; eauto].
    pick fresh X. unfold open_exp_wrt_typ, open_typ_wrt_typ.
    rewrite (tsubst_e_intro e X) by auto. rewrite (tsubst_intro B2 X) by auto.
    change (Typ2 (tsubst_env X C nil ++ nil) (tsubst_env X C nil) (tsubst_e X C (oetr 0 (t_tvar_f X) e)) Chk (tsubst X C (otr 0 (t_tvar_f X) B2))).
    eapply Typ2_tsubst with (B:=B1); eauto.
Qed.

Lemma papp_app_typ : forall v a e', papp v a e' -> forall e2 A B C, a = arg_exp e2 ->
  Typ2 nil nil v Inf A -> appDist A (t_arrow B C) -> Typ2 nil nil e2 Chk B -> Typ2 nil nil e' Inf C.
Proof.
  induction 1; intros; try discriminate.
  - inversion H2; subst. inversion H3; subst.
    destruct (appDist_arrow_det _ _ H0 _ _ _ _ eq_refl H4); subst.
    apply T2_anno. eapply abs_app_typ; eauto.
  - subst. destruct (merge_inf_spl _ _ _ _ _ H2) as (A1&A2&Hs&Ht1&Ht2).
    destruct (spl_appDist_arrow _ _ _ _ _ Hs H3) as (B1&C1&B2&C2&Ha1&Ha2&Hs2&Hor).
    assert (Typ2 nil nil e0 Chk B1 /\ Typ2 nil nil e0 Chk B2) as [].
    { destruct Hor as [|[]]; subst; auto. apply chk_and_inv; auto. }
    eapply T2_mergespl; eauto.
Qed.

Lemma papp_proj_typ : forall v a e', papp v a e' -> forall l A C, a = arg_la l ->
  Typ2 nil nil v Inf A -> appDist A (t_rcd l C) -> Typ2 nil nil e' Inf C.
Proof.
  induction 1; intros; try discriminate.
  - inversion H1; subst. inversion H2; subst.
    destruct (appDist_rcd_det _ _ H0 _ _ _ _ eq_refl H3); subst.
    apply T2_anno. eapply rcd_proj_typ; eauto.
  - subst. destruct (merge_inf_spl _ _ _ _ _ H2) as (A1&A2&Hs&Ht1&Ht2).
    destruct (spl_appDist_rcd _ _ _ _ _ Hs H3) as (C1&C2&Ha1&Ha2&Hs2).
    eapply T2_mergespl; eauto.
Qed.

Lemma papp_tapp_typ : forall v a e', papp v a e' -> forall T A C1 C2, a = arg_typ T ->
  Typ2 nil nil v Inf A -> appDist A (t_forall C1 C2) -> disjoint nil T C1 ->
  Typ2 nil nil e' Inf (open_typ_wrt_typ C2 T).
Proof.
  induction 1; intros; try discriminate.
  - inversion H2; subst. inversion H3; subst.
    destruct (appDist_all_det _ _ H1 _ _ _ _ eq_refl H4); subst.
    apply T2_anno. eapply tabs_inst_typ; eauto.
  - subst. destruct (merge_inf_spl _ _ _ _ _ H2) as (A1&A2&Hs&Ht1&Ht2).
    destruct (spl_appDist_all _ _ _ _ _ Hs H3) as (B1&D1&B2&D2&Ha1&Ha2&Hs2&Hor).
    dreg H4.
    assert (disjoint nil T B1 /\ disjoint nil T B2) as [].
    { destruct Hor as [|[]]; subst; auto. inversion Hd1; subst.
      apply disjoint_spl_r with (A:=t_and B1 B2); auto. constructor; eauto using TWell_lc. }
    eapply T2_mergespl; eauto. apply Hs2. eauto using TWell_lc.
Qed.

Lemma chk_prevalue_inf : forall D G v d A, Typ2 D G v d A -> d = Chk -> prevalue v -> exists B, Typ2 D G v Inf B.
Proof.
  induction 1; intros; try discriminate; eauto.
  - inversion H3. - inversion H3. - inversion H1.
Qed.

Lemma preservation : forall D G e d A, Typ2 D G e d A -> D = nil -> G = nil ->
  forall e', step e e' -> Typ2 nil nil e' d A.
Proof.
  induction 1; intros HD HG e' Hst; subst; try (inversion Hst; fail).
  - inversion Hst; subst.
    + eapply papp_app_typ; eauto.
    + eapply T2_app; eauto.
  - inversion Hst; subst.
    + eapply papp_tapp_typ; eauto.
    + eapply T2_tapp; eauto.
  - inversion Hst; subst.
    + eapply papp_proj_typ; eauto.
    + eapply T2_proj; eauto.
  - inversion Hst; subst; eauto.
  - inversion Hst; subst; eauto.
  - apply T2_inter; eauto.
  - inversion Hst; subst.
    + destruct (chk_prevalue_inf _ _ _ _ _ H eq_refl H3). eapply cast_typ; eauto.
    + apply T2_anno; eauto.
  - inversion Hst; subst. apply T2_anno.
    pick fresh x. unfold open_exp_wrt_exp. rewrite (esubst_intro e x) by auto.
    rewrite_env (@nil (atom*typ) ++ nil). eapply Typ2_esubst with (A:=A).
    simpl. apply H; auto. eapply T2_fix; eauto.
  - eapply T2_sub; eauto.
Qed.

(* ===== T5 ===== *)

Lemma value_inf_prevalue : forall v, value v -> forall D G A, Typ2 D G v Inf A -> prevalue v.
Proof.
  induction 1; intros.
  - auto.
  - auto.
  - constructor; auto.
  - exfalso; eapply abs_no_inf; eauto.
  - constructor; auto.
  - exfalso; eapply tabs_no_inf; eauto.
  - constructor; auto.
  - exfalso; eapply rcd_no_inf; eauto.
  - destruct (merge_inf_inv _ _ _ _ _ H1) as (?&?&?&?). constructor; eauto.
Qed.

Lemma chk_merge_inf : forall D G e d A, Typ2 D G e d A -> forall e1 e2, e = e_merge e1 e2 ->
  exists B, Typ2 D G e Inf B.
Proof. induction 1; intros; try discriminate; subst; eauto. Qed.

Lemma chk_prevalue_spl : forall D G v A A1 A2, prevalue v -> Typ2 D G v Chk A -> spl A A1 A2 ->
  Typ2 D G v Chk A1 /\ Typ2 D G v Chk A2.
Proof.
  intros. inversion H0; subst; try (inversion H; fail).
  - inversion H1; subst; auto.
  - destruct (sub_inv_spl_r _ _ _ _ _ H3 H1). eauto.
Qed.

Lemma chk_prevalue_ord : forall D G v A, prevalue v -> Typ2 D G v Chk A -> ord A ->
  exists S, Typ2 D G v Inf S /\ algo_sub D S A.
Proof.
  intros. inversion H0; subst; try (inversion H; fail).
  - inversion H1.
  - eauto.
Qed.

Lemma sub_int_ord : forall D A, algo_sub D t_int A -> ord A -> ~ topLike D A -> A = t_int.
Proof.
  intros. inversion H; subst; auto; try contradiction.
  exfalso; eapply ord_spl_false; eauto.
Qed.

Lemma cast_ex : forall n A, tsize A <= n -> forall v, prevalue v -> Typ2 nil nil v Chk A ->
  exists v', casting v A v'.
Proof.
  induction n; intros A Hn v Hp Ht; [pose proof (tsize_pos A); lia|].
  treg Ht.
  destruct (lc_ord_or_spl_size A) as [Ho|(A1&A2&Hs&?&?)]; eauto using TWell_lc.
  2:{ destruct (chk_prevalue_spl _ _ _ _ _ _ Hp Ht Hs).
      destruct (IHn A1) with (v:=v) as [v1 ?]; auto; try lia.
      destruct (IHn A2) with (v:=v) as [v2 ?]; auto; try lia. eauto. }
  destruct (topLike_dec nil A) as [HT|HN]; auto.
  - destruct A; try (inversion HT; fail); try (inversion Ho; fail).
    + inversion HT; subst. match goal with Hb: binds _ _ nil |- _ => inversion Hb end.
    + eauto.
    + eauto.
    + eauto.
    + eauto.
  - clear IHn. induction Hp.
    + destruct (chk_prevalue_ord _ _ _ _ (PV_int i) Ht Ho) as (S&HS&Hsub).
      inversion HS; subst. apply sub_int_ord in Hsub; auto. subst. eauto.
    + destruct (chk_prevalue_ord _ _ _ _ PV_top Ht Ho) as (S&HS&Hsub).
      inversion HS; subst. apply sub_top_inv in Hsub. contradiction.
    + destruct (chk_prevalue_ord _ _ _ _ (PV_anno e A0 H H0) Ht Ho) as (S&HS&Hsub).
      inversion HS; subst. exists (e_anno e A). apply Cast_anno; auto. all: constructor; auto.
    + destruct (chk_prevalue_ord _ _ _ _ (PV_merge _ _ Hp1 Hp2) Ht Ho) as (S&HS&Hsub).
      destruct (merge_inf_spl _ _ _ _ _ HS) as (S1&S2&Hs&Hm1&Hm2).
      treg Hm1. treg Hm2.
      destruct (sub_inv_spl_l _ _ _ _ _ Hs Hsub Ho).
      * destruct IHHp1 as [v1 ?]; eauto.
      * destruct IHHp2 as [v2 ?]; eauto.
Qed.

Lemma wrap_ex : forall n A, tsize A <= n -> forall e, lc_exp e -> TWell nil A -> exists e', wrapping e A e'.
Proof.
  induction n; intros A Hn e Hl Hw; [pose proof (tsize_pos A); lia|].
  destruct (lc_ord_or_spl_size A) as [Ho|(A1&A2&Hs&?&?)]; eauto using TWell_lc.
  2:{ destruct (spl_TWell _ _ _ _ Hs Hw).
      destruct (IHn A1) with (e:=e) as [v1 ?]; auto; try lia.
      destruct (IHn A2) with (e:=e) as [v2 ?]; auto; try lia. eauto. }
  destruct (topLike_dec nil A) as [HT|HN]; auto.
  - destruct A; try (inversion HT; fail); try (inversion Ho; fail).
    + inversion HT; subst. match goal with Hb: binds _ _ nil |- _ => inversion Hb end.
    + eauto.
    + eauto.
    + eauto.
    + eauto.
  - exists (e_anno e A). apply EW_anno; auto.
Qed.

Lemma papp_app_ex : forall v, value v -> forall A B C e2, Typ2 nil nil v Inf A -> appDist A (t_arrow B C) ->
  lc_exp e2 -> exists e', papp v (arg_exp e2) e'.
Proof.
  induction 1; intros.
  - inversion H; subst. inversion H0.
  - inversion H; subst. inversion H0.
  - inversion H2; subst. match goal with Hc: Typ2 _ _ (e_abs _ _) _ _ |- _ => pose proof (abs_chk_TWell _ _ _ _ _ _ Hc) end.
    destruct (wrap_ex (tsize A) A ltac:(auto) e2 H4 H5) as [e2' ?]. eauto.
  - exfalso; eapply abs_no_inf; eauto.
  - inversion H1; subst. exfalso. eapply foralls_appDist_arrow; eauto. eapply tabs_foralls; eauto.
  - exfalso; eapply tabs_no_inf; eauto.
  - inversion H1; subst. exfalso. eapply rcds_appDist_arrow; eauto. eapply rcd_rcds; eauto.
  - exfalso; eapply rcd_no_inf; eauto.
  - destruct (merge_inf_spl _ _ _ _ _ H1) as (A1&A2&Hs&Ht1&Ht2).
    destruct (spl_appDist_arrow _ _ _ _ _ Hs H2) as (B1&C1&B2&C2&Ha1&Ha2&_&_).
    destruct (IHvalue1 _ _ _ e2 Ht1 Ha1 H3). destruct (IHvalue2 _ _ _ e2 Ht2 Ha2 H3). eauto.
Qed.

Lemma papp_proj_ex : forall v, value v -> forall A l C, Typ2 nil nil v Inf A -> appDist A (t_rcd l C) ->
  exists e', papp v (arg_la l) e'.
Proof.
  induction 1; intros.
  - inversion H; subst. inversion H0.
  - inversion H; subst. inversion H0.
  - inversion H2; subst. exfalso. eapply arrows_appDist_rcd; eauto. eapply abs_arrows; eauto.
  - exfalso; eapply abs_no_inf; eauto.
  - inversion H1; subst. exfalso. eapply foralls_appDist_rcd; eauto. eapply tabs_foralls; eauto.
  - exfalso; eapply tabs_no_inf; eauto.
  - inversion H1; subst. pose proof (rcd_rcds _ _ _ _ _ _ H6).
    assert (l = l0) by (eapply rcds_appDist_rcd; eauto). subst. eauto.
  - exfalso; eapply rcd_no_inf; eauto.
  - destruct (merge_inf_spl _ _ _ _ _ H1) as (A1&A2&Hs&Ht1&Ht2).
    destruct (spl_appDist_rcd _ _ _ _ _ Hs H2) as (C1&C2&Ha1&Ha2&_).
    destruct (IHvalue1 _ _ _ Ht1 Ha1). destruct (IHvalue2 _ _ _ Ht2 Ha2). eauto.
Qed.

Lemma papp_tapp_ex : forall v, value v -> forall A B C T, Typ2 nil nil v Inf A -> appDist A (t_forall B C) ->
  lc_typ T -> exists e', papp v (arg_typ T) e'.
Proof.
  induction 1; intros.
  - inversion H; subst. inversion H0.
  - inversion H; subst. inversion H0.
  - inversion H2; subst. exfalso. eapply arrows_appDist_all; eauto. eapply abs_arrows; eauto.
  - exfalso; eapply abs_no_inf; eauto.
  - inversion H1; subst. eauto.
  - exfalso; eapply tabs_no_inf; eauto.
  - inversion H1; subst. exfalso. eapply rcds_appDist_all; eauto. eapply rcd_rcds; eauto.
  - exfalso; eapply rcd_no_inf; eauto.
  - destruct (merge_inf_spl _ _ _ _ _ H1) as (A1&A2&Hs&Ht1&Ht2).
    destruct (spl_appDist_all _ _ _ _ _ Hs H2) as (B1&C1&B2&C2&Ha1&Ha2&_&_).
    destruct (IHvalue1 _ _ _ T Ht1 Ha1 H3). destruct (IHvalue2 _ _ _ T Ht2 Ha2 H3). eauto.
Qed.

Lemma progress : forall D G e d A, Typ2 D G e d A -> D = nil -> G = nil ->
  value e \/ exists e', step e e'.
Proof.
  intros D G e d A H. pose proof H as Hty. revert Hty.
  induction H; intros Hty HD HG; subst; treg Hty.
  - auto.
  - auto.
  - inversion H1.
  - left. inversion Ht2; subst. constructor; auto.
  - right. treg H1. destruct IHTyp2_1 as [Hv|[e1' ?]]; auto.
    + destruct (papp_app_ex _ Hv _ _ _ e2 H H0) as [e' ?]; auto. eauto.
    + eauto.
  - left. constructor; auto.
  - right. dreg H1. assert (lc_typ A) by eauto using TWell_lc.
    destruct IHTyp2 as [Hv|[e1' ?]]; auto.
    + destruct (papp_tapp_ex _ Hv _ _ _ A H H0) as [e' ?]; auto. eauto.
    + eauto.
  - right. destruct IHTyp2 as [Hv|[e1' ?]]; auto.
    + destruct (papp_proj_ex _ Hv _ _ _ H H0) as [e' ?]; auto. eauto.
    + eauto.
  - left. inversion Ht2; subst. constructor; auto.
  - destruct IHTyp2_1 as [Hv1|[e1' ?]]; auto; destruct IHTyp2_2 as [Hv2|[e2' ?]]; auto; eauto.
  - destruct IHTyp2_1 as [Hv1|[e1' ?]]; auto; destruct IHTyp2_2 as [Hv2|[e2' ?]]; auto; eauto.
  - apply IHTyp2_1; auto.
  - inversion Ht2; subst. destruct IHTyp2 as [Hv|[e1' ?]]; auto.
    + inversion Hv; subst.
      * right. destruct (cast_ex (tsize A) A ltac:(auto) e_top ltac:(auto) H) as [v' ?]. eauto.
      * right. destruct (cast_ex (tsize A) A ltac:(auto) (e_lit i) ltac:(auto) H) as [v' ?]. eauto.
      * right. assert (Hpv: prevalue (e_anno (e_abs A0 e0) B)) by (constructor; auto).
        destruct (cast_ex (tsize A) A ltac:(auto) _ Hpv H) as [v' ?]. eauto.
      * left. constructor; auto.
      * right. assert (Hpv: prevalue (e_anno (e_tabs e0) B)) by (constructor; auto).
        destruct (cast_ex (tsize A) A ltac:(auto) _ Hpv H) as [v' ?]. eauto.
      * left. constructor; auto.
      * right. assert (Hpv: prevalue (e_anno (e_rcd l e0) B)) by (constructor; auto).
        destruct (cast_ex (tsize A) A ltac:(auto) _ Hpv H) as [v' ?]. eauto.
      * left. constructor; auto.
      * right. destruct (chk_merge_inf _ _ _ _ _ H _ _ eq_refl) as [B HB].
        assert (Hpv: prevalue (e_merge v1 v2)) by (eapply value_inf_prevalue; eauto).
        destruct (cast_ex (tsize A) A ltac:(auto) _ Hpv H) as [v' ?]. eauto.
    + right. eauto.
  - right. eexists. apply Step_fix; eauto using TWell_lc.
  - apply IHTyp2; auto.
Qed.

Theorem type_safety2 : forall e e' A, Typing nil nil e Inf A -> e ->* e' ->
  value e' \/ exists e'', step e' e''.
Proof.
  intros e e' A Ht Hs. apply Typing_Typ2 in Ht. revert Ht. induction Hs; intros.
  - eapply progress; eauto.
  - apply IHHs. eapply preservation; eauto.
Qed.

Theorem type_safety : forall e e' A,
    Typing nil nil e Inf A ->
    e ->* e' ->
    value e' \/ exists e'', step e' e''.
Proof.
  intros. eapply type_safety2; eauto.
Qed.
