Require Import Coq.Program.Equality.

Require Import Program.Tactics.

Require Import Metalib.Metatheory.

Require Import List.

Require Import uni.notations.

Require Import uni.algo_worklist.def_extra.

Open Scope aworklist_scope.

Open Scope dworklist_scope.

Require Import Lia.


Ltac dif := match goal with
  | |- context [if ?d then _ else _] => destruct d
  | H : context [if ?d then _ else _] |- _ => destruct d
  end.

(* ===================== Section A: locally nameless infrastructure ===================== *)

Fixpoint tsize (A:typ) : nat :=
  match A with
  | typ_arrow A1 A2 => S (tsize A1 + tsize A2)
  | typ_union A1 A2 => S (tsize A1 + tsize A2)
  | typ_intersection A1 A2 => S (tsize A1 + tsize A2)
  | typ_all A => S (tsize A)
  | _ => 1
  end.

Fixpoint tdeg (n:nat) (A:typ) : Prop :=
  match A with
  | typ_var_b m => m < n
  | typ_arrow A1 A2 => tdeg n A1 /\ tdeg n A2
  | typ_union A1 A2 => tdeg n A1 /\ tdeg n A2
  | typ_intersection A1 A2 => tdeg n A1 /\ tdeg n A2
  | typ_all A => tdeg (S n) A
  | _ => True
  end.

Lemma tsize_open_var : forall A k X, tsize (open_typ_wrt_typ_rec k (typ_var_f X) A) = tsize A.
Proof.
  induction A; intros; simpl; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma tsize_pos : forall A, 1 <= tsize A.
Proof. destruct A; simpl; lia. Qed.

Lemma tdeg_mono : forall A n m, n <= m -> tdeg n A -> tdeg m A.
Proof.
  induction A; intros; simpl in *; intuition eauto; try lia.
  eapply IHA; [|eauto]; lia.
Qed.

Lemma tdeg_open : forall A k B, tdeg (S k) A -> tdeg k B -> tdeg k (open_typ_wrt_typ_rec k B A).
Proof.
  induction A; intros; simpl in *; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; lia.
  apply IHA; auto. eapply tdeg_mono; [|eauto]; lia.
Qed.

Lemma tdeg_open_inv : forall A k B, tdeg k (open_typ_wrt_typ_rec k B A) -> tdeg (S k) A.
Proof.
  induction A; intros; simpl in *; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia.
Qed.

Lemma open_tdeg : forall A k B, tdeg k A -> open_typ_wrt_typ_rec k B A = A.
Proof.
  induction A; intros; simpl in *; try f_equal; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; lia.
Qed.

Lemma lc_tdeg : forall A, lc_typ A -> tdeg 0 A.
Proof.
  induction 1; simpl; auto.
  destruct (atom_fresh empty) as [X _].
  eapply tdeg_open_inv. apply (H0 X).
Qed.

Lemma tdeg_lc_aux : forall n A, tsize A <= n -> tdeg 0 A -> lc_typ A.
Proof.
  induction n; intros A Hs Hd; pose proof (tsize_pos A); try lia.
  destruct A; simpl in *; try solve [constructor]; try lia;
    try solve [destruct Hd; constructor; apply IHn; auto; lia].
  constructor. intros X. apply IHn.
  unfold open_typ_wrt_typ. rewrite tsize_open_var. lia.
  apply tdeg_open; simpl; auto.
Qed.

Lemma tdeg_lc : forall A, tdeg 0 A -> lc_typ A.
Proof. intros. eapply tdeg_lc_aux; eauto. Qed.

Lemma open_lc : forall A k B, lc_typ A -> open_typ_wrt_typ_rec k B A = A.
Proof. intros. apply open_tdeg. eapply tdeg_mono; [|apply lc_tdeg; eauto]. lia. Qed.

Lemma lc_open_all : forall A B, lc_typ (typ_all A) -> lc_typ B -> lc_typ (open_typ_wrt_typ A B).
Proof.
  intros. apply lc_tdeg in H. apply lc_tdeg in H0. apply tdeg_lc.
  simpl in H. apply tdeg_open; auto.
Qed.

Lemma lc_all_open_var : forall A X, lc_typ (open_typ_wrt_typ A (typ_var_f X)) -> lc_typ (typ_all A).
Proof.
  intros. apply lc_tdeg in H. apply tdeg_lc. simpl. eapply tdeg_open_inv; eauto.
Qed.

Lemma subst_tdeg : forall A B X n, tdeg n A -> tdeg 0 B -> tdeg n (subst_typ_in_typ B X A).
Proof.
  induction A; intros; simpl in *; intuition eauto.
  destruct (X == X0); simpl; auto. eapply tdeg_mono; [|eauto]; lia.
Qed.

Lemma lc_subst : forall A B X, lc_typ A -> lc_typ B -> lc_typ (subst_typ_in_typ B X A).
Proof.
  intros. apply tdeg_lc. apply subst_tdeg; apply lc_tdeg; auto.
Qed.

Lemma subst_open_rec : forall A B C X k, lc_typ B ->
  subst_typ_in_typ B X (open_typ_wrt_typ_rec k C A) =
  open_typ_wrt_typ_rec k (subst_typ_in_typ B X C) (subst_typ_in_typ B X A).
Proof.
  induction A; intros; simpl; try f_equal; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destruct (X == X0); simpl; auto. rewrite open_lc; auto.
Qed.

Lemma subst_open : forall A B C X, lc_typ B ->
  subst_typ_in_typ B X (open_typ_wrt_typ A C) =
  open_typ_wrt_typ (subst_typ_in_typ B X A) (subst_typ_in_typ B X C).
Proof. intros. apply subst_open_rec; auto. Qed.

Lemma subst_open_var : forall A B X Y, lc_typ B -> Y <> X ->
  subst_typ_in_typ B X (open_typ_wrt_typ A (typ_var_f Y)) =
  open_typ_wrt_typ (subst_typ_in_typ B X A) (typ_var_f Y).
Proof.
  intros. rewrite subst_open; auto. simpl. destruct (Y == X); subst; auto. congruence.
Qed.

Lemma subst_fresh : forall A B X, X `notin` ftvar_in_typ A -> subst_typ_in_typ B X A = A.
Proof.
  induction A; intros; simpl in *; try f_equal; auto.
  destruct (X == X0); subst; auto. fsetdec.
Qed.

Lemma subst_intro_rec : forall A B X k, X `notin` ftvar_in_typ A ->
  subst_typ_in_typ B X (open_typ_wrt_typ_rec k (typ_var_f X) A) = open_typ_wrt_typ_rec k B A.
Proof.
  induction A; intros; simpl in *; try f_equal; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dif; congruence.
  - destruct (X == X0); subst; auto. fsetdec.
Qed.

Lemma subst_intro : forall A B X, X `notin` ftvar_in_typ A ->
  subst_typ_in_typ B X (open_typ_wrt_typ A (typ_var_f X)) = open_typ_wrt_typ A B.
Proof. intros. apply subst_intro_rec; auto. Qed.

Lemma ftv_open_rec_upper : forall A B k,
  ftvar_in_typ (open_typ_wrt_typ_rec k B A) [<=] ftvar_in_typ A `union` ftvar_in_typ B.
Proof.
  induction A; intros; simpl; try fsetdec.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
  - specialize (IHA1 B k). specialize (IHA2 B k). fsetdec.
  - auto.
  - specialize (IHA1 B k). specialize (IHA2 B k). fsetdec.
  - specialize (IHA1 B k). specialize (IHA2 B k). fsetdec.
Qed.

Lemma ftv_open_rec_lower : forall A B k,
  ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec k B A).
Proof.
  induction A; intros; simpl; try fsetdec.
  - specialize (IHA1 B k). specialize (IHA2 B k). fsetdec.
  - auto.
  - specialize (IHA1 B k). specialize (IHA2 B k). fsetdec.
  - specialize (IHA1 B k). specialize (IHA2 B k). fsetdec.
Qed.

Lemma ftv_open_upper : forall A B,
  ftvar_in_typ (open_typ_wrt_typ A B) [<=] ftvar_in_typ A `union` ftvar_in_typ B.
Proof. intros. apply ftv_open_rec_upper. Qed.

Lemma ftv_open_lower : forall A B,
  ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ A B).
Proof. intros. apply ftv_open_rec_lower. Qed.

Lemma ftv_subst_upper : forall A B X,
  ftvar_in_typ (subst_typ_in_typ B X A) [<=] remove X (ftvar_in_typ A) `union` ftvar_in_typ B.
Proof.
  induction A; intros; simpl; try fsetdec.
  - destruct (X == X0); subst; simpl; fsetdec.
  - specialize (IHA1 B X). specialize (IHA2 B X). fsetdec.
  - auto.
  - specialize (IHA1 B X). specialize (IHA2 B X). fsetdec.
  - specialize (IHA1 B X). specialize (IHA2 B X). fsetdec.
Qed.

Lemma typ_eq_dec : forall (A B : typ), sumbool (A = B) (A <> B).
Proof. decide equality; try apply Nat.eq_dec; apply eq_dec. Qed.

Lemma abind_eq_dec : forall (a b : abind), sumbool (a = b) (a <> b).
Proof. decide equality. apply typ_eq_dec. Qed.

Lemma dbind_eq_dec : forall (a b : dbind), sumbool (a = b) (a <> b).
Proof. decide equality. apply typ_eq_dec. Qed.


(* ===================== Section B: free variables, instantiation, semantics ===================== *)

Fixpoint ftv_exp (e:exp) : atoms :=
  match e with
  | exp_unit => {}
  | exp_var_b _ => {}
  | exp_var_f _ => {}
  | exp_abs e => ftv_exp e
  | exp_app e1 e2 => ftv_exp e1 `union` ftv_exp e2
  | exp_tabs e => ftv_exp e
  | exp_tapp e A => ftv_exp e `union` ftvar_in_typ A
  | exp_anno e A => ftv_exp e `union` ftvar_in_typ A
  end.

Fixpoint ftv_conts (cs:conts) : atoms :=
  match cs with
  | conts_infabs cd => ftv_contd cd
  | conts_inftapp A cs => ftvar_in_typ A `union` ftv_conts cs
  | conts_inftappunion A1 A2 cs => ftvar_in_typ A1 `union` ftvar_in_typ A2 `union` ftv_conts cs
  | conts_unioninftapp A cs => ftvar_in_typ A `union` ftv_conts cs
  | conts_sub A => ftvar_in_typ A
  end
with ftv_contd (cd:contd) : atoms :=
  match cd with
  | contd_infabsunion A cd => ftvar_in_typ A `union` ftv_contd cd
  | contd_infapp e cs => ftv_exp e `union` ftv_conts cs
  | contd_unioninfabs A B cd => ftvar_in_typ A `union` ftvar_in_typ B `union` ftv_contd cd
  end.

Definition ftv_work (w:work) : atoms :=
  match w with
  | work_infer e cs => ftv_exp e `union` ftv_conts cs
  | work_check e A => ftv_exp e `union` ftvar_in_typ A
  | work_infabs A cd => ftvar_in_typ A `union` ftv_contd cd
  | work_infabsunion A1 B1 A2 cd => ftvar_in_typ A1 `union` ftvar_in_typ B1 `union` ftvar_in_typ A2 `union` ftv_contd cd
  | work_infapp A B e cs => ftvar_in_typ A `union` ftvar_in_typ B `union` ftv_exp e `union` ftv_conts cs
  | work_inftapp A1 A2 cs => ftvar_in_typ A1 `union` ftvar_in_typ A2 `union` ftv_conts cs
  | work_sub A1 A2 => ftvar_in_typ A1 `union` ftvar_in_typ A2
  | work_inftappunion A1 A2 B cs => ftvar_in_typ A1 `union` ftvar_in_typ A2 `union` ftvar_in_typ B `union` ftv_conts cs
  | work_unioninftapp A1 A2 cs => ftvar_in_typ A1 `union` ftvar_in_typ A2 `union` ftv_conts cs
  | work_unioninfabs A1 B1 A2 B2 cd => ftvar_in_typ A1 `union` ftvar_in_typ B1 `union` ftvar_in_typ A2 `union` ftvar_in_typ B2 `union` ftv_contd cd
  | work_applys cs A => ftv_conts cs `union` ftvar_in_typ A
  | work_applyd cd A B => ftv_contd cd `union` ftvar_in_typ A `union` ftvar_in_typ B
  end.

Scheme conts_ind' := Induction for conts Sort Prop
  with contd_ind' := Induction for contd Sort Prop.
Combined Scheme conts_contd_ind from conts_ind', contd_ind'.

(* simultaneous substitution *)

Fixpoint lk (X:atom) (s:list (atom*typ)) : option typ :=
  match s with
  | nil => None
  | (Y,T)::s' => if X == Y then Some T else lk X s'
  end.

Fixpoint isub (s:list (atom*typ)) (A:typ) : typ :=
  match A with
  | typ_var_f X => match lk X s with Some T => T | None => typ_var_f X end
  | typ_arrow A1 A2 => typ_arrow (isub s A1) (isub s A2)
  | typ_all A => typ_all (isub s A)
  | typ_union A1 A2 => typ_union (isub s A1) (isub s A2)
  | typ_intersection A1 A2 => typ_intersection (isub s A1) (isub s A2)
  | _ => A
  end.

Fixpoint isub_exp (s:list (atom*typ)) (e:exp) : exp :=
  match e with
  | exp_abs e => exp_abs (isub_exp s e)
  | exp_app e1 e2 => exp_app (isub_exp s e1) (isub_exp s e2)
  | exp_tabs e => exp_tabs (isub_exp s e)
  | exp_tapp e A => exp_tapp (isub_exp s e) (isub s A)
  | exp_anno e A => exp_anno (isub_exp s e) (isub s A)
  | _ => e
  end.

Fixpoint isub_conts (s:list (atom*typ)) (cs:conts) : conts :=
  match cs with
  | conts_infabs cd => conts_infabs (isub_contd s cd)
  | conts_inftapp A cs => conts_inftapp (isub s A) (isub_conts s cs)
  | conts_inftappunion A1 A2 cs => conts_inftappunion (isub s A1) (isub s A2) (isub_conts s cs)
  | conts_unioninftapp A cs => conts_unioninftapp (isub s A) (isub_conts s cs)
  | conts_sub A => conts_sub (isub s A)
  end
with isub_contd (s:list (atom*typ)) (cd:contd) : contd :=
  match cd with
  | contd_infabsunion A cd => contd_infabsunion (isub s A) (isub_contd s cd)
  | contd_infapp e cs => contd_infapp (isub_exp s e) (isub_conts s cs)
  | contd_unioninfabs A B cd => contd_unioninfabs (isub s A) (isub s B) (isub_contd s cd)
  end.

Definition isub_work (s:list (atom*typ)) (w:work) : work :=
  match w with
  | work_infer e cs => work_infer (isub_exp s e) (isub_conts s cs)
  | work_check e A => work_check (isub_exp s e) (isub s A)
  | work_infabs A cd => work_infabs (isub s A) (isub_contd s cd)
  | work_infabsunion A1 B1 A2 cd => work_infabsunion (isub s A1) (isub s B1) (isub s A2) (isub_contd s cd)
  | work_infapp A B e cs => work_infapp (isub s A) (isub s B) (isub_exp s e) (isub_conts s cs)
  | work_inftapp A1 A2 cs => work_inftapp (isub s A1) (isub s A2) (isub_conts s cs)
  | work_sub A1 A2 => work_sub (isub s A1) (isub s A2)
  | work_inftappunion A1 A2 B cs => work_inftappunion (isub s A1) (isub s A2) (isub s B) (isub_conts s cs)
  | work_unioninftapp A1 A2 cs => work_unioninftapp (isub s A1) (isub s A2) (isub_conts s cs)
  | work_unioninfabs A1 B1 A2 B2 cd => work_unioninfabs (isub s A1) (isub s B1) (isub s A2) (isub s B2) (isub_contd s cd)
  | work_applys cs A => work_applys (isub_conts s cs) (isub s A)
  | work_applyd cd A B => work_applyd (isub_contd s cd) (isub s A) (isub s B)
  end.

Definition isub_bind (s:list (atom*typ)) (b:abind) : abind :=
  match b with
  | abind_var_typ A => abind_var_typ (isub s A)
  | _ => b
  end.

Fixpoint inst (s:list (atom*typ)) (G:aworklist) : aworklist :=
  match G with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_var G' X abind_etvar_empty => inst s G'
  | aworklist_cons_var G' X b => aworklist_cons_var (inst s G') X (isub_bind s b)
  | aworklist_cons_work G' w => aworklist_cons_work (inst s G') (isub_work s w)
  end.

Definition to_dbind (b:abind) : dbind :=
  match b with
  | abind_stvar_empty => dbind_stvar_empty
  | abind_var_typ A => dbind_typ A
  | _ => dbind_tvar_empty
  end.

Fixpoint dwl_env (O:aworklist) : denv :=
  match O with
  | aworklist_empty => nil
  | aworklist_cons_var O' X b => (X, to_dbind b) :: dwl_env O'
  | aworklist_cons_work O' _ => dwl_env O'
  end.

(* declarative semantics of works *)

Fixpoint conts_holds (P:denv) (cs:conts) (A:typ) {struct cs} : Prop :=
  match cs with
  | conts_infabs cd => exists B C, d_infabs P A B C /\ contd_holds P cd B C
  | conts_inftapp B cs' => exists C, d_inftapp P A B C /\ conts_holds P cs' C
  | conts_inftappunion A2 B cs' => exists C2, d_inftapp P A2 B C2 /\ conts_holds P cs' (typ_union A C2)
  | conts_unioninftapp A1 cs' => conts_holds P cs' (typ_union A1 A)
  | conts_sub B => d_sub P A B
  end
with contd_holds (P:denv) (cd:contd) (A B:typ) {struct cd} : Prop :=
  match cd with
  | contd_infabsunion A2 cd' => exists B2 C2, d_infabs P A2 B2 C2 /\ contd_holds P cd' (typ_intersection A B2) (typ_union B C2)
  | contd_infapp e cs => d_chk_inf P e typingmode__chk A /\ conts_holds P cs B
  | contd_unioninfabs B1 C1 cd' => contd_holds P cd' (typ_intersection B1 A) (typ_union C1 B)
  end.

Definition work_holds (P:denv) (w:work) : Prop :=
  match w with
  | work_infer e cs => exists A, d_chk_inf P e typingmode__inf A /\ conts_holds P cs A
  | work_check e A => d_chk_inf P e typingmode__chk A
  | work_infabs A cd => exists B C, d_infabs P A B C /\ contd_holds P cd B C
  | work_infabsunion B1 C1 A2 cd => exists B2 C2, d_infabs P A2 B2 C2 /\ contd_holds P cd (typ_intersection B1 B2) (typ_union C1 C2)
  | work_infapp A B e cs => d_chk_inf P e typingmode__chk A /\ conts_holds P cs B
  | work_inftapp A B cs => exists C, d_inftapp P A B C /\ conts_holds P cs C
  | work_sub A B => d_sub P A B
  | work_inftappunion C1 A2 B cs => exists C2, d_inftapp P A2 B C2 /\ conts_holds P cs (typ_union C1 C2)
  | work_unioninftapp C1 C2 cs => conts_holds P cs (typ_union C1 C2)
  | work_unioninfabs B1 C1 B2 C2 cd => contd_holds P cd (typ_intersection B1 B2) (typ_union C1 C2)
  | work_applys cs A => conts_holds P cs A
  | work_applyd cd A B => contd_holds P cd A B
  end.

Fixpoint dsem (O:aworklist) : Prop :=
  match O with
  | aworklist_empty => True
  | aworklist_cons_var O' _ _ => dsem O'
  | aworklist_cons_work O' w => work_holds (dwl_env O') w /\ dsem O'
  end.

(* algorithmic well-formedness *)

Definition no_stvar (E:aenv) := forall X, ~ binds X abind_stvar_empty E.

Definition is_sub_work (w:work) : Prop :=
  match w with work_sub _ _ => True | _ => False end.

Fixpoint wf_conts (E:aenv) (cs:conts) : Prop :=
  match cs with
  | conts_infabs cd => wf_contd E cd
  | conts_inftapp B cs => a_wf_typ E B /\ wf_conts E cs
  | conts_inftappunion A2 B cs => a_wf_typ E A2 /\ a_wf_typ E B /\ wf_conts E cs
  | conts_unioninftapp A cs => a_wf_typ E A /\ wf_conts E cs
  | conts_sub B => a_wf_typ E B
  end
with wf_contd (E:aenv) (cd:contd) : Prop :=
  match cd with
  | contd_infabsunion A cd => a_wf_typ E A /\ wf_contd E cd
  | contd_infapp e cs => a_wf_exp E e /\ wf_conts E cs
  | contd_unioninfabs A B cd => a_wf_typ E A /\ a_wf_typ E B /\ wf_contd E cd
  end.

Definition wf_work (E:aenv) (w:work) : Prop :=
  match w with
  | work_infer e cs => a_wf_exp E e /\ wf_conts E cs
  | work_check e A => a_wf_exp E e /\ a_wf_typ E A
  | work_infabs A cd => a_wf_typ E A /\ wf_contd E cd
  | work_infabsunion A1 B1 A2 cd => a_wf_typ E A1 /\ a_wf_typ E B1 /\ a_wf_typ E A2 /\ wf_contd E cd
  | work_infapp A B e cs => a_wf_typ E A /\ a_wf_typ E B /\ a_wf_exp E e /\ wf_conts E cs
  | work_inftapp A1 A2 cs => a_wf_typ E A1 /\ a_wf_typ E A2 /\ wf_conts E cs
  | work_sub A1 A2 => a_wf_typ E A1 /\ a_wf_typ E A2
  | work_inftappunion A1 A2 B cs => a_wf_typ E A1 /\ a_wf_typ E A2 /\ a_wf_typ E B /\ wf_conts E cs
  | work_unioninftapp A1 A2 cs => a_wf_typ E A1 /\ a_wf_typ E A2 /\ wf_conts E cs
  | work_unioninfabs A1 B1 A2 B2 cd => a_wf_typ E A1 /\ a_wf_typ E B1 /\ a_wf_typ E A2 /\ a_wf_typ E B2 /\ wf_contd E cd
  | work_applys cs A => wf_conts E cs /\ a_wf_typ E A
  | work_applyd cd A B => wf_contd E cd /\ a_wf_typ E A /\ a_wf_typ E B
  end.

Definition wf_bind (E:aenv) (b:abind) : Prop :=
  match b with
  | abind_tvar_empty => no_stvar E
  | abind_var_typ A => no_stvar E /\ a_wf_typ E A
  | _ => True
  end.

Fixpoint awf (G:aworklist) : Prop :=
  match G with
  | aworklist_empty => True
  | aworklist_cons_var G' X b => awf G' /\ X `notin` dom (awl_to_aenv G') /\ wf_bind (awl_to_aenv G') b
  | aworklist_cons_work G' w => awf G' /\ wf_work (awl_to_aenv G') w /\ (is_sub_work w \/ no_stvar (awl_to_aenv G'))
  end.

Fixpoint valid (s:list (atom*typ)) (G:aworklist) : Prop :=
  match G with
  | aworklist_empty => True
  | aworklist_cons_var G' X b => valid s G' /\
      match b with
      | abind_etvar_empty => exists T, lk X s = Some T /\ d_mono_typ (dwl_env (inst s G')) T
      | _ => lk X s = None
      end
  | aworklist_cons_work G' _ => valid s G'
  end.

(* ------------- basic lemmas on isub ------------- *)

Definition rlc (s:list (atom*typ)) := forall X T, lk X s = Some T -> lc_typ T.

Lemma isub_open_rec : forall s A C k, rlc s ->
  isub s (open_typ_wrt_typ_rec k C A) = open_typ_wrt_typ_rec k (isub s C) (isub s A).
Proof.
  induction A; intros; simpl; try f_equal; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destruct (lk X s) eqn:E; simpl; auto. rewrite open_lc; eauto.
Qed.

Lemma isub_open : forall s A C, rlc s ->
  isub s (open_typ_wrt_typ A C) = open_typ_wrt_typ (isub s A) (isub s C).
Proof. intros. apply isub_open_rec; auto. Qed.

Lemma isub_exp_open_typ_rec : forall s e C k, rlc s ->
  isub_exp s (open_exp_wrt_typ_rec k C e) = open_exp_wrt_typ_rec k (isub s C) (isub_exp s e).
Proof.
  induction e; intros; simpl; try f_equal; auto using isub_open_rec.
Qed.

Lemma isub_exp_open_typ : forall s e C, rlc s ->
  isub_exp s (open_exp_wrt_typ e C) = open_exp_wrt_typ (isub_exp s e) (isub s C).
Proof. intros. apply isub_exp_open_typ_rec; auto. Qed.

Lemma isub_exp_open_exp_rec : forall s e e' k,
  isub_exp s (open_exp_wrt_exp_rec k e' e) = open_exp_wrt_exp_rec k (isub_exp s e') (isub_exp s e).
Proof.
  induction e; intros; simpl; try f_equal; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma isub_exp_open_exp : forall s e e',
  isub_exp s (open_exp_wrt_exp e e') = open_exp_wrt_exp (isub_exp s e) (isub_exp s e').
Proof. intros. apply isub_exp_open_exp_rec. Qed.

Lemma isub_subst : forall s A B X, isub s (typ_var_f X) = isub s B ->
  isub s (subst_typ_in_typ B X A) = isub s A.
Proof.
  induction A; intros; simpl; try f_equal; auto.
  dif; subst; simpl; auto.
Qed.

Lemma isub_exp_subst : forall s e B X, isub s (typ_var_f X) = isub s B ->
  isub_exp s (subst_typ_in_exp B X e) = isub_exp s e.
Proof.
  induction e; intros; simpl; try f_equal; auto using isub_subst.
Qed.

Lemma isub_conts_contd_subst : forall s B X, isub s (typ_var_f X) = isub s B ->
  (forall cs, isub_conts s (subst_typ_in_conts B X cs) = isub_conts s cs) /\
  (forall cd, isub_contd s (subst_typ_in_contd B X cd) = isub_contd s cd).
Proof.
  intros s B X H. apply conts_contd_ind; intros; simpl; try f_equal;
    auto using isub_subst, isub_exp_subst.
Qed.

Lemma isub_work_subst : forall s w B X, isub s (typ_var_f X) = isub s B ->
  isub_work s (subst_typ_in_work B X w) = isub_work s w.
Proof.
  intros. pose proof (isub_conts_contd_subst s B X H) as [? ?].
  destruct w; simpl; f_equal; auto using isub_subst, isub_exp_subst.
Qed.

Lemma isub_bind_subst : forall s b B X, isub s (typ_var_f X) = isub s B ->
  isub_bind s (subst_typ_in_abind B X b) = isub_bind s b.
Proof.
  intros. destruct b; simpl; auto. f_equal. apply isub_subst; auto.
Qed.

Definition agree (L:atoms) (s1 s2:list (atom*typ)) := forall X, X `in` L -> lk X s1 = lk X s2.

Lemma agree_sub : forall L L' s1 s2, L [<=] L' -> agree L' s1 s2 -> agree L s1 s2.
Proof. unfold agree; intros. apply H0. fsetdec. Qed.

Lemma isub_agree : forall A s1 s2, agree (ftvar_in_typ A) s1 s2 -> isub s1 A = isub s2 A.
Proof.
  induction A; intros; simpl in *; f_equal;
    try (first [apply IHA1 | apply IHA2 | apply IHA]; eapply agree_sub; [|eauto]; fsetdec).
  all: try reflexivity. rewrite H; [auto | fsetdec].
Qed.

Lemma isub_exp_agree : forall e s1 s2, agree (ftv_exp e) s1 s2 -> isub_exp s1 e = isub_exp s2 e.
Proof.
  induction e; intros; simpl in *; f_equal;
    try (first [apply IHe1 | apply IHe2 | apply IHe | apply isub_agree]; eapply agree_sub; [|eauto]; fsetdec).
  all: reflexivity.
Qed.

Lemma isub_conts_contd_agree : forall s1 s2,
  (forall cs, agree (ftv_conts cs) s1 s2 -> isub_conts s1 cs = isub_conts s2 cs) /\
  (forall cd, agree (ftv_contd cd) s1 s2 -> isub_contd s1 cd = isub_contd s2 cd).
Proof.
  intros s1 s2. apply conts_contd_ind; intros; simpl in *; f_equal;
    try (apply isub_agree || apply isub_exp_agree || apply H || apply H0);
    eapply agree_sub; eauto; fsetdec.
Qed.

Lemma isub_conts_agree : forall cs s1 s2, agree (ftv_conts cs) s1 s2 -> isub_conts s1 cs = isub_conts s2 cs.
Proof. intros. apply isub_conts_contd_agree; auto. Qed.

Lemma isub_contd_agree : forall cd s1 s2, agree (ftv_contd cd) s1 s2 -> isub_contd s1 cd = isub_contd s2 cd.
Proof. intros. apply isub_conts_contd_agree; auto. Qed.

Lemma isub_work_agree : forall w s1 s2, agree (ftv_work w) s1 s2 -> isub_work s1 w = isub_work s2 w.
Proof.
  intros. destruct w; simpl in *; f_equal;
    try (apply isub_agree || apply isub_exp_agree || apply isub_conts_agree || apply isub_contd_agree);
    eapply agree_sub; eauto; fsetdec.
Qed.

Lemma inst_app : forall s G1 G2, inst s (awl_app G1 G2) = awl_app (inst s G1) (inst s G2).
Proof.
  induction G1; intros; simpl; auto.
  - destruct ab; simpl; f_equal; auto.
  - f_equal; auto.
Qed.

Lemma dwl_env_app : forall O1 O2, dwl_env (awl_app O1 O2) = dwl_env O1 ++ dwl_env O2.
Proof. induction O1; intros; simpl; f_equal; auto. Qed.

Lemma aenv_app : forall G1 G2, awl_to_aenv (awl_app G1 G2) = awl_to_aenv G1 ++ awl_to_aenv G2.
Proof. induction G1; intros; simpl; auto. rewrite IHG1; auto. Qed.

Lemma isub_nil : forall A, isub nil A = A.
Proof. induction A; simpl; f_equal; auto. Qed.

Lemma isub_exp_nil : forall e, isub_exp nil e = e.
Proof. induction e; simpl; f_equal; auto using isub_nil. Qed.

Lemma lk_dom : forall X s, X `notin` dom s -> lk X s = None.
Proof.
  induction s; simpl; intros; auto. destruct a. dif; subst; auto. fsetdec.
Qed.

Lemma lk_in_dom : forall X s T, lk X s = Some T -> X `in` dom s.
Proof.
  induction s; simpl; intros; try discriminate. destruct a as [Y U]. dif. subst; fsetdec. apply IHs in H. fsetdec.
Qed.

(* free variables of isub *)
Lemma ftv_isub_var : forall s A X T, X `in` ftvar_in_typ A -> lk X s = Some T ->
  ftvar_in_typ T [<=] ftvar_in_typ (isub s A).
Proof.
  induction A; intros; simpl in *; try fsetdec.
  - assert (X0 = X) by fsetdec. subst. rewrite H0. fsetdec.
  - apply AtomSetImpl.union_1 in H. destruct H; [rewrite IHA1|rewrite IHA2]; eauto; fsetdec.
  - eauto.
  - apply AtomSetImpl.union_1 in H. destruct H; [rewrite IHA1|rewrite IHA2]; eauto; fsetdec.
  - apply AtomSetImpl.union_1 in H. destruct H; [rewrite IHA1|rewrite IHA2]; eauto; fsetdec.
Qed.

Lemma ftv_isub_keep : forall s A X, X `in` ftvar_in_typ A -> lk X s = None ->
  X `in` ftvar_in_typ (isub s A).
Proof.
  induction A; intros; simpl in *; try fsetdec.
  - assert (X0 = X) by fsetdec. subst. rewrite H0. simpl. fsetdec.
  - apply AtomSetImpl.union_1 in H. destruct H; [apply AtomSetImpl.union_2|apply AtomSetImpl.union_3]; eauto.
  - eauto.
  - apply AtomSetImpl.union_1 in H. destruct H; [apply AtomSetImpl.union_2|apply AtomSetImpl.union_3]; eauto.
  - apply AtomSetImpl.union_1 in H. destruct H; [apply AtomSetImpl.union_2|apply AtomSetImpl.union_3]; eauto.
Qed.

Lemma tsize_isub_var_le : forall s A X, X `in` ftvar_in_typ A -> tsize (isub s (typ_var_f X)) <= tsize (isub s A).
Proof.
  induction A; intros; simpl in *; try fsetdec;
  try (match goal with H : ?a `in` singleton ?b |- _ => assert (a = b) by fsetdec; subst; lia end);
  repeat match goal with H : _ `in` union _ _ |- _ => apply AtomSetImpl.union_1 in H; destruct H end;
  repeat match goal with IH : forall X, X `in` ?S -> _, H : ?Y `in` ?S |- _ => specialize (IH Y H) end;
  simpl in *; lia.
Qed.

Lemma tsize_isub_var : forall s A X, X `in` ftvar_in_typ A -> A <> typ_var_f X ->
  tsize (isub s (typ_var_f X)) < tsize (isub s A).
Proof.
  intros s A X H1 H2. destruct A; simpl in *; try fsetdec;
  try (match goal with H : ?a `in` singleton ?b |- _ => assert (a = b) by fsetdec; subst; congruence end);
  repeat match goal with H : _ `in` union _ _ |- _ => apply AtomSetImpl.union_1 in H; destruct H end;
  repeat match goal with H : ?Y `in` ftvar_in_typ ?A |- _ => apply (tsize_isub_var_le s) in H end;
  simpl in *; lia.
Qed.


(* ===================== Section C: algorithmic well-formedness ===================== *)

Definition tkind (b:abind) : Prop := match b with abind_var_typ _ => False | _ => True end.
Definition ktrans (S:atoms) (E E':aenv) := forall X b, X `in` S -> tkind b -> binds X b E -> binds X b E'.
Definition vtrans (E E':aenv) := forall x A, binds x (abind_var_typ A) E -> exists A', binds x (abind_var_typ A') E'.

Lemma ktrans_sub : forall S S' E E', S [<=] S' -> ktrans S' E E' -> ktrans S E E'.
Proof. unfold ktrans; intros. apply H0; auto. Qed.

Lemma ktrans_cons : forall S E E' Y b, Y `notin` dom E -> ktrans (remove Y S) E E' ->
  ktrans S ((Y,b)::E) ((Y,b)::E').
Proof.
  unfold ktrans; intros. apply binds_cons_1 in H3. destruct H3 as [[? ?]|?]; subst.
  - simpl; auto.
  - apply binds_cons_3. apply H0; auto. assert (X `in` dom E) by eauto using binds_In.
    assert (X <> Y) by (intro; subst; contradiction). fsetdec.
Qed.

Lemma ktrans_cons_var : forall S E E' x A A', ktrans S E E' ->
  ktrans S ((x,abind_var_typ A)::E) ((x,abind_var_typ A')::E').
Proof.
  unfold ktrans; intros. apply binds_cons_1 in H2. destruct H2 as [[? ?]|?]; subst.
  - simpl in H1; contradiction.
  - apply binds_cons_3. apply H; auto.
Qed.

Lemma ktrans_app : forall S E F, ktrans S E (F ++ E).
Proof. unfold ktrans; intros. apply binds_app_3; auto. Qed.

Lemma vtrans_app : forall E F, vtrans E (F ++ E).
Proof. unfold vtrans; intros. exists A. apply binds_app_3; auto. Qed.

Lemma vtrans_cons_tkind : forall E E' Y b, tkind b -> vtrans E E' -> vtrans ((Y,b)::E) ((Y,b)::E').
Proof.
  unfold vtrans; intros. apply binds_cons_1 in H1. destruct H1 as [[? ?]|?]; subst.
  - simpl in H; contradiction.
  - destruct (H0 _ _ H1) as [A' ?]. exists A'. apply binds_cons_3; auto.
Qed.

Lemma vtrans_cons_var : forall E E' x A A', vtrans E E' ->
  vtrans ((x,abind_var_typ A)::E) ((x,abind_var_typ A')::E').
Proof.
  unfold vtrans; intros. apply binds_cons_1 in H0. destruct H0 as [[? ?]|?]; subst.
  - exists A'. simpl; auto.
  - destruct (H _ _ H0) as [A'' ?]. exists A''. apply binds_cons_3; auto.
Qed.

Lemma s_in_lc : forall X A, s_in X A -> lc_typ A.
Proof.
  induction 1; try solve [constructor; auto].
  destruct (atom_fresh L) as [Y ?]. apply lc_all_open_var with (X := Y); auto.
Qed.

Lemma a_wf_typ_lc : forall E A, a_wf_typ E A -> lc_typ A.
Proof.
  induction 1; try solve [constructor; auto].
  destruct (atom_fresh L) as [Y ?]. apply lc_all_open_var with (X := Y); auto.
Qed.

Lemma a_mono_typ_lc : forall E A, a_mono_typ E A -> lc_typ A.
Proof. induction 1; constructor; auto. Qed.

Lemma a_mono_typ_wf : forall E A, a_mono_typ E A -> a_wf_typ E A.
Proof. induction 1; eauto using a_wf_typ. Qed.

Lemma a_wf_typ_ftv : forall E A, a_wf_typ E A -> ftvar_in_typ A [<=] dom E.
Proof.
  induction 1; simpl; try fsetdec; try (apply binds_In in H; fsetdec).
  destruct (atom_fresh (L `union` ftvar_in_typ A)) as [Y ?].
  specialize (H1 Y ltac:(fsetdec)). simpl in H1.
  pose proof (ftv_open_lower A (typ_var_f Y)). fsetdec.
Qed.

Lemma s_in_subst : forall Y C A X, s_in Y C -> Y <> X -> lc_typ A ->
  s_in Y (subst_typ_in_typ A X C).
Proof.
  induction 1; intros; simpl.
  - dif; subst; try congruence; constructor.
  - apply s_in__arrow1; auto using lc_subst.
  - apply s_in__arrow2; auto using lc_subst.
  - match goal with |- s_in _ (typ_all (subst_typ_in_typ _ ?Z _)) => apply s_in__all with (L := L `union` singleton Z) end. intros.
    rewrite <- subst_open_var; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma a_wf_typ_mono : forall E A, a_wf_typ E A -> forall E', ktrans (ftvar_in_typ A) E E' -> a_wf_typ E' A.
Proof.
  induction 1; intros; simpl in *;
    try solve [constructor];
    try solve [match goal with H: binds ?X ?b ?S, K: ktrans _ ?S ?E2 |- _ => assert (binds X b E2) by (apply K; simpl; auto; fsetdec) end; eauto using a_wf_typ];
    try solve [constructor; [apply IHa_wf_typ1 | apply IHa_wf_typ2];
               eapply ktrans_sub; eauto; fsetdec].
  apply a_wf_typ__all with (L := L `union` dom Σ `union` dom E'); intros; auto.
  apply H1; auto. apply ktrans_cons; auto.
  eapply ktrans_sub; eauto. pose proof (ftv_open_upper A (typ_var_f X)). simpl in *. fsetdec.
Qed.

Lemma a_wf_typ_weaken : forall E F A, a_wf_typ E A -> a_wf_typ (F ++ E) A.
Proof. intros. eapply a_wf_typ_mono; eauto using ktrans_app. Qed.

Lemma a_wf_typ_subst : forall E B, a_wf_typ E B -> forall E' A X, a_wf_typ E' A ->
  ktrans (remove X (ftvar_in_typ B)) E E' -> a_wf_typ E' (subst_typ_in_typ A X B).
Proof.
  induction 1; intros; simpl in *;
    try solve [constructor; [apply IHa_wf_typ1 | apply IHa_wf_typ2]; auto;
               eapply ktrans_sub; eauto; fsetdec];
    try solve [constructor].
  1-3: dif; subst; auto; match goal with H: binds ?Z ?b ?S, K: ktrans _ ?S ?E2 |- _ => assert (binds Z b E2) by (apply K; simpl; auto; fsetdec) end; eauto using a_wf_typ.
  apply a_wf_typ__all with (L := L `union` dom Σ `union` dom E' `union` singleton X); intros Y HY.
  - rewrite <- subst_open_var; [| eapply a_wf_typ_lc; eauto | fsetdec].
    apply s_in_subst; [apply H; fsetdec | fsetdec | eapply a_wf_typ_lc; eauto].
  - rewrite <- subst_open_var; [| eapply a_wf_typ_lc; eauto | fsetdec].
    apply H1; [fsetdec | apply a_wf_typ_weaken with (F := Y ~ abind_tvar_empty); auto | ].
    apply ktrans_cons; [fsetdec|]. eapply ktrans_sub; eauto.
    pose proof (ftv_open_upper A (typ_var_f Y)). simpl in *. fsetdec.
Qed.

Lemma a_wf_typ_open_kind : forall E A X b, a_wf_typ E (typ_all A) -> tkind b ->
  a_wf_typ ((X,b)::E) (open_typ_wrt_typ A (typ_var_f X)).
Proof.
  intros. inversion H; subst.
  destruct (atom_fresh (L `union` ftvar_in_typ A `union` dom E `union` singleton X)) as [Y ?].
  rewrite <- (subst_intro A (typ_var_f X) Y); [|fsetdec].
  eapply a_wf_typ_subst; eauto.
  - destruct b; simpl in H0; try contradiction; [apply a_wf_typ__tvar | apply a_wf_typ__stvar | apply a_wf_typ__etvar]; simpl; auto.
  - unfold ktrans; intros Z c HZ Hk Hb. apply binds_cons_1 in Hb. destruct Hb as [[? ?]|?]; subst.
    + fsetdec.
    + apply binds_cons_3; auto.
Qed.

Lemma a_wf_typ_open : forall E A B, a_wf_typ E (typ_all A) -> a_wf_typ E B ->
  a_wf_typ E (open_typ_wrt_typ A B).
Proof.
  intros. inversion H; subst.
  destruct (atom_fresh (L `union` ftvar_in_typ A `union` dom E)) as [Y ?].
  rewrite <- (subst_intro A B Y); [|fsetdec].
  eapply a_wf_typ_subst; eauto.
  unfold ktrans; intros Z c HZ Hk Hb. apply binds_cons_1 in Hb. destruct Hb as [[? ?]|?]; subst; auto.
  fsetdec.
Qed.

Lemma a_wf_typ_all_s_in : forall E A, a_wf_typ E (typ_all A) ->
  exists L, forall X, X `notin` L -> s_in X (open_typ_wrt_typ A (typ_var_f X)).
Proof. intros. inversion H; subst; eauto. Qed.

(* LN lemmas for expressions *)

Lemma ftv_exp_open_exp_rec : forall e e' k,
  ftv_exp (open_exp_wrt_exp_rec k e' e) [<=] ftv_exp e `union` ftv_exp e' /\
  ftv_exp e [<=] ftv_exp (open_exp_wrt_exp_rec k e' e).
Proof.
  induction e; intros; simpl; try (split; fsetdec).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; split; fsetdec.
  - destruct (IHe e' (S k)). split; fsetdec.
  - destruct (IHe1 e' k). destruct (IHe2 e' k). split; fsetdec.
  - destruct (IHe e' k). split; fsetdec.
  - destruct (IHe e' k). split; fsetdec.
  - destruct (IHe e' k). split; fsetdec.
Qed.

Lemma ftv_exp_open_var : forall e x,
  ftv_exp (open_exp_wrt_exp e (exp_var_f x)) [=] ftv_exp e.
Proof.
  intros. destruct (ftv_exp_open_exp_rec e (exp_var_f x) 0). simpl in *. fsetdec.
Qed.

Lemma ftv_exp_open_typ_rec : forall e C k,
  ftv_exp (open_exp_wrt_typ_rec k C e) [<=] ftv_exp e `union` ftvar_in_typ C /\
  ftv_exp e [<=] ftv_exp (open_exp_wrt_typ_rec k C e).
Proof.
  induction e; intros; simpl; try (split; fsetdec).
  - destruct (IHe C k). split; fsetdec.
  - destruct (IHe1 C k). destruct (IHe2 C k). split; fsetdec.
  - destruct (IHe C (S k)). split; fsetdec.
  - destruct (IHe C k). pose proof (ftv_open_rec_upper A C k). pose proof (ftv_open_rec_lower A C k).
    split; fsetdec.
  - destruct (IHe C k). pose proof (ftv_open_rec_upper A C k). pose proof (ftv_open_rec_lower A C k).
    split; fsetdec.
Qed.

Lemma subst_exp_open_exp_rec : forall e e' A X k,
  subst_typ_in_exp A X (open_exp_wrt_exp_rec k e' e) =
  open_exp_wrt_exp_rec k (subst_typ_in_exp A X e') (subst_typ_in_exp A X e).
Proof.
  induction e; intros; simpl; try f_equal; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma subst_exp_open_var : forall e A X x,
  subst_typ_in_exp A X (open_exp_wrt_exp e (exp_var_f x)) =
  open_exp_wrt_exp (subst_typ_in_exp A X e) (exp_var_f x).
Proof. intros. unfold open_exp_wrt_exp. rewrite subst_exp_open_exp_rec. auto. Qed.

Lemma subst_exp_open_typ_rec : forall e C A X k, lc_typ A ->
  subst_typ_in_exp A X (open_exp_wrt_typ_rec k C e) =
  open_exp_wrt_typ_rec k (subst_typ_in_typ A X C) (subst_typ_in_exp A X e).
Proof.
  induction e; intros; simpl; try f_equal; auto using subst_open_rec.
Qed.

Lemma subst_exp_open_tvar : forall e A X Y, lc_typ A -> Y <> X ->
  subst_typ_in_exp A X (open_exp_wrt_typ e (typ_var_f Y)) =
  open_exp_wrt_typ (subst_typ_in_exp A X e) (typ_var_f Y).
Proof.
  intros. unfold open_exp_wrt_typ. rewrite subst_exp_open_typ_rec; auto. simpl.
  destruct (Y == X); subst; try congruence; auto.
Qed.

Lemma a_wf_exp_ftv : forall E e, a_wf_exp E e -> ftv_exp e [<=] dom E.
Proof.
  induction 1; simpl; try fsetdec.
  - destruct (atom_fresh (L `union` ftv_exp e)) as [x ?]. specialize (H1 x ltac:(fsetdec)).
    rewrite ftv_exp_open_var in H1. simpl in H1. fsetdec.
  - destruct (atom_fresh (L `union` ftv_exp e `union` ftvar_in_typ A)) as [X ?].
    specialize (H1 X ltac:(fsetdec)). simpl in H1.
    destruct (ftv_exp_open_typ_rec e (typ_var_f X) 0).
    pose proof (ftv_open_lower A (typ_var_f X)). unfold open_exp_wrt_typ in H1. fsetdec.
  - apply a_wf_typ_ftv in H. fsetdec.
  - apply a_wf_typ_ftv in H. fsetdec.
Qed.

Ltac kt := eapply ktrans_sub; [|eassumption]; simpl;
  repeat match goal with |- context [ftv_exp (open_exp_wrt_exp ?e (exp_var_f ?x))] => rewrite (ftv_exp_open_var e x) end;
  fsetdec.

Lemma a_wf_exp_mono : forall E e, a_wf_exp E e -> forall E', ktrans (ftv_exp e) E E' -> vtrans E E' ->
  a_wf_exp E' e.
Proof.
  induction 1; intros; simpl in *.
  - constructor.
  - destruct (H1 _ _ H) as [A' ?]. eauto using a_wf_exp.
  - apply a_wf_exp__abs with (L := L `union` dom Σ `union` dom E') (T := typ_unit); [constructor|].
    intros x Hx. apply H1; [fsetdec| |].
    + apply ktrans_cons_var. kt.
    + apply vtrans_cons_var; auto.
  - constructor; [apply IHa_wf_exp1 | apply IHa_wf_exp2]; auto; kt.
  - apply a_wf_exp__tabs with (L := L `union` dom Σ `union` dom E'); intros X HX; [apply H; fsetdec|].
    apply H1; [fsetdec| |].
    + apply ktrans_cons; [fsetdec|]. simpl.
      destruct (ftv_exp_open_typ_rec e (typ_var_f X) 0). pose proof (ftv_open_upper A (typ_var_f X)).
      unfold open_exp_wrt_typ. eapply ktrans_sub; [|eassumption]. simpl in *. fsetdec.
    + apply vtrans_cons_tkind; simpl; auto.
  - constructor; [eapply a_wf_typ_mono; eauto | apply IHa_wf_exp; auto]; kt.
  - constructor; [eapply a_wf_typ_mono; eauto | apply IHa_wf_exp; auto]; kt.
Qed.

Lemma a_wf_exp_weaken : forall E F e, a_wf_exp E e -> a_wf_exp (F ++ E) e.
Proof. intros. eapply a_wf_exp_mono; eauto using ktrans_app, vtrans_app. Qed.

Lemma a_wf_exp_subst : forall E e, a_wf_exp E e -> forall E' A X, a_wf_typ E' A ->
  ktrans (remove X (ftv_exp e)) E E' -> vtrans E E' -> a_wf_exp E' (subst_typ_in_exp A X e).
Proof.
  induction 1; intros; simpl in *.
  - constructor.
  - destruct (H2 _ _ H) as [A' ?]. eauto using a_wf_exp.
  - apply a_wf_exp__abs with (L := L `union` dom Σ `union` dom E') (T := typ_unit); [constructor|].
    intros x Hx. rewrite <- subst_exp_open_var. apply H1; [fsetdec| | |].
    + apply a_wf_typ_weaken with (F := x ~ abind_var_typ typ_unit); auto.
    + apply ktrans_cons_var. kt.
    + apply vtrans_cons_var; auto.
  - constructor; [apply IHa_wf_exp1 | apply IHa_wf_exp2]; auto; kt.
  - apply a_wf_exp__tabs with (L := L `union` dom Σ `union` dom E' `union` singleton X); intros Y HY.
    + rewrite <- subst_open_var; [| eapply a_wf_typ_lc; eauto | fsetdec].
      apply s_in_subst; [apply H; fsetdec | fsetdec | eapply a_wf_typ_lc; eauto].
    + rewrite <- subst_open_var; [| eapply a_wf_typ_lc; eauto | fsetdec].
      rewrite <- subst_exp_open_tvar; [| eapply a_wf_typ_lc; eauto | fsetdec].
      apply H1; [fsetdec | apply a_wf_typ_weaken with (F := Y ~ abind_tvar_empty); auto | |].
      * apply ktrans_cons; [fsetdec|]. simpl.
        destruct (ftv_exp_open_typ_rec e (typ_var_f Y) 0). pose proof (ftv_open_upper A (typ_var_f Y)).
        unfold open_exp_wrt_typ. eapply ktrans_sub; [|eassumption]. simpl in *. fsetdec.
      * apply vtrans_cons_tkind; simpl; auto.
  - constructor; [eapply a_wf_typ_subst; eauto | apply IHa_wf_exp; auto]; kt.
  - constructor; [eapply a_wf_typ_subst; eauto | apply IHa_wf_exp; auto]; kt.
Qed.

Ltac wfsplit :=
  simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split.

Lemma wf_cont_mono : forall E E', vtrans E E' ->
  (forall cs, wf_conts E cs -> ktrans (ftv_conts cs) E E' -> wf_conts E' cs) /\
  (forall cd, wf_contd E cd -> ktrans (ftv_contd cd) E E' -> wf_contd E' cd).
Proof.
  intros E E' HV. apply conts_contd_ind; intros; wfsplit;
    first [ eapply a_wf_typ_mono; [eassumption| kt]
          | eapply a_wf_exp_mono; [eassumption| kt | assumption]
          | match goal with IH : _ -> ktrans _ _ _ -> _ |- _ => apply IH; [assumption | kt] end ].
Qed.

Lemma wf_conts_mono : forall E E' cs, wf_conts E cs -> ktrans (ftv_conts cs) E E' -> vtrans E E' -> wf_conts E' cs.
Proof. intros. eapply wf_cont_mono; eauto. Qed.

Lemma wf_contd_mono : forall E E' cd, wf_contd E cd -> ktrans (ftv_contd cd) E E' -> vtrans E E' -> wf_contd E' cd.
Proof. intros. eapply wf_cont_mono; eauto. Qed.

Lemma wf_work_mono : forall E E' w, wf_work E w -> ktrans (ftv_work w) E E' -> vtrans E E' -> wf_work E' w.
Proof.
  intros. destruct w; wfsplit;
    first [ eapply a_wf_typ_mono; [eassumption| kt]
          | eapply a_wf_exp_mono; [eassumption| kt | assumption]
          | eapply wf_conts_mono; [eassumption| kt | assumption]
          | eapply wf_contd_mono; [eassumption| kt | assumption] ].
Qed.

Lemma wf_work_weaken : forall E F w, wf_work E w -> wf_work (F ++ E) w.
Proof. intros. eapply wf_work_mono; eauto using ktrans_app, vtrans_app. Qed.

Lemma wf_conts_weaken : forall E F cs, wf_conts E cs -> wf_conts (F ++ E) cs.
Proof. intros. eapply wf_conts_mono; eauto using ktrans_app, vtrans_app. Qed.

Lemma wf_contd_weaken : forall E F cd, wf_contd E cd -> wf_contd (F ++ E) cd.
Proof. intros. eapply wf_contd_mono; eauto using ktrans_app, vtrans_app. Qed.

Lemma wf_cont_subst : forall E E' A X, vtrans E E' -> a_wf_typ E' A ->
  (forall cs, wf_conts E cs -> ktrans (remove X (ftv_conts cs)) E E' -> wf_conts E' (subst_typ_in_conts A X cs)) /\
  (forall cd, wf_contd E cd -> ktrans (remove X (ftv_contd cd)) E E' -> wf_contd E' (subst_typ_in_contd A X cd)).
Proof.
  intros E E' A X HV HA. apply conts_contd_ind; intros; wfsplit;
    first [ eapply a_wf_typ_subst; [eassumption| eassumption | kt]
          | eapply a_wf_exp_subst; [eassumption| eassumption | kt | assumption]
          | match goal with IH : _ -> ktrans _ _ _ -> _ |- _ => apply IH; [assumption | kt] end ].
Qed.

Lemma wf_work_subst : forall E E' w A X, wf_work E w -> a_wf_typ E' A ->
  ktrans (remove X (ftv_work w)) E E' -> vtrans E E' -> wf_work E' (subst_typ_in_work A X w).
Proof.
  intros. destruct w; wfsplit;
    first [ eapply a_wf_typ_subst; [eassumption| eassumption | kt]
          | eapply a_wf_exp_subst; [eassumption| eassumption | kt | assumption]
          | eapply wf_cont_subst; [eassumption| eassumption | eassumption | kt] ].
Qed.

Lemma wf_conts_ftv : forall E,
  (forall cs, wf_conts E cs -> ftv_conts cs [<=] dom E) /\
  (forall cd, wf_contd E cd -> ftv_contd cd [<=] dom E).
Proof.
  intros E. apply conts_contd_ind; intros; wfsplit;
  repeat match goal with H : a_wf_typ _ _ |- _ => apply a_wf_typ_ftv in H
                    | H : a_wf_exp _ _ |- _ => apply a_wf_exp_ftv in H end;
  repeat match goal with IH : ?P -> _, H : ?P |- _ => specialize (IH H) end;
  fsetdec.
Qed.

Lemma wf_work_ftv : forall E w, wf_work E w -> ftv_work w [<=] dom E.
Proof.
  intros. pose proof (wf_conts_ftv E) as [Hs Hd]. destruct w; wfsplit;
  repeat match goal with H : a_wf_typ _ _ |- _ => apply a_wf_typ_ftv in H
                    | H : a_wf_exp _ _ |- _ => apply a_wf_exp_ftv in H
                    | H : wf_conts _ _ |- _ => apply Hs in H
                    | H : wf_contd _ _ |- _ => apply Hd in H end;
  fsetdec.
Qed.

Lemma a_mono_typ_mono : forall E A, a_mono_typ E A -> forall E', ktrans (ftvar_in_typ A) E E' -> a_mono_typ E' A.
Proof.
  induction 1; intros; simpl in *.
  - constructor.
  - apply a_mono_typ__tvar. apply H0; simpl; auto; fsetdec.
  - apply a_mono_typ__etvar. apply H0; simpl; auto; fsetdec.
  - constructor; [apply IHa_mono_typ1 | apply IHa_mono_typ2]; kt.
Qed.

Lemma a_mono_typ_ftv : forall E A, a_mono_typ E A -> ftvar_in_typ A [<=] dom E.
Proof. intros. apply a_wf_typ_ftv. apply a_mono_typ_wf; auto. Qed.


(* ===================== Section D: declarative basics and worklist lemmas ===================== *)

Ltac bdes := repeat match goal with
  | H : binds _ _ (_ ++ _) |- _ => apply binds_app_1 in H; destruct H
  | H : binds _ _ (one (_,_)) |- _ => apply binds_one_iff in H; destruct H as [? ?]
  | H : binds _ _ ((_,_)::_) |- _ => apply binds_cons_1 in H; destruct H as [[? ?]|H]
  end.

Lemma d_wf_typ_mono : forall P A, d_wf_typ P A -> forall P',
  (forall X, binds X dbind_tvar_empty P -> binds X dbind_tvar_empty P') ->
  (forall X, binds X dbind_stvar_empty P -> binds X dbind_stvar_empty P') -> d_wf_typ P' A.
Proof.
  induction 1; intros; eauto using d_wf_typ.
  apply d_wf_typ__all with (L := L); intros; auto.
  apply H1; auto; intros; simpl in *; bdes; subst; auto.
Qed.

Lemma d_wf_typ_weaken : forall P F A, d_wf_typ P A -> d_wf_typ (F ++ P) A.
Proof. intros. eapply d_wf_typ_mono; eauto. Qed.

Lemma d_mono_typ_mono : forall P A, d_mono_typ P A -> forall P',
  (forall X, binds X dbind_tvar_empty P -> binds X dbind_tvar_empty P') -> d_mono_typ P' A.
Proof. induction 1; intros; eauto using d_mono_typ. Qed.

Lemma d_mono_typ_weaken : forall P F A, d_mono_typ P A -> d_mono_typ (F ++ P) A.
Proof. intros. eapply d_mono_typ_mono; eauto. Qed.

Lemma d_mono_typ_wf : forall P A, d_mono_typ P A -> d_wf_typ P A.
Proof. induction 1; eauto using d_wf_typ. Qed.

Lemma d_mono_typ_lc : forall P A, d_mono_typ P A -> lc_typ A.
Proof. induction 1; constructor; auto. Qed.

Lemma d_wf_typ_lc : forall P A, d_wf_typ P A -> lc_typ A.
Proof.
  induction 1; try solve [constructor; auto].
  destruct (atom_fresh L) as [Y ?]. apply lc_all_open_var with (X := Y); auto.
Qed.

Lemma d_mono_typ_ftv : forall P A, d_mono_typ P A -> ftvar_in_typ A [<=] dom P.
Proof. induction 1; simpl; try fsetdec. apply binds_In in H. fsetdec. Qed.

Lemma d_wf_typ_ftv : forall P A, d_wf_typ P A -> ftvar_in_typ A [<=] dom P.
Proof.
  induction 1; simpl; try fsetdec; try (apply binds_In in H; fsetdec).
  destruct (atom_fresh (L `union` ftvar_in_typ A)) as [Y ?].
  specialize (H1 Y ltac:(fsetdec)). simpl in H1.
  pose proof (ftv_open_lower A (typ_var_f Y)). fsetdec.
Qed.

Lemma d_mono_typ_strengthen : forall F P T, d_mono_typ (F ++ P) T -> ftvar_in_typ T [<=] dom P ->
  uniq (F ++ P) -> d_mono_typ P T.
Proof.
  intros F P T H. remember (F ++ P) as Q. induction H; intros; subst; simpl in *.
  - constructor.
  - constructor. bdes; auto. exfalso. apply uniq_app_3 in H1.
    apply binds_In in H. assert (X `in` dom P) by fsetdec. solve_uniq.
  - constructor; [apply IHd_mono_typ1 | apply IHd_mono_typ2]; auto; fsetdec.
Qed.

Lemma d_mono_typ_wneq : forall P T, d_mono_typ P T -> d_wneq_all P T.
Proof. induction 1; constructor; eauto using d_mono_typ_lc. Qed.

Lemma d_sub_mono_refl : forall P T, d_wf_env P -> d_mono_typ P T -> d_sub P T T.
Proof.
  induction 2.
  - apply d_sub__unit; auto.
  - apply d_sub__tvar; auto. apply d_wf_typ__tvar; auto.
  - apply d_sub__arrow; auto.
Qed.

Lemma d_mono_sub_eq : forall P A B, d_sub P A B -> d_mono_typ P A -> d_mono_typ P B -> A = B.
Proof.
  induction 1; intros HA HB; inversion HA; inversion HB; subst; auto.
  f_equal; [symmetry; apply IHd_sub1 | apply IHd_sub2]; auto.
Qed.

(* ---------------- worklist basics ---------------- *)

Fixpoint awl_len (G:aworklist) : nat :=
  match G with
  | aworklist_empty => 0
  | aworklist_cons_var G' _ _ => S (awl_len G')
  | aworklist_cons_work G' _ => S (awl_len G')
  end.

Lemma awf_uniq : forall G, awf G -> uniq (awl_to_aenv G).
Proof. induction G; simpl; intros; intuition. Qed.

Lemma awf_binds_var : forall G x A, awf G -> binds x (abind_var_typ A) (awl_to_aenv G) ->
  a_wf_typ (awl_to_aenv G) A.
Proof.
  induction G; simpl; intros.
  - inversion H0.
  - destruct H as [? [? ?]]. bdes; subst.
    + simpl in H2. apply a_wf_typ_weaken with (F := X ~ abind_var_typ A). intuition.
    + apply a_wf_typ_weaken with (F := X ~ ab). eapply IHG; eauto.
  - destruct H as [? [? ?]]. eapply IHG; eauto.
Qed.

Lemma awf_app_r : forall G1 G2, awf (awl_app G1 G2) -> awf G2.
Proof. induction G1; simpl; intros; intuition. Qed.

Lemma valid_app_r : forall s G1 G2, valid s (awl_app G1 G2) -> valid s G2.
Proof. induction G1; simpl; intros; intuition. Qed.

Lemma binds_decomp : forall G X b, binds X b (awl_to_aenv G) ->
  exists G1 G2, G = awl_app G1 (aworklist_cons_var G2 X b).
Proof.
  induction G; simpl; intros.
  - inversion H.
  - bdes; subst.
    + exists aworklist_empty, G. auto.
    + destruct (IHG _ _ H) as [G1 [G2 ?]]. subst. exists (aworklist_cons_var G1 X ab), G2. auto.
  - destruct (IHG _ _ H) as [G1 [G2 ?]]. subst. exists (aworklist_cons_work G1 w), G2. auto.
Qed.

Lemma inst_agree : forall G s1 s2, awf G -> agree (dom (awl_to_aenv G)) s1 s2 -> inst s1 G = inst s2 G.
Proof.
  induction G; simpl; intros; auto.
  - destruct H as [? [? ?]]. assert (inst s1 G = inst s2 G) by (apply IHG; auto; eapply agree_sub; eauto; fsetdec).
    destruct ab; simpl; try rewrite H3; auto.
    f_equal. f_equal. apply isub_agree.
    match goal with H : wf_bind _ (abind_var_typ _) |- _ => destruct H as [_ HA] end.
    apply a_wf_typ_ftv in HA. eapply agree_sub; [|eauto]. fsetdec.
  - destruct H as [? [? ?]]. f_equal; auto.
    apply isub_work_agree. apply wf_work_ftv in H1. eapply agree_sub; eauto.
Qed.

Lemma valid_agree : forall G s1 s2, awf G -> agree (dom (awl_to_aenv G)) s1 s2 -> valid s1 G -> valid s2 G.
Proof.
  induction G; simpl; intros; auto.
  - destruct H as [? [? ?]]. assert (agree (dom (awl_to_aenv G)) s1 s2) by (eapply agree_sub; eauto; fsetdec).
    destruct H1 as [Hv Hb]. split; [eapply IHG; eauto|].
    assert (lk X s1 = lk X s2) by (apply H0; fsetdec).
    destruct ab; try congruence; auto.
    destruct Hb as [T [? ?]]. exists T. split; [congruence|]. erewrite <- inst_agree; eauto.
  - intuition eauto.
Qed.

Lemma dwl_tvar : forall G s X, binds X dbind_tvar_empty (dwl_env (inst s G)) <-> binds X abind_tvar_empty (awl_to_aenv G).
Proof.
  induction G; simpl; intros; split; intros; auto.
  - destruct ab; simpl in *; bdes; subst; try discriminate; try solve [simpl; auto];
      apply binds_cons; apply (proj1 (IHG s _)); eauto.
  - bdes; subst; [simpl; auto|].
    destruct ab; simpl; try apply binds_cons; apply (proj2 (IHG s _)); auto.
  - apply (proj1 (IHG s _)); eauto.
  - apply (proj2 (IHG s _)); eauto.
Qed.

Lemma dwl_stvar : forall G s X, binds X dbind_stvar_empty (dwl_env (inst s G)) <-> binds X abind_stvar_empty (awl_to_aenv G).
Proof.
  induction G; simpl; intros; split; intros; auto.
  - destruct ab; simpl in *; bdes; subst; try discriminate; try solve [simpl; auto];
      apply binds_cons; apply (proj1 (IHG s _)); eauto.
  - bdes; subst; [simpl; auto|].
    destruct ab; simpl; try apply binds_cons; apply (proj2 (IHG s _)); auto.
  - apply (proj1 (IHG s _)); eauto.
  - apply (proj2 (IHG s _)); eauto.
Qed.

Lemma dwl_var : forall G s x A, binds x (dbind_typ A) (dwl_env (inst s G)) ->
  exists A0, binds x (abind_var_typ A0) (awl_to_aenv G) /\ A = isub s A0.
Proof.
  induction G; simpl; intros.
  - inversion H.
  - destruct ab; simpl in *; bdes; subst; try discriminate;
      try (destruct (IHG _ _ _ H) as [B0 [? ?]]; exists B0; split; auto; apply binds_cons; auto; fail).
    match goal with H : dbind_typ _ = dbind_typ _ |- _ => inversion H; subst end.
    eexists; split; [simpl; left; reflexivity | auto].
  - eauto.
Qed.

Lemma dwl_var2 : forall G s x A0, binds x (abind_var_typ A0) (awl_to_aenv G) ->
  binds x (dbind_typ (isub s A0)) (dwl_env (inst s G)).
Proof.
  induction G; simpl; intros.
  - inversion H.
  - bdes; subst.
    + simpl; auto.
    + destruct ab; simpl; try apply binds_cons; auto.
  - auto.
Qed.

Lemma dwl_dom : forall G s, dom (dwl_env (inst s G)) [<=] dom (awl_to_aenv G).
Proof.
  induction G; simpl; intros; try fsetdec.
  - destruct ab; simpl; specialize (IHG s); fsetdec.
  - auto.
Qed.

Lemma dwl_uniq : forall G s, uniq (awl_to_aenv G) -> uniq (dwl_env (inst s G)).
Proof.
  induction G; simpl; intros; auto.
  apply uniq_cons_iff in H. destruct H.
  destruct ab; simpl; auto; constructor; auto; pose proof (dwl_dom G s); fsetdec.
Qed.

Lemma dwl_inst_app : forall s G1 G2, dwl_env (inst s (awl_app G1 G2)) = dwl_env (inst s G1) ++ dwl_env (inst s G2).
Proof. intros. rewrite inst_app. apply dwl_env_app. Qed.

Lemma valid_etvar : forall G s X, valid s G -> binds X abind_etvar_empty (awl_to_aenv G) ->
  exists T, lk X s = Some T /\ d_mono_typ (dwl_env (inst s G)) T.
Proof.
  induction G; simpl; intros.
  - inversion H0.
  - destruct H as [Hv Hb]. bdes; subst.
    + simpl in Hb. destruct Hb as [T [? ?]]. exists T; auto.
    + destruct (IHG _ _ Hv H0) as [T [? ?]]. exists T. split; auto.
      destruct ab; simpl; auto; apply d_mono_typ_weaken with (F := _ ~ _); auto.
  - eauto.
Qed.

Lemma valid_tvar : forall G s X, valid s G -> binds X abind_tvar_empty (awl_to_aenv G) -> lk X s = None.
Proof.
  induction G; simpl; intros.
  - inversion H0.
  - destruct H as [Hv Hb]. bdes; subst; eauto.
  - eauto.
Qed.

Lemma valid_stvar : forall G s X, valid s G -> binds X abind_stvar_empty (awl_to_aenv G) -> lk X s = None.
Proof.
  induction G; simpl; intros.
  - inversion H0.
  - destruct H as [Hv Hb]. bdes; subst; eauto.
  - eauto.
Qed.

Lemma valid_replace : forall G1 G2 G2' s, valid s (awl_app G1 G2) -> valid s G2' ->
  inst s G2 = inst s G2' -> valid s (awl_app G1 G2').
Proof.
  induction G1; simpl; intros; auto.
  - destruct H. split; eauto. destruct ab; auto.
    destruct H2 as [T [? ?]]. exists T. split; auto.
    rewrite inst_app in *. rewrite <- H1. auto.
  - eauto.
Qed.

Fixpoint all_etvars (G:aworklist) : Prop :=
  match G with
  | aworklist_empty => True
  | aworklist_cons_var G' _ abind_etvar_empty => all_etvars G'
  | _ => False
  end.

Lemma inst_inv_work : forall s G O w, inst s G = aworklist_cons_work O w ->
  exists E G' w', G = awl_app E (aworklist_cons_work G' w') /\ all_etvars E /\ inst s G' = O /\ isub_work s w' = w.
Proof.
  induction G; simpl; intros; try discriminate.
  - destruct ab; try discriminate.
    destruct (IHG _ _ H) as [E [G' [w' [? [? [? ?]]]]]]. subst.
    exists (aworklist_cons_var E X abind_etvar_empty), G', w'. simpl. auto.
  - inversion H; subst. exists aworklist_empty, G, w. simpl. auto.
Qed.

Lemma inst_inv_var : forall s G O X b, inst s G = aworklist_cons_var O X b ->
  exists E G' b', G = awl_app E (aworklist_cons_var G' X b') /\ all_etvars E /\ inst s G' = O /\
    isub_bind s b' = b /\ b' <> abind_etvar_empty.
Proof.
  induction G; simpl; intros; try discriminate.
  destruct ab.
  - inversion H; subst. exists aworklist_empty, G, abind_tvar_empty. simpl. repeat split; auto; discriminate.
  - inversion H; subst. exists aworklist_empty, G, abind_stvar_empty. simpl. repeat split; auto; discriminate.
  - destruct (IHG _ _ _ H) as [E [G' [b' [? [? [? [? ?]]]]]]]. subst.
    exists (aworklist_cons_var E X abind_etvar_empty), G', b'. simpl. auto.
  - inversion H; subst. exists aworklist_empty, G, (abind_var_typ A). simpl. repeat split; auto; discriminate.
Qed.

Lemma inst_inv_empty : forall s G, inst s G = aworklist_empty -> all_etvars G.
Proof.
  induction G; simpl; intros; auto; try discriminate.
  destruct ab; try discriminate. auto.
Qed.

Lemma all_etvars_red : forall E G, all_etvars E -> a_wl_red G -> a_wl_red (awl_app E G).
Proof.
  induction E; simpl; intros; auto; try contradiction.
  destruct ab; try contradiction. constructor. auto.
Qed.


(* ===================== Section E: transfer and aworklist_subst ===================== *)

Lemma tdeg_isub : forall A s n, tdeg n A -> (forall X T, lk X s = Some T -> tdeg 0 T) -> tdeg n (isub s A).
Proof.
  induction A; intros; simpl in *; intuition eauto.
  destruct (lk X s) eqn:E; simpl; auto. eapply tdeg_mono; [|eauto]. lia.
Qed.

Lemma lc_isub : forall s A, rlc s -> lc_typ A -> lc_typ (isub s A).
Proof.
  intros. apply tdeg_lc. apply tdeg_isub; auto using lc_tdeg.
  intros. apply lc_tdeg. eauto.
Qed.

Lemma isub_open_var : forall s A X, rlc s -> lk X s = None ->
  isub s (open_typ_wrt_typ A (typ_var_f X)) = open_typ_wrt_typ (isub s A) (typ_var_f X).
Proof. intros. rewrite isub_open; auto. simpl. rewrite H0. auto. Qed.

Lemma isub_exp_open_tvar : forall s e X, rlc s -> lk X s = None ->
  isub_exp s (open_exp_wrt_typ e (typ_var_f X)) = open_exp_wrt_typ (isub_exp s e) (typ_var_f X).
Proof. intros. rewrite isub_exp_open_typ; auto. simpl. rewrite H0. auto. Qed.

Lemma s_in_isub : forall X C s, s_in X C -> lk X s = None -> rlc s -> s_in X (isub s C).
Proof.
  induction 1; intros; simpl.
  - rewrite H. constructor.
  - apply s_in__arrow1; auto using lc_isub.
  - apply s_in__arrow2; auto using lc_isub.
  - apply s_in__all with (L := L `union` dom s). intros.
    rewrite <- isub_open_var; auto using lk_dom.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma a2d_wf_typ_gen : forall E A, a_wf_typ E A -> forall P s, rlc s ->
  (forall X, binds X abind_etvar_empty E -> exists T, lk X s = Some T /\ d_wf_typ P T) ->
  (forall X, binds X abind_tvar_empty E -> lk X s = None /\ binds X dbind_tvar_empty P) ->
  (forall X, binds X abind_stvar_empty E -> lk X s = None /\ binds X dbind_stvar_empty P) ->
  d_wf_typ P (isub s A).
Proof.
  induction 1; intros P s Hs He Ht Hst; simpl; try solve [constructor; eauto].
  - destruct (Ht _ H) as [-> ?]. constructor; auto.
  - destruct (Hst _ H) as [-> ?]. apply d_wf_typ__stvar; auto.
  - destruct (He _ H) as [T [-> ?]]. auto.
  - apply d_wf_typ__all with (L := L `union` dom s `union` dom Σ); intros Y HY.
    + rewrite <- isub_open_var; auto using lk_dom. apply s_in_isub; auto using lk_dom.
    + rewrite <- isub_open_var; auto using lk_dom. apply H1; auto; intros Z HZ; simpl in *; bdes; subst; try discriminate.
      * destruct (He _ HZ) as [T [? ?]]. exists T. split; auto. apply d_wf_typ_weaken with (F := Y ~ dbind_tvar_empty); auto.
      * split; [apply lk_dom; fsetdec | simpl; auto].
      * destruct (Ht _ HZ). split; auto.
      * destruct (Hst _ HZ). split; auto.
Qed.

Lemma a2d_wf_typ : forall G s A, valid s G -> rlc s -> a_wf_typ (awl_to_aenv G) A ->
  d_wf_typ (dwl_env (inst s G)) (isub s A).
Proof.
  intros. eapply a2d_wf_typ_gen; eauto; intros.
  - destruct (valid_etvar _ _ _ H H2) as [T [? ?]]. eauto using d_mono_typ_wf.
  - split; [eapply valid_tvar; eauto | apply dwl_tvar; auto].
  - split; [eapply valid_stvar; eauto | apply dwl_stvar; auto].
Qed.

Lemma a2d_mono_typ : forall G s A, valid s G -> a_mono_typ (awl_to_aenv G) A ->
  d_mono_typ (dwl_env (inst s G)) (isub s A).
Proof.
  intros G s A H H0. remember (awl_to_aenv G) as E. induction H0; subst; simpl.
  - constructor.
  - rewrite (valid_tvar _ _ _ H H0). constructor. apply dwl_tvar; auto.
  - destruct (valid_etvar _ _ _ H H0) as [T [-> ?]]. auto.
  - constructor; auto.
Qed.

Lemma a2d_wneq_all : forall G s A, valid s G -> rlc s -> a_wneq_all (awl_to_aenv G) A ->
  d_wneq_all (dwl_env (inst s G)) (isub s A).
Proof.
  intros G s A H Hs H1. remember (awl_to_aenv G) as E. induction H1; subst; simpl; try solve [constructor; auto using lc_isub].
  - rewrite (valid_tvar _ _ _ H H0). constructor. apply dwl_tvar; auto.
  - destruct (valid_etvar _ _ _ H H0) as [T [-> ?]]. apply d_mono_typ_wneq; auto.
Qed.

Lemma isub_var_cases : forall G s X, valid s G -> a_wf_typ (awl_to_aenv G) (typ_var_f X) ->
  (exists T, lk X s = Some T /\ binds X abind_etvar_empty (awl_to_aenv G) /\ d_mono_typ (dwl_env (inst s G)) T) \/
  lk X s = None.
Proof.
  intros. inversion H0; subst.
  - right. eapply valid_tvar; eauto.
  - right. eapply valid_stvar; eauto.
  - left. destruct (valid_etvar _ _ _ H H3) as [T [? ?]]. eauto.
Qed.

Lemma d2a_mono_typ : forall G s A, valid s G -> a_wf_typ (awl_to_aenv G) A ->
  d_mono_typ (dwl_env (inst s G)) (isub s A) -> a_mono_typ (awl_to_aenv G) A.
Proof.
  induction A; intros; simpl in *; try solve [inversion H1].
  - constructor.
  - inversion H0; subst.
    + apply a_mono_typ__tvar; auto.
    + rewrite (valid_stvar _ _ _ H H4) in H1. inversion H1; subst.
      apply a_mono_typ__tvar. apply dwl_tvar in H5. auto.
    + apply a_mono_typ__etvar; auto.
  - inversion H0; inversion H1; subst. constructor; auto.
Qed.

Lemma d2a_wneq_all : forall G s A, valid s G -> a_wf_typ (awl_to_aenv G) A ->
  d_wneq_all (dwl_env (inst s G)) (isub s A) -> a_wneq_all (awl_to_aenv G) A.
Proof.
  induction A; intros; simpl in *; try solve [inversion H1]; try solve [constructor].
  - inversion H0; subst.
    + apply a_wneq_all__tvar; auto.
    + rewrite (valid_stvar _ _ _ H H4) in H1. inversion H1; subst.
      apply a_wneq_all__tvar. apply dwl_tvar in H5. auto.
    + apply a_wneq_all__etvar; auto.
  - inversion H0; subst. constructor; eauto using a_wf_typ_lc.
  - inversion H0; inversion H1; subst.
    + apply a_wneq_all__union1; eauto using a_wf_typ_lc.
    + apply a_wneq_all__union2; eauto using a_wf_typ_lc.
  - inversion H0; inversion H1; subst. apply a_wneq_all__intersection2; eauto.
Qed.

Lemma a2d_wf_env : forall G s, awf G -> valid s G -> rlc s ->
  d_wf_env (dwl_env (inst s G)) /\ (no_stvar (awl_to_aenv G) -> d_wf_tenv (dwl_env (inst s G))).
Proof.
  induction G; simpl; intros s Hw Hv Hs.
  - split; intros; repeat constructor.
  - destruct Hw as [Hw [Hx Hb]]. destruct Hv as [Hv Hvb]. destruct (IHG s Hw Hv Hs) as [He Ht].
    assert (Hd : X `notin` dom (dwl_env (inst s G))) by (pose proof (dwl_dom G s); fsetdec).
    destruct ab; simpl in *.
    + assert (d_wf_tenv (dwl_env (inst s G))) by auto.
      split; intros; [apply d_wf_env__empty|]; apply d_wf_tenv__tvar; auto.
    + split.
      * apply d_wf_env__stvar; auto.
      * intros Hn. exfalso. apply (Hn X). simpl; auto.
    + split; auto. intros Hn. apply Ht. intros Y HY. apply (Hn Y). simpl; auto.
    + destruct Hb as [Hns Hwa]. assert (d_wf_tenv (dwl_env (inst s G))) by auto.
      assert (d_wf_typ (dwl_env (inst s G)) (isub s A)) by (apply a2d_wf_typ; auto).
      split; intros; [apply d_wf_env__empty|]; apply d_wf_tenv__typ; auto.
  - destruct Hw as [? [? ?]]. auto.
Qed.

(* ---------------- aworklist_subst ---------------- *)

Lemma inst_subst_wl : forall s G B X, isub s (typ_var_f X) = isub s B ->
  inst s (subst_typ_in_aworklist B X G) = inst s G.
Proof.
  induction G; simpl; intros; auto.
  - destruct ab; simpl; rewrite IHG; auto. rewrite isub_subst; auto.
  - rewrite IHG; auto. rewrite isub_work_subst; auto.
Qed.

Lemma asubst_inst : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> forall s,
  isub s (typ_var_f X) = isub s A ->
  inst s (awl_app (subst_typ_in_aworklist A X G2) G1) = inst s G.
Proof.
  induction 1; intros; simpl; auto.
  - rewrite IHaworklist_subst; auto. rewrite isub_subst; auto.
  - rewrite IHaworklist_subst; auto.
  - rewrite IHaworklist_subst; auto.
  - rewrite IHaworklist_subst; auto. rewrite isub_work_subst; auto.
  - rewrite IHaworklist_subst; auto. rewrite !inst_app. simpl. auto.
Qed.

Lemma aenv_subst_tk : forall G A X Y b, tkind b ->
  (binds Y b (awl_to_aenv (subst_typ_in_aworklist A X G)) <-> binds Y b (awl_to_aenv G)).
Proof.
  induction G; simpl; intros; try tauto.
  rewrite !binds_cons_iff. rewrite IHG; auto.
  destruct ab; simpl in *; intuition; subst; try discriminate; try contradiction; auto.
  apply IHG; auto.
Qed.

Lemma aenv_subst_var : forall G A X x B, binds x (abind_var_typ B) (awl_to_aenv G) ->
  binds x (abind_var_typ (subst_typ_in_typ A X B)) (awl_to_aenv (subst_typ_in_aworklist A X G)).
Proof.
  induction G; simpl; intros; auto. bdes; subst; simpl; auto.
Qed.

Lemma aenv_subst_dom : forall G A X, dom (awl_to_aenv (subst_typ_in_aworklist A X G)) [=] dom (awl_to_aenv G).
Proof. induction G; simpl; intros; try fsetdec. rewrite IHG. fsetdec. auto. Qed.

Ltac brw := simpl in *; repeat (rewrite aenv_app in * ); simpl in *;
  repeat (rewrite binds_app_iff in * || rewrite binds_cons_iff in * ); simpl in *.

Lemma asubst_dom_X : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> X `in` dom (awl_to_aenv G).
Proof. induction 1; simpl; try rewrite aenv_app in *; simpl in *; try rewrite dom_app in *; simpl in *; fsetdec. Qed.

Lemma asubst_binds : forall G X A G1 G2, aworklist_subst G X A G1 G2 ->
  (forall Y b, tkind b -> binds Y b (awl_to_aenv G) -> Y <> X ->
     binds Y b (awl_to_aenv (awl_app (subst_typ_in_aworklist A X G2) G1))) /\
  (forall Y b, tkind b -> binds Y b (awl_to_aenv (awl_app (subst_typ_in_aworklist A X G2) G1)) ->
     binds Y b (awl_to_aenv G)) /\
  (forall x B, binds x (abind_var_typ B) (awl_to_aenv G) ->
     exists B', binds x (abind_var_typ B') (awl_to_aenv (awl_app (subst_typ_in_aworklist A X G2) G1))) /\
  (dom (awl_to_aenv (awl_app (subst_typ_in_aworklist A X G2) G1)) [<=] dom (awl_to_aenv G)).
Proof.
  induction 1; simpl in *.
  - repeat split; intros; bdes; subst; try congruence; eauto; fsetdec.
  - destruct IHaworklist_subst as [Ha [Hb [Hc Hd]]].
    repeat split; intros; bdes; subst; try (simpl in *; contradiction); try discriminate;
      try solve [apply binds_cons_2; auto]; try solve [eexists; apply binds_cons_2; reflexivity];
      try solve [apply binds_cons; eauto];
      try solve [match goal with H : binds ?x (abind_var_typ ?B) _ |- exists _, _ => destruct (Hc _ _ H) as [B' ?]; exists B'; apply binds_cons; auto end];
      try fsetdec.
  - destruct IHaworklist_subst as [Ha [Hb [Hc Hd]]].
    repeat split; intros; bdes; subst; try (simpl in *; contradiction); try discriminate;
      try solve [apply binds_cons_2; auto]; try solve [eexists; apply binds_cons_2; reflexivity];
      try solve [apply binds_cons; eauto];
      try solve [match goal with H : binds ?x (abind_var_typ ?B) _ |- exists _, _ => destruct (Hc _ _ H) as [B' ?]; exists B'; apply binds_cons; auto end];
      try fsetdec.
  - destruct IHaworklist_subst as [Ha [Hb [Hc Hd]]].
    repeat split; intros; bdes; subst; try (simpl in *; contradiction); try discriminate;
      try solve [apply binds_cons_2; auto]; try solve [eexists; apply binds_cons_2; reflexivity];
      try solve [apply binds_cons; eauto];
      try solve [match goal with H : binds ?x (abind_var_typ ?B) _ |- exists _, _ => destruct (Hc _ _ H) as [B' ?]; exists B'; apply binds_cons; auto end];
      try fsetdec.
  - auto.
  - destruct IHaworklist_subst as [Ha [Hb [Hc Hd]]].
    repeat split; intros; bdes; subst; try (simpl in *; contradiction); try discriminate;
      try solve [apply binds_cons_2; auto]; try solve [eexists; apply binds_cons_2; reflexivity];
      try solve [apply binds_cons; eauto];
      try solve [match goal with H : binds ?x (abind_var_typ ?B) _ |- exists _, _ => destruct (Hc _ _ H) as [B' ?]; exists B'; apply binds_cons; auto end];
      try fsetdec.
  - destruct IHaworklist_subst as [Ha [Hb [Hc Hd]]].
    repeat split; intros.
    + apply Ha; auto. brw. intuition.
    + apply Hb in H3; auto. brw. intuition.
    + match goal with H : binds ?x (abind_var_typ ?B) _ |- _ => apply (Hc x B) end. brw. intuition.
    + rewrite Hd. rewrite !aenv_app. simpl. rewrite !dom_app. simpl. fsetdec.
Qed.

Lemma asubst_uniq : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> uniq (awl_to_aenv G) ->
  uniq (awl_to_aenv (awl_app (subst_typ_in_aworklist A X G2) G1)) /\
  X `notin` dom (awl_to_aenv (awl_app (subst_typ_in_aworklist A X G2) G1)).
Proof.
  induction 1; simpl in *; intros Hu.
  - apply uniq_cons_iff in Hu. tauto.
  - apply uniq_cons_iff in Hu as [Hu Hy]. destruct (IHaworklist_subst Hu).
    pose proof (asubst_binds _ _ _ _ _ H) as [_ [_ [_ Hd]]]. pose proof (asubst_dom_X _ _ _ _ _ H).
    split; [apply uniq_cons|]; auto; fsetdec.
  - apply uniq_cons_iff in Hu as [Hu Hy]. destruct (IHaworklist_subst Hu).
    pose proof (asubst_binds _ _ _ _ _ H) as [_ [_ [_ Hd]]].
    split; [apply uniq_cons|]; auto; fsetdec.
  - apply uniq_cons_iff in Hu as [Hu Hy]. destruct (IHaworklist_subst Hu).
    pose proof (asubst_binds _ _ _ _ _ H) as [_ [_ [_ Hd]]].
    split; [apply uniq_cons|]; auto; fsetdec.
  - auto.
  - apply uniq_cons_iff in Hu as [Hu Hy]. destruct (IHaworklist_subst Hu).
    pose proof (asubst_binds _ _ _ _ _ H) as [_ [_ [_ Hd]]].
    split; [apply uniq_cons|]; auto; fsetdec.
  - apply IHaworklist_subst. rewrite aenv_app in *. simpl in *. solve_uniq.
Qed.

Lemma binds_ins2 : forall {T:Type} Z (b:T) F Y (a:T) W (c:T) E,
  binds Z b (F ++ (Y,a) :: E) -> binds Z b (F ++ (Y,a) :: (W,c) :: E).
Proof.
  intros. apply binds_app_1 in H. destruct H; [apply binds_app_2 | apply binds_app_3]; auto.
  apply binds_cons_1 in H. destruct H as [[-> ->]|?]; [apply binds_cons_2|apply binds_cons; apply binds_cons]; auto.
Qed.

Lemma no_stvar_ins2 : forall F Y W E,
  no_stvar (F ++ (Y,abind_etvar_empty) :: E) -> no_stvar (F ++ (Y,abind_etvar_empty) :: (W,abind_etvar_empty) :: E).
Proof.
  unfold no_stvar; intros. intro. apply (H X). brw. intuition; subst; try discriminate.
Qed.

Lemma awf_move : forall G2 G1 X Y, awf (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty)) ->
  Y `notin` dom (awl_to_aenv (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty))) ->
  awf (awl_app G2 (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty)).
Proof.
  induction G2; simpl; intros.
  - destruct H as [? [? ?]]. repeat split; auto; fsetdec.
  - destruct H as [? [? ?]]. repeat split; auto.
    + rewrite aenv_app in *; simpl in *; rewrite dom_app in *; simpl in *; fsetdec.
    + rewrite aenv_app in *; simpl in *.
      assert (Hk : forall S, ktrans S (awl_to_aenv G2 ++ (X0, abind_etvar_empty) :: awl_to_aenv G1)
                                (awl_to_aenv G2 ++ (X0, abind_etvar_empty) :: (Y, abind_etvar_empty) :: awl_to_aenv G1))
        by (unfold ktrans; intros; apply binds_ins2; auto).
      assert (Hv : vtrans (awl_to_aenv G2 ++ (X0, abind_etvar_empty) :: awl_to_aenv G1)
                          (awl_to_aenv G2 ++ (X0, abind_etvar_empty) :: (Y, abind_etvar_empty) :: awl_to_aenv G1))
        by (unfold vtrans; intros; eexists; apply binds_ins2; eauto).
      destruct ab; simpl in *; auto.
      * apply no_stvar_ins2; auto.
      * destruct H2. split; [apply no_stvar_ins2; auto | eapply a_wf_typ_mono; eauto].
  - destruct H as [? [? ?]]. rewrite aenv_app in *; simpl in *.
    assert (Hk : forall S, ktrans S (awl_to_aenv G2 ++ (X, abind_etvar_empty) :: awl_to_aenv G1)
                              (awl_to_aenv G2 ++ (X, abind_etvar_empty) :: (Y, abind_etvar_empty) :: awl_to_aenv G1))
      by (unfold ktrans; intros; apply binds_ins2; auto).
    assert (Hv : vtrans (awl_to_aenv G2 ++ (X, abind_etvar_empty) :: awl_to_aenv G1)
                        (awl_to_aenv G2 ++ (X, abind_etvar_empty) :: (Y, abind_etvar_empty) :: awl_to_aenv G1))
      by (unfold vtrans; intros; eexists; apply binds_ins2; eauto).
    repeat split.
    + apply IHG2; auto. rewrite aenv_app; auto.
    + eapply wf_work_mono; eauto.
    + destruct H2; [left|right]; auto. apply no_stvar_ins2; auto.
Qed.

Lemma is_sub_work_subst : forall w A X, is_sub_work (subst_typ_in_work A X w) <-> is_sub_work w.
Proof. destruct w; simpl; tauto. Qed.

Lemma asubst_awf : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> awf G ->
  a_wf_typ (awl_to_aenv G) A -> X `notin` ftvar_in_typ A ->
  awf (awl_app (subst_typ_in_aworklist A X G2) G1).
Proof.
  induction 1; simpl in *; intros Hw HA HX.
  - tauto.
  - destruct Hw as [Hw [Hy [Hns HB]]].
    pose proof (asubst_binds _ _ _ _ _ H) as [Ha [Hb [Hc Hd]]].
    assert (HA0 : a_wf_typ (awl_to_aenv Γ) A).
    { eapply a_wf_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; try contradiction; auto. }
    assert (HAR : a_wf_typ (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)) A).
    { eapply a_wf_typ_mono; eauto. unfold ktrans; intros. apply Ha; auto. intro; subst; contradiction. }
    repeat split; auto;
      try solve [fsetdec];
      try solve [intros Z HZ; apply Hb in HZ; simpl; auto; eapply Hns; eauto];
      try solve [eapply a_wf_typ_subst; eauto; unfold ktrans; intros; apply Ha; auto; intro; subst; fsetdec].
  - destruct Hw as [Hw [Hy Hns]].
    pose proof (asubst_binds _ _ _ _ _ H) as [Ha [Hb [Hc Hd]]].
    assert (HA0 : a_wf_typ (awl_to_aenv Γ) A).
    { eapply a_wf_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; try contradiction; auto. }
    repeat split; auto;
      try solve [fsetdec];
      try solve [intros Z HZ; apply Hb in HZ; simpl; auto; eapply Hns; eauto].
  - destruct Hw as [Hw [Hy Hns]].
    pose proof (asubst_binds _ _ _ _ _ H) as [Ha [Hb [Hc Hd]]].
    assert (HA0 : a_wf_typ (awl_to_aenv Γ) A).
    { eapply a_wf_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; try contradiction; auto. }
    repeat split; auto; fsetdec.
  - destruct Hw as [Hw [Hww Hs]].
    pose proof (asubst_binds _ _ _ _ _ H) as [Ha [Hb [Hc Hd]]].
    assert (HAR : a_wf_typ (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)) A).
    { eapply a_wf_typ_mono; eauto. unfold ktrans; intros. apply Ha; auto. intro; subst; contradiction. }
    repeat split; auto.
    + eapply wf_work_subst; eauto. unfold ktrans; intros. apply Ha; auto. intro; subst. fsetdec.
    + destruct Hs; [left; apply is_sub_work_subst; auto | right].
      intros Z HZ. apply Hb in HZ; simpl; auto. eapply H0; eauto.
  - destruct Hw as [Hw [Hy Hns]].
    pose proof (asubst_binds _ _ _ _ _ H) as [Ha [Hb [Hc Hd]]].
    assert (HA0 : a_wf_typ (awl_to_aenv Γ) A).
    { eapply a_wf_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; try contradiction; auto. }
    repeat split; auto; fsetdec.
  - destruct Hw as [Hw [Hy _]].
    apply IHaworklist_subst; auto.
    + apply awf_move; auto.
    + eapply a_wf_typ_mono; eauto. unfold ktrans; intros. brw. intuition.
Qed.

Lemma asubst_valid : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> forall s,
  uniq (awl_to_aenv G) -> valid s G -> isub s (typ_var_f X) = isub s A ->
  valid s (awl_app (subst_typ_in_aworklist A X G2) G1).
Proof.
  induction 1; simpl in *; intros s Hu Hv Heq.
  - tauto.
  - destruct Hv. split; auto. apply IHaworklist_subst; eauto using uniq_cons_1.
  - destruct Hv. split; auto. apply IHaworklist_subst; eauto using uniq_cons_1.
  - destruct Hv. split; auto. apply IHaworklist_subst; eauto using uniq_cons_1.
  - apply IHaworklist_subst; auto.
  - destruct Hv as [Hv [T [HT HT']]]. split; [apply IHaworklist_subst; eauto using uniq_cons_1|].
    exists T. split; auto. rewrite (asubst_inst _ _ _ _ _ H); auto.
  - apply IHaworklist_subst; auto.
    + rewrite aenv_app in *. simpl in *. solve_uniq.
    + destruct Hv as [Hv [TY [HTY HTY']]].
      pose proof (valid_app_r _ _ _ Hv) as Hv1. simpl in Hv1. destruct Hv1 as [Hv1 [TX [HTX HTX']]].
      assert (HY1 : d_mono_typ (dwl_env (inst s Γ1)) TY).
      { rewrite dwl_inst_app in HTY'. simpl in HTY'.
        apply d_mono_typ_strengthen with (F := dwl_env (inst s Γ2)); auto.
        - rewrite (ftv_isub_var s A Y TY); auto. rewrite <- Heq. simpl. rewrite HTX.
          apply d_mono_typ_ftv; auto.
        - rewrite <- dwl_env_app. rewrite <- inst_app.
          assert (uniq (awl_to_aenv (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)))) by eauto using uniq_cons_1.
          apply (dwl_uniq _ s) in H2. simpl in H2. rewrite inst_app in *. simpl in *. auto. }
      apply valid_replace with (G2 := aworklist_cons_var Γ1 X abind_etvar_empty); auto.
      simpl. split; [split; auto; exists TY; auto | exists TX; split; auto].
Qed.

Lemma asubst_valid_rev : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> forall s,
  a_mono_typ (awl_to_aenv G) A -> X `notin` ftvar_in_typ A -> lk X s = Some (isub s A) ->
  valid s (awl_app (subst_typ_in_aworklist A X G2) G1) -> valid s G.
Proof.
  induction 1; simpl in *; intros s Hm HX Hl Hv.
  - split; auto. exists (isub s A). split; auto. apply a2d_mono_typ; auto.
    eapply a_mono_typ_mono; eauto. unfold ktrans; intros. bdes; subst; auto. fsetdec.
  - destruct Hv. split; auto. apply IHaworklist_subst; auto.
    eapply a_mono_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; auto; contradiction.
  - destruct Hv. split; auto. apply IHaworklist_subst; auto.
    eapply a_mono_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; auto; contradiction.
  - destruct Hv. split; auto. apply IHaworklist_subst; auto.
    eapply a_mono_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; auto; contradiction.
  - apply IHaworklist_subst; auto.
  - assert (Hm' : a_mono_typ (awl_to_aenv Γ) A).
    { eapply a_mono_typ_mono; eauto. unfold ktrans; intros. bdes; subst; simpl in *; auto; contradiction. }
    destruct Hv as [Hv [T [HT HT']]]. split; [apply IHaworklist_subst; auto|].
    exists T. split; auto. rewrite <- (asubst_inst _ _ _ _ _ H); auto. simpl. rewrite Hl. auto.
  - assert (Hv' : valid s (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty))).
    { apply IHaworklist_subst; auto. eapply a_mono_typ_mono; eauto. unfold ktrans; intros. brw. intuition. }
    pose proof (valid_app_r _ _ _ Hv') as Hv1. simpl in Hv1. destruct Hv1 as [[Hv1 [TY [HTY HTY']]] [TX [HTX HTX']]].
    split.
    + apply valid_replace with (G2 := aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty); auto.
      simpl. split; auto. exists TX; auto.
    + exists TY. split; auto. rewrite dwl_inst_app. simpl. apply d_mono_typ_weaken; auto.
Qed.

Lemma asubst_exists : forall n G2 G1 X A, awl_len G2 <= n ->
  uniq (awl_to_aenv (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty))) ->
  X `notin` ftvar_in_typ A ->
  (forall Y, Y `in` ftvar_in_typ A -> binds Y abind_tvar_empty (awl_to_aenv G2) -> False) ->
  (forall Y, Y `in` ftvar_in_typ A -> binds Y abind_stvar_empty (awl_to_aenv G2) -> False) ->
  exists G1' G2', aworklist_subst (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty)) X A G1' G2'.
Proof.
  induction n; intros G2 G1 X A Hn Hu HX Ht Hs.
  - destruct G2; simpl in Hn; try lia. simpl. eexists _, _. apply a_ws__stop.
  - destruct G2; simpl in *.
    + eexists _, _. apply a_ws__stop.
    + assert (HYX : X0 <> X).
      { intro; subst. rewrite aenv_app in Hu. simpl in Hu. apply uniq_cons_iff in Hu. destruct Hu.
        rewrite dom_app in H0. simpl in H0. fsetdec. }
      assert (Hu' : uniq (awl_to_aenv (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty)))) by eauto using uniq_cons_1.
      destruct ab.
      * assert (X0 `notin` ftvar_in_typ A) by (intro; eapply Ht; eauto; simpl; auto).
        destruct (IHn G2 G1 X A) as [G1' [G2' ?]]; try lia; auto;
          try solve [intros; eapply Ht; eauto; apply binds_cons; auto];
          try solve [intros; eapply Hs; eauto; apply binds_cons; auto].
        exists G1', (aworklist_cons_var G2' X0 abind_tvar_empty). apply a_ws__tvar_stay; auto.
      * assert (X0 `notin` ftvar_in_typ A) by (intro; eapply Hs; eauto; simpl; auto).
        destruct (IHn G2 G1 X A) as [G1' [G2' ?]]; try lia; auto;
          try solve [intros; eapply Ht; eauto; apply binds_cons; auto];
          try solve [intros; eapply Hs; eauto; apply binds_cons; auto].
        exists G1', (aworklist_cons_var G2' X0 abind_stvar_empty). apply a_ws__stvar_stay; auto.
      * destruct (AtomSetImpl.mem X0 (ftvar_in_typ A)) eqn:Hm.
        { apply AtomSetImpl.mem_2 in Hm.
          destruct (IHn G2 (aworklist_cons_var G1 X0 abind_etvar_empty) X A) as [G1' [G2' ?]]; try lia; auto;
            try solve [rewrite aenv_app in *; simpl in *; solve_uniq];
            try solve [intros; eapply Ht; eauto; apply binds_cons; auto];
            try solve [intros; eapply Hs; eauto; apply binds_cons; auto].
          exists G1', G2'. apply a_ws__etvar_move; auto. }
        { assert (X0 `notin` ftvar_in_typ A) by (intro Hc; apply AtomSetImpl.mem_1 in Hc; congruence).
          destruct (IHn G2 G1 X A) as [G1' [G2' ?]]; try lia; auto;
            try solve [intros; eapply Ht; eauto; apply binds_cons; auto];
            try solve [intros; eapply Hs; eauto; apply binds_cons; auto].
          exists G1', (aworklist_cons_var G2' X0 abind_etvar_empty). apply a_ws__etvar_stay; auto. }
      * destruct (IHn G2 G1 X A) as [G1' [G2' ?]]; try lia; auto;
          try solve [intros; eapply Ht; eauto; apply binds_cons; auto];
          try solve [intros; eapply Hs; eauto; apply binds_cons; auto].
        exists G1', (aworklist_cons_var G2' X0 (abind_var_typ A0)). apply a_ws__var_stay; auto.
    + destruct (IHn G2 G1 X A) as [G1' [G2' ?]]; try lia; auto.
      exists G1', (aworklist_cons_work G2' w). apply a_ws__work_stay; auto.
Qed.

Lemma asubst_inv_work : forall G w X A G1 G2, aworklist_subst (aworklist_cons_work G w) X A G1 G2 ->
  exists G2', G2 = aworklist_cons_work G2' w /\ aworklist_subst G X A G1 G2'.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma asubst_inv_var : forall G x B X A G1 G2, aworklist_subst (aworklist_cons_var G x (abind_var_typ B)) X A G1 G2 ->
  exists G2', G2 = aworklist_cons_var G2' x (abind_var_typ B) /\ aworklist_subst G X A G1 G2'.
Proof. intros. inversion H; subst; eauto. Qed.


(* ===================== Section F: well-formedness preservation for reduction steps ===================== *)

Ltac awf_inv := simpl in *; repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : False \/ _ |- _ => destruct H as [[]|H]
  | H : a_wf_typ _ (typ_arrow _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_typ _ (typ_union _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_typ _ (typ_intersection _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_exp _ (exp_app _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_exp _ (exp_anno _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_exp _ (exp_tapp _ _) |- _ => inversion H; subst; clear H
  end.

Ltac awf_solve := awf_inv; simpl; repeat split; auto;
  try solve [constructor; auto]; try solve [left; auto]; try solve [right; auto].

Lemma apply_conts_wf : forall E cs A w, apply_conts cs A w -> wf_conts E cs -> a_wf_typ E A -> wf_work E w.
Proof. intros. inversion H; subst; awf_solve. Qed.

Lemma apply_contd_wf : forall E cd A B w, apply_contd cd A B w -> wf_contd E cd -> a_wf_typ E A -> a_wf_typ E B -> wf_work E w.
Proof. intros. inversion H; subst; awf_solve. Qed.

Lemma apply_conts_sub : forall cs A w, apply_conts cs A w -> is_sub_work w \/ ~ is_sub_work w.
Proof. intros. inversion H; subst; simpl; auto. Qed.

Lemma awf_applys : forall G cs A w, apply_conts cs A w -> awf (aworklist_cons_work G (work_applys cs A)) ->
  awf (aworklist_cons_work G w).
Proof.
  intros. awf_inv. repeat split; auto. eapply apply_conts_wf; eauto.
Qed.

Lemma awf_applyd : forall G cd A B w, apply_contd cd A B w -> awf (aworklist_cons_work G (work_applyd cd A B)) ->
  awf (aworklist_cons_work G w).
Proof.
  intros. awf_inv. repeat split; auto. eapply apply_contd_wf; eauto.
Qed.

Lemma no_stvar_cons : forall E X b, no_stvar E -> b <> abind_stvar_empty -> no_stvar ((X,b)::E).
Proof. unfold no_stvar; intros. intro. bdes; subst; auto. eapply H; eauto. Qed.

Lemma awf_sub_alll : forall G B A X, awf (aworklist_cons_work G (work_sub (typ_all B) A)) ->
  X `notin` dom (awl_to_aenv G) ->
  awf (aworklist_cons_work (aworklist_cons_var G X abind_etvar_empty) (work_sub (open_typ_wrt_typ B (typ_var_f X)) A)).
Proof.
  intros. awf_inv. repeat split; auto.
  - apply a_wf_typ_open_kind; simpl; auto.
  - apply a_wf_typ_weaken with (F := X ~ abind_etvar_empty); auto.
Qed.

Lemma awf_sub_all : forall G B A X, awf (aworklist_cons_work G (work_sub (typ_all B) (typ_all A))) ->
  X `notin` dom (awl_to_aenv G) ->
  awf (aworklist_cons_work (aworklist_cons_var G X abind_stvar_empty)
     (work_sub (open_typ_wrt_typ B (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
Proof.
  intros. awf_inv. repeat split; auto; apply a_wf_typ_open_kind; simpl; auto.
Qed.

Lemma awf_infabs_all : forall G A cd X, awf (aworklist_cons_work G (work_infabs (typ_all A) cd)) ->
  X `notin` dom (awl_to_aenv G) ->
  awf (aworklist_cons_work (aworklist_cons_var G X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)).
Proof.
  intros. awf_inv. repeat split; auto.
  - apply a_wf_typ_open_kind; simpl; auto.
  - apply wf_contd_weaken with (F := X ~ abind_etvar_empty); auto.
  - right. apply no_stvar_cons; auto. discriminate.
Qed.

Lemma awf_two_etvars : forall G X1 X2, awf G -> X1 `notin` dom (awl_to_aenv G) ->
  X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  awf (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty).
Proof. intros. simpl. repeat split; auto; fsetdec. Qed.

Lemma awf_etvar_arrow_sub1 : forall G X A1 A2 X1 X2,
  awf (aworklist_cons_work G (work_sub (typ_var_f X) (typ_arrow A1 A2))) ->
  X1 `notin` dom (awl_to_aenv G) -> X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty)
     (work_sub (typ_var_f X) (typ_arrow A1 A2))).
Proof.
  intros. awf_inv. assert (HA: a_wf_typ (awl_to_aenv G) (typ_arrow A1 A2)) by (constructor; auto).
  repeat split; auto; try fsetdec;
  apply a_wf_typ_weaken with (F := X2 ~ abind_etvar_empty ++ X1 ~ abind_etvar_empty); auto.
Qed.

Lemma awf_etvar_arrow_sub2 : forall G X A1 A2 X1 X2,
  awf (aworklist_cons_work G (work_sub (typ_arrow A1 A2) (typ_var_f X))) ->
  X1 `notin` dom (awl_to_aenv G) -> X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty)
     (work_sub (typ_arrow A1 A2) (typ_var_f X))).
Proof.
  intros. awf_inv. assert (HA: a_wf_typ (awl_to_aenv G) (typ_arrow A1 A2)) by (constructor; auto).
  repeat split; auto; try fsetdec;
  apply a_wf_typ_weaken with (F := X2 ~ abind_etvar_empty ++ X1 ~ abind_etvar_empty); auto.
Qed.

Lemma awf_infabs_etvar : forall G X cd X1 X2,
  awf (aworklist_cons_work G (work_infabs (typ_var_f X) cd)) ->
  X1 `notin` dom (awl_to_aenv G) -> X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty)
     (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)).
Proof.
  intros. awf_inv. repeat split; auto; try fsetdec.
  - constructor; [apply a_wf_typ__etvar | apply a_wf_typ__etvar]; simpl; auto.
  - apply wf_contd_weaken with (F := X2 ~ abind_etvar_empty ++ X1 ~ abind_etvar_empty); auto.
  - right. repeat apply no_stvar_cons; auto; discriminate.
Qed.

Lemma awf_abs_body : forall G e A, awf (aworklist_cons_work G (work_check (exp_abs e) A)) ->
  exists L, forall x T, x `notin` L -> a_wf_typ (awl_to_aenv G) T ->
  a_wf_exp (x ~ abind_var_typ T ++ awl_to_aenv G) (open_exp_wrt_exp e (exp_var_f x)).
Proof.
  intros. awf_inv. match goal with H : a_wf_exp _ (exp_abs _) |- _ => inversion H; subst end. exists (L `union` dom (awl_to_aenv G)). intros.
  eapply a_wf_exp_mono; eauto.
  - apply ktrans_cons_var. unfold ktrans; auto.
  - apply vtrans_cons_var. unfold vtrans; eauto.
Qed.

Lemma awf_infer_abs_body : forall G e cs, awf (aworklist_cons_work G (work_infer (exp_abs e) cs)) ->
  exists L, forall x T F, x `notin` L -> a_wf_typ (F ++ awl_to_aenv G) T ->
  a_wf_exp (x ~ abind_var_typ T ++ F ++ awl_to_aenv G) (open_exp_wrt_exp e (exp_var_f x)).
Proof.
  intros. awf_inv. match goal with H : a_wf_exp _ (exp_abs _) |- _ => inversion H; subst end. exists (L `union` dom (awl_to_aenv G)). intros.
  eapply a_wf_exp_mono; eauto.
  - apply ktrans_cons_var. unfold ktrans; intros. apply binds_app_3; auto.
  - apply vtrans_cons_var. unfold vtrans; intros. exists A. apply binds_app_3; auto.
Qed.

Lemma awf_tabs_body : forall G e A cs, awf (aworklist_cons_work G (work_infer (exp_tabs (exp_anno e A)) cs)) ->
  exists L, forall X F, X `notin` L ->
  a_wf_exp (X ~ abind_tvar_empty ++ F ++ awl_to_aenv G)
    (exp_anno (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))).
Proof.
  intros. awf_inv. match goal with H : a_wf_exp _ (exp_tabs _) |- _ => inversion H; subst end. exists (L `union` dom (awl_to_aenv G)). intros.
  eapply a_wf_exp_mono; eauto.
  - unfold ktrans; intros. bdes; subst; simpl; auto. all: apply binds_cons; apply binds_app_3; auto.
  - unfold vtrans; intros. bdes; subst; try discriminate. exists A0. apply binds_cons. apply binds_app_3; auto.
Qed.

Lemma awf_tabs_s_in : forall E e A, a_wf_exp E (exp_tabs (exp_anno e A)) ->
  exists L, forall X, X `notin` L -> s_in X (open_typ_wrt_typ A (typ_var_f X)).
Proof. intros. inversion H; subst. eauto. Qed.


(* ===================== Section G: renaming in declarative judgments ===================== *)

Definition rna (R1 R2 a : atom) : atom := if a == R1 then R2 else a.
Definition rnt (R1 R2 : atom) (A:typ) : typ := subst_typ_in_typ (typ_var_f R2) R1 A.

Lemma rnt_arrow : forall R1 R2 A B, rnt R1 R2 (typ_arrow A B) = typ_arrow (rnt R1 R2 A) (rnt R1 R2 B).
Proof. reflexivity. Qed.
Lemma rnt_union : forall R1 R2 A B, rnt R1 R2 (typ_union A B) = typ_union (rnt R1 R2 A) (rnt R1 R2 B).
Proof. reflexivity. Qed.
Lemma rnt_inter : forall R1 R2 A B, rnt R1 R2 (typ_intersection A B) = typ_intersection (rnt R1 R2 A) (rnt R1 R2 B).
Proof. reflexivity. Qed.
Lemma rnt_all : forall R1 R2 A, rnt R1 R2 (typ_all A) = typ_all (rnt R1 R2 A).
Proof. reflexivity. Qed.
Lemma rnt_unit : forall R1 R2, rnt R1 R2 typ_unit = typ_unit.
Proof. reflexivity. Qed.
Lemma rnt_top : forall R1 R2, rnt R1 R2 typ_top = typ_top.
Proof. reflexivity. Qed.
Lemma rnt_bot : forall R1 R2, rnt R1 R2 typ_bot = typ_bot.
Proof. reflexivity. Qed.
Hint Rewrite rnt_arrow rnt_union rnt_inter rnt_all rnt_unit rnt_top rnt_bot : rn.
Arguments rnt : simpl never.

Fixpoint rne (R1 R2 : atom) (e:exp) : exp :=
  match e with
  | exp_var_f x => exp_var_f (rna R1 R2 x)
  | exp_abs e => exp_abs (rne R1 R2 e)
  | exp_app e1 e2 => exp_app (rne R1 R2 e1) (rne R1 R2 e2)
  | exp_tabs e => exp_tabs (rne R1 R2 e)
  | exp_tapp e A => exp_tapp (rne R1 R2 e) (rnt R1 R2 A)
  | exp_anno e A => exp_anno (rne R1 R2 e) (rnt R1 R2 A)
  | _ => e
  end.

Definition rnb (R1 R2 : atom) (b:dbind) : dbind :=
  match b with
  | dbind_typ A => dbind_typ (rnt R1 R2 A)
  | _ => b
  end.

Fixpoint rnv (R1 R2 : atom) (P:denv) : denv :=
  match P with
  | nil => nil
  | (a,b)::P' => (rna R1 R2 a, rnb R1 R2 b) :: rnv R1 R2 P'
  end.

Fixpoint fev (e:exp) : atoms :=
  match e with
  | exp_var_f x => singleton x
  | exp_abs e => fev e
  | exp_app e1 e2 => fev e1 `union` fev e2
  | exp_tabs e => fev e
  | exp_tapp e _ => fev e
  | exp_anno e _ => fev e
  | _ => empty
  end.

Lemma rna_neq : forall R1 R2 a, a <> R1 -> rna R1 R2 a = a.
Proof. intros. unfold rna. dif; congruence. Qed.

Lemma rnt_var : forall R1 R2 Z, rnt R1 R2 (typ_var_f Z) = typ_var_f (rna R1 R2 Z).
Proof. intros. unfold rnt, rna. cbn. repeat dif; subst; auto; congruence. Qed.

Lemma rnt_open_rec : forall R1 R2 A C k,
  rnt R1 R2 (open_typ_wrt_typ_rec k C A) = open_typ_wrt_typ_rec k (rnt R1 R2 C) (rnt R1 R2 A).
Proof. intros. unfold rnt. apply subst_open_rec. constructor. Qed.

Lemma rnt_open : forall R1 R2 A C,
  rnt R1 R2 (open_typ_wrt_typ A C) = open_typ_wrt_typ (rnt R1 R2 A) (rnt R1 R2 C).
Proof. intros. apply rnt_open_rec. Qed.

Lemma rnt_open_var : forall R1 R2 A Z, Z <> R1 ->
  rnt R1 R2 (open_typ_wrt_typ A (typ_var_f Z)) = open_typ_wrt_typ (rnt R1 R2 A) (typ_var_f Z).
Proof. intros. rewrite rnt_open. rewrite rnt_var. rewrite rna_neq; auto. Qed.

Lemma rne_open_exp_rec : forall R1 R2 e e' k,
  rne R1 R2 (open_exp_wrt_exp_rec k e' e) = open_exp_wrt_exp_rec k (rne R1 R2 e') (rne R1 R2 e).
Proof.
  induction e; intros; simpl; try f_equal; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma rne_open_typ_rec : forall R1 R2 e C k,
  rne R1 R2 (open_exp_wrt_typ_rec k C e) = open_exp_wrt_typ_rec k (rnt R1 R2 C) (rne R1 R2 e).
Proof.
  induction e; intros; simpl; try f_equal; auto using rnt_open_rec.
Qed.

Lemma rne_open_var : forall R1 R2 e x, x <> R1 ->
  rne R1 R2 (open_exp_wrt_exp e (exp_var_f x)) = open_exp_wrt_exp (rne R1 R2 e) (exp_var_f x).
Proof. intros. unfold open_exp_wrt_exp. rewrite rne_open_exp_rec. simpl. rewrite rna_neq; auto. Qed.

Lemma rne_open_tvar : forall R1 R2 e Z, Z <> R1 ->
  rne R1 R2 (open_exp_wrt_typ e (typ_var_f Z)) = open_exp_wrt_typ (rne R1 R2 e) (typ_var_f Z).
Proof. intros. unfold open_exp_wrt_typ. rewrite rne_open_typ_rec. rewrite rnt_var. rewrite rna_neq; auto. Qed.

Lemma rnt_fresh : forall R1 R2 A, R1 `notin` ftvar_in_typ A -> rnt R1 R2 A = A.
Proof. intros. apply subst_fresh; auto. Qed.

Lemma rne_fresh : forall R1 R2 e, R1 `notin` ftv_exp e -> R1 `notin` fev e -> rne R1 R2 e = e.
Proof.
  induction e; intros; simpl in *; try f_equal; auto using rnt_fresh.
  apply rna_neq. fsetdec.
Qed.

Lemma rnv_binds : forall R1 R2 P Z b, binds Z b P -> binds (rna R1 R2 Z) (rnb R1 R2 b) (rnv R1 R2 P).
Proof.
  induction P; intros; simpl in *; auto. destruct a. bdes; subst.
  - apply binds_cons_2; auto.
  - apply binds_cons; auto.
Qed.

Lemma rnv_dom : forall R1 R2 P Z, Z `notin` dom P -> R2 `notin` dom P -> Z <> R2 ->
  rna R1 R2 Z `notin` dom (rnv R1 R2 P).
Proof.
  induction P; intros; simpl in *; auto. destruct a as [W b]. simpl in *.
  assert (rna R1 R2 Z <> rna R1 R2 W).
  { unfold rna. repeat dif; subst; try fsetdec; congruence. }
  assert (rna R1 R2 Z `notin` dom (rnv R1 R2 P)) by (apply IHP; fsetdec).
  fsetdec.
Qed.

Lemma rnv_app : forall R1 R2 P Q, rnv R1 R2 (P ++ Q) = rnv R1 R2 P ++ rnv R1 R2 Q.
Proof. induction P; intros; simpl; auto. destruct a. rewrite IHP. auto. Qed.

Lemma s_in_rn : forall R1 R2 Z A, s_in Z A -> s_in (rna R1 R2 Z) (rnt R1 R2 A).
Proof.
  induction 1; autorewrite with rn.
  - rewrite rnt_var. constructor.
  - apply s_in__arrow1; auto. apply lc_subst; auto. constructor.
  - apply s_in__arrow2; auto. apply lc_subst; auto. constructor.
  - apply s_in__all with (L := L `union` singleton R1). intros. fold (rnt R1 R2 A).
    rewrite <- rnt_open_var; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma d_wf_typ_rn : forall R1 R2 P A, d_wf_typ P A -> d_wf_typ (rnv R1 R2 P) (rnt R1 R2 A).
Proof.
  induction 1; autorewrite with rn; try solve [constructor; auto].
  - rewrite rnt_var. apply d_wf_typ__tvar. apply (rnv_binds R1 R2 _ _ _ H).
  - rewrite rnt_var. apply d_wf_typ__stvar. apply (rnv_binds R1 R2 _ _ _ H).
  - apply d_wf_typ__all with (L := L `union` singleton R1); intros Z HZ.
    + pose proof (s_in_rn R1 R2 _ _ (H Z ltac:(fsetdec))) as Hs.
      rewrite rna_neq in Hs; [|fsetdec]. rewrite rnt_open_var in Hs; [|fsetdec]. exact Hs.
    + rewrite <- rnt_open_var; [|fsetdec].
      replace (Z ~ dbind_tvar_empty ++ rnv R1 R2 Ψ) with (rnv R1 R2 (Z ~ dbind_tvar_empty ++ Ψ)).
      apply H1; fsetdec. simpl. rewrite rna_neq; auto.
Qed.

Lemma d_mono_typ_rn : forall R1 R2 P A, d_mono_typ P A -> d_mono_typ (rnv R1 R2 P) (rnt R1 R2 A).
Proof.
  induction 1; autorewrite with rn; try solve [constructor; auto].
  rewrite rnt_var. apply d_mono_typ__tvar. apply (rnv_binds R1 R2 _ _ _ H).
Qed.

Lemma d_wneq_all_rn : forall R1 R2 P A, d_wneq_all P A -> d_wneq_all (rnv R1 R2 P) (rnt R1 R2 A).
Proof.
  induction 1; autorewrite with rn; try solve [constructor; unfold rnt; auto using lc_subst, lc_typ].
  rewrite rnt_var. apply d_wneq_all__tvar. apply (rnv_binds R1 R2 _ _ _ H).
Qed.

Lemma d_wf_tenv_rn : forall R1 R2 P, d_wf_tenv P -> R2 `notin` dom P -> d_wf_tenv (rnv R1 R2 P).
Proof.
  induction 1; intros; simpl in *.
  - constructor.
  - apply d_wf_tenv__tvar; auto. apply rnv_dom; auto.
  - apply d_wf_tenv__typ; auto. apply (d_wf_typ_rn R1 R2) in H0. auto. apply rnv_dom; auto.
Qed.

Lemma d_wf_env_rn : forall R1 R2 P, d_wf_env P -> R2 `notin` dom P -> d_wf_env (rnv R1 R2 P).
Proof.
  induction 1; intros; simpl in *.
  - constructor. apply d_wf_tenv_rn; auto.
  - apply d_wf_env__stvar; auto. apply rnv_dom; auto.
Qed.

Ltac sin_rn H R1 R2 Z := pose proof (s_in_rn R1 R2 _ _ (H Z ltac:(fsetdec))) as Hs;
  rewrite rna_neq in Hs; [|fsetdec]; rewrite rnt_open_var in Hs; [|fsetdec]; exact Hs.

Lemma rnv_cons_fresh : forall R1 R2 x b P, x <> R1 -> rnv R1 R2 (x ~ b ++ P) = x ~ rnb R1 R2 b ++ rnv R1 R2 P.
Proof. intros. simpl. rewrite rna_neq; auto. Qed.

Lemma d_sub_rn : forall R1 R2 P A B, d_sub P A B -> R2 `notin` dom P ->
  d_sub (rnv R1 R2 P) (rnt R1 R2 A) (rnt R1 R2 B).
Proof.
  induction 1; intros HY; autorewrite with rn.
  - constructor; auto using d_wf_env_rn, d_wf_typ_rn.
  - constructor; auto using d_wf_env_rn, d_wf_typ_rn.
  - constructor; auto using d_wf_env_rn.
  - pose proof (d_wf_typ_rn R1 R2 _ _ H0). rewrite rnt_var in *. constructor; auto using d_wf_env_rn.
  - constructor; auto.
  - apply d_sub__all with (L := L `union` singleton R1 `union` singleton R2 `union` dom Ψ); intros Z HZ.
    + sin_rn H R1 R2 Z.
    + sin_rn H0 R1 R2 Z.
    + rewrite <- !rnt_open_var; try fsetdec.
      replace (Z ~ dbind_stvar_empty ++ rnv R1 R2 Ψ) with (rnv R1 R2 (Z ~ dbind_stvar_empty ++ Ψ))
        by (apply rnv_cons_fresh; fsetdec).
      apply H2; [fsetdec|]. simpl. fsetdec.
  - apply d_sub__alll with (L := L `union` singleton R1) (T := rnt R1 R2 T); auto using d_wneq_all_rn, d_mono_typ_rn.
    + intros Z HZ. sin_rn H0 R1 R2 Z.
    + rewrite <- rnt_open. auto.
  - constructor; auto.
  - apply d_sub__intersection2; auto using d_wf_typ_rn.
  - apply d_sub__intersection3; auto using d_wf_typ_rn.
  - apply d_sub__union1; auto using d_wf_typ_rn.
  - apply d_sub__union2; auto using d_wf_typ_rn.
  - apply d_sub__union3; auto.
Qed.

Lemma d_inftapp_rn : forall R1 R2 P A B C, d_inftapp P A B C -> R2 `notin` dom P ->
  d_inftapp (rnv R1 R2 P) (rnt R1 R2 A) (rnt R1 R2 B) (rnt R1 R2 C).
Proof.
  induction 1; intros HY; autorewrite with rn.
  - constructor; auto using d_wf_tenv_rn, d_wf_typ_rn.
  - rewrite rnt_open. pose proof (d_wf_typ_rn R1 R2 _ _ H0). autorewrite with rn in *.
    constructor; auto using d_wf_tenv_rn, d_wf_typ_rn.
  - apply d_inftapp__intersection1; auto using d_wf_typ_rn.
  - apply d_inftapp__intersection2; auto using d_wf_typ_rn.
  - apply d_inftapp__union; auto.
Qed.

Lemma d_infabs_rn : forall R1 R2 P A B C, d_infabs P A B C -> R2 `notin` dom P ->
  d_infabs (rnv R1 R2 P) (rnt R1 R2 A) (rnt R1 R2 B) (rnt R1 R2 C).
Proof.
  induction 1; intros HY; autorewrite with rn.
  - constructor; auto using d_wf_tenv_rn.
  - constructor; auto using d_wf_tenv_rn, d_wf_typ_rn.
  - pose proof (d_wf_typ_rn R1 R2 _ _ H0). autorewrite with rn in *.
    apply d_infabs__all with (T := rnt R1 R2 T); auto using d_mono_typ_rn.
    rewrite <- rnt_open. auto.
  - apply d_infabs__intersection1; auto using d_wf_typ_rn.
  - apply d_infabs__intersection2; auto using d_wf_typ_rn.
  - apply d_infabs__union; auto.
Qed.

Lemma d_chk_inf_rn : forall R1 R2 P e m A, d_chk_inf P e m A -> R2 `notin` dom P ->
  d_chk_inf (rnv R1 R2 P) (rne R1 R2 e) m (rnt R1 R2 A).
Proof.
  induction 1; intros HY; simpl rne; autorewrite with rn.
  - constructor; auto using d_wf_tenv_rn. apply (rnv_binds R1 R2 _ _ _ H0).
  - constructor; auto using d_wf_typ_rn.
  - constructor; auto using d_wf_tenv_rn.
  - eapply d_chk_inf__inf_app; eauto using d_infabs_rn.
  - pose proof (d_mono_typ_rn R1 R2 _ _ H). autorewrite with rn in *.
    apply d_chk_inf__inf_abs_mono with (L := L `union` singleton R1 `union` singleton R2 `union` dom Ψ); auto.
    intros x Hx. rewrite <- rne_open_var; [|fsetdec].
    replace (x ~ dbind_typ (rnt R1 R2 A) ++ rnv R1 R2 Ψ) with (rnv R1 R2 (x ~ dbind_typ A ++ Ψ))
      by (apply rnv_cons_fresh; fsetdec).
    apply H1; [fsetdec|]. simpl. fsetdec.
  - apply d_chk_inf__inf_tabs with (L := L `union` singleton R1 `union` singleton R2 `union` dom Ψ); intros Z HZ.
    + sin_rn H R1 R2 Z.
    + rewrite <- rne_open_tvar; [|fsetdec]. rewrite <- rnt_open_var; [|fsetdec].
      replace (Z ~ dbind_tvar_empty ++ rnv R1 R2 Ψ) with (rnv R1 R2 (Z ~ dbind_tvar_empty ++ Ψ))
        by (apply rnv_cons_fresh; fsetdec).
      apply H1; [fsetdec|]. simpl. fsetdec.
  - eapply d_chk_inf__inf_tapp; eauto using d_wf_typ_rn, d_inftapp_rn.
  - apply d_chk_inf__chk_abstop with (L := L `union` singleton R1 `union` singleton R2 `union` dom Ψ).
    intros x Hx. rewrite <- rne_open_var; [|fsetdec].
    replace (x ~ dbind_typ typ_bot ++ rnv R1 R2 Ψ) with (rnv R1 R2 (x ~ dbind_typ typ_bot ++ Ψ))
      by (rewrite rnv_cons_fresh; [|fsetdec]; simpl; rewrite rnt_bot; auto).
    rewrite <- (rnt_top R1 R2). apply H0; [fsetdec|]. simpl. fsetdec.
  - apply d_chk_inf__chk_abs with (L := L `union` singleton R1 `union` singleton R2 `union` dom Ψ); auto using d_wf_typ_rn.
    intros x Hx. rewrite <- rne_open_var; [|fsetdec].
    replace (x ~ dbind_typ (rnt R1 R2 A1) ++ rnv R1 R2 Ψ) with (rnv R1 R2 (x ~ dbind_typ A1 ++ Ψ))
      by (apply rnv_cons_fresh; fsetdec).
    apply H1; [fsetdec|]. simpl. fsetdec.
  - eapply d_chk_inf__chk_sub; eauto using d_sub_rn.
  - apply d_chk_inf__chk_inter; auto.
  - apply d_chk_inf__chk_union1; auto using d_wf_typ_rn.
  - apply d_chk_inf__chk_union2; auto using d_wf_typ_rn.
Qed.

Lemma rnv_fresh_tenv : forall R1 R2 P, d_wf_tenv P -> R1 `notin` dom P -> rnv R1 R2 P = P.
Proof.
  induction 1; intros; simpl in *; auto.
  - rewrite rna_neq; [|fsetdec]. rewrite IHd_wf_tenv; auto.
  - rewrite rna_neq; [|fsetdec]. rewrite IHd_wf_tenv; auto.
    rewrite rnt_fresh; auto. apply d_wf_typ_ftv in H0. fsetdec.
Qed.

Lemma rnv_fresh_env : forall R1 R2 P, d_wf_env P -> R1 `notin` dom P -> rnv R1 R2 P = P.
Proof.
  induction 1; intros; simpl in *; auto using rnv_fresh_tenv.
  rewrite rna_neq; [|fsetdec]. rewrite IHd_wf_env; auto.
Qed.

Lemma rn_chk_abs : forall P x T1 T2 e y,
  d_chk_inf (x ~ dbind_typ T1 ++ P) (open_exp_wrt_exp e (exp_var_f x)) typingmode__chk T2 ->
  d_wf_env P -> x `notin` dom P ->
  x `notin` ftvar_in_typ T1 `union` ftvar_in_typ T2 `union` ftv_exp e `union` fev e ->
  y `notin` dom P -> y <> x ->
  d_chk_inf (y ~ dbind_typ T1 ++ P) (open_exp_wrt_exp e (exp_var_f y)) typingmode__chk T2.
Proof.
  intros. apply (d_chk_inf_rn x y) in H; [|simpl; fsetdec].
  simpl in H. unfold rna in H at 1. destruct (x == x); [|congruence].
  rewrite rnv_fresh_env in H; auto. rewrite !rnt_fresh in H; try fsetdec.
  unfold open_exp_wrt_exp in H. rewrite rne_open_exp_rec in H. simpl in H.
  unfold rna in H. destruct (x == x); [|congruence]. rewrite rne_fresh in H; try fsetdec. auto.
Qed.

Lemma rn_chk_tabs : forall P X A e Y,
  d_chk_inf (X ~ dbind_tvar_empty ++ P) (open_exp_wrt_typ e (typ_var_f X)) typingmode__chk (open_typ_wrt_typ A (typ_var_f X)) ->
  d_wf_env P -> X `notin` dom P ->
  X `notin` ftvar_in_typ A `union` ftv_exp e `union` fev e ->
  Y `notin` dom P -> Y <> X ->
  d_chk_inf (Y ~ dbind_tvar_empty ++ P) (open_exp_wrt_typ e (typ_var_f Y)) typingmode__chk (open_typ_wrt_typ A (typ_var_f Y)).
Proof.
  intros. apply (d_chk_inf_rn X Y) in H; [|simpl; fsetdec].
  simpl in H. unfold rna in H at 1. destruct (X == X); [|congruence].
  rewrite rnv_fresh_env in H; auto.
  unfold open_exp_wrt_typ in H. rewrite rne_open_typ_rec in H. rewrite rnt_open in H.
  rewrite rnt_var in H. unfold rna in H. destruct (X == X); [|congruence].
  rewrite rne_fresh in H; try fsetdec. rewrite rnt_fresh in H; try fsetdec. auto.
Qed.

Lemma rn_sub_all : forall P X A B Y,
  d_sub (X ~ dbind_stvar_empty ++ P) (open_typ_wrt_typ A (typ_var_f X)) (open_typ_wrt_typ B (typ_var_f X)) ->
  d_wf_env P -> X `notin` dom P -> X `notin` ftvar_in_typ A `union` ftvar_in_typ B ->
  Y `notin` dom P -> Y <> X ->
  d_sub (Y ~ dbind_stvar_empty ++ P) (open_typ_wrt_typ A (typ_var_f Y)) (open_typ_wrt_typ B (typ_var_f Y)).
Proof.
  intros. apply (d_sub_rn X Y) in H; [|simpl; fsetdec].
  simpl in H. unfold rna in H at 1. destruct (X == X); [|congruence].
  rewrite rnv_fresh_env in H; auto.
  rewrite !rnt_open in H. rewrite rnt_var in H. unfold rna in H. destruct (X == X); [|congruence].
  rewrite !rnt_fresh in H; try fsetdec. auto.
Qed.


(* ===================== Section S1: helpers for soundness ===================== *)

Fixpoint rem (X:atom) (s:list (atom*typ)) : list (atom*typ) :=
  match s with
  | nil => nil
  | (Y,T)::s' => if X == Y then rem X s' else (Y,T) :: rem X s'
  end.

Lemma lk_rem : forall s X Z, lk Z (rem X s) = if Z == X then None else lk Z s.
Proof.
  induction s; intros; simpl.
  - dif; auto.
  - destruct a as [Y T].
    destruct (X == Y); subst; simpl; rewrite ?IHs;
    repeat match goal with |- context [if ?d then _ else _] => destruct d; subst; simpl; rewrite ?IHs end;
    auto; congruence.
Qed.

Lemma rlc_rem : forall s X, rlc s -> rlc (rem X s).
Proof. unfold rlc; intros. rewrite lk_rem in H0. destruct (X0 == X); try discriminate. eauto. Qed.

Lemma rlc_cons : forall s X T, rlc s -> lc_typ T -> rlc ((X,T)::s).
Proof. unfold rlc; intros. simpl in H1. destruct (X0 == X); [inversion H1; subst; auto | eauto]. Qed.

Lemma agree_rem : forall L s X, X `notin` L -> agree L (rem X s) s.
Proof. unfold agree; intros. rewrite lk_rem. destruct (X0 == X); subst; auto. fsetdec. Qed.

Lemma agree_cons : forall L s X T, X `notin` L -> agree L ((X,T)::s) s.
Proof. unfold agree; intros. simpl. destruct (X0 == X); subst; auto. fsetdec. Qed.

Lemma agree_sym : forall L s1 s2, agree L s1 s2 -> agree L s2 s1.
Proof. unfold agree; intros. symmetry; auto. Qed.

Lemma valid_dom_isub : forall G s Z, valid s G -> Z `in` dom (awl_to_aenv G) ->
  ftvar_in_typ (isub s (typ_var_f Z)) [<=] dom (awl_to_aenv G).
Proof.
  induction G; simpl; intros; try fsetdec.
  - destruct H. destruct (Z == X); subst.
    + destruct ab.
      * rewrite H1. simpl. fsetdec.
      * rewrite H1. simpl. fsetdec.
      * destruct H1 as [T [HT HT']]. rewrite HT. apply d_mono_typ_ftv in HT'.
        pose proof (dwl_dom G s). fsetdec.
      * rewrite H1. simpl. fsetdec.
    + assert (Z `in` dom (awl_to_aenv G)) by fsetdec. pose proof (IHG s Z H H2). fsetdec.
  - apply (IHG s Z H H0).
Qed.

Lemma ftv_isub_bound : forall s A S, (forall Z, Z `in` ftvar_in_typ A -> ftvar_in_typ (isub s (typ_var_f Z)) [<=] S) ->
  ftvar_in_typ (isub s A) [<=] S.
Proof.
  intros s A; induction A; intros S H; simpl in *;
    try solve [intros z Hz; apply AtomSetImpl.empty_1 in Hz; contradiction];
    try solve [apply H; fsetdec];
    try solve [apply IHA; auto];
    assert (H1: ftvar_in_typ (isub s A1) [<=] S) by (apply IHA1; intros; apply H; fsetdec);
    assert (H2: ftvar_in_typ (isub s A2) [<=] S) by (apply IHA2; intros; apply H; fsetdec);
    clear H; fsetdec.
Qed.

Lemma ftv_exp_isub_bound : forall s e S, (forall Z, Z `in` ftv_exp e -> ftvar_in_typ (isub s (typ_var_f Z)) [<=] S) ->
  ftv_exp (isub_exp s e) [<=] S.
Proof.
  intros s e; induction e; intros S H; simpl in *;
    try solve [intros z Hz; apply AtomSetImpl.empty_1 in Hz; contradiction];
    try solve [apply IHe; auto].
  - assert (H1: ftv_exp (isub_exp s e1) [<=] S) by (apply IHe1; intros; apply H; fsetdec).
    assert (H2: ftv_exp (isub_exp s e2) [<=] S) by (apply IHe2; intros; apply H; fsetdec).
    clear H; fsetdec.
  - assert (H1: ftv_exp (isub_exp s e) [<=] S) by (apply IHe; intros; apply H; fsetdec).
    assert (H2: ftvar_in_typ (isub s A) [<=] S) by (apply ftv_isub_bound; intros; apply H; fsetdec).
    clear H; fsetdec.
  - assert (H1: ftv_exp (isub_exp s e) [<=] S) by (apply IHe; intros; apply H; fsetdec).
    assert (H2: ftvar_in_typ (isub s A) [<=] S) by (apply ftv_isub_bound; intros; apply H; fsetdec).
    clear H; fsetdec.
Qed.

Lemma ftv_isub_wf : forall G s A, valid s G -> a_wf_typ (awl_to_aenv G) A ->
  ftvar_in_typ (isub s A) [<=] dom (awl_to_aenv G).
Proof.
  intros. apply ftv_isub_bound. intros. apply valid_dom_isub; auto.
  apply a_wf_typ_ftv in H0. fsetdec.
Qed.

Lemma ftv_exp_isub_wf : forall G s e, valid s G -> a_wf_exp (awl_to_aenv G) e ->
  ftv_exp (isub_exp s e) [<=] dom (awl_to_aenv G).
Proof.
  intros. apply ftv_exp_isub_bound. intros. apply valid_dom_isub; auto.
  apply a_wf_exp_ftv in H0. fsetdec.
Qed.

Lemma fev_isub : forall s e, fev (isub_exp s e) = fev e.
Proof. induction e; simpl; auto; congruence. Qed.

Lemma fev_open_exp_rec : forall e e' k, fev e [<=] fev (open_exp_wrt_exp_rec k e' e).
Proof. induction e; intros; simpl; try fsetdec; try (specialize (IHe1 e' k); specialize (IHe2 e' k); fsetdec); eauto. Qed.

Lemma fev_open_typ_rec : forall e C k, fev e [<=] fev (open_exp_wrt_typ_rec k C e).
Proof. induction e; intros; simpl; try fsetdec; try (specialize (IHe1 C k); specialize (IHe2 C k); fsetdec); eauto. Qed.

Lemma a_wf_exp_fev : forall E e, a_wf_exp E e -> fev e [<=] dom E.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_In in H. fsetdec.
  - destruct (atom_fresh (L `union` fev e)) as [x ?]. specialize (H1 x ltac:(fsetdec)).
    pose proof (fev_open_exp_rec e (exp_var_f x) 0). simpl in H1. unfold open_exp_wrt_exp in H1. fsetdec.
  - destruct (atom_fresh (L `union` fev e)) as [X ?]. specialize (H1 X ltac:(fsetdec)).
    pose proof (fev_open_typ_rec e (typ_var_f X) 0). simpl in H1. unfold open_exp_wrt_typ in H1. fsetdec.
Qed.

Lemma apply_conts_sound : forall P s cs A w, apply_conts cs A w ->
  work_holds P (isub_work s w) -> conts_holds P (isub_conts s cs) (isub s A).
Proof. intros. inversion H; subst; simpl in *; auto. Qed.

Lemma apply_contd_sound : forall P s cd A B w, apply_contd cd A B w ->
  work_holds P (isub_work s w) -> contd_holds P (isub_contd s cd) (isub s A) (isub s B).
Proof. intros. inversion H; subst; simpl in *; auto. Qed.

Lemma d_infabs_arrow_inv : forall P A B C D, d_infabs P (typ_arrow A B) C D -> C = A /\ D = B.
Proof. intros. inversion H; subst; auto. Qed.

Lemma binds_incl_cons_etvar : forall E X, forall Z b, binds Z b E -> binds Z b ((X,abind_etvar_empty)::E).
Proof. intros. apply binds_cons; auto. Qed.

Lemma awf_abs_gen : forall E e, a_wf_exp E (exp_abs e) -> exists L, forall G x T B,
  awf G -> no_stvar (awl_to_aenv G) -> (forall Z b, binds Z b E -> binds Z b (awl_to_aenv G)) ->
  x `notin` L `union` dom (awl_to_aenv G) -> a_wf_typ (awl_to_aenv G) T -> a_wf_typ (awl_to_aenv G) B ->
  awf (aworklist_cons_work (aworklist_cons_var G x (abind_var_typ T)) (work_check (open_exp_wrt_exp e (exp_var_f x)) B)).
Proof.
  intros. inversion H; subst. exists L. intros. simpl. repeat split; auto; try fsetdec.
  - eapply a_wf_exp_mono. match goal with K : forall x, x `notin` L -> a_wf_exp _ _ |- _ => apply K end. fsetdec.
    + unfold ktrans; intros. simpl in *. bdes; subst; simpl in *; try contradiction. apply binds_cons; auto.
    + unfold vtrans; intros. simpl in *. bdes; subst.
      * eexists. apply binds_cons_2; reflexivity.
      * exists A. apply binds_cons; auto.
  - apply a_wf_typ_weaken with (F := x ~ abind_var_typ _). auto.
  - right. apply no_stvar_cons; auto. discriminate.
Qed.

Lemma awf_tabs_gen : forall E e A, a_wf_exp E (exp_tabs (exp_anno e A)) -> exists L, forall G X,
  awf G -> no_stvar (awl_to_aenv G) -> (forall Z b, binds Z b E -> binds Z b (awl_to_aenv G)) ->
  X `notin` L `union` dom (awl_to_aenv G) ->
  awf (aworklist_cons_work (aworklist_cons_var G X abind_tvar_empty)
    (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
Proof.
  intros. inversion H; subst. exists L. intros. simpl.
  assert (Hw : a_wf_exp ((X,abind_tvar_empty) :: awl_to_aenv G)
     (exp_anno (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
  { eapply a_wf_exp_mono. match goal with K : forall x, x `notin` L -> a_wf_exp _ _ |- _ => apply K end. fsetdec.
    + unfold ktrans; intros. simpl in *. bdes; subst; simpl in *; auto. all: apply binds_cons; auto.
    + unfold vtrans; intros. simpl in *. bdes; subst; try discriminate. eexists. apply binds_cons; eauto. }
  inversion Hw; subst.
  repeat split; auto; try fsetdec.
  right. apply no_stvar_cons; auto. discriminate.
Qed.

Ltac clear_nonset := repeat match goal with
  | H : ?T |- _ => match T with
      | AtomSetImpl.In _ _ => fail 1
      | ~ AtomSetImpl.In _ _ => fail 1
      | AtomSetImpl.Subset _ _ => fail 1
      | AtomSetImpl.Equal _ _ => fail 1
      | @eq atom _ _ => fail 1
      | ~ @eq atom _ _ => fail 1
      | _ => clear H
      end
  end.


Lemma notin_union_split : forall (x:atom) A B, x `notin` A -> x `notin` B -> x `notin` A `union` B.
Proof. intros. fsetdec. Qed.

Lemma notin_union_l : forall (x:atom) A B, x `notin` A `union` B -> x `notin` A.
Proof. intros. fsetdec. Qed.

Lemma notin_union_r : forall (x:atom) A B, x `notin` A `union` B -> x `notin` B.
Proof. intros. fsetdec. Qed.

Ltac split_notin := repeat match goal with
  | H : ~ AtomSetImpl.In ?x (AtomSetImpl.union ?A ?B) |- _ =>
      let H1 := fresh "Hn" in let H2 := fresh "Hn" in
      pose proof (notin_union_l x A B H) as H1; pose proof (notin_union_r x A B H) as H2; clear H
  end.

Ltac fsd2 := clear_nonset; split_notin; repeat apply notin_union_split; try assumption; fsetdec.
Ltac fsd := fsd2.

Lemma tabs_typ_wf : forall E e A, a_wf_exp E (exp_tabs (exp_anno e A)) -> a_wf_typ E (typ_all A).
Proof.
  intros. inversion H; subst. apply a_wf_typ__all with (L := L); auto.
  intros. specialize (H4 X H0). inversion H4; subst. auto.
Qed.


(* ===================== Section S2: soundness ===================== *)

Lemma solve_exists_etv : forall G X A, awf G -> binds X abind_etvar_empty (awl_to_aenv G) ->
  X `notin` ftvar_in_typ A -> (forall Y, Y `in` ftvar_in_typ A -> binds Y abind_etvar_empty (awl_to_aenv G)) ->
  exists G1 G2, aworklist_subst G X A G1 G2.
Proof.
  intros. pose proof (awf_uniq _ H) as Hu. destruct (binds_decomp _ _ _ H0) as [Ga [Gb ?]]. subst.
  apply (asubst_exists (awl_len Ga)); auto; intros Y HY Hb; specialize (H2 Y HY);
    rewrite aenv_app in *; assert (binds Y _ (awl_to_aenv Ga ++ awl_to_aenv (aworklist_cons_var Gb X abind_etvar_empty)))
      by (apply binds_app_2; eauto);
    match goal with H : binds Y ?b (_ ++ _) |- _ => pose proof (binds_unique _ _ _ _ _ H H2 Hu) end; discriminate.
Qed.

Lemma solve_sound : forall G X A G1 G2, aworklist_subst G X A G1 G2 -> awf G ->
  a_mono_typ (awl_to_aenv G) A -> X `notin` ftvar_in_typ A ->
  (exists s', rlc s' /\ valid s' (awl_app (subst_typ_in_aworklist A X G2) G1) /\
              dsem (inst s' (awl_app (subst_typ_in_aworklist A X G2) G1))) ->
  exists s, rlc s /\ valid s G /\ dsem (inst s G) /\ isub s (typ_var_f X) = isub s A.
Proof.
  intros G X A G1 G2 Hsub Hw Hm HX [s' [Hs' [Hv' Hd']]].
  pose proof (asubst_awf _ _ _ _ _ Hsub Hw (a_mono_typ_wf _ _ Hm) HX) as HwR.
  pose proof (asubst_uniq _ _ _ _ _ Hsub (awf_uniq _ Hw)) as [_ HXR].
  set (s := (X, isub s' A) :: s').
  assert (HA : isub s A = isub s' A) by (apply isub_agree; apply agree_cons; auto).
  assert (HX' : isub s (typ_var_f X) = isub s A).
  { rewrite HA. unfold s. simpl. dif; congruence. }
  exists s. repeat split; auto.
  - apply rlc_cons; auto. apply lc_isub; auto. eapply a_mono_typ_lc; eauto.
  - eapply asubst_valid_rev; eauto.
    + rewrite HA. unfold s. simpl. dif; congruence.
    + eapply valid_agree; eauto. apply agree_sym. apply agree_cons; auto.
  - rewrite <- (asubst_inst _ _ _ _ _ Hsub); auto.
    rewrite (inst_agree _ s s'); auto. apply agree_cons; auto.
Qed.

Lemma env_of : forall G w s, awf (aworklist_cons_work G w) -> valid s G -> rlc s ->
  d_wf_env (dwl_env (inst s G)).
Proof. intros. simpl in H. destruct H as [? [? ?]]. apply a2d_wf_env; auto. Qed.

Lemma tenv_of : forall G w s, awf (aworklist_cons_work G w) -> ~ is_sub_work w -> valid s G -> rlc s ->
  d_wf_tenv (dwl_env (inst s G)).
Proof.
  intros. simpl in H. destruct H as [? [? [?|?]]]; [contradiction|]. apply a2d_wf_env; auto.
Qed.

Lemma valid_cons_etvars : forall s G X1 X2, valid s (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) ->
  valid s G /\ (exists T1, lk X1 s = Some T1 /\ d_mono_typ (dwl_env (inst s G)) T1) /\
  (exists T2, lk X2 s = Some T2 /\ d_mono_typ (dwl_env (inst s G)) T2).
Proof. intros. simpl in H. tauto. Qed.

Lemma s_in_all_isub : forall E A s, a_wf_typ E (typ_all A) -> rlc s ->
  exists L, forall X, X `notin` L -> s_in X (open_typ_wrt_typ (isub s A) (typ_var_f X)).
Proof.
  intros. inversion H; subst. exists (L `union` dom s). intros.
  rewrite <- isub_open_var; auto using lk_dom. apply s_in_isub; auto using lk_dom.
Qed.

Lemma rlc_nil : rlc nil.
Proof. unfold rlc; intros; discriminate. Qed.

Ltac getih := match goal with IH : awf _ -> exists _, _ |- _ => let H := fresh "IHr" in
  assert (H := IH); clear IH end.

Ltac ihs H := let s := fresh "s" in let Hs := fresh "Hs" in let Hv := fresh "Hv" in let Hd := fresh "Hd" in
  destruct H as [s [Hs [Hv Hd]]].



Ltac wfof A := match goal with Hx : a_wf_typ _ A |- _ => exact Hx end.

Definition KEEP (P:Prop) := P.
Arguments KEEP : simpl never.
Ltac fin := match goal with Hv : valid _ _, Hd : dsem _ |- _ => simpl in Hv, Hd |- * end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto.

Ltac prep Hw := let Hc := fresh "Hc" in assert (Hc : KEEP (awf _)) by exact Hw; awf_inv.

Lemma soundness_gen : forall G, a_wl_red G -> awf G -> exists s, rlc s /\ valid s G /\ dsem (inst s G).
Proof.
  induction 1; intros Hw.
  (* empty *)
  - exists nil. simpl. repeat split; auto using rlc_nil.
  (* gc_var *)
  - destruct Hw as [Hw [HX Hb]]. ihs (IHa_wl_red Hw).
    assert (Hag : forall s', agree (dom (awl_to_aenv Γ)) s' s -> valid s' Γ /\ inst s' Γ = inst s Γ).
    { intros. split; [eapply valid_agree; eauto using agree_sym | apply inst_agree; auto]. }
    destruct b.
    1,2,4: exists (rem X s); destruct (Hag (rem X s)) as [Hv' Hi']; [apply agree_rem; auto|];
      simpl; rewrite Hi'; repeat split; auto using rlc_rem; rewrite lk_rem; dif; congruence.
    exists ((X,typ_unit)::s). destruct (Hag ((X,typ_unit)::s)) as [Hv' Hi']; [apply agree_cons; auto|].
    simpl. rewrite Hi'. repeat split; auto using rlc_cons, lc_typ.
    exists typ_unit. simpl. dif; [|congruence]. split; auto. constructor.
  (* sub_top *)
  - assert (Hw0 : awf Γ) by (simpl in Hw; tauto). ihs (IHa_wl_red Hw0). exists s.
    simpl. repeat split; auto. apply d_sub__top. eapply env_of; eauto.
    prep Hw. apply a2d_wf_typ; auto.
  (* sub_bot *)
  - assert (Hw0 : awf Γ) by (simpl in Hw; tauto). ihs (IHa_wl_red Hw0). exists s.
    simpl. repeat split; auto. apply d_sub__bot. eapply env_of; eauto.
    prep Hw. apply a2d_wf_typ; auto.
  (* sub_unit *)
  - assert (Hw0 : awf Γ) by (simpl in Hw; tauto). ihs (IHa_wl_red Hw0). exists s.
    simpl. repeat split; auto. apply d_sub__unit. eapply env_of; eauto.
  (* sub_tvar *)
  - assert (Hw0 : awf Γ) by (simpl in Hw; tauto). ihs (IHa_wl_red Hw0). exists s.
    simpl. repeat split; auto. pose proof (env_of _ _ _ Hw Hv Hs) as He.
    prep Hw. match goal with Hx : a_wf_typ _ (typ_var_f _) |- _ => rename Hx into Hxw end.
    destruct (isub_var_cases _ _ _ Hv Hxw) as [[T [HT [_ HT']]]|HT]; rewrite HT.
    + apply d_sub_mono_refl; auto.
    + apply d_sub__tvar; auto. pose proof (a2d_wf_typ _ _ _ Hv Hs Hxw) as Hwf. simpl in Hwf. rewrite HT in Hwf. auto.
  (* subarrow *)
  - assert (Hw' : awf (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__arrow; auto.
  (* sub_alll *)
  - prep Hw. match goal with Hx : a_wf_typ _ (typ_all B1) |- _ => rename Hx into HB end.
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` ftvar_in_typ B1 `union` ftvar_in_typ A1)) as [X HX].
    assert (Hw' := awf_sub_alll _ _ _ X Hc ltac:(fsd)).
    ihs (H1 X ltac:(fsd) Hw'). simpl in Hv, Hd. destruct Hv as [Hv [T [HT HTm]]].
    destruct Hd as [Hd1 Hd2]. exists s. simpl. repeat split; auto.
    rewrite isub_open in Hd1; auto. simpl in Hd1. rewrite HT in Hd1.
    destruct (s_in_all_isub _ _ s HB Hs) as [L1 HL1].
    apply d_sub__alll with (L := L1) (T := T); auto.
    apply a2d_wneq_all; auto.
  (* sub_all *)
  - prep Hw. match goal with Hx : a_wf_typ _ (typ_all B1) |- _ => rename Hx into HB end.
    match goal with Hx : a_wf_typ _ (typ_all A1) |- _ => rename Hx into HA end.
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` ftvar_in_typ B1 `union` ftvar_in_typ A1)) as [X HX].
    assert (Hw' := awf_sub_all _ _ _ X Hc ltac:(fsd)).
    ihs (H0 X ltac:(fsd) Hw'). simpl in Hv, Hd. destruct Hv as [Hv HXs].
    destruct Hd as [Hd1 Hd2]. exists s. simpl. repeat split; auto.
    rewrite !isub_open_var in Hd1; auto.
    destruct (s_in_all_isub _ _ s HB Hs) as [L1 HL1].
    destruct (s_in_all_isub _ _ s HA Hs) as [L2 HL2].
    pose proof (env_of _ (work_sub (typ_all B1) (typ_all A1)) _ Hc Hv Hs) as He.
    pose proof (ftv_isub_wf _ _ _ Hv HB) as Hf1. pose proof (ftv_isub_wf _ _ _ Hv HA) as Hf2. simpl in Hf1, Hf2.
    pose proof (dwl_dom Γ s) as Hdd.
    apply d_sub__all with (L := L1 `union` L2 `union` dom (dwl_env (inst s Γ)) `union` singleton X); intros Y HY; auto.
    destruct (Y == X); subst; auto.
    apply rn_sub_all with (X := X); auto; fsd.
  (* sub_arrow1 *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X1 HX1].
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
    assert (Hpre := awf_etvar_arrow_sub1 _ _ _ _ X1 X2 Hw ltac:(fsd) ltac:(fsd)).
    assert (HXd : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
    destruct (solve_exists_etv _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Hpre) as [G1 [G2 Hsub]];
      [simpl; apply binds_cons; apply binds_cons; auto | simpl; fsd |
       intros Y HY; simpl in HY; destruct (Y == X1); subst; [apply binds_cons; apply binds_cons_2; auto|];
       assert (Y = X2) by fsd; subst; apply binds_cons_2; auto |].
    destruct (solve_sound _ _ _ _ _ Hsub Hpre) as [s [Hs [Hv [Hd Heq]]]].
    { constructor; apply a_mono_typ__etvar; simpl; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto. }
    { simpl. fsd. }
    { apply (IHc X1 ltac:(fsd) X2 ltac:(fsd) G1 G2 Hsub). eapply asubst_awf; eauto.
      constructor; apply a_wf_typ__etvar; simpl; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto.
      simpl. fsd. }
    exists s. simpl in Hv, Hd |- *. tauto.
  (* sub_arrow2 *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X1 HX1].
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
    assert (Hpre := awf_etvar_arrow_sub2 _ _ _ _ X1 X2 Hw ltac:(fsd) ltac:(fsd)).
    assert (HXd : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
    destruct (solve_exists_etv _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Hpre) as [G1 [G2 Hsub]];
      [simpl; apply binds_cons; apply binds_cons; auto | simpl; fsd |
       intros Y HY; simpl in HY; destruct (Y == X1); subst; [apply binds_cons; apply binds_cons_2; auto|];
       assert (Y = X2) by fsd; subst; apply binds_cons_2; auto |].
    destruct (solve_sound _ _ _ _ _ Hsub Hpre) as [s [Hs [Hv [Hd Heq]]]].
    { constructor; apply a_mono_typ__etvar; simpl; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto. }
    { simpl. fsd. }
    { apply (IHc X1 ltac:(fsd) X2 ltac:(fsd) G1 G2 Hsub). eapply asubst_awf; eauto.
      constructor; apply a_wf_typ__etvar; simpl; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto.
      simpl. fsd. }
    exists s. simpl in Hv, Hd |- *. tauto.
  (* etvarmono1 *)
  - assert (Hw0 : awf Γ) by (simpl in Hw; tauto).
    destruct (solve_sound _ _ _ _ _ H2 Hw0 H0 H1) as [s [Hs [Hv [Hd Heq]]]].
    { apply IHa_wl_red. eapply asubst_awf; eauto using a_mono_typ_wf. }
    pose proof (env_of _ _ _ Hw Hv Hs) as He.
    exists s. simpl in Heq |- *. rewrite Heq. repeat split; auto.
    apply d_sub_mono_refl; auto. apply (a2d_mono_typ _ _ _ Hv H0).
  (* etvarmono2 *)
  - assert (Hw0 : awf Γ) by (simpl in Hw; tauto).
    destruct (solve_sound _ _ _ _ _ H2 Hw0 H0 H1) as [s [Hs [Hv [Hd Heq]]]].
    { apply IHa_wl_red. eapply asubst_awf; eauto using a_mono_typ_wf. }
    pose proof (env_of _ _ _ Hw Hv Hs) as He.
    exists s. simpl in Heq |- *. rewrite Heq. repeat split; auto.
    apply d_sub_mono_refl; auto. apply (a2d_mono_typ _ _ _ Hv H0).
  (* inter1 *)
  - assert (Hw' : awf (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub A1 B2))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__intersection1; auto.
  (* inter2 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_sub B1 A1))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__intersection2; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* inter3 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_sub B2 A1))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__intersection3; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* union1 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_sub B1 A1))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__union1; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* union2 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_sub B1 A2))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__union2; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* union3 *)
  - assert (Hw' : awf (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A1)) (work_sub B2 A1))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_sub__union3; auto.
  (* chk_sub *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infer e (conts_sub A1)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. destruct H0 as [B [? ?]]. eapply d_chk_inf__chk_sub; eauto.
  (* chk_absarrow *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    prep Hw. match goal with Hx : a_wf_exp _ (exp_abs e) |- _ => rename Hx into He end.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ))) as [x Hx].
    assert (Hw' := HL0 Γ x A1 A2 ltac:(auto) ltac:(auto) ltac:(auto) ltac:(fsd) ltac:(auto) ltac:(auto)).
    ihs (IHc x ltac:(fsd) Hw'). simpl in Hv, Hd. destruct Hv as [Hv Hxs]. destruct Hd as [Hd1 Hd2].
    pose proof (env_of _ (work_check (exp_abs e) (typ_arrow A1 A2)) _ Hc Hv Hs) as Henv.
    pose proof (dwl_dom Γ s) as Hdd.
    pose proof (ftv_isub_wf _ _ _ Hv ltac:(wfof A1)) as F1. pose proof (ftv_isub_wf _ _ _ Hv ltac:(wfof A2)) as F2.
    pose proof (ftv_exp_isub_wf _ _ _ Hv He) as F3. pose proof (a_wf_exp_fev _ _ He) as F4.
    simpl in F3, F4. rewrite <- (fev_isub s) in F4.
    rewrite isub_exp_open_exp in Hd1. simpl in Hd1.
    exists s. simpl. repeat split; auto.
    apply d_chk_inf__chk_abs with (L := dom (dwl_env (inst s Γ)) `union` singleton x).
    + apply a2d_wf_typ; auto.
    + intros y Hy. destruct (y == x); subst; auto.
      apply rn_chk_abs with (x := x); auto; fsd.
  (* chk_absetvar *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    prep Hw. match goal with Hx : a_wf_exp _ (exp_abs e) |- _ => rename Hx into He end.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ))) as [x Hx].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ) `union` singleton x)) as [X1 HX1].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ) `union` singleton x `union` singleton X1)) as [X2 HX2].
    assert (HG' : awf (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty))
      by (apply awf_two_etvars; auto; fsd).
    assert (Hpre := HL0 (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x
      (typ_var_f X1) (typ_var_f X2) HG').
    specialize (Hpre ltac:(simpl; repeat apply no_stvar_cons; auto; discriminate)
      ltac:(simpl; intros; repeat apply binds_cons; auto) ltac:(simpl; fsd)
      ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons; apply binds_cons_2; auto)
      ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons_2; auto)).
    assert (HXd : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
    destruct (solve_exists_etv _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Hpre) as [G1 [G2 Hsub]];
      [simpl; repeat apply binds_cons; auto | simpl; fsd |
       intros Y HY; simpl in HY; destruct (Y == X1); subst; [apply binds_cons; apply binds_cons; apply binds_cons_2; auto|];
       assert (Y = X2) by fsd; subst; apply binds_cons; apply binds_cons_2; auto |].
    destruct (solve_sound _ _ _ _ _ Hsub Hpre) as [s [Hs [Hv [Hd Heq]]]].
    { constructor; apply a_mono_typ__etvar; simpl; [apply binds_cons; apply binds_cons; apply binds_cons_2 | apply binds_cons; apply binds_cons_2]; auto. }
    { simpl. fsd. }
    { apply (IHc x ltac:(fsd) X1 ltac:(fsd) X2 ltac:(fsd) G1 G2 Hsub). eapply asubst_awf; eauto.
      constructor; apply a_wf_typ__etvar; simpl; [apply binds_cons; apply binds_cons; apply binds_cons_2 | apply binds_cons; apply binds_cons_2]; auto.
      simpl. fsd. }
    simpl in Hv, Hd, Heq. destruct Hv as [[[Hv [T1 [HT1 HT1m]]] [T2 [HT2 HT2m]]] Hxs].
    destruct Hd as [Hd1 Hd2]. rewrite HT1, HT2 in *.
    pose proof (env_of _ (work_check (exp_abs e) (typ_var_f X)) _ Hc Hv Hs) as Henv.
    pose proof (dwl_dom Γ s) as Hdd.
    pose proof (d_mono_typ_ftv _ _ HT1m) as F1. pose proof (d_mono_typ_ftv _ _ HT2m) as F2.
    pose proof (ftv_exp_isub_wf _ _ _ Hv He) as F3. pose proof (a_wf_exp_fev _ _ He) as F4.
    simpl in F3, F4. rewrite <- (fev_isub s) in F4.
    rewrite isub_exp_open_exp in Hd1. simpl in Hd1.
    exists s. simpl. rewrite Heq. repeat split; auto.
    apply d_chk_inf__chk_abs with (L := dom (dwl_env (inst s Γ)) `union` singleton x).
    + apply d_mono_typ_wf; auto.
    + intros y Hy. destruct (y == x); subst; auto.
      apply rn_chk_abs with (x := x); auto; fsd.
  (* chk_abstop *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    prep Hw. match goal with Hx : a_wf_exp _ (exp_abs e) |- _ => rename Hx into He end.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ))) as [x Hx].
    assert (Hw' := HL0 Γ x typ_bot typ_top ltac:(auto) ltac:(auto) ltac:(auto) ltac:(fsd) ltac:(constructor) ltac:(constructor)).
    ihs (IHc x ltac:(fsd) Hw'). simpl in Hv, Hd. destruct Hv as [Hv Hxs]. destruct Hd as [Hd1 Hd2].
    pose proof (env_of _ (work_check (exp_abs e) typ_top) _ Hc Hv Hs) as Henv.
    pose proof (dwl_dom Γ s) as Hdd.
    pose proof (ftv_exp_isub_wf _ _ _ Hv He) as F3. pose proof (a_wf_exp_fev _ _ He) as F4.
    simpl in F3, F4. rewrite <- (fev_isub s) in F4.
    rewrite isub_exp_open_exp in Hd1. simpl in Hd1.
    exists s. simpl. repeat split; auto.
    apply d_chk_inf__chk_abstop with (L := dom (dwl_env (inst s Γ)) `union` singleton x).
    intros y Hy. destruct (y == x); subst; auto.
    apply rn_chk_abs with (x := x); auto; simpl; fsd.
  (* chk_inter *)
  - assert (Hw' : awf (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_chk_inf__chk_inter; auto.
  (* chk_union1 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_check e A1))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_chk_inf__chk_union1; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* chk_union2 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_check e A2))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. apply d_chk_inf__chk_union2; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* inf_var *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applys cs A))).
    { prep Hw. repeat split; auto. eapply awf_binds_var; eauto. }
    ihs (IHa_wl_red Hw'). pose proof (tenv_of _ _ _ Hw ltac:(simpl; auto) Hv Hs) as Ht.
    exists s. fin. exists (isub s A). split; auto. constructor; auto. apply dwl_var2; auto.
  (* inf_anno *)
  - assert (Hw' : awf (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs A)) (work_check e A))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. exists (isub s A). split; auto. constructor; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* inf_tabs *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    prep Hw. match goal with Hx : a_wf_exp _ (exp_tabs _) |- _ => rename Hx into He end.
    assert (HA : a_wf_typ (awl_to_aenv Γ) (typ_all A)) by (eapply tabs_typ_wf; eauto).
    destruct (awf_tabs_gen _ _ _ He) as [L0 HL0].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ))) as [X HX].
    assert (HG' : awf (aworklist_cons_work Γ (work_applys cs (typ_all A)))) by (simpl; repeat split; auto).
    assert (Hw' := HL0 _ X HG' ltac:(simpl; auto) ltac:(simpl; auto) ltac:(simpl; fsd)).
    ihs (IHc X ltac:(fsd) Hw'). simpl in Hv, Hd. destruct Hv as [Hv HXs]. destruct Hd as [Hd1 [Hd2 Hd3]].
    pose proof (env_of _ (work_infer (exp_tabs (exp_anno e A)) cs) _ Hc Hv Hs) as Henv.
    pose proof (dwl_dom Γ s) as Hdd.
    pose proof (ftv_isub_wf _ _ _ Hv HA) as F1.
    pose proof (ftv_exp_isub_wf _ _ _ Hv He) as F3. pose proof (a_wf_exp_fev _ _ He) as F4.
    simpl in F1, F3, F4. rewrite <- (fev_isub s) in F4.
    rewrite isub_exp_open_tvar in Hd1; auto. rewrite isub_open_var in Hd1; auto.
    destruct (s_in_all_isub _ _ s HA Hs) as [L1 HL1].
    exists s. simpl. repeat split; auto. exists (typ_all (isub s A)). split; auto.
    apply d_chk_inf__inf_tabs with (L := L1 `union` dom (dwl_env (inst s Γ)) `union` singleton X); intros Y HY; auto.
    destruct (Y == X); subst; auto.
    apply rn_chk_tabs with (X := X); auto; fsd.
  (* inf_abs_mono *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    prep Hw. match goal with Hx : a_wf_exp _ (exp_abs e) |- _ => rename Hx into He end.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ))) as [x Hx].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ) `union` singleton x)) as [X1 HX1].
    destruct (atom_fresh (L `union` L0 `union` dom (awl_to_aenv Γ) `union` singleton x `union` singleton X1)) as [X2 HX2].
    assert (HG' : awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2))))).
    { simpl. repeat split; auto; try fsd.
      - apply wf_conts_weaken with (F := X2 ~ abind_etvar_empty ++ X1 ~ abind_etvar_empty); auto.
      - constructor; apply a_wf_typ__etvar; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto.
      - right. repeat apply no_stvar_cons; auto; discriminate. }
    assert (Hw' := HL0 _ x (typ_var_f X1) (typ_var_f X2) HG').
    specialize (Hw' ltac:(simpl; repeat apply no_stvar_cons; auto; discriminate)
      ltac:(simpl; intros; repeat apply binds_cons; auto) ltac:(simpl; fsd)
      ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons; apply binds_cons_2; auto)
      ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons_2; auto)).
    ihs (IHc x ltac:(fsd) X1 ltac:(fsd) X2 ltac:(fsd) Hw').
    simpl in Hv, Hd. destruct Hv as [[[Hv [T1 [HT1 HT1m]]] [T2 [HT2 HT2m]]] Hxs].
    destruct Hd as [Hd1 [Hd2 Hd3]]. rewrite HT1, HT2 in *.
    pose proof (env_of _ (work_infer (exp_abs e) cs) _ Hc Hv Hs) as Henv.
    pose proof (dwl_dom Γ s) as Hdd.
    pose proof (d_mono_typ_ftv _ _ HT1m) as F1. pose proof (d_mono_typ_ftv _ _ HT2m) as F2.
    pose proof (ftv_exp_isub_wf _ _ _ Hv He) as F3. pose proof (a_wf_exp_fev _ _ He) as F4.
    simpl in F3, F4. rewrite <- (fev_isub s) in F4.
    rewrite isub_exp_open_exp in Hd1. simpl in Hd1.
    exists s. simpl. repeat split; auto. exists (typ_arrow T1 T2). split; auto.
    apply d_chk_inf__inf_abs_mono with (L := dom (dwl_env (inst s Γ)) `union` singleton x).
    + constructor; auto.
    + intros y Hy. destruct (y == x); subst; auto.
      apply rn_chk_abs with (x := x); auto; fsd.
  (* inf_unit *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applys cs typ_unit))) by awf_solve.
    ihs (IHa_wl_red Hw'). pose proof (tenv_of _ _ _ Hw ltac:(simpl; auto) Hv Hs) as Ht.
    exists s. fin. exists typ_unit. split; auto. constructor; auto.
  (* inf_app *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs))))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
    destruct H0 as [A [? [B [C [? [? ?]]]]]]. exists C. split; auto. eapply d_chk_inf__inf_app; eauto.
  (* infapp *)
  - assert (Hw' : awf (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e A))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
  (* infabs_arr *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applyd cd A B))) by awf_solve.
    ihs (IHa_wl_red Hw'). pose proof (tenv_of _ _ _ Hw ltac:(simpl; auto) Hv Hs) as Ht.
    exists s. fin. exists (isub s A), (isub s B). split; auto.
    prep Hw. constructor; auto; apply a2d_wf_typ; auto.
  (* infabs_bot *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infabs (typ_arrow typ_top typ_bot) cd))) by (awf_inv; simpl; repeat split; auto; repeat constructor).
    ihs (IHa_wl_red Hw'). pose proof (tenv_of _ _ _ Hw ltac:(simpl; auto) Hv Hs) as Ht.
    exists s. fin. destruct H0 as [B [C [HB HC]]]. apply d_infabs_arrow_inv in HB. destruct HB; subst.
    exists typ_top, typ_bot. split; auto. constructor; auto.
  (* infabs_all *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    prep Hw. match goal with Hx : a_wf_typ _ (typ_all A) |- _ => rename Hx into HA end.
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` ftvar_in_typ A)) as [X HX].
    assert (Hw' := awf_infabs_all _ _ _ X Hc ltac:(fsd)).
    ihs (IHc X ltac:(fsd) Hw'). simpl in Hv, Hd. destruct Hv as [Hv [T [HT HTm]]].
    destruct Hd as [[B [C [Hd1 Hd1']]] Hd2].
    rewrite isub_open in Hd1; auto. simpl in Hd1. rewrite HT in Hd1.
    exists s. simpl. repeat split; auto. exists B, C. split; auto.
    apply d_infabs__all with (T := T); auto.
    apply (a2d_wf_typ _ _ _ Hv Hs HA).
  (* infabs_inter1 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infabs A1 cd))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. destruct H0 as [B [C [? ?]]]. exists B, C. split; auto.
    apply d_infabs__intersection1; auto. prep Hw. apply a2d_wf_typ; auto.
  (* infabs_inter2 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infabs A2 cd))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. destruct H0 as [B [C [? ?]]]. exists B, C. split; auto.
    apply d_infabs__intersection2; auto. prep Hw. apply a2d_wf_typ; auto.
  (* infabs_union *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infabs A1 (contd_infabsunion A2 cd)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
    destruct H0 as [B1 [C1 [? [B2 [C2 [? ?]]]]]]. exists (typ_intersection B1 B2), (typ_union C1 C2).
    split; auto. constructor; auto.
  (* infabsunion *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
  (* unioninfabs *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
  (* infabs_etvar *)
  - match goal with IH : context [awf _ -> exists _, _] |- _ => rename IH into IHc end.
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X1 HX1].
    destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
    assert (Hpre := awf_infabs_etvar _ _ _ X1 X2 Hw ltac:(fsd) ltac:(fsd)).
    assert (HXd : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
    destruct (solve_exists_etv _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Hpre) as [G1 [G2 Hsub]];
      [simpl; apply binds_cons; apply binds_cons; auto | simpl; fsd |
       intros Y HY; simpl in HY; destruct (Y == X1); subst; [apply binds_cons; apply binds_cons_2; auto|];
       assert (Y = X2) by fsd; subst; apply binds_cons_2; auto |].
    destruct (solve_sound _ _ _ _ _ Hsub Hpre) as [s [Hs [Hv [Hd Heq]]]].
    { constructor; apply a_mono_typ__etvar; simpl; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto. }
    { simpl. fsd. }
    { apply (IHc X1 ltac:(fsd) X2 ltac:(fsd) G1 G2 Hsub). eapply asubst_awf; eauto.
      constructor; apply a_wf_typ__etvar; simpl; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto.
      simpl. fsd. }
    exists s. simpl in Hv, Hd, Heq |- *. rewrite Heq. tauto.
  (* inf_tapp *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
    destruct H0 as [A [? [C [? ?]]]]. exists C. split; auto. eapply d_chk_inf__inf_tapp; eauto.
    prep Hw. apply a2d_wf_typ; auto.
  (* inftapp_all *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B)))).
    { prep Hw. repeat split; auto. apply a_wf_typ_open; auto. }
    ihs (IHa_wl_red Hw'). pose proof (tenv_of _ _ _ Hw ltac:(simpl; auto) Hv Hs) as Ht.
    exists s. fin. rewrite isub_open in H0; auto. eexists. split; [|eauto].
    prep Hw. constructor; auto.
    + apply (a2d_wf_typ _ _ _ Hv Hs ltac:(wfof (typ_all A))).
    + apply a2d_wf_typ; auto.
  (* inftapp_bot *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applys cs typ_bot))) by awf_solve.
    ihs (IHa_wl_red Hw'). pose proof (tenv_of _ _ _ Hw ltac:(simpl; auto) Hv Hs) as Ht.
    exists s. fin. exists typ_bot. split; auto. constructor; auto.
    prep Hw. apply a2d_wf_typ; auto.
  (* inftapp_inter1 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_inftapp A1 B cs))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. destruct H0 as [C [? ?]]. exists C. split; auto.
    apply d_inftapp__intersection1; auto. prep Hw. apply a2d_wf_typ; auto.
  (* inftapp_inter2 *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_inftapp A2 B cs))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin. destruct H0 as [C [? ?]]. exists C. split; auto.
    apply d_inftapp__intersection2; auto. prep Hw. apply a2d_wf_typ; auto.
  (* inftapp_union *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_inftapp A1 B (conts_inftappunion A2 B cs)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
    destruct H0 as [C1 [? [C2 [? ?]]]]. exists (typ_union C1 C2). split; auto. constructor; auto.
  (* inftappunion *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_inftapp A2 B (conts_unioninftapp C1 cs)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
  (* unioninftapp *)
  - assert (Hw' : awf (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2)))) by awf_solve.
    ihs (IHa_wl_red Hw'). exists s. fin.
  (* applys *)
  - assert (Hw' := awf_applys _ _ _ _ H Hw).
    ihs (IHa_wl_red Hw'). exists s. simpl in Hv, Hd |- *. destruct Hd. repeat split; auto.
    eapply apply_conts_sound; eauto.
  (* applyd *)
  - assert (Hw' := awf_applyd _ _ _ _ _ H Hw).
    ihs (IHa_wl_red Hw'). exists s. simpl in Hv, Hd |- *. destruct Hd. repeat split; auto.
    eapply apply_contd_sound; eauto.
Qed.


(* ===================== Section K1: helpers for completeness ===================== *)

Definition Kont (O:aworklist) : Prop :=
  forall G s, awf G -> rlc s -> valid s G -> inst s G = O -> a_wl_red G.

Definition WK (O:aworklist) (w:work) : Prop :=
  forall G s w', awf (aworklist_cons_work G w') -> rlc s -> valid s G -> inst s G = O ->
    isub_work s w' = w -> a_wl_red (aworklist_cons_work G w').

Lemma valid_app_etvars : forall s E G, valid s (awl_app E G) -> valid s G.
Proof. intros. eapply valid_app_r; eauto. Qed.

Lemma kont_work : forall O w, WK O w -> Kont (aworklist_cons_work O w).
Proof.
  unfold Kont, WK; intros.
  destruct (inst_inv_work _ _ _ _ H3) as [E [G' [w' [? [? [? ?]]]]]]. subst.
  apply all_etvars_red; auto. eapply H; eauto.
  - eapply awf_app_r; eauto.
  - apply valid_app_r in H2. simpl in H2. auto.
Qed.

Lemma kont_var : forall O X b, Kont O -> Kont (aworklist_cons_var O X b).
Proof.
  unfold Kont; intros.
  destruct (inst_inv_var _ _ _ _ _ H3) as [E [G' [b' [? [? [? [? ?]]]]]]]. subst.
  apply all_etvars_red; auto. constructor. eapply H; eauto.
  - apply awf_app_r in H0. simpl in H0. tauto.
  - apply valid_app_r in H2. simpl in H2. tauto.
Qed.

Lemma all_etvars_red_self : forall G, all_etvars G -> a_wl_red G.
Proof.
  induction G; simpl; intros; try contradiction.
  - apply a_wl_red__empty.
  - destruct ab; try contradiction. apply a_wl_red__gc_var; auto.
Qed.

Lemma kont_empty : Kont aworklist_empty.
Proof. unfold Kont; intros. apply all_etvars_red_self. eapply inst_inv_empty; eauto. Qed.

(* shapes of instantiated types *)

Lemma isub_var_wf : forall G s X, valid s G -> a_wf_typ (awl_to_aenv G) (typ_var_f X) ->
  (binds X abind_etvar_empty (awl_to_aenv G) /\ exists T, lk X s = Some T /\ d_mono_typ (dwl_env (inst s G)) T) \/
  lk X s = None.
Proof.
  intros. destruct (isub_var_cases _ _ _ H H0) as [[T [? [? ?]]]|]; eauto.
Qed.

Ltac mono_contra := match goal with H : d_mono_typ _ ?T |- _ => solve [subst; inversion H] end.

Lemma isub_inv_top : forall G s A, valid s G -> a_wf_typ (awl_to_aenv G) A -> isub s A = typ_top -> A = typ_top.
Proof.
  intros. destruct A; simpl in H1; try discriminate; auto.
  destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT]; rewrite HT in H1; subst; try discriminate.
  inversion HTm.
Qed.

Lemma isub_inv_bot : forall G s A, valid s G -> a_wf_typ (awl_to_aenv G) A -> isub s A = typ_bot -> A = typ_bot.
Proof.
  intros. destruct A; simpl in H1; try discriminate; auto.
  destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT]; rewrite HT in H1; subst; try discriminate.
  inversion HTm.
Qed.

Lemma isub_inv_all : forall G s A C, valid s G -> a_wf_typ (awl_to_aenv G) A -> isub s A = typ_all C ->
  exists A0, A = typ_all A0 /\ isub s A0 = C.
Proof.
  intros. destruct A; simpl in H1; try discriminate.
  - destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT]; rewrite HT in H1; subst; try discriminate.
    inversion HTm.
  - inversion H1; subst. eauto.
Qed.

Lemma isub_inv_union : forall G s A C1 C2, valid s G -> a_wf_typ (awl_to_aenv G) A -> isub s A = typ_union C1 C2 ->
  exists A1 A2, A = typ_union A1 A2 /\ isub s A1 = C1 /\ isub s A2 = C2.
Proof.
  intros. destruct A; simpl in H1; try discriminate.
  - destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT]; rewrite HT in H1; subst; try discriminate.
    inversion HTm.
  - inversion H1; subst. eauto.
Qed.

Lemma isub_inv_inter : forall G s A C1 C2, valid s G -> a_wf_typ (awl_to_aenv G) A -> isub s A = typ_intersection C1 C2 ->
  exists A1 A2, A = typ_intersection A1 A2 /\ isub s A1 = C1 /\ isub s A2 = C2.
Proof.
  intros. destruct A; simpl in H1; try discriminate.
  - destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT]; rewrite HT in H1; subst; try discriminate.
    inversion HTm.
  - inversion H1; subst. eauto.
Qed.

(* A is either an existential variable (instantiated by a monotype), or has the same head as its instance *)
Lemma isub_inv_etvar_or : forall G s A, valid s G -> a_wf_typ (awl_to_aenv G) A ->
  (exists X, A = typ_var_f X /\ binds X abind_etvar_empty (awl_to_aenv G) /\
     d_mono_typ (dwl_env (inst s G)) (isub s A)) \/
  (forall X, A = typ_var_f X -> lk X s = None).
Proof.
  intros. destruct A; try solve [right; intros; discriminate].
  destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT].
  - left. exists X. simpl. rewrite HT. auto.
  - right. intros. inversion H1; subst; auto.
Qed.

Lemma isub_inv_arrow : forall G s A C1 C2, valid s G -> a_wf_typ (awl_to_aenv G) A -> isub s A = typ_arrow C1 C2 ->
  (exists A1 A2, A = typ_arrow A1 A2 /\ isub s A1 = C1 /\ isub s A2 = C2) \/
  (exists X, A = typ_var_f X /\ binds X abind_etvar_empty (awl_to_aenv G) /\ d_mono_typ (dwl_env (inst s G)) (typ_arrow C1 C2)).
Proof.
  intros. destruct A; simpl in H1; try discriminate.
  - destruct (isub_var_wf _ _ _ H H0) as [[? [T [HT HTm]]]|HT]; rewrite HT in H1; subst; try discriminate.
    right. eauto.
  - left. inversion H1; subst. eauto.
Qed.

Lemma a_mono_typ_dec : forall E A, a_mono_typ E A \/ ~ a_mono_typ E A.
Proof.
  induction A; try solve [right; intro H; inversion H]; try solve [left; constructor].
  - destruct (binds_dec _ X abind_tvar_empty E abind_eq_dec); [left; constructor; auto|].
    destruct (binds_dec _ X abind_etvar_empty E abind_eq_dec); [left; apply a_mono_typ__etvar; auto|].
    right. intro H. inversion H; subst; auto.
  - destruct IHA1; [|right; intro H0; inversion H0; auto].
    destruct IHA2; [left; constructor; auto|right; intro H1; inversion H1; auto].
Qed.

(* solving an existential variable in completeness *)
Lemma solve_complete : forall G s X B, awf G -> rlc s -> valid s G ->
  binds X abind_etvar_empty (awl_to_aenv G) -> a_mono_typ (awl_to_aenv G) B ->
  X `notin` ftvar_in_typ B -> isub s (typ_var_f X) = isub s B -> Kont (inst s G) ->
  exists G1 G2, aworklist_subst G X B G1 G2 /\ a_wl_red (awl_app (subst_typ_in_aworklist B X G2) G1).
Proof.
  intros G s X B Hw Hs Hv HX HB HXB Heq HK.
  pose proof (awf_uniq _ Hw) as Hu.
  destruct (binds_decomp _ _ _ HX) as [Ga [Gb ?]]. subst.
  pose proof (valid_app_r _ _ _ Hv) as Hvb. simpl in Hvb. destruct Hvb as [Hvb [T [HT HTm]]].
  assert (HXT : isub s B = T) by (rewrite <- Heq; simpl; rewrite HT; auto).
  assert (Hcond : forall Y b, Y `in` ftvar_in_typ B -> binds Y b (awl_to_aenv Ga) -> b = abind_tvar_empty \/ b = abind_stvar_empty -> False).
  { intros Y b HY Hb Hbk.
    assert (Hb' : binds Y b (awl_to_aenv (awl_app Ga (aworklist_cons_var Gb X abind_etvar_empty))))
      by (rewrite aenv_app; apply binds_app_2; auto).
    assert (lk Y s = None) by (destruct Hbk; subst; [exact (valid_tvar _ _ _ Hv Hb') | exact (valid_stvar _ _ _ Hv Hb')]).
    pose proof (ftv_isub_keep _ _ _ HY H). rewrite HXT in H0.
    apply d_mono_typ_ftv in HTm. pose proof (dwl_dom Gb s).
    rewrite aenv_app in Hu. simpl in Hu. apply binds_In in Hb.
    assert (Y `in` dom (awl_to_aenv Gb)) by fsetdec. solve_uniq. }
  destruct (asubst_exists (awl_len Ga) Ga Gb X B) as [G1 [G2 Hsub]]; auto.
  - intros. eapply Hcond; eauto.
  - intros. eapply Hcond; eauto.
  - exists G1, G2. split; auto. eapply HK; eauto.
    + eapply asubst_awf; eauto using a_mono_typ_wf.
    + eapply asubst_valid; eauto.
    + eapply asubst_inst; eauto.
Qed.

Lemma mono_occurs : forall s X B, isub s (typ_var_f X) = isub s B -> B <> typ_var_f X -> X `notin` ftvar_in_typ B.
Proof.
  intros. intro. pose proof (tsize_isub_var s B X H1 H0). rewrite H in H2. lia.
Qed.


(* ===================== Section K2: completeness of subtyping ===================== *)

Lemma wk_sub : forall O A' B',
  (forall G s a b, awf (aworklist_cons_work G (work_sub a b)) -> rlc s -> valid s G -> inst s G = O ->
     isub s a = A' -> isub s b = B' -> a_wl_red (aworklist_cons_work G (work_sub a b))) ->
  WK O (work_sub A' B').
Proof. unfold WK; intros. destruct w'; simpl in H4; try discriminate. inversion H4; subst. eauto. Qed.

Lemma etvar_left : forall G s X b, awf (aworklist_cons_work G (work_sub (typ_var_f X) b)) -> rlc s -> valid s G ->
  binds X abind_etvar_empty (awl_to_aenv G) -> d_mono_typ (dwl_env (inst s G)) (isub s b) ->
  isub s (typ_var_f X) = isub s b -> Kont (inst s G) -> a_wl_red (aworklist_cons_work G (work_sub (typ_var_f X) b)).
Proof.
  intros. assert (HwG : awf G) by (simpl in H; tauto).
  assert (Hwb : a_wf_typ (awl_to_aenv G) b) by (simpl in H; tauto).
  pose proof (d2a_mono_typ _ _ _ H1 Hwb H3) as Hm.
  destruct (typ_eq_dec b (typ_var_f X)); subst.
  - apply a_wl_red__sub_tvar. eapply H5; eauto.
  - pose proof (mono_occurs _ _ _ H4 n) as Ho.
    destruct (solve_complete G s X b HwG H0 H1 H2 Hm Ho H4 H5) as [G1 [G2 [? ?]]].
    eapply a_wl_red__sub_etvarmono2; eauto.
Qed.

Lemma etvar_right : forall G s X a, awf (aworklist_cons_work G (work_sub a (typ_var_f X))) -> rlc s -> valid s G ->
  binds X abind_etvar_empty (awl_to_aenv G) -> d_mono_typ (dwl_env (inst s G)) (isub s a) ->
  isub s (typ_var_f X) = isub s a -> Kont (inst s G) -> a_wl_red (aworklist_cons_work G (work_sub a (typ_var_f X))).
Proof.
  intros. assert (HwG : awf G) by (simpl in H; tauto).
  assert (Hwa : a_wf_typ (awl_to_aenv G) a) by (simpl in H; tauto).
  pose proof (d2a_mono_typ _ _ _ H1 Hwa H3) as Hm.
  destruct (typ_eq_dec a (typ_var_f X)); subst.
  - apply a_wl_red__sub_tvar. eapply H5; eauto.
  - pose proof (mono_occurs _ _ _ H4 n) as Ho.
    destruct (solve_complete G s X a HwG H0 H1 H2 Hm Ho H4 H5) as [G1 [G2 [? ?]]].
    eapply a_wl_red__sub_etvarmono1; eauto.
Qed.

Lemma valid_two : forall G s X1 X2 T1 T2, awf G -> valid s G ->
  X1 `notin` dom (awl_to_aenv G) -> X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  d_mono_typ (dwl_env (inst s G)) T1 -> d_mono_typ (dwl_env (inst s G)) T2 ->
  valid ((X1,T1)::(X2,T2)::s) (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) /\
  inst ((X1,T1)::(X2,T2)::s) G = inst s G /\ agree (dom (awl_to_aenv G)) ((X1,T1)::(X2,T2)::s) s.
Proof.
  intros.
  assert (Hag : agree (dom (awl_to_aenv G)) ((X1,T1)::(X2,T2)::s) s).
  { unfold agree; intros. simpl. repeat dif; subst; try fsetdec; auto. }
  assert (Hi : inst ((X1,T1)::(X2,T2)::s) G = inst s G) by (apply inst_agree; auto).
  repeat split; auto.
  - eapply valid_agree; eauto using agree_sym.
  - exists T1. simpl. dif; [|congruence]. rewrite Hi. auto.
  - exists T2. simpl. dif; [subst; fsetdec|]. dif; [|congruence]. rewrite Hi. auto.
Qed.

Lemma asubst_all : forall Gp X A G1 G2 s, aworklist_subst Gp X A G1 G2 -> awf Gp -> valid s Gp ->
  isub s (typ_var_f X) = isub s A -> a_wf_typ (awl_to_aenv Gp) A -> X `notin` ftvar_in_typ A ->
  awf (awl_app (subst_typ_in_aworklist A X G2) G1) /\ valid s (awl_app (subst_typ_in_aworklist A X G2) G1) /\
  inst s (awl_app (subst_typ_in_aworklist A X G2) G1) = inst s Gp.
Proof.
  intros. repeat split.
  - eapply asubst_awf; eauto.
  - eapply asubst_valid; eauto using awf_uniq.
  - eapply asubst_inst; eauto.
Qed.

Lemma subst_var_same : forall T X, subst_typ_in_typ T X (typ_var_f X) = T.
Proof. intros. simpl. dif; congruence. Qed.

Lemma rlc_two : forall s X1 X2 T1 T2 P, rlc s -> d_mono_typ P T1 -> d_mono_typ P T2 -> rlc ((X1,T1)::(X2,T2)::s).
Proof. intros. apply rlc_cons; [apply rlc_cons|]; eauto using d_mono_typ_lc. Qed.

Lemma isub_two_1 : forall s X1 X2 T1 T2, isub ((X1,T1)::(X2,T2)::s) (typ_var_f X1) = T1.
Proof. intros. simpl. dif; congruence. Qed.

Lemma isub_two_2 : forall s X1 X2 T1 T2, X2 <> X1 -> isub ((X1,T1)::(X2,T2)::s) (typ_var_f X2) = T2.
Proof. intros. simpl. dif; [congruence|]. dif; congruence. Qed.

Lemma split_etvar : forall G s X T1 T2 w X1 X2 G1 G2,
  awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) w) ->
  rlc s -> valid s G -> binds X abind_etvar_empty (awl_to_aenv G) ->
  isub s (typ_var_f X) = typ_arrow T1 T2 ->
  d_mono_typ (dwl_env (inst s G)) T1 -> d_mono_typ (dwl_env (inst s G)) T2 ->
  X1 `notin` dom (awl_to_aenv G) -> X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) w)
    X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
  exists R, awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1 =
            aworklist_cons_work R (subst_typ_in_work (typ_arrow (typ_var_f X1) (typ_var_f X2)) X w) /\
    awf (aworklist_cons_work R (subst_typ_in_work (typ_arrow (typ_var_f X1) (typ_var_f X2)) X w)) /\
    valid ((X1,T1)::(X2,T2)::s) R /\ inst ((X1,T1)::(X2,T2)::s) R = inst s G /\
    rlc ((X1,T1)::(X2,T2)::s) /\
    (forall C, ftvar_in_typ C [<=] dom (awl_to_aenv G) ->
       isub ((X1,T1)::(X2,T2)::s) (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C) = isub s C) /\
    (forall cd, ftv_contd cd [<=] dom (awl_to_aenv G) ->
       isub_contd ((X1,T1)::(X2,T2)::s) (subst_typ_in_contd (typ_arrow (typ_var_f X1) (typ_var_f X2)) X cd) = isub_contd s cd) /\
    isub ((X1,T1)::(X2,T2)::s) (typ_var_f X) = isub ((X1,T1)::(X2,T2)::s) (typ_arrow (typ_var_f X1) (typ_var_f X2)) /\
    agree (dom (awl_to_aenv G)) ((X1,T1)::(X2,T2)::s) s.
Proof.
  intros G s X T1 T2 w X1 X2 G1 G2 Hpre Hs Hv HX HXT HT1 HT2 HX1 HX2 Hsub.
  assert (HwG : awf G) by (simpl in Hpre; tauto).
  destruct (valid_two G s X1 X2 T1 T2 HwG Hv HX1 HX2 HT1 HT2) as [Hv2 [Hi2 Hag2]].
  assert (HXd : X `in` dom (awl_to_aenv G)) by (eapply binds_In; eauto).
  assert (HXs : isub ((X1,T1)::(X2,T2)::s) (typ_var_f X) =
                isub ((X1,T1)::(X2,T2)::s) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { rewrite (isub_agree (typ_var_f X) _ s) by (eapply agree_sub; [|eauto]; simpl; fsetdec).
    rewrite HXT.
    change (isub ((X1,T1)::(X2,T2)::s) (typ_arrow (typ_var_f X1) (typ_var_f X2))) with
      (typ_arrow (isub ((X1,T1)::(X2,T2)::s) (typ_var_f X1)) (isub ((X1,T1)::(X2,T2)::s) (typ_var_f X2))).
    rewrite isub_two_1, isub_two_2; auto; fsetdec. }
  destruct (asubst_all _ _ _ _ _ ((X1,T1)::(X2,T2)::s) Hsub Hpre) as [HwR [HvR HiR]]; auto.
  { simpl. constructor; [apply a_wf_typ__etvar; apply binds_cons; apply binds_cons_2|apply a_wf_typ__etvar; apply binds_cons_2]; auto. }
  { simpl. fsetdec. }
  destruct (asubst_inv_work _ _ _ _ _ _ Hsub) as [G2' [? Hsub']]. subst G2.
  exists (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2') G1).
  split; [reflexivity|]. split; [exact HwR|]. split; [exact HvR|].
  split. { simpl in HiR. inversion HiR. rewrite H0. auto. }
  split. { apply rlc_two with (P := dwl_env (inst s G)); auto. }
  split.
  - intros. rewrite isub_subst; auto. apply isub_agree. eapply agree_sub; eauto.
  - split; [|split; auto].
    intros. rewrite (proj2 (isub_conts_contd_subst _ _ _ HXs)). apply isub_contd_agree. eapply agree_sub; eauto.
Qed.

Ltac kill_if := repeat (match goal with
  | H : context [if ?d then _ else _] |- _ => destruct d; [|congruence]
  | |- context [if ?d then _ else _] => destruct d; [|congruence] end).

Ltac getwf := match goal with Hw : awf (aworklist_cons_work ?G (work_sub ?a ?b)) |- _ =>
  assert (HwG : awf G) by (simpl in Hw; tauto);
  assert (Hwa : a_wf_typ (awl_to_aenv G) a) by (simpl in Hw; tauto);
  assert (Hwb : a_wf_typ (awl_to_aenv G) b) by (simpl in Hw; tauto) end.

Lemma sub_complete_gen : forall P A' B', d_sub P A' B' -> forall O G s a b, P = dwl_env O -> Kont O ->
  awf (aworklist_cons_work G (work_sub a b)) -> rlc s -> valid s G -> inst s G = O ->
  isub s a = A' -> isub s b = B' -> a_wl_red (aworklist_cons_work G (work_sub a b)).
Proof.
  induction 1; intros O G s a b HP HK Hw Hs Hv HO Ha Hb; subst Ψ; getwf;
    assert (HK' : Kont (inst s G)) by (rewrite HO; auto).
  (* top *)
  - apply (isub_inv_top _ _ _ Hv Hwb) in Hb. subst. apply a_wl_red__sub_top. eapply HK; eauto.
  (* bot *)
  - apply (isub_inv_bot _ _ _ Hv Hwa) in Ha. subst. apply a_wl_red__sub_bot. eapply HK; eauto.
  (* unit *)
  - destruct (isub_inv_etvar_or _ _ _ Hv Hwa) as [[X [-> [HX HXm]]]|Hna].
    { apply etvar_left with (s := s); auto. rewrite Hb. constructor. congruence. }
    destruct (isub_inv_etvar_or _ _ _ Hv Hwb) as [[Y [-> [HY HYm]]]|Hnb].
    { apply etvar_right with (s := s); auto. rewrite Ha. constructor. congruence. }
    destruct a; simpl in Ha; try discriminate; [|rewrite (Hna X) in Ha; auto; discriminate].
    destruct b; simpl in Hb; try discriminate; [|rewrite (Hnb X) in Hb; auto; discriminate].
    apply a_wl_red__sub_unit. eapply HK; eauto.
  (* tvar *)
  - destruct (isub_inv_etvar_or _ _ _ Hv Hwa) as [[X0 [-> [HX HXm]]]|Hna].
    { apply etvar_left with (s := s); auto; congruence. }
    destruct (isub_inv_etvar_or _ _ _ Hv Hwb) as [[Y [-> [HY HYm]]]|Hnb].
    { apply etvar_right with (s := s); auto; congruence. }
    destruct a; simpl in Ha; try discriminate. rewrite (Hna X0) in Ha; auto. inversion Ha; subst.
    destruct b; simpl in Hb; try discriminate. rewrite (Hnb X0) in Hb; auto. inversion Hb; subst.
    apply a_wl_red__sub_tvar. eapply HK; eauto.
  (* arrow *)
  - assert (AA : forall G s a1 a2 b1 b2, awf (aworklist_cons_work G (work_sub (typ_arrow a1 a2) (typ_arrow b1 b2))) ->
              rlc s -> valid s G -> inst s G = O -> isub s a1 = A1 -> isub s a2 = A2 -> isub s b1 = B1 -> isub s b2 = B2 ->
              a_wl_red (aworklist_cons_work G (work_sub (typ_arrow a1 a2) (typ_arrow b1 b2)))).
    { intros. apply a_wl_red__subarrow.
      eapply IHd_sub2 with (O := aworklist_cons_work O (work_sub B1 A1)); eauto.
      - apply kont_work. apply wk_sub. intros. eapply IHd_sub1; eauto.
      - awf_solve.
      - simpl. f_equal; auto. congruence. }
    assert (Hsa : dwl_env O ⊢ typ_arrow A1 A2 <: typ_arrow B1 B2) by (apply d_sub__arrow; auto).
    rewrite <- HO in Hsa.
    clear IHd_sub1 IHd_sub2.
    destruct (isub_inv_arrow _ _ _ _ _ Hv Hwa Ha) as [[a1 [a2 [-> [Ha1 Ha2]]]]|[X [-> [HX HXm]]]].
    + destruct (isub_inv_arrow _ _ _ _ _ Hv Hwb Hb) as [[b1 [b2 [-> [Hb1 Hb2]]]]|[Y [-> [HY HYm]]]].
      * eapply AA; eauto.
      * destruct (a_mono_typ_dec (awl_to_aenv G) (typ_arrow a1 a2)) as [Ham|Ham].
        { pose proof (a2d_mono_typ _ _ _ Hv Ham) as Hdm. rewrite Ha in Hdm.
          apply etvar_right with (s := s); auto; [rewrite Ha; auto|].
          rewrite Hb, Ha. symmetry. eapply d_mono_sub_eq; eauto. }
        inversion HYm; subst.
        apply a_wl_red__sub_arrow2 with (L := dom (awl_to_aenv G) `union` singleton Y); auto.
        intros X1 HX1 X2 HX2 G1 G2 Hsub.
        assert (Hpre := awf_etvar_arrow_sub2 _ _ _ _ X1 X2 Hw ltac:(fsetdec) ltac:(fsetdec)).
        destruct (split_etvar _ _ _ _ _ _ _ _ _ _ Hpre Hs Hv HY Hb ltac:(auto) ltac:(auto) ltac:(fsetdec) ltac:(fsetdec) Hsub)
          as [R [HR [HwR [HvR [HiR [Hs' [Hc [Hcd [HXs Hag]]]]]]]]].
        rewrite HR. simpl in HwR |- *. kill_if.
        pose proof (a_wf_typ_ftv _ _ Hwa) as Fa; simpl in Fa.
        apply AA with (s := (X1,B1)::(X2,B2)::s); auto;
        try solve [apply isub_two_1 | apply isub_two_2; fsetdec | congruence | rewrite Hc; [congruence | fsetdec]].
    + destruct (a_mono_typ_dec (awl_to_aenv G) b) as [Hbm|Hbm].
      { pose proof (a2d_mono_typ _ _ _ Hv Hbm) as Hdm.
        apply etvar_left with (s := s); auto.
        rewrite Hb, Ha. eapply d_mono_sub_eq; eauto. rewrite <- Hb. auto. }
      destruct (isub_inv_arrow _ _ _ _ _ Hv Hwb Hb) as [[b1 [b2 [-> [Hb1 Hb2]]]]|[Y [-> [HY HYm]]]];
        [| exfalso; apply Hbm; apply a_mono_typ__etvar; auto].
      inversion HXm; subst.
      apply a_wl_red__sub_arrow1 with (L := dom (awl_to_aenv G) `union` singleton X); auto.
      intros X1 HX1 X2 HX2 G1 G2 Hsub.
      assert (Hpre := awf_etvar_arrow_sub1 _ _ _ _ X1 X2 Hw ltac:(fsetdec) ltac:(fsetdec)).
      destruct (split_etvar _ _ _ _ _ _ _ _ _ _ Hpre Hs Hv HX Ha ltac:(auto) ltac:(auto) ltac:(fsetdec) ltac:(fsetdec) Hsub)
        as [R [HR [HwR [HvR [HiR [Hs' [Hc [Hcd [HXs Hag]]]]]]]]].
      rewrite HR. simpl in HwR |- *. kill_if.
      pose proof (a_wf_typ_ftv _ _ Hwb) as Fb; simpl in Fb.
      apply AA with (s := (X1,A1)::(X2,A2)::s); auto;
      try solve [apply isub_two_1 | apply isub_two_2; fsetdec | congruence | rewrite Hc; [congruence | fsetdec]].
  (* all *)
  - destruct (isub_inv_all _ _ _ _ Hv Hwa Ha) as [a0 [-> Ha0]].
    destruct (isub_inv_all _ _ _ _ Hv Hwb Hb) as [b0 [-> Hb0]].
    apply a_wl_red__sub_all with (L := L `union` dom (awl_to_aenv G) `union` dom s). intros X HX.
    eapply H2 with (O := aworklist_cons_var O X abind_stvar_empty) (s := s); try fsetdec;
      try solve [reflexivity]; try solve [apply kont_var; auto]; try solve [apply awf_sub_all; auto; fsetdec];
      try solve [simpl; split; auto; apply lk_dom; fsetdec]; try solve [simpl; congruence];
      try solve [rewrite isub_open_var; auto using lk_dom; congruence]; auto.
  (* alll *)
  - destruct (isub_inv_all _ _ _ _ Hv Hwa Ha) as [a0 [-> Ha0]].
    apply a_wl_red__sub_alll with (L := dom (awl_to_aenv G) `union` dom s).
    { apply d2a_wneq_all with (s := s); auto. congruence. }
    intros X HX.
    assert (Hag : agree (dom (awl_to_aenv G)) ((X,T)::s) s) by (apply agree_cons; fsetdec).
    pose proof (a_wf_typ_ftv _ _ Hwa) as Fa; simpl in Fa.
    pose proof (a_wf_typ_ftv _ _ Hwb) as Fb.
    eapply IHd_sub with (O := O) (s := (X,T)::s);
      try solve [eauto]; try solve [apply awf_sub_alll; auto; fsetdec];
      try solve [apply rlc_cons; eauto using d_mono_typ_lc];
      try solve [simpl; split; [eapply valid_agree; eauto using agree_sym| exists T; split; [dif; congruence| rewrite (inst_agree _ _ _ HwG Hag); rewrite HO; auto]]];
      try solve [simpl; rewrite (inst_agree _ _ _ HwG Hag); auto];
      try solve [rewrite isub_open; [|apply rlc_cons; eauto using d_mono_typ_lc]; simpl; dif; [|congruence];
                 rewrite (isub_agree a0 _ s); [congruence| eapply agree_sub; eauto]];
      try solve [rewrite (isub_agree b _ s); auto; eapply agree_sub; eauto].
  (* intersection1 *)
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwb Hb) as [b1 [b2 [-> [Hb1 Hb2]]]].
    apply a_wl_red__sub_intersection1.
    eapply IHd_sub2 with (O := aworklist_cons_work O (work_sub A B1)); eauto.
    + apply kont_work. apply wk_sub. intros. eapply IHd_sub1; eauto.
    + awf_solve.
    + simpl. f_equal; auto. congruence.
  (* intersection2 *)
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__sub_intersection2. eapply IHd_sub; eauto. awf_solve.
  (* intersection3 *)
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__sub_intersection3. eapply IHd_sub; eauto. awf_solve.
  (* union1 *)
  - destruct (isub_inv_union _ _ _ _ _ Hv Hwb Hb) as [b1 [b2 [-> [Hb1 Hb2]]]].
    apply a_wl_red__sub_union1. eapply IHd_sub; eauto. awf_solve.
  (* union2 *)
  - destruct (isub_inv_union _ _ _ _ _ Hv Hwb Hb) as [b1 [b2 [-> [Hb1 Hb2]]]].
    apply a_wl_red__sub_union2. eapply IHd_sub; eauto. awf_solve.
  (* union3 *)
  - destruct (isub_inv_union _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__sub_union3.
    eapply IHd_sub2 with (O := aworklist_cons_work O (work_sub A1 B)); eauto.
    + apply kont_work. apply wk_sub. intros. eapply IHd_sub1; eauto.
    + awf_solve.
    + simpl. f_equal; auto. congruence.
Qed.

Lemma sub_complete : forall P A B, d_sub P A B -> forall O, P = dwl_env O -> Kont O -> WK O (work_sub A B).
Proof. intros. apply wk_sub. intros. eapply sub_complete_gen; eauto. Qed.


(* ===================== Section K3: completeness of inference ===================== *)

Ltac winv H := match type of H with
  | isub_work _ ?w = _ => destruct w; simpl in H; try discriminate; first [injection H; clear H; intros | clear H]
  | isub_contd _ ?c = _ => destruct c; simpl in H; try discriminate; first [injection H; clear H; intros | clear H]
  | isub_conts _ ?c = _ => destruct c; simpl in H; try discriminate; first [injection H; clear H; intros | clear H]
  | isub_exp _ ?e = _ => destruct e; simpl in H; try discriminate; first [injection H; clear H; intros | clear H]
  end.

Ltac not_isub r := tryif is_var r then fail else
  tryif (match r with isub _ _ => idtac | isub_contd _ _ => idtac | isub_conts _ _ => idtac
                    | isub_exp _ _ => idtac | isub_work _ _ => idtac end) then fail else idtac.

Ltac clear_ifs := repeat match goal with
  | |- context [if ?d then _ else _] => destruct d; [first [subst; fsetdec | congruence] | try congruence]
  | H : context [if ?d then _ else _] |- _ => destruct d; [first [subst; fsetdec | congruence] | try congruence]
  end.

Ltac winv_all := repeat match goal with
  | H : isub_work _ ?c = ?r |- _ => is_var c; not_isub r; winv H
  | H : isub_contd _ ?c = ?r |- _ => is_var c; not_isub r; winv H
  | H : isub_conts _ ?c = ?r |- _ => is_var c; not_isub r; winv H
  | H : isub_exp _ ?c = ?r |- _ => is_var c; not_isub r; winv H
  end.

Lemma infabs_complete_gen : forall P A' B' C', d_infabs P A' B' C' -> forall O cdd, P = dwl_env O ->
  WK O (work_applyd cdd B' C') -> forall G s a cd, awf (aworklist_cons_work G (work_infabs a cd)) ->
  rlc s -> valid s G -> inst s G = O -> isub s a = A' -> isub_contd s cd = cdd ->
  a_wl_red (aworklist_cons_work G (work_infabs a cd)).
Proof.
  induction 1; intros O cdd HP HW G s a cd Hw Hs Hv HO Ha Hcd; subst Ψ;
    assert (HwG : awf G) by (simpl in Hw; tauto);
    assert (Hwa : a_wf_typ (awl_to_aenv G) a) by (simpl in Hw; tauto).
  (* bot *)
  - apply (isub_inv_bot _ _ _ Hv Hwa) in Ha. subst.
    apply a_wl_red__infabs_bot. apply a_wl_red__infabs_arr.
    eapply HW; eauto. awf_solve.
  (* arr *)
  - destruct (isub_inv_arrow _ _ _ _ _ Hv Hwa Ha) as [[a1 [a2 [-> [Ha1 Ha2]]]]|[X [-> [HX HXm]]]].
    + apply a_wl_red__infabs_arr. eapply HW; eauto. awf_solve. simpl. congruence.
    + inversion HXm; subst.
      apply a_wl_red__infabs_etvar with (L := dom (awl_to_aenv G) `union` singleton X); auto.
      intros X1 HX1 X2 HX2 G1 G2 Hsub.
      assert (Hpre := awf_infabs_etvar _ _ _ X1 X2 Hw ltac:(fsetdec) ltac:(fsetdec)).
      destruct (split_etvar _ _ _ _ _ _ _ _ _ _ Hpre Hs Hv HX Ha ltac:(auto) ltac:(auto) ltac:(fsetdec) ltac:(fsetdec) Hsub)
        as [R [HR [HwR [HvR [HiR [Hs' [Hc [Hcd [HXs Hag]]]]]]]]].
      assert (Fc : ftv_contd cd [<=] dom (awl_to_aenv G)) by (simpl in Hw; destruct Hw as [_ [[_ Hw] _]]; apply wf_conts_ftv in Hw; auto).
      rewrite HR. simpl in HwR |- *. clear_ifs.
      apply a_wl_red__infabs_arr. eapply HW with (s := (X1,A)::(X2,B)::s); eauto;
        try solve [awf_solve]; try solve [congruence];
        try solve [cbn [isub_work]; f_equal; [apply Hcd; auto | apply isub_two_1 | apply isub_two_2; fsetdec]].
  (* all *)
  - destruct (isub_inv_all _ _ _ _ Hv Hwa Ha) as [a0 [-> Ha0]].
    pose proof (a_wf_typ_ftv _ _ Hwa) as Fa; simpl in Fa.
    assert (Fc : ftv_contd cd [<=] dom (awl_to_aenv G)) by (simpl in Hw; destruct Hw as [_ [[_ Hw] _]]; apply wf_conts_ftv in Hw; auto).
    apply a_wl_red__infabs_all with (L := dom (awl_to_aenv G) `union` dom s). intros X HX.
    assert (Hag : agree (dom (awl_to_aenv G)) ((X,T)::s) s) by (apply agree_cons; fsetdec).
    eapply IHd_infabs with (O := O) (s := (X,T)::s);
      try solve [eauto]; try solve [apply awf_infabs_all; auto; fsetdec];
      try solve [apply rlc_cons; eauto using d_mono_typ_lc];
      try solve [simpl; split; [eapply valid_agree; eauto using agree_sym| exists T; split; [dif; congruence| rewrite (inst_agree _ _ _ HwG Hag); rewrite HO; auto]]];
      try solve [simpl; rewrite (inst_agree _ _ _ HwG Hag); auto];
      try solve [rewrite isub_open; [|apply rlc_cons; eauto using d_mono_typ_lc]; simpl; dif; [|congruence];
                 rewrite (isub_agree a0 _ s); [congruence| eapply agree_sub; eauto]];
      try solve [rewrite (isub_contd_agree cd _ s); auto; eapply agree_sub; eauto].
  (* inter1 *)
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__infabs_inter1. eapply IHd_infabs; eauto. awf_solve.
  (* inter2 *)
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__infabs_inter2. eapply IHd_infabs; eauto. awf_solve.
  (* union *)
  - destruct (isub_inv_union _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__infabs_union.
    eapply IHd_infabs1 with (cdd := contd_infabsunion A2 cdd); eauto; [|awf_solve|simpl; congruence].
    unfold WK. intros G' s' w' Hw' Hs' Hv' HO' Hwk. winv_all.
    eapply a_wl_red__applyd; [apply apply_contd__infabsunion|].
    apply a_wl_red__infabsunion.
    eapply IHd_infabs2 with (cdd := contd_unioninfabs B1 C1 cdd); eauto; [|awf_solve|simpl; congruence].
    unfold WK. intros G'' s'' w'' Hw'' Hs'' Hv'' HO'' Hwk. winv_all.
    eapply a_wl_red__applyd; [apply apply_contd__unioninfabs|].
    apply a_wl_red__unioninfabs.
    eapply HW; eauto. awf_solve. simpl. congruence.
Qed.

Lemma inftapp_complete_gen : forall P A' B' C', d_inftapp P A' B' C' -> forall O csd, P = dwl_env O ->
  WK O (work_applys csd C') -> forall G s a b cs, awf (aworklist_cons_work G (work_inftapp a b cs)) ->
  rlc s -> valid s G -> inst s G = O -> isub s a = A' -> isub s b = B' -> isub_conts s cs = csd ->
  a_wl_red (aworklist_cons_work G (work_inftapp a b cs)).
Proof.
  induction 1; intros O csd HP HW G s a b cs Hw Hs Hv HO Ha Hb Hcs; subst Ψ;
    assert (HwG : awf G) by (simpl in Hw; tauto);
    assert (Hwa : a_wf_typ (awl_to_aenv G) a) by (simpl in Hw; tauto).
  - apply (isub_inv_bot _ _ _ Hv Hwa) in Ha. subst.
    apply a_wl_red__inftapp_bot. eapply HW; eauto. awf_solve.
  - destruct (isub_inv_all _ _ _ _ Hv Hwa Ha) as [a0 [-> Ha0]].
    apply a_wl_red__inftapp_all. eapply HW; eauto.
    + awf_solve. apply a_wf_typ_open; auto.
    + simpl. rewrite isub_open; auto. congruence.
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__inftapp_inter1. eapply IHd_inftapp; eauto. awf_solve.
  - destruct (isub_inv_inter _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__inftapp_inter2. eapply IHd_inftapp; eauto. awf_solve.
  - destruct (isub_inv_union _ _ _ _ _ Hv Hwa Ha) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__inftapp_union.
    eapply IHd_inftapp1 with (csd := conts_inftappunion A2 B csd); eauto; [|awf_solve|simpl; congruence].
    unfold WK. intros G' s' w' Hw' Hs' Hv' HO' Hwk. winv_all.
    eapply a_wl_red__applys; [apply apply_conts__inftappunion|].
    apply a_wl_red__inftappunion.
    eapply IHd_inftapp2 with (csd := conts_unioninftapp C1 csd); eauto; [|awf_solve|simpl; congruence].
    unfold WK. intros G'' s'' w'' Hw'' Hs'' Hv'' HO'' Hwk. winv_all.
    eapply a_wl_red__applys; [apply apply_conts__unioninftapp|].
    apply a_wl_red__unioninftapp.
    eapply HW; eauto. awf_solve. simpl. congruence.
Qed.

Lemma split_etvar_x : forall G s X T1 T2 w x X1 X2 G1 G2,
  awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) w) ->
  rlc s -> valid s G -> binds X abind_etvar_empty (awl_to_aenv G) ->
  isub s (typ_var_f X) = typ_arrow T1 T2 ->
  d_mono_typ (dwl_env (inst s G)) T1 -> d_mono_typ (dwl_env (inst s G)) T2 ->
  X1 `notin` dom (awl_to_aenv G) -> X2 `notin` dom (awl_to_aenv G) `union` singleton X1 ->
  x `notin` dom s `union` singleton X1 `union` singleton X2 ->
  aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) w)
    X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
  exists R, awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1 =
            aworklist_cons_work (aworklist_cons_var R x (abind_var_typ (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X1))))
               (subst_typ_in_work (typ_arrow (typ_var_f X1) (typ_var_f X2)) X w) /\
    awf (aworklist_cons_work (aworklist_cons_var R x (abind_var_typ (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X1))))
               (subst_typ_in_work (typ_arrow (typ_var_f X1) (typ_var_f X2)) X w)) /\
    valid ((X1,T1)::(X2,T2)::s) R /\ lk x ((X1,T1)::(X2,T2)::s) = None /\
    inst ((X1,T1)::(X2,T2)::s) R = inst s G /\
    rlc ((X1,T1)::(X2,T2)::s) /\
    isub ((X1,T1)::(X2,T2)::s) (typ_var_f X) = isub ((X1,T1)::(X2,T2)::s) (typ_arrow (typ_var_f X1) (typ_var_f X2)) /\
    agree (dom (awl_to_aenv G)) ((X1,T1)::(X2,T2)::s) s.
Proof.
  intros G s X T1 T2 w x X1 X2 G1 G2 Hpre Hs Hv HX HXT HT1 HT2 HX1 HX2 Hx Hsub.
  assert (HwG : awf G) by (simpl in Hpre; tauto).
  destruct (valid_two G s X1 X2 T1 T2 HwG Hv HX1 HX2 HT1 HT2) as [Hv2 [Hi2 Hag2]].
  assert (HXd : X `in` dom (awl_to_aenv G)) by (eapply binds_In; eauto).
  assert (Hlx : lk x ((X1,T1)::(X2,T2)::s) = None) by (apply lk_dom; simpl; fsd).
  assert (HXs : isub ((X1,T1)::(X2,T2)::s) (typ_var_f X) =
                isub ((X1,T1)::(X2,T2)::s) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { rewrite (isub_agree (typ_var_f X) _ s) by (eapply agree_sub; [|eauto]; simpl; fsd).
    rewrite HXT.
    change (isub ((X1,T1)::(X2,T2)::s) (typ_arrow (typ_var_f X1) (typ_var_f X2))) with
      (typ_arrow (isub ((X1,T1)::(X2,T2)::s) (typ_var_f X1)) (isub ((X1,T1)::(X2,T2)::s) (typ_var_f X2))).
    rewrite isub_two_1, isub_two_2; auto; fsd. }
  destruct (asubst_all _ _ _ _ _ ((X1,T1)::(X2,T2)::s) Hsub Hpre) as [HwR [HvR HiR]]; auto.
  { simpl. split; auto. }
  { simpl. constructor; [apply a_wf_typ__etvar; apply binds_cons; apply binds_cons; apply binds_cons_2|apply a_wf_typ__etvar; apply binds_cons; apply binds_cons_2]; auto. }
  { simpl. fsd. }
  destruct (asubst_inv_work _ _ _ _ _ _ Hsub) as [G2' [? Hsub']]. subst G2.
  destruct (asubst_inv_var _ _ _ _ _ _ _ Hsub') as [G2'' [? Hsub'']]. subst G2'.
  exists (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2'') G1).
  split; [reflexivity|]. split; [exact HwR|].
  simpl in HvR. destruct HvR as [HvR _].
  split; [exact HvR|]. split; [auto|].
  split. { simpl in HiR. inversion HiR. rewrite H0. auto. }
  split. { apply rlc_two with (P := dwl_env (inst s G)); auto. }
  split; auto.
Qed.

Lemma isub_arrow : forall s A B, isub s (typ_arrow A B) = typ_arrow (isub s A) (isub s B).
Proof. reflexivity. Qed.

Lemma awf_ftv_conts : forall G cs, wf_conts (awl_to_aenv G) cs -> ftv_conts cs [<=] dom (awl_to_aenv G).
Proof. intros. apply wf_conts_ftv; auto. Qed.

Ltac prepK := unfold WK; intros G s w' Hw Hs Hv HO Hwk; winv_all;
  assert (HwG : awf G) by (simpl in Hw; tauto).

Lemma chk_inf_complete : forall P e m A, d_chk_inf P e m A -> forall O, P = dwl_env O ->
  match m with
  | typingmode__chk => Kont O -> WK O (work_check e A)
  | typingmode__inf => forall cs, WK O (work_applys cs A) -> WK O (work_infer e cs)
  end.
Proof.
  induction 1; intros O HP; subst Ψ; simpl in *.
  (* inf_var *)
  - intros cs Hcs. prepK. subst x0.
    rewrite <- HO in H0. destruct (dwl_var _ _ _ _ H0) as [A0 [HA0 ->]].
    apply a_wl_red__inf_var with (A := A0); auto.
    eapply Hcs; eauto.
    + simpl in Hw |- *. destruct Hw as [? [[? ?] ?]]. repeat split; auto. eapply awf_binds_var; eauto.
    + simpl. congruence.
  (* inf_anno *)
  - intros cs Hcs. prepK. apply a_wl_red__inf_anno.
    unfold WK in IHd_chk_inf. eapply (IHd_chk_inf (aworklist_cons_work O (work_applys cs A))); eauto.
    + apply kont_work; auto.
    + awf_solve.
    + simpl. congruence.
    + simpl. congruence.
  (* inf_unit *)
  - intros cs Hcs. prepK. apply a_wl_red__inf_unit. eapply Hcs; eauto. awf_solve. simpl; congruence.
  (* inf_app *)
  - intros cs Hcs. prepK. apply a_wl_red__inf_app.
    eapply (IHd_chk_inf1 O eq_refl (conts_infabs (contd_infapp e2 cs))); eauto;
      [| awf_solve | simpl; congruence].
    clear dependent G. clear dependent s.
    prepK. eapply a_wl_red__applys; [apply apply_conts__infabs|].
    eapply infabs_complete_gen with (cdd := contd_infapp e2 cs); eauto; [|awf_solve|simpl; congruence].
    clear dependent G. clear dependent s.
    prepK. eapply a_wl_red__applyd; [apply apply_contd__infapp|]. apply a_wl_red__infapp.
    unfold WK in IHd_chk_inf2.
    eapply (IHd_chk_inf2 (aworklist_cons_work O (work_applys cs C))); eauto.
    + apply kont_work; auto.
    + awf_solve.
    + simpl. congruence.
    + simpl. congruence.
  (* inf_abs_mono *)
  - intros cs Hcs. prepK.
    assert (He : a_wf_exp (awl_to_aenv G) (exp_abs e0)) by (simpl in Hw; tauto).
    assert (Hcs0 : wf_conts (awl_to_aenv G) cs0) by (simpl in Hw; tauto).
    assert (Hns : no_stvar (awl_to_aenv G)) by (simpl in Hw; destruct Hw as [_ [_ [[]|?]]]; auto).
    pose proof (a_wf_exp_ftv _ _ He) as Fe. pose proof (awf_ftv_conts _ _ Hcs0) as Fc. simpl in Fe.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    assert (HmA : d_mono_typ (dwl_env O) A) by (inversion H; auto).
    assert (HmB : d_mono_typ (dwl_env O) B) by (inversion H; auto).
    apply a_wl_red__inf_abs_mono with (L := L `union` L0 `union` dom (awl_to_aenv G) `union` dom s).
    intros x Hx X1 HX1 X2 HX2.
    destruct (valid_two G s X1 X2 A B HwG Hv ltac:(fsd) ltac:(fsd) ltac:(rewrite HO; auto) ltac:(rewrite HO; auto))
      as [Hv2 [Hi2 Hag2]].
    assert (HG' : awf (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_applys cs0 (typ_arrow (typ_var_f X1) (typ_var_f X2))))).
    { simpl. repeat split; auto; try fsd.
      - apply wf_conts_weaken with (F := X2 ~ abind_etvar_empty ++ X1 ~ abind_etvar_empty); auto.
      - constructor; apply a_wf_typ__etvar; [apply binds_cons; apply binds_cons_2 | apply binds_cons_2]; auto.
      - right. repeat apply no_stvar_cons; auto; discriminate. }
    assert (Hns' : no_stvar (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_applys cs0 (typ_arrow (typ_var_f X1) (typ_var_f X2))))))
      by (simpl; repeat apply no_stvar_cons; auto; discriminate).
    assert (Hpre := HL0 _ x (typ_var_f X1) (typ_var_f X2) HG' Hns'
      ltac:(simpl; intros; repeat apply binds_cons; auto) ltac:(simpl; fsd)
      ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons; apply binds_cons_2; auto)
      ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons_2; auto)).
    unfold WK in H1.
    eapply (H1 x ltac:(fsd) (aworklist_cons_var (aworklist_cons_work O (work_applys cs (typ_arrow A B))) x (abind_var_typ A)))
      with (s := (X1,A)::(X2,B)::s); eauto.
    + apply kont_var. apply kont_work. auto.
    + apply rlc_two with (P := dwl_env O); auto.
    + split; [exact Hv2 | apply lk_dom; simpl; fsd].
    + cbn [inst isub_bind isub_work]. rewrite Hi2, HO. rewrite isub_arrow, isub_two_1, isub_two_2 by fsd.
      rewrite (isub_conts_agree cs0 _ s) by (eapply agree_sub; eauto). congruence.
    + cbn [isub_work]. rewrite isub_exp_open_exp. cbn [isub_exp]. rewrite isub_two_2 by fsd.
      rewrite (isub_exp_agree e0 _ s) by (eapply agree_sub; eauto). congruence.
  (* inf_tabs *)
  - intros cs Hcs. prepK.
    assert (He : a_wf_exp (awl_to_aenv G) (exp_tabs (exp_anno e0 A0))) by (simpl in Hw; tauto).
    assert (Hcs0 : wf_conts (awl_to_aenv G) cs0) by (simpl in Hw; tauto).
    assert (Hns : no_stvar (awl_to_aenv G)) by (simpl in Hw; destruct Hw as [_ [_ [[]|?]]]; auto).
    assert (HA : a_wf_typ (awl_to_aenv G) (typ_all A0)) by (eapply tabs_typ_wf; eauto).
    destruct (awf_tabs_gen _ _ _ He) as [L0 HL0].
    apply a_wl_red__inf_tabs with (L := L `union` L0 `union` dom (awl_to_aenv G) `union` dom s).
    intros X HX.
    assert (HG' : awf (aworklist_cons_work G (work_applys cs0 (typ_all A0)))) by (simpl; repeat split; auto).
    assert (Hpre := HL0 _ X HG' ltac:(simpl; auto) ltac:(simpl; auto) ltac:(simpl; fsd)).
    unfold WK in H1.
    eapply (H1 X ltac:(fsd) (aworklist_cons_var (aworklist_cons_work O (work_applys cs (typ_all A))) X abind_tvar_empty))
      with (s := s); eauto.
    + apply kont_var. apply kont_work. auto.
    + simpl. split; auto. apply lk_dom. fsd.
    + simpl. congruence.
    + simpl. rewrite isub_exp_open_tvar, isub_open_var; auto using lk_dom. congruence.
  (* inf_tapp *)
  - intros cs Hcs. prepK. apply a_wl_red__inf_tapp.
    eapply (IHd_chk_inf O eq_refl (conts_inftapp B cs)); eauto; [| awf_solve | simpl; congruence].
    clear dependent G. clear dependent s.
    prepK. eapply a_wl_red__applys; [apply apply_conts__inftapp|].
    eapply inftapp_complete_gen with (csd := cs); eauto. awf_solve.
  (* chk_abstop *)
  - intros HK. prepK.
    assert (He : a_wf_exp (awl_to_aenv G) (exp_abs e0)) by (simpl in Hw; tauto).
    assert (Ha : a_wf_typ (awl_to_aenv G) A) by (simpl in Hw; tauto).
    assert (Hns : no_stvar (awl_to_aenv G)) by (simpl in Hw; destruct Hw as [_ [_ [[]|?]]]; auto).
    match goal with Hq : isub s A = typ_top |- _ => apply (isub_inv_top _ _ _ Hv Ha) in Hq end. subst A.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    apply a_wl_red__chk_abstop with (L := L `union` L0 `union` dom (awl_to_aenv G) `union` dom s).
    intros x Hx.
    unfold WK in H0.
    eapply (H0 x ltac:(fsd) (aworklist_cons_var O x (abind_var_typ typ_bot))) with (s := s); eauto;
      try solve [apply kont_var; auto];
      try solve [apply HL0; auto; try constructor; fsd];
      try solve [split; auto; apply lk_dom; fsd];
      try solve [simpl; congruence];
      try solve [cbn [isub_work]; rewrite isub_exp_open_exp; simpl; congruence].
  (* chk_abs *)
  - intros HK. prepK.
    assert (He : a_wf_exp (awl_to_aenv G) (exp_abs e0)) by (simpl in Hw; tauto).
    assert (Ha : a_wf_typ (awl_to_aenv G) A) by (simpl in Hw; tauto).
    assert (Hns : no_stvar (awl_to_aenv G)) by (simpl in Hw; destruct Hw as [_ [_ [[]|?]]]; auto).
    pose proof (a_wf_exp_ftv _ _ He) as Fe. simpl in Fe.
    destruct (awf_abs_gen _ _ He) as [L0 HL0].
    unfold WK in H1.
    match goal with Hq : isub s A = typ_arrow _ _ |- _ => rename Hq into Hqa end.
    destruct (isub_inv_arrow _ _ _ _ _ Hv Ha Hqa) as [[a1 [a2 [-> [Ha1 Ha2]]]]|[X [-> [HX HXm]]]].
    + inversion Ha.
      apply a_wl_red__chk_absarrow with (L := L `union` L0 `union` dom (awl_to_aenv G) `union` dom s).
      intros x Hx.
      eapply (H1 x ltac:(fsd) (aworklist_cons_var O x (abind_var_typ A1))) with (s := s); eauto;
        try solve [apply kont_var; auto];
        try solve [apply HL0; auto; fsd];
        try solve [split; auto; apply lk_dom; fsd];
        try solve [simpl; congruence];
        try solve [cbn [isub_work]; rewrite isub_exp_open_exp; simpl; congruence].
    + assert (HmA1 : d_mono_typ (dwl_env (inst s G)) A1) by (inversion HXm; auto).
      assert (HmA2 : d_mono_typ (dwl_env (inst s G)) A2) by (inversion HXm; auto).
      apply a_wl_red__chk_absetvar with (L := L `union` L0 `union` dom (awl_to_aenv G) `union` dom s `union` singleton X); auto.
      intros x Hx X1 HX1 X2 HX2 G1 G2 Hsub.
      assert (HG' : awf (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty))
        by (apply awf_two_etvars; auto; fsd).
      assert (Hns' : no_stvar (awl_to_aenv (aworklist_cons_var (aworklist_cons_var G X1 abind_etvar_empty) X2 abind_etvar_empty)))
        by (simpl; repeat apply no_stvar_cons; auto; discriminate).
      assert (Hpre := HL0 _ x (typ_var_f X1) (typ_var_f X2) HG' Hns'
        ltac:(simpl; intros; repeat apply binds_cons; auto) ltac:(simpl; fsd)
        ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons; apply binds_cons_2; auto)
        ltac:(simpl; apply a_wf_typ__etvar; apply binds_cons_2; auto)).
      destruct (split_etvar_x _ _ _ _ _ _ _ _ _ _ _ Hpre Hs Hv HX Hqa HmA1 HmA2
                  ltac:(fsd) ltac:(fsd) ltac:(fsd) Hsub)
        as [R [HR [HwR [HvR [Hlx [HiR [Hs' [HXs Hag]]]]]]]].
      rewrite HR.
      assert (HiO : inst ((X1,A1)::(X2,A2)::s) R = O) by (rewrite <- HO; exact HiR).
      assert (Hb1 : isub ((X1,A1)::(X2,A2)::s) (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X1)) = A1)
        by (rewrite isub_subst; [apply isub_two_1 | exact HXs]).
      assert (Hb2 : isub ((X1,A1)::(X2,A2)::s) (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X2)) = A2)
        by (rewrite isub_subst; [apply isub_two_2; fsd | exact HXs]).
      assert (He2 : isub_exp ((X1,A1)::(X2,A2)::s) (subst_typ_in_exp (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (open_exp_wrt_exp e0 (exp_var_f x))) = open_exp_wrt_exp e (exp_var_f x)).
      { rewrite isub_exp_subst; [|exact HXs]. rewrite isub_exp_open_exp. cbn [isub_exp].
        rewrite (isub_exp_agree e0 _ s) by (eapply agree_sub; eauto). congruence. }
      eapply (H1 x ltac:(fsd) (aworklist_cons_var O x (abind_var_typ A1))) with (s := (X1,A1)::(X2,A2)::s); eauto;
        try solve [apply kont_var; auto];
        try solve [split; auto];
        try solve [cbn [inst isub_bind]; congruence];
        try solve [cbn [isub_work subst_typ_in_work]; congruence].
  (* chk_sub *)
  - intros HK. prepK. apply a_wl_red__chk_sub.
    eapply (IHd_chk_inf O eq_refl (conts_sub A)); eauto; try solve [awf_solve]; try solve [simpl; congruence].
    clear dependent G. clear dependent s.
    prepK. eapply a_wl_red__applys; [apply apply_conts__sub|].
    eapply sub_complete; eauto. awf_solve. simpl; congruence.
  (* chk_inter *)
  - intros HK. prepK.
    assert (Ha : a_wf_typ (awl_to_aenv G) A) by (simpl in Hw; tauto).
    match goal with Hq : isub s A = typ_intersection _ _ |- _ => rename Hq into Hqa end.
    destruct (isub_inv_inter _ _ _ _ _ Hv Ha Hqa) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__chk_inter.
    unfold WK in IHd_chk_inf2.
    eapply (IHd_chk_inf2 (aworklist_cons_work O (work_check e A1))); eauto.
    + apply kont_work. apply IHd_chk_inf1; auto.
    + awf_solve.
    + simpl. congruence.
    + simpl. congruence.
  (* chk_union1 *)
  - intros HK. prepK.
    assert (Ha : a_wf_typ (awl_to_aenv G) A) by (simpl in Hw; tauto).
    match goal with Hq : isub s A = typ_union _ _ |- _ => rename Hq into Hqa end.
    destruct (isub_inv_union _ _ _ _ _ Hv Ha Hqa) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__chk_union1.
    unfold WK in IHd_chk_inf. eapply IHd_chk_inf; eauto.
    + awf_solve.
    + simpl. congruence.
  (* chk_union2 *)
  - intros HK. prepK.
    assert (Ha : a_wf_typ (awl_to_aenv G) A) by (simpl in Hw; tauto).
    match goal with Hq : isub s A = typ_union _ _ |- _ => rename Hq into Hqa end.
    destruct (isub_inv_union _ _ _ _ _ Hv Ha Hqa) as [a1 [a2 [-> [Ha1 Ha2]]]].
    apply a_wl_red__chk_union2.
    unfold WK in IHd_chk_inf. eapply IHd_chk_inf; eauto.
    + awf_solve.
    + simpl. congruence.
Qed.
Lemma d2a_wf_typ : forall P A, d_wf_typ P A -> forall E,
  (forall X, binds X dbind_tvar_empty P -> binds X abind_tvar_empty E) ->
  (forall X, binds X dbind_stvar_empty P -> binds X abind_stvar_empty E) -> a_wf_typ E A.
Proof.
  induction 1; intros; eauto using a_wf_typ.
  apply a_wf_typ__all with (L := L); intros; auto.
  apply H1; auto; intros; simpl in *; bdes; subst; try discriminate; auto.
Qed.

Lemma d2a_wf_exp : forall P e, d_wf_exp P e -> forall E,
  (forall X, binds X dbind_tvar_empty P -> binds X abind_tvar_empty E) ->
  (forall X, binds X dbind_stvar_empty P -> binds X abind_stvar_empty E) ->
  (forall x A, binds x (dbind_typ A) P -> exists A', binds x (abind_var_typ A') E) -> a_wf_exp E e.
Proof.
  induction 1; intros E Ht Hs Hv.
  - constructor.
  - destruct (Hv _ _ H) as [A' ?]. eauto using a_wf_exp.
  - apply a_wf_exp__abs with (L := L) (T := typ_unit); [constructor|].
    intros. apply H1; auto; intros; simpl in *; bdes; subst; try discriminate; auto.
    + exists typ_unit. apply binds_cons_2; auto.
    + destruct (Hv _ _ H3) as [A' ?]. exists A'. apply binds_cons; auto.
  - constructor; auto.
  - apply a_wf_exp__tabs with (L := L); intros; auto.
    apply H1; auto; intros; simpl in *; bdes; subst; try discriminate; auto.
    destruct (Hv _ _ H3) as [A' ?]. exists A'. apply binds_cons; auto.
  - constructor; eauto using d2a_wf_typ.
  - constructor; eauto using d2a_wf_typ.
Qed.

Lemma isub_closed_typ : forall s A, a_wf_typ nil A -> isub s A = A.
Proof.
  intros. rewrite (isub_agree A s nil). apply isub_nil.
  apply a_wf_typ_ftv in H. unfold agree. intros. simpl in H. apply H in H0. fsetdec.
Qed.

Lemma isub_closed_exp : forall s e, a_wf_exp nil e -> isub_exp s e = e.
Proof.
  intros. rewrite (isub_exp_agree e s nil). apply isub_exp_nil.
  apply a_wf_exp_ftv in H. unfold agree. intros. simpl in H. apply H in H0. fsetdec.
Qed.


Theorem a_wl_red_chk_soundness: forall e A,
  nil ᵉ⊢ᵃ e ->
  nil ᵗ⊢ᵃ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  nil ⊢ e ⇐ A.
Proof.
  intros. destruct (soundness_gen _ H1) as [s [Hs [Hv Hd]]].
  - simpl. repeat split; auto. right. intros X HX. inversion HX.
  - simpl in Hd. destruct Hd as [Hd _].
    rewrite isub_closed_exp, isub_closed_typ in Hd; auto.
Qed.

Theorem a_wl_red_inf_soundness: forall e,
  nil ᵉ⊢ᵃ e ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  exists A, nil ⊢ e ⇒ A.
Proof.
  intros. destruct (soundness_gen _ H0) as [s [Hs [Hv Hd]]].
  - simpl. repeat split; auto. constructor. right. intros X HX. inversion HX.
  - simpl in Hd. destruct Hd as [[A [Hd _]] _].
    rewrite isub_closed_exp in Hd; eauto.
Qed.

Theorem a_wl_red_chk_completeness : forall e A,
  nil ᵉ⊢ᵈ e ->
  nil ᵗ⊢ᵈ A ->
  nil ⊢ e ⇐ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof.
  intros. pose proof (chk_inf_complete _ _ _ _ H1 aworklist_empty eq_refl) as Hc. simpl in Hc.
  assert (He : a_wf_exp nil e) by (apply (d2a_wf_exp _ _ H); intros; inversion H2).
  assert (HA : a_wf_typ nil A) by (apply (d2a_wf_typ _ _ H0); intros; inversion H2).
  apply (Hc kont_empty aworklist_empty nil (work_check e A)).
  - simpl. repeat split; auto. right. intros X HX. inversion HX.
  - apply rlc_nil.
  - simpl. auto.
  - reflexivity.
  - simpl. rewrite isub_exp_nil, isub_nil. auto.
Qed.

Theorem a_wl_red_inf_completeness : forall e A,
  nil ᵉ⊢ᵈ e ->
  nil ⊢ e ⇒ A ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof.
  intros. pose proof (chk_inf_complete _ _ _ _ H0 aworklist_empty eq_refl) as Hc. simpl in Hc.
  assert (He : a_wf_exp nil e) by (apply (d2a_wf_exp _ _ H); intros; inversion H1).
  eapply (Hc (conts_sub typ_top)); [| | apply rlc_nil | simpl; auto | reflexivity | simpl; rewrite isub_exp_nil; auto].
  - unfold WK. intros G s w' Hw Hs Hv HO Hwk.
    destruct w'; simpl in Hwk; try discriminate. injection Hwk as Hcs HA.
    destruct cs; simpl in Hcs; try discriminate. injection Hcs as Ht.
    assert (HwG : awf G) by (simpl in Hw; tauto).
    assert (Hwt : a_wf_typ (awl_to_aenv G) A1) by (simpl in Hw; tauto).
    apply (isub_inv_top _ _ _ Hv Hwt) in Ht. subst A1.
    eapply a_wl_red__applys; [apply apply_conts__sub|].
    apply a_wl_red__sub_top. eapply kont_empty; eauto.
  - simpl. repeat split; auto. constructor. right. intros X HX. inversion HX.
Qed.
