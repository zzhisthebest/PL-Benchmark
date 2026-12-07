Require Import Definitions.Syntax Definitions.Semantics Definitions.Typing
  Definitions.CTSanity Definitions.SubDenotation.
Require Import Definitions.FJTyping Definitions.Names.
Require Import Coq.Lists.List Coq.Arith.Arith Coq.micromega.Lia Coq.ZArith.ZArith Coq.Bool.Bool.
Require Import Coq.Program.Equality.
Require Import RFJ.Lists Lists.ListSet.
Require Import RFJ.Utils.

(** ===== Part 0: new definitions used by the development ===== *)

(* Evaluation with an explicit step count. *)
Inductive EvalsToN : nat -> expr -> expr -> Prop :=
  | ENRefl : forall e, EvalsToN 0 e e
  | ENStep : forall n e1 e2 e3, Step e1 e2 -> EvalsToN n e2 e3 -> EvalsToN (S n) e1 e3.

(* All values in a closing substitution are values (hence closed). *)
Fixpoint csub_ok (th : csub) : Prop :=
  match th with
  | CEmpty => True
  | CCons x v th' => isValue v /\ csub_ok th'
  end.

(* Environments whose types only mention earlier variables. *)
Inductive GoodEnv : env -> Prop :=
  | GEEmpty : GoodEnv Empty
  | GECons : forall g x t, GoodEnv g -> ~ in_env x g ->
      (forall z, Elem z (free t) -> in_env z g) -> GoodEnv (Cons x t g).

(* The semantic statement proved by the main induction. *)
Definition Sound (n : nat) (g : env) (e : expr) (t : type) : Prop :=
  forall th, DenotesEnv g th -> forall v, EvalsToN n (csubst th e) v -> isValue v ->
    Denotes (ctsubst th t) v.

Definition SoundLe (n : nat) (g : env) (e : expr) (t : type) : Prop :=
  forall k, k <= n -> Sound k g e t.

Definition SoundG (n : nat) (g : env) (e : expr) (t : type) : Prop :=
  GoodEnv g -> SoundLe n g e t.

(* The outer (step-count) induction hypothesis. *)
Definition OUT (n : nat) : Prop :=
  forall m, m < n -> forall g e t, Hastype g e t -> SoundG m g e t.

(* reflexive-transitive closure of the "extends" relation on classes *)
Inductive ExtStar : ClassName -> ClassName -> Prop :=
  | ES_refl : forall c, ExtStar c c
  | ES_step : forall c d e Is fs nd K mds nd2,
      find c RefCT = Some (RefCDecl c d Is fs nd K mds nd2) ->
      ExtStar d e -> ExtStar c e.

(** Induction principle for [Hastype] (the supplied one has no IH for the nested [Forall2]). *)
Lemma Hastype_ind' : forall (P : env -> expr -> type -> Prop),
  (forall g b, P g (Bc b) (tybc b)) ->
  (forall g m, P g (Ic m) (tyic m)) ->
  (forall g e op t, Hastype g e t -> P g e t -> Subtype g t (intype op) -> isLC e ->
      P g (ExpUnOp op e) (tsubBV e (ty' op))) ->
  (forall g e1 e2 op t t', Hastype g e1 t -> P g e1 t -> Subtype g t (fst (intype2 op)) ->
      Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 (snd (intype2 op))) ->
      isLC e1 -> isLC e2 ->
      P g (ExpBinOp op e1 e2) (tsubBV_at 1 e1 (tsubBV e2 (ty'2 op)))) ->
  (forall g x t, bound_in x t g -> WFtype g t -> P g (FV x) (self t (FV x))) ->
  (forall g e1 e2 m t t' rt C ps ps', Hastype g e1 (TRefn (TNom (TClass C)) ps') ->
      P g e1 (TRefn (TNom (TClass C)) ps') -> mtype(m, C) = ps ~> t ~> rt ->
      Subtype g (TRefn (TNom (TClass C)) ps') (TRefn (TNom (TClass C)) ps) ->
      Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
      P g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2))) ->
  (forall g e1 e2 m t t' rt I ps ps', Hastype g e1 (TRefn (TNom (TInterface I)) ps') ->
      P g e1 (TRefn (TNom (TInterface I)) ps') -> mtypei(m, I) = ps ~> t ~> rt ->
      Subtype g (TRefn (TNom (TInterface I)) ps') (TRefn (TNom (TInterface I)) ps) ->
      Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
      P g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2))) ->
  (forall g e f C Fs i fi ps, isLC e -> Hastype g e (TRefn (TNom (TClass C)) ps) ->
      P g e (TRefn (TNom (TClass C)) ps) -> Reffields C Fs -> nth_error Fs i = Some fi -> ref fi = f ->
      P g (ExpFieldAccess e f) (self (tsubBV e (ReffieldType fi)) (ExpFieldAccess e f))) ->
  (forall g es Ts C Fs Us fs, Us = map ReffieldType Fs -> fs = map ref Fs -> Forall isLC es ->
      Reffields C Fs -> Forall2 (Hastype g) es Ts -> Forall2 (fun e T => P g e T) es Ts ->
      Forall2 (Subtype g) Ts (map (tsubBV (ExpNew C es)) Us) ->
      P g (ExpNew C es) (self (TRefn (TNom (TClass C)) PEmpty) (ExpNew C es))) ->
  (forall g e_x b e b' nms, WFtype g b' -> Hastype g e_x b -> P g e_x b ->
      (forall y, ~ Elem y nms -> Hastype (Cons y b g) (unbind y e) (unbindT y b')) ->
      (forall y, ~ Elem y nms -> P (Cons y b g) (unbind y e) (unbindT y b')) ->
      P g (ExpLet e_x e) (self b' (ExpLet e_x e))) ->
  (forall g e s t, Hastype g e s -> P g e s -> WFtype g t -> Subtype g s t -> P g e t) ->
  forall g e t, Hastype g e t -> P g e t.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  fix IH 4.
  intros g e t H.
  destruct H.
  - apply H1.
  - apply H2.
  - eapply H3; eauto.
  - eapply H4; eauto.
  - eapply H5; eauto.
  - eapply H6; eauto.
  - eapply H7; eauto.
  - eapply H8; eauto.
  - subst. eapply H9; eauto.
    refine ((fix go es0 Ts0 (F : Forall2 (Hastype g) es0 Ts0) {struct F} : Forall2 (fun e T => P g e T) es0 Ts0 :=
      match F in Forall2 _ l1 l2 return Forall2 (fun e T => P g e T) l1 l2 with
      | Forall2_nil _ => Forall2_nil _
      | Forall2_cons x y Hxy F' => Forall2_cons x y (IH g x y Hxy) (go _ _ F')
      end) es Ts H14).
  - eapply H10; eauto.
  - eapply H11; eauto.
Qed.

(** ===== generic helpers for the nested [expr] type ===== *)

(* induction principle for [expr] with an IH for the arguments of [new] *)
Lemma expr_ind' : forall (P : expr -> Prop),
  (forall b, P (Bc b)) -> (forall n, P (Ic n)) -> (forall i, P (BV i)) -> (forall x, P (FV x)) ->
  (forall o e, P e -> P (ExpUnOp o e)) ->
  (forall o e1 e2, P e1 -> P e2 -> P (ExpBinOp o e1 e2)) ->
  (forall e f, P e -> P (ExpFieldAccess e f)) ->
  (forall e1 m e2, P e1 -> P e2 -> P (ExpMethodInvoc e1 m e2)) ->
  (forall c es, Forall P es -> P (ExpNew c es)) ->
  (forall e1 e2, P e1 -> P e2 -> P (ExpLet e1 e2)) ->
  forall e, P e.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  fix IH 1.
  intros e. destruct e.
  - apply H1.
  - apply H2.
  - apply H3.
  - apply H4.
  - apply H5; apply IH.
  - apply H6; apply IH.
  - apply H7; apply IH.
  - apply H8; apply IH.
  - apply H9.
    refine ((fix go (l : list expr) : Forall P l :=
      match l with nil => Forall_nil _ | x :: xs => Forall_cons x (IH x) (go xs) end) l).
  - apply H10; apply IH.
Qed.

Lemma isValue_new_iff : forall c es, isValue (ExpNew c es) <-> Forall isValue es.
Proof.
  intros c es. induction es as [|x xs IHxs]; simpl.
  - split; intros; constructor.
  - split.
    + intros [Hx Hxs]. constructor; [assumption|]. apply IHxs. exact Hxs.
    + intros H. inversion H; subst. split; [assumption|]. apply IHxs. assumption.
Qed.

Lemma isLC_at_new_iff : forall j c es, isLC_at j (ExpNew c es) <-> Forall (isLC_at j) es.
Proof.
  intros j c es. induction es as [|x xs IHxs]; simpl.
  - split; intros; constructor.
  - split.
    + intros [Hx Hxs]. constructor; [assumption|]. apply IHxs. exact Hxs.
    + intros H. inversion H; subst. split; [assumption|]. apply IHxs. assumption.
Qed.

Lemma fv_new_eq : forall c es, fv (ExpNew c es) = fold_right (fun e acc => union (fv e) acc) empty es.
Proof.
  intros c es. induction es as [|x xs IHxs]; simpl; [reflexivity|]. rewrite <- IHxs. reflexivity.
Qed.

(* ===== S1a ===== *)
(** ===== S1a: values, evaluation ===== *)

(* ---- helpers on the nested fixes ---- *)
Lemma S1a_subBV_new : forall c es j a,
  subBV_at j a (ExpNew c es) = ExpNew c (map (subBV_at j a) es).
Proof. intros. induction es as [|x xs IH]; [reflexivity|]. simpl in IH |- *. inversion IH. reflexivity. Qed.

Lemma S1a_subFV_new : forall c es x a,
  subFV x a (ExpNew c es) = ExpNew c (map (subFV x a) es).
Proof. intros. induction es as [|y ys IH]; [reflexivity|]. simpl in IH |- *. inversion IH. reflexivity. Qed.

Lemma S1a_map_id : forall (f : expr -> expr) (es : list expr),
  Forall (fun e => f e = e) es -> map f es = es.
Proof. intros f es H. induction H; simpl; [reflexivity|]. rewrite H, IHForall. reflexivity. Qed.

Lemma value_subBV : forall v, isValue v -> forall j a, subBV_at j a v = v.
Proof.
  intros v. induction v using expr_ind'; intros Hv j a; try (simpl in Hv; contradiction); try reflexivity.
  rewrite S1a_subBV_new. apply isValue_new_iff in Hv. f_equal. apply S1a_map_id.
  eapply Forall_impl; [|apply Forall_and; [exact H | exact Hv]]; simpl; intros e [He1 He2]; apply He1; auto.
Qed.

Lemma value_subFV : forall v, isValue v -> forall x a, subFV x a v = v.
Proof.
  intros v. induction v using expr_ind'; intros Hv j a; try (simpl in Hv; contradiction); try reflexivity.
  rewrite S1a_subFV_new. apply isValue_new_iff in Hv. f_equal. apply S1a_map_id.
  eapply Forall_impl; [|apply Forall_and; [exact H | exact Hv]]; simpl; intros e [He1 He2]; apply He1; auto.
Qed.

Lemma value_lc : forall v, isValue v -> forall j, isLC_at j v.
Proof.
  intros v. induction v using expr_ind'; intros Hv j; try (simpl in Hv; contradiction); try exact I.
  apply isLC_at_new_iff. apply isValue_new_iff in Hv.
  eapply Forall_impl; [|apply Forall_and; [exact H | exact Hv]]; simpl; intros e [He1 He2]; apply He1; auto.
Qed.

Lemma value_fv : forall v, isValue v -> fv v = empty.
Proof.
  intros v. induction v using expr_ind'; intros Hv; try (simpl in Hv; contradiction); try reflexivity.
  rewrite fv_new_eq. apply isValue_new_iff in Hv.
  induction H; [reflexivity|]. inversion Hv; subst. simpl. rewrite (H H3). rewrite IHForall by assumption. reflexivity.
Qed.

Lemma value_csubst : forall v, isValue v -> forall th, csubst th v = v.
Proof.
  intros v Hv th. induction th; simpl; [reflexivity|]. rewrite value_subFV by assumption. assumption.
Qed.

Lemma value_no_step : forall v e, isValue v -> Step v e -> False.
Proof.
  intros v e Hv H. revert Hv. induction H; intros Hv; simpl in Hv; try contradiction.
  - pose proof (proj1 (isValue_new_iff C es) Hv) as Hv2. rewrite Forall_forall in Hv2.
    apply IHStep. apply Hv2. eapply nth_error_In; eauto.
Qed.

Lemma value_evals : forall v w, isValue v -> EvalsTo v w -> w = v.
Proof.
  intros v w Hv H. inversion H; subst; [reflexivity|]. exfalso. eapply value_no_step; eauto.
Qed.

Lemma value_evalsN : forall n v w, isValue v -> EvalsToN n v w -> n = 0 /\ w = v.
Proof.
  intros n v w Hv H. inversion H; subst; [split; reflexivity|]. exfalso. eapply value_no_step; eauto.
Qed.

Lemma evals_iff_N : forall a b, EvalsTo a b <-> exists n, EvalsToN n a b.
Proof.
  intros a b. split.
  - intros H. induction H.
    + exists 0. constructor.
    + destruct IHEvalsTo as [n Hn]. exists (S n). econstructor; eauto.
  - intros [n H]. induction H.
    + constructor.
    + econstructor; eauto.
Qed.

Lemma evalsN_evals : forall n a b, EvalsToN n a b -> EvalsTo a b.
Proof. intros. apply evals_iff_N. eauto. Qed.

Lemma evals_trans : forall a b c, EvalsTo a b -> EvalsTo b c -> EvalsTo a c.
Proof.
  intros a b c H. induction H; intros H2; [assumption|]. econstructor; eauto.
Qed.

Lemma evals_un : forall c e e', EvalsTo e e' -> EvalsTo (ExpUnOp c e) (ExpUnOp c e').
Proof. intros c e e' H. induction H; [constructor|]. econstructor; [apply EUnOp1; eassumption|assumption]. Qed.

Lemma evals_bin1 : forall c e e' e1, EvalsTo e e' -> EvalsTo (ExpBinOp c e e1) (ExpBinOp c e' e1).
Proof. intros c e e' e1 H. induction H; [constructor|]. econstructor; [apply EBinOp1; eassumption|assumption]. Qed.

Lemma evals_bin2 : forall c v e e', isValue v -> EvalsTo e e' -> EvalsTo (ExpBinOp c v e) (ExpBinOp c v e').
Proof. intros c v e e' Hv H. induction H; [constructor|]. econstructor; [apply EBinOp2; eassumption|assumption]. Qed.

Lemma evals_invoc1 : forall m e1 e1' e2, EvalsTo e1 e1' -> EvalsTo (ExpMethodInvoc e1 m e2) (ExpMethodInvoc e1' m e2).
Proof. intros m e1 e1' e2 H. induction H; [constructor|]. econstructor; [apply Refc_Invok1; eassumption|assumption]. Qed.

Lemma evals_invoc2 : forall m v e e', isValue v -> EvalsTo e e' -> EvalsTo (ExpMethodInvoc v m e) (ExpMethodInvoc v m e').
Proof. intros m v e e' Hv H. induction H; [constructor|]. econstructor; [apply Refc_Invok2; eassumption|assumption]. Qed.

Lemma evals_field : forall f e e', EvalsTo e e' -> EvalsTo (ExpFieldAccess e f) (ExpFieldAccess e' f).
Proof. intros f e e' H. induction H; [constructor|]. econstructor; [apply RefRC_Field; eassumption|assumption]. Qed.

Lemma evals_let : forall e1 e1' e2, EvalsTo e1 e1' -> EvalsTo (ExpLet e1 e2) (ExpLet e1' e2).
Proof. intros e1 e1' e2 H. induction H; [constructor|]. econstructor; [apply ELet; eassumption|assumption]. Qed.

(* ---- new ---- *)
Lemma S1a_new_pointwise : forall (l1 : list expr) x y l2 j, j <> length l1 ->
  nth_error (l1 ++ x :: l2) j = nth_error (l1 ++ y :: l2) j.
Proof.
  induction l1 as [|a l1 IH]; intros x y l2 j Hj; simpl in *.
  - destruct j; [congruence|reflexivity].
  - destruct j; [reflexivity|]. simpl. apply IH. lia.
Qed.

Lemma S1a_nth_at : forall (l1 : list expr) x l2, nth_error (l1 ++ x :: l2) (length l1) = Some x.
Proof. induction l1; simpl; auto. Qed.

Lemma S1a_list_ext : forall (l l' : list expr), (forall n, nth_error l n = nth_error l' n) -> l = l'.
Proof.
  induction l as [|a l IH]; intros l' H; destruct l' as [|b l'].
  - reflexivity.
  - specialize (H 0). simpl in H. discriminate.
  - specialize (H 0). simpl in H. discriminate.
  - pose proof (H 0) as H0. simpl in H0. injection H0 as ->. f_equal. apply IH. intros n. apply (H (S n)).
Qed.

Lemma step_new_intro : forall c l1 x x' l2, Step x x' -> Step (ExpNew c (l1 ++ x :: l2)) (ExpNew c (l1 ++ x' :: l2)).
Proof.
  intros c l1 x x' l2 H.
  eapply RefRC_New_Arg with (i := length l1); [exact H| |  | |].
  - apply S1a_nth_at.
  - apply S1a_nth_at.
  - intros j Hj. apply S1a_new_pointwise. assumption.
  - rewrite !length_app. reflexivity.
Qed.

Lemma step_new_inv : forall c es e2, Step (ExpNew c es) e2 ->
  exists l1 x x' l2, es = l1 ++ x :: l2 /\ Step x x' /\ e2 = ExpNew c (l1 ++ x' :: l2).
Proof.
  intros c es e2 H. inversion H; subst.
  rename H3 into Hn1; rename H4 into Hn2; rename H5 into Hpw.
  destruct (nth_error_split es i Hn1) as [l1 [l2 [Heq Hlen]]].
  exists l1, ei, ei', l2. split; [exact Heq|]. split; [assumption|].
  f_equal. apply S1a_list_ext. intros n.
  destruct (Nat.eq_dec n i) as [->|Hne].
  - rewrite Hn2. rewrite <- Hlen. symmetry. apply S1a_nth_at.
  - rewrite <- Hpw by assumption. rewrite Heq. apply S1a_new_pointwise. lia.
Qed.

Lemma S1a_evals_new1 : forall c l1 x y l2, EvalsTo x y ->
  EvalsTo (ExpNew c (l1 ++ x :: l2)) (ExpNew c (l1 ++ y :: l2)).
Proof.
  intros c l1 x y l2 H. induction H; [constructor|].
  econstructor; [apply step_new_intro; eassumption|assumption].
Qed.

Lemma S1a_evals_new_gen : forall c es es', Forall2 EvalsTo es es' -> forall pre,
  EvalsTo (ExpNew c (pre ++ es)) (ExpNew c (pre ++ es')).
Proof.
  intros c es es' H. induction H; intros pre.
  - constructor.
  - eapply evals_trans; [apply S1a_evals_new1; eassumption|].
    specialize (IHForall2 (pre ++ y :: nil)). rewrite <- !app_assoc in IHForall2. exact IHForall2.
Qed.

Lemma evals_new : forall c es es', Forall2 EvalsTo es es' -> EvalsTo (ExpNew c es) (ExpNew c es').
Proof. intros. apply (S1a_evals_new_gen c es es' H nil). Qed.

Lemma udelta_bc : forall c w pf, exists b, udelta c w pf = Bc b.
Proof. intros c w pf. destruct pf as [b]. destruct b; simpl; eauto. Qed.

Lemma bdelta_bc : forall c v1 v2 pf, exists b, bdelta c v1 v2 pf = Bc b.
Proof. intros c v1 v2 pf. destruct pf; simpl; eauto. Qed.

Lemma S1a_veq_new_cons : forall c x xs y ys,
  veq (ExpNew c (x :: xs)) (ExpNew c (y :: ys)) = andb (veq x y) (veq (ExpNew c xs) (ExpNew c ys)).
Proof.
  intros. simpl. rewrite Nat.eqb_refl. simpl. reflexivity.
Qed.

Lemma S1a_veq_new_nil : forall c, veq (ExpNew c nil) (ExpNew c nil) = true.
Proof. intros. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma veq_refl : forall v, isValue v -> veq v v = true.
Proof.
  intros v. induction v using expr_ind'; intros Hv; try (simpl in Hv; contradiction); try reflexivity.
  - destruct b; reflexivity.
  - apply Z.eqb_refl.
  - apply isValue_new_iff in Hv.
    induction H; [apply S1a_veq_new_nil|]. inversion Hv; subst.
    rewrite S1a_veq_new_cons. rewrite (H H3). rewrite IHForall by assumption. reflexivity.
Qed.

Lemma eq_true : forall X v, isValue v -> EvalsTo X v -> EvalsTo (ExpBinOp Eq X v) (Bc true).
Proof.
  intros X v Hv H.
  eapply evals_trans; [apply evals_bin1; exact H|].
  econstructor.
  - apply (EBinOp3 Eq v v (isCpt_Eq v v Hv Hv) Hv Hv).
  - simpl. rewrite veq_refl by assumption. constructor.
Qed.


(* ===== S1c ===== *)
(** ===== S1c: path inversion (proofs) ===== *)

Lemma S1c_notval_un : forall c e, isValue (ExpUnOp c e) -> False.
Proof. simpl. auto. Qed.
Lemma S1c_notval_bin : forall c e1 e2, isValue (ExpBinOp c e1 e2) -> False.
Proof. simpl. auto. Qed.
Lemma S1c_notval_inv : forall e1 m e2, isValue (ExpMethodInvoc e1 m e2) -> False.
Proof. simpl. auto. Qed.
Lemma S1c_notval_field : forall e f, isValue (ExpFieldAccess e f) -> False.
Proof. simpl. auto. Qed.
Lemma S1c_notval_let : forall e1 e2, isValue (ExpLet e1 e2) -> False.
Proof. simpl. auto. Qed.

Lemma S1c_bc_val : forall n b v, EvalsToN n (Bc b) v -> v = Bc b.
Proof.
  intros n b v H. destruct (value_evalsN n (Bc b) v I H) as [_ ->]. reflexivity.
Qed.

Lemma un_path : forall n c e v, EvalsToN n (ExpUnOp c e) v -> isValue v -> exists b, v = Bc b.
Proof.
  induction n as [|n IH]; intros c e v H Hv.
  - inversion H; subst. exfalso. eapply S1c_notval_un; eauto.
  - inversion H; subst. inversion H1; subst.
    + eapply IH; eauto.
    + destruct (udelta_bc _ _ pf) as [b Hb]. rewrite Hb in H2.
      exists b. apply S1c_bc_val in H2. exact H2.
Qed.

Lemma bin_path : forall n c e1 e2 v, EvalsToN n (ExpBinOp c e1 e2) v -> isValue v -> exists b, v = Bc b.
Proof.
  induction n as [|n IH]; intros c e1 e2 v H Hv.
  - inversion H; subst. exfalso. eapply S1c_notval_bin; eauto.
  - inversion H; subst. inversion H1; subst.
    + eapply IH; eauto.
    + eapply IH; eauto.
    + destruct (bdelta_bc _ _ _ pf) as [b Hb]. rewrite Hb in H2.
      exists b. apply S1c_bc_val in H2. exact H2.
Qed.

(* invoc phases *)
Lemma S1c_invoc1 : forall n e1 m e2 v, EvalsToN n (ExpMethodInvoc e1 m e2) v -> isValue v ->
  exists n1 w1, n1 <= n /\ isValue w1 /\ EvalsToN n1 e1 w1 /\ EvalsToN (n - n1) (ExpMethodInvoc w1 m e2) v.
Proof.
  induction n as [|n IH]; intros e1 m e2 v H Hv.
  - inversion H; subst. exfalso. eapply S1c_notval_inv; eauto.
  - inversion H; subst. inversion H1; subst.
    + destruct (IH _ _ _ _ H2 Hv) as (n1 & w1 & Hle & Hw & He & Hr).
      exists (S n1), w1. repeat split; auto; try lia.
      eapply ENStep; eauto.
    + exists 0, e1. repeat split; auto; try lia. try apply ENRefl.
    + exists 0, (ExpNew C es). repeat split; auto; try lia. try apply ENRefl.
Qed.

Lemma S1c_invoc2 : forall n w1 m e2 v, isValue w1 -> EvalsToN n (ExpMethodInvoc w1 m e2) v -> isValue v ->
  exists n2 w2, n2 <= n /\ isValue w2 /\ EvalsToN n2 e2 w2 /\ EvalsToN (n - n2) (ExpMethodInvoc w1 m w2) v.
Proof.
  induction n as [|n IH]; intros w1 m e2 v Hw1 H Hv.
  - inversion H; subst. exfalso. eapply S1c_notval_inv; eauto.
  - inversion H; subst. inversion H1; subst.
    + exfalso. match goal with Hs : Step ?a _, Hva : isValue ?a |- _ => exact (value_no_step _ _ Hva Hs) end.
    + destruct (IH _ _ _ _ Hw1 H2 Hv) as (n2 & w2 & Hle & Hw & He & Hr).
      exists (S n2), w2. repeat split; auto; try lia.
      eapply ENStep; eauto.
    + exists 0, e2. repeat split; auto; try lia. try apply ENRefl.
Qed.

Lemma S1c_invoc3 : forall n w1 m w2 v, isValue w1 -> isValue w2 -> EvalsToN n (ExpMethodInvoc w1 m w2) v -> isValue v ->
  exists n3 C es body, n3 < n /\ w1 = ExpNew C es /\ mbody(m, C) = body /\
    EvalsToN n3 (subBV_at 1 (ExpNew C es) (subBV w2 body)) v.
Proof.
  intros n w1 m w2 v Hw1 Hw2 H Hv.
  inversion H as [|n3 f1 f2 f3 Hs Hr]; subst.
  - exfalso. eapply S1c_notval_inv; eauto.
  - inversion Hs; subst.
    + exfalso. match goal with Hs' : Step ?a _, Hva : isValue ?a |- _ => exact (value_no_step _ _ Hva Hs') end.
    + exfalso. match goal with Hs' : Step ?a _, Hva : isValue ?a |- _ => exact (value_no_step _ _ Hva Hs') end.
    + exists n3, C, es, e. repeat split; auto.
Qed.

Lemma invoc_path : forall n e1 m e2 v, EvalsToN n (ExpMethodInvoc e1 m e2) v -> isValue v ->
  exists n1 n2 n3 C es w2 body,
    n1 <= n /\ n2 <= n /\ n3 < n /\
    EvalsToN n1 e1 (ExpNew C es) /\ isValue (ExpNew C es) /\
    EvalsToN n2 e2 w2 /\ isValue w2 /\
    mbody(m, C) = body /\
    EvalsToN n3 (subBV_at 1 (ExpNew C es) (subBV w2 body)) v.
Proof.
  intros n e1 m e2 v H Hv.
  destruct (S1c_invoc1 _ _ _ _ _ H Hv) as (n1 & w1 & Hle1 & Hw1 & He1 & H1).
  destruct (S1c_invoc2 _ _ _ _ _ Hw1 H1 Hv) as (n2 & w2 & Hle2 & Hw2 & He2 & H2).
  destruct (S1c_invoc3 _ _ _ _ _ Hw1 Hw2 H2 Hv) as (n3 & C & es & body & Hlt & -> & Hb & H3).
  exists n1, n2, n3, C, es, w2, body. repeat split; auto; lia.
Qed.

Lemma field_path : forall n e f v, EvalsToN n (ExpFieldAccess e f) v -> isValue v ->
  exists n1 C es Fs i fi, n1 <= n /\ EvalsToN n1 e (ExpNew C es) /\ isValue (ExpNew C es) /\
    Reffields C Fs /\ nth_error Fs i = Some fi /\ ref fi = f /\ nth_error es i = Some v.
Proof.
  induction n as [|n IH]; intros e f v H Hv.
  - inversion H; subst. exfalso. eapply S1c_notval_field; eauto.
  - inversion H; subst. inversion H1; subst.
    + assert (Hvi : isValue e2).
      { apply isValue_new_iff in H8. rewrite Forall_forall in H8.
        apply H8. eapply nth_error_In; eauto. }
      destruct (value_evalsN _ _ _ Hvi H2) as [-> ->].
      exists 0, C, es, Fs, i, fi. repeat split; auto; try lia. try apply ENRefl.
    + destruct (IH _ _ _ H2 Hv) as (n1 & C & es & Fs & i & fi & Hle & He & Hvn & Hr & Hn & Hf & Hnth).
      exists (S n1), C, es, Fs, i, fi. repeat split; auto; try lia.
      eapply ENStep; eauto.
Qed.

Lemma let_path : forall n e1 e2 v, EvalsToN n (ExpLet e1 e2) v -> isValue v ->
  exists n1 n2 w, n1 <= n /\ n2 < n /\ EvalsToN n1 e1 w /\ isValue w /\
    EvalsToN n2 (subBV w e2) v.
Proof.
  induction n as [|n IH]; intros e1 e2 v H Hv.
  - inversion H; subst. exfalso. eapply S1c_notval_let; eauto.
  - inversion H; subst. inversion H1; subst.
    + destruct (IH _ _ _ H2 Hv) as (n1 & n2 & w & Hle & Hlt & He & Hw & Hr).
      exists (S n1), n2, w. repeat split; auto; try lia.
      eapply ENStep; eauto.
    + exists 0, n, e1. repeat split; auto; try lia. try apply ENRefl.
Qed.

Lemma S1c_forall2_refl : forall (es : list expr) n,
  Forall isValue es -> Forall2 (fun e w => exists k, k <= n /\ EvalsToN k e w) es es.
Proof.
  intros es n. induction es as [|x xs IH]; intros H.
  - constructor.
  - inversion H; subst. constructor.
    + exists 0. split; [lia|apply ENRefl].
    + apply IH. assumption.
Qed.

Lemma S1c_forall2_mono : forall (l vs : list expr) n n',
  n <= n' ->
  Forall2 (fun e w => exists k, k <= n /\ EvalsToN k e w) l vs ->
  Forall2 (fun e w => exists k, k <= n' /\ EvalsToN k e w) l vs.
Proof.
  intros l vs n n' Hle H. induction H.
  - constructor.
  - constructor; [|assumption].
    destruct H as [k [Hk He]]. exists k. split; [lia|assumption].
Qed.

Lemma new_path : forall n c es v, EvalsToN n (ExpNew c es) v -> isValue v ->
  exists vs, v = ExpNew c vs /\ Forall2 (fun e w => exists k, k <= n /\ EvalsToN k e w) es vs /\ Forall isValue vs.
Proof.
  induction n as [|n IH]; intros c es v H Hv.
  - inversion H; subst. exists es. repeat split; auto.
    + apply S1c_forall2_refl. exact (proj1 (isValue_new_iff _ _) Hv).
    + exact (proj1 (isValue_new_iff _ _) Hv).
  - inversion H; subst.
    destruct (step_new_inv _ _ _ H1) as (l1 & x & x' & l2 & -> & Hs & ->).
    destruct (IH _ _ _ H2 Hv) as (vs & -> & HF & Hvs).
    exists vs. split; [reflexivity|]. split; [|assumption].
    destruct (Forall2_app_inv_l _ _ HF) as (vs1 & vs2 & HF1 & HF2 & ->).
    inversion HF2 as [|x0 y0 l0 l0' Hxy HF3]; subst.
    apply Forall2_app.
    + eapply S1c_forall2_mono; [|exact HF1]. lia.
    + constructor.
      * destruct Hxy as [k [Hk He]]. exists (S k). split; [lia|]. eapply ENStep; eauto.
      * eapply S1c_forall2_mono; [|exact HF3]. lia.
Qed.


(* ===== SUa ===== *)

(* ---- helpers ---- *)
Lemma SUa_open_new : forall j y c es, open_at j y (ExpNew c es) = ExpNew c (map (open_at j y) es).
Proof.
  intros. reflexivity.
Qed.

Lemma SUa_elem_union : forall y a b, Elem y (union a b) <-> Elem y a \/ Elem y b.
Proof. intros. unfold Elem, union. apply set_union_iff. Qed.

Lemma SUa_elem_empty : forall y, ~ Elem y empty.
Proof. intros y H. exact H. Qed.

Lemma SUa_notin_new : forall y c es, ~ Elem y (fv (ExpNew c es)) <-> Forall (fun e => ~ Elem y (fv e)) es.
Proof.
  intros y c es. rewrite fv_new_eq.
  induction es as [|x xs IH]; simpl.
  - split; [intros _; apply Forall_nil | intros _ H2; exact H2].
  - rewrite SUa_elem_union. split.
    + intros H. constructor.
      * intros H1. apply H. left. exact H1.
      * apply IH. intros H1. apply H. right. exact H1.
    + intros H. inversion H; subst. intros [H1|H1]; [contradiction|].
      apply (proj2 IH H3 H1).
Qed.

Lemma SUa_map_ext_Forall : forall (A B : Type) (f g : A -> B) (P : A -> Prop) l,
  Forall P l -> (forall x, P x -> f x = g x) -> map f l = map g l.
Proof.
  intros. apply map_ext_in. intros a Ha. apply H0. rewrite Forall_forall in H. auto.
Qed.

Lemma SUa_notin_single : forall y x, ~ Elem y (fv (FV x)) -> x <> y.
Proof.
  intros y x H Hxy. apply H. subst. simpl. unfold singleton, empty_set. simpl.
  destruct (Nat.eq_dec y y); [left; reflexivity | contradiction].
Qed.

(* ---- structure of csubst / cpsubst / ctsubst ---- *)
Lemma subFV_new : forall x a c es, subFV x a (ExpNew c es) = ExpNew c (map (subFV x a) es).
Proof.
  intros. reflexivity.
Qed.
Lemma subBV_new : forall j a c es, subBV_at j a (ExpNew c es) = ExpNew c (map (subBV_at j a) es).
Proof.
  intros. reflexivity.
Qed.
Lemma csubst_Bc : forall th b, csubst th (Bc b) = Bc b.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_Ic : forall th n, csubst th (Ic n) = Ic n.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_BV : forall th i, csubst th (BV i) = BV i.
Proof. induction th; simpl; auto. Qed.
Lemma csubst_un : forall th o e, csubst th (ExpUnOp o e) = ExpUnOp o (csubst th e).
Proof. induction th; intros; simpl; auto. Qed.
Lemma csubst_bin : forall th o e1 e2, csubst th (ExpBinOp o e1 e2) = ExpBinOp o (csubst th e1) (csubst th e2).
Proof. induction th; intros; simpl; auto. Qed.
Lemma csubst_invoc : forall th e1 m e2, csubst th (ExpMethodInvoc e1 m e2) = ExpMethodInvoc (csubst th e1) m (csubst th e2).
Proof. induction th; intros; simpl; auto. Qed.
Lemma csubst_field : forall th e f, csubst th (ExpFieldAccess e f) = ExpFieldAccess (csubst th e) f.
Proof. induction th; intros; simpl; auto. Qed.
Lemma csubst_let : forall th e1 e2, csubst th (ExpLet e1 e2) = ExpLet (csubst th e1) (csubst th e2).
Proof. induction th; intros; simpl; auto. Qed.
Lemma csubst_new : forall th c es, csubst th (ExpNew c es) = ExpNew c (map (csubst th) es).
Proof.
  induction th; intros; cbn [csubst].
  - f_equal. symmetry. apply map_id.
  - rewrite subFV_new, IHth, map_map. reflexivity.
Qed.
Lemma cpsubst_empty : forall th, cpsubst th PEmpty = PEmpty.
Proof. induction th; simpl; auto. Qed.
Lemma cpsubst_cons : forall th p ps, cpsubst th (PCons p ps) = PCons (csubst th p) (cpsubst th ps).
Proof.
  induction th; intros; simpl; auto.
Qed.
Lemma ctsubst_refn : forall th b ps, ctsubst th (TRefn b ps) = TRefn b (cpsubst th ps).
Proof. induction th; intros; simpl; auto. Qed.
Lemma ctsubst_self : forall th t e, ctsubst th (self t e) = self (ctsubst th t) (csubst th e).
Proof.
  intros. destruct t as [b ps]. simpl self. rewrite !ctsubst_refn. simpl self.
  rewrite cpsubst_cons. unfold eqlPred. rewrite csubst_bin, csubst_BV. reflexivity.
Qed.

Lemma SUa_subFV_subBV : forall e x v, isValue v -> forall j a,
  subFV x v (subBV_at j a e) = subBV_at j (subFV x v a) (subFV x v e).
Proof.
  intros e. induction e using expr_ind'; intros z w Hw j a;
    try (simpl; f_equal; auto; fail).
  - simpl. destruct (j =? i); reflexivity.
  - simpl. destruct (z =? x); simpl; [|reflexivity]. rewrite value_subBV; auto.
  - rewrite !subBV_new, !subFV_new, !subBV_new. f_equal. rewrite !map_map.
    apply (SUa_map_ext_Forall _ _ _ _ _ _ H). intros. apply H0; auto.
Qed.

Lemma SUa_psubFV_psubBV : forall ps x v, isValue v -> forall j a,
  psubFV x v (psubBV_at j a ps) = psubBV_at j (subFV x v a) (psubFV x v ps).
Proof.
  induction ps; intros; simpl; [reflexivity|]. f_equal; auto. apply SUa_subFV_subBV; auto.
Qed.

Lemma csubst_subBV_at : forall th, csub_ok th -> forall e j a,
  csubst th (subBV_at j a e) = subBV_at j (csubst th a) (csubst th e).
Proof.
  induction th; intros Hok e j a; simpl; [reflexivity|].
  destruct Hok as [Hv Hok]. rewrite SUa_subFV_subBV by auto. apply IHth; auto.
Qed.
Lemma cpsubst_psubBV_at : forall th, csub_ok th -> forall ps j a,
  cpsubst th (psubBV_at j a ps) = psubBV_at j (csubst th a) (cpsubst th ps).
Proof.
  induction th; intros Hok e j a; simpl; [reflexivity|].
  destruct Hok as [Hv Hok]. rewrite SUa_psubFV_psubBV by auto. apply IHth; auto.
Qed.
Lemma ctsubst_tsubBV_at : forall th, csub_ok th -> forall t j a,
  ctsubst th (tsubBV_at j a t) = tsubBV_at j (csubst th a) (ctsubst th t).
Proof.
  intros th Hok t j a. destruct t as [b ps]. simpl tsubBV_at.
  rewrite !ctsubst_refn. simpl tsubBV_at. rewrite cpsubst_psubBV_at; auto.
Qed.

Lemma SUa_subFV_lc : forall e j, isLC_at j e -> forall z w, isValue w -> isLC_at j (subFV z w e).
Proof.
  intros e. induction e using expr_ind'; intros j Hlc z w Hv;
    try (simpl in *; firstorder; fail).
  - simpl. destruct (z =? x); [apply value_lc; auto | simpl; auto].
  - rewrite subFV_new. rewrite isLC_at_new_iff in *. rewrite Forall_map.
    rewrite Forall_forall in *. intros; apply H; auto.
Qed.
Lemma csubst_lc : forall th, csub_ok th -> forall e j, isLC_at j e -> isLC_at j (csubst th e).
Proof.
  induction th; intros Hok e j H; simpl; auto.
  destruct Hok as [Hv Hok]. apply IHth; auto. apply SUa_subFV_lc; auto.
Qed.

Lemma SUa_notin_union : forall y a b, ~ Elem y (union a b) -> ~ Elem y a /\ ~ Elem y b.
Proof.
  intros y a b H. split; intros H1; apply H; apply SUa_elem_union; auto.
Qed.

Lemma subFV_notin : forall e y a, ~ Elem y (fv e) -> subFV y a e = e.
Proof.
  intros e. induction e using expr_ind'; intros z w Hn;
    try (simpl in Hn; try apply SUa_notin_union in Hn; try destruct Hn as [Hn1 Hn2];
         simpl; f_equal; auto; fail).
  - apply SUa_notin_single in Hn. simpl. destruct (z =? x) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst. contradiction.
  - rewrite subFV_new. f_equal.
    apply SUa_notin_new in Hn.
    rewrite Forall_forall in *.
    etransitivity; [|apply map_id]. apply map_ext_in. intros. apply H; auto.
Qed.

Lemma psubFV_notin : forall ps y a, ~ Elem y (fvP ps) -> psubFV y a ps = ps.
Proof.
  induction ps; intros y a Hn; simpl in *; [reflexivity|].
  apply SUa_notin_union in Hn. destruct Hn. f_equal; [apply subFV_notin | apply IHps]; auto.
Qed.

Lemma tsubFV_notin : forall t y a, ~ Elem y (free t) -> tsubFV y a t = t.
Proof.
  intros [b ps] y a Hn. simpl in *. f_equal. apply psubFV_notin; auto.
Qed.

Lemma csubst_closed : forall th e, fv e = empty -> csubst th e = e.
Proof.
  induction th; intros e H; simpl; [reflexivity|].
  rewrite subFV_notin; [apply IHth; auto|]. rewrite H. apply SUa_elem_empty.
Qed.
Lemma cpsubst_closed : forall th ps, fvP ps = empty -> cpsubst th ps = ps.
Proof.
  induction th; intros e H; simpl; [reflexivity|].
  rewrite psubFV_notin; [apply IHth; auto|]. rewrite H. apply SUa_elem_empty.
Qed.
Lemma ctsubst_closed : forall th t, free t = empty -> ctsubst th t = t.
Proof.
  induction th; intros e H; simpl; [reflexivity|].
  rewrite tsubFV_notin; [apply IHth; auto|]. rewrite H. apply SUa_elem_empty.
Qed.

(* ---- opening vs. substituting a variable ---- *)
Lemma subFV_open_at : forall e y a j, ~ Elem y (fv e) -> isValue a ->
  subFV y a (open_at j y e) = subBV_at j a e.
Proof.
  intros e. induction e using expr_ind'; intros z w j Hn Hv;
    try (simpl in Hn; try apply SUa_notin_union in Hn; try destruct Hn as [Hn1 Hn2];
         simpl; f_equal; auto; fail).
  - simpl. destruct (j =? i); simpl; [|reflexivity]. rewrite Nat.eqb_refl. reflexivity.
  - apply SUa_notin_single in Hn. simpl. destruct (z =? x) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst. contradiction.
  - rewrite SUa_open_new, subFV_new, subBV_new, map_map. f_equal.
    apply SUa_notin_new in Hn.
    rewrite Forall_forall in *. apply map_ext_in. intros. apply H; auto.
Qed.

Lemma psubFV_openP_at : forall ps y a j, ~ Elem y (fvP ps) -> isValue a ->
  psubFV y a (openP_at j y ps) = psubBV_at j a ps.
Proof.
  induction ps; intros y a j Hn Hv; simpl in *; [reflexivity|].
  apply SUa_notin_union in Hn. destruct Hn. f_equal; [apply subFV_open_at | apply IHps]; auto.
Qed.

Lemma tsubFV_openT_at : forall t y a j, ~ Elem y (free t) -> isValue a ->
  tsubFV y a (openT_at j y t) = tsubBV_at j a t.
Proof.
  intros [b ps] y a j Hn Hv. simpl in *. f_equal. apply psubFV_openP_at; auto.
Qed.

Lemma subFV_open2 : forall e j y y' a b, y <> y' -> ~ Elem y (fv e) -> ~ Elem y' (fv e) -> isValue a -> isValue b ->
  subFV y a (subFV y' b (open_at (j + 1) y (open_at j y' e))) = subBV_at (j + 1) a (subBV_at j b e).
Proof.
  intros e. induction e using expr_ind'; intros j z z' va vb Hne Hn Hn' Ha Hb;
    try (simpl in Hn, Hn'; try apply SUa_notin_union in Hn; try apply SUa_notin_union in Hn';
         try destruct Hn as [Hn1 Hn2]; try destruct Hn' as [Hn1' Hn2'];
         simpl; f_equal; auto; fail).
  - simpl. destruct (j =? i) eqn:E1.
    + simpl. rewrite Nat.eqb_refl. simpl. rewrite value_subFV by auto.
      rewrite value_subBV by auto. reflexivity.
    + simpl. destruct (j + 1 =? i) eqn:E2.
      * simpl. assert (z' =? z = false) by (apply Nat.eqb_neq; auto).
        rewrite H. simpl. rewrite Nat.eqb_refl. simpl. reflexivity.
      * simpl. reflexivity.
  - apply SUa_notin_single in Hn. apply SUa_notin_single in Hn'. simpl.
    assert (z' =? x = false) by (apply Nat.eqb_neq; auto).
    assert (z =? x = false) by (apply Nat.eqb_neq; auto).
    rewrite H. simpl. rewrite H0. reflexivity.
  - rewrite !SUa_open_new, subFV_new, subFV_new, !subBV_new, !map_map. f_equal.
    apply SUa_notin_new in Hn. apply SUa_notin_new in Hn'.
    rewrite Forall_forall in *. apply map_ext_in. intros. apply H; auto.
Qed.

Lemma psubFV_openP2 : forall ps j y y' a b, y <> y' -> ~ Elem y (fvP ps) -> ~ Elem y' (fvP ps) -> isValue a -> isValue b ->
  psubFV y a (psubFV y' b (openP_at (j + 1) y (openP_at j y' ps))) = psubBV_at (j + 1) a (psubBV_at j b ps).
Proof.
  induction ps; intros j z z' va vb Hne Hn Hn' Ha Hb; simpl in *; [reflexivity|].
  apply SUa_notin_union in Hn. apply SUa_notin_union in Hn'. destruct Hn, Hn'.
  f_equal; [apply subFV_open2 | apply IHps]; auto.
Qed.

Lemma tsubFV_openT2 : forall t y y' a b, y <> y' -> ~ Elem y (free t) -> ~ Elem y' (free t) -> isValue a -> isValue b ->
  tsubFV y a (tsubFV y' b (openT_at 1 y (openT_at 0 y' t))) = tsubBV_at 1 a (tsubBV_at 0 b t).
Proof.
  intros [bt ps] y y' a b Hne Hn Hn' Ha Hb. simpl in *. f_equal.
  apply (psubFV_openP2 ps 1); auto.
Qed.


(* ===== SUb ===== *)

(* ---- helpers ---- *)
Lemma SUb_Elem_union : forall z a b, Elem z (union a b) <-> Elem z a \/ Elem z b.
Proof. intros. unfold Elem, union. apply set_union_iff. Qed.

Lemma SUb_Elem_empty : forall z, ~ Elem z empty.
Proof. intros z H. exact H. Qed.

Lemma SUb_Elem_singleton : forall z x, Elem z (singleton x) <-> z = x.
Proof.
  intros z x. unfold Elem, singleton, empty. simpl. split.
  - intros [H|H]; [symmetry; exact H | contradiction].
  - intros ->. left. reflexivity.
Qed.

Lemma SUb_open_new : forall j y c es, open_at j y (ExpNew c es) = ExpNew c (map (open_at j y) es).
Proof. intros. induction es as [|x xs IH]; simpl; [reflexivity|]. simpl in IH. congruence. Qed.

Lemma SUb_fv_new_iff : forall c es z, Elem z (fv (ExpNew c es)) <-> exists e, In e es /\ Elem z (fv e).
Proof.
  intros c es z. rewrite fv_new_eq. induction es as [|x xs IH]; simpl.
  - split; [intros H; exfalso; exact H | intros [e [[] _]]].
  - rewrite SUb_Elem_union, IH. split.
    + intros [H|[e [H1 H2]]]; [exists x; auto | exists e; auto].
    + intros [e [[<-|H1] H2]]; [left; auto | right; exists e; auto].
Qed.

Lemma SUb_subBV_new : forall j a c es, subBV_at j a (ExpNew c es) = ExpNew c (map (subBV_at j a) es).
Proof. intros. induction es as [|x xs IH]; simpl; [reflexivity|]. simpl in IH. congruence. Qed.

(* free variables of an opened term *)
Lemma fv_open_at : forall e j y z, Elem z (fv e) -> Elem z (fv (open_at j y e)).
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j y z H.
  - exact H.
  - exact H.
  - exfalso; exact H.
  - exact H.
  - simpl in *. apply IHe; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H; [left; apply IHe1 | right; apply IHe2]; auto.
  - simpl in *. apply IHe; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H; [left; apply IHe1 | right; apply IHe2]; auto.
  - rewrite SUb_open_new. apply SUb_fv_new_iff.
    apply SUb_fv_new_iff in H as [e [H1 H2]].
    exists (open_at j y e). split; [apply in_map; auto|].
    rewrite Forall_forall in IHes. apply IHes; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H; [left; apply IHe1 | right; apply IHe2]; auto.
Qed.

Lemma fvP_openP_at : forall ps j y z, Elem z (fvP ps) -> Elem z (fvP (openP_at j y ps)).
Proof.
  intros ps. induction ps; intros j y z H; simpl in *; [exact H|].
  rewrite SUb_Elem_union in *. destruct H; [left; apply fv_open_at | right; apply IHps]; auto.
Qed.

Lemma fv_open_at_inv : forall e j y z, Elem z (fv (open_at j y e)) -> z = y \/ Elem z (fv e).
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j y z H.
  - right; exact H.
  - right; exact H.
  - simpl in H. destruct (j =? i); simpl in H; [left; apply SUb_Elem_singleton; exact H | right; exact H].
  - right. exact H.
  - simpl in *. apply IHe in H; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H as [H|H]; [destruct (IHe1 _ _ _ H) | destruct (IHe2 _ _ _ H)]; auto.
  - simpl in *. apply IHe in H; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H as [H|H]; [destruct (IHe1 _ _ _ H) | destruct (IHe2 _ _ _ H)]; auto.
  - rewrite SUb_open_new in H. apply SUb_fv_new_iff in H as [e' [H1 H2]].
    apply in_map_iff in H1 as [e0 [<- H1]].
    rewrite Forall_forall in IHes. destruct (IHes e0 H1 _ _ _ H2); [left; auto | right].
    apply SUb_fv_new_iff. exists e0; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H as [H|H]; [destruct (IHe1 _ _ _ H) | destruct (IHe2 _ _ _ H)]; auto.
Qed.

Lemma fvP_openP_at_inv : forall ps j y z, Elem z (fvP (openP_at j y ps)) -> z = y \/ Elem z (fvP ps).
Proof.
  intros ps. induction ps; intros j y z H; simpl in *; [exfalso; exact H|].
  rewrite SUb_Elem_union in *. destruct H as [H|H].
  - destruct (fv_open_at_inv _ _ _ _ H); auto.
  - destruct (IHps _ _ _ H); auto.
Qed.

(* free variables of substituted terms *)
Lemma fv_subBV_at : forall e j a z, Elem z (fv (subBV_at j a e)) -> Elem z (fv e) \/ Elem z (fv a).
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j a z H.
  - left; exact H.
  - left; exact H.
  - simpl in H. destruct (j =? i); [right; exact H | left; exact H].
  - left; exact H.
  - simpl in *. apply IHe in H; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H as [H|H]; [destruct (IHe1 _ _ _ H) | destruct (IHe2 _ _ _ H)]; auto.
  - simpl in *. apply IHe in H; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H as [H|H]; [destruct (IHe1 _ _ _ H) | destruct (IHe2 _ _ _ H)]; auto.
  - rewrite SUb_subBV_new in H. apply SUb_fv_new_iff in H as [e' [H1 H2]].
    apply in_map_iff in H1 as [e0 [<- H1]].
    rewrite Forall_forall in IHes. destruct (IHes e0 H1 _ _ _ H2); [left | right; auto].
    apply SUb_fv_new_iff. exists e0; auto.
  - simpl in *. rewrite SUb_Elem_union in *. destruct H as [H|H]; [destruct (IHe1 _ _ _ H) | destruct (IHe2 _ _ _ H)]; auto.
Qed.

Lemma fvP_psubBV_at : forall ps j a z, Elem z (fvP (psubBV_at j a ps)) -> Elem z (fvP ps) \/ Elem z (fv a).
Proof.
  intros ps. induction ps; intros j a z H; simpl in *; [left; exact H|].
  rewrite SUb_Elem_union in *. destruct H as [H|H].
  - destruct (fv_subBV_at _ _ _ _ H); auto.
  - destruct (IHps _ _ _ H); auto.
Qed.

Lemma free_tsubBV_at : forall t j a z, Elem z (free (tsubBV_at j a t)) -> Elem z (free t) \/ Elem z (fv a).
Proof.
  intros [b ps] j a z H. simpl in *. apply fvP_psubBV_at in H. exact H.
Qed.

Lemma fv_new : forall c es z, Elem z (fv (ExpNew c es)) -> exists e, In e es /\ Elem z (fv e).
Proof. intros. eapply SUb_fv_new_iff; exact H. Qed.

Lemma free_self : forall t e z, Elem z (free (self t e)) -> Elem z (free t) \/ Elem z (fv e).
Proof.
  intros [b ps] e z H. simpl in *. rewrite SUb_Elem_union in H. destruct H as [H|H].
  - right. unfold eqlPred in H; simpl in H. exact H.
  - left; exact H.
Qed.

Lemma SUb_le_fold : forall l x, In x l -> x <= fold_right max 0 l.
Proof.
  induction l as [|a l IH]; intros x H; simpl in *; [contradiction|].
  destruct H as [->|H]; [apply Nat.le_max_l | specialize (IH _ H); lia].
Qed.

Lemma fresh_name : forall (l : list vname), exists y, ~ In y l.
Proof.
  intros l. exists (S (fold_right max 0 l)). intros H. apply SUb_le_fold in H. lia.
Qed.

(* ---- local closure ---- *)
Lemma SUb_isLC_new : forall j c es, isLC_at j (ExpNew c es) <-> Forall (isLC_at j) es.
Proof. exact isLC_at_new_iff. Qed.

Lemma isLC_mono : forall e j k, j <= k -> isLC_at j e -> isLC_at k e.
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j k Hjk H; try exact H.
  - simpl in *. lia.
  - simpl in *. eapply IHe; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
  - simpl in *. eapply IHe; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
  - rewrite SUb_isLC_new in *. rewrite Forall_forall in *. intros x Hx. eapply IHes; eauto.
  - simpl in *. destruct H; split; [eapply IHe1; eauto | eapply IHe2; [|eauto]; lia].
Qed.

Lemma isLC_open : forall e j y, isLC_at j (open_at j y e) -> isLC_at (j + 1) e.
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j y H; try exact H.
  - simpl in *. destruct (j =? i) eqn:E; [apply Nat.eqb_eq in E; lia | simpl in H; lia].
  - simpl in *. eapply IHe; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
  - simpl in *. eapply IHe; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
  - rewrite SUb_open_new in H. rewrite SUb_isLC_new in *. rewrite Forall_map in H.
    rewrite Forall_forall in *. intros x Hx. eapply IHes; eauto.
  - simpl in *. destruct H as [H1 H2]. split; [eapply IHe1; eauto | eapply IHe2; eauto].
Qed.

Lemma isLCP_openP : forall ps j y, isLCP_at j (openP_at j y ps) -> isLCP_at (j + 1) ps.
Proof.
  intros ps. induction ps; intros j y H; simpl in *; [exact H|].
  destruct H; split; [eapply isLC_open | eapply IHps]; eauto.
Qed.


Lemma SUb_map_id_in : forall (f : expr -> expr) l, (forall x, In x l -> f x = x) -> map f l = l.
Proof.
  induction l as [|a l IH]; intros H; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). rewrite IH; [reflexivity|]. intros x Hx. apply H. right; exact Hx.
Qed.
Lemma open_lc : forall e j k y, isLC_at j e -> j <= k -> open_at k y e = e.
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j k y H Hjk; try reflexivity.
  - simpl in *. destruct (k =? i) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
  - simpl in *. erewrite IHe; eauto.
  - simpl in *. destruct H. erewrite IHe1, IHe2; eauto.
  - simpl in *. erewrite IHe; eauto.
  - simpl in *. destruct H. erewrite IHe1, IHe2; eauto.
  - rewrite SUb_open_new. rewrite SUb_isLC_new in H. rewrite Forall_forall in *.
    f_equal. apply SUb_map_id_in. intros x Hx. eapply IHes; eauto.
  - simpl in *. destruct H. erewrite IHe1; [|eauto|eauto]. erewrite IHe2; [reflexivity|eauto|lia].
Qed.

Lemma openP_lc : forall ps j k y, isLCP_at j ps -> j <= k -> openP_at k y ps = ps.
Proof.
  intros ps. induction ps; intros j k y H Hjk; simpl in *; [reflexivity|].
  destruct H. erewrite open_lc, IHps; eauto.
Qed.

Lemma subBV_lc : forall e j k a, isLC_at j e -> j <= k -> subBV_at k a e = e.
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j k a H Hjk; try reflexivity.
  - simpl in *. destruct (k =? i) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
  - simpl in *. erewrite IHe; eauto.
  - simpl in *. destruct H. erewrite IHe1, IHe2; eauto.
  - simpl in *. erewrite IHe; eauto.
  - simpl in *. destruct H. erewrite IHe1, IHe2; eauto.
  - rewrite SUb_subBV_new. rewrite SUb_isLC_new in H. rewrite Forall_forall in *.
    f_equal. apply SUb_map_id_in. intros x Hx. eapply IHes; eauto.
  - simpl in *. destruct H. erewrite IHe1; [|eauto|eauto]. erewrite IHe2; [reflexivity|eauto|lia].
Qed.

Lemma psubBV_lc : forall ps j k a, isLCP_at j ps -> j <= k -> psubBV_at k a ps = ps.
Proof.
  intros ps. induction ps; intros j k a H Hjk; simpl in *; [reflexivity|].
  destruct H. erewrite subBV_lc, IHps; eauto.
Qed.

Lemma isLC_subBV_at : forall e j a, isLC_at (j + 1) e -> isLC_at 0 a -> isLC_at j (subBV_at j a e).
Proof.
  intros e. induction e as [b|n|i|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros j a H Ha; try exact H.
  - simpl in *. destruct (j =? i) eqn:E; [eapply isLC_mono; [|eauto]; lia | simpl; apply Nat.eqb_neq in E; lia].
  - simpl in *. eapply IHe; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
  - simpl in *. eapply IHe; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
  - rewrite SUb_subBV_new. rewrite SUb_isLC_new in *. rewrite Forall_map.
    rewrite Forall_forall in *. intros x Hx. eapply IHes; eauto.
  - simpl in *. destruct H; split; [eapply IHe1 | eapply IHe2]; eauto.
Qed.

(* ---- commutation of bound-variable substitutions of closed terms ---- *)
Lemma subBV_comm : forall e i j a b, i <> j -> isLC a -> isLC b ->
  subBV_at i a (subBV_at j b e) = subBV_at j b (subBV_at i a e).
Proof.
  intros e. induction e as [b0|n|k|x|o e IHe|o e1 e2 IHe1 IHe2|e f IHe|e1 m e2 IHe1 IHe2|c es IHes|e1 e2 IHe1 IHe2] using expr_ind'; intros i j a b Hij Ha Hb; try reflexivity.
  - simpl. destruct (j =? k) eqn:E1; destruct (i =? k) eqn:E2.
    + apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; lia.
    + simpl. rewrite ?E1, ?E2. erewrite (subBV_lc b); [reflexivity|eauto|lia].
    + simpl. rewrite ?E1, ?E2. erewrite (subBV_lc a); [reflexivity|eauto|lia].
    + simpl. rewrite ?E1, ?E2. reflexivity.
  - simpl. rewrite IHe; auto.
  - simpl. rewrite IHe1, IHe2; auto.
  - simpl. rewrite IHe; auto.
  - simpl. rewrite IHe1, IHe2; auto.
  - rewrite !SUb_subBV_new. rewrite !map_map. f_equal. apply map_ext_in.
    rewrite Forall_forall in IHes. intros x Hx. apply IHes; auto.
  - simpl. rewrite IHe1, IHe2; auto. lia.
Qed.

Lemma psubBV_comm : forall ps i j a b, i <> j -> isLC a -> isLC b ->
  psubBV_at i a (psubBV_at j b ps) = psubBV_at j b (psubBV_at i a ps).
Proof.
  intros ps. induction ps; intros i j a b Hij Ha Hb; simpl; [reflexivity|].
  rewrite subBV_comm, IHps; auto.
Qed.

Lemma tsubBV_comm : forall t i j a b, i <> j -> isLC a -> isLC b ->
  tsubBV_at i a (tsubBV_at j b t) = tsubBV_at j b (tsubBV_at i a t).
Proof.
  intros [b0 ps] i j a b Hij Ha Hb. simpl. rewrite psubBV_comm; auto. lia.
Qed.

(* ---- the equality predicate ---- *)
Lemma psubBV_eqlPred : forall X v, isLC X -> isValue v ->
  subBV_at 0 v (eqlPred X) = ExpBinOp Eq X v.
Proof.
  intros X v HX Hv. unfold eqlPred. simpl. erewrite subBV_lc; eauto.
Qed.


(* ===== S2 ===== *)
(** ===== S2: denotations, subtyping, environments ===== *)

Lemma denotes_value : forall t v, Denotes t v -> isValue v.
Proof.
  intros t v H. induction H.
  - exact I.
  - exact I.
  - assumption.
  - assumption.
Qed.

Lemma S2_denotes_pe_gen : forall t v, Denotes t v -> forall b ps, t = TRefn b ps -> PEvalsTrue (psubBV v ps).
Proof.
  intros t v H. induction H; intros b0 ps0 E; inversion E; subst; auto.
  eapply IHDenotes; eauto.
Qed.

Lemma denotes_pe : forall b ps v, Denotes (TRefn b ps) v -> PEvalsTrue (psubBV v ps).
Proof.
  intros. eapply S2_denotes_pe_gen; eauto.
Qed.

Lemma S2_pred_change_gen : forall t v, Denotes t v -> forall b ps ps', t = TRefn b ps ->
  PEvalsTrue (psubBV v ps') -> Denotes (TRefn b ps') v.
Proof.
  intros t v H. induction H; intros b0 ps0 ps' E HP; inversion E; subst.
  - apply DenotesInt. assumption.
  - apply DenotesBool. assumption.
  - eapply DenotesClass; eauto.
  - eapply DenotesUpcast; [|eassumption]. eapply IHDenotes; eauto.
Qed.

Lemma denotes_pred_change : forall b ps ps' v,
  Denotes (TRefn b ps) v -> PEvalsTrue (psubBV v ps') -> Denotes (TRefn b ps') v.
Proof.
  intros. eapply S2_pred_change_gen; eauto.
Qed.

Lemma S2_new_inv_gen : forall t v, Denotes t v -> forall b ps c es, t = TRefn b ps -> v = ExpNew c es ->
  exists Fs, Reffields c Fs /\
    Forall2 Denotes (map (tsubBV (ExpNew c es)) (map ReffieldType Fs)) es /\
    FJSubtype (TNom (TClass c)) b.
Proof.
  intros t v H. induction H; intros b0 ps0 c0 es0 E1 E2; inversion E1; subst; try discriminate.
  - inversion E2; subst. exists Fs. repeat split; auto. apply SubBClass. apply SubCRefl.
  - destruct (IHDenotes _ _ _ _ eq_refl eq_refl) as [Fs [H1 [H2 H3]]].
    exists Fs. repeat split; auto.
    inversion H0; subst.
    + apply SubBAny.
    + inversion H3.
    + inversion H3.
    + inversion H3; subst. apply SubBClass. eapply SubCTrans; eauto.
Qed.

Lemma denotes_new_inv : forall b ps c es, Denotes (TRefn b ps) (ExpNew c es) ->
  exists Fs, Reffields c Fs /\
    Forall2 Denotes (map (tsubBV (ExpNew c es)) (map ReffieldType Fs)) es /\
    FJSubtype (TNom (TClass c)) b.
Proof.
  intros. eapply S2_new_inv_gen; eauto.
Qed.

Lemma denotes_new_intro : forall c es Fs ps, isValue (ExpNew c es) -> Reffields c Fs ->
  Forall2 Denotes (map (tsubBV (ExpNew c es)) (map ReffieldType Fs)) es ->
  PEvalsTrue (psubBV (ExpNew c es) ps) -> Denotes (TRefn (TNom (TClass c)) ps) (ExpNew c es).
Proof.
  intros. eapply DenotesClass; eauto.
Qed.

Lemma S2_psubBV_cons : forall v p ps, psubBV v (PCons p ps) = PCons (subBV_at 0 v p) (psubBV v ps).
Proof. reflexivity. Qed.

Lemma denotes_self : forall b ps v X, Denotes (TRefn b ps) v -> isLC X -> EvalsTo X v ->
  Denotes (TRefn b (PCons (eqlPred X) ps)) v.
Proof.
  intros b ps v X H HX HE.
  pose proof (denotes_value _ _ H) as Hv.
  pose proof (denotes_pe _ _ _ H) as Hp.
  eapply denotes_pred_change; [exact H|].
  rewrite S2_psubBV_cons. rewrite psubBV_eqlPred by assumption.
  constructor.
  - apply eq_true; assumption.
  - exact Hp.
Qed.

Lemma denotes_bool_eq : forall X r, isLC X -> EvalsTo X (Bc r) ->
  Denotes (TRefn TBool (PCons (eqlPred X) PEmpty)) (Bc r).
Proof.
  intros X r HX HE. apply DenotesBool.
  rewrite S2_psubBV_cons. rewrite psubBV_eqlPred by (try assumption; exact I).
  constructor; [apply eq_true; [exact I|assumption] | constructor].
Qed.

Lemma denotes_int_eq : forall X n, isLC X -> EvalsTo X (Ic n) ->
  Denotes (TRefn TInt (PCons (eqlPred X) PEmpty)) (Ic n).
Proof.
  intros X r HX HE. apply DenotesInt.
  rewrite S2_psubBV_cons. rewrite psubBV_eqlPred by (try assumption; exact I).
  constructor; [apply eq_true; [exact I|assumption] | constructor].
Qed.

(* environments *)
Lemma denotesenv_ok : forall g th, DenotesEnv g th -> csub_ok th.
Proof.
  intros g th H. induction H; simpl.
  - exact I.
  - split; [eapply denotes_value; eauto | assumption].
Qed.

Lemma denotesenv_ext : forall g th x t v, GoodEnv g -> DenotesEnv g th -> ~ in_env x g ->
  Denotes (ctsubst th t) v -> DenotesEnv (Cons x t g) (CCons x v th).
Proof.
  intros. constructor; assumption.
Qed.

Lemma bound_in_in_env : forall x t g, bound_in x t g -> in_env x g.
Proof.
  intros x t g. induction g as [|y t' g IH]; simpl; intros H.
  - contradiction.
  - unfold in_env. simpl. unfold names_add, Elem.
    destruct H as [[E _] | H].
    + subst. apply set_add_intro2. reflexivity.
    + apply set_add_intro1. apply IH. exact H.
Qed.

Lemma ctsubst_cons_notin : forall th x v t, ~ Elem x (free t) -> ctsubst (CCons x v th) t = ctsubst th t.
Proof.
  intros. simpl. rewrite tsubFV_notin by assumption. reflexivity.
Qed.

Lemma S2_good_bound : forall g, GoodEnv g -> forall x t, bound_in x t g ->
  forall z, Elem z (free t) -> in_env z g.
Proof.
  intros g H. induction H; intros x0 t0 Hb z Hz; simpl in Hb.
  - contradiction.
  - unfold in_env. simpl. unfold names_add, Elem.
    apply set_add_intro1.
    destruct Hb as [[_ E] | Hb].
    + subst. apply H1. exact Hz.
    + eapply IHGoodEnv; eauto.
Qed.

Lemma denotesenv_lookup : forall g th, GoodEnv g -> DenotesEnv g th -> forall x t, bound_in x t g ->
  exists v, csubst th (FV x) = v /\ isValue v /\ Denotes (ctsubst th t) v.
Proof.
  intros g th HG HD. revert HG. induction HD; intros HG x0 t0 Hb.
  - simpl in Hb. contradiction.
  - inversion HG; subst.
    pose proof (denotes_value _ _ H0) as Hv.
    simpl in Hb. destruct Hb as [[E1 E2] | Hb].
    + subst. exists v. repeat split.
      * simpl. rewrite Nat.eqb_refl. apply value_csubst. exact Hv.
      * exact Hv.
      * rewrite ctsubst_cons_notin; [exact H0|].
        intro Hz. apply H. apply H6. exact Hz.
    + assert (Hin : in_env x0 g) by (eapply bound_in_in_env; eauto).
      assert (Hne : x <> x0) by (intro E; subst; contradiction).
      destruct (IHHD H4 x0 t0 Hb) as [w [H1 [H2 H3]]].
      exists w. repeat split.
      * simpl. assert (Hb' : (x =? x0) = false) by (apply Nat.eqb_neq; exact Hne).
        rewrite Hb'. exact H1.
      * exact H2.
      * rewrite ctsubst_cons_notin; [exact H3|].
        intro Hz. apply H. eapply S2_good_bound; eauto.
Qed.

Lemma S2_cp_open : forall th v y p, csub_ok th -> isValue v -> ~ Elem y (fvP p) ->
  cpsubst (CCons y v th) (unbindP y p) = psubBV v (cpsubst th p).
Proof.
  intros th v y p Hok Hv Hy.
  simpl. unfold unbindP. rewrite psubFV_openP_at by assumption.
  unfold psubBV. rewrite cpsubst_psubBV_at by assumption.
  rewrite value_csubst by assumption. reflexivity.
Qed.

Lemma sub_denotes : forall g s t, Subtype g s t -> forall th, DenotesEnv g th -> forall v,
  Denotes (ctsubst th s) v -> Denotes (ctsubst th t) v.
Proof.
  intros g s t HS th HD v HDen.
  inversion HS as [g0 b1 b2 p1 p2 nms HFJ HLI]; subst.
  rewrite ctsubst_refn in HDen. rewrite ctsubst_refn.
  destruct (fresh_name (nms ++ binds g ++ fvP p1 ++ fvP p2)) as [y Hy].
  assert (Hy1 : ~ Elem y nms) by (intro; apply Hy; apply in_or_app; left; assumption).
  assert (Hy2 : ~ in_env y g) by (intro; apply Hy; apply in_or_app; right; apply in_or_app; left; assumption).
  assert (Hy3 : ~ Elem y (fvP p1)) by (intro; apply Hy; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; assumption).
  assert (Hy4 : ~ Elem y (fvP p2)) by (intro; apply Hy; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; assumption).
  pose proof (denotesenv_ok _ _ HD) as Hok.
  pose proof (denotes_value _ _ HDen) as Hv.
  pose proof (denotes_pe _ _ _ HDen) as Hpe.
  assert (HDE : DenotesEnv (Cons y (TRefn b1 PEmpty) g) (CCons y v th)).
  { constructor; [assumption|assumption|].
    rewrite ctsubst_refn, cpsubst_empty.
    eapply denotes_pred_change; [exact HDen|].
    unfold psubBV. simpl. constructor. }
  pose proof (HLI y Hy1) as HL.
  inversion HL as [g1 ps1 qs1 HImp]; subst.
  specialize (HImp _ HDE).
  rewrite (S2_cp_open _ _ _ _ Hok Hv Hy3) in HImp.
  rewrite (S2_cp_open _ _ _ _ Hok Hv Hy4) in HImp.
  specialize (HImp Hpe).
  eapply DenotesUpcast; [|exact HFJ].
  eapply denotes_pred_change; eauto.
Qed.


(* ===== S3a ===== *)
(** ===== S3: typing facts, class-table facts (proofs) ===== *)

(** Induction principle for [HasFJtype] (with IH for the nested [Forall2]). *)
Lemma S3a_HasFJtype_ind' : forall (P : fjenv -> expr -> fjtype -> Prop),
  (forall g b, P g (Bc b) TBool) ->
  (forall g n, P g (Ic n) TInt) ->
  (forall g x b, bound_inF x b g -> P g (FV x) b) ->
  (forall g e op, HasFJtype g e (erase (intype op)) -> P g e (erase (intype op)) ->
      P g (ExpUnOp op e) (erase (ty' op))) ->
  (forall g e1 e2 op, HasFJtype g e1 (erase (fst (intype2 op))) -> P g e1 (erase (fst (intype2 op))) ->
      HasFJtype g e2 (erase (snd (intype2 op))) -> P g e2 (erase (snd (intype2 op))) ->
      P g (ExpBinOp op e1 e2) (erase (ty'2 op))) ->
  (forall g e1 e2 m t rt C ps, HasFJtype g e1 (TNom (TClass C)) -> P g e1 (TNom (TClass C)) ->
      mtype(m, C) = ps ~> t ~> rt -> HasFJtype g e2 (erase t) -> P g e2 (erase t) ->
      P g (ExpMethodInvoc e1 m e2) (erase rt)) ->
  (forall g e1 e2 m t rt C ps, HasFJtype g e1 (TNom (TInterface C)) -> P g e1 (TNom (TInterface C)) ->
      mtypei(m, C) = ps ~> t ~> rt -> HasFJtype g e2 (erase t) -> P g e2 (erase t) ->
      P g (ExpMethodInvoc e1 m e2) (erase rt)) ->
  (forall g e f T C F i ff, HasFJtype g e (TNom (TClass C)) -> P g e (TNom (TClass C)) ->
      Reffields C F -> nth_error F i = Some ff -> ref ff = f -> ReffieldType ff = T ->
      P g (ExpFieldAccess e f) (erase T)) ->
  (forall g es C Fs Us fs, Us = map erase (map ReffieldType Fs) -> fs = map ReffieldName Fs ->
      Reffields C Fs -> Forall2 (HasFJtype g) es Us -> Forall2 (fun e T => P g e T) es Us ->
      P g (ExpNew C es) (TNom (TClass C))) ->
  (forall g e_x b e b' nms, HasFJtype g e_x b -> P g e_x b ->
      (forall y, ~ Elem y nms -> HasFJtype (FCons y b g) (unbind y e) b') ->
      (forall y, ~ Elem y nms -> P (FCons y b g) (unbind y e) b') ->
      P g (ExpLet e_x e) b') ->
  (forall g e s t, HasFJtype g e s -> P g e s -> FJSubtype s t -> P g e t) ->
  forall g e t, HasFJtype g e t -> P g e t.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  fix IH 4.
  intros g e t H.
  destruct H as [g0 b0|g0 n0|g0 x0 b0 B0|g0 e0 op0 X0|g0 e1 e2 op0 X0 X1|g0 e1 e2 m0 t0 rt0 C0 ps0 X0 X1 X2|g0 e1 e2 m0 t0 rt0 C0 ps0 X0 X1 X2|g0 e0 f0 T0 C0 F0 i0 ff0 X0 X1 X2 X3 X4|g0 es0 C0 Fs0 Us0 fs0 E1 E2 R0 F0|g0 ex0 b0 e0 b1 nms0 X0 X1|g0 e0 s0 t0 X0 X1].
  - apply H1.
  - apply H2.
  - eapply H3; eauto.
  - eapply H4; eauto.
  - eapply H5; eauto.
  - eapply H6; eauto.
  - eapply H7; eauto.
  - eapply H8; eauto.
  - eapply H9; eauto.
    refine ((fix go es0 Ts0 (F : Forall2 (HasFJtype g0) es0 Ts0) {struct F} : Forall2 (fun e T => P g0 e T) es0 Ts0 :=
      match F in Forall2 _ l1 l2 return Forall2 (fun e T => P g0 e T) l1 l2 with
      | Forall2_nil _ => Forall2_nil _
      | Forall2_cons x y Hxy F' => Forall2_cons x y (IH g0 x y Hxy) (go _ _ F')
      end) es0 Us0 F0).
  - eapply H10; eauto.
  - eapply H11; eauto.
Qed.

(* ---- small helpers on name sets ---- *)
Lemma S3a_union_iff : forall a b z, Elem z (union a b) <-> Elem z a \/ Elem z b.
Proof. intros. unfold Elem, union. apply set_union_iff. Qed.

Lemma S3a_singleton : forall x z, Elem z (singleton x) -> z = x.
Proof.
  intros x z H. unfold singleton, Elem, empty in H. simpl in H. destruct H as [H|H]; [symmetry; exact H|contradiction].
Qed.

Lemma S3a_names_add_iff : forall x g z, Elem z (names_add x g) <-> z = x \/ Elem z g.
Proof. intros. unfold Elem, names_add. rewrite set_add_iff. split; intros [H|H]; auto. Qed.

Lemma S3a_not_empty : forall z, ~ Elem z empty.
Proof. intros z H. exact H. Qed.

Lemma S3a_fresh : forall (l : list vname), exists y, ~ Elem y l.
Proof. intros. apply fresh_name. Qed.

Lemma S3a_forall2_in : forall {A B} (P : A -> B -> Prop) l1 l2, Forall2 P l1 l2 ->
  forall x, In x l1 -> exists y, P x y.
Proof.
  intros A B P l1 l2 F. induction F; intros z Hz; [contradiction|].
  destruct Hz as [Hz|Hz]; [subst; eauto|]. apply IHF; auto.
Qed.

Lemma S3a_forall2_forall : forall {A B} (P : A -> B -> Prop) (Q : A -> Prop) l1 l2,
  Forall2 (fun a b => P a b) l1 l2 -> (forall a b, P a b -> Q a) -> Forall Q l1.
Proof.
  intros A B P Q l1 l2 F HPQ. induction F; constructor; eauto.
Qed.

(* ---- erased typing ---- *)
Lemma hasfj_lc : forall fg e b, HasFJtype fg e b -> isLC e.
Proof.
  intros fg e b H. induction H using S3a_HasFJtype_ind'; unfold isLC in *; simpl.
  - exact I.
  - exact I.
  - exact I.
  - assumption.
  - split; assumption.
  - split; assumption.
  - split; assumption.
  - assumption.
  - apply (proj2 (isLC_at_new_iff 0 C es)).
    apply (S3a_forall2_forall (fun a b => isLC_at 0 a) (isLC_at 0) es Us H3); auto.
  - split; [assumption|].
    destruct (S3a_fresh nms) as [y Hy].
    specialize (H1 y Hy). unfold unbind in H1. exact (isLC_open e 0 y H1).
  - assumption.
Qed.

Lemma hasfj_fv : forall fg e b, HasFJtype fg e b -> forall z, Elem z (fv e) -> exists b', bound_inF z b' fg.
Proof.
  intros fg e b H. induction H using S3a_HasFJtype_ind'; intros z Hz.
  - exfalso. exact Hz.
  - exfalso. exact Hz.
  - apply S3a_singleton in Hz. subst. eauto.
  - simpl in Hz. auto.
  - simpl in Hz. apply S3a_union_iff in Hz. destruct Hz; auto.
  - simpl in Hz. apply S3a_union_iff in Hz. destruct Hz; auto.
  - simpl in Hz. apply S3a_union_iff in Hz. destruct Hz; auto.
  - simpl in Hz. auto.
  - apply fv_new in Hz. destruct Hz as [e0 [Hin Hz]].
    destruct (S3a_forall2_in _ _ _ H3 e0 Hin) as [T HT]. eapply HT; eauto.
  - simpl in Hz. apply S3a_union_iff in Hz. destruct Hz as [Hz|Hz]; [auto|].
    destruct (S3a_fresh (z :: nms)) as [y Hy].
    assert (Hy1 : ~ Elem y nms) by (intro Hc; apply Hy; right; exact Hc).
    assert (Hy2 : y <> z) by (intro Hc; apply Hy; left; symmetry; exact Hc).
    destruct (H1 y Hy1 z) as [b0 Hb].
    + unfold unbind. apply fv_open_at. exact Hz.
    + simpl in Hb. destruct Hb as [[Hb1 Hb2]|Hb]; [congruence|eauto].
  - auto.
Qed.

Lemma pisbool_lc : forall fg ps, PIsBool fg ps -> isLCP_at 0 ps.
Proof.
  intros fg ps H. induction H; simpl; [exact I|]. split; [|assumption].
  apply hasfj_lc in H. exact H.
Qed.

Lemma pisbool_fv : forall fg ps, PIsBool fg ps -> forall z, Elem z (fvP ps) -> exists b', bound_inF z b' fg.
Proof.
  intros fg ps H. induction H; intros z Hz; simpl in Hz.
  - exfalso. exact Hz.
  - apply S3a_union_iff in Hz. destruct Hz as [Hz|Hz]; [eapply hasfj_fv; eauto|auto].
Qed.

Lemma bound_inF_erase : forall z b g, bound_inF z b (erase_env g) -> in_env z g.
Proof.
  intros z b g. induction g; simpl; intros H; [contradiction|].
  unfold in_env. simpl. apply S3a_names_add_iff.
  destruct H as [[H1 H2]|H]; [left; exact H1|right; apply IHg; exact H].
Qed.

(* ---- well-formed types / environments ---- *)
Lemma wf_lc : forall g b ps, WFtype g (TRefn b ps) -> isLCP_at 1 ps.
Proof.
  intros g b ps H. inversion H; subst.
  - exact I.
  - destruct (S3a_fresh nms) as [y Hy].
    pose proof (pisbool_lc _ _ (H5 y Hy)) as Hl. unfold unbindP in Hl.
    exact (isLCP_openP ps 0 y Hl).
Qed.

Lemma wf_unbindT : forall g b ps y, WFtype g (TRefn b ps) -> unbindT y (TRefn b ps) = TRefn b ps.
Proof.
  intros g b ps y H. apply wf_lc in H. unfold unbindT. simpl.
  rewrite (openP_lc ps 1 1 y H (le_n 1)). reflexivity.
Qed.

Lemma wf_fv : forall g t, WFtype g t -> forall z, Elem z (free t) -> in_env z g.
Proof.
  intros g t H. induction H; intros z Hz.
  - exfalso. exact Hz.
  - destruct (S3a_fresh (z :: nms)) as [y Hy].
    assert (Hy1 : ~ Elem y nms) by (intro Hc; apply Hy; right; exact Hc).
    assert (Hy2 : y <> z) by (intro Hc; apply Hy; left; symmetry; exact Hc).
    simpl in Hz.
    destruct (pisbool_fv _ _ (H1 y Hy1) z) as [b' Hb].
    + unfold unbindP. apply fvP_openP_at. exact Hz.
    + simpl in Hb. destruct Hb as [[Hb1 Hb2]|Hb]; [congruence|].
      eapply bound_inF_erase; eauto.
Qed.

Lemma wfenv_good : forall g, WFEnv g -> GoodEnv g.
Proof.
  intros g H. induction H.
  - constructor.
  - constructor; auto. intros z Hz. eapply wf_fv; eauto.
Qed.

(* ---- typing judgement ---- *)
Lemma typing_lc : forall g e t, Hastype g e t -> isLC e.
Proof.
  intros g e t H. induction H using Hastype_ind'; unfold isLC in *.
  - exact I.
  - exact I.
  - simpl. assumption.
  - simpl. split; assumption.
  - exact I.
  - simpl. split; assumption.
  - simpl. split; assumption.
  - simpl. assumption.
  - apply (proj2 (isLC_at_new_iff 0 C es)). assumption.
  - simpl. split; [assumption|].
    destruct (S3a_fresh nms) as [y Hy].
    pose proof (H2 y Hy) as H3. unfold unbind in H3.
    exact (isLC_open e 0 y H3).
  - assumption.
Qed.
Lemma S3a_find_some : forall {A} `{Referable A} (k : var) (l : list A) x, find k l = Some x -> In x l /\ ref x = k.
Proof.
  intros A R k l. induction l as [|a l IH]; intros x H.
  - simpl in H. discriminate.
  - simpl in H. destruct (k =? ref a) eqn:E.
    + inversion H; subst. split; [left; reflexivity|]. apply Nat.eqb_eq in E. auto.
    + destruct (IH x H) as [H1 H2]. split; [right; auto|auto].
Qed.

Lemma S3a_mtype_rt : forall m C ps t rt, mtype(m, C) = ps ~> t ~> rt -> free rt = empty.
Proof.
  intros m C ps t rt H. induction H.
  - pose proof (cok _ _ _ _ _ _ _ _ H) as HC. inversion HC; subst.
    apply S3a_find_some in H0. destruct H0 as [Hin _].
    pose proof (proj1 (Forall_forall _ _) ltac:(match goal with HF : Forall (MType_OK _) _ |- _ => exact HF end) _ Hin) as HM.
    inversion HM; subst. assumption.
  - assumption.
Qed.

Lemma S3a_mtypei_rt : forall m I ps t rt, mtypei(m, I) = ps ~> t ~> rt -> free rt = empty.
Proof.
  intros m I ps t rt H. inversion H; subst.
  pose proof (iok _ _ _ H0) as HI. inversion HI; subst.
  apply S3a_find_some in H1. destruct H1 as [Hin _].
  pose proof (proj1 (Forall_forall _ _) ltac:(match goal with HF : Forall (MType_OK_I _) _ |- _ => exact HF end) _ Hin) as HM.
  inversion HM; subst. assumption.
Qed.

Lemma S3a_reffields_free : forall C Fs, Reffields C Fs -> forall fi, In fi Fs -> free (ReffieldType fi) = empty.
Proof.
  intros C Fs H. induction H; intros fi Hin.
  - contradiction.
  - apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [auto|].
    pose proof (cok _ _ _ _ _ _ _ _ H) as HC. inversion HC; subst.
    pose proof (proj1 (Forall_forall _ _) ltac:(match goal with HF : Forall (FType_OK _) _ |- _ => exact HF end) _ Hin) as HF.
    inversion HF; subst. assumption.
Qed.

Lemma S3a_free_ty'_empty : forall op z, ~ Elem z (free (ty' op)).
Proof. intros op z H. destruct op; simpl in H; contradiction. Qed.

Lemma S3a_free_ty'2_empty : forall op z, ~ Elem z (free (ty'2 op)).
Proof. intros op z H. destruct op; simpl in H; contradiction. Qed.

Lemma S3a_tsubBV_at_free : forall t j a z (S : names), (forall w, Elem w (free t) -> Elem w S) ->
  (forall w, Elem w (fv a) -> Elem w S) -> Elem z (free (tsubBV_at j a t)) -> Elem z S.
Proof.
  intros t j a z S H1 H2 H. destruct (free_tsubBV_at _ _ _ _ H); auto.
Qed.

Lemma typing_fv : forall g e t, Hastype g e t -> GoodEnv g ->
  (forall z, Elem z (fv e) -> in_env z g) /\ (forall z, Elem z (free t) -> in_env z g).
Proof.
  intros g e t H. induction H using Hastype_ind'; intros HG.
  - split; intros z Hz; exfalso; [exact Hz|]. simpl in Hz. contradiction.
  - split; intros z Hz; exfalso; [exact Hz|]. simpl in Hz. contradiction.
  - destruct (IHHastype HG) as [Hf _]. split; [exact Hf|].
    intros z Hz. destruct (free_tsubBV_at _ _ _ _ Hz) as [Hz'|Hz']; [|auto].
    exfalso. eapply S3a_free_ty'_empty; eauto.
  - destruct (IHHastype1 HG) as [Hf1 _]. destruct (IHHastype2 HG) as [Hf2 _].
    split.
    + intros z Hz. simpl in Hz. apply S3a_union_iff in Hz. destruct Hz; auto.
    + intros z Hz. destruct (free_tsubBV_at _ _ _ _ Hz) as [Hz'|Hz']; [|auto].
      destruct (free_tsubBV_at _ _ _ _ Hz') as [Hz''|Hz'']; [|auto].
      exfalso. eapply S3a_free_ty'2_empty; eauto.
  - split.
    + intros z Hz. apply S3a_singleton in Hz. subst. eapply bound_in_in_env; eauto.
    + intros z Hz. destruct (free_self _ _ _ Hz) as [Hz'|Hz'].
      * eapply wf_fv; eauto.
      * apply S3a_singleton in Hz'. subst. eapply bound_in_in_env; eauto.
  - destruct (IHHastype1 HG) as [Hf1 _]. destruct (IHHastype2 HG) as [Hf2 _].
    assert (Hfv : forall z, Elem z (fv (ExpMethodInvoc e1 m e2)) -> in_env z g).
    { intros z Hz. simpl in Hz. apply S3a_union_iff in Hz. destruct Hz; auto. }
    split; [exact Hfv|].
    intros z Hz. destruct (free_self _ _ _ Hz) as [Hz'|Hz']; [|auto].
    destruct (free_tsubBV_at _ _ _ _ Hz') as [Hz''|Hz'']; [|auto].
    destruct (free_tsubBV_at _ _ _ _ Hz'') as [Hz3|Hz3]; [|auto].
    exfalso. rewrite (S3a_mtype_rt _ _ _ _ _ H0) in Hz3. exact Hz3.
  - destruct (IHHastype1 HG) as [Hf1 _]. destruct (IHHastype2 HG) as [Hf2 _].
    assert (Hfv : forall z, Elem z (fv (ExpMethodInvoc e1 m e2)) -> in_env z g).
    { intros z Hz. simpl in Hz. apply S3a_union_iff in Hz. destruct Hz; auto. }
    split; [exact Hfv|].
    intros z Hz. destruct (free_self _ _ _ Hz) as [Hz'|Hz']; [|auto].
    destruct (free_tsubBV_at _ _ _ _ Hz') as [Hz''|Hz'']; [|auto].
    destruct (free_tsubBV_at _ _ _ _ Hz'') as [Hz3|Hz3]; [|auto].
    exfalso. rewrite (S3a_mtypei_rt _ _ _ _ _ H0) in Hz3. exact Hz3.
  - destruct (IHHastype HG) as [Hf _].
    assert (Hfv : forall z, Elem z (fv (ExpFieldAccess e f)) -> in_env z g) by (intros z Hz; simpl in Hz; auto).
    split; [exact Hfv|].
    intros z Hz. destruct (free_self _ _ _ Hz) as [Hz'|Hz']; [|auto].
    destruct (free_tsubBV_at _ _ _ _ Hz') as [Hz''|Hz'']; [|auto].
    exfalso. subst.
    assert (Hin : In fi Fs) by (eapply nth_error_In; eauto).
    rewrite (S3a_reffields_free _ _ H1 _ Hin) in Hz''. exact Hz''.
  - assert (Hfv : forall z, Elem z (fv (ExpNew C es)) -> in_env z g).
    { intros z Hz. apply fv_new in Hz. destruct Hz as [e0 [Hin Hz]].
      destruct (S3a_forall2_in _ _ _ H4 e0 Hin) as [T HT].
      destruct (HT HG) as [Hf _]. auto. }
    split; [exact Hfv|].
    intros z Hz. destruct (free_self _ _ _ Hz) as [Hz'|Hz']; [|auto].
    exfalso. exact Hz'.
  - destruct (IHHastype HG) as [Hf Hb].
    assert (Hfv : forall z, Elem z (fv (ExpLet e_x e)) -> in_env z g).
    { intros z Hz. simpl in Hz. apply S3a_union_iff in Hz. destruct Hz as [Hz|Hz]; [auto|].
      destruct (S3a_fresh (z :: nms ++ binds g)) as [y Hy].
      assert (Hy1 : ~ Elem y nms) by (intro Hc; apply Hy; right; apply in_or_app; left; exact Hc).
      assert (Hy2 : ~ in_env y g) by (intro Hc; apply Hy; right; apply in_or_app; right; exact Hc).
      assert (Hy3 : y <> z) by (intro Hc; apply Hy; left; symmetry; exact Hc).
      assert (HG' : GoodEnv (Cons y b g)) by (constructor; auto).
      destruct (H2 y Hy1 HG') as [Hf' _].
      assert (Hz' : Elem z (fv (unbind y e))) by (unfold unbind; apply fv_open_at; exact Hz).
      pose proof (Hf' z Hz') as Hin. unfold in_env in Hin. simpl in Hin.
      apply S3a_names_add_iff in Hin. destruct Hin as [Hin|Hin]; [congruence|exact Hin]. }
    split; [exact Hfv|].
    intros z Hz. destruct (free_self _ _ _ Hz) as [Hz'|Hz'].
    + eapply wf_fv; eauto.
    + apply Hfv. exact Hz'.
  - destruct (IHHastype HG) as [Hf _]. split; [exact Hf|].
    intros z Hz. eapply wf_fv; eauto.
Qed.


(* ===== S3b ===== *)

Lemma S3b_find_some : forall (A:Type) `{R : Referable A} (k:var) (l : list A) x, find k l = Some x -> In x l /\ ref x = k.
Proof.
  intros A R k l. induction l as [|a l IH]; intros x H.
  - unfold find in H. simpl in H. discriminate.
  - unfold find in H. simpl in H.
    destruct (k =? ref a) eqn:E.
    + inversion H; subst. split; [left; reflexivity|]. symmetry; apply Nat.eqb_eq; auto.
    + destruct (IH x H) as [H1 H2]. split; [right; auto| auto].
Qed.

Lemma S3b_find_cdecl : forall C D Is fs nd K mds nd2 D' Is' fs' nd' K' mds' nd2',
  find C RefCT = Some (RefCDecl C D Is fs nd K mds nd2) ->
  find C RefCT = Some (RefCDecl C D' Is' fs' nd' K' mds' nd2') ->
  D = D' /\ Is = Is' /\ fs = fs' /\ mds = mds'.
Proof.
  intros * H1 H2. rewrite H1 in H2. inversion H2; subst. auto.
Qed.

Lemma S3b_cok_meth : forall C D Is Fs nd K Ms nd2 m rt ps t e,
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) ->
  find m Ms = Some (MDefn (MDecl rt m ps t) e) ->
  MType_OK C (MDefn (MDecl rt m ps t) e).
Proof.
  intros * H1 H2. pose proof (cok _ _ _ _ _ _ _ _ H1) as H.
  inversion H; subst.
  destruct (S3b_find_some _ _ _ _ H2) as [Hin _].
  eapply Forall_forall in Hin; [exact Hin|].
  (* get Forall *)
  match goal with H : Forall (MType_OK _) _ |- _ => exact H end.
Qed.

Lemma S3b_cok_field : forall C D Is Fs nd K Ms nd2 fi,
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) ->
  In fi Fs -> FType_OK C fi.
Proof.
  intros * H1 H2. pose proof (cok _ _ _ _ _ _ _ _ H1) as H.
  inversion H; subst.
  match goal with H : Forall (FType_OK _) _ |- _ => eapply Forall_forall in H; [exact H|exact H2] end.
Qed.

Lemma S3b_wf_empty : forall b ps, WFtype Empty (TRefn b ps) -> fvP ps = empty.
Proof.
  intros b ps H.
  destruct (fvP ps) as [|z l] eqn:E; [reflexivity|].
  exfalso. pose proof (wf_fv _ _ H z) as H2. simpl in H2. rewrite E in H2.
  assert (Elem z (z :: l)) by (left; reflexivity).
  apply H2 in H0. exact H0.
Qed.

Lemma mtype_closed : forall m C ps t rt, mtype(m, C) = ps ~> t ~> rt ->
  fvP ps = empty /\ free t = empty /\ free rt = empty.
Proof.
  intros m C ps t rt H. induction H.
  - pose proof (S3b_cok_meth _ _ _ _ _ _ _ _ _ _ _ _ _ H H0) as HM.
    inversion HM; subst.
    repeat split; auto.
    match goal with W : WFtype Empty _ |- _ => apply (S3b_wf_empty _ _ W) end.
  - assumption.
Qed.

Lemma mtypei_closed : forall m I ps t rt, mtypei(m, I) = ps ~> t ~> rt ->
  fvP ps = empty /\ free t = empty /\ free rt = empty.
Proof.
  intros m I ps t rt H. inversion H; subst.
  pose proof (iok _ _ _ H0) as HI. inversion HI; subst.
  destruct (S3b_find_some _ _ _ _ H1) as [Hin _].
  match goal with F : Forall _ _ |- _ => eapply Forall_forall in F; [|exact Hin]; inversion F; subst end.
  repeat split; auto.
  match goal with W : WFtype Empty _ |- _ => apply (S3b_wf_empty _ _ W) end.
Qed.

Lemma reffields_closed : forall C Fs, Reffields C Fs -> forall fi, In fi Fs -> free (ReffieldType fi) = empty.
Proof.
  intros C Fs H. induction H; intros fi Hin.
  - destruct Hin.
  - apply in_app_or in Hin as [Hin|Hin].
    + apply IHReffields; auto.
    + pose proof (S3b_cok_field _ _ _ _ _ _ _ _ _ H Hin) as HF.
      inversion HF; subst. assumption.
Qed.

Lemma reffields_fun : forall C Fs Fs', Reffields C Fs -> Reffields C Fs' -> Fs = Fs'.
Proof.
  intros C Fs Fs' H. revert Fs'. induction H; intros Fs' H'.
  - inversion H'; subst; [reflexivity|].
    rewrite obj_notin_dom in *. discriminate.
  - inversion H'; subst.
    + rewrite obj_notin_dom in H. discriminate.
    + destruct (S3b_find_cdecl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H2) as (E1 & E2 & E3 & E4).
      subst. f_equal. apply IHReffields. assumption.
Qed.

Lemma reffields_nodup : forall C Fs, Reffields C Fs -> NoDup (refs Fs).
Proof.
  intros C Fs H. induction H.
  - constructor.
  - assumption.
Qed.

Lemma reffields_prefix : forall C' C Fs' Fs, ExtStar C' C -> Reffields C' Fs' -> Reffields C Fs ->
  exists rest, Fs' = Fs ++ rest.
Proof.
  intros C' C Fs' Fs H. revert Fs' Fs. induction H; intros Fs' Fs H1 H2.
  - exists nil. rewrite app_nil_r. eapply reffields_fun; eauto.
  - inversion H1; subst.
    + rewrite obj_notin_dom in H. discriminate.
    + destruct (S3b_find_cdecl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H3) as (E1 & E2 & E3 & E4).
      subst.
      destruct (IHExtStar _ _ H4 H2) as [rest Hr]. subst.
      exists (rest ++ fs0). rewrite app_assoc. reflexivity.
Qed.

Lemma nodup_nth_ref : forall (Fs : list RefFieldDecl) i j fi fj, NoDup (refs Fs) ->
  nth_error Fs i = Some fi -> nth_error Fs j = Some fj -> ref fi = ref fj -> i = j.
Proof.
  intros Fs i j fi fj Hnd Hi Hj Hr.
  apply (proj1 (NoDup_nth_error _) Hnd).
  - apply nth_error_Some. unfold refs. rewrite nth_error_map. rewrite Hi. discriminate.
  - unfold refs. rewrite !nth_error_map. rewrite Hi, Hj. cbn [option_map]. f_equal. exact Hr.
Qed.

Lemma extstar_trans : forall a b c, ExtStar a b -> ExtStar b c -> ExtStar a c.
Proof.
  intros a b c H. induction H; intros H2; [assumption|].
  eapply ES_step; eauto.
Qed.

Lemma extstar_subclass : forall a b, ExtStar a b -> SubClass (TClass a) (TClass b).
Proof.
  intros a b H. induction H.
  - apply SubCRefl.
  - eapply SubCTrans; [|exact IHExtStar]. eapply SubCInh; eauto.
Qed.

Lemma S3b_iface_stays : forall b1 b2, SubClass b1 b2 -> forall I, b1 = TInterface I -> b2 = TInterface I.
Proof.
  intros b1 b2 H. induction H; intros J E; subst; try discriminate; auto.
Qed.

Lemma S3b_subclass_ext : forall b1 b2, SubClass b1 b2 -> forall C' C, b1 = TClass C' -> b2 = TClass C -> ExtStar C' C.
Proof.
  intros b1 b2 H. induction H; intros X' X E1 E2; subst.
  - inversion E2; subst. apply ES_refl.
  - destruct b2 as [Y|J].
    + eapply extstar_trans; [apply IHSubClass1|apply IHSubClass2]; reflexivity.
    + pose proof (S3b_iface_stays _ _ H0 _ eq_refl). discriminate.
  - inversion E1; inversion E2; subst. eapply ES_step; [eauto|apply ES_refl].
  - discriminate.
Qed.

Lemma subclass_ext : forall C' C, SubClass (TClass C') (TClass C) -> ExtStar C' C.
Proof.
  intros. eapply S3b_subclass_ext; eauto.
Qed.

Lemma fjsub_class : forall C' C, FJSubtype (TNom (TClass C')) (TNom (TClass C)) -> ExtStar C' C.
Proof.
  intros C' C H. inversion H; subst. apply subclass_ext. assumption.
Qed.

Lemma S3b_subclass_iface : forall b1 b2, SubClass b1 b2 -> forall C' I, b1 = TClass C' -> b2 = TInterface I ->
  exists C'' D Is fs nd K mds nd2 i, ExtStar C' C'' /\
    find C'' RefCT = Some (RefCDecl C'' D Is fs nd K mds nd2) /\ nth_error Is i = Some I.
Proof.
  intros b1 b2 H. induction H; intros X' J0 E1 E2; subst; try discriminate.
  - destruct b2 as [Y|J].
    + destruct (IHSubClass2 _ _ eq_refl eq_refl) as (C'' & D & Is & fs & nd & K & mds & nd2 & i & H1 & H2 & H3).
      exists C'', D, Is, fs, nd, K, mds, nd2, i. repeat split; auto.
      eapply extstar_trans; [|exact H1]. apply subclass_ext. assumption.
    + pose proof (S3b_iface_stays _ _ H0 _ eq_refl). inversion H1; subst.
      apply IHSubClass1; reflexivity.
  - inversion E1; inversion E2; subst.
    exists X', D, Is, fs, noDupfs, K, mds, noDupMds, i. repeat split; auto. apply ES_refl.
Qed.

Lemma subclass_iface : forall C' I, SubClass (TClass C') (TInterface I) ->
  exists C'' D Is fs nd K mds nd2 i, ExtStar C' C'' /\
    find C'' RefCT = Some (RefCDecl C'' D Is fs nd K mds nd2) /\ nth_error Is i = Some I.
Proof.
  intros. eapply S3b_subclass_iface; eauto.
Qed.

Lemma S3b_mbody_def : forall m C e, mbody(m, C) = e ->
  exists C1 D Is Fs nd K Ms nd2 rt ps t,
    find C1 RefCT = Some (RefCDecl C1 D Is Fs nd K Ms nd2) /\
    find m Ms = Some (MDefn (MDecl rt m ps t) e).
Proof.
  intros m C e H. induction H.
  - exists C, D, Is, Fs, noDupfs, K, Ms, noDupMds, rt, ps, t. auto.
  - assumption.
Qed.

Lemma mbody_lc : forall m C e, mbody(m, C) = e -> forall w1 w2, isValue w1 -> isValue w2 ->
  isLC (subBV_at 1 w1 (subBV w2 e)).
Proof.
  intros m C e H w1 w2 Hw1 Hw2.
  destruct (S3b_mbody_def _ _ _ H) as (C1 & D & Is & Fs & nd & K & Ms & nd2 & rt & ps & t & Hf & Hm).
  pose proof (S3b_cok_meth _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Hm) as HM.
  inversion HM; subst.
  match goal with Hf2 : find C1 RefCT = Some _, Hm2 : find m _ = Some _ |- _ => rename Hf2 into Hf2; clear Hm2 end.
  match goal with Hy : forall y y', y <> y' -> Hastype _ _ _ |- _ =>
    pose proof (typing_lc _ _ _ (Hy 1 0 ltac:(lia))) as HL end.
  match goal with Hfv : fv e = empty |- _ =>
    assert (Heq : subFV 1 w1 (subFV 0 w2 (open_at (0 + 1) 1 (open_at 0 0 e))) = subBV_at (0 + 1) w1 (subBV_at 0 w2 e));
    [ apply subFV_open2; auto; rewrite Hfv; simpl; tauto | ] end.
  assert (HC : csub_ok (CCons 0 w2 (CCons 1 w1 CEmpty))) by (simpl; auto).
  pose proof (csubst_lc _ HC _ 0 HL) as HL2.
  simpl in HL2. unfold subBV. simpl in Heq. 
  simpl. rewrite <- Heq. exact HL2.
Qed.

Lemma S3b_nth_in_lc : forall es i ei, Forall (isLC_at 0) es -> nth_error es i = Some ei -> isLC_at 0 ei.
Proof.
  intros es i ei H Hn. eapply Forall_forall; [exact H|]. eapply nth_error_In; eauto.
Qed.

Lemma step_lc : forall a b, Step a b -> isLC a -> isLC b.
Proof.
  intros a b H. induction H; unfold isLC in *; simpl; intros HL.
  - apply IHStep. exact HL.
  - destruct (udelta_bc c w pf) as [b Hb]. rewrite Hb. simpl. auto.
  - destruct HL as [H1 H2]. split; [apply IHStep; auto | auto].
  - destruct HL as [H1 H2]. split; [auto | apply IHStep; auto].
  - destruct (bdelta_bc c v1 v2 pf) as [b Hb]. rewrite Hb. simpl. auto.
  - destruct HL as [H1 H2]. split; [apply IHStep; auto | auto].
  - destruct HL as [H1 H2]. split; [auto | apply IHStep; auto].
  - eapply mbody_lc; eauto.
  - pose proof (proj1 (isLC_at_new_iff 0 C es) HL) as HL2. eapply S3b_nth_in_lc; [exact HL2| eassumption].
  - apply IHStep. exact HL.
  - pose proof (proj1 (isLC_at_new_iff 0 C es) HL) as HL2. apply (proj2 (isLC_at_new_iff 0 C es')).
    apply Forall_forall. intros x Hx.
    apply In_nth_error in Hx as [j Hj].
    destruct (Nat.eq_dec j i) as [->|Hne].
    + rewrite H1 in Hj. inversion Hj; subst.
      apply IHStep. eapply S3b_nth_in_lc; [exact HL2|eassumption].
    + rewrite <- H2 in Hj; auto. eapply S3b_nth_in_lc; [exact HL2|eassumption].
  - destruct HL as [H1 H2]. split; [apply IHStep; auto | auto].
  - destruct HL as [H1 H2]. unfold subBV.
    apply isLC_subBV_at; auto.
Qed.

Lemma evals_lc : forall a b, EvalsTo a b -> isLC a -> isLC b.
Proof.
  intros a b H. induction H; intros HL; auto.
  apply IHEvalsTo. eapply step_lc; eauto.
Qed.


(* ===== S4 ===== *)

Inductive S4_Rep : expr -> expr -> Prop :=
| S4_Rep_v : forall a' a, isValue a -> isLC a' -> EvalsTo a' a -> S4_Rep a' a
| S4_Rep_bv : forall i, S4_Rep (BV i) (BV i)
| S4_Rep_fv : forall x, S4_Rep (FV x) (FV x)
| S4_Rep_un : forall o a' a, S4_Rep a' a -> S4_Rep (ExpUnOp o a') (ExpUnOp o a)
| S4_Rep_bin : forall o a1' a1 a2' a2, S4_Rep a1' a1 -> S4_Rep a2' a2 ->
    S4_Rep (ExpBinOp o a1' a2') (ExpBinOp o a1 a2)
| S4_Rep_inv : forall a1' a1 m a2' a2, S4_Rep a1' a1 -> S4_Rep a2' a2 ->
    S4_Rep (ExpMethodInvoc a1' m a2') (ExpMethodInvoc a1 m a2)
| S4_Rep_fld : forall a' a f, S4_Rep a' a -> S4_Rep (ExpFieldAccess a' f) (ExpFieldAccess a f)
| S4_Rep_new : forall c es' es, Forall2 S4_Rep es' es -> S4_Rep (ExpNew c es') (ExpNew c es)
| S4_Rep_let : forall a1' a1 a2' a2, S4_Rep a1' a1 -> S4_Rep a2' a2 ->
    S4_Rep (ExpLet a1' a2') (ExpLet a1 a2).

Lemma S4_Rep_ind' : forall (P : expr -> expr -> Prop),
  (forall a' a, isValue a -> isLC a' -> EvalsTo a' a -> P a' a) ->
  (forall i, P (BV i) (BV i)) ->
  (forall x, P (FV x) (FV x)) ->
  (forall o a' a, S4_Rep a' a -> P a' a -> P (ExpUnOp o a') (ExpUnOp o a)) ->
  (forall o a1' a1 a2' a2, S4_Rep a1' a1 -> P a1' a1 -> S4_Rep a2' a2 -> P a2' a2 ->
    P (ExpBinOp o a1' a2') (ExpBinOp o a1 a2)) ->
  (forall a1' a1 m a2' a2, S4_Rep a1' a1 -> P a1' a1 -> S4_Rep a2' a2 -> P a2' a2 ->
    P (ExpMethodInvoc a1' m a2') (ExpMethodInvoc a1 m a2)) ->
  (forall a' a f, S4_Rep a' a -> P a' a -> P (ExpFieldAccess a' f) (ExpFieldAccess a f)) ->
  (forall c es' es, Forall2 S4_Rep es' es -> Forall2 P es' es -> P (ExpNew c es') (ExpNew c es)) ->
  (forall a1' a1 a2' a2, S4_Rep a1' a1 -> P a1' a1 -> S4_Rep a2' a2 -> P a2' a2 ->
    P (ExpLet a1' a2') (ExpLet a1 a2)) ->
  forall a' a, S4_Rep a' a -> P a' a.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9.
  fix IH 3.
  intros a' a H.
  destruct H.
  - apply H1; assumption.
  - apply H2.
  - apply H3.
  - apply H4; auto.
  - apply H5; auto.
  - apply H6; auto.
  - apply H7; auto.
  - apply H8; auto.
    refine ((fix go es0 es1 (F : Forall2 S4_Rep es0 es1) {struct F} : Forall2 P es0 es1 :=
      match F in Forall2 _ l1 l2 return Forall2 P l1 l2 with
      | Forall2_nil _ => Forall2_nil _
      | Forall2_cons x y Hxy F' => Forall2_cons x y (IH x y Hxy) (go _ _ F')
      end) es' es H).
  - apply H9; auto.
Qed.

Lemma S4_rep_refl : forall a, S4_Rep a a.
Proof.
  intros a. induction a using expr_ind'.
  - apply S4_Rep_v; [exact I | exact I | apply Refl].
  - apply S4_Rep_v; [exact I | exact I | apply Refl].
  - apply S4_Rep_bv.
  - apply S4_Rep_fv.
  - apply S4_Rep_un; auto.
  - apply S4_Rep_bin; auto.
  - apply S4_Rep_fld; auto.
  - apply S4_Rep_inv; auto.
  - apply S4_Rep_new. induction H; constructor; auto.
  - apply S4_Rep_let; auto.
Qed.

Lemma S4_forall2_evals : forall es' es, Forall2 (fun a' a => isValue a -> EvalsTo a' a) es' es ->
  Forall isValue es -> Forall2 EvalsTo es' es.
Proof.
  intros es' es H. induction H; intros Hv.
  - constructor.
  - inversion Hv; subst. constructor; auto.
Qed.

Lemma S4_rep_value : forall a' a, S4_Rep a' a -> isValue a -> EvalsTo a' a.
Proof.
  intros a' a H. induction H using S4_Rep_ind'; intros Hv; simpl in Hv; try contradiction.
  - assumption.
  - apply evals_new. apply S4_forall2_evals; [assumption|]. apply (proj1 (isValue_new_iff c es)). exact Hv.
Qed.

Lemma S4_forall2_eq : forall es' es, Forall2 (fun a' a => isValue a' -> a = a') es' es ->
  Forall isValue es' -> es = es'.
Proof.
  intros es' es H. induction H; intros Hv.
  - reflexivity.
  - inversion Hv; subst. f_equal; auto.
Qed.

Lemma S4_rep_value' : forall a' a, S4_Rep a' a -> isValue a' -> a = a'.
Proof.
  intros a' a H. induction H using S4_Rep_ind'; intros Hv; simpl in Hv; try contradiction.
  - eapply value_evals; eassumption.
  - f_equal. apply S4_forall2_eq; [assumption|]. apply (proj1 (isValue_new_iff c es')). exact Hv.
Qed.

Lemma S4_rep_sub1 : forall e' w, isLC e' -> EvalsTo e' w -> isValue w ->
  forall p j, S4_Rep (subBV_at j e' p) (subBV_at j w p).
Proof.
  intros e' w H1 H2 H3 p. induction p using expr_ind'; intro j; simpl.
  - apply S4_rep_refl.
  - apply S4_rep_refl.
  - destruct (j =? i).
    + apply S4_Rep_v; assumption.
    + apply S4_Rep_bv.
  - apply S4_Rep_fv.
  - apply S4_Rep_un; auto.
  - apply S4_Rep_bin; auto.
  - apply S4_Rep_fld; auto.
  - apply S4_Rep_inv; auto.
  - apply S4_Rep_new. induction H; simpl; constructor; auto.
  - apply S4_Rep_let; auto.
Qed.

Lemma S4_rep_subst : forall a' a, S4_Rep a' a -> forall v, isValue v -> forall j,
  S4_Rep (subBV_at j v a') (subBV_at j v a).
Proof.
  intros a' a H. induction H using S4_Rep_ind'; intros v Hv j.
  - rewrite (subBV_lc a' 0 j v H0 (Nat.le_0_l j)).
    rewrite (subBV_lc a 0 j v (value_lc a H 0) (Nat.le_0_l j)).
    apply S4_Rep_v; assumption.
  - simpl. destruct (j =? i); [apply S4_rep_refl | apply S4_Rep_bv].
  - apply S4_Rep_fv.
  - simpl. apply S4_Rep_un; auto.
  - simpl. apply S4_Rep_bin; auto.
  - simpl. apply S4_Rep_inv; auto.
  - simpl. apply S4_Rep_fld; auto.
  - rewrite !subBV_new. apply S4_Rep_new.
    clear H. induction H0; simpl; constructor; auto.
  - simpl. apply S4_Rep_let; auto.
Qed.
Lemma S4_udelta_pi : forall c w (p1 p2 : isCompat c w), udelta c w p1 = udelta c w p2.
Proof.
  intros c w p1 p2. destruct p1. dependent destruction p2. reflexivity.
Qed.

Lemma S4_bdelta_pi : forall c v1 v2 (p1 p2 : isCompat2 c v1 v2), bdelta c v1 v2 p1 = bdelta c v1 v2 p2.
Proof.
  intros c v1 v2 p1 p2. destruct p1; dependent destruction p2; reflexivity.
Qed.

Lemma S4_find_inj : forall C D Is Fs nd K Ms nd2 D' Is' Fs' nd' K' Ms' nd2',
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) ->
  find C RefCT = Some (RefCDecl C D' Is' Fs' nd' K' Ms' nd2') ->
  D = D' /\ Ms = Ms'.
Proof.
  intros * H1 H2. rewrite H1 in H2. inversion H2. split; reflexivity.
Qed.

Lemma S4_mbody_fun : forall m C e, mbody(m, C) = e -> forall e', mbody(m, C) = e' -> e = e'.
Proof.
  intros m C e H. induction H; intros e' H'.
  - inversion H' as [C1 D1 Is1 m1 ps1 rt1 t1 e1 Fs1 K1 Ms1 nd1 nd2 F1 M1 | C1 D1 Is1 m1 e1 Fs1 K1 Ms1 nd1 nd2 F1 M1 B1].
    + destruct (S4_find_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H F1) as [-> ->].
      rewrite H0 in M1. inversion M1. reflexivity.
    + destruct (S4_find_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H F1) as [-> ->].
      rewrite H0 in M1. discriminate.
  - inversion H' as [C1 D1 Is1 m1 ps1 rt1 t1 e1 Fs1 K1 Ms1 nd1 nd2 F1 M1 | C1 D1 Is1 m1 e1 Fs1 K1 Ms1 nd1 nd2 F1 M1 B1].
    + destruct (S4_find_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H F1) as [-> ->].
      rewrite H0 in M1. discriminate.
    + destruct (S4_find_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H F1) as [-> ->].
      apply IHm_body. assumption.
Qed.

Lemma S4_unop_inv : forall c e w, EvalsTo (ExpUnOp c e) w -> isValue w ->
  exists v, isValue v /\ EvalsTo e v /\ EvalsTo (ExpUnOp c v) w.
Proof.
  intros c e w H. remember (ExpUnOp c e) as x. revert c e Heqx.
  induction H; intros c0 e0 Heq Hw; subst.
  - simpl in Hw. contradiction.
  - inversion H; subst.
    + destruct c0; destruct c. destruct (IHEvalsTo _ e' eq_refl Hw) as [v [Hv [K1 K2]]].
      exists v. split; [assumption|]. split; [|assumption].
      eapply AddStep; eassumption.
    + exists e0. split; [assumption|]. split; [apply Refl|].
      eapply AddStep; eassumption.
Qed.

Lemma S4_binop_inv : forall c e1 e2 w, EvalsTo (ExpBinOp c e1 e2) w -> isValue w ->
  exists v1 v2, isValue v1 /\ isValue v2 /\ EvalsTo e1 v1 /\ EvalsTo e2 v2 /\ EvalsTo (ExpBinOp c v1 v2) w.
Proof.
  intros c e1 e2 w H. remember (ExpBinOp c e1 e2) as x. revert c e1 e2 Heqx.
  induction H; intros c0 a1 a2 Heq Hw; subst.
  - simpl in Hw. contradiction.
  - inversion H; subst.
    + destruct (IHEvalsTo _ _ _ eq_refl Hw) as [v1 [v2 [Hv1 [Hv2 [K1 [K2 K3]]]]]].
      exists v1, v2. repeat split; try assumption.
      * eapply AddStep; eassumption.
    + destruct (IHEvalsTo _ _ _ eq_refl Hw) as [v1 [v2 [Hv1 [Hv2 [K1 [K2 K3]]]]]].
      exists v1, v2. repeat split; try assumption.
      * eapply AddStep; eassumption.
    + exists a1, a2. repeat split; try assumption; try apply Refl.
      eapply AddStep; eassumption.
Qed.

Lemma S4_nth_ext : forall (l l' : list expr), (forall n, nth_error l n = nth_error l' n) -> l = l'.
Proof.
  induction l as [|x l IH]; intros l' H.
  - destruct l' as [|y l']; [reflexivity|]. specialize (H 0). simpl in H. discriminate.
  - destruct l' as [|y l'].
    + specialize (H 0). simpl in H. discriminate.
    + pose proof (H 0) as H0. simpl in H0. inversion H0; subst.
      f_equal. apply IH. intros n. apply (H (S n)).
Qed.

Lemma S4_nth_app : forall i (es es' : list expr) (ei ei' : expr), nth_error es i = Some ei -> nth_error es' i = Some ei' ->
  (forall j, j <> i -> nth_error es j = nth_error es' j) -> length es = length es' ->
  exists l1 l2, es = l1 ++ ei :: l2 /\ es' = l1 ++ ei' :: l2.
Proof.
  induction i as [|i IH]; intros es es' ei ei' H1 H2 H3 H4.
  - destruct es as [|x es]; [discriminate|]. destruct es' as [|y es'']; [discriminate|].
    simpl in H1, H2. inversion H1; inversion H2; subst.
    exists nil, es. simpl. split; [reflexivity|]. 
    assert (es = es'').
    { apply S4_nth_ext. intros n. apply (H3 (S n)). lia. }
    subst. reflexivity.
  - destruct es as [|x es]; [discriminate|]. destruct es' as [|y es'']; [discriminate|].
    simpl in H1, H2.
    assert (x = y).
    { pose proof (H3 0) as H0. assert (0 <> S i) by lia. specialize (H0 H). simpl in H0. inversion H0. reflexivity. }
    subst y.
    destruct (IH es es'' ei ei' H1 H2) as [l1 [l2 [E1 E2]]].
    + intros j Hj. apply (H3 (S j)). lia.
    + simpl in H4. lia.
    + exists (x :: l1), l2. simpl. rewrite E1, E2. split; reflexivity.
Qed.

Ltac S4_vns := match goal with [ Hv : isValue ?x, Hs : Step ?x _ |- _ ] => exact (False_rect _ (value_no_step _ _ Hv Hs)) end.

Lemma S4_unop_val : forall c w0 (pf : isCompat c w0) w, isValue w0 -> EvalsTo (ExpUnOp c w0) w -> isValue w ->
  EvalsTo (udelta c w0 pf) w.
Proof.
  intros c w0 pf w Hv0 Hev Hw. destruct c.
  inversion Hev as [|a b d Hs Hrest]; subst.
  - simpl in Hw. contradiction.
  - inversion Hs; subst.
    + exfalso; S4_vns.
    + destruct c. rewrite (S4_udelta_pi _ _ pf pf0). assumption.
Qed.

Lemma S4_binop_val : forall c v1 v2 (pf : isCompat2 c v1 v2) w, isValue v1 -> isValue v2 ->
  EvalsTo (ExpBinOp c v1 v2) w -> isValue w -> EvalsTo (bdelta c v1 v2 pf) w.
Proof.
  intros c v1 v2 pf w Hv1 Hv2 Hev Hw.
  inversion Hev as [|a b d Hs Hrest]; subst.
  - simpl in Hw. contradiction.
  - inversion Hs; subst.
    + exfalso; S4_vns.
    + exfalso; S4_vns.
    + rewrite (S4_bdelta_pi _ _ _ pf pf0). assumption.
Qed.

Lemma S4_invoc_val : forall C es m v body w, mbody(m, C) = body -> isValue v -> isValue (ExpNew C es) ->
  EvalsTo (ExpMethodInvoc (ExpNew C es) m v) w -> isValue w ->
  EvalsTo (subBV_at 1 (ExpNew C es) (subBV v body)) w.
Proof.
  intros C es m v body w Hb Hv Hn Hev Hw.
  inversion Hev as [|a b d Hs Hrest]; subst.
  - simpl in Hw. contradiction.
  - inversion Hs; subst.
    + exfalso; S4_vns.
    + exfalso; S4_vns.
    + rewrite (S4_mbody_fun _ _ _ Hb _ H4). assumption.
Qed.

Lemma S4_field_val : forall C Fs es fi i ei w, Reffields C Fs -> nth_error Fs i = Some fi ->
  nth_error es i = Some ei -> isValue (ExpNew C es) ->
  EvalsTo (ExpFieldAccess (ExpNew C es) (ref fi)) w -> isValue w -> EvalsTo ei w.
Proof.
  intros C Fs es fi i ei w H1 H2 H3 Hn Hev Hw.
  inversion Hev as [|a b d Hs Hrest]; subst.
  - simpl in Hw. contradiction.
  - inversion Hs; subst.
    + assert (Fs0 = Fs) by (eapply reffields_fun; eassumption). subst Fs0.
      assert (i0 = i).
      { eapply nodup_nth_ref; [eapply reffields_nodup; eassumption | eassumption | eassumption | assumption]. }
      subst i0. rewrite H3 in H8. inversion H8; subst. assumption.
    + exfalso; S4_vns.
Qed.

Lemma S4_f2conv : forall n es vs, Forall2 (fun e w => exists k, k <= n /\ EvalsToN k e w) es vs -> Forall2 EvalsTo es vs.
Proof.
  intros n es vs H. induction H; constructor.
  - destruct H as [k [_ Hk]]. eapply evalsN_evals; eassumption.
  - assumption.
Qed.

Lemma S4_invoc_assemble : forall m e2 e1' C es w2 body w,
  EvalsTo e1' (ExpNew C es) -> isValue (ExpNew C es) -> EvalsTo e2 w2 -> isValue w2 -> mbody(m, C) = body ->
  EvalsTo (subBV_at 1 (ExpNew C es) (subBV w2 body)) w ->
  EvalsTo (ExpMethodInvoc e1' m e2) w.
Proof.
  intros m e2 e1' C es w2 body w H1 H2 H3 H4 H5 H6.
  eapply evals_trans; [apply evals_invoc1; exact H1|].
  eapply evals_trans; [apply evals_invoc2; [exact H2 | exact H3]|].
  eapply AddStep; [eapply Refc_Invok3; eassumption | exact H6].
Qed.

Lemma S4_step_det : forall e e2, Step e e2 -> forall w, EvalsTo e w -> isValue w -> EvalsTo e2 w.
Proof.
  intros e e2 HS. induction HS as [ | c w0 pf Hw0 | | | | | | | | | | | ]; intros w Hev Hw.
  - destruct (S4_unop_inv _ _ _ Hev Hw) as [v [Hv [K1 K2]]].
    eapply evals_trans; [apply evals_un; apply IHHS; eassumption | exact K2].
  - exact (S4_unop_val _ _ pf w Hw0 Hev Hw).
  - destruct (S4_binop_inv _ _ _ _ Hev Hw) as [v1 [v2 [Hv1 [Hv2 [K1 [K2 K3]]]]]].
    eapply evals_trans; [apply evals_bin1; apply IHHS; eassumption |].
    eapply evals_trans; [apply evals_bin2; [exact Hv1 | exact K2] | exact K3].
  - destruct (S4_binop_inv _ _ _ _ Hev Hw) as [v1 [v2 [Hv1 [Hv2 [K1 [K2 K3]]]]]].
    pose proof (value_evals _ _ H K1). subst v1.
    eapply evals_trans; [apply evals_bin2; [exact H | apply IHHS; eassumption] | exact K3].
  - exact (S4_binop_val _ _ _ pf w H H0 Hev Hw).
  - apply evals_iff_N in Hev as [n Hev].
    destruct (invoc_path _ _ _ _ _ Hev Hw) as [n1 [n2 [n3 [C [es [w2 [body [_ [_ [_ [K1 [K2 [K3 [K4 [K5 K6]]]]]]]]]]]]]]].
    eapply S4_invoc_assemble; try eassumption.
    + apply IHHS; [eapply evalsN_evals; exact K1 | exact K2].
    + eapply evalsN_evals; exact K3.
    + eapply evalsN_evals; exact K6.
  - apply evals_iff_N in Hev as [n Hev].
    destruct (invoc_path _ _ _ _ _ Hev Hw) as [n1 [n2 [n3 [C [es [w2 [body [_ [_ [_ [K1 [K2 [K3 [K4 [K5 K6]]]]]]]]]]]]]]].
    destruct (value_evalsN _ _ _ H K1) as [_ Heq]. subst v.
    eapply S4_invoc_assemble; try eassumption.
    + apply Refl.
    + apply IHHS; [eapply evalsN_evals; exact K3 | exact K4].
    + eapply evalsN_evals; exact K6.
  - exact (S4_invoc_val _ _ _ _ _ _ H H0 H1 Hev Hw).
  - exact (S4_field_val _ _ _ _ _ _ _ H H0 H1 H2 Hev Hw).
  - apply evals_iff_N in Hev as [n Hev].
    destruct (field_path _ _ _ _ Hev Hw) as [n1 [C [es [Fs [i [fi [_ [K1 [K2 [K3 [K4 [K5 K6]]]]]]]]]]]].
    subst f.
    eapply evals_trans; [apply evals_field; apply IHHS; [eapply evalsN_evals; exact K1 | exact K2] |].
    eapply AddStep; [eapply Refc_Field; eassumption | apply Refl].
  - destruct (S4_nth_app _ _ _ _ _ H H0 H1 H2) as [l1 [l2 [E1 E2]]]. subst es es'.
    apply evals_iff_N in Hev as [n Hev].
    destruct (new_path _ _ _ _ Hev Hw) as [vs [Hvs [HF HV]]]. subst w.
    destruct (Forall2_app_inv_l _ _ HF) as [vs1 [vs2 [HF1 [HF2 Hvs]]]]. subst vs.
    inversion HF2 as [|x y l l' Hxy HF3]; subst.
    destruct Hxy as [k [_ Hk]].
    apply Forall_app in HV as [HV1 HV2]. inversion HV2; subst.
    apply evals_new. apply Forall2_app.
    + eapply S4_f2conv; exact HF1.
    + constructor; [apply IHHS; [eapply evalsN_evals; exact Hk | assumption] | eapply S4_f2conv; exact HF3].
  - apply evals_iff_N in Hev as [n Hev].
    destruct (let_path _ _ _ _ Hev Hw) as [n1 [n2 [w1 [_ [_ [K1 [K2 K3]]]]]]].
    eapply evals_trans; [apply evals_let; apply IHHS; [eapply evalsN_evals; exact K1 | exact K2] |].
    eapply AddStep; [apply ELetV; exact K2 | eapply evalsN_evals; exact K3].
  - apply evals_iff_N in Hev as [n Hev].
    destruct (let_path _ _ _ _ Hev Hw) as [n1 [n2 [w1 [_ [_ [K1 [K2 K3]]]]]]].
    destruct (value_evalsN _ _ _ H K1) as [_ Heq]. subst w1.
    eapply evalsN_evals; exact K3.
Qed.

Ltac S4_invRep HR :=
  inversion HR as [ra1 ra2 Hv0 Hl0 He0 | ri | rx | ro ra1 ra2 R1 | ro ra1 ra2 rb1 rb2 R1 R2
    | ra1 ra2 rm rb1 rb2 R1 R2 | ra1 ra2 rf R1 | rc res1 res2 R1 | ra1 ra2 rb1 rb2 R1 R2 ]; subst;
  [ solve [simpl in Hv0; contradiction] | repeat match goal with [ o : UnOp |- _ ] => destruct o end ].

Lemma S4_f2_evals_refl : forall l : list expr, Forall2 EvalsTo l l.
Proof. induction l; constructor; [apply Refl | assumption]. Qed.

Lemma S4_fwd : forall a a2, Step a a2 -> forall a', S4_Rep a' a ->
  exists a2', EvalsTo a' a2' /\ S4_Rep a2' a2.
Proof.
  intros a a2 HS. induction HS as [ | c w0 pf Hw0 | | | | | | | | | | | ]; intros a' HR.
  - S4_invRep HR. destruct (IHHS _ R1) as [x [K1 K2]].
    eexists (ExpUnOp _ x). split; [apply evals_un; exact K1 | apply S4_Rep_un; exact K2].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 Hw0) as K.
    exists (udelta _ w0 pf). split; [|apply S4_rep_refl].
    eapply evals_trans; [apply evals_un; exact K|].
    eapply AddStep; [apply EUnOp2; exact Hw0 | apply Refl].
  - S4_invRep HR. destruct (IHHS _ R1) as [x [K1 K2]].
    eexists (ExpBinOp _ x _). split; [apply evals_bin1; exact K1 | apply S4_Rep_bin; [exact K2 | exact R2]].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 H) as K0. destruct (IHHS _ R2) as [x [K1 K2]].
    eexists (ExpBinOp _ _ x). split.
    + eapply evals_trans; [apply evals_bin1; exact K0 | apply evals_bin2; [exact H | exact K1]].
    + apply S4_Rep_bin; [apply S4_rep_refl | exact K2].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 H) as K0. pose proof (S4_rep_value _ _ R2 H0) as K1.
    eexists. split; [|apply S4_rep_refl].
    eapply evals_trans; [apply evals_bin1; exact K0|].
    eapply evals_trans; [apply evals_bin2; [exact H | exact K1]|].
    eapply AddStep; [apply EBinOp3; assumption | apply Refl].
  - S4_invRep HR. destruct (IHHS _ R1) as [x [K1 K2]].
    eexists (ExpMethodInvoc x _ _). split; [apply evals_invoc1; exact K1 | apply S4_Rep_inv; [exact K2 | exact R2]].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 H) as K0. destruct (IHHS _ R2) as [x [K1 K2]].
    eexists (ExpMethodInvoc _ _ x). split.
    + eapply evals_trans; [apply evals_invoc1; exact K0 | apply evals_invoc2; [exact H | exact K1]].
    + apply S4_Rep_inv; [apply S4_rep_refl | exact K2].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 H1) as K0. pose proof (S4_rep_value _ _ R2 H0) as K1.
    eexists. split; [|apply S4_rep_refl].
    eapply evals_trans; [apply evals_invoc1; exact K0|].
    eapply evals_trans; [apply evals_invoc2; [exact H1 | exact K1]|].
    eapply AddStep; [eapply Refc_Invok3; eassumption | apply Refl].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 H2) as K0.
    eexists. split; [|apply S4_rep_refl].
    eapply evals_trans; [apply evals_field; exact K0|].
    eapply AddStep; [exact (Refc_Field C Fs es fi ei i H H0 H1 H2) | apply Refl].
  - S4_invRep HR. destruct (IHHS _ R1) as [x [K1 K2]].
    eexists (ExpFieldAccess x _). split; [apply evals_field; exact K1 | apply S4_Rep_fld; exact K2].
  - destruct (S4_nth_app _ _ _ _ _ H H0 H1 H2) as [l1 [l2 [E1 E2]]]. subst es es'.
    inversion HR as [ra1 ra2 Hv0 Hl0 He0 | ri | rx | ro ra1 ra2 R1 | ro ra1 ra2 rb1 rb2 R1 R2
    | ra1 ra2 rm rb1 rb2 R1 R2 | ra1 ra2 rf R1 | rc res1 res2 R1 | ra1 ra2 rb1 rb2 R1 R2 ]; subst.
    + exfalso. eapply value_no_step; [exact Hv0|].
      eapply RefRC_New_Arg; [exact HS | exact H | exact H0 | exact H1 | exact H2].
    + destruct (Forall2_app_inv_r _ _ R1) as [r1 [r2 [F1 [F2 E]]]]. subst res1.
      inversion F2 as [|x y r r' Hxy F3]; subst.
      destruct (IHHS _ Hxy) as [z [K1 K2]].
      exists (ExpNew C (r1 ++ z :: r)). split.
      * apply evals_new. apply Forall2_app; [apply S4_f2_evals_refl|]. constructor; [exact K1 | apply S4_f2_evals_refl].
      * apply S4_Rep_new. apply Forall2_app; [exact F1|]. constructor; [exact K2 | exact F3].
  - S4_invRep HR. destruct (IHHS _ R1) as [x [K1 K2]].
    eexists (ExpLet x _). split; [apply evals_let; exact K1 | apply S4_Rep_let; [exact K2 | exact R2]].
  - S4_invRep HR. pose proof (S4_rep_value _ _ R1 H) as K0.
    eexists. split.
    + eapply evals_trans; [apply evals_let; exact K0|].
      eapply AddStep; [apply ELetV; exact H | apply Refl].
    + apply S4_rep_subst; [exact R2 | exact H].
Qed.

Lemma S4_back_v : forall a' a2', Step a' a2' -> forall a, isValue a -> isLC a' -> EvalsTo a' a ->
  exists a2, EvalsTo a a2 /\ S4_Rep a2' a2.
Proof.
  intros a' a2' HS a Hv Hl He. exists a. split; [apply Refl|].
  apply S4_Rep_v; [exact Hv | eapply step_lc; eassumption | eapply S4_step_det; eassumption].
Qed.

Ltac S4_invRep2 HR HS0 :=
  inversion HR as [ra1 ra2 Hv0 Hl0 He0 | ri | rx | ro ra1 ra2 R1 | ro ra1 ra2 rb1 rb2 R1 R2
    | ra1 ra2 rm rb1 rb2 R1 R2 | ra1 ra2 rf R1 | rc res1 res2 R1 | ra1 ra2 rb1 rb2 R1 R2 ]; subst;
  [ solve [eapply S4_back_v; eassumption] | repeat match goal with [ o : UnOp |- _ ] => destruct o end ].

Lemma S4_back : forall a' a2', Step a' a2' -> forall a, S4_Rep a' a ->
  exists a2, EvalsTo a a2 /\ S4_Rep a2' a2.
Proof.
  intros a' a2' HS0. pose proof HS0 as HS1. revert HS1.
  induction HS0 as [ | c w0 pf Hw0 | | | | | | | | | | | ]; intros HS1 a HR.
  - S4_invRep2 HR HS1. destruct (IHHS0 HS0 _ R1) as [x [K1 K2]].
    eexists (ExpUnOp _ x). split; [apply evals_un; exact K1 | apply S4_Rep_un; exact K2].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 Hw0) as E. subst.
    eexists. split; [|apply S4_rep_refl].
    eapply AddStep; [apply EUnOp2; exact Hw0 | apply Refl].
  - S4_invRep2 HR HS1. destruct (IHHS0 HS0 _ R1) as [x [K1 K2]].
    eexists (ExpBinOp _ x _). split; [apply evals_bin1; exact K1 | apply S4_Rep_bin; [exact K2 | exact R2]].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 H) as E. subst.
    destruct (IHHS0 HS0 _ R2) as [x [K1 K2]].
    eexists (ExpBinOp _ _ x). split.
    + apply evals_bin2; [exact H | exact K1].
    + apply S4_Rep_bin; [apply S4_rep_refl | exact K2].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 H) as E1. pose proof (S4_rep_value' _ _ R2 H0) as E2. subst.
    eexists. split; [|apply S4_rep_refl].
    eapply AddStep; [apply EBinOp3; assumption | apply Refl].
  - S4_invRep2 HR HS1. destruct (IHHS0 HS0 _ R1) as [x [K1 K2]].
    eexists (ExpMethodInvoc x _ _). split; [apply evals_invoc1; exact K1 | apply S4_Rep_inv; [exact K2 | exact R2]].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 H) as E. subst.
    destruct (IHHS0 HS0 _ R2) as [x [K1 K2]].
    eexists (ExpMethodInvoc _ _ x). split.
    + apply evals_invoc2; [exact H | exact K1].
    + apply S4_Rep_inv; [apply S4_rep_refl | exact K2].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 H1) as E1. pose proof (S4_rep_value' _ _ R2 H0) as E2. subst.
    eexists. split; [|apply S4_rep_refl].
    eapply AddStep; [eapply Refc_Invok3; eassumption | apply Refl].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 H2) as E. subst.
    eexists. split; [|apply S4_rep_refl].
    eapply AddStep; [exact (Refc_Field C Fs es fi ei i H H0 H1 H2) | apply Refl].
  - S4_invRep2 HR HS1. destruct (IHHS0 HS0 _ R1) as [x [K1 K2]].
    eexists (ExpFieldAccess x _). split; [apply evals_field; exact K1 | apply S4_Rep_fld; exact K2].
  - destruct (S4_nth_app _ _ _ _ _ H H0 H1 H2) as [l1 [l2 [E1 E2]]]. subst es es'.
    S4_invRep2 HR HS1.
    destruct (Forall2_app_inv_l _ _ R1) as [r1 [r2 [F1 [F2 E]]]]. subst res2.
    inversion F2 as [|x y r r' Hxy F3]; subst.
    destruct (IHHS0 HS0 _ Hxy) as [z [K1 K2]].
    exists (ExpNew C (r1 ++ z :: r')). split.
    + apply evals_new. apply Forall2_app; [apply S4_f2_evals_refl|]. constructor; [exact K1 | apply S4_f2_evals_refl].
    + apply S4_Rep_new. apply Forall2_app; [exact F1|]. constructor; [exact K2 | exact F3].
  - S4_invRep2 HR HS1. destruct (IHHS0 HS0 _ R1) as [x [K1 K2]].
    eexists (ExpLet x _). split; [apply evals_let; exact K1 | apply S4_Rep_let; [exact K2 | exact R2]].
  - S4_invRep2 HR HS1. pose proof (S4_rep_value' _ _ R1 H) as E. subst.
    eexists. split.
    + eapply AddStep; [apply ELetV; exact H | apply Refl].
    + apply S4_rep_subst; [exact R2 | exact H].
Qed.

Lemma S4_rep_evals_fwd : forall a z, EvalsTo a z -> isValue z -> forall a', S4_Rep a' a -> EvalsTo a' z.
Proof.
  intros a z H. induction H; intros Hz a' HR.
  - eapply S4_rep_value; eassumption.
  - destruct (S4_fwd _ _ H _ HR) as [x [K1 K2]].
    eapply evals_trans; [exact K1 | apply IHEvalsTo; assumption].
Qed.

Lemma S4_rep_evals_back : forall a' z, EvalsTo a' z -> isValue z -> forall a, S4_Rep a' a -> EvalsTo a z.
Proof.
  intros a' z H. induction H; intros Hz a HR.
  - rewrite (S4_rep_value' _ _ HR Hz). apply Refl.
  - destruct (S4_back _ _ H _ HR) as [x [K1 K2]].
    eapply evals_trans; [exact K1 | apply IHEvalsTo; assumption].
Qed.

Lemma eval_subst_fwd : forall e' w, isLC e' -> EvalsTo e' w -> isValue w ->
  forall p j z, isValue z -> EvalsTo (subBV_at j w p) z -> EvalsTo (subBV_at j e' p) z.
Proof.
  intros e' w H1 H2 H3 p j z Hz H.
  eapply S4_rep_evals_fwd; [exact H | exact Hz | apply S4_rep_sub1; assumption].
Qed.

Lemma eval_subst_back : forall e' w, isLC e' -> EvalsTo e' w -> isValue w ->
  forall p j z, isValue z -> EvalsTo (subBV_at j e' p) z -> EvalsTo (subBV_at j w p) z.
Proof.
  intros e' w H1 H2 H3 p j z Hz H.
  eapply S4_rep_evals_back; [exact H | exact Hz | apply S4_rep_sub1; assumption].
Qed.

Lemma pe_subst_fwd : forall e' w, isLC e' -> EvalsTo e' w -> isValue w ->
  forall ps j, PEvalsTrue (psubBV_at j w ps) -> PEvalsTrue (psubBV_at j e' ps).
Proof.
  intros e' w H1 H2 H3 ps j. induction ps as [|p ps IH]; simpl; intros H.
  - constructor.
  - inversion H; subst. constructor.
    + eapply eval_subst_fwd; try eassumption. exact I.
    + apply IH. assumption.
Qed.

Lemma pe_subst_back : forall e' w, isLC e' -> EvalsTo e' w -> isValue w ->
  forall ps j, PEvalsTrue (psubBV_at j e' ps) -> PEvalsTrue (psubBV_at j w ps).
Proof.
  intros e' w H1 H2 H3 ps j. induction ps as [|p ps IH]; simpl; intros H.
  - constructor.
  - inversion H; subst. constructor.
    + eapply eval_subst_back; try eassumption. exact I.
    + apply IH. assumption.
Qed.

Lemma denotes_tsubBV_equiv : forall e' w, isLC e' -> EvalsTo e' w -> isValue w ->
  forall t j v, isValue v -> (Denotes (tsubBV_at j w t) v <-> Denotes (tsubBV_at j e' t) v).
Proof.
  intros e' w H1 H2 H3 t j v Hv. destruct t as [b ps]. simpl.
  pose proof (value_lc v Hv 0) as Hlv.
  pose proof (evals_lc _ _ H2 H1) as Hlw.
  assert (Hc1 : psubBV v (psubBV_at (j + 1) w ps) = psubBV_at (j + 1) w (psubBV v ps)).
  { unfold psubBV. apply psubBV_comm; [lia | exact Hlv | exact Hlw]. }
  assert (Hc2 : psubBV v (psubBV_at (j + 1) e' ps) = psubBV_at (j + 1) e' (psubBV v ps)).
  { unfold psubBV. apply psubBV_comm; [lia | exact Hlv | exact H1]. }
  split; intros H.
  - eapply denotes_pred_change; [exact H|]. rewrite Hc2.
    apply pe_subst_fwd with (w := w); [assumption | assumption | assumption|].
    rewrite <- Hc1. eapply denotes_pe; exact H.
  - eapply denotes_pred_change; [exact H|]. rewrite Hc1.
    apply pe_subst_back with (e' := e'); [assumption | assumption | assumption|].
    rewrite <- Hc2. eapply denotes_pe; exact H.
Qed.


(* ===== S5 ===== *)
(** ===== S5: dynamic dispatch ===== *)

Lemma S5_find_spec : forall {A} {R : Referable A} (k : var) (l : list A) x,
  find k l = Some x -> In x l /\ ref x = k.
Proof.
  intros A R k l. induction l as [|a l IH]; intros x H; simpl in H.
  - discriminate.
  - destruct (k =? ref a) eqn:E.
    + inversion H; subst. split; [left; reflexivity|]. apply Nat.eqb_eq in E. auto.
    + apply IH in H. destruct H. split; [right; auto| auto].
Qed.

Definition S5_sup (c : RefClassDecl) : ClassName :=
  match c with RefCDecl _ d _ _ _ _ _ _ => d end.
Definition S5_ms (c : RefClassDecl) : list MethodDefn :=
  match c with RefCDecl _ _ _ _ _ _ ms _ => ms end.

Lemma S5_cdecl_det : forall C D Is Fs nd K Ms nd2 D' Is' Fs' nd' K' Ms' nd2',
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) ->
  find C RefCT = Some (RefCDecl C D' Is' Fs' nd' K' Ms' nd2') -> D = D' /\ Ms = Ms'.
Proof.
  intros * H1 H2. rewrite H1 in H2.
  split.
  - exact (f_equal (fun o => match o with Some c => S5_sup c | None => 0 end) H2).
  - exact (f_equal (fun o => match o with Some c => S5_ms c | None => nil end) H2).
Qed.

Lemma S5_mtype_fun : forall m C ps t rt, mtype(m, C) = ps ~> t ~> rt ->
  forall ps' t' rt', mtype(m, C) = ps' ~> t' ~> rt' -> ps = ps' /\ t = t' /\ rt = rt'.
Proof.
  intros m C ps t rt H. induction H; intros ps' t' rt' H'.
  - inversion H'; subst.
    + destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H1) as [E1 E2]. subst.
      rewrite H0 in H2. inversion H2. auto.
    + destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H1) as [E1 E2]. subst.
      rewrite H0 in H2. discriminate.
  - inversion H'; subst.
    + destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H2) as [E1 E2]. subst.
      rewrite H0 in H3. discriminate.
    + destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H2) as [E1 E2]. subst.
      eapply IHm_type; eauto.
Qed.

(* existence of the super signature *)
Lemma S5_mtype_up : forall d C, ExtStar d C -> forall m ps t rt, mtype(m, C) = ps ~> t ~> rt ->
  exists ps' t' rt', mtype(m, d) = ps' ~> t' ~> rt'.
Proof.
  intros d C H. induction H; intros m ps t rt Hm.
  - eauto.
  - destruct (IHExtStar m ps t rt Hm) as (ps' & t' & rt' & Hd).
    destruct (find m mds) eqn:Ef.
    + destruct (S5_find_spec _ _ _ Ef) as [_ Hr].
      destruct m0 as [[rt0 m0 ps0 t0] e0]. simpl in Hr. subst m0.
      exists ps0, t0, rt0. eapply mty_ok; eauto.
    + exists ps', t', rt'. eapply mty_no_override; eauto.
Qed.

(* the defining class of the dispatched body *)
Lemma S5_mbody_def : forall m C' body, mbody(m, C') = body ->
  exists C1 D1 Is Fs nd K Ms nd2 ps1 t1 rt1,
    find C1 RefCT = Some (RefCDecl C1 D1 Is Fs nd K Ms nd2) /\
    find m Ms = Some (MDefn (MDecl rt1 m ps1 t1) body) /\
    ExtStar C' C1 /\ mtype(m, C') = ps1 ~> t1 ~> rt1.
Proof.
  intros m C' body H. induction H.
  - destruct (S5_find_spec _ _ _ H0) as [_ Hr]. simpl in Hr.
    do 11 eexists. split; [exact H|]. split; [exact H0|]. split; [constructor|].
    eapply mty_ok; eauto.
  - destruct IHm_body as (C1 & D1 & Is1 & Fs1 & nd1 & K1 & Ms1 & nd21 & ps1 & t1 & rt1 & G1 & G2 & G3 & G4).
    do 11 eexists. split; [exact G1|]. split; [exact G2|]. split.
    + eapply ES_step; eauto.
    + eapply mty_no_override; eauto.
Qed.

(* ---- the semantic dispatch relation ---- *)
Definition S5_Disp (c : ClassName) (psA : preds) (tA rtA : type) (psB : preds) (tB rtB : type) : Prop :=
  forall es, isValue (ExpNew c es) ->
    Denotes (TRefn (TNom (TClass c)) psB) (ExpNew c es) ->
    Denotes (TRefn (TNom (TClass c)) psA) (ExpNew c es) /\
    (forall w2, Denotes (tsubBV (ExpNew c es) tB) w2 -> Denotes (tsubBV (ExpNew c es) tA) w2) /\
    (forall w2 v, Denotes (tsubBV (ExpNew c es) tB) w2 ->
       Denotes (tsubBV_at 1 (ExpNew c es) (tsubBV w2 rtA)) v ->
       Denotes (tsubBV_at 1 (ExpNew c es) (tsubBV w2 rtB)) v).

Lemma S5_Disp_refl : forall c ps t rt, S5_Disp c ps t rt ps t rt.
Proof.
  intros c ps t rt es Hv Hd. repeat split; auto.
Qed.

Lemma S5_Disp_trans : forall c psA tA rtA psB tB rtB psC tC rtC,
  S5_Disp c psA tA rtA psB tB rtB -> S5_Disp c psB tB rtB psC tC rtC ->
  S5_Disp c psA tA rtA psC tC rtC.
Proof.
  intros c psA tA rtA psB tB rtB psC tC rtC H1 H2 es Hv Hd.
  destruct (H2 es Hv Hd) as (Hi2 & Hii2 & Hiii2).
  destruct (H1 es Hv Hi2) as (Hi1 & Hii1 & Hiii1).
  split; [exact Hi1|split].
  - intros w2 Hw. apply Hii1. apply Hii2. exact Hw.
  - intros w2 v Hw Hr. apply Hiii2; [exact Hw|]. apply Hiii1; [apply Hii2; exact Hw|exact Hr].
Qed.

Lemma S5_up : forall c X ps v, ExtStar c X -> Denotes (TRefn (TNom (TClass c)) ps) v ->
  Denotes (TRefn (TNom (TClass X)) ps) v.
Proof.
  intros c X ps v H Hd. eapply DenotesUpcast; [exact Hd|].
  constructor. apply extstar_subclass. exact H.
Qed.

Lemma S5_rebase : forall b ps c es, isValue (ExpNew c es) -> Denotes (TRefn b ps) (ExpNew c es) ->
  Denotes (TRefn (TNom (TClass c)) ps) (ExpNew c es).
Proof.
  intros b ps c es Hv Hd.
  destruct (denotes_new_inv _ _ _ _ Hd) as (Fs & HF & HD & _).
  eapply denotes_new_intro; eauto.
  eapply denotes_pe; eauto.
Qed.

Lemma S5_ct1 : forall t y a, free t = empty -> isValue a ->
  ctsubst (CCons y a CEmpty) (openT_at 0 y t) = tsubBV a t.
Proof.
  intros t y a Hf Ha. simpl. apply tsubFV_openT_at; [|exact Ha]. rewrite Hf. simpl. tauto.
Qed.

Lemma S5_ct2 : forall t y y' a b, y <> y' -> free t = empty -> isValue a -> isValue b ->
  ctsubst (CCons y' b (CCons y a CEmpty)) (openT_at 1 y (openT_at 0 y' t)) = tsubBV_at 1 a (tsubBV b t).
Proof.
  intros t y y' a b Hne Hf Ha Hb. simpl. apply tsubFV_openT2; auto; rewrite Hf; simpl; tauto.
Qed.

Lemma S5_link : forall X c psA tA rtA psB tB rtB, ExtStar c X ->
  fvP psB = empty -> free tB = empty -> free rtB = empty -> free tA = empty -> free rtA = empty ->
  Subtype Empty (TRefn (TNom (TClass X)) psB) (TRefn (TNom (TClass X)) psA) ->
  subtype_under (TRefn (TNom (TClass X)) psB) tB tA ->
  subtype_under2 (TRefn (TNom (TClass X)) psB) tB rtA rtB ->
  S5_Disp c psA tA rtA psB tB rtB.
Proof.
  intros X c psA tA rtA psB tB rtB Hext HfP HftB HfrB HftA HfrA Hs1 Hs2 Hs3 es Hval Hd.
  set (recv := ExpNew c es) in *.
  assert (Hdx : Denotes (TRefn (TNom (TClass X)) psB) recv) by (eapply S5_up; eauto).
  assert (Hdenv1 : DenotesEnv (Cons 0 (TRefn (TNom (TClass X)) psB) Empty) (CCons 0 recv CEmpty)).
  { constructor; [constructor| simpl; tauto | exact Hdx]. }
  assert (Hii : forall w2, Denotes (tsubBV recv tB) w2 -> Denotes (tsubBV recv tA) w2).
  { intros w2 Hw. specialize (Hs2 0).
    pose proof (sub_denotes _ _ _ Hs2 _ Hdenv1 w2) as H.
    rewrite (S5_ct1 _ _ _ HftB Hval), (S5_ct1 _ _ _ HftA Hval) in H. auto. }
  repeat split.
  - pose proof (sub_denotes _ _ _ Hs1 CEmpty DEmp recv Hdx) as H. simpl in H.
    eapply denotes_pred_change; [exact Hd|]. eapply denotes_pe; exact H.
  - exact Hii.
  - intros w2 v Hw Hr.
    assert (Hgood : GoodEnv (Cons 0 (TRefn (TNom (TClass X)) psB) Empty)).
    { constructor; [constructor| simpl; tauto |]. intros z Hz. simpl in Hz. rewrite HfP in Hz. simpl in Hz. tauto. }
    assert (Hdenv2 : DenotesEnv (Cons 1 (openT_at 0 0 tB) (Cons 0 (TRefn (TNom (TClass X)) psB) Empty))
                       (CCons 1 w2 (CCons 0 recv CEmpty))).
    { apply denotesenv_ext; [exact Hgood | exact Hdenv1 | unfold in_env, Elem; simpl; intros [HH|HH]; [lia|exact HH] |].
      rewrite (S5_ct1 _ _ _ HftB Hval). exact Hw. }
    pose proof (sub_denotes _ _ _ (Hs3 0 1 (ltac:(lia))) _ Hdenv2 v) as H.
    rewrite (S5_ct2 rtB 0 1 recv w2 (ltac:(lia)) HfrB Hval (denotes_value _ _ Hw)),
            (S5_ct2 rtA 0 1 recv w2 (ltac:(lia)) HfrA Hval (denotes_value _ _ Hw)) in H.
    apply H. exact Hr.
Qed.

Lemma S5_mok : forall C D Is Fs nd K Ms nd2 md e,
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) ->
  find (ref md) Ms = Some (MDefn md e) -> MType_OK C (MDefn md e).
Proof.
  intros C D Is Fs nd K Ms nd2 md e Hf Hm.
  pose proof (cok _ _ _ _ _ _ _ _ Hf) as Hc.
  inversion Hc; subst.
  match goal with Hx : Forall (MType_OK _) _ |- _ => rewrite Forall_forall in Hx; apply Hx end.
  destruct (S5_find_spec _ _ _ Hm) as [Hin _]. exact Hin.
Qed.

Lemma S5_chain : forall m X C, ExtStar X C -> forall c psA tA rtA psB tB rtB,
  ExtStar c X -> mtype(m, X) = psA ~> tA ~> rtA -> mtype(m, C) = psB ~> tB ~> rtB ->
  S5_Disp c psA tA rtA psB tB rtB.
Proof.
  intros m X C H. induction H; intros cc psA tA rtA psB tB rtB Hc HA HB.
  - destruct (S5_mtype_fun _ _ _ _ _ HA _ _ _ HB) as (E1 & E2 & E3). subst. apply S5_Disp_refl.
  - assert (Hcd : ExtStar cc d) by (eapply extstar_trans; [exact Hc|]; eapply ES_step; [exact H| constructor]).
    inversion HA; subst.
    + destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H1) as [E1 E2]. subst.
      destruct (S5_mtype_up _ _ H0 _ _ _ _ HB) as (ps' & t' & rt' & Hd).
      eapply S5_Disp_trans with (psB := ps') (tB := t') (rtB := rt').
      * pose proof (S5_mok _ _ _ _ _ _ _ _ (MDecl rtA m psA tA) _ H H2) as Hok.
        inversion Hok; subst.
        destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H8) as [E1' E2']; subst D0. pose proof (H10 _ _ _ Hd) as (Hs1 & Hs2 & Hs3).
        destruct (mtype_closed _ _ _ _ _ Hd) as (Cp & Ct & Cr).
        destruct (mtype_closed _ _ _ _ _ HA) as (Cp' & Ct' & Cr').
        eapply S5_link with (X := c); eauto.
      * eapply IHExtStar; eauto.
    + destruct (S5_cdecl_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H1) as [E1 E2]. subst.
      eapply IHExtStar; eauto.
Qed.

Lemma S5_mok_facts : forall C rt m ps t e, MType_OK C (MDefn (MDecl rt m ps t) e) ->
  (forall y y', y <> y' -> Hastype (Cons y' (openT_at 0 y t) (Cons y (TRefn (TNom (TClass C)) ps) Empty))
      (open_at 1 y (open_at 0 y' e)) (openT_at 1 y (openT_at 0 y' rt))) /\
  fv e = empty /\ free t = empty /\ free rt = empty.
Proof.
  intros C rt m ps t e H. inversion H; subst. eauto.
Qed.

(* the body of the dispatched method, typed by the class table, is sound *)
Lemma S5_body : forall n, OUT n -> forall C1 D1 Is Fs nd K Ms nd2 m ps1 t1 rt1 body C' es w2 v k,
  find C1 RefCT = Some (RefCDecl C1 D1 Is Fs nd K Ms nd2) ->
  find m Ms = Some (MDefn (MDecl rt1 m ps1 t1) body) ->
  ExtStar C' C1 -> isValue (ExpNew C' es) -> isValue w2 ->
  Denotes (TRefn (TNom (TClass C')) ps1) (ExpNew C' es) ->
  Denotes (tsubBV (ExpNew C' es) t1) w2 ->
  k < n -> EvalsToN k (subBV_at 1 (ExpNew C' es) (subBV w2 body)) v -> isValue v ->
  Denotes (tsubBV_at 1 (ExpNew C' es) (tsubBV w2 rt1)) v.
Proof.
  intros n OUT C1 D1 Is Fs nd K Ms nd2 m ps1 t1 rt1 body C' es w2 v k Hf Hm Hext Hval Hw2 Hd Hdw Hk Hev Hv.
  set (recv := ExpNew C' es) in *.
  pose proof (S5_mok _ _ _ _ _ _ _ _ (MDecl rt1 m ps1 t1) _ Hf Hm) as Hok.
  destruct (S5_mok_facts _ _ _ _ _ _ Hok) as (Hty & Hfvb & Hft1 & Hfrt1).
  destruct (mtype_closed _ _ _ _ _ (mty_ok C1 D1 Is m ps1 rt1 t1 body Fs K Ms nd nd2 Hf Hm)) as (Hfp & _ & _).
  assert (Hd1 : Denotes (TRefn (TNom (TClass C1)) ps1) recv) by (eapply S5_up; eauto).
  assert (Hdenv1 : DenotesEnv (Cons 0 (TRefn (TNom (TClass C1)) ps1) Empty) (CCons 0 recv CEmpty)).
  { constructor; [constructor| simpl; tauto | exact Hd1]. }
  assert (Hgood : GoodEnv (Cons 0 (TRefn (TNom (TClass C1)) ps1) Empty)).
  { constructor; [constructor| simpl; tauto |]. intros z Hz. simpl in Hz. rewrite Hfp in Hz. simpl in Hz. tauto. }
  assert (Hdenv2 : DenotesEnv (Cons 1 (openT_at 0 0 t1) (Cons 0 (TRefn (TNom (TClass C1)) ps1) Empty))
                     (CCons 1 w2 (CCons 0 recv CEmpty))).
  { apply denotesenv_ext; [exact Hgood | exact Hdenv1 | unfold in_env, Elem; simpl; intros [HH|HH]; [lia|exact HH] |].
    rewrite (S5_ct1 _ _ _ Hft1 Hval). exact Hdw. }
  assert (Hgood2 : GoodEnv (Cons 1 (openT_at 0 0 t1) (Cons 0 (TRefn (TNom (TClass C1)) ps1) Empty))).
  { constructor; [exact Hgood | unfold in_env, Elem; simpl; intros [HH|HH]; [lia|exact HH] |].
    intros z Hz. destruct t1 as [b1 q1]. simpl in Hz.
    apply fvP_openP_at_inv in Hz. simpl in Hft1. unfold in_env, Elem. simpl.
    destruct Hz as [Hz|Hz]; [left; auto | rewrite Hft1 in Hz; simpl in Hz; tauto]. }
  assert (Hcs : csubst (CCons 1 w2 (CCons 0 recv CEmpty)) (open_at 1 0 (open_at 0 1 body))
                = subBV_at 1 recv (subBV w2 body)).
  { exact (subFV_open2 body 0 0 1 recv w2 (ltac:(lia))
             (ltac:(rewrite Hfvb; simpl; tauto)) (ltac:(rewrite Hfvb; simpl; tauto)) Hval Hw2). }
  pose proof (OUT k Hk _ _ _ (Hty 0 1 (ltac:(lia))) Hgood2 k (le_n k) _ Hdenv2 v) as Hs.
  rewrite Hcs in Hs. specialize (Hs Hev Hv).
  rewrite (S5_ct2 rt1 0 1 recv w2 (ltac:(lia)) Hfrt1 Hval Hw2) in Hs. exact Hs.
Qed.

Lemma S5_cimpl : forall C D Is Fs nd K Ms nd2 i I,
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) -> nth_error Is i = Some I ->
  Class_implemented C I.
Proof.
  intros C D Is Fs nd K Ms nd2 i I Hf Hn.
  pose proof (cok _ _ _ _ _ _ _ _ Hf) as Hc.
  inversion Hc; subst.
  match goal with Hx : forall i I, nth_error _ i = Some I -> Class_implemented _ I |- _ => eapply Hx; exact Hn end.
Qed.

Definition S5_ims (c : RefInterfaceDecl) : list MethodDecl :=
  match c with RefIDecl _ ms _ => ms end.

Lemma S5_idecl_det : forall I Ms nd Ms' nd',
  find I RefIT = Some (RefIDecl I Ms nd) -> find I RefIT = Some (RefIDecl I Ms' nd') -> Ms = Ms'.
Proof.
  intros * H1 H2. rewrite H1 in H2.
  exact (f_equal (fun o => match o with Some c => S5_ims c | None => nil end) H2).
Qed.

Lemma dispatch_class : forall n, OUT n -> forall C m ps0 t0 rt0 C' es body w2 v k,
  mtype(m, C) = ps0 ~> t0 ~> rt0 -> ExtStar C' C -> mbody(m, C') = body ->
  Denotes (TRefn (TNom (TClass C)) ps0) (ExpNew C' es) -> isValue (ExpNew C' es) -> isValue w2 ->
  Denotes (tsubBV (ExpNew C' es) t0) w2 ->
  k < n -> EvalsToN k (subBV_at 1 (ExpNew C' es) (subBV w2 body)) v -> isValue v ->
  Denotes (tsubBV_at 1 (ExpNew C' es) (tsubBV w2 rt0)) v.
Proof.
  intros n OUT C m ps0 t0 rt0 C' es body w2 v k Hmt Hext Hmb Hden Hval Hw2 Hdw Hk Hev Hv.
  destruct (S5_mbody_def _ _ _ Hmb) as (C1 & D1 & Is & Fs & nd & K & Ms & nd2 & ps1 & t1 & rt1 & Hf1 & Hm1 & Hext1 & Hmt1).
  pose proof (S5_chain m C' C Hext C' ps1 t1 rt1 ps0 t0 rt0 (ES_refl C') Hmt1 Hmt) as Hdisp.
  pose proof (S5_rebase _ _ _ _ Hval Hden) as Hden'.
  destruct (Hdisp es Hval Hden') as (Hi & Hii & Hiii).
  apply (Hiii w2 v Hdw).
  eapply S5_body; eauto.
Qed.

Lemma dispatch_iface : forall n, OUT n -> forall I m ps0 t0 rt0 C' es body w2 v k,
  mtypei(m, I) = ps0 ~> t0 ~> rt0 -> SubClass (TClass C') (TInterface I) -> mbody(m, C') = body ->
  Denotes (TRefn (TNom (TInterface I)) ps0) (ExpNew C' es) -> isValue (ExpNew C' es) -> isValue w2 ->
  Denotes (tsubBV (ExpNew C' es) t0) w2 ->
  k < n -> EvalsToN k (subBV_at 1 (ExpNew C' es) (subBV w2 body)) v -> isValue v ->
  Denotes (tsubBV_at 1 (ExpNew C' es) (tsubBV w2 rt0)) v.
Proof.
  intros n OUT I m ps0 t0 rt0 C' es body w2 v k Hmt Hsub Hmb Hden Hval Hw2 Hdw Hk Hev Hv.
  destruct (S5_mbody_def _ _ _ Hmb) as (C1 & D1 & Is & Fs & nd & K & Ms & nd2 & ps1 & t1 & rt1 & Hf1 & Hm1 & Hext1 & Hmt1).
  destruct (subclass_iface _ _ Hsub) as (C2 & D2 & Is2 & fs2 & nd3 & K2 & mds2 & nd4 & i & Hext2 & Hf2 & Hn2).
  pose proof (S5_cimpl _ _ _ _ _ _ _ _ _ _ Hf2 Hn2) as Hci.
  inversion Hci; subst.
  inversion Hmt; subst.
  match goal with
  | Hx : find I RefIT = Some (RefIDecl I iMs _), Hy : find I RefIT = Some (RefIDecl I Ms0 _) |- _ =>
      pose proof (S5_idecl_det _ _ _ _ _ Hx Hy) as EE; subst Ms0
  end.
  match goal with
  | Hall : forall im irt ips it, find im ?iMs0 = Some (MDecl irt im ips it) -> implement _ im irt ips it,
    Hfm : find m ?iMs0 = Some (MDecl rt0 m ps0 t0) |- _ =>
      destruct (Hall _ _ _ _ Hfm) as (Ds & D0 & ps' & Hmt2 & Hs1 & Hs2 & Hs3)
  end.
  destruct (mtype_closed _ _ _ _ _ Hmt2) as (Cp & Ct & Cr).
  destruct (mtypei_closed _ _ _ _ _ Hmt) as (Cp' & Ct' & Cr').
  pose proof (S5_link C2 C' ps' Ds D0 ps0 t0 rt0 Hext2 Cp' Ct' Cr' Ct Cr Hs1 Hs2 Hs3) as Hl.
  pose proof (S5_chain m C' C2 Hext2 C' ps1 t1 rt1 ps' Ds D0 (ES_refl C') Hmt1 Hmt2) as Hc.
  pose proof (S5_Disp_trans _ _ _ _ _ _ _ _ _ _ Hc Hl) as Hdisp.
  pose proof (S5_rebase _ _ _ _ Hval Hden) as Hden'.
  destruct (Hdisp es Hval Hden') as (Hi & Hii & Hiii).
  apply (Hiii w2 v Hdw).
  exact (S5_body n OUT C1 D1 Is Fs nd K Ms nd2 m ps1 t1 rt1 body C' es w2 v k Hf1 Hm1 Hext1 Hval Hw2 Hi (Hii w2 Hdw) Hk Hev Hv).
Qed.


(* ===== S6a ===== *)
(** ===== S6: one lemma per typing rule ===== *)

Lemma case_bc : forall n g b, SoundG n g (Bc b) (tybc b).
Proof.
  intros n g b HG k Hk th Hth v Hp Hv.
  rewrite csubst_Bc in Hp.
  assert (Hbv : isValue (Bc b)) by exact I. destruct (value_evalsN _ _ _ Hbv Hp) as [_ ->].
  unfold tybc. rewrite ctsubst_refn, cpsubst_cons, cpsubst_empty.
  rewrite csubst_bin, csubst_Bc, csubst_BV.
  change (ExpBinOp Eq (Bc b) (BV 0)) with (eqlPred (Bc b)).
  apply denotes_bool_eq; [exact I | apply Refl].
Qed.

Lemma case_ic : forall n g m, SoundG n g (Ic m) (tyic m).
Proof.
  intros n g m HG k Hk th Hth v Hp Hv.
  rewrite csubst_Ic in Hp.
  assert (Hbv : isValue (Ic m)) by exact I. destruct (value_evalsN _ _ _ Hbv Hp) as [_ ->].
  unfold tyic. rewrite ctsubst_refn, cpsubst_cons, cpsubst_empty.
  rewrite csubst_bin, csubst_Ic, csubst_BV.
  change (ExpBinOp Eq (Ic m) (BV 0)) with (eqlPred (Ic m)).
  apply denotes_int_eq; [exact I | apply Refl].
Qed.

Lemma case_un : forall n g e op, isLC e -> SoundG n g (ExpUnOp op e) (tsubBV e (ty' op)).
Proof.
  intros n g e op Hlc HG k Hk th Hth v Hp Hv.
  rewrite csubst_un in Hp.
  destruct (un_path _ _ _ _ Hp Hv) as [r ->].
  pose proof (denotesenv_ok _ _ Hth) as Hok.
  unfold tsubBV. rewrite ctsubst_tsubBV_at by exact Hok.
  assert (Hc : ctsubst th (ty' op) = ty' op).
  { apply ctsubst_closed. destruct op; reflexivity. }
  rewrite Hc.
  assert (Hlc' : isLC (csubst th e)) by (apply csubst_lc; assumption).
  destruct op; simpl.
  change (TRefn TBool (PCons (eqlPred (ExpUnOp Not (csubst th e))) PEmpty)) with
    (TRefn TBool (PCons (eqlPred (ExpUnOp Not (csubst th e))) PEmpty)).
  apply denotes_bool_eq.
  - simpl. exact Hlc'.
  - eapply evalsN_evals. exact Hp.
Qed.

Lemma case_bin : forall n g e1 e2 op, isLC e1 -> isLC e2 ->
  SoundG n g (ExpBinOp op e1 e2) (tsubBV_at 1 e1 (tsubBV e2 (ty'2 op))).
Proof.
  intros n g e1 e2 op Hl1 Hl2 HG k Hk th Hth v Hp Hv.
  rewrite csubst_bin in Hp.
  destruct (bin_path _ _ _ _ _ Hp Hv) as [r ->].
  pose proof (denotesenv_ok _ _ Hth) as Hok.
  rewrite ctsubst_tsubBV_at by exact Hok.
  unfold tsubBV. rewrite ctsubst_tsubBV_at by exact Hok.
  assert (Hc : ctsubst th (ty'2 op) = ty'2 op).
  { apply ctsubst_closed. destruct op; reflexivity. }
  rewrite Hc.
  assert (Hl1' : isLC (csubst th e1)) by (apply csubst_lc; assumption).
  assert (Hl2' : isLC (csubst th e2)) by (apply csubst_lc; assumption).
  set (a1 := csubst th e1) in *. set (a2 := csubst th e2) in *.
  assert (Hs : subBV_at 2 a1 a2 = a2) by (apply (subBV_lc a2 0 2); [exact Hl2' | lia]).
  destruct op; simpl; rewrite Hs;
  (apply denotes_bool_eq; [simpl; split; assumption | eapply evalsN_evals; exact Hp]).
Qed.

Lemma case_var : forall n g x t, bound_in x t g -> SoundG n g (FV x) (self t (FV x)).
Proof.
  intros n g x t Hb HG k Hk th Hth v Hp Hv.
  destruct (denotesenv_lookup _ _ HG Hth _ _ Hb) as [w [Hw [Hwv Hd]]].
  rewrite Hw in Hp.
  destruct (value_evalsN _ _ _ Hwv Hp) as [_ ->].
  destruct t as [bb ps].
  rewrite ctsubst_self, ctsubst_refn, Hw. simpl.
  rewrite ctsubst_refn in Hd.
  apply denotes_self; [exact Hd | apply value_lc; exact Hwv | apply Refl].
Qed.

Lemma case_sub : forall n g e s t, Hastype g e s -> SoundG n g e s -> Subtype g s t -> SoundG n g e t.
Proof.
  intros n g e s t Ht IH Hst HG k Hk th Hth v Hp Hv.
  eapply sub_denotes; [exact Hst | exact Hth | ].
  eapply IH; eauto.
Qed.

Lemma case_let : forall n g e_x b e b' nms, WFtype g b' -> Hastype g e_x b -> SoundG n g e_x b ->
  (forall y, ~ Elem y nms -> Hastype (Cons y b g) (unbind y e) (unbindT y b')) ->
  (forall y, ~ Elem y nms -> SoundG n (Cons y b g) (unbind y e) (unbindT y b')) ->
  SoundG n g (ExpLet e_x e) (self b' (ExpLet e_x e)).
Proof.
  intros n g e_x b e b' nms Hwf Hx IHx Hty IHb HG k Hk th Hth v Hp Hv.
  pose proof (denotesenv_ok _ _ Hth) as Hok.
  rewrite csubst_let in Hp.
  destruct (let_path _ _ _ _ Hp Hv) as [n1 [n2 [w [H1 [H2 [Hp1 [Hw Hp2]]]]]]].
  assert (Dw : Denotes (ctsubst th b) w).
  { apply (IHx HG n1 ltac:(lia) th Hth w Hp1 Hw). }
  destruct (typing_fv _ _ _ Hx HG) as [Hfx Hfb].
  (* fresh variable *)
  destruct (fresh_name (nms ++ binds g ++ fv e)) as [y Hy].
  assert (Hy1 : ~ Elem y nms) by (intro; apply Hy; apply in_or_app; left; assumption).
  assert (Hy2 : ~ in_env y g) by (intro; apply Hy; apply in_or_app; right; apply in_or_app; left; assumption).
  assert (Hy3 : ~ Elem y (fv e)) by (intro; apply Hy; apply in_or_app; right; apply in_or_app; right; assumption).
  assert (HGy : GoodEnv (Cons y b g)) by (constructor; assumption).
  assert (Hlcx : isLC e_x) by (eapply typing_lc; exact Hx).
  assert (Hlce : isLC_at 1 e).
  { pose proof (typing_lc _ _ _ (Hty y Hy1)) as Hl. unfold unbind, isLC in Hl.
    apply isLC_open in Hl. exact Hl. }
  assert (Hth' : DenotesEnv (Cons y b g) (CCons y w th)).
  { apply denotesenv_ext; assumption. }
  assert (Hpath : EvalsToN n2 (csubst (CCons y w th) (unbind y e)) v).
  { simpl. unfold unbind. rewrite subFV_open_at by assumption.
    rewrite csubst_subBV_at by exact Hok.
    rewrite (value_csubst w Hw th). exact Hp2. }
  assert (Dv : Denotes (ctsubst (CCons y w th) (unbindT y b')) v).
  { apply (IHb y Hy1 HGy n2 ltac:(lia) (CCons y w th) Hth' v Hpath Hv). }
  destruct b' as [bb ps].
  rewrite (wf_unbindT _ _ _ y Hwf) in Dv.
  assert (Hyb : ~ Elem y (free (TRefn bb ps))).
  { intro Hin. apply Hy2. eapply wf_fv; eassumption. }
  rewrite (ctsubst_cons_notin _ _ _ _ Hyb) in Dv.
  rewrite ctsubst_self.
  rewrite ctsubst_refn in Dv |- *. simpl.
  apply denotes_self.
  - exact Dv.
  - rewrite csubst_let. unfold isLC. simpl. split.
    + apply csubst_lc; [exact Hok | exact Hlcx].
    + apply csubst_lc; [exact Hok | ]. exact Hlce.
  - eapply evalsN_evals. rewrite csubst_let. exact Hp.
Qed.


(* ===== S6b ===== *)

Lemma S6b_forall2_nth : forall {A B} (R : A -> B -> Prop) l1 l2, Forall2 R l1 l2 ->
  forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b.
Proof.
  intros A B R l1 l2 H. induction H; intros i a b H1 H2.
  - destruct i; discriminate.
  - destruct i; simpl in *.
    + inversion H1; inversion H2; subst. assumption.
    + eapply IHForall2; eauto.
Qed.

Lemma S6b_forall2_and : forall {A B} (R : A -> B -> Prop) (V : B -> Prop) l1 l2,
  Forall2 R l1 l2 -> Forall V l2 -> Forall2 (fun a b => R a b /\ V b) l1 l2.
Proof.
  intros A B R V l1 l2 H. induction H; intros HV.
  - constructor.
  - inversion HV; subst. constructor; auto.
Qed.

Lemma S6b_f2 : forall {A B U C D A'} (P : A -> B -> Prop) (Q : B -> C -> Prop) (R : A' -> D -> Prop)
  (S : U -> D -> Prop) (f : U -> C) (h : A -> A') la lb lu ld,
  Forall2 P la lb -> Forall2 Q lb (map f lu) -> Forall2 R (map h la) ld ->
  (forall a b u d, In u lu -> P a b -> Q b (f u) -> R (h a) d -> S u d) -> Forall2 S lu ld.
Proof.
  intros A B U C D A' P Q R S f h la lb lu ld H1. revert lu ld.
  induction H1; intros lu ld H2 H3 H4.
  - simpl in H3. inversion H3; subst. destruct lu; simpl in H2; inversion H2; subst. constructor.
  - destruct lu as [|u lu]; simpl in H2; [inversion H2|].
    inversion H2; subst. simpl in H3. inversion H3; subst.
    constructor.
    + eapply H4; eauto. left. reflexivity.
    + eapply IHForall2; eauto. intros. eapply H4; eauto. right. assumption.
Qed.

Lemma S6b_forall2_map_l : forall {A B C} (R : B -> C -> Prop) (f : A -> B) l1 l2,
  Forall2 (fun a c => R (f a) c) l1 l2 -> Forall2 R (map f l1) l2.
Proof.
  intros A B C R f l1 l2 H. induction H; simpl; constructor; auto.
Qed.

Lemma case_field : forall n g e f C Fs i fi ps, isLC e ->
  SoundG n g e (TRefn (TNom (TClass C)) ps) -> Reffields C Fs -> nth_error Fs i = Some fi -> ref fi = f ->
  SoundG n g (ExpFieldAccess e f) (self (tsubBV e (ReffieldType fi)) (ExpFieldAccess e f)).
Proof.
  intros n g e f C Fs i fi ps HLC IH HF Hnth Href HG k Hk th Hth v Hpath Hval.
  rewrite csubst_field in Hpath.
  destruct (field_path _ _ _ _ Hpath Hval) as
    (n1 & C' & es & Fs' & i' & fi' & Hn1 & Hp1 & Hv1 & HF' & Hnth' & Href' & Hnthes).
  assert (Hok : csub_ok th) by (eapply denotesenv_ok; eauto).
  assert (HD : Denotes (ctsubst th (TRefn (TNom (TClass C)) ps)) (ExpNew C' es)).
  { eapply (IH HG n1); [lia|exact Hth|exact Hp1|exact Hv1]. }
  rewrite ctsubst_refn in HD.
  destruct (denotes_new_inv _ _ _ _ HD) as (Fs'' & HF'' & HFa & HFS).
  assert (E := reffields_fun _ _ _ HF' HF''). subst Fs''.
  pose proof (fjsub_class _ _ HFS) as HExt.
  destruct (reffields_prefix _ _ _ _ HExt HF' HF) as (rest & Hrest).
  assert (Hnth2 : nth_error Fs' i = Some fi).
  { rewrite Hrest. rewrite nth_error_app1; [assumption|].
    apply nth_error_Some. rewrite Hnth. discriminate. }
  assert (Hii : i = i').
  { eapply nodup_nth_ref; [eapply reffields_nodup; exact HF'|exact Hnth2|exact Hnth'|].
    rewrite Href'. exact Href. }
  subst i'.
  assert (Hfi : Denotes (tsubBV (ExpNew C' es) (ReffieldType fi)) v).
  { eapply (S6b_forall2_nth Denotes _ _ HFa i).
    - rewrite nth_error_map. rewrite nth_error_map. rewrite Hnth2. reflexivity.
    - exact Hnthes. }
  assert (Hcl : free (ReffieldType fi) = empty).
  { eapply reffields_closed; [exact HF|]. eapply nth_error_In; eauto. }
  set (e' := csubst th e) in *.
  assert (Hlc' : isLC e') by (apply csubst_lc; auto).
  assert (Hev : EvalsTo e' (ExpNew C' es)) by (eapply evalsN_evals; eauto).
  assert (Hvv : isValue v) by exact Hval.
  assert (Hfi2 : Denotes (tsubBV_at 0 e' (ReffieldType fi)) v).
  { apply (proj1 (denotes_tsubBV_equiv e' (ExpNew C' es) Hlc' Hev Hv1 (ReffieldType fi) 0 v Hvv)).
    exact Hfi. }
  rewrite ctsubst_self.
  unfold tsubBV. rewrite ctsubst_tsubBV_at by assumption.
  rewrite ctsubst_closed by assumption.
  rewrite csubst_field.
  fold e'.
  destruct (tsubBV_at 0 e' (ReffieldType fi)) as [b2 ps2].
  simpl. apply denotes_self.
  - exact Hfi2.
  - simpl. exact Hlc'.
  - eapply evalsN_evals; exact Hpath.
Qed.

Lemma case_new : forall n g es Ts C Fs, Forall isLC es -> Reffields C Fs ->
  Forall2 (fun e T => SoundG n g e T) es Ts ->
  Forall2 (Subtype g) Ts (map (tsubBV (ExpNew C es)) (map ReffieldType Fs)) ->
  SoundG n g (ExpNew C es) (self (TRefn (TNom (TClass C)) PEmpty) (ExpNew C es)).
Proof.
  intros n g es Ts C Fs HLC HF HS HSub HG k Hk th Hth v Hpath Hval.
  assert (Hok : csub_ok th) by (eapply denotesenv_ok; eauto).
  rewrite csubst_new in Hpath.
  destruct (new_path _ _ _ _ Hpath Hval) as (vs & Hv & Hpaths & Hvs). subst v.
  set (X := ExpNew C (map (csubst th) es)).
  assert (HlcX : isLC X).
  { unfold X. unfold isLC. apply isLC_at_new_iff. apply Forall_map.
    eapply Forall_impl; [|exact HLC]. intros a Ha. apply csubst_lc; auto. }
  assert (HevX : EvalsTo X (ExpNew C vs)).
  { unfold X. apply evals_new.
    eapply Forall2_impl; [|exact Hpaths].
    intros a b (k' & _ & Hk'). eapply evalsN_evals; eauto. }
  assert (HvvX : isValue (ExpNew C vs)) by (apply isValue_new_iff; assumption).
  assert (Hmain : Forall2 Denotes (map (tsubBV (ExpNew C vs)) (map ReffieldType Fs)) vs).
  { rewrite map_map. apply S6b_forall2_map_l. rewrite map_map in HSub.
    pose proof (S6b_forall2_and _ _ _ _ Hpaths Hvs) as Hpaths2.
    assert (Hpaths3 : Forall2 (fun e w => (exists k', k' <= k /\ EvalsToN k' e w) /\ isValue w)
      (map (csubst th) es) vs).
    { eapply Forall2_impl; [|exact Hpaths2]. intros a b [(k' & Hk1 & Hk2) Hb]. split; [|exact Hb].
      exists k'. split; [lia|exact Hk2]. }
    eapply (S6b_f2 (fun e T => SoundG n g e T) (Subtype g)
      (fun a w => (exists k', k' <= k /\ EvalsToN k' a w) /\ isValue w)
      (fun u w => Denotes (tsubBV (ExpNew C vs) (ReffieldType u)) w)
      (fun u => tsubBV (ExpNew C es) (ReffieldType u)) (csubst th) es Ts Fs vs HS HSub Hpaths3).
    intros a b u d Hu Pab Qb [(k' & Hk1 & Hk2) Hd].
    assert (HD1 : Denotes (ctsubst th b) d).
    { eapply (Pab HG k'); [lia|exact Hth|exact Hk2|exact Hd]. }
    pose proof (sub_denotes _ _ _ Qb th Hth d HD1) as HD2.
    assert (Hcl : free (ReffieldType u) = empty) by (eapply reffields_closed; eauto).
    unfold tsubBV in HD2. rewrite ctsubst_tsubBV_at in HD2 by assumption.
    rewrite ctsubst_closed in HD2 by assumption.
    rewrite csubst_new in HD2.
    unfold tsubBV.
    apply (proj2 (denotes_tsubBV_equiv X (ExpNew C vs) HlcX HevX HvvX (ReffieldType u) 0 d Hd)).
    exact HD2. }
  rewrite ctsubst_self. rewrite ctsubst_refn. rewrite cpsubst_empty. rewrite csubst_new.
  simpl.
  apply (denotes_self (TNom (TClass C)) PEmpty (ExpNew C vs) X).
  - eapply denotes_new_intro; eauto. simpl. constructor.
  - exact HlcX.
  - exact HevX.
Qed.


(* ===== S6c ===== *)

Lemma S6c_arg : forall th, csub_ok th -> forall e1 t N w2,
  free t = empty -> isLC e1 -> EvalsTo (csubst th e1) N -> isValue N -> isValue w2 ->
  Denotes (ctsubst th (tsubBV e1 t)) w2 -> Denotes (tsubBV N t) w2.
Proof.
  intros th Hok e1 t N w2 Hft Hlc He HN Hw2 H.
  unfold tsubBV in *.
  rewrite ctsubst_tsubBV_at in H by exact Hok.
  rewrite (ctsubst_closed th t Hft) in H.
  apply (proj2 (denotes_tsubBV_equiv (csubst th e1) N (csubst_lc th Hok e1 0 Hlc) He HN t 0 w2 Hw2)).
  exact H.
Qed.

Lemma S6c_res : forall th, csub_ok th -> forall e1 e2 m rt N w2 v,
  isLC e1 -> isLC e2 -> free rt = empty ->
  EvalsTo (csubst th e1) N -> isValue N -> EvalsTo (csubst th e2) w2 -> isValue w2 -> isValue v ->
  Denotes (tsubBV_at 1 N (tsubBV w2 rt)) v ->
  EvalsTo (csubst th (ExpMethodInvoc e1 m e2)) v ->
  Denotes (ctsubst th (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2))) v.
Proof.
  intros th Hok e1 e2 m rt N w2 v Hl1 Hl2 Hfr He1 HN He2 Hw2 Hv HD Hev.
  assert (Hl1' : isLC (csubst th e1)) by (apply csubst_lc; auto).
  assert (Hl2' : isLC (csubst th e2)) by (apply csubst_lc; auto).
  assert (Hlw2 : isLC w2) by (apply value_lc; auto).
  assert (HlN : isLC N) by (apply value_lc; auto).
  assert (Hmain : Denotes (tsubBV_at 1 (csubst th e1) (tsubBV (csubst th e2) rt)) v).
  { apply (proj1 (denotes_tsubBV_equiv (csubst th e1) N Hl1' He1 HN (tsubBV w2 rt) 1 v Hv)) in HD.
    assert (Hc1 : tsubBV_at 1 (csubst th e1) (tsubBV w2 rt)
                  = tsubBV w2 (tsubBV_at 1 (csubst th e1) rt)).
    { unfold tsubBV. apply tsubBV_comm; auto; lia. }
    rewrite Hc1 in HD.
    unfold tsubBV in HD.
    apply (proj1 (denotes_tsubBV_equiv (csubst th e2) w2 Hl2' He2 Hw2 _ 0 v Hv)) in HD.
    unfold tsubBV. rewrite tsubBV_comm; auto; lia. }
  rewrite ctsubst_self.
  rewrite ctsubst_tsubBV_at by exact Hok.
  unfold tsubBV at 1. rewrite ctsubst_tsubBV_at by exact Hok.
  rewrite (ctsubst_closed th rt Hfr).
  unfold tsubBV in Hmain.
  generalize Hmain. clear Hmain.
  generalize (tsubBV_at 1 (csubst th e1) (tsubBV_at 0 (csubst th e2) rt)) as T.
  intros [b' ps'] HT.
  simpl.
  apply denotes_self; auto.
  apply csubst_lc; auto. unfold isLC. simpl. auto.
Qed.

Lemma case_invok : forall n, OUT n -> forall g e1 e2 m t t' rt C ps ps',
  isLC e1 -> isLC e2 ->
  SoundG n g e1 (TRefn (TNom (TClass C)) ps') -> mtype(m, C) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TClass C)) ps') (TRefn (TNom (TClass C)) ps) ->
  SoundG n g e2 t' -> Subtype g t' (tsubBV e1 t) ->
  SoundG n g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Proof.
  intros n HO g e1 e2 m t t' rt C ps ps' Hl1 Hl2 S1 Hmt Hsub1 S2' Hsub2 Hge k Hkn th Hth v Hpath Hv.
  pose proof (denotesenv_ok _ _ Hth) as Hok.
  destruct (mtype_closed _ _ _ _ _ Hmt) as [Hfps [Hft Hfrt]].
  rewrite csubst_invoc in Hpath.
  destruct (invoc_path _ _ _ _ _ Hpath Hv) as
    (n1 & n2 & n3 & C' & es & w2 & body & Hn1 & Hn2 & Hn3 & E1 & HvN & E2 & Hvw2 & Hmb & E3).
  assert (D1 : Denotes (ctsubst th (TRefn (TNom (TClass C)) ps')) (ExpNew C' es))
    by (apply (S1 Hge n1 (Nat.le_trans _ _ _ Hn1 Hkn) th Hth); auto).
  apply (sub_denotes _ _ _ Hsub1 th Hth) in D1.
  rewrite ctsubst_refn in D1. rewrite (cpsubst_closed th ps Hfps) in D1.
  destruct (denotes_new_inv _ _ _ _ D1) as (Fs & _ & _ & HFJ).
  pose proof (fjsub_class _ _ HFJ) as Hext.
  assert (D2 : Denotes (ctsubst th t') w2)
    by (apply (S2' Hge n2 (Nat.le_trans _ _ _ Hn2 Hkn) th Hth); auto).
  apply (sub_denotes _ _ _ Hsub2 th Hth) in D2.
  pose proof (S6c_arg th Hok e1 t _ w2 Hft Hl1 (evalsN_evals _ _ _ E1) HvN Hvw2 D2) as D2'.
  assert (D1' : Denotes (TRefn (TNom (TClass C)) ps) (ExpNew C' es)) by exact D1.
  pose proof (dispatch_class n HO C m ps t rt C' es body w2 v n3 Hmt Hext Hmb D1' HvN Hvw2 D2'
    (Nat.lt_le_trans _ _ _ Hn3 Hkn) E3 Hv) as Hd.
  eapply (S6c_res th Hok e1 e2 m rt (ExpNew C' es) w2 v Hl1 Hl2 Hfrt (evalsN_evals _ _ _ E1) HvN (evalsN_evals _ _ _ E2) Hvw2 Hv Hd).
  rewrite csubst_invoc. exact (evalsN_evals _ _ _ Hpath).
Qed.

Lemma case_invoki : forall n, OUT n -> forall g e1 e2 m t t' rt I ps ps',
  isLC e1 -> isLC e2 ->
  SoundG n g e1 (TRefn (TNom (TInterface I)) ps') -> mtypei(m, I) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TInterface I)) ps') (TRefn (TNom (TInterface I)) ps) ->
  SoundG n g e2 t' -> Subtype g t' (tsubBV e1 t) ->
  SoundG n g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Proof.
  intros n HO g e1 e2 m t t' rt I ps ps' Hl1 Hl2 S1 Hmt Hsub1 S2' Hsub2 Hge k Hkn th Hth v Hpath Hv.
  pose proof (denotesenv_ok _ _ Hth) as Hok.
  destruct (mtypei_closed _ _ _ _ _ Hmt) as [Hfps [Hft Hfrt]].
  rewrite csubst_invoc in Hpath.
  destruct (invoc_path _ _ _ _ _ Hpath Hv) as
    (n1 & n2 & n3 & C' & es & w2 & body & Hn1 & Hn2 & Hn3 & E1 & HvN & E2 & Hvw2 & Hmb & E3).
  assert (D1 : Denotes (ctsubst th (TRefn (TNom (TInterface I)) ps')) (ExpNew C' es))
    by (apply (S1 Hge n1 (Nat.le_trans _ _ _ Hn1 Hkn) th Hth); auto).
  apply (sub_denotes _ _ _ Hsub1 th Hth) in D1.
  rewrite ctsubst_refn in D1. rewrite (cpsubst_closed th ps Hfps) in D1.
  destruct (denotes_new_inv _ _ _ _ D1) as (Fs & _ & _ & HFJ).
  inversion HFJ; subst.
  assert (D2 : Denotes (ctsubst th t') w2)
    by (apply (S2' Hge n2 (Nat.le_trans _ _ _ Hn2 Hkn) th Hth); auto).
  apply (sub_denotes _ _ _ Hsub2 th Hth) in D2.
  pose proof (S6c_arg th Hok e1 t _ w2 Hft Hl1 (evalsN_evals _ _ _ E1) HvN Hvw2 D2) as D2'.
  assert (D1' : Denotes (TRefn (TNom (TInterface I)) ps) (ExpNew C' es)) by exact D1.
  pose proof (dispatch_iface n HO I m ps t rt C' es body w2 v n3 Hmt H1 Hmb D1' HvN Hvw2 D2'
    (Nat.lt_le_trans _ _ _ Hn3 Hkn) E3 Hv) as Hd.
  eapply (S6c_res th Hok e1 e2 m rt (ExpNew C' es) w2 v Hl1 Hl2 Hfrt (evalsN_evals _ _ _ E1) HvN (evalsN_evals _ _ _ E2) Hvw2 Hv Hd).
  rewrite csubst_invoc. exact (evalsN_evals _ _ _ Hpath).
Qed.


(* ===== main ===== *)

Theorem main_sound : forall n g e t, Hastype g e t -> SoundG n g e t.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  assert (OUTn : OUT n) by (intros m Hm g e t H; exact (IH m Hm g e t H)).
  intros g e t H.
  revert g e t H.
  apply (Hastype_ind' (fun g e t => SoundG n g e t)).
  - intros; apply case_bc.
  - intros; apply case_ic.
  - intros g e op t _ _ _ Hlc; apply case_un; assumption.
  - intros g e1 e2 op t t' _ _ _ _ _ _ H1 H2; apply case_bin; assumption.
  - intros g x t Hb _; apply case_var; assumption.
  - intros g e1 e2 m t t' rt C ps ps' _ IH1 Hm Hs1 _ IH2 Hs2 Hl2 Hl1.
    eapply case_invok; eauto.
  - intros g e1 e2 m t t' rt I ps ps' _ IH1 Hm Hs1 _ IH2 Hs2 Hl2 Hl1.
    eapply case_invoki; eauto.
  - intros g e f C Fs i fi ps Hl _ IH1 HF Hnth Href.
    eapply case_field; eauto.
  - intros g es Ts C Fs Us fs HUs Hfs Hl HF _ IHF Hsub.
    subst. eapply case_new; eauto.
  - intros g e_x b e b' nms Hwf Hx IHx Hbody IHbody.
    eapply case_let; eauto.
  - intros g e s t Hs IHs _ Hsub.
    eapply case_sub; eauto.
Qed.

Theorem logical_soundness: forall (e e':expr) (t:type) g b ps,
  Hastype g e (TRefn b ps) -> WFEnv g -> Terminating g e -> LEntails g (psubBV e ps).
Proof.
  intros e e' t g b ps Hty Hwf Hterm th Hth.
  destruct (Hterm th Hth) as [w [Hev Hv]].
  apply evals_iff_N in Hev. destruct Hev as [n Hn].
  pose proof (main_sound n g e (TRefn b ps) Hty (wfenv_good g Hwf) n (Nat.le_refl n) th Hth w Hn Hv) as Hd.
  rewrite ctsubst_refn in Hd.
  apply denotes_pe in Hd.
  pose proof (denotesenv_ok g th Hth) as Hok.
  unfold psubBV. rewrite cpsubst_psubBV_at by exact Hok.
  apply pe_subst_fwd with (w := w); try assumption.
  - apply csubst_lc; [exact Hok|]. exact (typing_lc _ _ _ Hty).
  - exact (evalsN_evals _ _ _ Hn).
Qed.
