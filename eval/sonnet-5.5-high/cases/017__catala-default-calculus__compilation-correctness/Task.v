Require Import Syntax Sequences Reduction.

Definition process_exceptions :=
  (Lam (* x => *) (Lam (* y => *)
    (Match_ (Var 0 (* y *)) (* with *)
      (* | None => *)
        (Var 1 (* y *))
      (* | Some z => *)
        (Match_ (Var 2 (* x *)) (* with *)
          (* | None => *)
            (Var 1 (* y *))
          (* | Some w => *)
            (Conflict)
        )
      ))).


Fixpoint trans (t: term) : term :=
  match t with
  | Var x => Var x
  | App t1 t2 => App (trans t1) (trans t2)
  | Lam t => Lam (trans t)

  | Value v => Value (trans_value v)
  | Binop op t1 t2 => Binop op (trans t1) (trans t2)

  | Match_ u t1 t2 =>
    Match_ (trans u) (trans t1) (trans t2)
  | ENone => ENone
  | ESome t => ESome (trans t)

  | If t ta tb =>
    If (trans t) (trans ta) (trans tb)
  | Fold f ts acc =>
    Fold (trans f) (List.map trans ts) (trans acc)

  | ErrorOnEmpty t => Match_ (trans t) Conflict (Var 0)
  | DefaultPure t => ESome (trans t)
  | Default ts tj tc =>
    Match_
      (Fold
        process_exceptions
        (List.map trans ts) ENone)
      (If (trans tj) (trans tc) ENone)
      (ESome (Var 0))
  | Empty => ENone
  | Conflict => Conflict
  end

with trans_value v :=
  match v with
  | Bool b => Bool b
  | Int i => Int i
  | Closure t sigma => Closure (trans t) (List.map trans_value sigma)
  | VNone => VNone
  | VUnit => VUnit
  | VSome v => VSome (trans_value v)
  | VPure v => VSome (trans_value v)
  end
.

From Stdlib Require Import List FunctionalExtensionality.
Import ListNotations.
Import ListNotations.
From Stdlib Require Import FunctionalExtensionality.

Section TermInd.
Variable P : term -> Prop.
Hypothesis Hvar : forall x, P (Var x).
Hypothesis Happ : forall a b, P a -> P b -> P (App a b).
Hypothesis Hlam : forall t, P t -> P (Lam t).
Hypothesis Heoe : forall t, P t -> P (ErrorOnEmpty t).
Hypothesis Hdp : forall t, P t -> P (DefaultPure t).
Hypothesis Hdef : forall ts tj tc, Forall P ts -> P tj -> P tc -> P (Default ts tj tc).
Hypothesis Hempty : P Empty.
Hypothesis Hconf : P Conflict.
Hypothesis Hval : forall v, P (Value v).
Hypothesis Hbin : forall op a b, P a -> P b -> P (Binop op a b).
Hypothesis Hmatch : forall u a b, P u -> P a -> P b -> P (Match_ u a b).
Hypothesis Hnone : P ENone.
Hypothesis Hsome : forall t, P t -> P (ESome t).
Hypothesis Hfold : forall f ts t, P f -> Forall P ts -> P t -> P (Fold f ts t).
Hypothesis Hif : forall t a b, P t -> P a -> P b -> P (If t a b).

Fixpoint term_ind' (t: term) : P t :=
  match t with
  | Var x => Hvar x
  | App a b => Happ a b (term_ind' a) (term_ind' b)
  | Lam t => Hlam t (term_ind' t)
  | ErrorOnEmpty t => Heoe t (term_ind' t)
  | DefaultPure t => Hdp t (term_ind' t)
  | Default ts tj tc => Hdef ts tj tc
      ((fix go (l: list term) : Forall P l :=
        match l with [] => Forall_nil _ | x :: r => Forall_cons _ (term_ind' x) (go r) end) ts)
      (term_ind' tj) (term_ind' tc)
  | Empty => Hempty
  | Conflict => Hconf
  | Value v => Hval v
  | Binop op a b => Hbin op a b (term_ind' a) (term_ind' b)
  | Match_ u a b => Hmatch u a b (term_ind' u) (term_ind' a) (term_ind' b)
  | ENone => Hnone
  | ESome t => Hsome t (term_ind' t)
  | Fold f ts t => Hfold f ts t (term_ind' f)
      ((fix go (l: list term) : Forall P l :=
        match l with [] => Forall_nil _ | x :: r => Forall_cons _ (term_ind' x) (go r) end) ts)
      (term_ind' t)
  | If t a b => Hif t a b (term_ind' t) (term_ind' a) (term_ind' b)
  end.
End TermInd.

Lemma up_ren_eq : forall xi, up (ren xi) = ren (upren xi).
Proof.
  intros xi. apply functional_extensionality. intros [|n]; reflexivity.
Qed.

Lemma pe_closed : forall tau, process_exceptions.[tau] = process_exceptions.
Proof. intros tau. reflexivity. Qed.

Lemma map_trans_gen : forall (sigma tau: var -> term) ts,
  Forall (fun t => trans t.[sigma] = (trans t).[tau]) ts ->
  List.map trans ts..[sigma] = (List.map trans ts)..[tau].
Proof.
  intros sigma tau ts HF.
  induction HF as [|x r Hx Hr IH]; [reflexivity|].
  simpl. f_equal; assumption.
Qed.
Lemma map_trans_rename : forall (xi: var -> var) ts,
  Forall (fun t => trans (rename xi t) = rename xi (trans t)) ts ->
  List.map trans (List.map (rename xi) ts) = List.map (rename xi) (List.map trans ts).
Proof.
  intros xi ts HF.
  induction HF as [|x r Hx Hr IH]; [reflexivity|].
  simpl. f_equal; assumption.
Qed.

Lemma trans_rename : forall t xi, trans (rename xi t) = rename xi (trans t).
Proof.
  intros t. induction t using term_ind'; intros xi; simpl; try reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt. reflexivity.
  - rewrite IHt. reflexivity.
  - rewrite IHt. reflexivity.
  - assert (E: List.map trans (mmap (rename xi) ts) = mmap (rename xi) (List.map trans ts)).
    { apply map_trans_rename. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha. }
    rewrite E, IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2, IHt3. reflexivity.
  - rewrite IHt. reflexivity.
  - assert (E: List.map trans (mmap (rename xi) ts) = mmap (rename xi) (List.map trans ts)).
    { apply map_trans_rename. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha. }
    rewrite E, IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2, IHt3. reflexivity.
Qed.

Lemma trans_up : forall sigma tau, (forall n, trans (sigma n) = tau n) ->
  forall n, trans (up sigma n) = up tau n.
Proof.
  intros sigma tau Hs [|n]; [reflexivity|].
  unfold up; cbn. rewrite trans_rename, Hs. reflexivity.
Qed.

Lemma trans_subst : forall t sigma tau, (forall n, trans (sigma n) = tau n) ->
  trans t.[sigma] = (trans t).[tau].
Proof.
  intros t. induction t using term_ind'; intros sigma tau Hs; simpl; try reflexivity.
  - apply Hs.
  - rewrite (IHt1 sigma tau Hs), (IHt2 sigma tau Hs). reflexivity.
  - rewrite (IHt (up sigma) (up tau)).
    + reflexivity.
    + apply trans_up, Hs.
  - rewrite (IHt sigma tau Hs). reflexivity.
  - rewrite (IHt sigma tau Hs). reflexivity.
  - assert (E: List.map trans ts..[sigma] = (List.map trans ts)..[tau]).
    { apply map_trans_gen. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha, Hs. }
    rewrite E, (IHt1 sigma tau Hs), (IHt2 sigma tau Hs). reflexivity.
  - rewrite (IHt1 sigma tau Hs), (IHt2 sigma tau Hs). reflexivity.
  - rewrite (IHt1 sigma tau Hs), (IHt2 sigma tau Hs), (IHt3 (up sigma) (up tau)).
    + reflexivity.
    + apply trans_up, Hs.
  - rewrite (IHt sigma tau Hs). reflexivity.
  - assert (E: List.map trans ts..[sigma] = (List.map trans ts)..[tau]).
    { apply map_trans_gen. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha, Hs. }
    rewrite E, (IHt1 sigma tau Hs), (IHt2 sigma tau Hs). reflexivity.
  - rewrite (IHt1 sigma tau Hs), (IHt2 sigma tau Hs), (IHt3 sigma tau Hs). reflexivity.
Qed.

(** * Star lemmas *)

Lemma star_one : forall a b, sred a b -> star sred a b.
Proof. intros. eapply star_step; [eassumption|apply star_refl]. Qed.

Lemma star_trans : forall a b c, star sred a b -> star sred b c -> star sred a c.
Proof.
  intros a b c H. induction H; intros H2; [assumption|].
  eapply star_step; [eassumption|]. auto.
Qed.

Lemma star_App_l : forall a b u, star sred a b -> star sred (App a u) (App b u).
Proof.
  intros a b u H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_app_left; eassumption|assumption].
Qed.

Lemma star_App_r : forall t s a b, star sred a b ->
  star sred (App (Value (Closure t s)) a) (App (Value (Closure t s)) b).
Proof.
  intros t s a b H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_app_right; eassumption|assumption].
Qed.

Lemma star_Binop_l : forall op a b u, star sred a b -> star sred (Binop op a u) (Binop op b u).
Proof.
  intros op a b u H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_binop_left; eassumption|assumption].
Qed.

Lemma star_Binop_r : forall op v a b, star sred a b ->
  star sred (Binop op (Value v) a) (Binop op (Value v) b).
Proof.
  intros op v a b H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_binop_right; eassumption|assumption].
Qed.

Lemma star_Match : forall a b t1 t2, star sred a b -> star sred (Match_ a t1 t2) (Match_ b t1 t2).
Proof.
  intros a b t1 t2 H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_match_cond; eassumption|assumption].
Qed.

Lemma star_ESome : forall a b, star sred a b -> star sred (ESome a) (ESome b).
Proof.
  intros a b H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_Some_context; eassumption|assumption].
Qed.

Lemma star_If : forall a b t1 t2, star sred a b -> star sred (If a t1 t2) (If b t1 t2).
Proof.
  intros a b t1 t2 H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_if_cond; eassumption|assumption].
Qed.

Lemma star_Fold_acc : forall f ts a b, star sred a b -> star sred (Fold f ts a) (Fold f ts b).
Proof.
  intros f ts a b H. induction H; [apply star_refl|].
  eapply star_step; [apply sred_Fold_step; eassumption|assumption].
Qed.

Lemma join_cong : forall F a b,
  (forall x y, star sred x y -> star sred (F x) (F y)) ->
  (exists c, star sred a c /\ star sred b c) ->
  exists c, star sred (F a) c /\ star sred (F b) c.
Proof.
  intros F a b HF [c [H1 H2]]. exists (F c). split; apply HF; assumption.
Qed.

Lemma join_steps : forall a b c,
  star sred a c -> star sred b c -> exists d, star sred a d /\ star sred b d.
Proof. intros. exists c. auto. Qed.

(** * The accumulator function *)

Local Notation PE := process_exceptions.

Lemma PE_app : forall x y,
  star sred (App (App PE (Value x)) (Value y))
    (Match_ (Value y) (Value x) (Match_ (Value x) (Value y) Conflict)).
Proof.
  intros x y.
  eapply star_step.
  { apply sred_app_left. apply sred_app_left. apply sred_lam. }
  eapply star_step.
  { apply sred_app_left. apply sred_beta. }
  eapply star_step.
  { apply sred_app_left. apply sred_lam. }
  eapply star_step.
  { apply sred_beta. }
  cbn. apply star_refl.
Qed.

Lemma PE_y_none : forall x,
  star sred (App (App PE (Value x)) (Value VNone)) (Value x).
Proof.
  intros x. eapply star_trans; [apply PE_app|].
  apply star_one. apply sred_match_None.
Qed.

Lemma PE_x_none : forall z,
  star sred (App (App PE (Value VNone)) (Value (VSome z))) (Value (VSome z)).
Proof.
  intros z. eapply star_trans; [apply PE_app|].
  eapply star_step; [apply sred_match_Some|].
  cbn. apply star_one. apply sred_match_None.
Qed.

Lemma PE_conf : forall w z,
  star sred (App (App PE (Value (VSome w))) (Value (VSome z))) Conflict.
Proof.
  intros w z. eapply star_trans; [apply PE_app|].
  eapply star_step; [apply sred_match_Some|].
  cbn. eapply star_step; [apply sred_match_Some|].
  cbn. apply star_refl.
Qed.

Definition PEv : term :=
  Value (Closure (Lam (Match_ (Var 0) (Var 1) (Match_ (Var 2) (Var 1) Conflict))) []).

Lemma PE_lam : sred PE PEv.
Proof. apply sred_lam. Qed.

Lemma PEv_app : forall x y,
  star sred (App (App PEv (Value x)) (Value y))
    (Match_ (Value y) (Value x) (Match_ (Value x) (Value y) Conflict)).
Proof.
  intros x y.
  eapply star_step.
  { apply sred_app_left. apply sred_beta. }
  eapply star_step.
  { apply sred_app_left. apply sred_lam. }
  eapply star_step.
  { apply sred_beta. }
  cbn. apply star_refl.
Qed.

Lemma PEv_y_none : forall x,
  star sred (App (App PEv (Value x)) (Value VNone)) (Value x).
Proof.
  intros x. eapply star_trans; [apply PEv_app|].
  apply star_one. apply sred_match_None.
Qed.

Lemma PEv_x_none : forall z,
  star sred (App (App PEv (Value VNone)) (Value (VSome z))) (Value (VSome z)).
Proof.
  intros z. eapply star_trans; [apply PEv_app|].
  eapply star_step; [apply sred_match_Some|].
  cbn. apply star_one. apply sred_match_None.
Qed.

Lemma PEv_conf : forall w z,
  star sred (App (App PEv (Value (VSome w))) (Value (VSome z))) Conflict.
Proof.
  intros w z. eapply star_trans; [apply PEv_app|].
  eapply star_step; [apply sred_match_Some|].
  cbn. eapply star_step; [apply sred_match_Some|].
  cbn. apply star_refl.
Qed.

Lemma PEv_conf_left : forall u,
  star sred (App (App PEv Conflict) u) Conflict.
Proof.
  intros u.
  eapply star_step; [apply sred_app_left; apply sred_app_left_conflict|].
  apply star_one. apply sred_app_right_conflict.
Qed.

Lemma PE_arg : forall a t y, star sred a t ->
  star sred (App (App PE a) (Value y)) (App (App PEv t) (Value y)).
Proof.
  intros a t y H.
  eapply star_step; [apply sred_app_left; apply sred_app_left; apply PE_lam|].
  apply star_App_l, star_App_r, H.
Qed.

Lemma Fold_cons : forall a t L y, star sred a t ->
  star sred (Fold PE (a :: L) (Value y)) (Fold PE L (App (App PEv t) (Value y))).
Proof.
  intros a t L y H.
  eapply star_step; [apply sred_Fold_rec|].
  apply star_Fold_acc. apply PE_arg, H.
Qed.

Lemma Fold_none : forall L, star sred (Fold PE L ENone) (Fold PE L (Value VNone)).
Proof.
  intros L. apply star_Fold_acc. apply star_one. apply sred_None.
Qed.

Lemma Fold_cons_none : forall a t L, star sred a t ->
  star sred (Fold PE (a :: L) ENone) (Fold PE L (App (App PEv t) (Value VNone))).
Proof.
  intros. eapply star_trans; [apply Fold_none|]. apply Fold_cons. assumption.
Qed.

Lemma Fold_val : forall x y L K,
  star sred (App (App PEv (Value x)) (Value y)) K ->
  star sred (Fold PE (Value x :: L) (Value y)) (Fold PE L K).
Proof.
  intros x y L K H. eapply star_trans; [apply Fold_cons, star_refl|].
  apply star_Fold_acc, H.
Qed.

Lemma Fold_val_none : forall x L K,
  star sred (App (App PEv (Value x)) (Value VNone)) K ->
  star sred (Fold PE (Value x :: L) ENone) (Fold PE L K).
Proof.
  intros. eapply star_trans; [apply Fold_none|]. apply Fold_val. assumption.
Qed.

Lemma Fold_nil : forall v, star sred (Fold PE [] (Value v)) (Value v).
Proof. intros. apply star_one. apply sred_Fold_init. Qed.

Lemma Fold_conflict : forall L, star sred (Fold PE L Conflict) Conflict.
Proof. intros. apply star_one. apply sred_Fold_Conflict. Qed.

Lemma F_nil : star sred (Fold PE [] ENone) (Value VNone).
Proof. eapply star_trans; [apply Fold_none|]. apply Fold_nil. Qed.

Lemma F_pp : forall a b L,
  star sred (Fold PE (Value (VSome a) :: Value (VSome b) :: L) ENone) Conflict.
Proof.
  intros a b L.
  eapply star_trans; [apply Fold_val_none, PEv_y_none|].
  eapply star_trans; [apply Fold_val, PEv_conf|].
  apply Fold_conflict.
Qed.

Lemma F_single : forall a, star sred (Fold PE [Value (VSome a)] ENone) (Value (VSome a)).
Proof.
  intros a.
  eapply star_trans; [apply Fold_val_none, PEv_y_none|].
  apply Fold_nil.
Qed.

Lemma F_c0 : forall L, star sred (Fold PE (Conflict :: L) ENone) Conflict.
Proof.
  intros L.
  eapply star_trans; [apply Fold_cons_none, star_refl|].
  eapply star_trans; [apply star_Fold_acc, PEv_conf_left|].
  apply Fold_conflict.
Qed.

Lemma F_pc : forall a L,
  star sred (Fold PE (Value (VSome a) :: Conflict :: L) ENone) Conflict.
Proof.
  intros a L.
  eapply star_trans; [apply Fold_val_none, PEv_y_none|].
  eapply star_trans; [apply Fold_cons, star_refl|].
  eapply star_trans; [apply star_Fold_acc, PEv_conf_left|].
  apply Fold_conflict.
Qed.

(** Cases where the list heads are joined at a common reduct. *)

Lemma F_pe : forall a L,
  star sred (Fold PE (Value (VSome a) :: ENone :: L) ENone)
    (Fold PE L (Value (VSome a))).
Proof.
  intros a L.
  eapply star_trans; [apply Fold_val_none, PEv_y_none|].
  eapply star_trans; [apply Fold_cons; apply star_one; apply sred_None|].
  apply star_Fold_acc. apply PEv_x_none.
Qed.

Lemma F_p : forall a L,
  star sred (Fold PE (Value (VSome a) :: L) ENone) (Fold PE L (Value (VSome a))).
Proof.
  intros a L. apply Fold_val_none, PEv_y_none.
Qed.

Lemma F_ee : forall L,
  star sred (Fold PE (ENone :: L) ENone) (Fold PE L (Value VNone)).
Proof.
  intros L.
  eapply star_trans; [apply Fold_cons_none; apply star_one; apply sred_None|].
  apply star_Fold_acc, PEv_y_none.
Qed.

(** * Main proof *)

Lemma direct : forall a b, sred a b ->
  exists t, star sred a t /\ star sred b t.
Proof. intros a b H. exists b. split; [apply star_one, H|apply star_refl]. Qed.

Lemma trans_env : forall sigma n,
  trans (subst_of_env sigma n) = subst_of_env (List.map trans_value sigma) n.
Proof.
  intros sigma n. unfold subst_of_env.
  rewrite nth_error_map.
  destruct (nth_error sigma n); simpl; [reflexivity|].
  rewrite length_map. reflexivity.
Qed.

Lemma get_op_trans : forall op v1 v2 v,
  Some v = get_op op v1 v2 ->
  Some (trans_value v) = get_op op (trans_value v1) (trans_value v2).
Proof.
  intros op v1 v2 v H.
  destruct op, v1, v2; simpl in *; try discriminate; inversion H; subst; reflexivity.
Qed.

Lemma D_nil : forall tj tc,
  star sred (trans (Default [] tj tc)) (If (trans tj) (trans tc) ENone).
Proof.
  intros tj tc. simpl.
  eapply star_trans; [apply star_Match, F_nil|].
  apply star_one. apply sred_match_None.
Qed.

Lemma D_join : forall F1 F2 C B1 B2,
  star sred F1 C -> star sred F2 C ->
  exists c, star sred (Match_ F1 B1 B2) c /\ star sred (Match_ F2 B1 B2) c.
Proof.
  intros F1 F2 C B1 B2 H1 H2. exists (Match_ C B1 B2).
  split; apply star_Match; assumption.
Qed.

Theorem correction_small_steps:
  forall s1 s2,
  sred s1 s2 ->
  exists target,
    star sred
      (trans s1) target /\
    star sred
      (trans s2) target.
Proof.
  intros s1 s2 H. induction H.
  - (* lam *) apply direct. simpl. apply sred_lam.
  - (* beta *) apply direct. simpl.
    rewrite (trans_subst t (subst_of_env (v :: sigma'))
      (subst_of_env (List.map trans_value (v :: sigma')))); [|apply trans_env].
    apply sred_beta.
  - apply direct. simpl. apply sred_app_left_conflict.
  - apply direct. simpl. apply sred_app_right_conflict.
  - simpl. apply (join_cong (fun x => App (Value (Closure (trans t) (List.map trans_value sigma))) x));
      [intros; apply star_App_r; assumption|exact IHsred].
  - simpl. apply (join_cong (fun x => App x (trans u)));
      [intros; apply star_App_l; assumption|exact IHsred].
  - apply direct. simpl. apply sred_binop_finish. apply get_op_trans. assumption.
  - apply direct. simpl. apply sred_binop_right_conflict.
  - apply direct. simpl. apply sred_binop_left_conflict.
  - simpl. apply (join_cong (fun x => Binop op (Value (trans_value v)) x));
      [intros; apply star_Binop_r; assumption|exact IHsred].
  - simpl. apply (join_cong (fun x => Binop op x (trans u)));
      [intros; apply star_Binop_l; assumption|exact IHsred].
  - (* default JTrue *)
    eapply join_steps; [|apply star_refl].
    eapply star_trans; [apply D_nil|]. simpl. apply star_one. apply sred_if_true.
  - eapply join_steps; [|apply star_refl].
    eapply star_trans; [apply D_nil|]. simpl. apply star_one. apply sred_if_false.
  - eapply join_steps; [|apply star_refl].
    eapply star_trans; [apply D_nil|]. simpl. apply star_one. apply sred_if_cond_conflict.
  - (* default J *)
    destruct IHsred as [c [H1 H2]].
    exists (If c (trans tc) ENone). split.
    + eapply star_trans; [apply D_nil|]. apply star_If, H1.
    + eapply star_trans; [apply D_nil|]. apply star_If, H2.
  - (* default conflict *)
    eapply join_steps; [|apply star_refl]. simpl.
    eapply star_trans; [apply star_Match, F_pp|]. apply star_one. apply sred_match_conflict.
  - (* E_value *)
    eapply join_steps; [|apply star_refl]. simpl.
    eapply star_trans; [apply star_Match, F_single|].
    eapply star_step; [apply sred_match_Some|]. cbn.
    apply star_one. apply sred_Some.
  - eapply join_steps; [|apply star_refl]. simpl.
    eapply star_trans; [apply star_Match, F_c0|]. apply star_one. apply sred_match_conflict.
  - eapply join_steps; [|apply star_refl]. simpl.
    eapply star_trans; [apply star_Match, F_pc|]. apply star_one. apply sred_match_conflict.
  - (* E_one_empty *) simpl. eapply D_join; [apply F_pe|apply F_p].
  - (* E_zero_empty *) simpl. eapply D_join;
      [apply F_ee|apply Fold_none].
  - (* E_one *)
    destruct IHsred as [c [H1 H2]]. simpl.
    eapply D_join.
    + eapply star_trans; [apply Fold_val_none, PEv_y_none|]. apply Fold_cons, H1.
    + eapply star_trans; [apply Fold_val_none, PEv_y_none|]. apply Fold_cons, H2.
  - (* E_zero *)
    destruct IHsred as [c [H1 H2]]. simpl.
    eapply D_join; apply Fold_cons_none; eassumption.
  - apply direct. simpl. apply sred_match_None.
  - apply direct. simpl.
    rewrite (trans_subst t2 (Value v .: ids) (Value (trans_value v) .: ids));
      [|intros [|n]; reflexivity].
    apply sred_match_Some.
  - apply direct. simpl. apply sred_match_conflict.
  - simpl. apply (join_cong (fun x => Match_ x (trans t1) (trans t2)));
      [intros; apply star_Match; assumption|exact IHsred].
  - apply direct. simpl. apply sred_None.
  - apply direct. simpl. apply sred_Some_conflict.
  - apply direct. simpl. apply sred_Some.
  - simpl. apply (join_cong (fun x => ESome x));
      [intros; apply star_ESome; assumption|exact IHsred].
  - apply direct. simpl. apply sred_if_cond_conflict.
  - apply direct. simpl. apply sred_if_true.
  - apply direct. simpl. apply sred_if_false.
  - simpl. apply (join_cong (fun x => If x (trans ta) (trans tb)));
      [intros; apply star_If; assumption|exact IHsred].
  - (* ErrorOnEmpty *)
    simpl. apply (join_cong (fun x => Match_ x Conflict (Var 0)));
      [intros; apply star_Match; assumption|exact IHsred].
  - (* eoe_empty *)
    eapply join_steps; [|apply star_refl]. simpl.
    eapply star_trans; [apply star_Match, star_one, sred_None|].
    apply star_one. apply sred_match_None.
  - eapply join_steps; [|apply star_refl]. simpl.
    eapply star_step; [apply sred_match_Some|]. cbn. apply star_refl.
  - apply direct. simpl. apply sred_match_conflict.
  - apply direct. simpl. apply sred_Some.
  - simpl. apply (join_cong (fun x => ESome x));
      [intros; apply star_ESome; assumption|exact IHsred].
  - apply direct. simpl. apply sred_Some_conflict.
  - apply direct. simpl. apply sred_Fold_rec.
  - apply direct. simpl. apply sred_Fold_init.
  - simpl. apply (join_cong (fun x => Fold (trans f) (List.map trans ts) x));
      [intros; apply star_Fold_acc; assumption|exact IHsred].
  - apply direct. simpl. apply sred_Fold_Conflict.
Qed.
