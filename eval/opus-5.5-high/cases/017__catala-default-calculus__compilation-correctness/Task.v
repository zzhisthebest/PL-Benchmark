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

(* ---------- Helper lemmas ---------- *)

From Stdlib Require Import List FunctionalExtensionality.
Import ListNotations.

Section TermInd.
  Variable P : term -> Prop.
  Hypothesis HVar : forall x, P (Var x).
  Hypothesis HApp : forall t1 t2, P t1 -> P t2 -> P (App t1 t2).
  Hypothesis HLam : forall t, P t -> P (Lam t).
  Hypothesis HErrorOnEmpty : forall t, P t -> P (ErrorOnEmpty t).
  Hypothesis HDefaultPure : forall t, P t -> P (DefaultPure t).
  Hypothesis HDefault : forall ts tj tc, Forall P ts -> P tj -> P tc -> P (Default ts tj tc).
  Hypothesis HEmpty : P Empty.
  Hypothesis HConflict : P Conflict.
  Hypothesis HValue : forall v, P (Value v).
  Hypothesis HBinop : forall op t1 t2, P t1 -> P t2 -> P (Binop op t1 t2).
  Hypothesis HMatch : forall u t1 t2, P u -> P t1 -> P t2 -> P (Match_ u t1 t2).
  Hypothesis HENone : P ENone.
  Hypothesis HESome : forall t, P t -> P (ESome t).
  Hypothesis HFold : forall f ts t, P f -> Forall P ts -> P t -> P (Fold f ts t).
  Hypothesis HIf : forall t ta tb, P t -> P ta -> P tb -> P (If t ta tb).

  Fixpoint term_ind' (t : term) : P t :=
    match t with
    | Var x => HVar x
    | App t1 t2 => HApp t1 t2 (term_ind' t1) (term_ind' t2)
    | Lam t => HLam t (term_ind' t)
    | ErrorOnEmpty t => HErrorOnEmpty t (term_ind' t)
    | DefaultPure t => HDefaultPure t (term_ind' t)
    | Default ts tj tc =>
      HDefault ts tj tc
        ((fix go (l : list term) : Forall P l :=
            match l with
            | [] => Forall_nil P
            | h :: r => Forall_cons h (term_ind' h) (go r)
            end) ts)
        (term_ind' tj) (term_ind' tc)
    | Empty => HEmpty
    | Conflict => HConflict
    | Value v => HValue v
    | Binop op t1 t2 => HBinop op t1 t2 (term_ind' t1) (term_ind' t2)
    | Match_ u t1 t2 => HMatch u t1 t2 (term_ind' u) (term_ind' t1) (term_ind' t2)
    | ENone => HENone
    | ESome t => HESome t (term_ind' t)
    | Fold f ts t =>
      HFold f ts t (term_ind' f)
        ((fix go (l : list term) : Forall P l :=
            match l with
            | [] => Forall_nil P
            | h :: r => Forall_cons h (term_ind' h) (go r)
            end) ts)
        (term_ind' t)
    | If t ta tb => HIf t ta tb (term_ind' t) (term_ind' ta) (term_ind' tb)
    end.
End TermInd.

Lemma mmap_list_map (f : term -> term) (l : list term) :
  mmap f l = List.map f l.
Proof. induction l; [reflexivity|]. simpl in *. rewrite <- IHl. reflexivity. Qed.

Lemma trans_rename :
  forall t xi, trans (rename xi t) = rename xi (trans t).
Proof.
  induction t using term_ind'; intros xi; simpl;
    repeat match goal with
           | H : forall xi, trans (rename xi ?t) = _ |- _ => rewrite H; clear H
           end;
    try reflexivity.
  - rewrite !mmap_list_map, !map_map.
    erewrite map_ext_Forall; [reflexivity|].
    eapply Forall_impl; [|exact H]; intros a Ha; apply Ha.
  - rewrite !mmap_list_map, !map_map.
    erewrite map_ext_Forall; [reflexivity|].
    eapply Forall_impl; [|exact H]; intros a Ha; apply Ha.
Qed.

Lemma up_trans (sigma : var -> term) :
  up sigma >>> trans = up (sigma >>> trans).
Proof.
  apply functional_extensionality; intros [|n]; unfold up; simpl.
  - reflexivity.
  - apply trans_rename.
Qed.

Lemma trans_subst :
  forall t sigma, trans t.[sigma] = (trans t).[sigma >>> trans].
Proof.
  induction t using term_ind'; intros sigma; simpl;
    repeat match goal with
           | H : forall sigma, trans ?t.[sigma] = _ |- _ =>
             rewrite H; clear H
           end;
    rewrite ?up_trans;
    try reflexivity.
  - rewrite !mmap_list_map, !map_map.
    erewrite map_ext_Forall; [reflexivity|].
    eapply Forall_impl; [|exact H]; intros a Ha; apply Ha.
  - rewrite !mmap_list_map, !map_map.
    erewrite map_ext_Forall; [reflexivity|].
    eapply Forall_impl; [|exact H]; intros a Ha; apply Ha.
Qed.

Lemma subst_of_env_trans (l : list value) :
  subst_of_env l >>> trans = subst_of_env (List.map trans_value l).
Proof.
  apply functional_extensionality; intros n.
  unfold subst_of_env, funcomp.
  rewrite nth_error_map, length_map.
  destruct (nth_error l n); reflexivity.
Qed.

Lemma subst_one_trans (v : value) :
  (Value v .: ids) >>> trans = Value (trans_value v) .: ids.
Proof.
  apply functional_extensionality; intros [|n]; reflexivity.
Qed.

(* Reduction sequences *)

Lemma star_one : forall a b, sred a b -> star sred a b.
Proof. intros. eapply star_step; [eassumption | apply star_refl]. Qed.

Lemma star_trans :
  forall a b c, star sred a b -> star sred b c -> star sred a c.
Proof.
  intros a b c H; induction H; intros; [assumption|].
  eapply star_step; eauto.
Qed.

Lemma star_ctx (f : term -> term) :
  (forall a b, sred a b -> sred (f a) (f b)) ->
  forall a b, star sred a b -> star sred (f a) (f b).
Proof.
  intros Hf a b H; induction H; [apply star_refl|].
  eapply star_step; eauto.
Qed.

Ltac ctx f :=
  apply (star_ctx f); [intros ? ? ?; eauto using sred |].

Notation pe_clo :=
  (Value (Closure (Lam (Match_ (Var 0) (Var 1) (Match_ (Var 2) (Var 1) (Conflict)))) [])) (only parsing).

Lemma pe_lam : sred process_exceptions pe_clo.
Proof. apply sred_lam. Qed.

Lemma pe_values :
  forall x y,
    star sred (App (App pe_clo (Value x)) (Value y))
      (Match_ (Value y) (Value x) (Match_ (Value x) (Value y) Conflict)).
Proof.
  intros.
  eapply star_step. apply sred_app_left. apply sred_beta.
  eapply star_step. apply sred_app_left. apply sred_lam.
  eapply star_step. apply sred_beta.
  apply star_refl.
Qed.

Lemma fold_cons :
  forall h ts v,
    star sred (Fold process_exceptions (h :: ts) (Value v))
      (Fold process_exceptions ts (App (App pe_clo h) (Value v))).
Proof.
  intros.
  eapply star_step. apply sred_Fold_rec.
  apply star_one. apply sred_Fold_step. apply sred_app_left. apply sred_app_left.
  apply pe_lam.
Qed.

Lemma fold_pe_acc_none :
  forall x ts,
    star sred (Fold process_exceptions (Value x :: ts) (Value VNone))
      (Fold process_exceptions ts (Value x)).
Proof.
  intros. eapply star_trans. apply fold_cons.
  ctx (fun u => Fold process_exceptions ts u).
  eapply star_trans. apply pe_values.
  apply star_one. apply sred_match_None.
Qed.

Lemma fold_pe_none_acc :
  forall v ts,
    star sred (Fold process_exceptions (Value VNone :: ts) (Value (VSome v)))
      (Fold process_exceptions ts (Value (VSome v))).
Proof.
  intros. eapply star_trans. apply fold_cons.
  ctx (fun u => Fold process_exceptions ts u).
  eapply star_trans. apply pe_values.
  eapply star_step. apply sred_match_Some.
  apply star_one. apply sred_match_None.
Qed.

Lemma fold_pe_some_some :
  forall v w ts,
    star sred (Fold process_exceptions (Value (VSome w) :: ts) (Value (VSome v)))
      Conflict.
Proof.
  intros. eapply star_trans. apply fold_cons.
  eapply star_trans.
  ctx (fun u => Fold process_exceptions ts u).
  eapply star_trans. apply pe_values.
  eapply star_step. apply sred_match_Some.
  apply star_one. apply sred_match_Some.
  apply star_one. apply sred_Fold_Conflict.
Qed.

Lemma fold_pe_conflict :
  forall v ts,
    star sred (Fold process_exceptions (Conflict :: ts) (Value v)) Conflict.
Proof.
  intros. eapply star_trans. apply fold_cons.
  eapply star_step. apply sred_Fold_step. apply sred_app_left.
  apply sred_app_left_conflict.
  eapply star_step. apply sred_Fold_step. apply sred_app_right_conflict.
  apply star_one. apply sred_Fold_Conflict.
Qed.

Lemma fold_start :
  forall ts,
    star sred (Fold process_exceptions ts ENone)
      (Fold process_exceptions ts (Value VNone)).
Proof. intros. apply star_one. apply sred_Fold_step. apply sred_None. Qed.

Lemma fold_enone_none :
  forall ts,
    star sred (Fold process_exceptions (ENone :: ts) (Value VNone))
      (Fold process_exceptions ts (Value VNone)).
Proof.
  intros. eapply star_trans. apply fold_cons.
  ctx (fun u => Fold process_exceptions ts u).
  eapply star_step. apply sred_app_left. apply sred_app_right. apply sred_None.
  eapply star_trans. apply pe_values.
  apply star_one. apply sred_match_None.
Qed.

Lemma fold_enone_some :
  forall v ts,
    star sred (Fold process_exceptions (ENone :: ts) (Value (VSome v)))
      (Fold process_exceptions ts (Value (VSome v))).
Proof.
  intros. eapply star_trans. apply fold_cons.
  ctx (fun u => Fold process_exceptions ts u).
  eapply star_step. apply sred_app_left. apply sred_app_right. apply sred_None.
  eapply star_trans. apply pe_values.
  eapply star_step. apply sred_match_Some.
  apply star_one. apply sred_match_None.
Qed.

Lemma fold_elem_ctx :
  forall ts a b v,
    star sred a b ->
    star sred (Fold process_exceptions ts (App (App pe_clo a) v))
      (Fold process_exceptions ts (App (App pe_clo b) v)).
Proof.
  intros. ctx (fun u => Fold process_exceptions ts (App (App pe_clo u) v)).
  assumption.
Qed.

Lemma match_ctx :
  forall u u' t1 t2,
    star sred u u' -> star sred (Match_ u t1 t2) (Match_ u' t1 t2).
Proof. intros. ctx (fun u => Match_ u t1 t2). assumption. Qed.

Lemma default_empty :
  forall X Y, star sred (Match_ (Fold process_exceptions [] ENone) X Y) X.
Proof.
  intros. eapply star_trans. apply match_ctx. apply fold_start.
  eapply star_step. apply sred_match_cond. apply sred_Fold_init.
  apply star_one. apply sred_match_None.
Qed.

Ltac join_one :=
  match goal with
  | |- exists T, star sred _ T /\ star sred ?b T =>
    exists b; split; [apply star_one; eauto using sred | apply star_refl]
  end.

Ltac join_ctx f :=
  match goal with
  | IH : exists T, star sred _ T /\ star sred _ T |- _ =>
    let T := fresh "T" in
    let H1 := fresh "H1" in
    let H2 := fresh "H2" in
    destruct IH as [T [H1 H2]]; exists (f T);
    split; ctx f; assumption
  end.

Theorem correction_small_steps:
  forall s1 s2,
  sred s1 s2 ->
  exists target,
    star sred
      (trans s1) target /\
    star sred
      (trans s2) target.
Proof.
  intros s1 s2 H; induction H; simpl.
  - (* lam *) join_one.
  - (* beta *)
    exists (trans t.[subst_of_env (v :: sigma')]); split; [|apply star_refl].
    apply star_one. rewrite trans_subst, subst_of_env_trans. apply sred_beta.
  - join_one.
  - join_one.
  - join_ctx (fun u => App (Value (Closure (trans t) (map trans_value sigma))) u).
  - join_ctx (fun w => App w (trans u)).
  - (* binop *)
    exists (Value (trans_value v)); split; [|apply star_refl].
    apply star_one. apply sred_binop_finish.
    destruct op, v1, v2; simpl in H; try discriminate; inversion H; reflexivity.
  - join_one.
  - join_one.
  - join_ctx (fun u => Binop op (Value (trans_value v)) u).
  - join_ctx (fun w => Binop op w (trans u)).
  - (* JTrue *)
    exists (trans tc); split; [|apply star_refl].
    eapply star_trans. apply default_empty. apply star_one. apply sred_if_true.
  - (* JFalse *)
    exists ENone; split; [|apply star_refl].
    eapply star_trans. apply default_empty. apply star_one. apply sred_if_false.
  - (* JConflict *)
    exists Conflict; split; [|apply star_refl].
    eapply star_trans. apply default_empty. apply star_one. apply sred_if_cond_conflict.
  - (* J *)
    destruct IHsred as [T [H1 H2]].
    exists (If T (trans tc) ENone); split;
      (eapply star_trans; [apply default_empty | ctx (fun u => If u (trans tc) ENone); assumption]).
  - (* default conflict *)
    exists Conflict; split; [|apply star_refl].
    eapply star_trans. apply match_ctx.
    eapply star_trans. apply fold_start.
    eapply star_trans. apply fold_pe_acc_none. apply fold_pe_some_some.
    apply star_one. apply sred_match_conflict.
  - (* E_value *)
    exists (Value (VSome (trans_value vi))); split; [|apply star_refl].
    eapply star_trans. apply match_ctx.
    eapply star_trans. apply fold_start.
    eapply star_trans. apply fold_pe_acc_none. apply star_one. apply sred_Fold_init.
    eapply star_step. apply sred_match_Some.
    apply star_one. apply sred_Some.
  - (* E_zero_conflict *)
    exists Conflict; split; [|apply star_refl].
    eapply star_trans. apply match_ctx.
    eapply star_trans. apply fold_start. apply fold_pe_conflict.
    apply star_one. apply sred_match_conflict.
  - (* E_one_conflict *)
    exists Conflict; split; [|apply star_refl].
    eapply star_trans. apply match_ctx.
    eapply star_trans. apply fold_start.
    eapply star_trans. apply fold_pe_acc_none. apply fold_pe_conflict.
    apply star_one. apply sred_match_conflict.
  - (* E_one_empty *)
    eexists; split; apply match_ctx;
      (eapply star_trans; [apply fold_start|]);
      (eapply star_trans; [apply fold_pe_acc_none|]).
    + apply fold_enone_some.
    + apply star_refl.
  - (* E_zero_empty *)
    eexists; split; apply match_ctx;
      (eapply star_trans; [apply fold_start|]).
    + apply fold_enone_none.
    + apply star_refl.
  - (* E_one *)
    destruct IHsred as [T [H1 H2]].
    eexists; split; apply match_ctx;
      (eapply star_trans; [apply fold_start|]);
      (eapply star_trans; [apply fold_pe_acc_none|]);
      (eapply star_trans; [apply fold_cons|]);
      apply fold_elem_ctx; eassumption.
  - (* E_zero *)
    destruct IHsred as [T [H1 H2]].
    eexists; split; apply match_ctx;
      (eapply star_trans; [apply fold_start|]);
      (eapply star_trans; [apply fold_cons|]);
      apply fold_elem_ctx; eassumption.
  - join_one.
  - (* match_Some *)
    exists (trans t2.[Value v/]); split; [|apply star_refl].
    apply star_one. rewrite trans_subst, subst_one_trans. apply sred_match_Some.
  - join_one.
  - join_ctx (fun u => Match_ u (trans t1) (trans t2)).
  - join_one.
  - join_one.
  - join_one.
  - join_ctx (fun u => ESome u).
  - join_one.
  - join_one.
  - join_one.
  - join_ctx (fun u => If u (trans ta) (trans tb)).
  - join_ctx (fun u => Match_ u Conflict (Var 0)).
  - (* eoe_empty *)
    exists Conflict; split; [|apply star_refl].
    eapply star_step. apply sred_match_cond. apply sred_None.
    apply star_one. apply sred_match_None.
  - (* eoe_value *)
    exists (Value (trans_value v)); split; [|apply star_refl].
    apply star_one. apply sred_match_Some.
  - join_one.
  - join_one.
  - join_ctx (fun u => ESome u).
  - join_one.
  - join_one.
  - join_one.
  - join_ctx (fun u => Fold (trans f) (map trans ts) u).
  - join_one.
Qed.
