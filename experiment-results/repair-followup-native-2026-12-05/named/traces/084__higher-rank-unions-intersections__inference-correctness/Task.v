Require Import Coq.Program.Equality.

Require Import Program.Tactics.

Require Import Metalib.Metatheory.

Require Import List.
Require Import Lia.
From Stdlib Require Import Sorting.Permutation.

Require Import uni.notations.

Require Import uni.algo_worklist.def_extra.

Open Scope aworklist_scope.

Open Scope dworklist_scope.

(* The locally nameless view records the binding position of type names.
   Raw exterior slots and bound type names have disjoint representations. *)
Local Definition binder_label : atom := proj1_sig (atom_fresh empty).

Local Fixpoint binding_position (x : atom) (bs : list atom) : option nat :=
  match bs with
  | nil => None
  | b :: bs => if eq_var x b then Some 0 else option_map S (binding_position x bs)
  end.

Local Fixpoint view_typ (bs : list atom) (A : typ) : typ :=
  match A with
  | typ_exterior n => typ_exterior (2 * n)
  | typ_var_f x =>
      match binding_position x bs with
      | Some n => typ_exterior (S (2 * n))
      | None => typ_var_f x
      end
  | typ_arrow A B => typ_arrow (view_typ bs A) (view_typ bs B)
  | typ_all x A => typ_all binder_label (view_typ (x :: bs) A)
  | typ_union A B => typ_union (view_typ bs A) (view_typ bs B)
  | typ_intersection A B => typ_intersection (view_typ bs A) (view_typ bs B)
  | _ => A
  end.

Local Fixpoint view_exp (bs : list atom) (e : exp) : exp :=
  match e with
  | exp_abs e => exp_abs (view_exp bs e)
  | exp_app e f => exp_app (view_exp bs e) (view_exp bs f)
  | exp_tabs x e => exp_tabs binder_label (view_exp (x :: bs) e)
  | exp_tapp e A => exp_tapp (view_exp bs e) (view_typ bs A)
  | exp_anno e A => exp_anno (view_exp bs e) (view_typ bs A)
  | _ => e
  end.

Local Definition split_name (bs cs : list atom) (x : atom) : atom :=
  match binding_position x bs with
  | Some n => nth n cs x
  | None => x
  end.

Local Lemma position_in : forall x bs,
  binding_position x bs = None <-> ~ In x bs.
Proof.
  intros x bs. induction bs as [|b bs IH]; simpl.
  - tauto.
  - destruct (eq_var x b); subst; simpl.
    + split; [discriminate | tauto].
    + destruct (binding_position x bs); simpl in *; intuition congruence.
Qed.

Local Lemma position_length : forall x bs i,
  binding_position x bs = Some i -> i < length bs.
Proof.
  intros x bs. induction bs as [|b bs IH]; intros i H; simpl in *; try discriminate.
  destruct (eq_var x b); [inversion H; subst; auto with arith|].
  destruct (binding_position x bs); inversion H; subst; auto with arith.
Qed.

Local Lemma position_nth : forall bs i x,
  NoDup bs -> i < length bs -> binding_position (nth i bs x) bs = Some i.
Proof.
  induction bs as [|b bs IH]; intros [|i] x Hnodup Hlen; simpl in *;
    try lia.
  - destruct (eq_var b b); congruence.
  - inversion Hnodup; subst. destruct (eq_var (nth i bs x) b) as [Heq|Hneq].
    + exfalso. apply H1. rewrite <- Heq. apply nth_In. auto with arith.
    + rewrite IH; auto with arith.
Qed.

Local Definition fresh_in (L : atoms) := proj1_sig (atom_fresh L).

Local Lemma fresh_in_notin : forall L, fresh_in L `notin` L.
Proof. intro L. exact (proj2_sig (atom_fresh L)). Qed.

Local Lemma split_name_shadow : forall x y bs cs a,
  split_name (x :: bs) (y :: cs) a = shadow x y (split_name bs cs) a.
Proof.
  intros. unfold split_name, shadow. simpl.
  destruct (eq_var a x), (Atom.eq_dec x a); subst; try congruence.
  destruct (binding_position a bs); reflexivity.
Qed.

Local Definition covers (L : atoms) (xs : list atom) := forall x, In x xs -> x `in` L.
Local Definition apart (xs : list atom) (L : atoms) := forall x, In x xs -> x `notin` L.

Local Lemma rename_bound_position : forall bs cs x,
  length bs = length cs -> NoDup cs -> ~ In x cs ->
  binding_position (split_name bs cs x) cs = binding_position x bs.
Proof.
  intros bs cs x Hlen Hnd Hfresh. unfold split_name.
  destruct (binding_position x bs) eqn:E.
  - apply position_nth; auto. rewrite <- Hlen. eauto using position_length.
  - apply position_in. exact Hfresh.
Qed.

Local Lemma split_name_extend : forall bs cs (r : atom -> atom) x y,
  (forall a, r a = split_name bs cs a) ->
  forall a, shadow x y r a = split_name (x :: bs) (y :: cs) a.
Proof.
  intros. rewrite split_name_shadow. unfold shadow. destruct (Atom.eq_dec x a); auto.
Qed.

Local Ltac enlarge_covers :=
  unfold covers in *; simpl; intros x [<- | Hin];
  [fsetdec | match goal with H : forall _, In _ _ -> _ |- _ => specialize (H _ Hin); fsetdec end].

Local Lemma view_walk_typ : forall A bs cs L r site k,
  length bs = length cs -> NoDup cs -> covers L cs -> apart cs (names_typ A) ->
  (forall a, a `in` names_typ A -> a `in` L) ->
  (forall a, r a = split_name bs cs a) ->
  view_typ cs (walk_typ L r site k keep_type keep_term A) = view_typ bs A.
Proof.
  induction A; intros bs cs L r site k Hlen Hnd Hcov Hapart Hnames Hr; simpl in *;
    try reflexivity.
  - unfold keep_type. rewrite Hr, rename_bound_position; auto.
    + unfold split_name. destruct (binding_position X bs); reflexivity.
    + intro Hin. specialize (Hapart X Hin). fsetdec.
  - f_equal; [eapply IHA1 | eapply IHA2]; eauto;
      unfold apart in *; intros;
      try match goal with H : In _ _ |- _ => specialize (Hapart _ H); simpl in Hapart end;
      try match goal with H : _ `in` _ |- _ => specialize (Hnames _ H); simpl in Hnames end; fsetdec.
  - f_equal. eapply IHA.
    + simpl. congruence.
    + constructor; auto. pose proof (fresh_in_notin L). intro Hin.
      specialize (Hcov _ Hin). apply H. exact Hcov.
    + change (covers (add (fresh_in L) L) (fresh_in L :: cs)). enlarge_covers.
    + intros a [<- | Hin].
      * pose proof (fresh_in_notin L). change (fresh_in L `notin` names_typ A). intro Hin. apply H. apply Hnames. fsetdec.
      * specialize (Hapart _ Hin). fsetdec.
    + intros a Hin. assert (a `in` L) by (apply Hnames; fsetdec). fsetdec.
    + apply split_name_extend. exact Hr.
  - f_equal; [eapply IHA1 | eapply IHA2]; eauto;
      unfold apart in *; intros;
      try match goal with H : In _ _ |- _ => specialize (Hapart _ H); simpl in Hapart end;
      try match goal with H : _ `in` _ |- _ => specialize (Hnames _ H); simpl in Hnames end; fsetdec.
  - f_equal; [eapply IHA1 | eapply IHA2]; eauto;
      unfold apart in *; intros;
      try match goal with H : In _ _ |- _ => specialize (Hapart _ H); simpl in Hapart end;
      try match goal with H : _ `in` _ |- _ => specialize (Hnames _ H); simpl in Hnames end; fsetdec.
Qed.

Local Fixpoint read_typ (L : atoms) (bs : list atom) (A : typ) : typ :=
  match A with
  | typ_exterior n =>
      if Nat.odd n then typ_var_f (nth (Nat.div2 n) bs binder_label)
      else typ_exterior (Nat.div2 n)
  | typ_arrow A B => typ_arrow (read_typ L bs A) (read_typ L bs B)
  | typ_all _ A =>
      let x := fresh_in L in typ_all x (read_typ (add x L) (x :: bs) A)
  | typ_union A B => typ_union (read_typ L bs A) (read_typ L bs B)
  | typ_intersection A B => typ_intersection (read_typ L bs A) (read_typ L bs B)
  | _ => A
  end.

Local Lemma read_view_typ : forall A bs cs L r site k,
  length bs = length cs -> (forall a, r a = split_name bs cs a) ->
  read_typ L cs (view_typ bs A) = walk_typ L r site k keep_type keep_term A.
Proof.
  induction A; intros bs cs L r site k Hlen Hr; cbn [view_typ read_typ walk_typ];
    try reflexivity; try solve [f_equal; eauto].
  - rewrite Nat.odd_mul. change (typ_exterior (Nat.div2 (2 * n)) = typ_exterior n).
    f_equal. apply Nat.div2_double.
  - rewrite Hr. unfold split_name. destruct (binding_position X bs) eqn:E.
    + change ((if Nat.odd (S (2 * n)) then typ_var_f (nth (Nat.div2 (S (2 * n))) cs binder_label)
               else typ_exterior (Nat.div2 (S (2 * n)))) = typ_var_f (nth n cs X)).
      rewrite Nat.odd_succ, Nat.even_mul.
      rewrite Nat.div2_succ_double.
      rewrite (@nth_indep _ cs n binder_label X); auto.
      rewrite <- Hlen. eauto using position_length.
    + reflexivity.
  - f_equal. eapply IHA; [simpl; congruence | eapply split_name_extend; eauto].
Qed.

Local Lemma alpha_view_typ : forall A B, alpha_typ A B <-> view_typ nil A = view_typ nil B.
Proof.
  intros A B. unfold alpha_typ. set (L := union (names_typ A) (names_typ B)).
  split; intro E.
  - assert (HA : view_typ nil (walk_typ L (fun x => x) nil 0 keep_type keep_term A) =
                 view_typ nil A) by (apply view_walk_typ; try constructor; try reflexivity;
                   unfold covers, apart, L; simpl; intros; try contradiction; try reflexivity; fsetdec).
    assert (HB : view_typ nil (walk_typ L (fun x => x) nil 0 keep_type keep_term B) =
                 view_typ nil B) by (apply view_walk_typ; try constructor; try reflexivity;
                   unfold covers, apart, L; simpl; intros; try contradiction; try reflexivity; fsetdec).
    rewrite <- HA, <- HB, E. reflexivity.
  - rewrite <- (read_view_typ A nil nil), <- (read_view_typ B nil nil); simpl; auto.
    now rewrite E.
Qed.

Local Ltac smaller_names Hapart Hnames :=
  unfold apart in *; intros;
  try match goal with H : In _ _ |- _ => specialize (Hapart _ H); simpl in Hapart end;
  try match goal with H : _ `in` _ |- _ => specialize (Hnames _ H); simpl in Hnames end;
  fsetdec.

Local Lemma view_walk_exp : forall e bs cs L r site k,
  length bs = length cs -> NoDup cs -> covers L cs -> apart cs (names_exp e) ->
  (forall a, a `in` names_exp e -> a `in` L) ->
  (forall a, r a = split_name bs cs a) ->
  view_exp cs (walk_exp L r site k keep_type keep_term e) = view_exp bs e.
Proof.
  induction e; intros bs cs L r site k Hlen Hnd Hcov Hapart Hnames Hr; simpl in *;
    try reflexivity.
  - f_equal. eauto.
  - f_equal; [eapply IHe1 | eapply IHe2]; eauto; smaller_names Hapart Hnames.
  - f_equal. eapply IHe.
    + simpl. congruence.
    + constructor; auto. pose proof (fresh_in_notin L). intro Hin.
      specialize (Hcov _ Hin). apply H. exact Hcov.
    + change (covers (add (fresh_in L) L) (fresh_in L :: cs)). enlarge_covers.
    + intros a [<- | Hin].
      * pose proof (fresh_in_notin L). change (fresh_in L `notin` names_exp e).
        intro Hin. apply H. apply Hnames. fsetdec.
      * specialize (Hapart _ Hin). fsetdec.
    + intros a Hin. assert (a `in` L) by (apply Hnames; fsetdec). fsetdec.
    + apply split_name_extend. exact Hr.
  - f_equal; [eapply IHe | eapply view_walk_typ]; eauto; smaller_names Hapart Hnames.
  - f_equal; [eapply IHe | eapply view_walk_typ]; eauto; smaller_names Hapart Hnames.
Qed.

Local Fixpoint read_exp (L : atoms) (bs : list atom) (e : exp) : exp :=
  match e with
  | exp_abs e => exp_abs (read_exp L bs e)
  | exp_app e f => exp_app (read_exp L bs e) (read_exp L bs f)
  | exp_tabs _ e => let x := fresh_in L in exp_tabs x (read_exp (add x L) (x :: bs) e)
  | exp_tapp e A => exp_tapp (read_exp L bs e) (read_typ L bs A)
  | exp_anno e A => exp_anno (read_exp L bs e) (read_typ L bs A)
  | _ => e
  end.

Local Lemma read_view_exp : forall e bs cs L r site k,
  length bs = length cs -> (forall a, r a = split_name bs cs a) ->
  read_exp L cs (view_exp bs e) = walk_exp L r site k keep_type keep_term e.
Proof.
  induction e; intros bs cs L r site k Hlen Hr; cbn [view_exp read_exp walk_exp];
    try reflexivity; try solve [f_equal; eauto using read_view_typ].
  f_equal. eapply IHe; [simpl; congruence | eapply split_name_extend; eauto].
Qed.

Local Lemma alpha_view_exp : forall e f, alpha_exp e f <-> view_exp nil e = view_exp nil f.
Proof.
  intros e f. unfold alpha_exp. set (L := union (names_exp e) (names_exp f)).
  split; intro E.
  - assert (He : view_exp nil (walk_exp L (fun x => x) nil 0 keep_type keep_term e) =
                 view_exp nil e) by (apply view_walk_exp; try constructor; try reflexivity;
                    unfold covers, apart, L; simpl; intros; try contradiction; try reflexivity; fsetdec).
    assert (Hf : view_exp nil (walk_exp L (fun x => x) nil 0 keep_type keep_term f) =
                 view_exp nil f) by (apply view_walk_exp; try constructor; try reflexivity;
                    unfold covers, apart, L; simpl; intros; try contradiction; try reflexivity; fsetdec).
    rewrite <- He, <- Hf, E. reflexivity.
  - rewrite <- (read_view_exp e nil nil), <- (read_view_exp f nil nil); simpl; auto.
    now rewrite E.
Qed.

Local Fixpoint map_type_names (f : atom -> typ) (A : typ) : typ :=
  match A with
  | typ_var_f x => f x
  | typ_arrow A B => typ_arrow (map_type_names f A) (map_type_names f B)
  | typ_all b A => typ_all b (map_type_names f A)
  | typ_union A B => typ_union (map_type_names f A) (map_type_names f B)
  | typ_intersection A B => typ_intersection (map_type_names f A) (map_type_names f B)
  | _ => A
  end.

Local Fixpoint map_exp_names (f : atom -> typ) (g : nat -> nat -> exp) (k : nat) (e : exp) : exp :=
  match e with
  | exp_var_b n => g n k
  | exp_abs e => exp_abs (map_exp_names f g (S k) e)
  | exp_app e e' => exp_app (map_exp_names f g k e) (map_exp_names f g k e')
  | exp_tabs b e => exp_tabs b (map_exp_names f g k e)
  | exp_tapp e A => exp_tapp (map_exp_names f g k e) (map_type_names f A)
  | exp_anno e A => exp_anno (map_exp_names f g k e) (map_type_names f A)
  | _ => e
  end.

Local Definition names_below (A B : atoms) := forall x, x `in` A -> x `in` B.

Local Lemma position_append_absent : forall bs cs x,
  ~ In x cs -> binding_position x (bs ++ cs) = binding_position x bs.
Proof.
  induction bs; intros cs x H; simpl.
  - apply position_in. exact H.
  - destruct (eq_var x a); auto. rewrite IHbs; auto.
Qed.

Local Lemma view_extra_type_binders : forall A bs cs,
  apart cs (names_typ A) -> view_typ (bs ++ cs) A = view_typ bs A.
Proof.
  induction A; intros bs cs Hapart; simpl; try reflexivity.
  - rewrite position_append_absent; auto. intro Hin. specialize (Hapart X Hin). simpl in Hapart. fsetdec.
  - f_equal; [apply IHA1 | apply IHA2]; smaller_names Hapart Hapart.
  - f_equal. change (view_typ ((binder :: bs) ++ cs) A = view_typ (binder :: bs) A).
    apply IHA. smaller_names Hapart Hapart.
  - f_equal; [apply IHA1 | apply IHA2]; smaller_names Hapart Hapart.
  - f_equal; [apply IHA1 | apply IHA2]; smaller_names Hapart Hapart.
Qed.

Local Definition free_walk_agrees (U : atoms) (f : atom -> typ)
  (free : atom -> list atom -> typ) :=
  forall s, apart s U ->
    (forall x, In x s -> free x s = typ_var_f x) /\
    (forall x, x `in` U -> view_typ s (free x s) = f x).

Local Lemma bump_renaming_context : forall U L cs,
  names_below U L -> NoDup cs -> covers L cs -> apart cs U ->
  NoDup (fresh_in L :: cs) /\ covers (add (fresh_in L) L) (fresh_in L :: cs) /\
  apart (fresh_in L :: cs) U /\ names_below U (add (fresh_in L) L).
Proof.
  intros U L cs Hsub Hnd Hcov Hapart. pose proof (fresh_in_notin L) as Hfresh.
  repeat split.
  - constructor; auto.
  - enlarge_covers.
  - intros a [<- | Hin]; auto.
  - unfold names_below in *. intros a Hin. specialize (Hsub _ Hin). fsetdec.
Qed.

Local Lemma view_walk_type_map : forall A bs cs U L r k f free slot,
  length bs = length cs -> NoDup cs -> covers L cs -> apart cs U ->
  names_below (names_typ A) U -> names_below U L ->
  (forall x, r x = split_name bs cs x) -> free_walk_agrees U f free ->
  view_typ cs (walk_typ L r cs k free slot A) = map_type_names f (view_typ bs A).
Proof.
  induction A; intros bs cs U L r k f free slot Hlen Hnd Hcov Hapart Hnames Hsub Hr Hfree;
    cbn [walk_typ view_typ names_typ map_type_names]; try reflexivity.
  - rewrite Hr. unfold split_name. destruct (binding_position X bs) eqn:Hx.
    + assert (Hn : n < length cs) by (rewrite <- Hlen; eauto using position_length).
      destruct (Hfree cs Hapart) as [Hbound _]. rewrite Hbound by now apply nth_In.
      cbn [view_typ]. now rewrite position_nth.
    + apply (proj2 (Hfree cs Hapart)). apply Hnames. simpl; fsetdec.
  - f_equal; [eapply IHA1 | eapply IHA2]; eauto;
      unfold names_below in *; intros a Ha; apply Hnames; simpl; fsetdec.
  - destruct (bump_renaming_context U L cs Hsub Hnd Hcov Hapart) as (Hnd' & Hcov' & Hapart' & Hsub').
    f_equal. eapply IHA; eauto using split_name_extend.
    + simpl. congruence.
    + unfold names_below in *. intros a Ha. apply Hnames. simpl; fsetdec.
  - f_equal; [eapply IHA1 | eapply IHA2]; eauto;
      unfold names_below in *; intros a Ha; apply Hnames; simpl; fsetdec.
  - f_equal; [eapply IHA1 | eapply IHA2]; eauto;
      unfold names_below in *; intros a Ha; apply Hnames; simpl; fsetdec.
Qed.

Local Lemma view_walk_exp_map : forall e bs cs U L r k f free g slot,
  length bs = length cs -> NoDup cs -> covers L cs -> apart cs U ->
  names_below (names_exp e) U -> names_below U L ->
  (forall x, r x = split_name bs cs x) -> free_walk_agrees U f free ->
  (forall n s d, apart s U -> view_exp s (slot n s d) = g n d) ->
  view_exp cs (walk_exp L r cs k free slot e) = map_exp_names f g k (view_exp bs e).
Proof.
  induction e; intros bs cs U L r k f free g slot Hlen Hnd Hcov Hapart Hnames Hsub Hr Hfree Hslot;
    cbn [walk_exp view_exp names_exp map_exp_names]; try reflexivity.
  - auto.
  - f_equal. eauto.
  - f_equal; [eapply IHe1 | eapply IHe2]; eauto;
      unfold names_below in *; intros a Ha; apply Hnames; simpl; fsetdec.
  - destruct (bump_renaming_context U L cs Hsub Hnd Hcov Hapart) as (Hnd' & Hcov' & Hapart' & Hsub').
    f_equal. eapply IHe; eauto using split_name_extend.
    + simpl. congruence.
    + unfold names_below in *. intros a Ha. apply Hnames. simpl; fsetdec.
  - f_equal; [eapply IHe | eapply view_walk_type_map]; eauto;
      unfold names_below in *; intros a Ha; apply Hnames; simpl; fsetdec.
  - f_equal; [eapply IHe | eapply view_walk_type_map]; eauto;
      unfold names_below in *; intros a Ha; apply Hnames; simpl; fsetdec.
Qed.

Local Fixpoint no_exterior (A : typ) : Prop :=
  match A with
  | typ_exterior _ => False
  | typ_all _ A => no_exterior A
  | typ_arrow A B | typ_union A B | typ_intersection A B => no_exterior A /\ no_exterior B
  | _ => True
  end.

Local Lemma at_site_clean : forall A s, no_exterior A -> at_site_typ s A = A.
Proof. induction A; simpl; intros s H; intuition; f_equal; auto. Qed.

Local Lemma walk_clean : forall A L r s k f g,
  (forall x s, no_exterior (f x s)) ->
  (no_exterior (walk_typ L r s k f g A) <-> no_exterior A).
Proof.
  induction A; intros L r s k f g Hf; simpl; try tauto.
  - specialize (Hf (r X) s). tauto.
  - rewrite IHA1, IHA2; intuition.
  - apply IHA; auto.
  - rewrite IHA1, IHA2; intuition.
  - rewrite IHA1, IHA2; intuition.
Qed.

Local Lemma subst_var_clean : forall A b x,
  no_exterior (open_typ_wrt_typ b A (typ_var_f x)) <-> no_exterior A.
Proof.
  intros; unfold open_typ_wrt_typ, subst_typ_in_typ.
  apply walk_clean. intros. destruct (eq_var x0 b); exact I.
Qed.

Local Lemma dwf_clean : forall E A, d_wf_typ E A -> no_exterior A.
Proof.
  intros E A H; induction H; simpl; auto.
  destruct (atom_fresh L) as [x Hx]. apply (subst_var_clean A bn_A x). auto.
Qed.

Local Definition replace_name (x : atom) (v : typ) (y : atom) : typ :=
  if eq_var y x then v else typ_var_f y.

Local Lemma subst_walk_agrees : forall X A U,
  no_exterior A -> X `in` U -> names_below (names_typ A) U ->
  free_walk_agrees U (replace_name X (view_typ nil A))
     (fun z s => if eq_var z X then at_site_typ s A else typ_var_f z).
Proof.
  intros X A U HA HX Hnames s Hapart. unfold replace_name. split.
  - intros x Hx. destruct (eq_var x X); subst; auto. exfalso. exact (Hapart _ Hx HX).
  - intros x Hx. destruct (eq_var x X).
    + rewrite at_site_clean by assumption. change (view_typ (nil ++ s) A = view_typ nil A).
      apply view_extra_type_binders. intros z Hz Hin. exact (Hapart _ Hz (Hnames _ Hin)).
    + cbn [view_typ]. assert (binding_position x s = None).
      { apply position_in. intro Hin. exact (Hapart _ Hin Hx). }
      now rewrite H.
Qed.

Local Lemma view_subst_typ : forall A X T, no_exterior T ->
  view_typ nil (subst_typ_in_typ T X A) =
    map_type_names (replace_name X (view_typ nil T)) (view_typ nil A).
Proof.
  intros A X T HT; unfold subst_typ_in_typ.
  eapply view_walk_type_map with (bs := nil) (U := add X (union (names_typ A) (names_typ T)));
    try reflexivity; try solve [constructor]; try solve [intros ? []];
    try solve [unfold names_below; fsetdec].
  apply subst_walk_agrees; auto; unfold names_below; fsetdec.
Qed.

Local Lemma view_subst_exp : forall e X T, no_exterior T ->
  view_exp nil (subst_typ_in_exp T X e) =
    map_exp_names (replace_name X (view_typ nil T)) (fun i _ => exp_var_b i) 0 (view_exp nil e).
Proof.
  intros e X T HT; unfold subst_typ_in_exp.
  eapply view_walk_exp_map with (bs := nil) (U := add X (union (names_exp e) (names_typ T)));
    try reflexivity; try solve [constructor]; try solve [intros ? []];
    try solve [unfold names_below; fsetdec].
  apply subst_walk_agrees; auto; unfold names_below; fsetdec.
Qed.

Local Definition open_term_at (x : atom) (i k : nat) : exp :=
  match Nat.compare i k with
  | Lt => exp_var_b i
  | Eq => exp_var_f x
  | Gt => exp_var_b (Nat.pred i)
  end.

Local Lemma view_open_term : forall e x,
  view_exp nil (open_exp_wrt_exp e (exp_var_f x)) =
    map_exp_names typ_var_f (open_term_at x) 0 (view_exp nil e).
Proof.
  intros e x. unfold open_exp_wrt_exp.
  eapply view_walk_exp_map with (bs := nil) (U := names_exp e);
    try reflexivity; try solve [constructor]; try solve [intros ? []];
    try solve [unfold names_below; simpl; fsetdec].
  - intros s Hapart. split; [reflexivity |].
    intros a Ha. unfold keep_type. simpl. assert (binding_position a s = None).
    { apply position_in. intro Hin. exact (Hapart _ Hin Ha). }
    now rewrite H.
  - unfold open_term_at. intros i s k _. destruct (Nat.compare i k); reflexivity.
Qed.

Local Fixpoint instantiate_view (k : nat) (v A : typ) : typ :=
  match A with
  | typ_exterior n => if Nat.eqb n (S (2 * k)) then v else A
  | typ_arrow A B => typ_arrow (instantiate_view k v A) (instantiate_view k v B)
  | typ_all b A => typ_all b (instantiate_view (S k) v A)
  | typ_union A B => typ_union (instantiate_view k v A) (instantiate_view k v B)
  | typ_intersection A B => typ_intersection (instantiate_view k v A) (instantiate_view k v B)
  | _ => A
  end.

Local Fixpoint instantiate_exp_view (k : nat) (v : typ) (e : exp) : exp :=
  match e with
  | exp_abs e => exp_abs (instantiate_exp_view k v e)
  | exp_app e e' => exp_app (instantiate_exp_view k v e) (instantiate_exp_view k v e')
  | exp_tabs b e => exp_tabs b (instantiate_exp_view (S k) v e)
  | exp_tapp e A => exp_tapp (instantiate_exp_view k v e) (instantiate_view k v A)
  | exp_anno e A => exp_anno (instantiate_exp_view k v e) (instantiate_view k v A)
  | _ => e
  end.

Local Lemma position_append_one : forall bs x b,
  binding_position x (bs ++ b :: nil) =
    match binding_position x bs with
    | Some n => Some n
    | None => if eq_var x b then Some (length bs) else None
    end.
Proof.
  induction bs; intros x b; simpl; auto. destruct (eq_var x a); auto.
  rewrite IHbs. destruct (binding_position x bs), (eq_var x b); reflexivity.
Qed.

Local Lemma instantiate_view_typ : forall A bs b v,
  instantiate_view (length bs) v (view_typ (bs ++ b :: nil) A) =
  map_type_names (replace_name b v) (view_typ bs A).
Proof.
  induction A; intros bs b v; cbn [view_typ instantiate_view map_type_names];
    try reflexivity; try solve [f_equal; eauto].
  - destruct (Nat.eqb (2 * n) (S (2 * length bs))) eqn:E; auto.
    apply Nat.eqb_eq in E. lia.
  - rewrite position_append_one. destruct (binding_position X bs) as [i|] eqn:E.
    + cbn [instantiate_view map_type_names].
      destruct (Nat.eqb (S (2 * i)) (S (2 * length bs))) eqn:Ei; auto.
      apply Nat.eqb_eq in Ei. apply position_length in E. lia.
    + cbn [map_type_names]. unfold replace_name.
      repeat match goal with |- context [@eq_dec ?T ?I ?a ?b] => destruct (@eq_dec T I a b) end;
        try contradiction; cbn [instantiate_view]; try reflexivity.
      now rewrite Nat.eqb_refl.
  - f_equal. apply (IHA (binder :: bs) b v).
Qed.

Local Lemma instantiate_view_exp : forall e bs b v k,
  instantiate_exp_view (length bs) v (view_exp (bs ++ b :: nil) e) =
  map_exp_names (replace_name b v) (fun i _ => exp_var_b i) k (view_exp bs e).
Proof.
  induction e; intros bs b v k; cbn [view_exp instantiate_exp_view map_exp_names];
    try reflexivity; try solve [f_equal; auto using instantiate_view_typ].
  f_equal. apply (IHe (binder :: bs) b v k).
Qed.

Local Lemma view_open_type : forall A b T, no_exterior T ->
  view_typ nil (open_typ_wrt_typ b A T) = instantiate_view 0 (view_typ nil T) (view_typ (b :: nil) A).
Proof.
  intros. unfold open_typ_wrt_typ. rewrite view_subst_typ by auto.
  symmetry. apply (instantiate_view_typ A nil b).
Qed.

Local Lemma view_open_exp_type : forall e b T, no_exterior T ->
  view_exp nil (open_exp_wrt_typ b e T) = instantiate_exp_view 0 (view_typ nil T) (view_exp (b :: nil) e).
Proof.
  intros. unfold open_exp_wrt_typ. rewrite view_subst_exp by auto.
  symmetry. apply (instantiate_view_exp e nil b _ 0).
Qed.

Local Definition bump_slot (target : atom + nat) : atom + nat :=
  match target with inl x => inl x | inr n => inr (S n) end.

Local Fixpoint strong_view (target : atom + nat) (A : typ) : Prop :=
  match A with
  | typ_var_f x => target = inl x
  | typ_exterior n => exists i, target = inr i /\ n = S (2 * i)
  | typ_arrow A B => strong_view target A \/ strong_view target B
  | typ_all _ A => strong_view (bump_slot target) A
  | typ_union A B | typ_intersection A B => strong_view target A /\ strong_view target B
  | _ => False
  end.

Local Fixpoint view_free (A : typ) : atoms :=
  match A with
  | typ_var_f x => singleton x
  | typ_arrow A B | typ_union A B | typ_intersection A B => union (view_free A) (view_free B)
  | typ_all _ A => view_free A
  | _ => empty
  end.

Local Lemma view_free_names : forall A bs, names_below (view_free (view_typ bs A)) (names_typ A).
Proof.
  induction A; intros bs a Ha; cbn [view_typ] in *; simpl in *;
    try solve [fsetdec].
  - destruct (binding_position X bs); simpl in *; fsetdec.
  - destruct (AtomSetImpl.union_1 Ha); [pose proof (IHA1 bs _ H) | pose proof (IHA2 bs _ H)]; fsetdec.
  - pose proof (IHA (binder :: bs) _ Ha). fsetdec.
  - destruct (AtomSetImpl.union_1 Ha); [pose proof (IHA1 bs _ H) | pose proof (IHA2 bs _ H)]; fsetdec.
  - destruct (AtomSetImpl.union_1 Ha); [pose proof (IHA1 bs _ H) | pose proof (IHA2 bs _ H)]; fsetdec.
Qed.

Local Lemma strong_after_instantiate : forall A x k,
  x `notin` view_free A ->
  (strong_view (inl x) (instantiate_view k (typ_var_f x) A) <-> strong_view (inr k) A).
Proof.
  induction A; intros x k Hfresh; cbn [strong_view view_free instantiate_view] in *; try tauto.
  - destruct (Nat.eqb n (S (2 * k))) eqn:E; simpl.
    + apply Nat.eqb_eq in E. firstorder congruence.
    + apply Nat.eqb_neq in E. split; intros (i & Hi & Hn); inversion Hi; subst; lia.
  - split; [inversion 1; subst; fsetdec|discriminate].
  - rewrite IHA1, IHA2; try tauto; fsetdec.
  - apply IHA. exact Hfresh.
  - rewrite IHA1, IHA2; try tauto; fsetdec.
  - rewrite IHA1, IHA2; try tauto; fsetdec.
Qed.

Local Lemma strong_existing_slot : forall A k i V,
  i < k ->
  (forall j, ~ strong_view (inr j) V) ->
  (strong_view (inr i) (instantiate_view k V A) <-> strong_view (inr i) A).
Proof.
  induction A; intros k i V Hlt HV; cbn [strong_view instantiate_view] in *; try tauto.
  - destruct (Nat.eqb n (S (2 * k))) eqn:E; simpl; [|tauto].
    apply Nat.eqb_eq in E. split.
    + intros H. exfalso. exact (HV _ H).
    + intros (j & Hj & Hn). inversion Hj; subst. lia.
  - rewrite IHA1, IHA2; tauto.
  - apply IHA; auto with arith.
  - rewrite IHA1, IHA2; tauto.
  - rewrite IHA1, IHA2; tauto.
Qed.

Local Fixpoint scoped_type (P : atom -> Prop) (k : nat) (A : typ) : Prop :=
  match A with
  | typ_exterior n => exists i, i < k /\ n = S (2 * i)
  | typ_var_f x => P x
  | typ_arrow A B | typ_union A B | typ_intersection A B =>
      scoped_type P k A /\ scoped_type P k B
  | typ_all _ A => strong_view (inr 0) A /\ scoped_type P (S k) A
  | _ => True
  end.

Local Lemma scoped_type_mono : forall A P Q k j,
  (forall x, P x -> Q x) -> k <= j -> scoped_type P k A -> scoped_type Q j A.
Proof.
  induction A; intros P Q k j Himp Hle HA; simpl in *; auto.
  - destruct HA as (i & Hlt & Heq). exists i. split; [lia | exact Heq].
  - firstorder.
  - destruct HA as [Hs HA]. split; auto. eapply IHA; eauto with arith.
  - firstorder.
  - firstorder.
Qed.

Local Lemma scoped_type_instance : forall A k V P,
  scoped_type P (S k) A -> scoped_type P 0 V ->
  (forall j, ~ strong_view (inr j) V) -> scoped_type P k (instantiate_view k V A).
Proof.
  induction A; intros k V P HA HV Hs; cbn [scoped_type instantiate_view] in *; auto.
  - destruct HA as (i & Hlt & ->). destruct (Nat.eqb (S (2 * i)) (S (2 * k))) eqn:E.
    + eapply scoped_type_mono; [ | | exact HV]; auto with arith.
    + apply Nat.eqb_neq in E. exists i. lia.
  - firstorder.
  - destruct HA as [Hstr HA]. split; auto.
    apply (strong_existing_slot A (S k) 0 V); auto with arith.
  - firstorder.
  - firstorder.
Qed.

Local Lemma scoped_strength_index : forall A k P i,
  scoped_type P k A -> strong_view (inr i) A -> i < k.
Proof.
  induction A; intros k P i HA Hs; simpl in *; try tauto; try discriminate.
  - destruct HA as (j & Hlt & Hj), Hs as (m & He & Hm). inversion He; subst. lia.
  - firstorder.
  - pose proof (IHA (S k) P (S i) (proj2 HA) Hs). lia.
  - firstorder.
  - firstorder.
Qed.

Local Fixpoint map_conts (t : typ -> typ) (v : exp -> exp) (cs : conts) : conts :=
  match cs with
  | conts_infabs cd => conts_infabs (map_contd t v cd)
  | conts_inftapp A cs => conts_inftapp (t A) (map_conts t v cs)
  | conts_inftappunion A B cs => conts_inftappunion (t A) (t B) (map_conts t v cs)
  | conts_unioninftapp A cs => conts_unioninftapp (t A) (map_conts t v cs)
  | conts_sub A => conts_sub (t A)
  end
with map_contd (t : typ -> typ) (v : exp -> exp) (cd : contd) : contd :=
  match cd with
  | contd_infabsunion A cd => contd_infabsunion (t A) (map_contd t v cd)
  | contd_infapp e cs => contd_infapp (v e) (map_conts t v cs)
  | contd_unioninfabs A B cd => contd_unioninfabs (t A) (t B) (map_contd t v cd)
  end.

Local Definition map_work (t : typ -> typ) (v : exp -> exp) (w : work) : work :=
  match w with
  | work_infer e cs => work_infer (v e) (map_conts t v cs)
  | work_check e A => work_check (v e) (t A)
  | work_infabs A cd => work_infabs (t A) (map_contd t v cd)
  | work_infabsunion A B C cd => work_infabsunion (t A) (t B) (t C) (map_contd t v cd)
  | work_infapp A B e cs => work_infapp (t A) (t B) (v e) (map_conts t v cs)
  | work_inftapp A B cs => work_inftapp (t A) (t B) (map_conts t v cs)
  | work_sub A B => work_sub (t A) (t B)
  | work_inftappunion A B C cs => work_inftappunion (t A) (t B) (t C) (map_conts t v cs)
  | work_unioninftapp A B cs => work_unioninftapp (t A) (t B) (map_conts t v cs)
  | work_unioninfabs A B C D cd => work_unioninfabs (t A) (t B) (t C) (t D) (map_contd t v cd)
  | work_applys cs A => work_applys (map_conts t v cs) (t A)
  | work_applyd cd A B => work_applyd (map_contd t v cd) (t A) (t B)
  end.

Local Definition map_binding (t : typ -> typ) (b : abind) : abind :=
  match b with abind_var_typ A => abind_var_typ (t A) | _ => b end.

Local Fixpoint map_list (t : typ -> typ) (v : exp -> exp) (Γ : aworklist) : aworklist :=
  match Γ with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_work Γ w => aworklist_cons_work (map_list t v Γ) (map_work t v w)
  | aworklist_cons_var Γ x b => aworklist_cons_var (map_list t v Γ) x (map_binding t b)
  end.

Local Definition view_list := map_list (view_typ nil) (view_exp nil).

Local Lemma view_closed_type_walk : forall A L,
  names_below (names_typ A) L ->
  view_typ nil (walk_typ L (fun x => x) nil 0 keep_type keep_term A) = view_typ nil A.
Proof.
  intros. apply view_walk_typ; try reflexivity; try apply NoDup_nil; try assumption; intros ? [].
Qed.

Local Lemma view_closed_exp_walk : forall e L,
  names_below (names_exp e) L ->
  view_exp nil (walk_exp L (fun x => x) nil 0 keep_type keep_term e) = view_exp nil e.
Proof.
  intros. apply view_walk_exp; try reflexivity; try apply NoDup_nil; try assumption; intros ? [].
Qed.

Scheme conts_ind' := Induction for conts Sort Prop
  with contd_ind' := Induction for contd Sort Prop.
Combined Scheme cont_ind from conts_ind', contd_ind'.

Local Ltac solve_cont_names H :=
  let a := fresh "a" in let Ha := fresh "Ha" in
  unfold names_below in *; intros a Ha; apply H; simpl; fsetdec.

Local Lemma view_cont_walk :
  (forall cs L, names_below (names_conts cs) L ->
    map_conts (view_typ nil) (view_exp nil)
      (walk_conts L (fun x => x) nil 0 keep_type keep_term cs) = map_conts (view_typ nil) (view_exp nil) cs) /\
  (forall cd L, names_below (names_contd cd) L ->
    map_contd (view_typ nil) (view_exp nil)
      (walk_contd L (fun x => x) nil 0 keep_type keep_term cd) = map_contd (view_typ nil) (view_exp nil) cd).
Proof.
  apply cont_ind; intros until L; intro Hnames; simpl; f_equal;
    first [apply view_closed_type_walk | apply view_closed_exp_walk | match goal with IH : forall _, _ -> _ = _ |- _ => apply IH end];
    try solve_cont_names Hnames.
Qed.

Local Lemma view_work_walk : forall w L, names_below (names_work w) L ->
  map_work (view_typ nil) (view_exp nil)
    (walk_work L (fun x => x) nil 0 keep_type keep_term w) = map_work (view_typ nil) (view_exp nil) w.
Proof.
  destruct w; intros L Hnames; simpl; f_equal;
    first [apply view_closed_type_walk | apply view_closed_exp_walk | apply (proj1 view_cont_walk) | apply (proj2 view_cont_walk)];
    solve_cont_names Hnames.
Qed.

Local Lemma view_list_walk : forall Γ L, names_below (names_aworklist Γ) L ->
  view_list (walk_aworklist L (fun x => x) nil 0 keep_type keep_term Γ) = view_list Γ.
Proof.
  induction Γ as [|Γ IH x b|Γ IH w]; intros L Hnames; unfold view_list; simpl; try reflexivity.
  - f_equal; [apply IH |].
    + solve_cont_names Hnames.
    + destruct b; simpl; try reflexivity. f_equal. apply view_closed_type_walk. solve_cont_names Hnames.
  - f_equal; [apply IH | apply view_work_walk]; solve_cont_names Hnames.
Qed.

Local Lemma alpha_view_list : forall Γ Δ, alpha_aworklist Γ Δ -> view_list Γ = view_list Δ.
Proof.
  intros Γ Δ H. unfold alpha_aworklist in H.
  set (L := union (names_aworklist Γ) (names_aworklist Δ)) in *.
  rewrite <- (view_list_walk Γ L), <- (view_list_walk Δ L);
    [now rewrite H | unfold L, names_below; fsetdec | unfold L, names_below; fsetdec].
Qed.

Local Fixpoint type_size (A : typ) : nat :=
  match A with
  | typ_arrow A B | typ_union A B | typ_intersection A B => S (type_size A + type_size B)
  | typ_all _ A => S (type_size A)
  | _ => 1
  end.

Local Lemma walk_atom_size : forall A L r s k x y g,
  type_size (walk_typ L r s k (fun z _ => if eq_var z x then typ_var_f y else typ_var_f z) g A) = type_size A.
Proof.
  induction A; intros; simpl; auto; try solve [f_equal; auto];
    try solve [rewrite IHA1, IHA2; reflexivity].
  destruct (eq_var (r X) x); reflexivity.
Qed.

Local Lemma open_atom_size : forall A x y,
  type_size (open_typ_wrt_typ x A (typ_var_f y)) = type_size A.
Proof. intros. apply walk_atom_size. Qed.

Local Lemma clean_lc : forall A, no_exterior A -> lc_typ A.
Proof.
  intros A. induction A as [A IH] using (well_founded_induction (well_founded_ltof typ type_size)).
  destruct A; simpl in *; intros H; try contradiction; try solve [constructor].
  all: constructor; intros; apply IH;
    try solve [unfold ltof; rewrite open_atom_size; simpl; lia];
    try solve [unfold ltof; simpl; lia]; try tauto.
  apply subst_var_clean. exact H.
Qed.

Local Lemma strong_free_instance : forall A k x y,
  x <> y ->
  (strong_view (inl x) (instantiate_view k (typ_var_f y) A) <-> strong_view (inl x) A).
Proof.
  induction A; intros k x y Hneq; cbn [strong_view instantiate_view]; try tauto.
  - destruct (Nat.eqb n (S (2 * k))); simpl; [|tauto].
    split; [congruence|intros (? & H & ?); discriminate].
  - rewrite IHA1, IHA2; tauto.
  - apply IHA. auto.
  - rewrite IHA1, IHA2; tauto.
  - rewrite IHA1, IHA2; tauto.
Qed.

Local Lemma s_in_view : forall X A, s_in X A -> strong_view (inl X) (view_typ nil A).
Proof.
  intros X A H. induction H; simpl in *; auto.
  pick fresh Y for (L `union` singleton X).
  specialize (H0 Y ltac:(fsetdec)). rewrite view_open_type in H0 by exact I.
  assert (Hneq : X <> Y) by (intro Heq; subst; fsetdec).
  apply (strong_free_instance (view_typ (bn_A :: nil) A) 0 X Y Hneq). exact H0.
Qed.

Local Lemma view_s_in : forall A X,
  no_exterior A -> strong_view (inl X) (view_typ nil A) -> s_in X A.
Proof.
  intros A. induction A as [A IH] using (well_founded_induction (well_founded_ltof typ type_size)).
  destruct A; intros x HA Hs; simpl in *; try contradiction.
  - inversion Hs; subst. constructor.
  - destruct Hs.
    + apply s_in__arrow1; [apply clean_lc; tauto|]. apply IH; try tauto. unfold ltof. simpl. lia.
    + apply s_in__arrow2; [apply clean_lc; tauto|]. apply IH; try tauto. unfold ltof. simpl. lia.
  - apply s_in__all with (L := singleton x). intros Y HY.
    apply IH.
    + unfold ltof. rewrite open_atom_size. simpl. lia.
    + apply subst_var_clean. exact HA.
    + rewrite view_open_type by exact I. apply strong_free_instance; auto.
  - constructor; apply IH; try tauto; unfold ltof; simpl; lia.
  - constructor; apply IH; try tauto; unfold ltof; simpl; lia.
Qed.

Local Lemma view_strong_binder : forall A b,
  (exists L : atoms, forall X, X `notin` L -> s_in X (open_typ_wrt_typ b A (typ_var_f X))) ->
  strong_view (inr 0) (view_typ (b :: nil) A).
Proof.
  intros A b (L & H). pick fresh X for (L `union` names_typ A).
  specialize (H X ltac:(fsetdec)). apply s_in_view in H. rewrite view_open_type in H by exact I.
  apply (strong_after_instantiate _ X 0); auto.
  intro Hin. apply (view_free_names A (b :: nil)) in Hin. fsetdec.
Qed.

Local Lemma view_binder_s_in : forall A b,
  no_exterior A -> strong_view (inr 0) (view_typ (b :: nil) A) ->
  forall X, X `notin` names_typ A -> s_in X (open_typ_wrt_typ b A (typ_var_f X)).
Proof.
  intros A b HA Hs X HX. apply view_s_in; [now apply subst_var_clean |].
  rewrite view_open_type by exact I. apply strong_after_instantiate; auto.
  intro Hin. apply (view_free_names A (b :: nil)) in Hin. contradiction.
Qed.

Local Lemma scoped_from_variable_instance : forall A k x P,
  x `notin` view_free A ->
  scoped_type (fun z => z = x \/ P z) k (instantiate_view k (typ_var_f x) A) ->
  scoped_type P (S k) A.
Proof.
  induction A; intros k x P Hfresh HA; cbn [view_free scoped_type instantiate_view] in *; auto.
  - destruct (Nat.eqb n (S (2 * k))) eqn:E.
    + apply Nat.eqb_eq in E. exists k. lia.
    + destruct HA as (i & Hi & Heq). exists i. auto with arith.
  - destruct HA; auto. subst. fsetdec.
  - split; [apply (IHA1 k x P) | apply (IHA2 k x P)]; try tauto; fsetdec.
  - destruct HA as [Hstrong HA]. split.
    + apply (strong_existing_slot A (S k) 0 (typ_var_f x)); simpl; try discriminate; auto with arith.
    + eauto.
  - split; [apply (IHA1 k x P) | apply (IHA2 k x P)]; try tauto; fsetdec.
  - split; [apply (IHA1 k x P) | apply (IHA2 k x P)]; try tauto; fsetdec.
Qed.

Local Definition type_binding (E : denv) (x : atom) : Prop :=
  binds x dbind_tvar_empty E \/ binds x dbind_stvar_empty E.

Local Definition valid_type (E : denv) := scoped_type (type_binding E) 0.

Local Fixpoint valid_tenv (E : denv) : Prop :=
  match E with
  | nil => True
  | (x, dbind_tvar_empty) :: E => x `notin` dom E /\ valid_tenv E
  | (x, dbind_typ A) :: E => x `notin` dom E /\ valid_type E A /\ valid_tenv E
  | (_, dbind_stvar_empty) :: _ => False
  end.

Local Fixpoint valid_env (E : denv) : Prop :=
  match E with
  | (x, dbind_stvar_empty) :: E => x `notin` dom E /\ valid_env E
  | _ => valid_tenv E
  end.

Local Fixpoint weak_view (E : denv) (A : typ) : Prop :=
  match A with
  | typ_unit | typ_top | typ_arrow _ _ => True
  | typ_var_f x => binds x dbind_tvar_empty E
  | typ_union A B => weak_view E A \/ weak_view E B
  | typ_intersection A B => weak_view E A /\ weak_view E B
  | _ => False
  end.

Local Definition term_open_view (e : exp) (x : atom) :=
  map_exp_names typ_var_f (open_term_at x) 0 e.

Inductive sub_view : denv -> typ -> typ -> Prop :=
| subv_top : forall E A, valid_env E -> valid_type E A -> sub_view E A typ_top
| subv_bot : forall E B, valid_env E -> valid_type E B -> sub_view E typ_bot B
| subv_unit : forall E, valid_env E -> sub_view E typ_unit typ_unit
| subv_var : forall E X, valid_env E -> valid_type E (typ_var_f X) -> sub_view E (typ_var_f X) (typ_var_f X)
| subv_arrow : forall E A B C D, sub_view E C A -> sub_view E B D -> sub_view E (typ_arrow A B) (typ_arrow C D)
| subv_all : forall E L A B,
    strong_view (inr 0) A -> strong_view (inr 0) B ->
    (forall X, X `notin` L -> sub_view (X ~ dbind_stvar_empty ++ E)
      (instantiate_view 0 (typ_var_f X) A) (instantiate_view 0 (typ_var_f X) B)) ->
    sub_view E (typ_all binder_label A) (typ_all binder_label B)
| subv_all_left : forall E A B T,
    weak_view E B -> strong_view (inr 0) A -> d_mono_typ E T ->
    sub_view E (instantiate_view 0 T A) B -> sub_view E (typ_all binder_label A) B
| subv_inter : forall E A B C, sub_view E A B -> sub_view E A C -> sub_view E A (typ_intersection B C)
| subv_inter_left : forall E A B C, sub_view E A C -> valid_type E B -> sub_view E (typ_intersection A B) C
| subv_inter_right : forall E A B C, sub_view E B C -> valid_type E A -> sub_view E (typ_intersection A B) C
| subv_union_left : forall E A B C, sub_view E A B -> valid_type E C -> sub_view E A (typ_union B C)
| subv_union_right : forall E A B C, sub_view E A C -> valid_type E B -> sub_view E A (typ_union B C)
| subv_union : forall E A B C, sub_view E A C -> sub_view E B C -> sub_view E (typ_union A B) C.

Inductive tapp_view (E : denv) : typ -> typ -> typ -> Prop :=
| tappv_bot : forall B, valid_tenv E -> valid_type E B -> tapp_view E typ_bot B typ_bot
| tappv_all : forall A B,
    valid_tenv E -> valid_type E (typ_all binder_label A) -> valid_type E B ->
    tapp_view E (typ_all binder_label A) B (instantiate_view 0 B A)
| tappv_inter_left : forall A B C D, valid_type E B -> tapp_view E A C D -> tapp_view E (typ_intersection A B) C D
| tappv_inter_right : forall A B C D, valid_type E A -> tapp_view E B C D -> tapp_view E (typ_intersection A B) C D
| tappv_union : forall A B C D F, tapp_view E A C D -> tapp_view E B C F -> tapp_view E (typ_union A B) C (typ_union D F).

Inductive abs_view (E : denv) : typ -> typ -> typ -> Prop :=
| absv_bot : valid_tenv E -> abs_view E typ_bot typ_top typ_bot
| absv_arrow : forall A B, valid_tenv E -> valid_type E A -> valid_type E B -> abs_view E (typ_arrow A B) A B
| absv_all : forall A B C T, d_mono_typ E T -> valid_type E (typ_all binder_label A) ->
    abs_view E (instantiate_view 0 T A) B C -> abs_view E (typ_all binder_label A) B C
| absv_inter_left : forall A B C D, valid_type E B -> abs_view E A C D -> abs_view E (typ_intersection A B) C D
| absv_inter_right : forall A B C D, valid_type E A -> abs_view E B C D -> abs_view E (typ_intersection A B) C D
| absv_union : forall A B C D F G, abs_view E A C D -> abs_view E B F G ->
    abs_view E (typ_union A B) (typ_intersection C F) (typ_union D G).

Inductive typing_view : denv -> exp -> typing_mode -> typ -> Prop :=
| tv_var : forall E x A,
    valid_tenv E -> binds x (dbind_typ A) E -> typing_view E (exp_var_f x) typingmode__inf A
| tv_anno : forall E e A,
    valid_type E A -> typing_view E e typingmode__chk A -> typing_view E (exp_anno e A) typingmode__inf A
| tv_unit : forall E, valid_tenv E -> typing_view E exp_unit typingmode__inf typ_unit
| tv_app : forall E e1 e2 A B C,
    typing_view E e1 typingmode__inf A -> abs_view E A B C -> typing_view E e2 typingmode__chk B ->
    typing_view E (exp_app e1 e2) typingmode__inf C
| tv_abs_mono : forall E L e A B,
    d_mono_typ E (typ_arrow A B) ->
    (forall x, x `notin` L -> typing_view (x ~ dbind_typ A ++ E) (term_open_view e x) typingmode__chk B) ->
    typing_view E (exp_abs e) typingmode__inf (typ_arrow A B)
| tv_tabs : forall E L e A,
    strong_view (inr 0) A ->
    (forall X, X `notin` L -> typing_view (X ~ dbind_tvar_empty ++ E)
       (instantiate_exp_view 0 (typ_var_f X) e) typingmode__chk (instantiate_view 0 (typ_var_f X) A)) ->
    typing_view E (exp_tabs binder_label (exp_anno e A)) typingmode__inf (typ_all binder_label A)
| tv_tapp : forall E e A B C,
    valid_type E B -> typing_view E e typingmode__inf A -> tapp_view E A B C ->
    typing_view E (exp_tapp e B) typingmode__inf C
| tv_abs_top : forall E L e,
    (forall x, x `notin` L -> typing_view (x ~ dbind_typ typ_bot ++ E) (term_open_view e x) typingmode__chk typ_top) ->
    typing_view E (exp_abs e) typingmode__chk typ_top
| tv_abs : forall E L e A B,
    valid_type E A ->
    (forall x, x `notin` L -> typing_view (x ~ dbind_typ A ++ E) (term_open_view e x) typingmode__chk B) ->
    typing_view E (exp_abs e) typingmode__chk (typ_arrow A B)
| tv_sub : forall E e A B,
    typing_view E e typingmode__inf B -> sub_view E B A -> typing_view E e typingmode__chk A
| tv_inter : forall E e A B,
    typing_view E e typingmode__chk A -> typing_view E e typingmode__chk B ->
    typing_view E e typingmode__chk (typ_intersection A B)
| tv_union_left : forall E e A B,
    typing_view E e typingmode__chk A -> valid_type E B -> typing_view E e typingmode__chk (typ_union A B)
| tv_union_right : forall E e A B,
    typing_view E e typingmode__chk B -> valid_type E A -> typing_view E e typingmode__chk (typ_union A B).

Local Fixpoint view_env (E : denv) : denv :=
  match E with
  | nil => nil
  | (x, dbind_typ A) :: E => (x, dbind_typ (view_typ nil A)) :: view_env E
  | p :: E => p :: view_env E
  end.

Local Definition view_dbind (b : dbind) : dbind :=
  match b with dbind_typ A => dbind_typ (view_typ nil A) | _ => b end.

Local Lemma view_env_map : forall E, view_env E = map view_dbind E.
Proof. induction E as [|[x []] E IH]; simpl; congruence. Qed.

Local Lemma view_env_dom : forall E, dom (view_env E) [=] dom E.
Proof.
  induction E as [|[x []] E IH]; simpl; fsetdec.
Qed.

Local Lemma view_env_binds : forall E x b,
  binds x b E -> binds x (view_dbind b) (view_env E).
Proof. intros. rewrite view_env_map. now apply binds_map. Qed.

Local Lemma types_in_view_env : forall E x,
  type_binding (view_env E) x <-> type_binding E x.
Proof.
  induction E as [|[y b] E IH]; intros x; unfold type_binding, binds in *; simpl; try tauto.
  specialize (IH x). destruct b; simpl; intuition congruence.
Qed.

Local Lemma scoped_implies_clean : forall A bs P k,
  scoped_type P k (view_typ bs A) -> no_exterior A.
Proof.
  induction A; intros bs P k H; cbn [view_typ scoped_type no_exterior] in *; eauto.
  - destruct H as (i & Hi & Heq). lia.
  - destruct H; eauto.
  - destruct H; eauto.
  - destruct H; eauto.
  - destruct H; eauto.
Qed.

Local Lemma dwf_to_scoped : forall E A,
  d_wf_typ E A -> scoped_type (type_binding E) 0 (view_typ nil A).
Proof.
  intros E A H. induction H; simpl; try solve [unfold type_binding; tauto].
  split.
  - eapply view_strong_binder; eauto.
  - pick fresh X for (L `union` names_typ A).
    specialize (H1 X ltac:(fsetdec)). rewrite view_open_type in H1 by exact I.
    apply (scoped_from_variable_instance _ 0 X).
    + intro Hin. apply (view_free_names A (bn_A :: nil)) in Hin. fsetdec.
    + eapply scoped_type_mono; [ | | exact H1]; auto.
      unfold type_binding, binds. simpl. intros z Hbind. intuition congruence.
Qed.

Local Lemma scoped_to_dwf : forall E A,
  scoped_type (type_binding E) 0 (view_typ nil A) -> d_wf_typ E A.
Proof.
  intros E A. revert E.
  induction A as [A IH] using (well_founded_induction (well_founded_ltof typ type_size)).
  destruct A; intros E H; cbn [view_typ scoped_type] in H; try solve [constructor].
  - destruct H as (i & Hi & Hn). lia.
  - destruct H; [apply d_wf_typ__tvar | apply d_wf_typ__stvar]; auto.
  - constructor; apply IH; try tauto; unfold ltof; simpl; lia.
  - destruct H as [Hs Hscope]. apply d_wf_typ__all with (L := names_typ A).
    + apply view_binder_s_in; auto. eapply scoped_implies_clean; exact Hscope.
    + intros X HX. apply IH.
      * unfold ltof. rewrite open_atom_size. simpl. lia.
      * rewrite view_open_type by exact I.
        apply scoped_type_instance; [ | | simpl; congruence].
        -- eapply scoped_type_mono; [ | | exact Hscope]; auto.
           intros z Hz. unfold type_binding in *. simpl. intuition.
        -- simpl. left. simpl. auto.
  - constructor; apply IH; try tauto; unfold ltof; simpl; lia.
  - constructor; apply IH; try tauto; unfold ltof; simpl; lia.
Qed.

Local Lemma valid_typ_equiv : forall E A,
  valid_type (view_env E) (view_typ nil A) <-> d_wf_typ E A.
Proof.
  intros E A. unfold valid_type. split; intro H.
  - apply scoped_to_dwf. eapply scoped_type_mono; [ | | exact H]; auto.
    intros x. apply types_in_view_env.
  - apply dwf_to_scoped in H. eapply scoped_type_mono; [ | | exact H]; auto.
    intros x. apply types_in_view_env.
Qed.

Local Lemma valid_tenv_equiv : forall E, valid_tenv (view_env E) <-> d_wf_tenv E.
Proof.
  induction E as [|[x []] E IH]; simpl.
  - split; auto using d_wf_tenv__empty.
  - rewrite IH. pose proof (view_env_dom E). split.
    + intros [Hfresh Henv]. constructor; auto. fsetdec.
    + inversion 1; subst. split; auto. fsetdec.
  - split; [contradiction | inversion 1].
  - rewrite IH, valid_typ_equiv. pose proof (view_env_dom E). split.
    + intros (Hfresh & HA & Henv). constructor; auto. fsetdec.
    + inversion 1; subst. repeat split; auto. fsetdec.
Qed.

Local Fixpoint no_rigid_crossing (A : typ) (Δ : aworklist) : Prop :=
  match Δ with
  | aworklist_empty => True
  | aworklist_cons_work Δ _ => no_rigid_crossing A Δ
  | aworklist_cons_var Δ x (abind_tvar_empty | abind_stvar_empty) =>
      x `notin` ftvar_in_typ A /\ no_rigid_crossing A Δ
  | aworklist_cons_var Δ _ _ => no_rigid_crossing A Δ
  end.

Local Lemma worklist_split_exists : forall Δ Γ X A,
  X `notin` dom (awl_to_aenv Δ) -> no_rigid_crossing A Δ ->
  exists Γ1 Γ2, aworklist_subst (awl_app Δ (X ~ᵃ ⬒ ;ᵃ Γ)) X A Γ1 Γ2.
Proof.
  induction Δ as [|Δ IH Y b|Δ IH w]; intros Γ X A HX Hnc; simpl in *.
  - eexists. eexists. apply a_ws__stop.
  - assert (HY : Y <> X) by (simpl in HX; intro Heq; subst; fsetdec).
    assert (HΔ : X `notin` dom (awl_to_aenv Δ)) by (simpl in HX; fsetdec).
    destruct b; simpl in Hnc.
    + destruct Hnc as [Hnot Hnc]. destruct (IH Γ X A HΔ Hnc) as (Γ1 & Γ2 & Hws).
      eexists. eexists. eapply a_ws__tvar_stay; eauto.
    + destruct Hnc as [Hnot Hnc]. destruct (IH Γ X A HΔ Hnc) as (Γ1 & Γ2 & Hws).
      eexists. eexists. eapply a_ws__stvar_stay; eauto.
    + destruct (AtomSetImpl.mem Y (ftvar_in_typ A)) eqn:HYmem.
      * apply AtomSetImpl.mem_2 in HYmem.
        destruct (IH (Y ~ᵃ ⬒ ;ᵃ Γ) X A HΔ Hnc) as (Γ1 & Γ2 & Hws).
        eexists. eexists. eapply a_ws__etvar_move; eauto.
      * assert (Hout : Y `notin` ftvar_in_typ A) by (intro Hin; apply AtomSetImpl.mem_1 in Hin; congruence).
        destruct (IH Γ X A HΔ Hnc) as (Γ1 & Γ2 & Hws).
        eexists. eexists. eapply a_ws__etvar_stay; eauto.
    + destruct (IH Γ X A HΔ Hnc) as (Γ1 & Γ2 & Hws).
      eexists. eexists. eapply a_ws__var_stay; eauto.
  - destruct (IH Γ X A HX Hnc) as (Γ1 & Γ2 & Hws).
    eexists. eexists. eapply a_ws__work_stay; eauto.
Qed.

Local Lemma awl_env_app : forall Δ Γ, awl_to_aenv (awl_app Δ Γ) = awl_to_aenv Δ ++ awl_to_aenv Γ.
Proof. induction Δ; intro Γ; simpl; try reflexivity; now rewrite IHΔ. Qed.

Local Lemma split_at_existential : forall Γ X,
  uniq (awl_to_aenv Γ) -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  exists Γ1 Γ2, Γ = awl_app Γ2 (X ~ᵃ ⬒ ;ᵃ Γ1) /\ X `notin` dom (awl_to_aenv Γ2).
Proof.
  induction Γ as [|Γ IH Y b|Γ IH w]; intros X Hu Hb; simpl in *.
  - inversion Hb.
  - inversion Hu; subst. apply binds_cons_1 in Hb as [[-> ->]|Hb].
    + exists Γ, aworklist_empty. simpl. split; [reflexivity | fsetdec].
    + assert (X `in` dom (awl_to_aenv Γ)) by eauto using binds_In.
      assert (X <> Y) by (intro Heq; subst; contradiction).
      destruct (IH X ltac:(assumption) Hb) as (Γ1 & Γ2 & -> & Hnot).
      exists Γ1, (Y ~ᵃ b ; Γ2). simpl. split; [reflexivity | fsetdec].
  - destruct (IH X Hu Hb) as (Γ1 & Γ2 & -> & Hnot).
    exists Γ1, (w ⫤ᵃ Γ2). simpl. auto.
Qed.

Local Fixpoint single_view (E : denv) (cs : conts) (A : typ) : Prop :=
  match cs with
  | conts_infabs cd => exists B C, abs_view E A B C /\ double_view E cd B C
  | conts_inftapp B cs => exists C, tapp_view E A B C /\ single_view E cs C
  | conts_inftappunion B T cs => exists C, tapp_view E B T C /\ single_view E cs (typ_union A C)
  | conts_unioninftapp B cs => single_view E cs (typ_union B A)
  | conts_sub B => sub_view E A B
  end
with double_view (E : denv) (cd : contd) (A B : typ) : Prop :=
  match cd with
  | contd_infabsunion T cd =>
      exists C D, abs_view E T C D /\ double_view E cd (typ_intersection A C) (typ_union B D)
  | contd_infapp e cs => typing_view E e typingmode__chk A /\ single_view E cs B
  | contd_unioninfabs C D cd => double_view E cd (typ_intersection C A) (typ_union D B)
  end.

Local Definition work_view (E : denv) (w : work) : Prop :=
  match w with
  | work_infer e cs => exists A, typing_view E e typingmode__inf A /\ single_view E cs A
  | work_check e A => typing_view E e typingmode__chk A
  | work_infabs A cd => exists B C, abs_view E A B C /\ double_view E cd B C
  | work_infabsunion A B T cd =>
      exists C D, abs_view E T C D /\ double_view E cd (typ_intersection A C) (typ_union B D)
  | work_infapp A B e cs => typing_view E e typingmode__chk A /\ single_view E cs B
  | work_inftapp A B cs => exists C, tapp_view E A B C /\ single_view E cs C
  | work_sub A B => sub_view E A B
  | work_inftappunion A B T cs => exists C, tapp_view E B T C /\ single_view E cs (typ_union A C)
  | work_unioninftapp A B cs => single_view E cs (typ_union A B)
  | work_unioninfabs A B C D cd => double_view E cd (typ_intersection A C) (typ_union B D)
  | work_applys cs A => single_view E cs A
  | work_applyd cd A B => double_view E cd A B
  end.

Local Lemma check_via_inference : forall E e A,
  work_view E (work_infer e (conts_sub A)) -> work_view E (work_check e A).
Proof. intros E e A [B [Hinf Hsub]]. simpl in *. eauto using tv_sub. Qed.

Local Lemma valid_env_forward : forall E, d_wf_env E -> valid_env (view_env E).
Proof.
  intros E H. induction H.
  - apply valid_tenv_equiv in H. destruct (view_env Ψ) as [|[x []] E]; simpl in *; tauto.
  - simpl. split; auto. intro Hin. apply H0. apply (view_env_dom Ψ); exact Hin.
Qed.

Local Lemma mono_view_identity : forall E A, d_mono_typ E A -> view_typ nil A = A.
Proof. intros E A H. induction H; simpl; congruence. Qed.

Local Lemma mono_clean : forall E A, d_mono_typ E A -> no_exterior A.
Proof. intros E A H. induction H; simpl; auto. Qed.

Local Lemma mono_env_forward : forall E A, d_mono_typ E A -> d_mono_typ (view_env E) A.
Proof.
  intros E A H. induction H; eauto using d_mono_typ__unit, d_mono_typ__arrow.
  apply d_mono_typ__tvar. eapply view_env_binds in H. exact H.
Qed.

Local Lemma weak_view_forward : forall E A, d_wneq_all E A -> weak_view (view_env E) (view_typ nil A).
Proof. intros E A H. induction H; simpl; auto. eapply view_env_binds in H. exact H. Qed.

Local Hint Constructors sub_view abs_view tapp_view typing_view : canonical_typing.
Local Hint Resolve valid_env_forward mono_env_forward weak_view_forward : canonical_typing.
Local Lemma valid_type_forward : forall E A, d_wf_typ E A -> valid_type (view_env E) (view_typ nil A).
Proof. intros. now apply valid_typ_equiv. Qed.
Local Lemma valid_tenv_forward : forall E, d_wf_tenv E -> valid_tenv (view_env E).
Proof. intros. now apply valid_tenv_equiv. Qed.
Local Hint Resolve valid_type_forward valid_tenv_forward : canonical_typing.

Local Lemma sub_to_view : forall E A B, d_sub E A B -> sub_view (view_env E) (view_typ nil A) (view_typ nil B).
Proof.
  intros E A B H. induction H; cbn [view_typ binding_position] in *; eauto 6 with canonical_typing.
  - apply subv_var; [now apply valid_env_forward | exact (valid_type_forward _ _ H0)].
  - apply subv_all with (L := L); try solve [eapply view_strong_binder; eauto].
    intros X HX. match goal with IH : forall X, _ -> sub_view _ _ _ |- _ =>
      specialize (IH X HX); rewrite !view_open_type in IH by exact I; exact IH end.
  - eapply subv_all_left with (T := T); eauto with canonical_typing.
    + eapply view_strong_binder. eauto.
    + match goal with IH : sub_view _ _ _ |- _ =>
        rewrite view_open_type, (mono_view_identity _ _ H1) in IH by eauto using mono_clean;
        exact IH end.
  - apply alpha_view_typ in H, H0. congruence.
Qed.

Local Lemma abs_to_view : forall E A B C,
  d_infabs E A B C -> abs_view (view_env E) (view_typ nil A) (view_typ nil B) (view_typ nil C).
Proof.
  intros E A B C H. induction H; cbn [view_typ] in *; eauto 6 with canonical_typing.
  - eapply absv_all with (T := T); eauto with canonical_typing.
    + exact (valid_type_forward _ _ H0).
    + rewrite view_open_type, (mono_view_identity _ _ H) in IHd_infabs by eauto using mono_clean.
      exact IHd_infabs.
  - apply alpha_view_typ in H, H0, H1. congruence.
Qed.

Local Lemma tapp_to_view : forall E A B C,
  d_inftapp E A B C -> tapp_view (view_env E) (view_typ nil A) (view_typ nil B) (view_typ nil C).
Proof.
  intros E A B C H. induction H; cbn [view_typ] in *; eauto 6 with canonical_typing.
  - rewrite view_open_type by eauto using dwf_clean.
    apply tappv_all; eauto with canonical_typing. apply (valid_type_forward _ _ H0).
  - apply alpha_view_typ in H, H0, H1. congruence.
Qed.

Local Lemma typing_to_view : forall E e m A,
  d_chk_inf E e m A -> typing_view (view_env E) (view_exp nil e) m (view_typ nil A).
Proof.
  intros E e m A H. induction H; cbn [view_exp view_typ] in *;
    eauto 6 using sub_to_view, abs_to_view, tapp_to_view with canonical_typing.
  - apply tv_var; eauto with canonical_typing. apply (view_env_binds _ _ _ H0).
  - apply tv_abs_mono with (L := L).
    + pose proof (mono_view_identity _ _ H) as Heq. eapply mono_env_forward in H.
      change (d_mono_typ (view_env Ψ) (view_typ nil (typ_arrow A B))). now rewrite Heq.
    + intros x Hx. specialize (H1 x Hx). rewrite view_open_term in H1. exact H1.
  - apply tv_tabs with (L := L).
    + eapply view_strong_binder. eauto.
    + intros X HX. specialize (H1 X HX).
      rewrite view_open_exp_type, view_open_type in H1 by exact I. exact H1.
  - apply tv_abs_top with (L := L). intros x Hx. specialize (H0 x Hx).
    rewrite view_open_term in H0. exact H0.
  - apply tv_abs with (L := L); eauto with canonical_typing.
    intros x Hx. specialize (H1 x Hx). rewrite view_open_term in H1. exact H1.
  - apply alpha_view_typ in H0. apply alpha_view_exp in H. congruence.
Qed.

Local Lemma mono_sub_view_equal : forall E A B,
  sub_view E A B -> d_mono_typ E A -> d_mono_typ E B -> A = B.
Proof.
  intros E A B H. induction H; intros HA HB; try reflexivity;
    try solve [inversion HA | inversion HB].
  inversion HA; inversion HB; subst. f_equal; eauto. symmetry; auto.
Qed.

Local Lemma map_type_names_compose : forall A f g,
  map_type_names f (map_type_names g A) = map_type_names (fun x => map_type_names f (g x)) A.
Proof. induction A; intros; simpl; f_equal; eauto. Qed.

Local Lemma map_exp_names_compose : forall e f g k,
  map_exp_names f (fun i _ => exp_var_b i) k (map_exp_names g (fun i _ => exp_var_b i) k e) =
    map_exp_names (fun x => map_type_names f (g x)) (fun i _ => exp_var_b i) k e.
Proof.
  induction e; intros; simpl; try rewrite map_type_names_compose; f_equal; eauto.
Qed.

Local Definition assign_type (f : atom -> typ) (X : atom) (T : typ) : atom -> typ :=
  fun z => if eq_var z X then T else f z.

Local Definition ground_type (f : atom -> typ) (A : typ) := map_type_names f (view_typ nil A).
Local Definition ground_exp (f : atom -> typ) (e : exp) :=
  map_exp_names f (fun i _ => exp_var_b i) 0 (view_exp nil e).

Local Lemma ground_subst_typ : forall A f X T,
  no_exterior T ->
  ground_type f (subst_typ_in_typ T X A) = ground_type (assign_type f X (ground_type f T)) A.
Proof.
  intros. unfold ground_type. rewrite view_subst_typ, map_type_names_compose by auto.
  assert (Hcomp : forall x,
    map_type_names f (replace_name X (view_typ nil T) x) =
      assign_type f X (map_type_names f (view_typ nil T)) x).
  { intro x. unfold replace_name, assign_type. destruct (eq_var x X); reflexivity. }
  generalize (view_typ nil A) as V. induction V; simpl; congruence.
Qed.

Local Lemma ground_subst_exp : forall e f X T,
  no_exterior T ->
  ground_exp f (subst_typ_in_exp T X e) = ground_exp (assign_type f X (ground_type f T)) e.
Proof.
  intros. unfold ground_exp. rewrite view_subst_exp, map_exp_names_compose by auto.
  assert (Hmap : forall A,
    map_type_names (fun x => map_type_names f (replace_name X (view_typ nil T) x)) A =
    map_type_names (assign_type f X (ground_type f T)) A).
  { induction A; simpl; try congruence.
    unfold replace_name, assign_type, ground_type. destruct (eq_var (X0 : atom) X); reflexivity. }
  generalize (view_exp nil e) as v; intros v.
  assert (Hexp : forall k,
    map_exp_names (fun x => map_type_names f (replace_name X (view_typ nil T) x)) (fun i _ => exp_var_b i) k v =
    map_exp_names (assign_type f X (ground_type f T)) (fun i _ => exp_var_b i) k v).
  { induction v; intros k; simpl; f_equal; eauto. }
  apply Hexp.
Qed.

Local Lemma ground_subst_cont :
  (forall cs f X T, no_exterior T ->
    map_conts (ground_type f) (ground_exp f) (subst_typ_in_conts T X cs) =
    map_conts (ground_type (assign_type f X (ground_type f T))) (ground_exp (assign_type f X (ground_type f T))) cs) /\
  (forall cd f X T, no_exterior T ->
    map_contd (ground_type f) (ground_exp f) (subst_typ_in_contd T X cd) =
    map_contd (ground_type (assign_type f X (ground_type f T))) (ground_exp (assign_type f X (ground_type f T))) cd).
Proof.
  apply cont_ind; intros; cbn [subst_typ_in_conts subst_typ_in_contd map_conts map_contd];
    f_equal; auto using ground_subst_typ, ground_subst_exp.
Qed.

Local Lemma ground_subst_work : forall w f X T,
  no_exterior T ->
  map_work (ground_type f) (ground_exp f) (subst_typ_in_work T X w) =
  map_work (ground_type (assign_type f X (ground_type f T))) (ground_exp (assign_type f X (ground_type f T))) w.
Proof.
  destruct ground_subst_cont as [Hs Hd].
  destruct w; intros; cbn [subst_typ_in_work map_work]; f_equal;
    auto using ground_subst_typ, ground_subst_exp.
Qed.

(* Term variable scopes are supplied by the lookup rule. Here we track the
   types occurring in terms and the annotations on type abstractions. *)
Local Fixpoint scoped_annotations (P : atom -> Prop) (k : nat) (e : exp) : Prop :=
  match e with
  | exp_abs e => scoped_annotations P k e
  | exp_app e1 e2 => scoped_annotations P k e1 /\ scoped_annotations P k e2
  | exp_tabs _ (exp_anno e A) =>
      strong_view (inr 0) A /\ scoped_annotations P (S k) e /\ scoped_type P (S k) A
  | exp_tabs _ _ => False
  | exp_tapp e A | exp_anno e A => scoped_annotations P k e /\ scoped_type P k A
  | _ => True
  end.

Local Lemma map_type_names_id : forall A, map_type_names typ_var_f A = A.
Proof. induction A; simpl; congruence. Qed.

Local Lemma annotations_open_term : forall e P k i x,
  scoped_annotations P k (map_exp_names typ_var_f (open_term_at x) i e) <-> scoped_annotations P k e.
Proof.
  induction e; intros P k i u; cbn [map_exp_names scoped_annotations]; try tauto.
  - unfold open_term_at. destruct (n ?= i); reflexivity.
  - apply IHe.
  - rewrite IHe1, IHe2. tauto.
  - destruct e; simpl in *; try tauto.
    + unfold open_term_at. destruct (n ?= i); reflexivity.
    + rewrite map_type_names_id. specialize (IHe P (S k) i u).
      rewrite map_type_names_id in IHe. tauto.
  - rewrite map_type_names_id, IHe. tauto.
  - rewrite map_type_names_id, IHe. tauto.
Qed.

Local Lemma annotations_extend : forall e P Q k j,
  (forall x, P x -> Q x) -> k <= j -> scoped_annotations P k e -> scoped_annotations Q j e.
Proof.
  induction e; intros P Q k j HPQ Hle He; simpl in *; try tauto.
  - eauto.
  - firstorder.
  - destruct e; simpl in *; try tauto. destruct He as (Hs & He & HA).
    split; auto. split.
    + apply (IHe P Q (S k) (S j)); auto with arith.
    + apply (scoped_type_mono A P Q (S k) (S j)); auto with arith.

  - split; [apply (IHe P Q k j) | apply (scoped_type_mono A P Q k j)]; eauto; tauto.
  - split; [apply (IHe P Q k j) | apply (scoped_type_mono A P Q k j)]; eauto; tauto.
Qed.

Local Fixpoint expression_type_names (e : exp) : atoms :=
  match e with
  | exp_abs e | exp_tabs _ e => expression_type_names e
  | exp_app e1 e2 => union (expression_type_names e1) (expression_type_names e2)
  | exp_tapp e A | exp_anno e A => union (expression_type_names e) (view_free A)
  | _ => empty
  end.

Local Lemma annotations_names : forall e bs, names_below (expression_type_names (view_exp bs e)) (names_exp e).
Proof.
  induction e; intros bs; cbn [view_exp expression_type_names]; try solve [unfold names_below; simpl; fsetdec].
  - apply IHe.
  - unfold names_below. intros a Ha. apply AtomSetFacts.union_iff in Ha as [Ha|Ha];
      [apply (IHe1 bs) in Ha | apply (IHe2 bs) in Ha]; simpl; fsetdec.
  - specialize (IHe (binder :: bs)). unfold names_below in *. simpl. intros a Ha. specialize (IHe _ Ha). fsetdec.
  - unfold names_below. intros a Ha. apply AtomSetFacts.union_iff in Ha as [Ha|Ha];
      [apply (IHe bs) in Ha | apply (view_free_names A bs) in Ha]; simpl; fsetdec.
  - unfold names_below. intros a Ha. apply AtomSetFacts.union_iff in Ha as [Ha|Ha];
      [apply (IHe bs) in Ha | apply (view_free_names A bs) in Ha]; simpl; fsetdec.
Qed.

Local Lemma annotations_instance : forall e k V P,
  scoped_annotations P (S k) e -> scoped_type P 0 V ->
  (forall j, ~ strong_view (inr j) V) -> scoped_annotations P k (instantiate_exp_view k V e).
Proof.
  induction e; intros k V P He HV Hs; cbn [scoped_annotations instantiate_exp_view] in *; auto.
  - firstorder.
  - destruct e; simpl in *; try tauto. destruct He as (Hstr & He & HA).
    split.
    + apply (strong_existing_slot A (S k) 0 V); auto with arith.
    + specialize (IHe (S k) V P). simpl in IHe. specialize (IHe (conj He HA) HV Hs). exact IHe.
  - split; [eapply IHe | eapply scoped_type_instance]; eauto; tauto.
  - split; [eapply IHe | eapply scoped_type_instance]; eauto; tauto.
Qed.

Local Lemma annotations_from_variable_instance : forall e k x P,
  x `notin` expression_type_names e ->
  scoped_annotations (fun z => z = x \/ P z) k (instantiate_exp_view k (typ_var_f x) e) ->
  scoped_annotations P (S k) e.
Proof.
  induction e; intros k u P Hfresh He; cbn [expression_type_names scoped_annotations instantiate_exp_view] in *; auto.
  - exact (IHe k u P Hfresh He).
  - split; [apply (IHe1 k u P) | apply (IHe2 k u P)]; try tauto; fsetdec.
  - destruct e; simpl in *; try tauto. destruct He as (Hstr & He & HA).
    split.
    + apply (strong_existing_slot A (S k) 0 (typ_var_f u)); simpl; try discriminate; auto with arith.
    + apply (IHe (S k) u P); simpl; auto.
  - split; [apply (IHe k u P) | apply (scoped_from_variable_instance A k u P)]; try tauto; fsetdec.
  - split; [apply (IHe k u P) | apply (scoped_from_variable_instance A k u P)]; try tauto; fsetdec.
Qed.

Local Definition algorithmic_type_names (E : aenv) (x : atom) : Prop :=
  binds x abind_tvar_empty E \/ binds x abind_stvar_empty E \/ binds x abind_etvar_empty E.

Local Lemma algorithmic_type_scope : forall E A,
  a_wf_typ E A -> scoped_type (algorithmic_type_names E) 0 (view_typ nil A).
Proof.
  intros E A H. induction H; simpl; try solve [unfold algorithmic_type_names; tauto].
  split.
  - eapply view_strong_binder; eauto.
  - pick fresh X for (L `union` names_typ A).
    specialize (H1 X ltac:(fsetdec)). rewrite view_open_type in H1 by exact I.
    apply (scoped_from_variable_instance _ 0 X).
    + intro Hin. apply (view_free_names A (bn_A :: nil)) in Hin. fsetdec.
    + eapply scoped_type_mono; [ | | exact H1]; auto.
      unfold algorithmic_type_names, binds. simpl. intros z Hbind. intuition congruence.
Qed.

Local Lemma algorithmic_annotation_scope : forall E e,
  a_wf_exp E e -> scoped_annotations (algorithmic_type_names E) 0 (view_exp nil e).
Proof.
  intros E e H. induction H; simpl; auto using algorithmic_type_scope.
  - pick fresh x for L. specialize (H1 x ltac:(fsetdec)). rewrite view_open_term in H1.
    apply annotations_open_term in H1. eapply annotations_extend; [ | | exact H1]; auto.
    unfold algorithmic_type_names, binds. simpl. intros z Hbind. intuition congruence.
  - split.
    + eapply view_strong_binder; eauto.
    + pick fresh X for (L `union` names_exp e `union` names_typ A).
      specialize (H1 X ltac:(fsetdec)). simpl in H1.
      rewrite view_open_exp_type, view_open_type in H1 by exact I.
      destruct H1 as [He HA]. split.
      * apply (annotations_from_variable_instance _ 0 X).
        -- intro Hin. apply (annotations_names e (bn_A :: nil)) in Hin. fsetdec.
        -- eapply annotations_extend; [ | | exact He]; auto.
           unfold algorithmic_type_names, binds. simpl. intros z Hbind. intuition congruence.
      * apply (scoped_from_variable_instance _ 0 X).
        -- intro Hin. apply (view_free_names A (bn_A :: nil)) in Hin. fsetdec.
        -- eapply scoped_type_mono; [ | | exact HA]; auto.
           unfold algorithmic_type_names, binds. simpl. intros z Hbind. intuition congruence.
Qed.

Local Fixpoint chosen_environment (f : atom -> typ) (Γ : aworklist) : denv :=
  match Γ with
  | aworklist_empty => nil
  | aworklist_cons_work Γ _ => chosen_environment f Γ
  | aworklist_cons_var Γ x abind_tvar_empty => (x, dbind_tvar_empty) :: chosen_environment f Γ
  | aworklist_cons_var Γ x abind_stvar_empty => (x, dbind_stvar_empty) :: chosen_environment f Γ
  | aworklist_cons_var Γ _ abind_etvar_empty => chosen_environment f Γ
  | aworklist_cons_var Γ x (abind_var_typ A) => (x, dbind_typ (ground_type f A)) :: chosen_environment f Γ
  end.

Local Fixpoint chosen_solution (f : atom -> typ) (Γ : aworklist) : Prop :=
  match Γ with
  | aworklist_empty => True
  | aworklist_cons_var Γ x abind_tvar_empty | aworklist_cons_var Γ x abind_stvar_empty =>
      f x = typ_var_f x /\ chosen_solution f Γ
  | aworklist_cons_var Γ x abind_etvar_empty =>
      d_mono_typ (chosen_environment f Γ) (f x) /\ chosen_solution f Γ
  | aworklist_cons_var Γ _ (abind_var_typ _) => chosen_solution f Γ
  | aworklist_cons_work Γ w =>
      work_view (chosen_environment f Γ) (map_work (ground_type f) (ground_exp f) w) /\ chosen_solution f Γ
  end.


Local Lemma mono_weakening_view : forall A E F,
  d_mono_typ E A ->
  (forall x, binds x dbind_tvar_empty E -> binds x dbind_tvar_empty F) ->
  d_mono_typ F A.
Proof. intros A E F H. induction H; eauto using d_mono_typ__unit, d_mono_typ__tvar, d_mono_typ__arrow. Qed.

Local Lemma mono_type_valid : forall E A, d_mono_typ E A -> valid_type E A.
Proof.
  unfold valid_type. intros E A H. induction H; simpl; auto. unfold type_binding. auto.
Qed.

Local Lemma chosen_atomic_solution : forall Γ f x,
  chosen_solution f Γ ->
  (binds x abind_tvar_empty (awl_to_aenv Γ) ->
    f x = typ_var_f x /\ binds x dbind_tvar_empty (chosen_environment f Γ)) /\
  (binds x abind_stvar_empty (awl_to_aenv Γ) ->
    f x = typ_var_f x /\ binds x dbind_stvar_empty (chosen_environment f Γ)) /\
  (binds x abind_etvar_empty (awl_to_aenv Γ) -> d_mono_typ (chosen_environment f Γ) (f x)).
Proof.
  induction Γ as [|Γ IH z b|Γ IH w]; intros f x Hsol; cbn [awl_to_aenv] in *.
  - split; [|split]; intros H; inversion H.
  - assert (Htail : chosen_solution f Γ) by (destruct b; simpl in *; tauto).
    destruct (IH f x Htail) as (Ht & Hs & He).
    assert (Hweak : forall y d, binds y d (chosen_environment f Γ) ->
      binds y d (chosen_environment f (z ~ᵃ b ; Γ))) by
      (destruct b; simpl; auto using binds_cons_3).
    split; [|split]; intro Hbind;
      apply binds_cons_1 in Hbind as [[Hkey Htag]|Hbind].
    + subst. simpl in *. split; try tauto. unfold binds; simpl; auto.
    + destruct (Ht Hbind). auto.
    + subst. simpl in *. split; try tauto. unfold binds; simpl; auto.
    + destruct (Hs Hbind). auto.
    + subst. simpl in *. tauto.
    + eapply mono_weakening_view; [apply He; exact Hbind|exact (fun y => Hweak y dbind_tvar_empty)].
  - apply IH. simpl in Hsol. tauto.
Qed.

Local Lemma chosen_name_scope : forall Γ f x,
  chosen_solution f Γ -> algorithmic_type_names (awl_to_aenv Γ) x ->
  valid_type (chosen_environment f Γ) (f x).
Proof.
  intros Γ f x Hsol Hbind.
  destruct (chosen_atomic_solution Γ f x Hsol) as (Ht & Hs & He).
  destruct Hbind as [H|[H|H]].
  - destruct (Ht H) as [-> Hbind]. unfold valid_type, type_binding; simpl; auto.
  - destruct (Hs H) as [-> Hbind]. unfold valid_type, type_binding; simpl; auto.
  - apply mono_type_valid. auto.
Qed.

Local Lemma strong_view_map : forall A f i,
  strong_view (inr i) A -> strong_view (inr i) (map_type_names f A).
Proof. induction A; intros; simpl in *; try tauto; try discriminate; firstorder. Qed.

Local Lemma scope_after_assignment : forall A P Q f k,
  (forall x, P x -> scoped_type Q 0 (f x)) ->
  scoped_type P k A -> scoped_type Q k (map_type_names f A).
Proof.
  induction A; intros P Q f k Hf HA; simpl in *; auto.
  - eapply scoped_type_mono; [ | | apply Hf; exact HA]; auto with arith.
  - firstorder.
  - destruct HA as [Hs HA]. split; auto using strong_view_map. apply (IHA P Q f (S k)); auto.
  - firstorder.
  - firstorder.
Qed.

Local Lemma chosen_type_scope : forall Γ f A,
  chosen_solution f Γ -> scoped_type (algorithmic_type_names (awl_to_aenv Γ)) 0 (view_typ nil A) ->
  valid_type (chosen_environment f Γ) (ground_type f A).
Proof.
  intros Γ f A Hsol Hscope. unfold ground_type, valid_type.
  eapply scope_after_assignment; [ | exact Hscope]. intros x. exact (chosen_name_scope Γ f x Hsol).
Qed.

Local Lemma mono_grade_assignment : forall Γ f A,
  a_mono_typ (awl_to_aenv Γ) A -> chosen_solution f Γ ->
  d_mono_typ (chosen_environment f Γ) (ground_type f A).
Proof.
  intros Γ f A HA Hsol. remember (awl_to_aenv Γ) as E eqn:HE.
  induction HA; simpl; subst; intros; auto using d_mono_typ__unit, d_mono_typ__arrow.
  - destruct (chosen_atomic_solution Γ f X Hsol) as (Ht & _ & _).
    destruct (Ht H) as [Hx Hbind]. unfold ground_type. change (d_mono_typ (chosen_environment f Γ) (f X)).
    rewrite Hx. auto using d_mono_typ__tvar.
  - destruct (chosen_atomic_solution Γ f X Hsol) as (_ & _ & He).
    apply He. exact H.
  - apply d_mono_typ__arrow; auto.
Qed.

Local Lemma mono_support_in_assignment : forall A Σ f E y,
  a_mono_typ Σ A -> d_mono_typ E (ground_type f A) -> y `in` ftvar_in_typ A -> d_mono_typ E (f y).
Proof.
  intros A Σ f E y HA. induction HA; simpl; intros HM Hy; try solve [fsetdec].
  - assert (y = X) by fsetdec. now subst.
  - assert (y = X) by fsetdec. now subst.
  - inversion HM; subst. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; eauto.
Qed.

Local Lemma chosen_solution_suffix : forall Δ Γ f,
  chosen_solution f (awl_app Δ Γ) -> chosen_solution f Γ.
Proof.
  induction Δ as [|Δ IH x b|Δ IH w]; intros Γ f H; simpl in *; auto.
  destruct b; simpl in H; apply (IH Γ f); tauto.
  apply (IH Γ f). tauto.
Qed.

Local Lemma chosen_domain : forall Γ f x,
  x `in` dom (chosen_environment f Γ) -> x `in` dom (awl_to_aenv Γ).
Proof.
  induction Γ as [|Γ IH y b|Γ IH w]; intros f x H; simpl in *; eauto; try solve [fsetdec].
  destruct b; simpl in *;
    try (apply AtomSetFacts.add_iff in H as [->|H]; [fsetdec|]);
    specialize (IH f x H); fsetdec.
Qed.

Local Lemma no_rigid_crossing_lookup : forall A S,
  (forall y, binds y abind_tvar_empty (awl_to_aenv S) \/
             binds y abind_stvar_empty (awl_to_aenv S) -> y `notin` ftvar_in_typ A) ->
  no_rigid_crossing A S.
Proof.
  intros A S. induction S as [|S IH y b|S IH w]; simpl; intros Hall; auto.
  assert (Htail : no_rigid_crossing A S) by
    (apply IH; intros z [Hz|Hz]; apply Hall; auto using binds_cons_3).
  destruct b; simpl; auto; split; auto; apply Hall; unfold binds; simpl; auto.
Qed.

Local Lemma rigid_crossing_impossible : forall P S f X A,
  let Γ := awl_app S (X ~ᵃ ⬒ ;ᵃ P) in
  uniq (awl_to_aenv Γ) ->
  a_mono_typ (awl_to_aenv Γ) A -> chosen_solution f Γ -> f X = ground_type f A ->
  no_rigid_crossing A S.
Proof.
  intros P S f X A Γ Huniq Hmono Hsol HX.
  pose proof (chosen_solution_suffix S (X ~ᵃ ⬒ ;ᵃ P) f Hsol) as [Htyped _].
  rewrite HX in Htyped.
  assert (Hsep : forall y, y `in` dom (awl_to_aenv S) -> y `notin` dom (awl_to_aenv P)).
  { unfold Γ in Huniq. rewrite awl_env_app in Huniq. simpl in Huniq.
    pose proof (uniq_app_3 _ _ _ Huniq) as Hdis. unfold disjoint in Hdis. simpl in Hdis. fsetdec. }
  assert (Hbound : forall y b,
    binds y b (awl_to_aenv S) -> binds y b (awl_to_aenv Γ)).
  { intros y b Hy. unfold Γ. rewrite awl_env_app. auto using binds_app_2. }
  apply no_rigid_crossing_lookup. intros y [H|H] Hy;
    pose proof (mono_support_in_assignment A _ f _ y Hmono Htyped Hy) as Hmy;
    destruct (chosen_atomic_solution Γ f y Hsol) as (Ht & Hs & _);
    [destruct (Ht (Hbound _ _ H)) as [Heq _] | destruct (Hs (Hbound _ _ H)) as [Heq _]];
    rewrite Heq in Hmy; inversion Hmy; subst;
    eapply (Hsep y); eauto using binds_In, chosen_domain.
Qed.

Local Lemma scope_inverse_instance : forall A P k V,
  (forall i, ~ strong_view (inr i) V) ->
  scoped_type P k (instantiate_view k V A) -> scoped_type P (S k) A.
Proof.
  induction A; intros P k V HV HA; cbn [instantiate_view scoped_type] in *; auto.
  - destruct (Nat.eqb n (S (2 * k))) eqn:E.
    + apply Nat.eqb_eq in E. exists k. lia.
    + destruct HA as (i & Hi & Heq). exists i. auto with arith.
  - firstorder.
  - destruct HA as [Hslots HA]. split; eauto.
    apply (strong_existing_slot A (S k) 0 V); auto with arith.
  - firstorder.
  - firstorder.
Qed.

Local Lemma sub_view_scope : forall E A B,
  sub_view E A B -> valid_type E A /\ valid_type E B.
Proof.
  intros E A B H. induction H; unfold valid_type in *; simpl in *; try tauto.
  - pick fresh X for (L `union` view_free A `union` view_free B).
    specialize (H2 X ltac:(fsetdec)). destruct H2 as [HA HB].
    repeat split; try assumption.
    all: apply (scoped_from_variable_instance _ 0 X).
    all: try solve [fsetdec].
    all: eapply scoped_type_mono; [ | | eassumption ]; auto;
      unfold type_binding, binds; simpl; intuition congruence.
  - destruct IHsub_view as [HA HB]. repeat split; auto.
    apply (scope_inverse_instance A _ 0 T); auto.
    intros i Hi. pose proof (scoped_strength_index _ _ _ _ (mono_type_valid E T H1) Hi). lia.
Qed.

Local Lemma abs_view_scope : forall E A B C, abs_view E A B C ->
  valid_type E A /\ valid_type E B /\ valid_type E C.
Proof. intros E A B C H. induction H; unfold valid_type in *; simpl in *; tauto. Qed.

Local Lemma tapp_view_scope : forall E A B C, tapp_view E A B C ->
  valid_type E A /\ valid_type E B /\ valid_type E C.
Proof.
  intros E A B C H. induction H; unfold valid_type in *; simpl in *; try tauto.
  repeat split; try tauto. apply scoped_type_instance; try tauto.
  intros i Hi. pose proof (scoped_strength_index _ _ _ _ H1 Hi). lia.
Qed.

Local Lemma view_env_binds_inverse : forall E x b,
  binds x b (view_env E) -> exists c, binds x c E /\ b = view_dbind c.
Proof.
  induction E as [|[y c] E IH]; intros x b H; [inversion H |].
  rewrite view_env_map in H. simpl in H. apply binds_cons_1 in H as [[-> ->]|H].
  - exists c. split; auto.
  - rewrite <- view_env_map in H. destruct (IH _ _ H) as (u & Hu & ->).
    exists u. auto using binds_cons_3.
Qed.

Local Lemma mono_env_backward : forall E A,
  d_mono_typ (view_env E) A -> d_mono_typ E A.
Proof.
  intros E A H. remember (view_env E) as G eqn:HG.
  induction H; subst; eauto using d_mono_typ__unit, d_mono_typ__arrow.
  apply view_env_binds_inverse in H. destruct H as ([| |B] & Hb & Heq); try discriminate.
  exact (d_mono_typ__tvar _ _ Hb).
Qed.

Local Lemma valid_env_backward : forall E, valid_env (view_env E) -> d_wf_env E.
Proof.
  induction E as [|[x []] E IH]; simpl; intros H;
    try solve [apply d_wf_env__empty; now apply valid_tenv_equiv].
  destruct H as [Hfresh H]. apply d_wf_env__stvar; auto.
  intro Hin. apply Hfresh. apply (view_env_dom E); assumption.
Qed.

Local Lemma weak_view_backward : forall A E,
  no_exterior A -> weak_view (view_env E) (view_typ nil A) -> d_wneq_all E A.
Proof.
  induction A; intros E Hclean Hweak; simpl in *; try contradiction;
    eauto using d_wneq_all__unit, d_wneq_all__top, clean_lc.
  - apply view_env_binds_inverse in Hweak. destruct Hweak as ([| |B] & Hb & Heq); try discriminate.
    exact (d_wneq_all__tvar _ _ Hb).
  - apply d_wneq_all__arrow; apply clean_lc; tauto.
  - destruct Hweak as [Hweak|Hweak].
    + apply d_wneq_all__union1; [apply clean_lc | apply IHA1]; tauto.
    + apply d_wneq_all__union2; [apply clean_lc | apply IHA2]; tauto.
  - apply d_wneq_all__intersection2; [apply IHA1 | apply IHA2]; tauto.
Qed.

Local Lemma type_open_clean : forall b A T,
  no_exterior T -> no_exterior A -> no_exterior (open_typ_wrt_typ b A T).
Proof.
  intros. unfold open_typ_wrt_typ, subst_typ_in_typ.
  apply walk_clean; auto. intros x s. destruct (eq_var x b); try exact I.
  rewrite at_site_clean; assumption.
Qed.

Local Ltac invert_type_view A HA :=
  destruct A; cbn [view_typ binding_position] in HA; try discriminate HA;
  inversion HA; subst; clear HA.

Local Lemma sub_from_view : forall F U V,
  sub_view F U V -> forall E A B,
  F = view_env E -> U = view_typ nil A -> V = view_typ nil B ->
  no_exterior A -> no_exterior B -> d_sub E A B.
Proof.
  intros F U V H. induction H; intros G S R HE HS HT HclS HclT; subst E.
  - invert_type_view R HT. apply d_sub__top; auto using valid_env_backward.
    now apply valid_typ_equiv.
  - invert_type_view S HS. apply d_sub__bot; auto using valid_env_backward.
    now apply valid_typ_equiv.
  - invert_type_view S HS. invert_type_view R HT. apply d_sub__unit. auto using valid_env_backward.
  - invert_type_view S HS. invert_type_view R HT. apply d_sub__tvar; auto using valid_env_backward.
    now apply valid_typ_equiv.
  - invert_type_view S HS. invert_type_view R HT. simpl in *. destruct HclS, HclT. apply d_sub__arrow; eauto.
  - invert_type_view S HS. invert_type_view R HT. simpl in HclS, HclT.
    eapply d_sub__all with (L := L `union` names_typ S `union` names_typ R).
    + intros X HX. apply view_binder_s_in; auto.
    + intros X HX. apply view_binder_s_in; auto.
    + intros X HX. eapply (H2 X ltac:(fsetdec)); [reflexivity | | | |];
        try solve [symmetry; apply view_open_type; exact I]; now apply subst_var_clean.
  - invert_type_view S HS. simpl in HclS.
    eapply d_sub__alll with (L := names_typ S) (T := T).
    + eauto using weak_view_backward.
    + eauto using view_binder_s_in.
    + eauto using mono_env_backward.
    + eapply IHsub_view; eauto using type_open_clean, mono_clean.
      symmetry. now rewrite view_open_type, (mono_view_identity _ _ H1) by eauto using mono_clean.
  - invert_type_view R HT. simpl in *. destruct HclT. apply d_sub__intersection1; eauto.
  - invert_type_view S HS. simpl in *. destruct HclS. apply d_sub__intersection2; eauto.
    now apply valid_typ_equiv.
  - invert_type_view S HS. simpl in *. destruct HclS. apply d_sub__intersection3; eauto.
    now apply valid_typ_equiv.
  - invert_type_view R HT. simpl in *. destruct HclT. apply d_sub__union1; eauto.
    now apply valid_typ_equiv.
  - invert_type_view R HT. simpl in *. destruct HclT. apply d_sub__union2; eauto.
    now apply valid_typ_equiv.
  - invert_type_view S HS. simpl in *. destruct HclS. apply d_sub__union3; eauto.
Qed.

Local Lemma sub_view_equiv : forall E A B,
  sub_view (view_env E) (view_typ nil A) (view_typ nil B) <-> d_sub E A B.
Proof.
  intros E A B; split; auto using sub_to_view. intro H.
  destruct (sub_view_scope _ _ _ H) as [HA HB].
  eapply sub_from_view; eauto using scoped_implies_clean.
Qed.

Local Definition scoped_a_type (E : aenv) (A : typ) :=
  scoped_type (algorithmic_type_names E) 0 (view_typ nil A).
Local Definition scoped_a_exp (E : aenv) (e : exp) :=
  scoped_annotations (algorithmic_type_names E) 0 (view_exp nil e).

Local Fixpoint scoped_single (E : aenv) (cs : conts) : Prop :=
  match cs with
  | conts_infabs cd => scoped_double E cd
  | conts_inftapp A cs | conts_unioninftapp A cs => scoped_a_type E A /\ scoped_single E cs
  | conts_inftappunion A B cs => scoped_a_type E A /\ scoped_a_type E B /\ scoped_single E cs
  | conts_sub A => scoped_a_type E A
  end
with scoped_double (E : aenv) (cd : contd) : Prop :=
  match cd with
  | contd_infabsunion A cd => scoped_a_type E A /\ scoped_double E cd
  | contd_infapp e cs => scoped_a_exp E e /\ scoped_single E cs
  | contd_unioninfabs A B cd => scoped_a_type E A /\ scoped_a_type E B /\ scoped_double E cd
  end.

Local Definition scope_work (E : aenv) (w : work) : Prop :=
  let T := scoped_a_type E in
  let V := scoped_a_exp E in
  let C := scoped_single E in
  let D := scoped_double E in
  match w with
  | work_infer e cs => V e /\ C cs
  | work_check e A => V e /\ T A
  | work_infabs A cd => T A /\ D cd
  | work_infabsunion A B F cd => T A /\ T B /\ T F /\ D cd
  | work_infapp A B e cs => T A /\ T B /\ V e /\ C cs
  | work_inftapp A B cs | work_unioninftapp A B cs => T A /\ T B /\ C cs
  | work_sub A B => T A /\ T B
  | work_inftappunion A B F cs => T A /\ T B /\ T F /\ C cs
  | work_unioninfabs A B F G cd => T A /\ T B /\ T F /\ T G /\ D cd
  | work_applys cs A => C cs /\ T A
  | work_applyd cd A B => D cd /\ T A /\ T B
  end.

Local Definition no_rigid_bindings (E : aenv) := forall x, ~ binds x abind_stvar_empty E.

Local Fixpoint scoped_worklist (Γ : aworklist) : Prop :=
  match Γ with
  | aworklist_empty => True
  | aworklist_cons_work Γ w =>
      (match w with work_sub _ _ => True | _ => no_rigid_bindings (awl_to_aenv Γ) end) /\
      scope_work (awl_to_aenv Γ) w /\ scoped_worklist Γ
  | aworklist_cons_var Γ x b =>
      x `notin` dom (awl_to_aenv Γ) /\
      (match b with
       | abind_var_typ A => scoped_a_type (awl_to_aenv Γ) A /\ no_rigid_bindings (awl_to_aenv Γ)
       | abind_tvar_empty => no_rigid_bindings (awl_to_aenv Γ)
       | _ => True
       end) /\ scoped_worklist Γ
  end.

Local Lemma scoped_worklist_uniq : forall Γ, scoped_worklist Γ -> uniq (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; intros H; try solve [constructor; tauto].
  all: tauto.
Qed.

Local Lemma chosen_valid_tenv : forall Γ f,
  scoped_worklist Γ -> chosen_solution f Γ -> no_rigid_bindings (awl_to_aenv Γ) ->
  valid_tenv (chosen_environment f Γ).
Proof.
  induction Γ as [|Γ IH x b|Γ IH w]; intros f Hscope Hsol Hnr; simpl in *; auto.
  destruct Hscope as (Hfresh & Hb & Hscope).
  assert (Hfresh' : x `notin` dom (chosen_environment f Γ)) by eauto using chosen_domain.
  assert (Hnr' : no_rigid_bindings (awl_to_aenv Γ)).
  { unfold no_rigid_bindings in *. intros y Hy. apply (Hnr y). auto using binds_cons_3. }
  destruct b; simpl in *.
  - split; auto. apply IH; tauto.
  - exfalso. apply (Hnr x). unfold binds. simpl. auto.
  - apply IH; tauto.
  - destruct Hb as [HA _]. repeat split; auto. apply chosen_type_scope; auto.
  - apply IH; tauto.
Qed.

Local Lemma chosen_valid_env : forall Γ f,
  scoped_worklist Γ -> chosen_solution f Γ -> valid_env (chosen_environment f Γ).
Proof.
  induction Γ as [|Γ IH x b|Γ IH w]; intros f Hscope Hsol; simpl in *; auto.
  destruct Hscope as (Hfresh & Hb & Hscope).
  assert (Hfresh' : x `notin` dom (chosen_environment f Γ)) by eauto using chosen_domain.
  destruct b; simpl in *.
  - split; auto. apply chosen_valid_tenv; tauto.
  - split; auto. apply IH; tauto.
  - apply IH; tauto.
  - destruct Hb as [HA Hnr]. split; auto. split.
    + eapply chosen_type_scope; eauto.
    + apply chosen_valid_tenv; auto.
  - apply IH; tauto.
Qed.

Local Lemma scoped_type_assignment_agreement : forall A P k f g,
  scoped_type P k A -> (forall x, P x -> f x = g x) -> map_type_names f A = map_type_names g A.
Proof.
  induction A; intros P k f g HA Ha; simpl in *; try reflexivity; auto.
  - f_equal; [apply (IHA1 P k) | apply (IHA2 P k)]; tauto.
  - f_equal. apply (IHA P (S k)); tauto.
  - f_equal; [apply (IHA1 P k) | apply (IHA2 P k)]; tauto.
  - f_equal; [apply (IHA1 P k) | apply (IHA2 P k)]; tauto.
Qed.

Local Lemma scoped_exp_assignment_agreement : forall e P k n f g,
  scoped_annotations P k e -> (forall x, P x -> f x = g x) ->
  map_exp_names f (fun i _ => exp_var_b i) n e = map_exp_names g (fun i _ => exp_var_b i) n e.
Proof.
  induction e; intros P k d f g He Hfg; simpl in *; try reflexivity.
  - f_equal. apply (IHe P k); auto.
  - f_equal; [apply (IHe1 P k) | apply (IHe2 P k)]; tauto.
  - destruct e; simpl in *; try contradiction. destruct He as (_ & He & HA).
    f_equal. apply (IHe P (S k)); tauto.
  - f_equal; [apply (IHe P k) | apply (scoped_type_assignment_agreement A P k)]; tauto.
  - f_equal; [apply (IHe P k) | apply (scoped_type_assignment_agreement A P k)]; tauto.
Qed.

Local Lemma algorithmic_names_in_domain : forall E x,
  algorithmic_type_names E x -> x `in` dom E.
Proof. intros E x [H|[H|H]]; eauto using binds_In. Qed.

Local Lemma ground_type_agreement : forall A Σ f g,
  scoped_a_type Σ A -> (forall x, x `in` dom Σ -> f x = g x) -> ground_type f A = ground_type g A.
Proof.
  intros A Σ f g HA Hagree. unfold ground_type. eapply scoped_type_assignment_agreement; [exact HA|].
  intros x H. auto using algorithmic_names_in_domain.
Qed.

Local Lemma ground_exp_agreement : forall e Σ f g,
  scoped_a_exp Σ e -> (forall x, x `in` dom Σ -> f x = g x) -> ground_exp f e = ground_exp g e.
Proof.
  intros e Σ f g He Hagree. unfold ground_exp. eapply scoped_exp_assignment_agreement; [exact He|].
  intros x H. auto using algorithmic_names_in_domain.
Qed.

Local Lemma ground_cont_agreement :
  (forall cs Σ f g, scoped_single Σ cs -> (forall x, x `in` dom Σ -> f x = g x) ->
     map_conts (ground_type f) (ground_exp f) cs = map_conts (ground_type g) (ground_exp g) cs) /\
  (forall cd Σ f g, scoped_double Σ cd -> (forall x, x `in` dom Σ -> f x = g x) ->
     map_contd (ground_type f) (ground_exp f) cd = map_contd (ground_type g) (ground_exp g) cd).
Proof.
  apply cont_ind; intros; simpl in *; f_equal; eauto using ground_type_agreement, ground_exp_agreement;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    eauto using ground_type_agreement, ground_exp_agreement.
Qed.

Local Lemma ground_work_agreement : forall w Σ f g,
  scope_work Σ w -> (forall x, x `in` dom Σ -> f x = g x) ->
  map_work (ground_type f) (ground_exp f) w = map_work (ground_type g) (ground_exp g) w.
Proof.
  destruct ground_cont_agreement as [Hs Hd]. destruct w; intros; simpl in *; f_equal;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    eauto using ground_type_agreement, ground_exp_agreement.
Qed.

Local Lemma chosen_assignment_agreement : forall Γ f g,
  scoped_worklist Γ -> (forall x, x `in` dom (awl_to_aenv Γ) -> f x = g x) ->
  chosen_environment f Γ = chosen_environment g Γ /\ (chosen_solution f Γ <-> chosen_solution g Γ).
Proof.
  induction Γ as [|Γ IH y b|Γ IH w]; intros f g Hscope Hfg; simpl in *; auto.
  - tauto.
  - destruct Hscope as (_ & Hb & HΓ).
    assert (Hy : f y = g y) by (apply Hfg; fsetdec).
    assert (Hfg' : forall x, x `in` dom (awl_to_aenv Γ) -> f x = g x) by (intros; apply Hfg; fsetdec).
    destruct (IH f g HΓ Hfg') as [Henv Hsol].
    destruct b; simpl in *; rewrite ?Hy, ?Henv; try tauto.
    destruct Hb as [HA _]. rewrite (ground_type_agreement _ _ f g HA Hfg'). tauto.
  - destruct Hscope as (_ & Hw & HΓ).
    destruct (IH f g HΓ Hfg) as [Henv Hsol]. rewrite Henv.
    rewrite (ground_work_agreement w _ f g Hw Hfg). tauto.
Qed.

Local Lemma chosen_environment_app : forall Δ Γ f,
  chosen_environment f (awl_app Δ Γ) = chosen_environment f Δ ++ chosen_environment f Γ.
Proof.
  induction Δ as [|Δ IH x b|Δ IH w]; intros Γ f; simpl; auto.
  destruct b; simpl; now rewrite IH.
Qed.

Local Lemma chosen_extra_existential : forall Δ Γ f Y,
  chosen_solution f (awl_app Δ (Y ~ᵃ ⬒ ;ᵃ Γ)) <->
  d_mono_typ (chosen_environment f Γ) (f Y) /\ chosen_solution f (awl_app Δ Γ).
Proof.
  induction Δ as [|Δ IH x b|Δ IH w]; intros Γ f Y; simpl; try tauto.
  - destruct b; simpl;
      rewrite ?chosen_environment_app, IH; simpl; tauto.
  - rewrite !chosen_environment_app, IH. simpl. tauto.
Qed.

Local Lemma split_keeps_support : forall Γ X A P S,
  aworklist_subst Γ X A P S -> X `notin` ftvar_in_typ A ->
  forall Y b, Y `in` ftvar_in_typ A ->
  (b = abind_tvar_empty \/ b = abind_etvar_empty) ->
  binds Y b (awl_to_aenv Γ) -> binds Y b (awl_to_aenv P).
Proof.
  intros Γ X A P S H. induction H; intros HX y b Hy Hb Hbind; simpl in *.
  - apply binds_cons_1 in Hbind as [[-> _]|Hbind]; [contradiction|assumption].
  - apply binds_cons_1 in Hbind as [[_ ->]|Hbind]; [destruct Hb; discriminate|eauto].
  - apply binds_cons_1 in Hbind as [[-> _]|Hbind]; [contradiction|eauto].
  - apply binds_cons_1 in Hbind as [[_ ->]|Hbind]; [destruct Hb; discriminate|eauto].
  - eauto.
  - apply binds_cons_1 in Hbind as [[-> _]|Hbind]; [contradiction|eauto].
  - eapply IHaworklist_subst; eauto. rewrite awl_env_app. simpl.
    apply binds_cons_1 in Hbind as [[-> ->]|Hbind].
    + apply binds_app_3. auto using binds_cons_3.
    + rewrite awl_env_app in Hbind. apply binds_app_1 in Hbind as [Hbind|Hbind]; auto using binds_app_2.
      apply binds_cons_1 in Hbind as [[-> ->]|Hbind]; apply binds_app_3;
        auto using binds_cons_3.
Qed.

Local Lemma mono_strengthen_to_support : forall M E F,
  a_mono_typ E M ->
  (forall Y b, Y `in` ftvar_in_typ M -> (b = abind_tvar_empty \/ b = abind_etvar_empty) ->
     binds Y b E -> binds Y b F) -> a_mono_typ F M.
Proof.
  intros M E F H. induction H; intros Hrel; simpl in *; auto using a_mono_typ__unit.
  - apply a_mono_typ__tvar. apply Hrel; auto.
  - apply a_mono_typ__etvar. apply Hrel; auto.
  - constructor; [apply IHa_mono_typ1 | apply IHa_mono_typ2];
      intros y b Hy Hb Hbind; apply Hrel; auto; try fsetdec.
Qed.

Local Lemma split_base_mono : forall Γ X A P S,
  aworklist_subst Γ X A P S -> X `notin` ftvar_in_typ A ->
  a_mono_typ (awl_to_aenv Γ) A -> a_mono_typ (awl_to_aenv P) A.
Proof.
  intros Γ X A P S Hsplit Hnot HA. eapply mono_strengthen_to_support; eauto using split_keeps_support.
Qed.

Local Lemma domain_keys : forall (C : Type) (E : list (atom * C)) x,
  x `in` dom E <-> In x (List.map fst E).
Proof.
  intros C E. induction E as [|[y b] E IH]; intros x; simpl.
  - split; [fsetdec|tauto].
  - rewrite AtomSetFacts.add_iff, IH. intuition congruence.
Qed.

Local Lemma uniq_keys : forall (C : Type) (E : list (atom * C)),
  uniq E <-> NoDup (List.map fst E).
Proof.
  intros C E. induction E as [|[x b] E IH]; simpl.
  - split; constructor.
  - split; inversion 1; subst; constructor; try apply IH; auto;
      rewrite <- domain_keys in *; auto.
Qed.

Local Lemma uniq_permutes : forall (C : Type) (E F : list (atom * C)),
  Permutation E F -> uniq E -> uniq F.
Proof.
  intros C E F HP Huniq. apply uniq_keys in Huniq. apply uniq_keys.
  eapply Permutation_NoDup; [apply Permutation_map; exact HP|exact Huniq].
Qed.

Local Lemma move_decl_permutation : forall P S X Y,
  Permutation (awl_to_aenv (Y ~ᵃ ⬒ ;ᵃ awl_app S (X ~ᵃ ⬒ ;ᵃ P)))
              (awl_to_aenv (awl_app S (X ~ᵃ ⬒ ;ᵃ Y ~ᵃ ⬒ ;ᵃ P))).
Proof.
  intros. simpl. rewrite !awl_env_app. simpl.
  eapply Permutation_trans; [apply Permutation_middle|].
  apply Permutation_app_head. apply perm_swap.
Qed.

Local Lemma split_permutation : forall Γ X A P S,
  aworklist_subst Γ X A P S ->
  Permutation (awl_to_aenv Γ) (awl_to_aenv (awl_app S (X ~ᵃ ⬒ ;ᵃ P))).
Proof.
  intros Γ X A P S H. induction H; simpl in *; eauto using Permutation_refl, perm_skip.
  eapply Permutation_trans; [apply move_decl_permutation|eassumption].
Qed.

Local Lemma substitution_solution_back : forall Γ X A P S,
  aworklist_subst Γ X A P S -> uniq (awl_to_aenv Γ) -> scoped_worklist P -> no_exterior A ->
  forall f,
  let g := assign_type f X (ground_type f A) in
  d_mono_typ (chosen_environment f P) (ground_type f A) ->
  chosen_solution f (awl_app (subst_typ_in_aworklist A X S) P) ->
  chosen_environment g Γ = chosen_environment f (awl_app (subst_typ_in_aworklist A X S) P) /\
  chosen_solution g Γ.
Proof.
  intros Γ X A P S Hsplit. induction Hsplit;
    intros Huniq Hscope Hclean f g Hmono Hsol; simpl in *.
  - assert (Hfresh : X `notin` dom (awl_to_aenv Γ)) by (inversion Huniq; auto).
    assert (Hfg : forall z, z `in` dom (awl_to_aenv Γ) -> g z = f z).
    { intros z Hz. unfold g, assign_type. destruct (eq_var z X); subst; tauto. }
    destruct (chosen_assignment_agreement Γ g f Hscope Hfg) as [Henv Hmodels].
    assert (HX : g X = ground_type f A) by (unfold g, assign_type; destruct (@eq_dec atom _ X X); congruence).
    rewrite Henv, HX, Hmodels. tauto.
  - destruct (IHHsplit ltac:(inversion Huniq; assumption) Hscope Hclean f Hmono Hsol) as [Henv Hmodels].
    fold g in Henv, Hmodels. rewrite ground_subst_typ by assumption. fold g. now rewrite Henv.
  - destruct Hsol as [HY Hsol].
    destruct (IHHsplit ltac:(inversion Huniq; assumption) Hscope Hclean f Hmono Hsol) as [Henv Hmodels].
    fold g in Henv, Hmodels.
    assert (Hsame : g Y = f Y) by (unfold g, assign_type; destruct (@eq_dec atom _ Y X); congruence).
    rewrite Henv, Hsame. tauto.
  - destruct Hsol as [HY Hsol].
    destruct (IHHsplit ltac:(inversion Huniq; assumption) Hscope Hclean f Hmono Hsol) as [Henv Hmodels].
    fold g in Henv, Hmodels.
    assert (Hsame : g Y = f Y) by (unfold g, assign_type; destruct (@eq_dec atom _ Y X); congruence).
    rewrite Henv, Hsame. tauto.
  - destruct Hsol as [Hw Hsol].
    destruct (IHHsplit Huniq Hscope Hclean f Hmono Hsol) as [Henv Hmodels].
    fold g in Henv, Hmodels. split; auto. rewrite Henv. rewrite ground_subst_work in Hw by assumption.
    tauto.
  - destruct Hsol as [HY Hsol].
    destruct (IHHsplit ltac:(inversion Huniq; assumption) Hscope Hclean f Hmono Hsol) as [Henv Hmodels].
    fold g in Henv, Hmodels.
    assert (Hsame : g Y = f Y) by (unfold g, assign_type; destruct (@eq_dec atom _ Y X); congruence).
    rewrite Henv, Hsame. tauto.
  - assert (Huniq' : uniq (awl_to_aenv (awl_app Γ2 (X ~ᵃ ⬒ ;ᵃ Y ~ᵃ ⬒ ;ᵃ Γ1)))) by
      (eapply uniq_permutes; [apply move_decl_permutation | exact Huniq]).
    destruct (IHHsplit Huniq' Hscope Hclean f Hmono Hsol) as [Henv Hmodels].
    fold g in Henv, Hmodels.
    rewrite chosen_environment_app in Henv |- *. simpl in Henv |- *.
    split; auto. rewrite chosen_extra_existential in Hmodels. destruct Hmodels as [HX Hmodels].
    rewrite chosen_extra_existential in Hmodels. destruct Hmodels as [HY Hmodels].
    split.
    + eapply mono_weakening_view; [exact HY|auto using binds_app_3].
    + apply chosen_extra_existential. simpl in HX. auto.
Qed.

Local Lemma abs_from_view : forall F U V W,
  abs_view F U V W -> forall E A,
  F = view_env E -> U = view_typ nil A ->
  exists B C, V = view_typ nil B /\ W = view_typ nil C /\ d_infabs E A B C.
Proof.
  intros F U V W H. induction H; intros Ψ0 S HE HS; subst F.
  - invert_type_view S HS. exists typ_top, typ_bot. repeat split. apply d_infabs__bot. now apply valid_tenv_equiv.
  - invert_type_view S HS. exists S1, S2. repeat split.
    apply d_infabs__arr; [now apply valid_tenv_equiv|now apply valid_typ_equiv|now apply valid_typ_equiv].
  - invert_type_view S HS.
    assert (Hmono : d_mono_typ Ψ0 T) by auto using mono_env_backward.
    destruct (IHabs_view Ψ0 (open_typ_wrt_typ binder S T) eq_refl) as (B0 & C0 & HB & HC & Hmatch).
    { symmetry. now rewrite view_open_type, (mono_view_identity _ _ Hmono) by eauto using mono_clean. }
    exists B0, C0. repeat split; auto.
    eapply d_infabs__all; eauto. now apply valid_typ_equiv.
  - invert_type_view S HS.
    destruct (IHabs_view Ψ0 S1 eq_refl eq_refl) as (B0 & C0 & HB & HC & Hmatch).
    exists B0, C0. repeat split; auto. apply d_infabs__intersection1; auto. now apply valid_typ_equiv.
  - invert_type_view S HS.
    destruct (IHabs_view Ψ0 S2 eq_refl eq_refl) as (B0 & C0 & HB & HC & Hmatch).
    exists B0, C0. repeat split; auto. apply d_infabs__intersection2; auto. now apply valid_typ_equiv.
  - invert_type_view S HS.
    destruct (IHabs_view1 Ψ0 S1 eq_refl eq_refl) as (B0 & C0 & HB & HC & Hmatch1).
    destruct (IHabs_view2 Ψ0 S2 eq_refl eq_refl) as (B1 & C1 & HB' & HC' & Hmatch2).
    subst. exists (typ_intersection B0 B1), (typ_union C0 C1). simpl. auto using d_infabs__union.
Qed.

Local Lemma tapp_from_view : forall F U V W,
  tapp_view F U V W -> forall E A B,
  F = view_env E -> U = view_typ nil A -> V = view_typ nil B ->
  exists C, W = view_typ nil C /\ d_inftapp E A B C.
Proof.
  intros F U V W H. induction H; intros G S T HE HS HT; subst F; try subst B; try subst C.
  - invert_type_view S HS. exists typ_bot. split; auto.
    apply d_inftapp__bot; [now apply valid_tenv_equiv | now apply valid_typ_equiv].
  - invert_type_view S HS. exists (open_typ_wrt_typ binder S T).
    assert (Hwf : d_wf_typ G T) by now apply valid_typ_equiv.
    split.
    + symmetry. apply view_open_type. now apply dwf_clean in Hwf.
    + apply d_inftapp__all; auto; [now apply valid_tenv_equiv|now apply valid_typ_equiv].
  - invert_type_view S HS.
    destruct (IHtapp_view G S1 T eq_refl eq_refl eq_refl) as (C0 & HC & Hmatch).
    exists C0. split; auto. apply d_inftapp__intersection1; auto. now apply valid_typ_equiv.
  - invert_type_view S HS.
    destruct (IHtapp_view G S2 T eq_refl eq_refl eq_refl) as (C0 & HC & Hmatch).
    exists C0. split; auto. apply d_inftapp__intersection2; auto. now apply valid_typ_equiv.
  - invert_type_view S HS.
    destruct (IHtapp_view1 G S1 T eq_refl eq_refl eq_refl) as (C0 & HC & Hmatch1).
    destruct (IHtapp_view2 G S2 T eq_refl eq_refl eq_refl) as (C1 & HC' & Hmatch2).
    subst. exists (typ_union C0 C1). simpl. auto using d_inftapp__union.
Qed.

Local Lemma valid_type_weaken : forall E A x b,
  valid_type E A -> valid_type ((x,b) :: E) A.
Proof.
  unfold valid_type. intros. eapply scoped_type_mono; [ | | exact H]; auto.
  unfold type_binding, binds; simpl; tauto.
Qed.

Local Lemma valid_tenv_binding : forall E x A,
  valid_tenv E -> binds x (dbind_typ A) E -> valid_type E A.
Proof.
  induction E as [|[y []] E IH]; intros x T Hwf Hbind; simpl in Hwf; try contradiction.
  - apply binds_cons_1 in Hbind as [[_ Hbad]|Hbind]; try discriminate.
    apply valid_type_weaken. apply (IH x T); tauto.
  - apply binds_cons_1 in Hbind as [[_ Heq]|Hbind].
    + inversion Heq; subst. apply valid_type_weaken. tauto.
    + apply valid_type_weaken. apply (IH x T); tauto.
Qed.

Local Lemma valid_type_remove_term : forall E A x B,
  valid_type (x ~ dbind_typ B ++ E) A -> valid_type E A.
Proof.
  unfold valid_type. intros. eapply scoped_type_mono; [ | | exact H]; auto.
  unfold type_binding, binds; simpl; intuition congruence.
Qed.

Local Lemma typing_view_scope : forall E e m A, typing_view E e m A -> valid_type E A.
Proof.
  intros E e m A H. induction H; try assumption.
  - eauto using valid_tenv_binding.
  - exact I.
  - eapply abs_view_scope in H0. tauto.
  - auto using mono_type_valid.
  - unfold valid_type. simpl. split; auto.
    pick fresh X for (L `union` view_free A).
    specialize (H1 X ltac:(fsetdec)). apply (scoped_from_variable_instance _ 0 X); [fsetdec |].
    unfold valid_type in H1. eapply scoped_type_mono; [ | | exact H1]; auto.
    unfold type_binding, binds; simpl; intuition congruence.
  - eapply tapp_view_scope in H1. tauto.
  - exact I.
  - unfold valid_type. simpl. split; auto.
    pick fresh x for L. specialize (H1 x ltac:(fsetdec)).
    eapply valid_type_remove_term. exact H1.
  - eapply sub_view_scope in H0. tauto.
  - unfold valid_type; simpl; tauto.
  - unfold valid_type; simpl; tauto.
  - unfold valid_type; simpl; tauto.
Qed.

Local Ltac invert_expression_view e He :=
  destruct e; cbn [view_exp] in He; try discriminate He; inversion He; subst; clear He.

Local Lemma typing_from_view : forall F v m U, typing_view F v m U -> forall E e,
  F = view_env E -> v = view_exp nil e ->
  match m with
  | typingmode__inf => exists A, U = view_typ nil A /\ d_chk_inf E e typingmode__inf A
  | typingmode__chk => forall A, U = view_typ nil A -> d_chk_inf E e typingmode__chk A
  end.
Proof.
  intros F v m U H. induction H; intros G v HG Hv; subst E; cbn.
  - invert_expression_view v Hv. apply view_env_binds_inverse in H0.
    destruct H0 as ([| |B] & Hbind & HB); try discriminate.
    exists B. inversion HB; subst. split; auto. apply d_chk_inf__inf_var; auto. now apply valid_tenv_equiv.
  - invert_expression_view v Hv. exists A0. split; [reflexivity|].
    apply d_chk_inf__inf_anno; [now apply valid_typ_equiv | eapply IHtyping_view; reflexivity].
  - invert_expression_view v Hv. exists typ_unit. split; auto. constructor. now apply valid_tenv_equiv.
  - invert_expression_view v Hv.
    destruct (IHtyping_view1 G v1 eq_refl eq_refl) as (A0 & HA & Hinf).
    destruct (abs_from_view _ _ _ _ H0 G A0 eq_refl HA) as (B0 & C0 & HB & HC & Happ).
    exists C0. split; auto. eapply d_chk_inf__inf_app; eauto.
  - invert_expression_view v Hv.
    assert (Hmono : d_mono_typ G (typ_arrow A B)) by auto using mono_env_backward.
    pose proof (mono_view_identity _ _ Hmono) as Hty.
    simpl in Hty. exists (typ_arrow A B). split; auto.
    eapply d_chk_inf__inf_abs_mono with (L := L); auto.
    intros x Hx. inversion Hmono as [| |? ? ? HmA HmB]; subst.
    eapply H1; try exact Hx; try reflexivity.
    + simpl. now rewrite (mono_view_identity _ _ HmA).
    + symmetry. apply view_open_term.
    + symmetry. eapply mono_view_identity; eauto.
  - invert_expression_view v Hv.
    destruct v; simpl in *; try discriminate.
    match goal with He : exp_anno _ _ = exp_anno _ _ |- _ => inversion He; subst end.
    exists (typ_all binder A0). split; [reflexivity|].
    assert (Hclean : no_exterior A0).
    { pick fresh X for L. specialize (H0 X ltac:(fsetdec)). apply typing_view_scope in H0.
      apply (subst_var_clean A0 binder X). eapply scoped_implies_clean.
      rewrite view_open_type by exact I. exact H0. }
    apply d_chk_inf__inf_tabs with (L := L `union` names_typ A0).
    + intros X HX. apply view_binder_s_in; auto.
    + intros X HX. eapply H1; try reflexivity; try solve [fsetdec];
        symmetry; [apply view_open_exp_type | apply view_open_type]; exact I.
  - invert_expression_view v Hv.
    destruct (IHtyping_view G v eq_refl eq_refl) as (U0 & HA & Hinf).
    destruct (tapp_from_view _ _ _ _ H1 G U0 A0 eq_refl HA eq_refl) as (C0 & HC & Hmatch).
    exists C0. split; auto. eapply d_chk_inf__inf_tapp; eauto. now apply valid_typ_equiv.
  - invert_expression_view v Hv. intros T HT. invert_type_view T HT.
    apply d_chk_inf__chk_abstop with (L := L). intros x Hx.
    eapply H0; try reflexivity; auto. symmetry. apply view_open_term.
  - invert_expression_view v Hv. intros T HT. invert_type_view T HT.
    apply d_chk_inf__chk_abs with (L := L); [now apply valid_typ_equiv|].
    intros x Hx. eapply H1; try reflexivity; auto. symmetry. apply view_open_term.
  - intros T HT.
    destruct (IHtyping_view G v eq_refl Hv) as (B0 & HB & Hinf).
    eapply d_chk_inf__chk_sub; eauto. apply sub_view_equiv. now rewrite <- HB, <- HT.
  - intros T HT. invert_type_view T HT. apply d_chk_inf__chk_inter; eauto.
  - intros T HT. invert_type_view T HT. apply d_chk_inf__chk_union1; eauto. now apply valid_typ_equiv.
  - intros T HT. invert_type_view T HT. apply d_chk_inf__chk_union2; eauto. now apply valid_typ_equiv.
Qed.

Local Lemma map_type_names_extensional : forall A f g,
  (forall x, f x = g x) -> map_type_names f A = map_type_names g A.
Proof. induction A; intros; simpl; f_equal; auto. Qed.

Local Lemma map_exp_names_extensional : forall e f g k,
  (forall x, f x = g x) ->
  map_exp_names f (fun i _ => exp_var_b i) k e = map_exp_names g (fun i _ => exp_var_b i) k e.
Proof. induction e; intros; simpl; f_equal; auto using map_type_names_extensional. Qed.

Local Lemma ground_work_extensional : forall w f g,
  (forall x, f x = g x) -> map_work (ground_type f) (ground_exp f) w = map_work (ground_type g) (ground_exp g) w.
Proof.
  intros w f g Hfg.
  assert (Htype : forall A, ground_type f A = ground_type g A) by
    (intros; apply map_type_names_extensional; auto).
  assert (Hexp : forall e, ground_exp f e = ground_exp g e) by
    (intros; apply map_exp_names_extensional; auto).
  assert (Hcont :
    (forall cs, map_conts (ground_type f) (ground_exp f) cs = map_conts (ground_type g) (ground_exp g) cs) /\
    (forall cd, map_contd (ground_type f) (ground_exp f) cd = map_contd (ground_type g) (ground_exp g) cd))
    by (apply cont_ind; intros; simpl; f_equal; auto).
  destruct Hcont as [Hs Hd]. destruct w; simpl; f_equal; auto.
Qed.

Local Lemma substitution_solution_forward : forall Γ X A P S,
  aworklist_subst Γ X A P S ->
  a_mono_typ (awl_to_aenv Γ) A ->
  no_exterior A ->
  forall f, f X = ground_type f A -> chosen_solution f Γ ->
  chosen_environment f (awl_app (subst_typ_in_aworklist A X S) P) = chosen_environment f Γ /\
  chosen_solution f (awl_app (subst_typ_in_aworklist A X S) P).
Proof.
  intros Γ X A P S Hsplit. induction Hsplit;
    intros Hscope Hclean f HX Hsol; simpl in *; try tauto.
  all: assert (Hsame : forall z, assign_type f X (ground_type f A) z = f z) by
    (intros z; unfold assign_type; destruct (eq_var z X); subst; auto).
  - assert (Hscope' : a_mono_typ (awl_to_aenv Γ) A).
    { eapply mono_strengthen_to_support; [exact Hscope|].
      intros y b Hy Hb Hbind. apply binds_cons_1 in Hbind as [[_ ->]|Hbind]; auto.
      destruct Hb; discriminate. }
    destruct (IHHsplit Hscope' Hclean f HX Hsol) as [Henv Hmodels].
    rewrite ground_subst_typ by assumption. unfold ground_type at 1. rewrite (map_type_names_extensional _ _ f Hsame).
    now rewrite Henv.
  - destruct Hsol as [HY Hsol].
    assert (Hscope' : a_mono_typ (awl_to_aenv Γ) A).
    { eapply mono_strengthen_to_support; [exact Hscope|].
      intros y b Hy Hb Hbind. apply binds_cons_1 in Hbind as [[-> _]|Hbind]; [contradiction|assumption]. }
    destruct (IHHsplit Hscope' Hclean f HX Hsol) as [Henv Hmodels].
    now rewrite Henv.
  - destruct Hsol as [HY Hsol].
    assert (Hscope' : a_mono_typ (awl_to_aenv Γ) A).
    { eapply mono_strengthen_to_support; [exact Hscope|].
      intros y b Hy Hb Hbind. apply binds_cons_1 in Hbind as [[_ ->]|Hbind]; auto.
      destruct Hb; discriminate. }
    destruct (IHHsplit Hscope' Hclean f HX Hsol) as [Henv Hmodels].
    now rewrite Henv.
  - destruct Hsol as [Hw Hsol].
    destruct (IHHsplit Hscope Hclean f HX Hsol) as [Henv Hmodels].
    rewrite Henv, ground_subst_work by assumption. rewrite (ground_work_extensional _ _ _ Hsame). tauto.
  - destruct Hsol as [HY Hsol].
    assert (Hscope' : a_mono_typ (awl_to_aenv Γ) A).
    { eapply mono_strengthen_to_support; [exact Hscope|].
      intros y b Hy Hb Hbind. apply binds_cons_1 in Hbind as [[-> _]|Hbind]; [contradiction|assumption]. }
    destruct (IHHsplit Hscope' Hclean f HX Hsol) as [Henv Hmodels].
    now rewrite Henv.
  - destruct Hsol as [_ Hsol]. apply chosen_extra_existential in Hsol as [Hmono Hsol].
    assert (Hpremise : chosen_solution f (awl_app Γ2 (X ~ᵃ ⬒ ;ᵃ Y ~ᵃ ⬒ ;ᵃ Γ1))).
    { apply chosen_extra_existential. split; [exact Hmono|].
      apply chosen_extra_existential. split; [|exact Hsol].
      rewrite HX in Hmono. eapply mono_support_in_assignment; eauto. }
    assert (Hscope' : a_mono_typ (awl_to_aenv (awl_app Γ2 (X ~ᵃ ⬒ ;ᵃ Y ~ᵃ ⬒ ;ᵃ Γ1))) A).
    { eapply mono_strengthen_to_support; [exact Hscope|].
      intros y b Hy Hb Hbind. unfold binds in *. eapply Permutation_in; [apply move_decl_permutation|exact Hbind]. }
    destruct (IHHsplit Hscope' Hclean f HX Hpremise) as [Henv Hmodels].
    rewrite !chosen_environment_app in Henv |- *. simpl in Henv |- *. tauto.
Qed.

Local Lemma map_exp_names_id : forall e k,
  map_exp_names typ_var_f (fun i _ => exp_var_b i) k e = e.
Proof. induction e; intros; simpl; f_equal; auto using map_type_names_id. Qed.

Local Lemma closed_type_assignment : forall A f,
  a_wf_typ nil A -> ground_type f A = view_typ nil A.
Proof.
  intros A f HA. rewrite (ground_type_agreement A nil f typ_var_f).
  - apply map_type_names_id.
  - now apply algorithmic_type_scope.
  - intros x H. simpl in H. fsetdec.
Qed.

Local Lemma closed_exp_assignment : forall e f,
  a_wf_exp nil e -> ground_exp f e = view_exp nil e.
Proof.
  intros e f He. rewrite (ground_exp_agreement e nil f typ_var_f).
  - apply map_exp_names_id.
  - now apply algorithmic_annotation_scope.
  - intros x H. simpl in H. fsetdec.
Qed.

Local Lemma closed_checking_model : forall e A,
  nil ᵉ⊢ᵃ e -> nil ᵗ⊢ᵃ A ->
  ((exists f, chosen_solution f (work_check e A ⫤ᵃ aworklist_empty)) <-> nil ⊢ e ⇐ A).
Proof.
  intros e A He HA. split.
  - intros (f & H & _). simpl in H.
    rewrite closed_exp_assignment, closed_type_assignment in H by assumption.
    exact (typing_from_view _ _ _ _ H nil e eq_refl eq_refl A eq_refl).
  - intro H. exists typ_var_f. simpl. split; [|exact I].
    unfold ground_type, ground_exp. rewrite map_exp_names_id, map_type_names_id.
    exact (typing_to_view _ _ _ _ H).
Qed.

Local Lemma closed_inference_model : forall e,
  nil ᵉ⊢ᵃ e ->
  ((exists f, chosen_solution f (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty)) <->
   exists A, nil ⊢ e ⇒ A).
Proof.
  intros e He. split.
  - intros (f & (A & Hinf & Hsub) & _). simpl in Hinf.
    rewrite closed_exp_assignment in Hinf by assumption.
    destruct (typing_from_view _ _ _ _ Hinf nil e eq_refl eq_refl) as (B & _ & H). eauto.
  - intros (A & H). exists typ_var_f. simpl. split; [|exact I].
    exists (view_typ nil A). split.
    + unfold ground_exp. rewrite map_exp_names_id. exact (typing_to_view _ _ _ _ H).
    + simpl. apply subv_top; [exact I|]. eapply typing_view_scope. exact (typing_to_view _ _ _ _ H).
Qed.

Local Definition includes_type_names (Σ Σ' : aenv) :=
  forall x, algorithmic_type_names Σ x -> algorithmic_type_names Σ' x.

Local Lemma a_type_scope_weaken : forall Σ Σ' A,
  includes_type_names Σ Σ' -> scoped_a_type Σ A -> scoped_a_type Σ' A.
Proof.
  unfold scoped_a_type. intros Σ Σ' A Hrel HA.
  apply (scoped_type_mono _ (algorithmic_type_names Σ) (algorithmic_type_names Σ') 0 0); auto.
Qed.

Local Lemma a_exp_scope_weaken : forall Σ Σ' e,
  includes_type_names Σ Σ' -> scoped_a_exp Σ e -> scoped_a_exp Σ' e.
Proof.
  unfold scoped_a_exp. intros Σ Σ' e Hrel He.
  apply (annotations_extend _ (algorithmic_type_names Σ) (algorithmic_type_names Σ') 0 0); auto.
Qed.

Local Lemma continuation_scope_weaken :
  (forall cs Σ Σ', includes_type_names Σ Σ' -> scoped_single Σ cs -> scoped_single Σ' cs) /\
  (forall cd Σ Σ', includes_type_names Σ Σ' -> scoped_double Σ cd -> scoped_double Σ' cd).
Proof.
  apply cont_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using a_type_scope_weaken, a_exp_scope_weaken.
Qed.

Local Lemma work_scope_weaken : forall w Σ Σ',
  includes_type_names Σ Σ' -> scope_work Σ w -> scope_work Σ' w.
Proof.
  destruct continuation_scope_weaken as [Hs Hd]. destruct w; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using a_type_scope_weaken, a_exp_scope_weaken.
Qed.

Local Lemma scope_prefix : forall Δ Γ,
  scoped_worklist (awl_app Δ Γ) -> scoped_worklist Γ.
Proof.
  induction Δ as [|Δ IH x b|Δ IH w]; intros Γ H; simpl in *; auto;
    apply IH; tauto.
Qed.

Local Lemma prefix_context_relation : forall Δ Γ Γ',
  (forall x b, binds x b (awl_to_aenv Γ) -> binds x b (awl_to_aenv Γ')) ->
  forall x b, binds x b (awl_to_aenv (awl_app Δ Γ)) -> binds x b (awl_to_aenv (awl_app Δ Γ')).
Proof.
  intros Δ Γ Γ' Hrel x b Hbind. rewrite awl_env_app in *.
  apply binds_app_1 in Hbind as [Hbind|Hbind]; auto using binds_app_2, binds_app_3.
Qed.

Local Lemma rigid_prefix_irrelevant : forall Δ Γ Γ',
  (forall x, binds x abind_stvar_empty (awl_to_aenv Γ') -> binds x abind_stvar_empty (awl_to_aenv Γ)) ->
  no_rigid_bindings (awl_to_aenv (awl_app Δ Γ)) -> no_rigid_bindings (awl_to_aenv (awl_app Δ Γ')).
Proof.
  intros Δ Γ Γ' Hrel Hno x Hbind. apply (Hno x).
  rewrite awl_env_app in *. apply binds_app_1 in Hbind as [Hbind|Hbind]; auto using binds_app_2, binds_app_3.
Qed.

Local Lemma type_scope_prefix_inclusion : forall Δ Γ Γ',
  (forall x b, binds x b (awl_to_aenv Γ) -> binds x b (awl_to_aenv Γ')) ->
  includes_type_names (awl_to_aenv (awl_app Δ Γ)) (awl_to_aenv (awl_app Δ Γ')).
Proof.
  intros Δ Γ Γ' Hrel x. unfold algorithmic_type_names.
  intros [H|[H|H]]; eauto using prefix_context_relation.
Qed.

Local Lemma scope_after_replacing_prefix : forall Δ Γ Γ',
  scoped_worklist (awl_app Δ Γ) -> scoped_worklist Γ' ->
  (forall x b, binds x b (awl_to_aenv Γ) -> binds x b (awl_to_aenv Γ')) ->
  (forall x, binds x abind_stvar_empty (awl_to_aenv Γ') -> binds x abind_stvar_empty (awl_to_aenv Γ)) ->
  (forall x, x `in` dom (awl_to_aenv Γ') -> x `in` dom (awl_to_aenv Γ) \/ x `notin` dom (awl_to_aenv Δ)) ->
  scoped_worklist (awl_app Δ Γ').
Proof.
  induction Δ as [|Δ IH y b|Δ IH w]; intros Γ Γ' Hscope HΓ' Hrel Hrigid Hnew; simpl in *; auto.
  - destruct Hscope as (Hy & Hb & Hscope). repeat split.
    + intro Hin. apply Hy. rewrite !awl_env_app, !dom_app in *.
      apply AtomSetFacts.union_iff in Hin as [Hin|Hin]; [fsetdec|].
      destruct (Hnew y Hin); simpl in *; fsetdec.
    + destruct b; simpl in *.
      * eapply rigid_prefix_irrelevant; eauto.
      * exact I.
      * exact I.
      * destruct Hb. split; eauto using rigid_prefix_irrelevant, a_type_scope_weaken, type_scope_prefix_inclusion.
    + eapply IH; eauto. intros x Hx. destruct (Hnew x Hx) as [Hold|Hfresh]; [now left|right; fsetdec].
  - destruct Hscope as (Hrig & Hw & Hscope).
    repeat split; try solve [eapply IH; eauto | eapply work_scope_weaken; eauto using type_scope_prefix_inclusion].
    destruct w; simpl in *; eauto using rigid_prefix_irrelevant.
Qed.

Local Lemma scope_move_existential : forall Γ Δ X Y,
  scoped_worklist (Y ~ᵃ ⬒ ;ᵃ awl_app Δ (X ~ᵃ ⬒ ;ᵃ Γ)) ->
  scoped_worklist (awl_app Δ (X ~ᵃ ⬒ ;ᵃ Y ~ᵃ ⬒ ;ᵃ Γ)).
Proof.
  intros Γ Δ X Y H. simpl in H. destruct H as (HY & _ & Hrest).
  pose proof (scope_prefix Δ (X ~ᵃ ⬒ ;ᵃ Γ) Hrest) as HP. simpl in HP.
  destruct HP as (HX & _ & HΓ).
  rewrite awl_env_app, dom_app in HY. simpl in HY.
  eapply scope_after_replacing_prefix; [exact Hrest| | | |].
  - simpl. repeat split; auto; fsetdec.
  - simpl. intros x b Hb. apply binds_cons_1 in Hb as [[-> ->]|Hb];
      auto using binds_cons_3.
  - simpl. intros x Hb. apply binds_cons_1 in Hb as [[_ Hbad]|Hb]; try discriminate.
    apply binds_cons_1 in Hb as [[_ Hbad]|Hb]; try discriminate. auto using binds_cons_3.
  - simpl. intros x Hin. destruct (AtomSetImpl.mem x (add X (dom (awl_to_aenv Γ)))) eqn:E.
    + left. now apply AtomSetImpl.mem_2.
    + right. assert (x `notin` add X (dom (awl_to_aenv Γ))) by (intro Hx; apply AtomSetImpl.mem_1 in Hx; congruence).
      fsetdec.
Qed.

Local Lemma annotations_after_assignment : forall e P Q f k n,
  (forall x, P x -> scoped_type Q 0 (f x)) -> scoped_annotations P k e ->
  scoped_annotations Q k (map_exp_names f (fun i _ => exp_var_b i) n e).
Proof.
  induction e; intros P Q f k d Hf He; simpl in *; try exact I.
  - exact (IHe P Q f k (S d) Hf He).
  - destruct He as [Hl Hr]. split; [exact (IHe1 P Q f k d Hf Hl)|exact (IHe2 P Q f k d Hf Hr)].
  - destruct e; simpl in *; try contradiction.
    destruct He as (Hs & He & HA). split; auto using strong_view_map.
    apply (IHe P Q f (S k) d); tauto.
  - destruct He as [He HA]. split; [exact (IHe P Q f k d Hf He)|eapply scope_after_assignment; eauto].
  - destruct He as [He HA]. split; [exact (IHe P Q f k d Hf He)|eapply scope_after_assignment; eauto].
Qed.

Local Definition supports_after_replacement (Σ Σ' : aenv) (X : atom) :=
  forall x, x <> X -> algorithmic_type_names Σ x -> algorithmic_type_names Σ' x.

Local Lemma replace_preserves_name_scope : forall Σ Σ' X A,
  supports_after_replacement Σ Σ' X -> scoped_a_type Σ' A ->
  forall x, algorithmic_type_names Σ x -> scoped_type (algorithmic_type_names Σ') 0 (replace_name X (view_typ nil A) x).
Proof.
  intros Σ Σ' X A Hrel HA x Hx. unfold replace_name. destruct (eq_var x X); auto.
  exact (Hrel x n Hx).
Qed.

Local Lemma replacement_type_scope : forall Σ Σ' X A B,
  supports_after_replacement Σ Σ' X -> scoped_a_type Σ' A ->
  scoped_a_type Σ B -> scoped_a_type Σ' (subst_typ_in_typ A X B).
Proof.
  intros Σ Σ' X A B Hrel HA HB. unfold scoped_a_type in *.
  rewrite view_subst_typ by (eapply scoped_implies_clean; exact HA).
  eapply scope_after_assignment; [|exact HB]. eauto using replace_preserves_name_scope.
Qed.

Local Lemma replacement_expression_scope : forall Σ Σ' X A e,
  supports_after_replacement Σ Σ' X -> scoped_a_type Σ' A ->
  scoped_a_exp Σ e -> scoped_a_exp Σ' (subst_typ_in_exp A X e).
Proof.
  intros Σ Σ' X A e Hrel HA He. unfold scoped_a_exp in *.
  rewrite view_subst_exp by (eapply scoped_implies_clean; exact HA).
  eapply annotations_after_assignment; [|exact He]. eauto using replace_preserves_name_scope.
Qed.

Local Lemma replacement_cont_scope :
  (forall cs Σ Σ' X A, supports_after_replacement Σ Σ' X -> scoped_a_type Σ' A ->
    scoped_single Σ cs -> scoped_single Σ' (subst_typ_in_conts A X cs)) /\
  (forall cd Σ Σ' X A, supports_after_replacement Σ Σ' X -> scoped_a_type Σ' A ->
    scoped_double Σ cd -> scoped_double Σ' (subst_typ_in_contd A X cd)).
Proof.
  apply cont_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using replacement_type_scope, replacement_expression_scope.
Qed.

Local Lemma replacement_work_scope : forall w Σ Σ' X A,
  supports_after_replacement Σ Σ' X -> scoped_a_type Σ' A ->
  scope_work Σ w -> scope_work Σ' (subst_typ_in_work A X w).
Proof.
  destruct replacement_cont_scope as [Hs Hd]. destruct w; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using replacement_type_scope, replacement_expression_scope.
Qed.

Local Lemma substitute_env_domain : forall Γ A X,
  dom (awl_to_aenv (subst_typ_in_aworklist A X Γ)) [=] dom (awl_to_aenv Γ).
Proof.
  induction Γ as [|Γ IH y b|Γ IH w]; intros A X; simpl; try reflexivity; auto.
  specialize (IH A X). fsetdec.
Qed.

Local Lemma substitute_env_type_binding : forall Γ A X y b,
  (b = abind_tvar_empty \/ b = abind_stvar_empty \/ b = abind_etvar_empty) ->
  (binds y b (awl_to_aenv (subst_typ_in_aworklist A X Γ)) <-> binds y b (awl_to_aenv Γ)).
Proof.
  induction Γ as [|Γ IH x c|Γ IH w]; intros A X y b Hb; simpl; try reflexivity; auto.
  specialize (IH A X y b Hb).
  destruct Hb as [-> | [-> | ->]]; destruct c; simpl; unfold binds in *; simpl; intuition congruence.
Qed.

Local Lemma substitution_scope_context : forall Γ X A P S,
  aworklist_subst Γ X A P S ->
  let W := awl_app (subst_typ_in_aworklist A X S) P in
  supports_after_replacement (awl_to_aenv Γ) (awl_to_aenv W) X /\
  (forall y, y `in` dom (awl_to_aenv W) -> y `in` dom (awl_to_aenv Γ)) /\
  (no_rigid_bindings (awl_to_aenv Γ) -> no_rigid_bindings (awl_to_aenv W)).
Proof.
  intros Γ X A P S Hsplit W. pose proof (split_permutation _ _ _ _ _ Hsplit) as Hperm.
  rewrite awl_env_app in Hperm. simpl in Hperm. unfold W. rewrite awl_env_app.
  assert (Hkeep : forall y b, y <> X -> binds y b (awl_to_aenv Γ) ->
    (b = abind_tvar_empty \/ b = abind_stvar_empty \/ b = abind_etvar_empty) ->
    binds y b (awl_to_aenv (subst_typ_in_aworklist A X S) ++ awl_to_aenv P)).
  { intros y b Hne Hb Hkind.
    assert (Hp : binds y b (awl_to_aenv S ++ (X, abind_etvar_empty) :: awl_to_aenv P)).
    { unfold binds. eapply Permutation_in; [exact Hperm|exact Hb]. }
    apply binds_app_1 in Hp as [Hp|Hp].
    - apply binds_app_2. now apply substitute_env_type_binding.
    - apply binds_cons_1 in Hp as [[Heq _]|Hp]; [contradiction|now apply binds_app_3]. }
  split; [|split].
  - intros y Hne [Hb|[Hb|Hb]]; unfold algorithmic_type_names; eauto 6.
  - intros y Hy. apply domain_keys.
    eapply Permutation_in; [apply Permutation_map; symmetry; exact Hperm|].
    rewrite List.map_app, in_app_iff. rewrite dom_app in Hy.
    apply AtomSetFacts.union_iff in Hy as [Hy|Hy].
    + left. apply domain_keys. now apply (substitute_env_domain S A X).
    + right. simpl. right. now apply domain_keys.
  - intros Hrigid y Hb. apply (Hrigid y). apply binds_app_1 in Hb as [Hb|Hb].
    all: unfold binds; eapply Permutation_in; [symmetry; exact Hperm|].
    all: change (binds y abind_stvar_empty (awl_to_aenv S ++ (X, abind_etvar_empty) :: awl_to_aenv P)).
    + apply binds_app_2. now apply (substitute_env_type_binding S A X y abind_stvar_empty ltac:(tauto)).
    + apply binds_app_3. auto using binds_cons_3.
Qed.

Local Lemma scope_extension_app : forall Δ Γ A,
  scoped_a_type (awl_to_aenv Γ) A -> scoped_a_type (awl_to_aenv (awl_app Δ Γ)) A.
Proof.
  intros Δ Γ A HA. apply (a_type_scope_weaken (awl_to_aenv Γ)); [|exact HA].
  intros x H. rewrite awl_env_app. unfold algorithmic_type_names in *.
  destruct H as [H|[H|H]]; eauto using binds_app_3.
Qed.

Local Lemma substitution_preserves_worklist_scope : forall Γ X A P S,
  aworklist_subst Γ X A P S -> scoped_worklist Γ -> scoped_a_type (awl_to_aenv P) A ->
  scoped_worklist (awl_app (subst_typ_in_aworklist A X S) P).
Proof.
  intros Γ X A P S Hsplit. induction Hsplit; intros Hscope HA; simpl in *; try tauto.
  all: pose proof (substitution_scope_context _ _ _ _ _ Hsplit) as Hctx || idtac.
  all: try destruct Hctx as (Hnames & Hdom & Hrigid).
  - destruct Hscope as (Hfresh & [HB Hnr] & Hscope).
    repeat split; eauto using scope_extension_app, replacement_type_scope.
  - destruct Hscope as (Hfresh & Hnr & Hscope).
    repeat split; eauto.
  - destruct Hscope as (Hfresh & _ & Hscope).
    repeat split; eauto.
  - destruct Hscope as (Hnr & Hw & Hscope).
    repeat split; eauto using scope_extension_app, replacement_work_scope.
    destruct w; simpl in *; auto.
  - destruct Hscope as (Hfresh & _ & Hscope).
    repeat split; eauto.
  - apply IHHsplit; auto using scope_move_existential.
Qed.

Local Lemma monotype_is_scoped : forall Σ A, a_mono_typ Σ A -> scoped_a_type Σ A.
Proof. unfold scoped_a_type. intros Σ A H. induction H; simpl; auto; unfold algorithmic_type_names; auto. Qed.

Local Lemma algorithmic_substitution_preserves_scope : forall Γ X A P S,
  aworklist_subst Γ X A P S -> scoped_worklist Γ -> X `notin` ftvar_in_typ A ->
  a_mono_typ (awl_to_aenv Γ) A -> scoped_worklist (awl_app (subst_typ_in_aworklist A X S) P).
Proof.
  intros Γ X A P S Hsplit Hscope Hfresh HA.
  eapply substitution_preserves_worklist_scope; [exact Hsplit|exact Hscope|].
  apply monotype_is_scoped. eauto using split_base_mono.
Qed.

Local Definition rename_type (r : atom -> atom) := map_type_names (fun x => typ_var_f (r x)).
Local Fixpoint rename_expression (r : atom -> atom) (e : exp) : exp :=
  match e with
  | exp_var_f x => exp_var_f (r x)
  | exp_abs e => exp_abs (rename_expression r e)
  | exp_app e1 e2 => exp_app (rename_expression r e1) (rename_expression r e2)
  | exp_tabs n e => exp_tabs n (rename_expression r e)
  | exp_tapp e A => exp_tapp (rename_expression r e) (rename_type r A)
  | exp_anno e A => exp_anno (rename_expression r e) (rename_type r A)
  | _ => e
  end.

Local Definition rename_dbind (r : atom -> atom) (b : dbind) :=
  match b with dbind_typ A => dbind_typ (rename_type r A) | _ => b end.

Local Definition rename_environment (r : atom -> atom) (E : denv) : denv :=
  List.map (fun p => (r (fst p), rename_dbind r (snd p))) E.

Local Lemma rename_bind : forall r E x b,
  binds x b E -> binds (r x) (rename_dbind r b) (rename_environment r E).
Proof. unfold binds, rename_environment. intros. now apply in_map with (f := fun p : atom * dbind => (r (fst p), rename_dbind r (snd p))) in H. Qed.

Local Lemma rename_domain : forall r E x,
  (forall u v, r u = r v -> u = v) -> x `notin` dom E ->
  r x `notin` dom (rename_environment r E).
Proof.
  unfold rename_environment. intros r E x Hr Hnot Hin.
  apply domain_keys in Hin. rewrite List.map_map in Hin.
  apply in_map_iff in Hin as ([y b] & Heq & Hy). simpl in Heq.
  apply Hr in Heq. subst y. apply Hnot, domain_keys.
  change (In (fst (x,b)) (List.map fst E)). now apply in_map.
Qed.

Local Lemma rename_strong : forall A r i, strong_view (inr i) A -> strong_view (inr i) (rename_type r A).
Proof. unfold rename_type. auto using strong_view_map. Qed.

Local Lemma rename_valid_type : forall A E r k,
  scoped_type (type_binding E) k A -> scoped_type (type_binding (rename_environment r E)) k (rename_type r A).
Proof.
  induction A; intros E r k HA; simpl in *; auto.
  - unfold type_binding in *. destruct HA as [H|H]; [left|right];
      exact (rename_bind r E X _ H).
  - destruct HA; split; eauto.
  - destruct HA; split; eauto using rename_strong.
  - destruct HA; split; eauto.
  - destruct HA; split; eauto.
Qed.

Local Lemma rename_tenv : forall E r, (forall u v, r u = r v -> u = v) ->
  valid_tenv E -> valid_tenv (rename_environment r E).
Proof.
  induction E as [|[x []] E IH]; intros r Hr H; simpl in *; auto; try contradiction.
  - destruct H as [H1 H2]. split; eauto using rename_domain.
  - destruct H as (H1 & H2 & H3). repeat split; eauto using rename_domain.
    exact (rename_valid_type _ _ _ 0 H2).
Qed.

Local Lemma rename_valid_env : forall E r, (forall u v, r u = r v -> u = v) ->
  valid_env E -> valid_env (rename_environment r E).
Proof.
  induction E as [|[x []] E IH]; intros r Hr H; try exact I.
  - exact (rename_tenv ((x,dbind_tvar_empty)::E) r Hr H).
  - simpl in *. destruct H. split; eauto using rename_domain.
  - exact (rename_tenv ((x,dbind_typ A)::E) r Hr H).
Qed.

Local Lemma rename_mono : forall E A r, d_mono_typ E A ->
  d_mono_typ (rename_environment r E) (rename_type r A).
Proof.
  intros E A r H. induction H; simpl; try solve [constructor; auto].
  apply d_mono_typ__tvar. exact (rename_bind r Ψ X _ H).
Qed.

Local Lemma rename_weak : forall A E r, weak_view E A ->
  weak_view (rename_environment r E) (rename_type r A).
Proof.
  induction A; intros E r H; simpl in *; try tauto.
  - exact (rename_bind r E X _ H).
  - destruct H; eauto.
  - destruct H; eauto.
Qed.

Local Lemma rename_type_instance : forall A r k V,
  rename_type r (instantiate_view k V A) =
  instantiate_view k (rename_type r V) (rename_type r A).
Proof.
  induction A; intros r k V; cbn [rename_type map_type_names instantiate_view]; try reflexivity; try solve [f_equal; auto].
  destruct (Nat.eqb n (S (2*k))); reflexivity.
Qed.

Local Lemma rename_expression_instance : forall e r k V,
  rename_expression r (instantiate_exp_view k V e) =
  instantiate_exp_view k (rename_type r V) (rename_expression r e).
Proof. induction e; intros; simpl; f_equal; auto using rename_type_instance. Qed.

Local Lemma rename_term_open_at : forall e r k x,
  rename_expression r (map_exp_names typ_var_f (open_term_at x) k e) =
  map_exp_names typ_var_f (open_term_at (r x)) k (rename_expression r e).
Proof.
  induction e; intros; simpl; try solve [f_equal; auto].
  - unfold open_term_at. destruct (Nat.compare n k); reflexivity.
  - rewrite !map_type_names_id. f_equal; auto.
  - rewrite !map_type_names_id. f_equal; auto.
Qed.

Local Lemma rename_type_wf : forall A E r,
  valid_type E A -> valid_type (rename_environment r E) (rename_type r A).
Proof. intros. exact (rename_valid_type A E r 0 H). Qed.

Section ViewRenaming.
  Variable r : atom -> atom.
  Variable M : atoms.
  Hypothesis rinj : forall u v, r u = r v -> u = v.
  Hypothesis rfix : forall x, x `notin` M -> r x = x.

  Local Hint Constructors typing_view sub_view abs_view tapp_view : view_rename.
  Local Hint Resolve rename_bind rename_mono rename_strong rename_weak rename_tenv rename_type_wf rename_valid_env : view_rename.

  Local Lemma sub_view_rename : forall E A B, sub_view E A B ->
      sub_view (rename_environment r E) (rename_type r A) (rename_type r B).
  Proof.
    intros E A B H. induction H; cbn [rename_type map_type_names]; eauto 6 with view_rename.
    - apply subv_var; [eauto with view_rename | exact (rename_type_wf _ _ _ H0)].
    - eapply subv_all with (L := union L M); auto using rename_strong.
      intros x Hx. specialize (H2 x ltac:(fsetdec)).
      rewrite !rename_type_instance in H2. cbn [rename_type map_type_names] in H2. simpl in H2.
      rewrite (rfix x ltac:(fsetdec)) in H2. exact H2.
    - eapply subv_all_left with (T := rename_type r T); eauto with view_rename.
      now rewrite <- rename_type_instance.
  Qed.

  Local Lemma abs_view_rename : forall E A B C, abs_view E A B C ->
      abs_view (rename_environment r E) (rename_type r A) (rename_type r B) (rename_type r C).
  Proof.
    intros E A B C H. induction H; cbn [rename_type map_type_names]; eauto 6 with view_rename.
    eapply absv_all with (T := rename_type r T); eauto with view_rename.
    - exact (rename_type_wf _ _ _ H0).
    - now rewrite <- rename_type_instance.
  Qed.

  Local Lemma tapp_view_rename : forall E A B C, tapp_view E A B C ->
      tapp_view (rename_environment r E) (rename_type r A) (rename_type r B) (rename_type r C).
  Proof.
    intros E A B C H. induction H; cbn [rename_type map_type_names]; eauto 6 with view_rename.
    rewrite rename_type_instance. apply tappv_all; eauto with view_rename. exact (rename_type_wf _ _ _ H0).
  Qed.

  Local Ltac renamed_open x IH :=
    specialize (IH x ltac:(fsetdec));
    unfold term_open_view in *; rewrite rename_term_open_at in IH;
    simpl in IH; rewrite (rfix x ltac:(fsetdec)) in IH; exact IH.

  Local Lemma typing_view_rename : forall E e m A, typing_view E e m A ->
      typing_view (rename_environment r E) (rename_expression r e) m (rename_type r A).
  Proof.
    intros E e m A H. induction H; cbn [rename_expression rename_type map_type_names];
      eauto 6 using sub_view_rename, abs_view_rename, tapp_view_rename with view_rename.
    - apply tv_var; eauto with view_rename. exact (rename_bind r E x _ H0).
    - eapply tv_abs_mono with (L := union L M).
      + exact (rename_mono _ _ _ H).
      + intros x Hx. renamed_open x H1.
    - eapply tv_tabs with (L := union L M); eauto with view_rename.
      intros x Hx. specialize (H1 x ltac:(fsetdec)).
      rewrite rename_expression_instance, rename_type_instance in H1. cbn [rename_type map_type_names] in H1. simpl in H1.
      rewrite (rfix x ltac:(fsetdec)) in H1. exact H1.
    - eapply tv_abs_top with (L := union L M). intros x Hx. renamed_open x H0.
    - eapply tv_abs with (L := union L M); eauto with view_rename.
      intros x Hx. renamed_open x H1.
  Qed.
End ViewRenaming.

Local Lemma scoped_instance_irrelevant : forall A P k T,
  scoped_type P k A -> instantiate_view k T A = A.
Proof.
  induction A; intros P k T H; simpl in *; try reflexivity.
  - destruct H as (i & Hlt & ->).
    destruct (Nat.eqb (S (i + (i + 0))) (S (k + (k + 0)))) eqn:E; auto.
    apply Nat.eqb_eq in E. lia.
  - destruct H. f_equal; eauto.
  - destruct H. f_equal; eauto.
  - destruct H. f_equal; eauto.
  - destruct H. f_equal; eauto.
Qed.

Local Lemma map_type_instance : forall A P f k T,
  scoped_type P (S k) A ->
  (forall x, P x -> scoped_type (fun _ => True) 0 (f x)) ->
  map_type_names f (instantiate_view k T A) =
  instantiate_view k (map_type_names f T) (map_type_names f A).
Proof.
  induction A; intros P f k T HA Hf; simpl in *; try reflexivity.
  - destruct (Nat.eqb n (S (k + (k + 0)))); reflexivity.
  - symmetry. eapply scoped_instance_irrelevant.
    apply (scoped_type_mono (f X) (fun _ => True) (fun _ => True) 0 k);
      auto with arith.
  - destruct HA. f_equal; eauto.
  - destruct HA. f_equal; eauto.
  - destruct HA. f_equal; eauto.
  - destruct HA. f_equal; eauto.
Qed.

Local Definition type_image (f : atom -> typ) := map_type_names f.
Local Definition expression_image (f : atom -> typ) := map_exp_names f (fun i _ => exp_var_b i) 0.

Local Lemma map_expression_instance : forall e P f k d T,
  scoped_annotations P (S k) e ->
  (forall x, P x -> scoped_type (fun _ => True) 0 (f x)) ->
  map_exp_names f (fun i _ => exp_var_b i) d (instantiate_exp_view k T e) =
  instantiate_exp_view k (map_type_names f T) (map_exp_names f (fun i _ => exp_var_b i) d e).
Proof.
  induction e; intros P f k d T He Hf; simpl in *; try reflexivity.
  - f_equal. eauto.
  - destruct He. f_equal; eauto.
  - destruct e; simpl in *; try contradiction. destruct He as (_ & He & HA).
    f_equal. apply (IHe P); auto.
  - destruct He. f_equal; eauto using map_type_instance.
  - destruct He. f_equal; eauto using map_type_instance.
Qed.

Local Lemma map_term_open_at : forall e f x k,
  map_exp_names f (fun i _ => exp_var_b i) k (map_exp_names typ_var_f (open_term_at x) k e) =
  map_exp_names typ_var_f (open_term_at x) k (map_exp_names f (fun i _ => exp_var_b i) k e).
Proof.
  induction e; intros; simpl; try solve [f_equal; auto].
  - unfold open_term_at. destruct (Nat.compare n k); reflexivity.
  - rewrite !map_type_names_id. f_equal; auto.
  - rewrite !map_type_names_id. f_equal; auto.
Qed.

Local Lemma ground_term_open : forall f e x,
  ground_exp f (open_exp_wrt_exp e (exp_var_f x)) = term_open_view (ground_exp f e) x.
Proof. intros. unfold ground_exp, term_open_view. rewrite view_open_term. apply map_term_open_at. Qed.

Local Lemma type_only_expression_depth : forall e f k j,
  map_exp_names f (fun i _ => exp_var_b i) k e =
  map_exp_names f (fun i _ => exp_var_b i) j e.
Proof. induction e; intros; simpl; try reflexivity; f_equal; eauto. Qed.

Local Lemma ground_exp_abs : forall f e, ground_exp f (exp_abs e) = exp_abs (ground_exp f e).
Proof.
  intros. unfold ground_exp. simpl. f_equal. apply type_only_expression_depth.
Qed.

Local Lemma solution_image_is_scoped : forall Γ f,
  chosen_solution f Γ ->
  forall x, algorithmic_type_names (awl_to_aenv Γ) x -> scoped_type (fun _ => True) 0 (f x).
Proof.
  intros Γ f H x Hx. pose proof (chosen_name_scope Γ f x H Hx) as HS.
  exact (scoped_type_mono _ _ _ _ _ (fun _ _ => I) (le_n 0) HS).
Qed.

Local Lemma ground_open_typ : forall Γ f b A T,
  chosen_solution f Γ -> scoped_a_type (awl_to_aenv Γ) (typ_all b A) ->
  no_exterior T ->
  ground_type f (open_typ_wrt_typ b A T) =
  instantiate_view 0 (ground_type f T) (type_image f (view_typ (b :: nil) A)).
Proof.
  intros Γ f b A T Hsol HA HT.
  unfold ground_type, type_image. rewrite view_open_type by exact HT.
  destruct HA as [_ HA]. eapply map_type_instance; [exact HA|].
  exact (solution_image_is_scoped Γ f Hsol).
Qed.

Local Lemma ground_open_tabs : forall Γ f b e A T,
  chosen_solution f Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_tabs b (exp_anno e A)) ->
  no_exterior T ->
  ground_exp f (open_exp_wrt_typ b e T) =
  instantiate_exp_view 0 (ground_type f T) (expression_image f (view_exp (b :: nil) e)).
Proof.
  intros Γ f b e A T Hsol HA HT.
  unfold ground_exp, expression_image. rewrite view_open_exp_type by exact HT.
  destruct HA as (_ & He & _). eapply map_expression_instance; [exact He|].
  exact (solution_image_is_scoped Γ f Hsol).
Qed.

Local Lemma scope_open_typ : forall Σ Σ' b A T,
  includes_type_names Σ Σ' -> scoped_a_type Σ (typ_all b A) -> scoped_a_type Σ' T ->
  scoped_a_type Σ' (open_typ_wrt_typ b A T).
Proof.
  intros Σ Σ' b A T Hrel HA HT. apply (a_type_scope_weaken Σ Σ') in HA; auto.
  unfold scoped_a_type in *. destruct HA as [_ HA].
  rewrite view_open_type by (eapply scoped_implies_clean; exact HT).
  apply scoped_type_instance; auto.
  intros i Hi. pose proof (scoped_strength_index _ _ _ _ HT Hi). lia.
Qed.

Local Lemma scope_open_tabs : forall Σ Σ' b e A T,
  includes_type_names Σ Σ' -> scoped_a_exp Σ (exp_tabs b (exp_anno e A)) -> scoped_a_type Σ' T ->
  scoped_a_exp Σ' (open_exp_wrt_typ b e T).
Proof.
  intros Σ Σ' b e A T Hrel HA HT. apply (a_exp_scope_weaken Σ Σ') in HA; auto.
  unfold scoped_a_type, scoped_a_exp in *. destruct HA as (_ & He & _).
  rewrite view_open_exp_type by (eapply scoped_implies_clean; exact HT).
  apply annotations_instance; auto.
  intros i Hi. pose proof (scoped_strength_index _ _ _ _ HT Hi). lia.
Qed.

Local Lemma scope_open_lambda : forall Σ Σ' e x,
  includes_type_names Σ Σ' -> scoped_a_exp Σ (exp_abs e) ->
  scoped_a_exp Σ' (open_exp_wrt_exp e (exp_var_f x)).
Proof.
  intros Σ Σ' e x Hrel He. apply (a_exp_scope_weaken Σ Σ') in He; auto.
  unfold scoped_a_exp in *. rewrite view_open_term. now apply annotations_open_term.
Qed.

Local Definition exchange_atoms (x y z : atom) :=
  if eq_var z x then y else if eq_var z y then x else z.

Local Lemma exchange_at_left : forall x y, exchange_atoms x y x = y.
Proof. unfold exchange_atoms. intros. destruct (eq_var x x); congruence. Qed.

Local Lemma exchange_involutive : forall x y z, exchange_atoms x y (exchange_atoms x y z) = z.
Proof.
  intros x y z. unfold exchange_atoms.
  destruct (eq_var z x) as [H|H]; subst.
  - destruct (eq_var y x), (eq_var y y); congruence.
  - destruct (eq_var z y) as [H1|H1]; subst.
    + destruct (eq_var x x); congruence.
    + destruct (eq_var z x), (eq_var z y); congruence.
Qed.

Local Lemma exchange_injective : forall x y u v, exchange_atoms x y u = exchange_atoms x y v -> u = v.
Proof.
  intros x y u v H. apply (f_equal (exchange_atoms x y)) in H.
  now rewrite !exchange_involutive in H.
Qed.

Local Lemma exchange_outside : forall x y z,
  z `notin` union (singleton x) (singleton y) -> exchange_atoms x y z = z.
Proof.
  intros. unfold exchange_atoms. destruct (eq_var z x), (eq_var z y); subst; try reflexivity; exfalso; fsetdec.
Qed.

Local Fixpoint term_names (e : exp) : atoms :=
  match e with
  | exp_var_f x => singleton x
  | exp_abs e | exp_tabs _ e | exp_tapp e _ | exp_anno e _ => term_names e
  | exp_app e1 e2 => union (term_names e1) (term_names e2)
  | _ => empty
  end.

Local Lemma ground_term_names : forall e f, term_names (ground_exp f e) = term_names e.
Proof.
  assert (Hview : forall e b, term_names (view_exp b e) = term_names e) by
    (induction e; intros; simpl; auto; f_equal; auto).
  assert (Hground : forall e f k, term_names (map_exp_names f (fun i _ => exp_var_b i) k e) = term_names e) by
    (induction e; intros; simpl; auto; f_equal; auto).
  intros. unfold ground_exp. now rewrite Hground, Hview.
Qed.

Local Lemma view_term_names : forall e b, term_names (view_exp b e) = term_names e.
Proof. induction e; intros; simpl; auto; f_equal; auto. Qed.

Local Lemma image_term_names : forall e f k,
  term_names (map_exp_names f (fun i _ => exp_var_b i) k e) = term_names e.
Proof. induction e; intros; simpl; auto; f_equal; auto. Qed.

Local Lemma rename_scoped_type_fixed : forall A P k r,
  scoped_type P k A -> (forall x, P x -> r x = x) -> rename_type r A = A.
Proof.
  intros A P k r HA Hr. unfold rename_type.
  rewrite (scoped_type_assignment_agreement A P k _ typ_var_f HA).
  - apply map_type_names_id.
  - intros x Hx. now rewrite Hr.
Qed.

Local Lemma rename_scoped_expression_fixed : forall e P k r,
  scoped_annotations P k e -> (forall x, P x -> r x = x) ->
  (forall x, x `in` term_names e -> r x = x) -> rename_expression r e = e.
Proof.
  induction e; intros P k r He HP Hr; simpl in *; try reflexivity.
  - f_equal. apply Hr. fsetdec.
  - f_equal. eauto.
  - f_equal; [apply (IHe1 P k)|apply (IHe2 P k)]; try tauto; intros; apply Hr; fsetdec.
  - destruct e; try contradiction. destruct He as (_ & He & HA).
    simpl in IHe, Hr. f_equal. apply (IHe P (S k)); tauto.
  - destruct He. f_equal; eauto using rename_scoped_type_fixed.
  - destruct He. f_equal; eauto using rename_scoped_type_fixed.
Qed.

Local Lemma rename_work_environment_fixed : forall E r,
  valid_env E -> (forall x, x `in` dom E -> r x = x) -> rename_environment r E = E.
Proof.
  induction E as [|[x []] E IH]; intros r HE Hr; simpl in *; auto.
  all: rewrite Hr by fsetdec.
  - f_equal. apply IH; [|intros; apply Hr; fsetdec]. destruct E as [|[y []] E]; simpl in *; tauto.
  - f_equal. apply IH; [tauto|intros; apply Hr; fsetdec].
  - destruct HE as (_ & HA & HE).
    rewrite (rename_scoped_type_fixed A (type_binding E) 0) by
      (try exact HA; intros y [Hy|Hy]; apply Hr; apply binds_In in Hy; fsetdec).
    f_equal. apply IH; [|intros; apply Hr; fsetdec]. destruct E as [|[y []] E]; simpl in *; tauto.
Qed.

Local Lemma swap_fresh_in_scope : forall E x y z,
  x `notin` dom E -> y `notin` dom E -> type_binding E z -> exchange_atoms x y z = z.
Proof.
  intros E x y z Hx Hy [Hz|Hz]; apply binds_In in Hz; apply exchange_outside; fsetdec.
Qed.

Local Lemma checking_at_fresh_term : forall E e A B x y,
  valid_env E -> valid_type E A -> valid_type E B -> scoped_annotations (type_binding E) 0 e ->
  x `notin` union (dom E) (term_names e) -> y `notin` union (dom E) (term_names e) ->
  typing_view (x ~ dbind_typ A ++ E) (term_open_view e x) typingmode__chk B ->
  typing_view (y ~ dbind_typ A ++ E) (term_open_view e y) typingmode__chk B.
Proof.
  intros E e A B x y HE HA HB He Hx Hy H.
  set (r := exchange_atoms x y).
  pose proof (typing_view_rename r (union (singleton x) (singleton y))
    (exchange_injective x y) (exchange_outside x y) _ _ _ _ H) as H'.
  change (typing_view ((r x,dbind_typ (rename_type r A)) :: rename_environment r E)
    (rename_expression r (term_open_view e x)) typingmode__chk (rename_type r B)) in H'.
  unfold term_open_view in H'. rewrite rename_term_open_at in H'.
  assert (Hfix : forall z, type_binding E z -> r z = z) by
    (intros z Hz; apply (swap_fresh_in_scope E x y z); try exact Hz; fsetdec).
  rewrite (rename_scoped_type_fixed _ _ _ _ HA Hfix), (rename_scoped_type_fixed _ _ _ _ HB Hfix) in H'.
  rewrite (rename_scoped_expression_fixed _ _ _ _ He Hfix) in H' by
    (intros z Hz; apply exchange_outside; fsetdec).
  rewrite rename_work_environment_fixed in H' by
    (try assumption; intros z Hz; apply exchange_outside; fsetdec).
  unfold r in H'. now rewrite exchange_at_left in H'.
Qed.

Local Lemma subtyping_at_fresh_type : forall E A B x y,
  valid_env E -> scoped_type (type_binding E) 1 A -> scoped_type (type_binding E) 1 B ->
  x `notin` dom E -> y `notin` dom E ->
  sub_view (x ~ dbind_stvar_empty ++ E) (instantiate_view 0 (typ_var_f x) A) (instantiate_view 0 (typ_var_f x) B) ->
  sub_view (y ~ dbind_stvar_empty ++ E) (instantiate_view 0 (typ_var_f y) A) (instantiate_view 0 (typ_var_f y) B).
Proof.
  intros E A B x y HE HA HB Hx Hy H.
  set (r := exchange_atoms x y).
  pose proof (sub_view_rename r (union (singleton x) (singleton y))
    (exchange_injective x y) (exchange_outside x y) _ _ _ H) as H'.
  rewrite !rename_type_instance in H'.
  change (sub_view ((r x,dbind_stvar_empty) :: rename_environment r E)
    (instantiate_view 0 (typ_var_f (r x)) (rename_type r A))
    (instantiate_view 0 (typ_var_f (r x)) (rename_type r B))) in H'.
  assert (Hfix : forall z, type_binding E z -> r z = z) by (intros z Hz; now apply (swap_fresh_in_scope E x y z)).
  rewrite (rename_scoped_type_fixed _ _ _ _ HA Hfix), (rename_scoped_type_fixed _ _ _ _ HB Hfix) in H'.
  rewrite rename_work_environment_fixed in H' by
    (try assumption; intros z Hz; apply exchange_outside; fsetdec).
  unfold r in H'. now rewrite exchange_at_left in H'.
Qed.

Local Lemma checking_at_fresh_type : forall E e A x y,
  valid_env E -> scoped_annotations (type_binding E) 1 e -> scoped_type (type_binding E) 1 A ->
  x `notin` union (dom E) (term_names e) -> y `notin` union (dom E) (term_names e) ->
  typing_view (x ~ dbind_tvar_empty ++ E) (instantiate_exp_view 0 (typ_var_f x) e) typingmode__chk (instantiate_view 0 (typ_var_f x) A) ->
  typing_view (y ~ dbind_tvar_empty ++ E) (instantiate_exp_view 0 (typ_var_f y) e) typingmode__chk (instantiate_view 0 (typ_var_f y) A).
Proof.
  intros E e A x y HE He HA Hx Hy H.
  set (r := exchange_atoms x y).
  pose proof (typing_view_rename r (union (singleton x) (singleton y))
    (exchange_injective x y) (exchange_outside x y) _ _ _ _ H) as H'.
  rewrite rename_expression_instance, rename_type_instance in H'.
  change (typing_view ((r x,dbind_tvar_empty) :: rename_environment r E)
    (instantiate_exp_view 0 (typ_var_f (r x)) (rename_expression r e))
    typingmode__chk (instantiate_view 0 (typ_var_f (r x)) (rename_type r A))) in H'.
  assert (Hfix : forall z, type_binding E z -> r z = z) by
    (intros z Hz; apply (swap_fresh_in_scope E x y z); try exact Hz; fsetdec).
  rewrite (rename_scoped_type_fixed _ _ _ _ HA Hfix) in H'.
  rewrite (rename_scoped_expression_fixed _ _ _ _ He Hfix) in H' by
    (intros z Hz; apply exchange_outside; fsetdec).
  rewrite rename_work_environment_fixed in H' by
    (try assumption; intros z Hz; apply exchange_outside; fsetdec).
  unfold r in H'. now rewrite exchange_at_left in H'.
Qed.

Local Definition no_name_payload (b : abind) : abind :=
  match b with abind_var_typ _ => abind_var_typ typ_unit | _ => b end.
Local Definition type_signature (Γ : aworklist) := map no_name_payload (awl_to_aenv Γ).

Local Lemma same_view_signature : forall Γ Δ, view_list Γ = view_list Δ -> type_signature Γ = type_signature Δ.
Proof.
  unfold view_list, type_signature. induction Γ as [|Γ IH x b|Γ IH w]; destruct Δ; simpl; intros H; try discriminate; auto.
  - inversion H. subst. f_equal; auto. destruct b, ab; simpl in *; congruence.
  - inversion H; auto.
Qed.

Local Lemma nonterm_binding_signature : forall E x b,
  (b = abind_tvar_empty \/ b = abind_stvar_empty \/ b = abind_etvar_empty) ->
  (binds x b (map no_name_payload E) <-> binds x b E).
Proof.
  induction E as [|[y c] E IH]; intros x b Hb; simpl; [reflexivity|].
  specialize (IH x b Hb). destruct Hb as [-> | [-> | ->]];
    destruct c; unfold binds in *; simpl in *; intuition congruence.
Qed.

Local Lemma same_signature_type_inclusion : forall Γ Δ,
  type_signature Γ = type_signature Δ -> includes_type_names (awl_to_aenv Γ) (awl_to_aenv Δ).
Proof.
  unfold type_signature, includes_type_names, algorithmic_type_names.
  intros Γ Δ Heq x [H|[H|H]].
  all: match type of H with
  | binds ?z ?b _ =>
    apply (nonterm_binding_signature (awl_to_aenv Γ) z b ltac:(tauto)) in H;
    rewrite Heq in H;
    apply (nonterm_binding_signature (awl_to_aenv Δ) z b ltac:(tauto)) in H; tauto
  end.
Qed.

Local Lemma same_signature_no_rigids : forall Γ Δ,
  type_signature Γ = type_signature Δ ->
  no_rigid_bindings (awl_to_aenv Γ) <-> no_rigid_bindings (awl_to_aenv Δ).
Proof.
  unfold type_signature, no_rigid_bindings. intros Γ Δ H.
  split; intros Hnr x Hbind; apply (Hnr x);
    apply (nonterm_binding_signature _ x abind_stvar_empty ltac:(tauto));
    [rewrite H|rewrite <- H];
    now apply (nonterm_binding_signature _ x abind_stvar_empty ltac:(tauto)).
Qed.

Local Lemma same_signature_domain : forall Γ Δ,
  type_signature Γ = type_signature Δ ->
  dom (awl_to_aenv Γ) [=] dom (awl_to_aenv Δ).
Proof.
  unfold type_signature. intros Γ Δ H.
  pose proof (dom_map _ _ no_name_payload (awl_to_aenv Γ)) as H1.
  pose proof (dom_map _ _ no_name_payload (awl_to_aenv Δ)) as H2.
  rewrite H in H1. fsetdec.
Qed.

Local Lemma continuation_view_scope :
  (forall c c' Σ, map_conts (view_typ nil) (view_exp nil) c = map_conts (view_typ nil) (view_exp nil) c' ->
    (scoped_single Σ c <-> scoped_single Σ c')) /\
  (forall d d' Σ, map_contd (view_typ nil) (view_exp nil) d = map_contd (view_typ nil) (view_exp nil) d' ->
    (scoped_double Σ d <-> scoped_double Σ d')).
Proof.
  apply cont_ind; intros until Σ; intro Heq;
    match type of Heq with _ = map_conts _ _ ?c => destruct c | _ = map_contd _ _ ?c => destruct c end;
    simpl in *; try discriminate;
    unfold scoped_a_type, scoped_a_exp in *;
    injection Heq; intros;
    repeat match goal with
    | IH : forall _ _, ?p -> _ <-> _, E : ?p |- _ => specialize (IH _ _ E)
    end;
    try solve [intuition congruence];
    try solve [match goal with IH : forall _ _, _ -> _ <-> _ |- _ => erewrite IH by eassumption end; intuition congruence].
Qed.

Local Lemma work_view_scope : forall w w' Σ,
  map_work (view_typ nil) (view_exp nil) w = map_work (view_typ nil) (view_exp nil) w' ->
  (scope_work Σ w <-> scope_work Σ w').
Proof.
  destruct continuation_view_scope as [Hs Hd]. destruct w, w'; intros Σ H; simpl in *; try discriminate;
    unfold scoped_a_type, scoped_a_exp in *; injection H; intros;
    try (erewrite Hs by eassumption); try (erewrite Hd by eassumption);
    intuition congruence.
Qed.

Local Lemma scope_same_worklist_view : forall Γ Δ, view_list Γ = view_list Δ ->
  (scoped_worklist Γ <-> scoped_worklist Δ).
Proof.
  unfold view_list. induction Γ as [|Γ IH x b|Γ IH w]; destruct Δ; simpl; intros H; try discriminate; try tauto.
  - injection H as HΓ Hx Hb; subst X.
    pose proof (same_view_signature Γ Δ HΓ) as HS.
    pose proof (same_signature_domain _ _ HS) as Hd.
    pose proof (same_signature_no_rigids _ _ HS) as Hr.
    assert (Hf : x `notin` dom (awl_to_aenv Γ) <-> x `notin` dom (awl_to_aenv Δ)) by fsetdec.
    rewrite Hf, (IH _ HΓ).
    destruct b, ab; simpl in *; try discriminate; try tauto.
    injection Hb as Htype. unfold scoped_a_type. rewrite Htype, Hr.
    assert (Htyp : forall B, scoped_a_type (awl_to_aenv Γ) B <-> scoped_a_type (awl_to_aenv Δ) B)
      by (intro B; split; intro Hs; [apply (a_type_scope_weaken (awl_to_aenv Γ))|apply (a_type_scope_weaken (awl_to_aenv Δ))]; try exact Hs; apply same_signature_type_inclusion; auto).
    pose proof (Htyp A0) as HPayload. unfold scoped_a_type in HPayload. tauto.
  - injection H as HΓ Hw. rewrite (IH _ HΓ).
    pose proof (same_view_signature Γ Δ HΓ) as HS.
    pose proof (same_signature_no_rigids _ _ HS) as Hr.
    assert (Heq : forall v, scope_work (awl_to_aenv Γ) v <-> scope_work (awl_to_aenv Δ) v)
      by (intro v; split; intro Hs; [apply (work_scope_weaken v (awl_to_aenv Γ))|apply (work_scope_weaken v (awl_to_aenv Δ))]; try exact Hs; apply same_signature_type_inclusion; auto).
    rewrite Heq, (work_view_scope _ _ _ Hw).
    destruct w,w0; simpl in Hw; try discriminate; tauto.
Qed.

Local Lemma map_continuation_compose : forall t u e v,
  (forall cs, map_conts t e (map_conts u v cs) =
    map_conts (fun A => t (u A)) (fun x => e (v x)) cs) /\
  (forall cd, map_contd t e (map_contd u v cd) =
    map_contd (fun A => t (u A)) (fun x => e (v x)) cd).
Proof. intros. apply cont_ind; intros; simpl; congruence. Qed.

Local Lemma ground_work_via_view : forall f w,
  map_work (ground_type f) (ground_exp f) w =
  map_work (type_image f) (expression_image f) (map_work (view_typ nil) (view_exp nil) w).
Proof.
  intros. destruct (map_continuation_compose (type_image f) (view_typ nil) (expression_image f) (view_exp nil)) as [Hs Hd].
  destruct w; simpl; rewrite ?Hs, ?Hd; reflexivity.
Qed.

Local Lemma model_same_worklist_view : forall Γ Δ f,
  view_list Γ = view_list Δ ->
  chosen_environment f Γ = chosen_environment f Δ /\ (chosen_solution f Γ <-> chosen_solution f Δ).
Proof.
  unfold view_list. induction Γ as [|Γ IH x b|Γ IH w]; destruct Δ; simpl; intros f H; try discriminate; try tauto.
  - injection H as HΓ Hx Hb; subst X. destruct (IH _ f HΓ) as [Heq Hsol].
    destruct b, ab; simpl in *; try discriminate;
      rewrite ?Heq, ?Hsol; try tauto.
    injection Hb as Htype. unfold ground_type. rewrite Htype. tauto.
  - injection H as HΓ Hw. destruct (IH _ f HΓ) as [Heq Hsol].
    rewrite !ground_work_via_view, Hw, Heq, Hsol. tauto.
Qed.

Local Lemma context_head_weaken : forall E x b,
  includes_type_names E ((x,b)::E).
Proof.
  intros E x b y. unfold algorithmic_type_names. intros [H|[H|H]]; eauto using binds_cons_3.
Qed.

Local Lemma no_rigids_head : forall E x b,
  b <> abind_stvar_empty -> no_rigid_bindings E -> no_rigid_bindings ((x,b)::E).
Proof.
  intros E x b Hneq Hno y H.
  apply binds_cons_1 in H as [[_ Heq]|H]; [congruence|exact (Hno y H)].
Qed.

Local Lemma head_type_binding : forall E X b, 
  (b = abind_tvar_empty \/ b = abind_stvar_empty \/ b = abind_etvar_empty) ->
  scoped_a_type ((X,b)::E) (typ_var_f X).
Proof.
  intros E X b Hb. cbn [scoped_a_type view_typ binding_position scoped_type].
  unfold algorithmic_type_names. destruct Hb as [-> | [-> | ->]]; eauto using binds_cons_2.
Qed.

Local Lemma chosen_term_binding : forall Γ f x A,
  binds x (abind_var_typ A) (awl_to_aenv Γ) ->
  binds x (dbind_typ (ground_type f A)) (chosen_environment f Γ).
Proof.
  induction Γ as [|Γ IH y b|Γ IH w]; intros f x A H; simpl in *; auto.
  apply binds_cons_1 in H as [[Heq Htag]|H].
  - subst. simpl. auto using binds_cons_2.
  - destruct b; simpl; eauto using binds_cons_3.
Qed.

Local Lemma scoped_term_binding : forall Γ x A,
  scoped_worklist Γ -> binds x (abind_var_typ A) (awl_to_aenv Γ) ->
  scoped_a_type (awl_to_aenv Γ) A.
Proof.
  induction Γ as [|Γ IH y b|Γ IH w]; intros x A Hsc H; simpl in *; try contradiction.
  - apply binds_cons_1 in H as [[Heq Htag]|H].
    + subst. eapply a_type_scope_weaken; [apply context_head_weaken|tauto].
    + eapply a_type_scope_weaken; [apply context_head_weaken|]. apply (IH x); tauto.
  - apply (IH x); tauto.
Qed.

Local Lemma mono_weak_view : forall E A, d_mono_typ E A -> weak_view E A.
Proof. intros E A H. induction H; simpl; auto. Qed.

Local Lemma chosen_weak_view : forall Γ f A,
  chosen_solution f Γ -> a_wneq_all (awl_to_aenv Γ) A ->
  weak_view (chosen_environment f Γ) (ground_type f A).
Proof.
  intros Γ f A Hsol H. remember (awl_to_aenv Γ) as Σ eqn:HE.
  induction H; subst; cbn [ground_type view_typ binding_position map_type_names weak_view]; auto.
  - destruct (chosen_atomic_solution Γ f X Hsol) as (Ht & _ & _). destruct (Ht H) as [-> Hx]. exact Hx.
  - destruct (chosen_atomic_solution Γ f X Hsol) as (_ & _ & He). now apply mono_weak_view, He.
Qed.

Local Lemma mono_sub_view_refl : forall E T, valid_env E -> d_mono_typ E T -> sub_view E T T.
Proof.
  intros E T HE H. induction H; eauto using subv_arrow, subv_unit.
  apply subv_var; auto. unfold valid_type, type_binding. simpl. auto.
Qed.

Local Lemma chosen_var_refl : forall Γ f X, scoped_worklist Γ -> chosen_solution f Γ ->
  scoped_a_type (awl_to_aenv Γ) (typ_var_f X) -> sub_view (chosen_environment f Γ) (f X) (f X).
Proof.
  intros Γ f X Hsc Hsol HX. pose proof (chosen_valid_env Γ f Hsc Hsol) as HE.
  cbn [scoped_a_type view_typ binding_position scoped_type] in HX.
  destruct (chosen_atomic_solution Γ f X Hsol) as (Ht & Hs & He).
  destruct HX as [HX|[HX|HX]].
  - destruct (Ht HX) as [-> H]. apply subv_var; auto. simpl. now left.
  - destruct (Hs HX) as [-> H]. apply subv_var; auto. simpl. now right.
  - apply mono_sub_view_refl; auto.
Qed.

Local Lemma weak_mono_fresh_assignment : forall A Σ f X T,
  a_mono_typ Σ A -> X `notin` ftvar_in_typ A ->
  ground_type (assign_type f X T) A = ground_type f A.
Proof.
  intros A Σ f X T H. induction H; simpl; intros Hnot; try reflexivity.
  - change (assign_type f X T X0 = f X0). unfold assign_type. destruct (@eq_dec atom _ X0 X); subst; try reflexivity; exfalso; fsetdec.
  - change (assign_type f X T X0 = f X0). unfold assign_type. destruct (@eq_dec atom _ X0 X); subst; try reflexivity; exfalso; fsetdec.
  - change (typ_arrow (ground_type (assign_type f X T) A1) (ground_type (assign_type f X T) A2) = typ_arrow (ground_type f A1) (ground_type f A2)).
    f_equal; [apply IHa_mono_typ1|apply IHa_mono_typ2]; fsetdec.
Qed.

Local Lemma split_solution_build : forall Γ X A P S,
  aworklist_subst Γ X A P S -> scoped_worklist Γ ->
  X `notin` ftvar_in_typ A -> a_mono_typ (awl_to_aenv Γ) A ->
  (scoped_worklist (awl_app (subst_typ_in_aworklist A X S) P) ->
    exists f, chosen_solution f (awl_app (subst_typ_in_aworklist A X S) P)) ->
  exists f, chosen_solution f Γ /\ f X = ground_type f A.
Proof.
  intros Γ X A P S Hsplit Hsc Hfresh Hmono IH.
  pose proof (algorithmic_substitution_preserves_scope _ _ _ _ _ Hsplit Hsc Hfresh Hmono) as Hout.
  destruct (IH Hout) as [f Hsol].
  pose proof (scope_prefix _ _ Hout) as HP.
  pose proof (chosen_solution_suffix _ _ _ Hsol) as HS.
  pose proof (split_base_mono _ _ _ _ _ Hsplit Hfresh Hmono) as HA.
  pose proof (mono_grade_assignment P f A HA HS) as Hv.
  assert (Hclean : no_exterior A) by (eapply scoped_implies_clean; apply monotype_is_scoped; exact HA).
  destruct (substitution_solution_back _ _ _ _ _ Hsplit (scoped_worklist_uniq _ Hsc) HP Hclean f Hv Hsol) as [_ Hg].
  exists (assign_type f X (ground_type f A)). split; auto.
  rewrite (weak_mono_fresh_assignment _ _ _ _ _ Hmono Hfresh).
  unfold assign_type. destruct (@eq_dec atom _ X X); congruence.
Qed.

Local Lemma alias_arrow_split : forall Γ X X1 X2,
  scoped_worklist Γ -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  binds X1 abind_etvar_empty (awl_to_aenv Γ) -> binds X2 abind_etvar_empty (awl_to_aenv Γ) ->
  exists P S, aworklist_subst Γ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) P S.
Proof.
  intros Γ X X1 X2 Hsc HX H1 H2.
  pose proof (scoped_worklist_uniq _ Hsc) as Huniq.
  destruct (split_at_existential _ _ Huniq HX) as (P & S & Heq & HS).
  rewrite Heq. apply worklist_split_exists; [exact HS|].
  apply no_rigid_crossing_lookup. intros y Hy Hin.
  assert (Hrig : binds y abind_tvar_empty (awl_to_aenv Γ) \/ binds y abind_stvar_empty (awl_to_aenv Γ)).
  { rewrite Heq, awl_env_app. destruct Hy; eauto using binds_app_2. }
  simpl in Hin. apply AtomSetFacts.union_iff in Hin as [Hin|Hin];
    [assert (y = X1) by fsetdec|assert (y = X2) by fsetdec]; subst y;
    destruct Hrig as [Hr|Hr];
    try solve [pose proof (binds_unique _ _ _ _ _ Hr H1 Huniq); discriminate |
               pose proof (binds_unique _ _ _ _ _ Hr H2 Huniq); discriminate].
Qed.

Local Lemma chosen_type_body_scope : forall Γ f b A,
  chosen_solution f Γ -> scoped_a_type (awl_to_aenv Γ) (typ_all b A) ->
  scoped_type (type_binding (chosen_environment f Γ)) 1 (type_image f (view_typ (b :: nil) A)).
Proof.
  intros Γ f b A Hsol HA. destruct HA as [_ HA].
  apply (scope_after_assignment _ (algorithmic_type_names (awl_to_aenv Γ))); [|exact HA].
  intros x Hx. exact (chosen_name_scope Γ f x Hsol Hx).
Qed.

Local Lemma chosen_tabs_body_scope : forall Γ f b e A,
  chosen_solution f Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_tabs b (exp_anno e A)) ->
  scoped_annotations (type_binding (chosen_environment f Γ)) 1
    (expression_image f (view_exp (b :: nil) e)).
Proof.
  intros Γ f b e A Hsol HA. destruct HA as (_ & He & _).
  apply (annotations_after_assignment _ (algorithmic_type_names (awl_to_aenv Γ))); [|exact He].
  intros x Hx. exact (chosen_name_scope Γ f x Hsol Hx).
Qed.

Local Lemma chosen_lambda_body_scope : forall Γ f e,
  chosen_solution f Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_abs e) ->
  scoped_annotations (type_binding (chosen_environment f Γ)) 0 (ground_exp f e).
Proof.
  intros Γ f e Hsol He.
  apply (annotations_after_assignment _ (algorithmic_type_names (awl_to_aenv Γ))); [|exact He].
  intros x Hx. exact (chosen_name_scope Γ f x Hsol Hx).
Qed.

Local Lemma chosen_fresh : forall Γ f x,
  x `notin` dom (awl_to_aenv Γ) -> x `notin` dom (chosen_environment f Γ).
Proof. intros Γ f x H Hx. apply H. eauto using chosen_domain. Qed.

Local Lemma solution_sub_all_left : forall Γ f b A B X,
  scoped_a_type (awl_to_aenv Γ) (typ_all b A) ->
  a_wneq_all (awl_to_aenv Γ) B ->
  chosen_solution f (work_sub (open_typ_wrt_typ b A (typ_var_f X)) B ⫤ᵃ X ~ᵃ ⬒ ;ᵃ Γ) ->
  chosen_solution f (work_sub (typ_all b A) B ⫤ᵃ Γ).
Proof.
  intros Γ f b A B X HA HB HS. simpl in HS |- *.
  destruct HS as (Hsub & Hmono & HS). split; auto.
  change (sub_view (chosen_environment f Γ) (typ_all binder_label (type_image f (view_typ (b :: nil) A))) (ground_type f B)).
  eapply subv_all_left with (T := f X); auto using chosen_weak_view.
  - destruct HA as [Hstrong _]. now apply strong_view_map.
  - pose proof (ground_open_typ (X ~ᵃ ⬒ ;ᵃ Γ) f b A (typ_var_f X)
      (conj Hmono HS) (a_type_scope_weaken _ _ _ (context_head_weaken _ _ _) HA) I) as Heq.
    change (sub_view (chosen_environment f Γ) (ground_type f (open_typ_wrt_typ b A (typ_var_f X))) (ground_type f B)) in Hsub.
    rewrite Heq in Hsub. exact Hsub.
Qed.

Local Lemma solution_sub_all : forall Γ f a b A B X,
  scoped_worklist Γ -> scoped_a_type (awl_to_aenv Γ) (typ_all a A) ->
  scoped_a_type (awl_to_aenv Γ) (typ_all b B) -> X `notin` dom (awl_to_aenv Γ) ->
  chosen_solution f (work_sub (open_typ_wrt_typ a A (typ_var_f X)) (open_typ_wrt_typ b B (typ_var_f X)) ⫤ᵃ X ~ᵃ ■ ;ᵃ Γ) ->
  chosen_solution f (work_sub (typ_all a A) (typ_all b B) ⫤ᵃ Γ).
Proof.
  intros Γ f a b A B X Hsc HA HB HX HS. simpl in HS |- *.
  destruct HS as (Hsub & Hr & HS). split; auto.
  change (sub_view (chosen_environment f Γ) (typ_all binder_label (type_image f (view_typ (a :: nil) A)))
    (typ_all binder_label (type_image f (view_typ (b :: nil) B)))).
  eapply subv_all with (L := dom (chosen_environment f Γ)).
  - destruct HA as [Hstrong _]. now apply strong_view_map.
  - destruct HB as [Hstrong _]. now apply strong_view_map.
  - intros Y HY. eapply subtyping_at_fresh_type with (x := X);
      eauto using chosen_valid_env, chosen_type_body_scope, chosen_fresh.
    assert (HS' : chosen_solution f (X ~ᵃ ■ ;ᵃ Γ)) by (split; assumption).
    rewrite (ground_open_typ _ _ _ _ (typ_var_f X) HS' (a_type_scope_weaken _ _ _ (context_head_weaken _ _ _) HA) I),
            (ground_open_typ _ _ _ _ (typ_var_f X) HS' (a_type_scope_weaken _ _ _ (context_head_weaken _ _ _) HB) I) in Hsub.
    change (f X = typ_var_f X) in Hr. cbn [ground_type view_typ binding_position map_type_names] in Hsub. now rewrite Hr in Hsub.
Qed.

Local Lemma lambda_premise_from_one_name : forall Γ f e A B x,
  scoped_worklist Γ -> chosen_solution f Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_abs e) ->
  valid_type (chosen_environment f Γ) A -> valid_type (chosen_environment f Γ) B ->
  x `notin` union (dom (awl_to_aenv Γ)) (term_names e) ->
  typing_view (x ~ dbind_typ A ++ chosen_environment f Γ) (term_open_view (ground_exp f e) x) typingmode__chk B ->
  forall y, y `notin` union (dom (chosen_environment f Γ)) (term_names (ground_exp f e)) ->
  typing_view (y ~ dbind_typ A ++ chosen_environment f Γ) (term_open_view (ground_exp f e) y) typingmode__chk B.
Proof.
  intros Γ f e A B x Hsc HS He HA HB Hx Hbody y Hy.
  eapply checking_at_fresh_term with (x := x);
    eauto using chosen_valid_env, chosen_lambda_body_scope.
  rewrite ground_term_names. pose proof (chosen_fresh Γ f x ltac:(fsetdec)). fsetdec.
Qed.

Local Lemma solution_check_lambda_arrow : forall Γ f e A B x,
  scoped_worklist Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_abs e) ->
  scoped_a_type (awl_to_aenv Γ) A -> scoped_a_type (awl_to_aenv Γ) B ->
  x `notin` union (dom (awl_to_aenv Γ)) (term_names e) ->
  chosen_solution f (work_check (open_exp_wrt_exp e (exp_var_f x)) B ⫤ᵃ x ~ᵃ A ;ᵃ Γ) ->
  chosen_solution f (work_check (exp_abs e) (typ_arrow A B) ⫤ᵃ Γ).
Proof.
  intros Γ f e A B x Hsc He HA HB Hx HS. simpl in HS |- *.
  destruct HS as [Hbody HS]. rewrite ground_term_open in Hbody.
  split; auto. rewrite ground_exp_abs. eapply tv_abs with (L := union (dom (chosen_environment f Γ)) (term_names (ground_exp f e))).
  - eapply chosen_type_scope; eauto.
  - eapply lambda_premise_from_one_name; eauto using chosen_type_scope.
Qed.

Local Lemma solution_check_lambda_top : forall Γ f e x,
  scoped_worklist Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_abs e) ->
  x `notin` union (dom (awl_to_aenv Γ)) (term_names e) ->
  chosen_solution f (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top ⫤ᵃ x ~ᵃ typ_bot ;ᵃ Γ) ->
  chosen_solution f (work_check (exp_abs e) typ_top ⫤ᵃ Γ).
Proof.
  intros Γ f e x Hsc He Hx HS. simpl in HS |- *.
  destruct HS as [Hbody HS]. rewrite ground_term_open in Hbody.
  split; auto. rewrite ground_exp_abs. eapply tv_abs_top with (L := union (dom (chosen_environment f Γ)) (term_names (ground_exp f e))).
  eapply lambda_premise_from_one_name; eauto; exact I.
Qed.

Local Lemma solution_infer_tabs : forall Γ f b e A cs X,
  scoped_worklist Γ ->
  scoped_a_exp (awl_to_aenv Γ) (exp_tabs b (exp_anno e A)) ->
  X `notin` union (dom (awl_to_aenv Γ)) (term_names e) ->
  chosen_solution f (work_check (open_exp_wrt_typ b e (typ_var_f X)) (open_typ_wrt_typ b A (typ_var_f X))
    ⫤ᵃ X ~ᵃ □ ;ᵃ work_applys cs (typ_all b A) ⫤ᵃ Γ) ->
  chosen_solution f (work_infer (exp_tabs b (exp_anno e A)) cs ⫤ᵃ Γ).
Proof.
  intros Γ f b e A cs X Hsc He HX HS. simpl in HS |- *.
  destruct HS as (Hbody & Hr & Hcs & HS).
  assert (HA : scoped_a_type (awl_to_aenv Γ) (typ_all b A)) by (destruct He as (Hstr & _ & Hty); split; assumption).
  split; auto. exists (ground_type f (typ_all b A)). split; auto.
  change (typing_view (chosen_environment f Γ) (exp_tabs binder_label (exp_anno
     (expression_image f (view_exp (b :: nil) e)) (type_image f (view_typ (b :: nil) A))))
     typingmode__inf (typ_all binder_label (type_image f (view_typ (b :: nil) A)))).
  eapply tv_tabs with (L := union (dom (chosen_environment f Γ)) (term_names (expression_image f (view_exp (b :: nil) e)))).
  - destruct HA as [Hstrong _]. now apply strong_view_map.
  - intros Y HY. eapply checking_at_fresh_type with (x := X);
      eauto using chosen_valid_env, chosen_tabs_body_scope, chosen_type_body_scope.
    + unfold expression_image. rewrite image_term_names, view_term_names.
      pose proof (chosen_fresh Γ f X ltac:(fsetdec)). fsetdec.
    + assert (HS' : chosen_solution f (X ~ᵃ □ ;ᵃ Γ)) by (split; assumption).
      rewrite (ground_open_tabs _ _ _ _ _ (typ_var_f X) HS' (a_exp_scope_weaken _ _ _ (context_head_weaken _ _ _) He) I),
              (ground_open_typ _ _ _ _ (typ_var_f X) HS' (a_type_scope_weaken _ _ _ (context_head_weaken _ _ _) HA) I) in Hbody.
      cbn [ground_type view_typ binding_position map_type_names] in Hbody. now rewrite Hr in Hbody.
Qed.

Local Lemma solution_match_all : forall Γ f b A cd X,
  scoped_worklist Γ -> scoped_a_type (awl_to_aenv Γ) (typ_all b A) ->
  chosen_solution f (work_infabs (open_typ_wrt_typ b A (typ_var_f X)) cd ⫤ᵃ X ~ᵃ ⬒ ;ᵃ Γ) ->
  chosen_solution f (work_infabs (typ_all b A) cd ⫤ᵃ Γ).
Proof.
  intros Γ f b A cd X Hsc HA HS. simpl in HS |- *.
  destruct HS as ((B & C & Habs & Hcont) & Hmono & HS).
  split; auto. exists B, C. split; auto.
  change (abs_view (chosen_environment f Γ) (typ_all binder_label (type_image f (view_typ (b :: nil) A))) B C).
  apply absv_all with (T := f X); auto.
  - exact (chosen_type_scope Γ f (typ_all b A) HS HA).
  - pose proof (ground_open_typ (X ~ᵃ ⬒ ;ᵃ Γ) f b A (typ_var_f X)
      (conj Hmono HS) (a_type_scope_weaken _ _ _ (context_head_weaken _ _ _) HA) I) as Heq.
    now rewrite Heq in Habs.
Qed.

Local Lemma solution_add_binding : forall Γ x b f,
  scoped_worklist Γ -> x `notin` dom (awl_to_aenv Γ) -> chosen_solution f Γ ->
  exists g, chosen_solution g (x ~ᵃ b ; Γ).
Proof.
  intros Γ x b f Hsc Hfresh HS.
  set (V := match b with abind_etvar_empty => typ_unit | _ => typ_var_f x end).
  set (g := assign_type f x V).
  assert (Hg : forall y, y `in` dom (awl_to_aenv Γ) -> f y = g y).
  { intros y Hy. unfold g, assign_type. destruct (@eq_dec atom _ y x); subst; tauto. }
  destruct (chosen_assignment_agreement _ _ _ Hsc Hg) as [_ Hmodel]. apply Hmodel in HS.
  exists g. assert (Heq : g x = V) by (unfold g, assign_type; destruct (@eq_dec atom _ x x); congruence).
  destruct b; simpl; rewrite ?Heq; simpl in V; auto using d_mono_typ__unit.
Qed.

Local Lemma lambda_from_scoped_body : forall Γ f e A B x,
  scoped_worklist Γ -> chosen_solution f Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_abs e) ->
  x `notin` union (dom (awl_to_aenv Γ)) (term_names e) ->
  d_mono_typ (chosen_environment f Γ) A -> d_mono_typ (chosen_environment f Γ) B ->
  typing_view (x ~ dbind_typ A ++ chosen_environment f Γ) (ground_exp f (open_exp_wrt_exp e (exp_var_f x))) typingmode__chk B ->
  typing_view (chosen_environment f Γ) (ground_exp f (exp_abs e)) typingmode__chk (typ_arrow A B) /\
  typing_view (chosen_environment f Γ) (ground_exp f (exp_abs e)) typingmode__inf (typ_arrow A B).
Proof.
  intros Γ f e A B x Hsc HS He Hx HA HB Hbody.
  rewrite ground_term_open in Hbody.
  pose proof (lambda_premise_from_one_name _ _ _ _ _ _ Hsc HS He (mono_type_valid _ _ HA) (mono_type_valid _ _ HB) Hx Hbody) as Hprem.
  rewrite ground_exp_abs. split.
  - eapply tv_abs; eauto using mono_type_valid.
  - eapply tv_abs_mono; eauto using d_mono_typ__arrow.
Qed.

Local Lemma type_scope_head_two : forall Σ x y A,
  scoped_a_type Σ A -> scoped_a_type ((y,abind_etvar_empty)::(x,abind_etvar_empty)::Σ) A.
Proof. intros. eapply a_type_scope_weaken; [apply context_head_weaken |]. eapply a_type_scope_weaken; [apply context_head_weaken | exact H]. Qed.

Local Lemma exp_scope_head_two : forall Σ x y e,
  scoped_a_exp Σ e -> scoped_a_exp ((y,abind_etvar_empty)::(x,abind_etvar_empty)::Σ) e.
Proof. intros. eapply a_exp_scope_weaken; [apply context_head_weaken |]. eapply a_exp_scope_weaken; [apply context_head_weaken | exact H]. Qed.

Local Lemma scope_first_fresh_type : forall Σ x y,
  scoped_a_type ((y,abind_etvar_empty)::(x,abind_etvar_empty)::Σ) (typ_var_f x).
Proof. intros. eapply a_type_scope_weaken; [apply context_head_weaken|]. apply head_type_binding. tauto. Qed.

Local Lemma scope_second_fresh_type : forall Σ x y,
  scoped_a_type ((y,abind_etvar_empty)::(x,abind_etvar_empty)::Σ) (typ_var_f y).
Proof. intros. apply head_type_binding. tauto. Qed.

Local Lemma scope_fresh_arrow : forall Σ x y,
  scoped_a_type ((y,abind_etvar_empty)::(x,abind_etvar_empty)::Σ) (typ_arrow (typ_var_f x) (typ_var_f y)).
Proof. intros. exact (conj (scope_first_fresh_type Σ x y) (scope_second_fresh_type Σ x y)). Qed.

Local Lemma no_rigid_two_fresh : forall Σ x y,
  no_rigid_bindings Σ -> no_rigid_bindings ((y,abind_etvar_empty)::(x,abind_etvar_empty)::Σ).
Proof. intros. apply no_rigids_head; [discriminate|]. now apply no_rigids_head. Qed.

Local Lemma scope_two_fresh : forall Γ x y,
  scoped_worklist Γ -> x `notin` dom (awl_to_aenv Γ) ->
  y `notin` union (dom (awl_to_aenv Γ)) (singleton x) ->
  scoped_worklist (y ~ᵃ ⬒ ;ᵃ x ~ᵃ ⬒ ;ᵃ Γ).
Proof. intros. simpl. repeat split; auto; fsetdec. Qed.

Local Lemma weaken_scoped_conts : forall c E x b,
  scoped_single E c -> scoped_single ((x,b)::E) c.
Proof. intros. eapply (proj1 continuation_scope_weaken); eauto using context_head_weaken. Qed.
Local Lemma weaken_scoped_contd : forall c E x b,
  scoped_double E c -> scoped_double ((x,b)::E) c.
Proof. intros. eapply (proj2 continuation_scope_weaken); eauto using context_head_weaken. Qed.

Local Lemma split_fresh_arrow_solution : forall W X X1 X2,
  scoped_worklist W -> binds X abind_etvar_empty (awl_to_aenv W) ->
  binds X1 abind_etvar_empty (awl_to_aenv W) -> binds X2 abind_etvar_empty (awl_to_aenv W) ->
  X <> X1 -> X <> X2 ->
  (forall P S, aworklist_subst W X (typ_arrow (typ_var_f X1) (typ_var_f X2)) P S ->
    scoped_worklist (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X S) P) ->
    exists f, chosen_solution f (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X S) P)) ->
  exists f, chosen_solution f W /\ f X = typ_arrow (f X1) (f X2).
Proof.
  intros W X X1 X2 Hsc HX H1 H2 Hd1 Hd2 IH.
  destruct (alias_arrow_split _ _ _ _ Hsc HX H1 H2) as (P & S & Hsplit).
  change (exists f, chosen_solution f W /\ f X = ground_type f (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  eapply split_solution_build; eauto using a_mono_typ__arrow, a_mono_typ__etvar.
Qed.

Local Lemma image_typ_arrow : forall f A B, ground_type f (typ_arrow A B) = typ_arrow (ground_type f A) (ground_type f B).
Proof. reflexivity. Qed.

Local Lemma image_typ_intersection : forall f A B, ground_type f (typ_intersection A B) = typ_intersection (ground_type f A) (ground_type f B).
Proof. reflexivity. Qed.

Local Lemma image_typ_union : forall f A B, ground_type f (typ_union A B) = typ_union (ground_type f A) (ground_type f B).
Proof. reflexivity. Qed.

Local Lemma image_typ_var_f : forall f X, ground_type f (typ_var_f X) = f X.
Proof. reflexivity. Qed.

Local Lemma image_typ_top : forall f , ground_type f typ_top = typ_top.
Proof. reflexivity. Qed.

Local Lemma image_typ_bot : forall f , ground_type f typ_bot = typ_bot.
Proof. reflexivity. Qed.

Local Lemma image_typ_unit : forall f , ground_type f typ_unit = typ_unit.
Proof. reflexivity. Qed.

Local Lemma image_exp_abs : forall f e, ground_exp f (exp_abs e) = exp_abs (ground_exp f e).
Proof. apply ground_exp_abs. Qed.

Local Lemma image_exp_app : forall f e e0, ground_exp f (exp_app e e0) = exp_app (ground_exp f e) (ground_exp f e0).
Proof. reflexivity. Qed.

Local Lemma image_exp_anno : forall f e A, ground_exp f (exp_anno e A) = exp_anno (ground_exp f e) (ground_type f A).
Proof. reflexivity. Qed.

Local Lemma image_exp_tapp : forall f e A, ground_exp f (exp_tapp e A) = exp_tapp (ground_exp f e) (ground_type f A).
Proof. reflexivity. Qed.

Local Lemma image_exp_var_f : forall f x, ground_exp f (exp_var_f x) = exp_var_f x.
Proof. reflexivity. Qed.

Local Lemma image_exp_unit : forall f , ground_exp f exp_unit = exp_unit.
Proof. reflexivity. Qed.

Local Ltac simplify_shapes :=
  rewrite ?image_typ_arrow, ?image_typ_intersection, ?image_typ_union, ?image_typ_var_f, ?image_typ_top, ?image_typ_bot, ?image_typ_unit, ?image_exp_abs, ?image_exp_app, ?image_exp_anno, ?image_exp_tapp, ?image_exp_var_f, ?image_exp_unit in *;
  repeat match goal with
  | H : scoped_a_type ?E (typ_arrow ?A ?B) |- _ =>
    change (scoped_a_type E A /\ scoped_a_type E B) in H; destruct H
  | H : scoped_a_type ?E (typ_intersection ?A ?B) |- _ =>
    change (scoped_a_type E A /\ scoped_a_type E B) in H; destruct H
  | H : scoped_a_type ?E (typ_union ?A ?B) |- _ =>
    change (scoped_a_type E A /\ scoped_a_type E B) in H; destruct H
  | H : scoped_a_exp ?E (exp_anno ?e ?A) |- _ =>
    change (scoped_a_exp E e /\ scoped_a_type E A) in H; destruct H
  | H : scoped_a_exp ?E (exp_tapp ?e ?A) |- _ =>
    change (scoped_a_exp E e /\ scoped_a_type E A) in H; destruct H
  end.

Local Ltac split_context_conjunctions :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Local Ltac scoped_logic :=
  cbn [scoped_worklist scope_work scoped_single scoped_double awl_to_aenv] in *;
  unfold scoped_a_type, scoped_a_exp in *;
  cbn [view_typ view_exp scoped_type scoped_annotations] in *; tauto.

Local Hint Resolve chosen_type_scope chosen_term_binding chosen_var_refl : canonical_typing.

Local Ltac successful_flat_step :=
  match goal with
  | H : scoped_worklist (aworklist_cons_work ?Γ ?w),
    IH : scoped_worklist ?W -> exists f, chosen_solution f ?W
    |- exists f, chosen_solution f (aworklist_cons_work ?Γ ?w) =>
    let HΓ := fresh "Hscope" in
    let Hnext := fresh "Hnext" in
    let f := fresh "assignment" in
    let M := fresh "Hsol" in
    assert (HΓ : scoped_worklist Γ) by (simpl in H; tauto);
    assert (Hnext : scoped_worklist W) by
      (first [scoped_logic |
              simpl in *; split_context_conjunctions; repeat split;
              eauto using scoped_term_binding, scope_open_typ]);
    destruct (IH Hnext) as [f M];
    let Hmodel := fresh "Hmodel" in
    assert (Hmodel : chosen_solution f Γ) by (simpl in M; tauto);
    let HE := fresh "HE" in
    let HT := fresh "HT" in
    pose proof (chosen_valid_env Γ f HΓ Hmodel) as HE;
    try assert (HT : valid_tenv (chosen_environment f Γ)) by
      (apply chosen_valid_tenv; simpl in H; tauto);
    exists f; split; [ | exact Hmodel ];
    clear IH Hnext;
    simpl in H, M |- *;
    repeat match goal with
    | C : _ /\ _ |- _ => destruct C
    | C : exists _, _ |- _ => destruct C
    end;
    simplify_shapes;
    try solve [eauto 7 with canonical_typing |
               eapply chosen_var_refl; eassumption |
               eapply check_via_inference; simpl; eauto]
  end.

Local Hint Resolve context_head_weaken no_rigids_head head_type_binding
  a_type_scope_weaken a_exp_scope_weaken scope_open_typ scope_open_tabs scope_open_lambda
  type_scope_head_two exp_scope_head_two scope_first_fresh_type scope_second_fresh_type
  scope_fresh_arrow no_rigid_two_fresh scope_two_fresh weaken_scoped_conts weaken_scoped_contd : algorithmic_scope.

Local Ltac fresh_work_scope :=
  cbn [scoped_worklist scope_work scoped_single scoped_double awl_to_aenv app one] in *;
  split_context_conjunctions;
  repeat match goal with |- _ /\ _ => split end;
  try solve [eauto 6 with algorithmic_scope | apply no_rigids_head; [discriminate|eauto 6 with algorithmic_scope] | fsetdec | discriminate | exact I].

Local Ltac run_single_choice IH X f HM :=
  let Hnext := fresh "Hnext" in
  let HI := fresh "HI" in
  pose proof (IH X ltac:(fsetdec)) as HI;
  lazymatch type of HI with
  | scoped_worklist ?W -> _ =>
      assert (Hnext : scoped_worklist W) by fresh_work_scope;
      destruct (HI Hnext) as [f HM]
  end.

Local Ltac arrow_split_model W X X1 X2 Hsc xtra :=
  let Hx := fresh "Hold" in
  let H1 := fresh "Hnew" in
  let H2 := fresh "Hnew" in
  assert (Hx : binds X abind_etvar_empty (awl_to_aenv W)) by (simpl; eauto using binds_cons_3);
  assert (H1 : binds X1 abind_etvar_empty (awl_to_aenv W)) by (simpl; eauto 5 using binds_cons_2, binds_cons_3);
  assert (H2 : binds X2 abind_etvar_empty (awl_to_aenv W)) by (simpl; eauto 5 using binds_cons_2, binds_cons_3);
  let Hright := fresh "Hright" in
  assert (Hright : exists f, chosen_solution f W /\ f X = typ_arrow (f X1) (f X2));
  [ eapply split_fresh_arrow_solution; [exact Hsc|exact Hx|exact H1|exact H2|fsetdec|fsetdec|];
    intros; xtra
  | destruct Hright as (f & HS & Heq) ].

Local Lemma reduction_has_solution : forall W, a_wl_red W ->
  scoped_worklist W -> exists f, chosen_solution f W.
Proof.
  intros W Hred. induction Hred; intro Hscope;
    try solve [successful_flat_step].
  - exists typ_var_f. exact I.
  - destruct Hscope as (HX & _ & HS). destruct (IHHred HS) as [f HM].
    eauto using solution_add_binding.
  - pick fresh X for (L `union` dom (awl_to_aenv Γ)).
    run_single_choice H1 X f HM. exists f. eapply solution_sub_all_left; simpl in Hscope; eauto; tauto.
  - pick fresh X for (L `union` dom (awl_to_aenv Γ)).
    run_single_choice H0 X f HM. exists f. eapply solution_sub_all; simpl in Hscope; try eassumption; try tauto; fsetdec.
  - pose proof (binds_In _ _ _ _ H) as HX.
    pick fresh X1 for (L `union` dom (awl_to_aenv Γ)).
    pick fresh X2 for (L `union` dom (awl_to_aenv Γ) `union` singleton X1).
    set (W := work_sub (typ_var_f X) (typ_arrow A1 A2) ⫤ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ).
    assert (Hsc : scoped_worklist W) by (unfold W; simpl in Hscope; simplify_shapes; fresh_work_scope).
    arrow_split_model W X X1 X2 Hsc ltac:(eapply (H2 X1 ltac:(fsetdec) X2 ltac:(fsetdec)); eassumption).
    exists f. unfold W in HS. simpl in HS |- *. tauto.
  - pose proof (binds_In _ _ _ _ H) as HX.
    pick fresh X1 for (L `union` dom (awl_to_aenv Γ)).
    pick fresh X2 for (L `union` dom (awl_to_aenv Γ) `union` singleton X1).
    set (W := work_sub (typ_arrow A1 A2) (typ_var_f X) ⫤ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ).
    assert (Hsc : scoped_worklist W) by (unfold W; simpl in Hscope; simplify_shapes; fresh_work_scope).
    arrow_split_model W X X1 X2 Hsc ltac:(eapply (H2 X1 ltac:(fsetdec) X2 ltac:(fsetdec)); eassumption).
    exists f. unfold W in HS. simpl in HS |- *. tauto.
  - simpl in Hscope. destruct (split_solution_build Γ X A Γ1 Γ2 H2 ltac:(tauto) H1 H0 IHHred) as (f & HM & EQ).
    exists f. split; [|exact HM]. simpl. rewrite image_typ_var_f, <- EQ.
    apply chosen_var_refl; tauto.
  - simpl in Hscope. destruct (split_solution_build Γ X B Γ1 Γ2 H2 ltac:(tauto) H1 H0 IHHred) as (f & HM & EQ).
    exists f. split; [|exact HM]. simpl. rewrite image_typ_var_f, <- EQ.
    apply chosen_var_refl; tauto.
  - pick fresh x for (L `union` dom (awl_to_aenv Γ) `union` term_names e).
    simpl in Hscope. split_context_conjunctions. simplify_shapes.
    run_single_choice H0 x f HM. exists f. eapply solution_check_lambda_arrow; try eassumption; fsetdec.
  - pose proof (binds_In _ _ _ _ H) as HX.
    pick fresh x for (L `union` dom (awl_to_aenv Γ) `union` term_names e).
    pick fresh X1 for (L `union` dom (awl_to_aenv Γ) `union` singleton x).
    pick fresh X2 for (L `union` dom (awl_to_aenv Γ) `union` singleton x `union` singleton X1).
    set (W := work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2)
       ⫤ᵃ x ~ᵃ typ_var_f X1 ;ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ).
    assert (Hsc : scoped_worklist W) by (unfold W; fresh_work_scope).
    arrow_split_model W X X1 X2 Hsc ltac:(eapply (H1 x ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec)); eassumption).
    unfold W in HS. simpl in Hscope, HS. destruct HS as (Hbody & HB & HA & HS).
    exists f. split; [|exact HS]. simpl. rewrite image_typ_var_f, Heq.
    apply (proj1 (lambda_from_scoped_body Γ f e (f X1) (f X2) x ltac:(tauto) HS ltac:(tauto) ltac:(fsetdec) HA HB Hbody)).
  - pick fresh x for (L `union` dom (awl_to_aenv Γ) `union` term_names e).
    run_single_choice H0 x f HM. exists f. eapply solution_check_lambda_top; simpl in Hscope; try eassumption; try tauto; fsetdec.
  - pick fresh X for (L `union` dom (awl_to_aenv Γ) `union` term_names e).
    assert (HA : scoped_a_type (awl_to_aenv Γ) (typ_all bn_A A)).
    { simpl in Hscope. destruct Hscope as (_ & [He _] & _).
      destruct He as (Hstr & _ & HA). split; assumption. }
    run_single_choice H0 X f HM. exists f. eapply solution_infer_tabs; simpl in Hscope; try eassumption; try tauto; fsetdec.
  - pick fresh x for (L `union` dom (awl_to_aenv Γ) `union` term_names e).
    pick fresh X1 for (L `union` dom (awl_to_aenv Γ) `union` singleton x).
    pick fresh X2 for (L `union` dom (awl_to_aenv Γ) `union` singleton x `union` singleton X1).
    specialize (H0 x ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec)).
    lazymatch type of H0 with scoped_worklist ?W -> _ =>
      let Hn := fresh in assert (Hn : scoped_worklist W) by fresh_work_scope;
      destruct (H0 Hn) as [f HM]
    end.
    simpl in Hscope, HM. destruct HM as (Hbody & Hcont & HB & HA & HS).
    exists f. split; [|exact HS]. simpl. exists (typ_arrow (f X1) (f X2)). split; auto.
    apply (proj2 (lambda_from_scoped_body Γ f e (f X1) (f X2) x ltac:(tauto) HS ltac:(tauto) ltac:(fsetdec) HA HB Hbody)).
  - destruct (IHHred ltac:(scoped_logic)) as [f HM]. simpl in HM.
    destruct HM as ((B & C & Hmatch & Hcont) & HS).
    rewrite image_typ_arrow, image_typ_top, image_typ_bot in Hmatch.
    inversion Hmatch; subst. exists f. split; [| exact HS]. simpl.
    exists typ_top, typ_bot. split; auto. apply absv_bot.
    eapply chosen_valid_tenv; simpl in Hscope; tauto.
  - pick fresh X for (L `union` dom (awl_to_aenv Γ)).
    run_single_choice H0 X f HM. exists f. eapply solution_match_all; simpl in Hscope; try eassumption; tauto.
  - pose proof (binds_In _ _ _ _ H) as HX.
    pick fresh X1 for (L `union` dom (awl_to_aenv Γ)).
    pick fresh X2 for (L `union` dom (awl_to_aenv Γ) `union` singleton X1).
    set (W := work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd ⫤ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ).
    assert (Hsc : scoped_worklist W) by (unfold W; fresh_work_scope).
    arrow_split_model W X X1 X2 Hsc ltac:(eapply (H1 X1 ltac:(fsetdec) X2 ltac:(fsetdec)); eassumption).
    exists f. unfold W in HS. simpl in HS |- *. rewrite image_typ_var_f, Heq.
    rewrite image_typ_arrow, !image_typ_var_f in HS. tauto.
  - simpl in Hscope. destruct Hscope as (Hnr & (HA & HB & Hcs) & Hsc).
    assert (Hopen : scoped_a_type (awl_to_aenv Γ) (open_typ_wrt_typ bn_A A B)).
    { eapply scope_open_typ; [intros ? H; exact H|exact HA|exact HB]. }
    assert (Hnext : scoped_worklist (work_applys cs (open_typ_wrt_typ bn_A A B) ⫤ᵃ Γ)).
    { simpl. tauto. }
    destruct (IHHred Hnext) as [f HM]. simpl in HM. destruct HM as [Hcont HS].
    exists f. split; [|exact HS]. simpl.
    exists (ground_type f (open_typ_wrt_typ bn_A A B)). split; auto.
    rewrite (ground_open_typ Γ f bn_A A B HS HA) by (eapply scoped_implies_clean; exact HB).
    apply tappv_all.
    + eapply chosen_valid_tenv; eassumption.
    + exact (chosen_type_scope Γ f _ HS HA).
    + exact (chosen_type_scope Γ f _ HS HB).
  - destruct H; successful_flat_step.
  - destruct H; successful_flat_step.
  - apply alpha_view_list in H. apply (scope_same_worklist_view _ _ H) in Hscope.
    destruct (IHHred Hscope) as [f HM]. exists f.
    now apply (proj2 (model_same_worklist_view _ _ f H)).
Qed.

Theorem a_wl_red_chk_soundness: forall e A,
  nil ᵉ⊢ᵃ e ->
  nil ᵗ⊢ᵃ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  nil ⊢ e ⇐ A.

Proof.
  intros e A He HA Hred.
  apply (proj1 (closed_checking_model e A He HA)).
  apply (reduction_has_solution _ Hred).
  change (no_rigid_bindings nil /\ (scoped_a_exp nil e /\ scoped_a_type nil A) /\ True).
  split; [intros x H; inversion H|].
  exact (conj (conj (algorithmic_annotation_scope nil e He) (algorithmic_type_scope nil A HA)) I).
Qed.

Theorem a_wl_red_inf_soundness: forall e,
  nil ᵉ⊢ᵃ e ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  exists A, nil ⊢ e ⇒ A.

Proof.
  intros e He Hred.
  apply (proj1 (closed_inference_model e He)).
  apply (reduction_has_solution _ Hred).
  change (no_rigid_bindings nil /\ (scoped_a_exp nil e /\ True) /\ True).
  split; [intros x H; inversion H|].
  exact (conj (conj (algorithmic_annotation_scope nil e He) I) I).
Qed.

(* A declarative derivation schedules checks and matches in the same order as
   the worklist. Each item carries the environment in which it is processed. *)
Local Definition judgment_queue := list (denv * work).

Local Fixpoint chosen_queue (f : atom -> typ) (Γ : aworklist) : judgment_queue :=
  match Γ with
  | aworklist_empty => nil
  | aworklist_cons_var Γ _ _ => chosen_queue f Γ
  | aworklist_cons_work Γ w => (chosen_environment f Γ, map_work (ground_type f) (ground_exp f) w) :: chosen_queue f Γ
  end.

Local Notation "w 'at_env' E 'then_queue' K" := ((E,w)::K) (at level 54, E at next level, right associativity).

Inductive declarative_queue : judgment_queue -> Prop :=
| dq_empty : declarative_queue nil
| dq_sub_top : forall E K A, declarative_queue K -> declarative_queue (work_sub A typ_top at_env E then_queue K)
| dq_sub_bot : forall E K A, declarative_queue K -> declarative_queue (work_sub typ_bot A at_env E then_queue K)
| dq_sub_mono : forall E K A, d_mono_typ E A -> declarative_queue K -> declarative_queue (work_sub A A at_env E then_queue K)
| dq_sub_var : forall E K X, declarative_queue K -> declarative_queue (work_sub (typ_var_f X) (typ_var_f X) at_env E then_queue K)
| dq_sub_arrow : forall E K A B C D, (~ d_mono_typ E (typ_arrow A B) \/ ~d_mono_typ E (typ_arrow C D)) ->
    declarative_queue (work_sub B D at_env E then_queue work_sub C A at_env E then_queue K) ->
    declarative_queue (work_sub (typ_arrow A B) (typ_arrow C D) at_env E then_queue K)
| dq_sub_all : forall E K L A B,
    (forall x, x `notin` L -> declarative_queue
      (work_sub (instantiate_view 0 (typ_var_f x) A) (instantiate_view 0 (typ_var_f x) B)
       at_env (x ~ dbind_stvar_empty ++ E) then_queue K)) ->
    declarative_queue (work_sub (typ_all binder_label A) (typ_all binder_label B) at_env E then_queue K)
| dq_sub_all_left : forall E K A B T, weak_view E B -> d_mono_typ E T ->
    declarative_queue (work_sub (instantiate_view 0 T A) B at_env E then_queue K) ->
    declarative_queue (work_sub (typ_all binder_label A) B at_env E then_queue K)
| dq_sub_inter : forall E K A B C,
    declarative_queue (work_sub A C at_env E then_queue work_sub A B at_env E then_queue K) ->
    declarative_queue (work_sub A (typ_intersection B C) at_env E then_queue K)
| dq_sub_inter_l : forall E K A B C,
    declarative_queue (work_sub A C at_env E then_queue K) ->
    declarative_queue (work_sub (typ_intersection A B) C at_env E then_queue K)
| dq_sub_inter_r : forall E K A B C,
    declarative_queue (work_sub B C at_env E then_queue K) ->
    declarative_queue (work_sub (typ_intersection A B) C at_env E then_queue K)
| dq_sub_union_l : forall E K A B C,
    declarative_queue (work_sub A B at_env E then_queue K) ->
    declarative_queue (work_sub A (typ_union B C) at_env E then_queue K)
| dq_sub_union_r : forall E K A B C,
    declarative_queue (work_sub A C at_env E then_queue K) ->
    declarative_queue (work_sub A (typ_union B C) at_env E then_queue K)
| dq_sub_union : forall E K A B C,
    declarative_queue (work_sub B C at_env E then_queue work_sub A C at_env E then_queue K) ->
    declarative_queue (work_sub (typ_union A B) C at_env E then_queue K)
| dq_chk_sub : forall E K e A,
    declarative_queue (work_infer e (conts_sub A) at_env E then_queue K) ->
    declarative_queue (work_check e A at_env E then_queue K)
| dq_chk_abs : forall E K L e A B,
    (forall x, x `notin` L -> declarative_queue
      (work_check (term_open_view e x) B at_env (x ~ dbind_typ A ++ E) then_queue K)) ->
    declarative_queue (work_check (exp_abs e) (typ_arrow A B) at_env E then_queue K)
| dq_chk_top : forall E K L e,
    (forall x, x `notin` L -> declarative_queue
      (work_check (term_open_view e x) typ_top at_env (x ~ dbind_typ typ_bot ++ E) then_queue K)) ->
    declarative_queue (work_check (exp_abs e) typ_top at_env E then_queue K)
| dq_chk_inter : forall E K e A B,
    declarative_queue (work_check e B at_env E then_queue work_check e A at_env E then_queue K) ->
    declarative_queue (work_check e (typ_intersection A B) at_env E then_queue K)
| dq_chk_union_l : forall E K e A B,
    declarative_queue (work_check e A at_env E then_queue K) ->
    declarative_queue (work_check e (typ_union A B) at_env E then_queue K)
| dq_chk_union_r : forall E K e A B,
    declarative_queue (work_check e B at_env E then_queue K) ->
    declarative_queue (work_check e (typ_union A B) at_env E then_queue K)
| dq_inf_var : forall E K x A cs, binds x (dbind_typ A) E ->
    declarative_queue (work_applys cs A at_env E then_queue K) ->
    declarative_queue (work_infer (exp_var_f x) cs at_env E then_queue K)
| dq_inf_anno : forall E K e A cs,
    declarative_queue (work_check e A at_env E then_queue work_applys cs A at_env E then_queue K) ->
    declarative_queue (work_infer (exp_anno e A) cs at_env E then_queue K)
| dq_inf_tabs : forall E K L e A cs,
    (forall x, x `notin` L -> declarative_queue
       (work_check (instantiate_exp_view 0 (typ_var_f x) e) (instantiate_view 0 (typ_var_f x) A)
        at_env (x ~ dbind_tvar_empty ++ E) then_queue work_applys cs (typ_all binder_label A) at_env E then_queue K)) ->
    declarative_queue (work_infer (exp_tabs binder_label (exp_anno e A)) cs at_env E then_queue K)
| dq_inf_abs : forall E K L e A B cs, d_mono_typ E A -> d_mono_typ E B ->
    (forall x, x `notin` L -> declarative_queue
       (work_check (term_open_view e x) B at_env (x ~ dbind_typ A ++ E)
        then_queue work_applys cs (typ_arrow A B) at_env E then_queue K)) ->
    declarative_queue (work_infer (exp_abs e) cs at_env E then_queue K)
| dq_inf_unit : forall E K cs,
    declarative_queue (work_applys cs typ_unit at_env E then_queue K) ->
    declarative_queue (work_infer exp_unit cs at_env E then_queue K)
| dq_inf_app : forall E K e1 e2 cs,
    declarative_queue (work_infer e1 (conts_infabs (contd_infapp e2 cs)) at_env E then_queue K) ->
    declarative_queue (work_infer (exp_app e1 e2) cs at_env E then_queue K)
| dq_inf_tapp : forall E K e B cs,
    declarative_queue (work_infer e (conts_inftapp B cs) at_env E then_queue K) ->
    declarative_queue (work_infer (exp_tapp e B) cs at_env E then_queue K)
| dq_app : forall E K A B e cs,
    declarative_queue (work_check e A at_env E then_queue work_applys cs B at_env E then_queue K) ->
    declarative_queue (work_infapp A B e cs at_env E then_queue K)
| dq_abs_arrow : forall E K A B cd,
    declarative_queue (work_applyd cd A B at_env E then_queue K) ->
    declarative_queue (work_infabs (typ_arrow A B) cd at_env E then_queue K)
| dq_abs_bot : forall E K cd,
    declarative_queue (work_applyd cd typ_top typ_bot at_env E then_queue K) ->
    declarative_queue (work_infabs typ_bot cd at_env E then_queue K)
| dq_abs_all : forall E K A T cd, d_mono_typ E T ->
    declarative_queue (work_infabs (instantiate_view 0 T A) cd at_env E then_queue K) ->
    declarative_queue (work_infabs (typ_all binder_label A) cd at_env E then_queue K)
| dq_abs_inter_l : forall E K A B cd,
    declarative_queue (work_infabs A cd at_env E then_queue K) ->
    declarative_queue (work_infabs (typ_intersection A B) cd at_env E then_queue K)
| dq_abs_inter_r : forall E K A B cd,
    declarative_queue (work_infabs B cd at_env E then_queue K) ->
    declarative_queue (work_infabs (typ_intersection A B) cd at_env E then_queue K)
| dq_abs_union : forall E K A B cd,
    declarative_queue (work_infabs A (contd_infabsunion B cd) at_env E then_queue K) ->
    declarative_queue (work_infabs (typ_union A B) cd at_env E then_queue K)
| dq_abs_union_right : forall E K A B C cd,
    declarative_queue (work_infabs C (contd_unioninfabs A B cd) at_env E then_queue K) ->
    declarative_queue (work_infabsunion A B C cd at_env E then_queue K)
| dq_abs_union_merge : forall E K A B C D cd,
    declarative_queue (work_applyd cd (typ_intersection A C) (typ_union B D) at_env E then_queue K) ->
    declarative_queue (work_unioninfabs A B C D cd at_env E then_queue K)
| dq_tapp_all : forall E K A B cs,
    declarative_queue (work_applys cs (instantiate_view 0 B A) at_env E then_queue K) ->
    declarative_queue (work_inftapp (typ_all binder_label A) B cs at_env E then_queue K)
| dq_tapp_bot : forall E K B cs,
    declarative_queue (work_applys cs typ_bot at_env E then_queue K) ->
    declarative_queue (work_inftapp typ_bot B cs at_env E then_queue K)
| dq_tapp_inter_l : forall E K A B T cs,
    declarative_queue (work_inftapp A T cs at_env E then_queue K) ->
    declarative_queue (work_inftapp (typ_intersection A B) T cs at_env E then_queue K)
| dq_tapp_inter_r : forall E K A B T cs,
    declarative_queue (work_inftapp B T cs at_env E then_queue K) ->
    declarative_queue (work_inftapp (typ_intersection A B) T cs at_env E then_queue K)
| dq_tapp_union : forall E K A B T cs,
    declarative_queue (work_inftapp A T (conts_inftappunion B T cs) at_env E then_queue K) ->
    declarative_queue (work_inftapp (typ_union A B) T cs at_env E then_queue K)
| dq_tapp_union_right : forall E K A B T cs,
    declarative_queue (work_inftapp B T (conts_unioninftapp A cs) at_env E then_queue K) ->
    declarative_queue (work_inftappunion A B T cs at_env E then_queue K)
| dq_tapp_union_merge : forall E K A B cs,
    declarative_queue (work_applys cs (typ_union A B) at_env E then_queue K) ->
    declarative_queue (work_unioninftapp A B cs at_env E then_queue K)
| dq_applys : forall E K cs A w, apply_conts cs A w ->
    declarative_queue (w at_env E then_queue K) ->
    declarative_queue (work_applys cs A at_env E then_queue K)
| dq_applyd : forall E K cd A B w, apply_contd cd A B w ->
    declarative_queue (w at_env E then_queue K) ->
    declarative_queue (work_applyd cd A B at_env E then_queue K).

Local Lemma mono_type_decidable : forall E A, sumbool (d_mono_typ E A) (~ d_mono_typ E A).
Proof.
  intros E A. induction A;
    try solve [left; constructor | right; inversion 1].
  - assert (Heq : forall A B : typ, sumbool (A = B) (A <> B)) by (decide equality; first [apply Atom.eq_dec|apply Nat.eq_dec]).
    destruct (binds_dec _ X dbind_tvar_empty E ltac:(decide equality; apply Heq)) as [H|H].
    + left; now constructor.
    + right. inversion 1; contradiction.
  - destruct IHA1, IHA2; try solve [left; constructor; auto]; right; inversion 1; contradiction.
Qed.

Local Hint Constructors declarative_queue apply_conts apply_contd : scheduling.

Local Lemma schedule_subtype : forall E A B,
  sub_view E A B ->
  forall K, declarative_queue K -> declarative_queue (work_sub A B at_env E then_queue K).
Proof.
  intros E A B H. induction H; intros K HK; eauto 5 with scheduling.
  - apply dq_sub_mono; [constructor|assumption].
  - destruct (mono_type_decidable E (typ_arrow A B)) as [HA|HA],
             (mono_type_decidable E (typ_arrow C D)) as [HB|HB].
    + pose proof (mono_sub_view_equal _ _ _ (subv_arrow _ _ _ _ _ H H0) HA HB) as Heq.
      now rewrite <- Heq; apply dq_sub_mono.
    + apply dq_sub_arrow; eauto.
    + apply dq_sub_arrow; eauto.
    + apply dq_sub_arrow; eauto.
Qed.

Local Lemma schedule_match : forall E A B C,
  abs_view E A B C ->
  forall cd K, declarative_queue (work_applyd cd B C at_env E then_queue K) ->
  declarative_queue (work_infabs A cd at_env E then_queue K).
Proof.
  intros E A B C H. induction H; intros cd K HK; eauto 6 with scheduling.
  - apply dq_abs_union. apply IHabs_view1.
    eapply dq_applyd; [apply apply_contd__infabsunion|].
    apply dq_abs_union_right. apply IHabs_view2.
    eapply dq_applyd; [apply apply_contd__unioninfabs|].
    now apply dq_abs_union_merge.
Qed.

Local Lemma schedule_type_application : forall E A B C,
  tapp_view E A B C ->
  forall cs K, declarative_queue (work_applys cs C at_env E then_queue K) ->
  declarative_queue (work_inftapp A B cs at_env E then_queue K).
Proof.
  intros E A B C H. induction H; intros cs K HK; eauto 6 with scheduling.
  apply dq_tapp_union. apply IHtapp_view1.
  eapply dq_applys; [apply apply_conts__inftappunion |].
  apply dq_tapp_union_right. apply IHtapp_view2.
  eapply dq_applys; [apply apply_conts__unioninftapp |].
  now apply dq_tapp_union_merge.
Qed.

Local Lemma schedule_typing : forall E e m A,
  typing_view E e m A ->
  forall K,
  match m with
  | typingmode__chk => declarative_queue K -> declarative_queue (work_check e A at_env E then_queue K)
  | typingmode__inf => forall cs, declarative_queue (work_applys cs A at_env E then_queue K) ->
      declarative_queue (work_infer e cs at_env E then_queue K)
  end.
Proof.
  intros E e m A H. induction H; simpl in *; intros; eauto 4 with scheduling.
  - apply dq_inf_app. apply IHtyping_view1.
    eapply dq_applys; [apply apply_conts__infabs |].
    eapply schedule_match; [exact H0|].
    eapply dq_applyd; [apply apply_contd__infapp|].
    apply dq_app. auto.
  - inversion H; subst. eapply dq_inf_abs with (L := L) (A := A) (B := B); try eassumption. intros x Hx. eapply H1; eauto.
  - eapply dq_inf_tabs with (L := L). intros x Hx. eapply H1; eauto.
  - apply dq_inf_tapp. apply IHtyping_view.
    eapply dq_applys; [apply apply_conts__inftapp|].
    eapply schedule_type_application; eauto.
  - eapply dq_chk_top with (L := L). intros x Hx. eapply H0; eauto.
  - eapply dq_chk_abs with (L := L). intros x Hx. eapply H1; eauto.
  - apply dq_chk_sub. apply IHtyping_view.
    eapply dq_applys; [apply apply_conts__sub |].
    eauto using schedule_subtype.
Qed.

Local Lemma schedule_check : forall E e A, typing_view E e typingmode__chk A ->
  forall K, declarative_queue K -> declarative_queue (work_check e A at_env E then_queue K).
Proof. intros E e A H. exact (schedule_typing E e _ A H). Qed.

Local Lemma schedule_infer : forall E e A, typing_view E e typingmode__inf A ->
  forall K cs, declarative_queue (work_applys cs A at_env E then_queue K) ->
    declarative_queue (work_infer e cs at_env E then_queue K).
Proof. intros E e A H. exact (schedule_typing E e _ A H). Qed.

Local Lemma schedule_continuations :
  (forall cs E A K, single_view E cs A -> declarative_queue K ->
      declarative_queue (work_applys cs A at_env E then_queue K)) /\
  (forall cd E A B K, double_view E cd A B -> declarative_queue K ->
      declarative_queue (work_applyd cd A B at_env E then_queue K)).
Proof.
  apply cont_ind; intros; simpl in *.
  all: repeat match goal with S : _ /\ _ |- _ => destruct S | S : exists _, _ |- _ => destruct S end.
  - eapply dq_applys; [apply apply_conts__infabs|]. eapply schedule_match; eauto.
  - eapply dq_applys; [apply apply_conts__inftapp|]. eapply schedule_type_application; eauto.
  - eapply dq_applys; [apply apply_conts__inftappunion|]. apply dq_tapp_union_right.
    eapply schedule_type_application; [eassumption|].
    eapply dq_applys; [apply apply_conts__unioninftapp|]. apply dq_tapp_union_merge. eauto.
  - eapply dq_applys; [apply apply_conts__unioninftapp|]. apply dq_tapp_union_merge. eauto.
  - eapply dq_applys; [apply apply_conts__sub|]. eauto using schedule_subtype.
  - eapply dq_applyd; [apply apply_contd__infabsunion|]. apply dq_abs_union_right.
    eapply schedule_match; [eassumption|].
    eapply dq_applyd; [apply apply_contd__unioninfabs|]. apply dq_abs_union_merge. eauto.
  - eapply dq_applyd; [apply apply_contd__infapp|]. apply dq_app.
    eapply schedule_check; eauto.
  - eapply dq_applyd; [apply apply_contd__unioninfabs|]. apply dq_abs_union_merge. eauto.
Qed.

Local Lemma schedule_work : forall w E K, work_view E w -> declarative_queue K ->
  declarative_queue (w at_env E then_queue K).
Proof.
  destruct schedule_continuations as [Hs Hd]. destruct w; intros E K H HK; simpl in H;
    repeat match goal with S : _ /\ _ |- _ => destruct S | S : exists _, _ |- _ => destruct S end.
  - eapply schedule_infer; eauto.
  - eapply schedule_check; eauto.
  - eapply schedule_match; eauto.
  - apply dq_abs_union_right. eapply schedule_match; [eassumption|].
    eapply dq_applyd; [apply apply_contd__unioninfabs|]. apply dq_abs_union_merge. eauto.
  - apply dq_app. eapply schedule_check; eauto.
  - eapply schedule_type_application; eauto.
  - eauto using schedule_subtype.
  - apply dq_tapp_union_right. eapply schedule_type_application; [eassumption|].
    eapply dq_applys; [apply apply_conts__unioninftapp|]. apply dq_tapp_union_merge. eauto.
  - apply dq_tapp_union_merge. eauto.
  - apply dq_abs_union_merge. eauto.
  - eauto.
  - eauto.
Qed.

Local Lemma solution_schedules_worklist : forall Γ f, chosen_solution f Γ -> declarative_queue (chosen_queue f Γ).
Proof.
  induction Γ as [|Γ IH x []|Γ IH w]; intros f HS; simpl in *; try solve [constructor | apply IH; tauto].
  destruct HS. eauto using schedule_work.
Qed.

Local Lemma queue_assignment_agreement : forall Γ f g,
  scoped_worklist Γ -> (forall x, x `in` dom (awl_to_aenv Γ) -> f x = g x) ->
  chosen_queue f Γ = chosen_queue g Γ.
Proof.
  induction Γ as [|Γ IH x b|Γ IH w]; intros f g Hsc Hfg; simpl in *; auto.
  - apply IH; [tauto|intros; apply Hfg; fsetdec].
  - destruct Hsc as (_ & Hw & Hsc).
    destruct (chosen_assignment_agreement Γ f g Hsc Hfg) as [Henv _].
    rewrite Henv, (ground_work_agreement _ _ _ _ Hw Hfg), (IH _ _ Hsc Hfg). reflexivity.
Qed.

Local Lemma chosen_queue_extra_existential : forall S P f X,
  chosen_queue f (awl_app S (X ~ᵃ ⬒ ;ᵃ P)) = chosen_queue f (awl_app S P).
Proof.
  induction S as [|S IH y b|S IH w]; intros P f X; simpl; auto.
  rewrite IH, !chosen_environment_app. reflexivity.
Qed.

Local Lemma substitution_queue_forward : forall Γ X A P S,
  aworklist_subst Γ X A P S -> no_exterior A ->
  forall f, f X = ground_type f A ->
  chosen_environment f (awl_app (subst_typ_in_aworklist A X S) P) = chosen_environment f Γ /\
  chosen_queue f (awl_app (subst_typ_in_aworklist A X S) P) = chosen_queue f Γ.
Proof.
  intros Γ X A P S Hsplit. induction Hsplit; intros Hclean f HX; simpl; try tauto.
  all: destruct (IHHsplit Hclean f HX) as [Henv Hqueue].
  - rewrite Hqueue, Henv. rewrite ground_subst_typ by assumption.
    assert (Hsame : forall z, assign_type f X (ground_type f A) z = f z) by
      (intros z; unfold assign_type; destruct (eq_var z X); subst; auto).
    unfold ground_type at 1. rewrite (map_type_names_extensional _ _ f Hsame). tauto.
  - now rewrite Henv, Hqueue.
  - now rewrite Henv, Hqueue.
  - rewrite Henv, Hqueue. rewrite ground_subst_work by assumption.
    rewrite (ground_work_extensional _ _ f).
    + tauto.
    + intros z. unfold assign_type. destruct (eq_var z X); subst; auto.
  - tauto.
  - rewrite !chosen_environment_app in Henv |- *. simpl in *.
    rewrite !chosen_queue_extra_existential in Hqueue |- *. rewrite chosen_queue_extra_existential in Hqueue. tauto.
Qed.

Local Lemma scope_type_nonterm_lookup : forall Γ X,
  scoped_a_type (awl_to_aenv Γ) (typ_var_f X) ->
  binds X abind_tvar_empty (awl_to_aenv Γ) \/ binds X abind_stvar_empty (awl_to_aenv Γ) \/
  binds X abind_etvar_empty (awl_to_aenv Γ).
Proof. intros. exact H. Qed.

Local Lemma queue_head_components : forall Γ w f E v K,
  chosen_queue f (w ⫤ᵃ Γ) = (v at_env E then_queue K) ->
  chosen_environment f Γ = E /\ map_work (ground_type f) (ground_exp f) w = v /\
  chosen_queue f Γ = K.
Proof. simpl. intros. congruence || (inversion H; auto). Qed.

Local Fixpoint binding_part (Γ : aworklist) : aworklist :=
  match Γ with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_var Γ x b => aworklist_cons_var (binding_part Γ) x b
  | aworklist_cons_work Γ _ => binding_part Γ
  end.

Local Definition well_chosen (f : atom -> typ) (Γ : aworklist) : Prop :=
  chosen_solution f (binding_part Γ).

Local Lemma binding_part_context : forall Γ, awl_to_aenv (binding_part Γ) = awl_to_aenv Γ.
Proof. induction Γ; simpl; congruence. Qed.

Local Lemma binding_part_chosen_context : forall Γ f,
  chosen_environment f (binding_part Γ) = chosen_environment f Γ.
Proof. induction Γ as [|Γ IH x []|Γ IH w]; intros f; simpl; try rewrite IH; reflexivity. Qed.

Local Lemma binding_part_scoped : forall Γ, scoped_worklist Γ -> scoped_worklist (binding_part Γ).
Proof.
  induction Γ as [|Γ IH x b|Γ IH w]; simpl; try tauto.
  rewrite binding_part_context. tauto.
Qed.

Local Lemma chosen_is_well_chosen : forall Γ f, chosen_solution f Γ -> well_chosen f Γ.
Proof.
  unfold well_chosen. induction Γ as [|Γ IH x []|Γ IH w]; simpl; intros f H; try exact I;
    rewrite ?binding_part_chosen_context; try solve [intuition eauto].
Qed.

Local Lemma well_chosen_atomic : forall Γ f x, well_chosen f Γ ->
  (binds x abind_tvar_empty (awl_to_aenv Γ) -> f x = typ_var_f x /\ binds x dbind_tvar_empty (chosen_environment f Γ)) /\
  (binds x abind_stvar_empty (awl_to_aenv Γ) -> f x = typ_var_f x /\ binds x dbind_stvar_empty (chosen_environment f Γ)) /\
  (binds x abind_etvar_empty (awl_to_aenv Γ) -> d_mono_typ (chosen_environment f Γ) (f x)).
Proof.
  intros Γ f x H. pose proof (chosen_atomic_solution (binding_part Γ) f x H) as H'.
  now rewrite binding_part_context, binding_part_chosen_context in H'.
Qed.

Local Lemma assignment_ground_mono : forall Γ f A,
  a_mono_typ (awl_to_aenv Γ) A -> well_chosen f Γ ->
  d_mono_typ (chosen_environment f Γ) (ground_type f A).
Proof.
  intros Γ f A HA H. rewrite <- binding_part_context in HA.
  pose proof (mono_grade_assignment _ f A HA H) as H'. now rewrite binding_part_chosen_context in H'.
Qed.

Local Lemma binding_part_app : forall S P, binding_part (awl_app S P) = awl_app (binding_part S) (binding_part P).
Proof. induction S; intros P; simpl; congruence. Qed.

Local Lemma binding_part_substitution : forall Γ X A,
  binding_part (subst_typ_in_aworklist A X Γ) = subst_typ_in_aworklist A X (binding_part Γ).
Proof. induction Γ; intros; simpl; congruence. Qed.

Local Lemma erase_substitution_proof : forall Γ X A P S,
  aworklist_subst Γ X A P S -> aworklist_subst (binding_part Γ) X A (binding_part P) (binding_part S).
Proof.
  intros Γ X A P S H. induction H; simpl in *; eauto using a_ws__stop, a_ws__var_stay,
    a_ws__tvar_stay, a_ws__stvar_stay, a_ws__etvar_stay.
  rewrite binding_part_app in *. simpl in *. eauto using a_ws__etvar_move.
Qed.

Local Lemma well_chosen_substitution : forall Γ X A P S,
  aworklist_subst Γ X A P S -> a_mono_typ (awl_to_aenv Γ) A ->
  no_exterior A -> forall f, f X = ground_type f A -> well_chosen f Γ ->
  well_chosen f (awl_app (subst_typ_in_aworklist A X S) P).
Proof.
  intros Γ X A P S Hsub HA Hclean f Heq H.
  unfold well_chosen in *. rewrite binding_part_app, binding_part_substitution.
  apply erase_substitution_proof in Hsub. rewrite <- binding_part_context in HA.
  exact (proj2 (substitution_solution_forward _ _ _ _ _ Hsub HA Hclean f Heq H)).
Qed.

Local Lemma binding_part_crossing : forall Γ A,
  no_rigid_crossing A (binding_part Γ) <-> no_rigid_crossing A Γ.
Proof. induction Γ as [|Γ IH x []|Γ IH w]; intros T; simpl; try tauto; specialize (IH T); tauto. Qed.

Local Lemma equation_with_no_unscoped_rigids : forall P S f X A,
  let Γ := awl_app S (X ~ᵃ ⬒ ;ᵃ P) in
  uniq (awl_to_aenv Γ) -> a_mono_typ (awl_to_aenv Γ) A ->
  well_chosen f Γ -> f X = ground_type f A ->
  no_rigid_crossing A S.
Proof.
  intros P S f X A Γ Huniq HA Hgood Heq.
  apply binding_part_crossing.
  unfold well_chosen, Γ in Hgood. rewrite binding_part_app in Hgood.
  assert (Henv : awl_to_aenv (awl_app (binding_part S) (X ~ᵃ ⬒ ;ᵃ binding_part P)) = awl_to_aenv Γ).
  { change (awl_to_aenv (awl_app (binding_part S) (binding_part (X ~ᵃ ⬒ ;ᵃ P))) = awl_to_aenv Γ).
    now rewrite <- binding_part_app, binding_part_context. }
  apply (rigid_crossing_impossible (binding_part P) (binding_part S) f X A);
    try exact Hgood; try exact Heq; now rewrite Henv.
Qed.

Local Lemma chosen_context_unique : forall Γ f,
  uniq (awl_to_aenv Γ) -> uniq (chosen_environment f Γ).
Proof.
  induction Γ as [|Γ IH x b|Γ IH w]; intros f H; simpl in *; try solve [constructor|auto].
  inversion H; subst.
  assert (Htail : uniq (chosen_environment f Γ)) by (apply IH; assumption).
  destruct b; simpl; auto;
    constructor; auto; intro Hin; eauto using chosen_domain.
Qed.

Local Lemma assignment_mono_from_image : forall A Γ f,
  scoped_worklist Γ -> well_chosen f Γ -> scoped_a_type (awl_to_aenv Γ) A ->
  d_mono_typ (chosen_environment f Γ) (ground_type f A) ->
  a_mono_typ (awl_to_aenv Γ) A.
Proof.
  induction A; intros Γ f Hsc HS HA HM;
    cbn [ground_type view_typ binding_position map_type_names] in HM;
    try solve [inversion HM | constructor].
  - apply scope_type_nonterm_lookup in HA. destruct HA as [H|[H|H]].
    + auto using a_mono_typ__tvar.
    + destruct (well_chosen_atomic Γ f X HS) as (_ & HH & _).
      destruct (HH H) as [HX Hst]. rewrite HX in HM. inversion HM; subst.
      exfalso. pose proof (chosen_context_unique Γ f (scoped_worklist_uniq Γ Hsc)) as Hunique.
      match goal with Hr : binds X dbind_tvar_empty _ |- _ =>
        pose proof (binds_unique _ _ _ _ _ Hst Hr Hunique) as Hbad; discriminate
      end.
    + auto using a_mono_typ__etvar.
  - inversion HM; subst. destruct HA as [HA HB]. constructor; eauto.
Qed.

Local Definition executable_queue (K : judgment_queue) :=
  forall Γ f, scoped_worklist Γ -> well_chosen f Γ -> chosen_queue f Γ = K -> a_wl_red Γ.

Local Lemma queue_execution_by_head : forall K,
  (forall Γ w f, scoped_worklist (w ⫤ᵃ Γ) -> well_chosen f (w ⫤ᵃ Γ) ->
      chosen_queue f (w ⫤ᵃ Γ) = K -> a_wl_red (w ⫤ᵃ Γ)) ->
  executable_queue K.
Proof.
  intros K H. unfold executable_queue. induction Γ as [|Γ IH x b|Γ IH w]; intros f Hsc HS HQ.
  - apply a_wl_red__empty.
  - apply a_wl_red__gc_var. apply (IH f); simpl in *; try tauto.
    destruct b; unfold well_chosen in *; simpl in *; tauto.
  - exact (H Γ w f Hsc HS HQ).
Qed.

Local Lemma model_solves_equation : forall Γ f X A,
  scoped_worklist Γ -> well_chosen f Γ -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  a_mono_typ (awl_to_aenv Γ) A -> f X = ground_type f A -> X `notin` ftvar_in_typ A ->
  exists P S, aworklist_subst Γ X A P S /\
    scoped_worklist (awl_app (subst_typ_in_aworklist A X S) P) /\
    well_chosen f (awl_app (subst_typ_in_aworklist A X S) P) /\
    chosen_queue f (awl_app (subst_typ_in_aworklist A X S) P) = chosen_queue f Γ.
Proof.
  intros Γ f X A Hsc HS HX HA Heq Hfresh.
  destruct (split_at_existential _ _ (scoped_worklist_uniq _ Hsc) HX) as (P & S & HΓ & Hnot).
  assert (Hrigid : no_rigid_crossing A S).
  { eapply equation_with_no_unscoped_rigids with (P := P) (f := f) (X := X);
      try rewrite <- HΓ; auto using scoped_worklist_uniq. }
  destruct (worklist_split_exists S P X A Hnot Hrigid) as (P' & S' & Hsplit).
  rewrite <- HΓ in Hsplit. exists P', S'. split; auto. split; eauto using algorithmic_substitution_preserves_scope.
  assert (Hclean : no_exterior A) by (eapply scoped_implies_clean; exact (monotype_is_scoped _ _ HA)).
  split.
  - exact (well_chosen_substitution _ _ _ _ _ Hsplit HA Hclean f Heq HS).
  - exact (proj2 (substitution_queue_forward _ _ _ _ _ Hsplit Hclean f Heq)).
Qed.

Local Lemma assignment_occurrence_size : forall A E f x,
  a_mono_typ E A -> x `in` ftvar_in_typ A -> type_size (f x) <= type_size (ground_type f A).
Proof.
  intros A E f x H. induction H; simpl; intro Hx; try solve [exfalso; fsetdec].
  - assert (x = X) by fsetdec. subst. rewrite image_typ_var_f. lia.
  - assert (x = X) by fsetdec. subst. rewrite image_typ_var_f. lia.
  - change (type_size (f x) <= S (type_size (ground_type f A1) + type_size (ground_type f A2))). apply AtomSetFacts.union_iff in Hx as [Hx|Hx].
    + specialize (IHa_mono_typ1 Hx). lia.
    + specialize (IHa_mono_typ2 Hx). lia.
Qed.

Local Lemma solution_forbids_proper_occurrence : forall A E f x,
  a_mono_typ E A -> f x = ground_type f A -> A <> typ_var_f x -> x `notin` ftvar_in_typ A.
Proof.
  intros A E f x HA Heq Hne Hocc. destruct HA; simpl in Hocc; try solve [fsetdec].
  - assert (x = X) by fsetdec. congruence.
  - assert (x = X) by fsetdec. congruence.
  - apply AtomSetFacts.union_iff in Hocc as [Hocc|Hocc];
      [pose proof (assignment_occurrence_size _ _ f x HA1 Hocc) | pose proof (assignment_occurrence_size _ _ f x HA2 Hocc)];
      rewrite image_typ_arrow in Heq; apply (f_equal type_size) in Heq; simpl in Heq; lia.
Qed.

Local Lemma execute_mono_solving_left : forall K Γ f X A,
  executable_queue K -> chosen_queue f Γ = K -> scoped_worklist Γ -> well_chosen f Γ ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> a_mono_typ (awl_to_aenv Γ) A -> f X = ground_type f A ->
  a_wl_red (work_sub (typ_var_f X) A ⫤ᵃ Γ).
Proof.
  intros K Γ f X A HK Hq Hsc HS HX HA Heq.
  destruct (AtomSetImpl.mem X (ftvar_in_typ A)) eqn:E.
  - assert (HA' : A = typ_var_f X).
    { destruct A; try solve [exfalso; eapply solution_forbids_proper_occurrence; [exact HA|exact Heq|discriminate|now apply AtomSetImpl.mem_2]].
      apply AtomSetImpl.mem_2 in E. simpl in E. assert (X = X0) by fsetdec. congruence. }
    subst. apply a_wl_red__sub_tvar. eauto.
  - assert (Hfresh : X `notin` ftvar_in_typ A) by (intro Hin; apply AtomSetImpl.mem_1 in Hin; congruence).
    destruct (model_solves_equation _ _ _ _ Hsc HS HX HA Heq Hfresh) as (P & S & Hsub & Hsc' & HS' & Hq').
    eapply a_wl_red__sub_etvarmono2; eauto. eapply HK; eauto. congruence.
Qed.

Local Lemma execute_mono_solving_right : forall K Γ f X A,
  executable_queue K -> chosen_queue f Γ = K -> scoped_worklist Γ -> well_chosen f Γ ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> a_mono_typ (awl_to_aenv Γ) A -> f X = ground_type f A ->
  a_wl_red (work_sub A (typ_var_f X) ⫤ᵃ Γ).
Proof.
  intros K Γ f X A HK Hq Hsc HS HX HA Heq.
  destruct (AtomSetImpl.mem X (ftvar_in_typ A)) eqn:E.
  - assert (HA' : A = typ_var_f X).
    { destruct A; try solve [exfalso; eapply solution_forbids_proper_occurrence; [exact HA|exact Heq|discriminate|now apply AtomSetImpl.mem_2]].
      apply AtomSetImpl.mem_2 in E. simpl in E. assert (X = X0) by fsetdec. congruence. }
    subst. apply a_wl_red__sub_tvar. eauto.
  - assert (Hfresh : X `notin` ftvar_in_typ A) by (intro Hin; apply AtomSetImpl.mem_1 in Hin; congruence).
    destruct (model_solves_equation _ _ _ _ Hsc HS HX HA Heq Hfresh) as (P & S & Hsub & Hsc' & HS' & Hq').
    eapply a_wl_red__sub_etvarmono1; eauto. eapply HK; eauto. congruence.
Qed.

Local Lemma execute_mono_comparison : forall E M,
  d_mono_typ E M -> forall K, executable_queue K ->
  executable_queue (work_sub M M at_env E then_queue K).
Proof.
  intros E M Hmono. induction Hmono; intros K HK; apply queue_execution_by_head;
    intros Γ w f Hsc HS HQ;
    destruct (queue_head_components _ _ _ _ _ _ HQ) as (HE & HG & Htail); clear HQ;
    destruct w as [| | | | | | U V | | | | |]; cbn [map_work] in HG; try discriminate HG;
    destruct Hsc as (_ & [HA HB] & Hsc);
    change (well_chosen f Γ) in HS;
    injection HG as HGA HGB;
    assert (Hma : a_mono_typ (awl_to_aenv Γ) U) by (apply (assignment_mono_from_image U Γ f Hsc HS HA); rewrite HGA, HE; eauto using d_mono_typ__unit, d_mono_typ__tvar, d_mono_typ__arrow);
    assert (Hmb : a_mono_typ (awl_to_aenv Γ) V) by (apply (assignment_mono_from_image V Γ f Hsc HS HB); rewrite HGB, HE; eauto using d_mono_typ__unit, d_mono_typ__tvar, d_mono_typ__arrow).
  all: destruct U as [| | | |xu|U1 U2| | |]; try solve [inversion Hma];
       destruct V as [| | | |xv|V1 V2| | |]; try solve [inversion Hmb];
       try solve [rewrite image_typ_unit in HGA; discriminate | rewrite image_typ_unit in HGB; discriminate |
         rewrite image_typ_arrow in HGA; discriminate | rewrite image_typ_arrow in HGB; discriminate].
  all: try solve [apply a_wl_red__sub_unit; exact (HK Γ f Hsc HS Htail)].
  all: try match type of Hma with a_mono_typ _ (typ_var_f _) => inversion Hma end.
  all: try match type of Hmb with a_mono_typ _ (typ_var_f _) => inversion Hmb end.
  all: try solve [
    match goal with
    | HEx : binds ?x abind_etvar_empty _ |- a_wl_red (work_sub (typ_var_f ?x) ?t ⫤ᵃ ?G) =>
      apply (execute_mono_solving_left _ G f x t HK Htail Hsc HS HEx Hmb);
      rewrite <- image_typ_var_f; congruence
    | HEx : binds ?x abind_etvar_empty _ |- a_wl_red (work_sub ?t (typ_var_f ?x) ⫤ᵃ ?G) =>
      apply (execute_mono_solving_right _ G f x t HK Htail Hsc HS HEx Hma);
      rewrite <- image_typ_var_f; congruence
    end].
  all: try rewrite image_typ_var_f in HGA; try rewrite image_typ_var_f in HGB.
  all: try rewrite image_typ_unit in HGA; try rewrite image_typ_unit in HGB.
  all: try rewrite image_typ_arrow in HGA; try rewrite image_typ_arrow in HGB.
  all: repeat match goal with Ht : binds ?x abind_tvar_empty (awl_to_aenv ?G) |- _ =>
    let Hfx := fresh in pose proof (proj1 ((proj1 (well_chosen_atomic G f x HS)) Ht)) as Hfx;
    progress (try rewrite Hfx in HGA; try rewrite Hfx in HGB)
    end.
  all: try solve [congruence | match goal with
    | |- a_wl_red (work_sub (typ_var_f ?x) (typ_var_f ?y) ⫤ᵃ _) =>
      assert (Heq : x = y) by congruence; rewrite Heq;
      apply a_wl_red__sub_tvar; exact (HK Γ f Hsc HS Htail)
    end].
  injection HGA as HA1 HA2. injection HGB as HB1 HB2.
  apply a_wl_red__subarrow.
  eapply IHHmono2 with (f := f); [apply IHHmono1, HK| | |].
  - destruct HA as [HA HA']; destruct HB as [HB HB']. simpl. tauto.
  - exact HS.
  - simpl. rewrite HA1, HA2, HB1, HB2, HE, Htail. reflexivity.
Qed.

Local Lemma well_chosen_variable_shape : forall Γ f X,
  well_chosen f Γ -> scoped_a_type (awl_to_aenv Γ) (typ_var_f X) ->
  f X = typ_var_f X \/
  (binds X abind_etvar_empty (awl_to_aenv Γ) /\ d_mono_typ (chosen_environment f Γ) (f X)).
Proof.
  intros Γ f X HS HX. destruct (well_chosen_atomic Γ f X HS) as (Ht & Hr & He).
  unfold scoped_a_type, algorithmic_type_names in HX. cbn [view_typ binding_position scoped_type] in HX.
  destruct HX as [H|[H|H]]; firstorder.
Qed.

Local Lemma chosen_inverse_term_binding : forall Γ f x A,
  binds x (dbind_typ A) (chosen_environment f Γ) ->
  exists B, binds x (abind_var_typ B) (awl_to_aenv Γ) /\ A = ground_type f B.
Proof.
  induction Γ as [|Γ IH y b|Γ IH w]; intros f x A H; simpl in *; try contradiction; eauto.
  destruct b; simpl in H.
  - apply binds_cons_1 in H as [[_ Hd]|H]; try discriminate.
    destruct (IH _ _ _ H) as (B & H1 & H2). eauto using binds_cons_3.
  - apply binds_cons_1 in H as [[_ Hd]|H]; try discriminate.
    destruct (IH _ _ _ H) as (B & H1 & H2). eauto using binds_cons_3.
  - destruct (IH _ _ _ H) as (B & H1 & H2). eauto using binds_cons_3.
  - apply binds_cons_1 in H as [[Heq Hd]|H].
    + inversion Hd; subst. eexists. split; eauto using binds_cons_2.
    + destruct (IH _ _ _ H) as (B & H1 & H2). eauto using binds_cons_3.
Qed.

Local Lemma weak_view_is_algorithmic : forall A Γ f,
  scoped_worklist Γ -> scoped_a_type (awl_to_aenv Γ) A -> well_chosen f Γ ->
  weak_view (chosen_environment f Γ) (ground_type f A) -> a_wneq_all (awl_to_aenv Γ) A.
Proof.
  induction A; intros Γ f Hsc HA HS Hw; cbn [ground_type view_typ binding_position map_type_names weak_view] in Hw;
    try contradiction; try solve [constructor].
  - destruct (well_chosen_atomic Γ f X HS) as (Ht & Hr & _).
    apply scope_type_nonterm_lookup in HA. destruct HA as [H|[H|H]].
    + exact (a_wneq_all__tvar _ _ H).
    + destruct (Hr H) as [Hf Hb]. rewrite Hf in Hw. simpl in Hw. exfalso.
      pose proof (chosen_context_unique Γ f (scoped_worklist_uniq Γ Hsc)) as HU.
      pose proof (binds_unique _ _ _ _ _ Hb Hw HU) as Hbad. discriminate.
    + exact (a_wneq_all__etvar _ _ H).
  - destruct HA. apply a_wneq_all__arrow; apply clean_lc; eapply scoped_implies_clean; eassumption.
  - destruct HA as [HA1 HA2]. destruct Hw as [Hw|Hw].
    + apply a_wneq_all__union1; [apply clean_lc; eapply scoped_implies_clean; exact HA2|eauto].
    + apply a_wneq_all__union2; [apply clean_lc; eapply scoped_implies_clean; exact HA1|eauto].
  - destruct HA as [HA1 HA2]. destruct Hw as [Hw1 Hw2]. apply a_wneq_all__intersection2; eauto.
Qed.

Local Lemma update_fresh_assignment : forall Γ f X T,
  scoped_worklist Γ -> well_chosen f Γ -> X `notin` dom (awl_to_aenv Γ) ->
  let g := assign_type f X T in
  g X = T /\ (forall x, x `in` dom (awl_to_aenv Γ) -> g x = f x) /\
  well_chosen g Γ /\ chosen_environment g Γ = chosen_environment f Γ /\
  chosen_queue g Γ = chosen_queue f Γ.
Proof.
  intros Γ f X T Hsc Hsol HX g.
  assert (Hg : g X = T) by (unfold g, assign_type; destruct (@eq_dec atom _ X X); congruence).
  assert (Hp : forall x, x `in` dom (awl_to_aenv Γ) -> g x = f x).
  { intros x Hx. unfold g, assign_type. destruct (@eq_dec atom _ x X) as [->|Hne]; tauto. }
  destruct (chosen_assignment_agreement (binding_part Γ) g f (binding_part_scoped _ Hsc)) as [Henv Hmodel].
  { now rewrite binding_part_context. }
  rewrite !binding_part_chosen_context in Henv.
  repeat split; auto using queue_assignment_agreement. now apply Hmodel.
Qed.

Local Lemma assignment_open_type : forall Γ f b A T,
  well_chosen f Γ -> scoped_a_type (awl_to_aenv Γ) (typ_all b A) -> no_exterior T ->
  ground_type f (open_typ_wrt_typ b A T) = instantiate_view 0 (ground_type f T) (type_image f (view_typ (b :: nil) A)).
Proof.
  intros Γ f b A T H HA HT. rewrite <- binding_part_context in HA.
  apply (ground_open_typ (binding_part Γ)); assumption.
Qed.

Local Lemma assignment_open_expr : forall Γ f b e A T,
  well_chosen f Γ -> scoped_a_exp (awl_to_aenv Γ) (exp_tabs b (exp_anno e A)) -> no_exterior T ->
  ground_exp f (open_exp_wrt_typ b e T) = instantiate_exp_view 0 (ground_type f T) (expression_image f (view_exp (b :: nil) e)).
Proof.
  intros Γ f b e A T H HA HT. rewrite <- binding_part_context in HA.
  apply (ground_open_tabs (binding_part Γ) f b e A); assumption.
Qed.

Local Lemma assignment_existential : forall Γ f X,
  well_chosen f (X ~ᵃ ⬒ ;ᵃ Γ) <-> d_mono_typ (chosen_environment f Γ) (f X) /\ well_chosen f Γ.
Proof. intros. unfold well_chosen. simpl. now rewrite binding_part_chosen_context. Qed.

Local Lemma fresh_arrow_assignments : forall Γ f X1 X2 A B,
  scoped_worklist Γ -> well_chosen f Γ ->
  X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` union (dom (awl_to_aenv Γ)) (singleton X1) ->
  d_mono_typ (chosen_environment f Γ) A -> d_mono_typ (chosen_environment f Γ) B ->
  exists g,
    well_chosen g (X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ) /\ g X1 = A /\ g X2 = B /\
    (forall x, x `in` dom (awl_to_aenv Γ) -> g x = f x) /\
    chosen_environment g Γ = chosen_environment f Γ /\ chosen_queue g Γ = chosen_queue f Γ.
Proof.
  intros Γ f X1 X2 A B Hsc Hmodel H1 H2 Hmono1 Hmono2.
  pose proof (update_fresh_assignment Γ f X1 A Hsc Hmodel H1) as Hf1.
  set (g1 := assign_type f X1 A) in *.
  destruct Hf1 as (H1g & Hpt1 & HM1 & HE1 & HQ1).
  assert (Hsc1 : scoped_worklist (X1 ~ᵃ ⬒ ;ᵃ Γ)) by (simpl; tauto).
  assert (HM1' : well_chosen g1 (X1 ~ᵃ ⬒ ;ᵃ Γ)).
  { apply assignment_existential. rewrite H1g, HE1. auto. }
  assert (H2' : X2 `notin` dom (awl_to_aenv (X1 ~ᵃ ⬒ ;ᵃ Γ))) by (simpl; fsetdec).
  pose proof (update_fresh_assignment _ _ _ B Hsc1 HM1' H2') as Hf2.
  set (g2 := assign_type g1 X2 B) in *.
  destruct Hf2 as (H2g & Hpt2 & HM2 & HE2 & HQ2).
  change (chosen_environment g2 Γ = chosen_environment g1 Γ) in HE2.
  change (chosen_queue g2 Γ = chosen_queue g1 Γ) in HQ2.
  exists g2. split.
  - apply assignment_existential. rewrite H2g.
    change (d_mono_typ (chosen_environment g2 Γ) B /\ well_chosen g2 (X1 ~ᵃ ⬒ ;ᵃ Γ)).
    split; [now rewrite HE2, HE1|exact HM2].
  - split.
    + rewrite Hpt2; [exact H1g|]. simpl. fsetdec.
    + split; [exact H2g|]. split.
      * intros x Hx. rewrite Hpt2, Hpt1; auto. simpl. fsetdec.
      * split; congruence.
Qed.

Local Lemma queue_after_arrow_alias : forall Γ X X1 X2 g P S,
  scoped_worklist Γ -> well_chosen g Γ ->
  aworklist_subst Γ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) P S ->
  binds X1 abind_etvar_empty (awl_to_aenv Γ) -> binds X2 abind_etvar_empty (awl_to_aenv Γ) ->
  X <> X1 -> X <> X2 -> g X = typ_arrow (g X1) (g X2) ->
  let R := awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X S) P in
  scoped_worklist R /\ well_chosen g R /\ chosen_queue g R = chosen_queue g Γ.
Proof.
  intros Γ X X1 X2 g P S Hscope Hmodel Hsplit H1 H2 Hd1 Hd2 Heq R.
  set (M := typ_arrow (typ_var_f X1) (typ_var_f X2)) in *.
  assert (HM : a_mono_typ (awl_to_aenv Γ) M) by (unfold M; auto using a_mono_typ__arrow, a_mono_typ__etvar).
  assert (Hfresh : X `notin` ftvar_in_typ M) by (unfold M; simpl; fsetdec).
  change (g X = ground_type g M) in Heq.
  split; eauto using algorithmic_substitution_preserves_scope.
  assert (Hclean : no_exterior M) by (split; exact I).
  split; [eapply well_chosen_substitution; eauto|].
  exact (proj2 (substitution_queue_forward _ _ _ _ _ Hsplit Hclean g Heq)).
Qed.

Local Lemma substitute_work_first : forall Γ w X A P S,
  aworklist_subst (w ⫤ᵃ Γ) X A P S ->
  exists R, S = w ⫤ᵃ R.
Proof. intros. inversion H; subst. eauto. Qed.

Local Lemma ground_all_shape : forall Γ f U A,
  scoped_a_type (awl_to_aenv Γ) U -> well_chosen f Γ ->
  ground_type f U = typ_all binder_label A ->
  exists b B, U = typ_all b B /\ type_image f (view_typ (b :: nil) B) = A.
Proof.
  intros Γ f U A HU HS Heq. destruct U;
    cbn [ground_type view_typ map_type_names binding_position] in Heq; try discriminate.
  - destruct (well_chosen_variable_shape Γ f X HS HU) as [H|[_ HM]].
    + congruence.
    + rewrite Heq in HM. inversion HM.
  - injection Heq; eauto.
Qed.

Local Lemma ground_arrow_shape : forall Γ f U A B,
  scoped_a_type (awl_to_aenv Γ) U -> well_chosen f Γ ->
  ground_type f U = typ_arrow A B ->
  (exists U1 U2, U = typ_arrow U1 U2 /\ ground_type f U1 = A /\ ground_type f U2 = B) \/
  (exists X, U = typ_var_f X /\ binds X abind_etvar_empty (awl_to_aenv Γ) /\
    d_mono_typ (chosen_environment f Γ) A /\ d_mono_typ (chosen_environment f Γ) B).
Proof.
  intros Γ f U A B HU HS Heq. destruct U;
    cbn [ground_type view_typ map_type_names binding_position] in Heq; try discriminate.
  - destruct (well_chosen_variable_shape Γ f X HS HU) as [H|[HX HM]].
    + congruence.
    + rewrite Heq in HM. inversion HM; subst. eauto 7.
  - injection Heq; eauto 7.
Qed.

Local Lemma ground_variable_shape : forall Γ f U Y,
  scoped_a_type (awl_to_aenv Γ) U ->
  ground_type f U = typ_var_f Y ->
  exists X, U = typ_var_f X /\ f X = typ_var_f Y.
Proof.
  intros Γ f U Y HU Heq. destruct U;
    cbn [ground_type view_typ map_type_names binding_position] in Heq; try discriminate.
  eauto.
Qed.

Local Lemma ground_arrow_alias_variable : forall X X1 X2,
  subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X) =
  typ_arrow (typ_var_f X1) (typ_var_f X2).
Proof.
  intros. unfold subst_typ_in_typ. simpl.
  destruct (@eq_dec atom _ X X); congruence.
Qed.

Local Lemma substitute_an_arrow : forall T X A B,
  exists A' B', subst_typ_in_typ T X (typ_arrow A B) = typ_arrow A' B'.
Proof. intros. unfold subst_typ_in_typ. simpl. repeat eexists. Qed.

Local Lemma ground_tabs_shape : forall Σ f v e A,
  scoped_a_exp Σ v ->
  ground_exp f v = exp_tabs binder_label (exp_anno e A) ->
  exists b body T, v = exp_tabs b (exp_anno body T) /\
    expression_image f (view_exp (b :: nil) body) = e /\ type_image f (view_typ (b :: nil) T) = A.
Proof.
  intros Σ f v e A Hv Heq. destruct v;
    cbn [ground_exp view_exp map_exp_names] in Heq; try discriminate.
  destruct v; try contradiction; cbn [ground_exp view_exp map_exp_names] in Heq; try discriminate.
  injection Heq; eauto 10.
Qed.

Local Lemma execute_sub_all_left : forall E Γ K f b A B AV BV T,
  scoped_worklist (work_sub (typ_all b A) B ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  type_image f (view_typ (b :: nil) A) = AV -> ground_type f B = BV ->
  weak_view E BV -> d_mono_typ E T ->
  executable_queue (work_sub (instantiate_view 0 T AV) BV at_env E then_queue K) ->
  a_wl_red (work_sub (typ_all b A) B ⫤ᵃ Γ).
Proof.
  intros E Γ K f b A B AV BV T Hsc Hmodel HE HK HA HB Hw Hmono IH.
  simpl in Hsc. destruct Hsc as (_ & [HdA HdB] & Hsc).
  apply a_wl_red__sub_alll with (L := dom (awl_to_aenv Γ)).
  - eapply weak_view_is_algorithmic; try eassumption. now rewrite HE, HB.
  - intros X HX. pose proof (update_fresh_assignment _ f X T Hsc Hmodel HX) as Hupd.
    set (g := assign_type f X T) in *.
    destruct Hupd as (Hg & Hagree & Hmg & Henv & Hqueue).
    assert (Hnew : well_chosen g (X ~ᵃ ⬒ ;ᵃ Γ)).
    { apply assignment_existential. rewrite Hg, Henv, HE. auto. }
    assert (Ho : scoped_a_type (awl_to_aenv (X ~ᵃ ⬒ ;ᵃ Γ)) (typ_all b A))
      by (simpl; eauto using a_type_scope_weaken, context_head_weaken).
    eapply IH with (f := g).
    + fresh_work_scope.
    + exact Hnew.
    + cbn [chosen_queue chosen_environment map_work].
      rewrite Henv, Hqueue, HE, HK.
      rewrite (ground_type_agreement B _ g f HdB Hagree), HB.
      rewrite (assignment_open_type _ _ _ _ (typ_var_f X) Hnew Ho I), image_typ_var_f, Hg.
      assert (HEq : type_image g (view_typ (b::nil) A) = AV).
      { pose proof (ground_type_agreement (typ_all b A) _ g f HdA Hagree) as Heq.
        change (typ_all binder_label (type_image g (view_typ (b::nil) A)) =
                typ_all binder_label (type_image f (view_typ (b::nil) A))) in Heq.
        congruence. }
      now rewrite HEq.
Qed.

Local Lemma execute_sub_two_alls : forall E Γ K f LL a b A B AV BV,
  scoped_worklist (work_sub (typ_all a A) (typ_all b B) ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  type_image f (view_typ (a :: nil) A) = AV -> type_image f (view_typ (b :: nil) B) = BV ->
  (forall x, x `notin` LL -> executable_queue
    (work_sub (instantiate_view 0 (typ_var_f x) AV) (instantiate_view 0 (typ_var_f x) BV)
      at_env (x ~ dbind_stvar_empty ++ E) then_queue K)) ->
  a_wl_red (work_sub (typ_all a A) (typ_all b B) ⫤ᵃ Γ).
Proof.
  intros E Γ K f LL a b A B AV BV Hsc Hmodel HE HK HA HB IH.
  simpl in Hsc. destruct Hsc as (_ & [HdA HdB] & Hsc).
  apply a_wl_red__sub_all with (L := union LL (dom (awl_to_aenv Γ))).
  intros X HX. pose proof (update_fresh_assignment _ f X (typ_var_f X) Hsc Hmodel ltac:(fsetdec)) as Hupd.
  set (g := assign_type f X (typ_var_f X)) in *.
  destruct Hupd as (Hg & Hagree & Hmg & Henv & Hqueue).
  assert (Hnew : well_chosen g (X ~ᵃ ■ ;ᵃ Γ)) by (split; assumption).
  assert (HoA : scoped_a_type (awl_to_aenv (X ~ᵃ ■ ;ᵃ Γ)) (typ_all a A))
    by (simpl; eauto using a_type_scope_weaken, context_head_weaken).
  assert (HoB : scoped_a_type (awl_to_aenv (X ~ᵃ ■ ;ᵃ Γ)) (typ_all b B))
    by (simpl; eauto using a_type_scope_weaken, context_head_weaken).
  eapply (IH X ltac:(fsetdec)) with (f := g).
  - fresh_work_scope.
  - exact Hnew.
  - cbn [chosen_queue chosen_environment map_work]. rewrite Henv, Hqueue, HE, HK.
    rewrite (assignment_open_type _ _ _ _ (typ_var_f X) Hnew HoA I),
            (assignment_open_type _ _ _ _ (typ_var_f X) Hnew HoB I), !image_typ_var_f, Hg.
    pose proof (ground_type_agreement (typ_all a A) _ g f HdA Hagree) as HEA.
    pose proof (ground_type_agreement (typ_all b B) _ g f HdB Hagree) as HEB.
    change (typ_all binder_label (type_image g (view_typ (a :: nil) A)) = typ_all binder_label (type_image f (view_typ (a :: nil) A))) in HEA.
    change (typ_all binder_label (type_image g (view_typ (b :: nil) B)) = typ_all binder_label (type_image f (view_typ (b :: nil) B))) in HEB.
    injection HEA as HA'. injection HEB as HB'. now rewrite HA', HB', HA, HB.
Qed.

Local Lemma execute_match_all : forall E Γ K f b A cd AV cdV T,
  scoped_worklist (work_infabs (typ_all b A) cd ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  type_image f (view_typ (b :: nil) A) = AV -> map_contd (ground_type f) (ground_exp f) cd = cdV ->
  d_mono_typ E T ->
  executable_queue (work_infabs (instantiate_view 0 T AV) cdV at_env E then_queue K) ->
  a_wl_red (work_infabs (typ_all b A) cd ⫤ᵃ Γ).
Proof.
  intros E Γ K f b A cd AV cdV T Hsc Hmodel HE HK HA Hcd Hmono IH.
  simpl in Hsc. destruct Hsc as (Hnr & [HdA Hdcd] & Hsc).
  apply a_wl_red__infabs_all with (L := dom (awl_to_aenv Γ)).
  intros X HX. pose proof (update_fresh_assignment _ f X T Hsc Hmodel HX) as Hupd.
  set (g := assign_type f X T) in *.
  destruct Hupd as (Hg & Hagree & Hmg & Henv & Hqueue).
  assert (Hnew : well_chosen g (X ~ᵃ ⬒ ;ᵃ Γ)).
  { apply assignment_existential. rewrite Hg, Henv, HE. auto. }
  assert (Ho : scoped_a_type (awl_to_aenv (X ~ᵃ ⬒ ;ᵃ Γ)) (typ_all b A))
    by (simpl; eauto using a_type_scope_weaken, context_head_weaken).
  eapply IH with (f := g).
  - fresh_work_scope.
  - exact Hnew.
  - cbn [chosen_queue chosen_environment map_work]. rewrite Henv, Hqueue, HE, HK.
    rewrite ((proj2 ground_cont_agreement) cd _ g f Hdcd Hagree), Hcd.
    rewrite (assignment_open_type _ _ _ _ (typ_var_f X) Hnew Ho I), image_typ_var_f, Hg.
    pose proof (ground_type_agreement (typ_all b A) _ g f HdA Hagree) as HEq.
    change (typ_all binder_label (type_image g (view_typ (b :: nil) A)) = typ_all binder_label (type_image f (view_typ (b :: nil) A))) in HEq.
    cbn [app one]. congruence.
Qed.

Local Lemma execute_tapp_all : forall E Γ K f b A B cs AV BV csV,
  scoped_worklist (work_inftapp (typ_all b A) B cs ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  type_image f (view_typ (b :: nil) A) = AV -> ground_type f B = BV ->
  map_conts (ground_type f) (ground_exp f) cs = csV ->
  executable_queue (work_applys csV (instantiate_view 0 BV AV) at_env E then_queue K) ->
  a_wl_red (work_inftapp (typ_all b A) B cs ⫤ᵃ Γ).
Proof.
  intros E Γ K f b A B cs AV BV csV Hsc Hmodel HE HK HA HB Hcs IH.
  simpl in Hsc. destruct Hsc as (Hnr & (HdA & HdB & Hdc) & Hsc).
  apply a_wl_red__inftapp_all. eapply IH with (f := f).
  - simpl. repeat split; auto. eapply scope_open_typ; [intros x H; exact H|exact HdA|exact HdB].
  - exact Hmodel.
  - cbn [chosen_queue map_work]. rewrite HE, HK, Hcs.
    assert (HC : no_exterior B) by (eapply scoped_implies_clean; exact HdB).
    now rewrite (assignment_open_type Γ f b A B Hmodel HdA HC), HA, HB.
Qed.

Local Lemma execute_check_lambda : forall E Γ K f e A B ev AV BV LL,
  scoped_worklist (work_check (exp_abs e) (typ_arrow A B) ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  ground_exp f e = ev -> ground_type f A = AV -> ground_type f B = BV ->
  (forall x, x `notin` LL -> executable_queue
    (work_check (term_open_view ev x) BV at_env (x ~ dbind_typ AV ++ E) then_queue K)) ->
  a_wl_red (work_check (exp_abs e) (typ_arrow A B) ⫤ᵃ Γ).
Proof.
  intros E Γ K f e A B ev AV BV LL Hsc HM HE HK He HA HB IH.
  simpl in Hsc. destruct Hsc as (Hnr & [Hbody Hty] & Hsc).
  destruct Hty as [HtyA HtyB].
  apply a_wl_red__chk_absarrow with (L := union LL (dom (awl_to_aenv Γ))).
  intros x Hx. eapply (IH x ltac:(fsetdec)) with (f := f).
  - fresh_work_scope.
  - exact HM.
  - cbn [chosen_queue chosen_environment map_work]. now rewrite ground_term_open, HE, HK, He, HA, HB.
Qed.

Local Lemma execute_check_lambda_top : forall E Γ K f e ev LL,
  scoped_worklist (work_check (exp_abs e) typ_top ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K -> ground_exp f e = ev ->
  (forall x, x `notin` LL -> executable_queue
    (work_check (term_open_view ev x) typ_top at_env (x ~ dbind_typ typ_bot ++ E) then_queue K)) ->
  a_wl_red (work_check (exp_abs e) typ_top ⫤ᵃ Γ).
Proof.
  intros E Γ K f e ev LL Hsc HM HE HK He IH.
  apply a_wl_red__chk_abstop with (L := union LL (dom (awl_to_aenv Γ))).
  intros x Hx. eapply (IH x ltac:(fsetdec)) with (f := f).
  - fresh_work_scope.
  - exact HM.
  - cbn [chosen_queue chosen_environment map_work]. now rewrite ground_term_open, HE, HK, He.
Qed.

Local Lemma execute_infer_lambda : forall E Γ K f e ev cs csV A B LL,
  scoped_worklist (work_infer (exp_abs e) cs ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  ground_exp f e = ev -> map_conts (ground_type f) (ground_exp f) cs = csV ->
  d_mono_typ E A -> d_mono_typ E B ->
  (forall x, x `notin` LL -> executable_queue
    (work_check (term_open_view ev x) B at_env (x ~ dbind_typ A ++ E)
      then_queue work_applys csV (typ_arrow A B) at_env E then_queue K)) ->
  a_wl_red (work_infer (exp_abs e) cs ⫤ᵃ Γ).
Proof.
  intros E Γ K f e ev cs csV A B LL Hsc HM HE HK He Hcs HA HB IH.
  simpl in Hsc. destruct Hsc as (Hnr & [Hbody Hdc] & Hsc).
  apply a_wl_red__inf_abs_mono with (L := union LL (dom (awl_to_aenv Γ))).
  intros x Hx X1 H1 X2 H2.
  destruct (fresh_arrow_assignments Γ f X1 X2 A B Hsc HM ltac:(fsetdec) ltac:(fsetdec)
    ltac:(now rewrite HE) ltac:(now rewrite HE)) as (g & HG & HG1 & HG2 & Hpt & Henv & Hq).
  eapply (IH x ltac:(fsetdec)) with (f := g).
  - fresh_work_scope.
  - exact HG.
  - cbn [chosen_queue chosen_environment map_work]. rewrite Henv, Hq, HE, HK.
    rewrite ((proj1 ground_cont_agreement) cs _ g f Hdc Hpt), Hcs.
    rewrite ground_term_open, (ground_exp_agreement e _ g f Hbody Hpt), He.
    now rewrite image_typ_arrow, !image_typ_var_f, HG1, HG2.
Qed.

Local Lemma execute_infer_tabs : forall E Γ K f b e A cs ev AV csV LL,
  scoped_worklist (work_infer (exp_tabs b (exp_anno e A)) cs ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  expression_image f (view_exp (b :: nil) e) = ev -> type_image f (view_typ (b :: nil) A) = AV ->
  map_conts (ground_type f) (ground_exp f) cs = csV ->
  (forall X, X `notin` LL -> executable_queue
    (work_check (instantiate_exp_view 0 (typ_var_f X) ev) (instantiate_view 0 (typ_var_f X) AV)
      at_env (X ~ dbind_tvar_empty ++ E) then_queue
        work_applys csV (typ_all binder_label AV) at_env E then_queue K)) ->
  a_wl_red (work_infer (exp_tabs b (exp_anno e A)) cs ⫤ᵃ Γ).
Proof.
  intros E Γ K f b e A cs ev AV csV LL Hsc HM HE HK He HA Hcs IH.
  simpl in Hsc. destruct Hsc as (Hnr & [Hbody Hdc] & Hsc).
  assert (HD : scoped_a_type (awl_to_aenv Γ) (typ_all b A)).
  { destruct Hbody as (HS & _ & HD). split; assumption. }
  apply a_wl_red__inf_tabs with (L := union LL (dom (awl_to_aenv Γ))).
  intros X HX. pose proof (update_fresh_assignment _ f X (typ_var_f X) Hsc HM ltac:(fsetdec)) as Hupd.
  set (g := assign_type f X (typ_var_f X)) in *.
  destruct Hupd as (Hg & Hagree & Hmg & Henv & Hqueue).
  assert (Hnew : well_chosen g (X ~ᵃ □ ;ᵃ Γ)) by (split; assumption).
  assert (Ho : scoped_a_type (awl_to_aenv (X ~ᵃ □ ;ᵃ Γ)) (typ_all b A))
    by (simpl; eauto using a_type_scope_weaken, context_head_weaken).
  assert (Heo : scoped_a_exp (awl_to_aenv (X ~ᵃ □ ;ᵃ Γ)) (exp_tabs b (exp_anno e A)))
    by (simpl; eauto using a_exp_scope_weaken, context_head_weaken).
  eapply (IH X ltac:(fsetdec)) with (f := g).
  - fresh_work_scope.
  - exact Hnew.
  - cbn [chosen_queue chosen_environment map_work]. rewrite Henv, Hqueue, HE, HK.
    rewrite ((proj1 ground_cont_agreement) cs _ g f Hdc Hagree), Hcs.
    rewrite (assignment_open_expr _ _ _ _ _ (typ_var_f X) Hnew Heo I),
            (assignment_open_type _ _ _ _ (typ_var_f X) Hnew Ho I), !image_typ_var_f, Hg.
    pose proof (ground_exp_agreement (exp_tabs b (exp_anno e A)) _ g f Hbody Hagree) as HEq.
    change (exp_tabs binder_label (exp_anno (expression_image g (view_exp (b :: nil) e)) (type_image g (view_typ (b :: nil) A))) =
      exp_tabs binder_label (exp_anno (expression_image f (view_exp (b :: nil) e)) (type_image f (view_typ (b :: nil) A)))) in HEq.
    change (ground_type g (typ_all b A)) with (typ_all binder_label (type_image g (view_typ (b :: nil) A))).
    injection HEq as He' HA'. now rewrite He', HA', He, HA.
Qed.

Local Lemma ready_arrow_match : forall Γ f A B cd AV BV cdV E K,
  scoped_worklist (work_infabs (typ_arrow A B) cd ⫤ᵃ Γ) ->
  well_chosen f (work_infabs (typ_arrow A B) cd ⫤ᵃ Γ) ->
  chosen_queue f (work_infabs (typ_arrow A B) cd ⫤ᵃ Γ) =
    (work_infabs (typ_arrow AV BV) cdV at_env E then_queue K) ->
  executable_queue (work_applyd cdV AV BV at_env E then_queue K) ->
  a_wl_red (work_infabs (typ_arrow A B) cd ⫤ᵃ Γ).
Proof.
  intros Γ f A B cd AV BV cdV E K Hsc Hmod HQ IH.
  destruct (queue_head_components _ _ _ _ _ _ HQ) as (HE & HH & HK).
  cbn [map_work] in HH. rewrite image_typ_arrow in HH. injection HH as HA HB Hcd.
  apply a_wl_red__infabs_arr. eapply IH with (f := f).
  - simpl in *. destruct Hsc as (Hnr & [[Hsa Hsb] Hsd] & Hsc). tauto.
  - exact Hmod.
  - cbn [chosen_queue map_work]. now rewrite HE, HK, HA, HB, Hcd.
Qed.

Local Lemma ready_arrow_subtype : forall Γ f A B C D AV BV CV DV E K,
  scoped_worklist (work_sub (typ_arrow A B) (typ_arrow C D) ⫤ᵃ Γ) ->
  well_chosen f (work_sub (typ_arrow A B) (typ_arrow C D) ⫤ᵃ Γ) ->
  chosen_queue f (work_sub (typ_arrow A B) (typ_arrow C D) ⫤ᵃ Γ) =
    (work_sub (typ_arrow AV BV) (typ_arrow CV DV) at_env E then_queue K) ->
  executable_queue (work_sub BV DV at_env E then_queue work_sub CV AV at_env E then_queue K) ->
  a_wl_red (work_sub (typ_arrow A B) (typ_arrow C D) ⫤ᵃ Γ).
Proof.
  intros Γ f A B C D AV BV CV DV E K Hsc Hmod HQ IH.
  destruct (queue_head_components _ _ _ _ _ _ HQ) as (HE & HH & HK).
  cbn [map_work] in HH. rewrite !image_typ_arrow in HH. injection HH as HA HB HC HD.
  apply a_wl_red__subarrow. eapply IH with (f := f).
  - simpl in *. destruct Hsc as (_ & [[Hsa Hsb] [Hsc Hsd]] & HT). tauto.
  - exact Hmod.
  - cbn [chosen_queue chosen_environment map_work]. now rewrite HE, HK, HA, HB, HC, HD.
Qed.

Local Lemma execute_match_arrow_from_existential : forall Γ f X cd A B cdV E K,
  scoped_worklist (work_infabs (typ_var_f X) cd ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  f X = typ_arrow A B -> map_contd (ground_type f) (ground_exp f) cd = cdV ->
  d_mono_typ E A -> d_mono_typ E B ->
  executable_queue (work_applyd cdV A B at_env E then_queue K) ->
  a_wl_red (work_infabs (typ_var_f X) cd ⫤ᵃ Γ).
Proof.
  intros Γ f X cd A B cdV E K Hsc Hmod HE HK HX HxShape Hcd HA HB IH.
  simpl in Hsc. destruct Hsc as (Hnr & [_ HsCd] & Hsc).
  apply a_wl_red__infabs_etvar with (L := dom (awl_to_aenv Γ)); auto.
  intros X1 H1 X2 H2 P S Hsplit.
  destruct (fresh_arrow_assignments Γ f X1 X2 A B Hsc Hmod H1 H2 ltac:(now rewrite HE) ltac:(now rewrite HE))
    as (g & HG & Hg1 & Hg2 & Hpt & Henv & Hq).
  set (W := work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd ⫤ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ) in *.
  assert (Hw : scoped_worklist W) by (unfold W; fresh_work_scope).
  assert (Hmx : g X = typ_arrow (g X1) (g X2)) by
    (rewrite Hg1, Hg2, (Hpt _ (binds_In _ _ _ _ HX)); exact HxShape).
  assert (Hbx1 : binds X1 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
  assert (Hbx2 : binds X2 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
  pose proof (binds_In _ _ _ _ HX) as Hentry.
  destruct (queue_after_arrow_alias _ _ _ _ _ _ _ Hw HG Hsplit Hbx1 Hbx2 ltac:(fsetdec) ltac:(fsetdec) Hmx) as (HR & HM & HQ).
  assert (HgoalQueue : chosen_queue g W = (work_infabs (typ_arrow A B) cdV at_env E then_queue K)).
  { unfold W. cbn [chosen_queue chosen_environment map_work].
    rewrite ((proj2 ground_cont_agreement) cd _ g f HsCd Hpt), Hcd, Henv, HE, Hq, HK.
    now rewrite image_typ_arrow, !image_typ_var_f, Hg1, Hg2. }
  rewrite HgoalQueue in HQ.
  unfold W in Hsplit. apply substitute_work_first in Hsplit as [R ->].
  cbn [subst_typ_in_aworklist subst_typ_in_work awl_app] in HR, HM, HQ |- *.
  destruct (substitute_an_arrow (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X1) (typ_var_f X2)) as (U & V & Hsub).
  rewrite Hsub in HR, HM, HQ |- *. eauto using ready_arrow_match.
Qed.

Local Lemma execute_subtype_arrow_alias_left : forall Γ f X C D A B CV DV E K,
  scoped_worklist (work_sub (typ_var_f X) (typ_arrow C D) ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  f X = typ_arrow A B -> ground_type f C = CV -> ground_type f D = DV ->
  d_mono_typ E A -> d_mono_typ E B -> ~ d_mono_typ E (typ_arrow CV DV) ->
  executable_queue (work_sub B DV at_env E then_queue work_sub CV A at_env E then_queue K) ->
  a_wl_red (work_sub (typ_var_f X) (typ_arrow C D) ⫤ᵃ Γ).
Proof.
  intros Γ f X C D A B CV DV E K Hsc Hmod HE HK HX HxShape HC HD HA HB Hnmono IH.
  assert (Hother : scoped_a_type (awl_to_aenv Γ) (typ_arrow C D)) by (simpl in Hsc; tauto).
  assert (Hprefix : scoped_worklist Γ) by (simpl in Hsc; tauto).
  apply a_wl_red__sub_arrow1 with (L := dom (awl_to_aenv Γ)); auto.
  - intro Hm. apply Hnmono. pose proof (assignment_ground_mono Γ f _ Hm Hmod) as Hm'.
    now rewrite HE, image_typ_arrow, HC, HD in Hm'.
  - intros X1 H1 X2 H2 P S Hsplit.
    destruct (fresh_arrow_assignments Γ f X1 X2 A B Hprefix Hmod H1 H2 ltac:(now rewrite HE) ltac:(now rewrite HE))
      as (g & HG & Hg1 & Hg2 & Hpt & Henv & Hq).
    set (W := work_sub (typ_var_f X) (typ_arrow C D) ⫤ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ) in *.
    assert (Hw : scoped_worklist W) by (unfold W; simpl in Hsc; split_context_conjunctions; fresh_work_scope).
    assert (Hmx : g X = typ_arrow (g X1) (g X2)) by
      (rewrite Hg1, Hg2, (Hpt _ (binds_In _ _ _ _ HX)); exact HxShape).
    assert (Hbx1 : binds X1 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
    assert (Hbx2 : binds X2 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
    pose proof (binds_In _ _ _ _ HX) as Hentry.
    destruct (queue_after_arrow_alias _ _ _ _ _ _ _ Hw HG Hsplit Hbx1 Hbx2 ltac:(fsetdec) ltac:(fsetdec) Hmx) as (HR & HM & HQ).
    assert (HgoalQueue : chosen_queue g W = (work_sub (typ_arrow A B) (typ_arrow CV DV) at_env E then_queue K)).
    { unfold W. cbn [chosen_queue chosen_environment map_work].
      rewrite Henv, HE, Hq, HK, (ground_type_agreement (typ_arrow C D) _ g f Hother Hpt).
      now rewrite image_typ_arrow, HC, HD, image_typ_var_f, (Hpt _ Hentry), HxShape. }
    rewrite HgoalQueue in HQ.
    unfold W in Hsplit. apply substitute_work_first in Hsplit as [R ->].
    cbn [subst_typ_in_aworklist subst_typ_in_work awl_app] in HR, HM, HQ |- *.
    rewrite ground_arrow_alias_variable in HR, HM, HQ |- *.
    destruct (substitute_an_arrow (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C D) as (U & V & Hsub).
    rewrite Hsub in HR, HM, HQ |- *. eauto using ready_arrow_subtype.
Qed.

Local Lemma execute_subtype_arrow_alias_right : forall Γ f X C D A B CV DV E K,
  scoped_worklist (work_sub (typ_arrow C D) (typ_var_f X) ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  f X = typ_arrow A B -> ground_type f C = CV -> ground_type f D = DV ->
  d_mono_typ E A -> d_mono_typ E B -> ~ d_mono_typ E (typ_arrow CV DV) ->
  executable_queue (work_sub DV B at_env E then_queue work_sub A CV at_env E then_queue K) ->
  a_wl_red (work_sub (typ_arrow C D) (typ_var_f X) ⫤ᵃ Γ).
Proof.
  intros Γ f X C D A B CV DV E K Hsc Hmod HE HK HX HxShape HC HD HA HB Hnmono IH.
  assert (Hother : scoped_a_type (awl_to_aenv Γ) (typ_arrow C D)) by (simpl in Hsc; tauto).
  assert (Hprefix : scoped_worklist Γ) by (simpl in Hsc; tauto).
  apply a_wl_red__sub_arrow2 with (L := dom (awl_to_aenv Γ)); auto.
  - intro Hm. apply Hnmono. pose proof (assignment_ground_mono Γ f _ Hm Hmod) as Hm'.
    now rewrite HE, image_typ_arrow, HC, HD in Hm'.
  - intros X1 H1 X2 H2 P S Hsplit.
    destruct (fresh_arrow_assignments Γ f X1 X2 A B Hprefix Hmod H1 H2 ltac:(now rewrite HE) ltac:(now rewrite HE))
      as (g & HG & Hg1 & Hg2 & Hpt & Henv & Hq).
    set (W := work_sub (typ_arrow C D) (typ_var_f X) ⫤ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ) in *.
    assert (Hw : scoped_worklist W) by (unfold W; simpl in Hsc; split_context_conjunctions; fresh_work_scope).
    assert (Hmx : g X = typ_arrow (g X1) (g X2)) by
      (rewrite Hg1, Hg2, (Hpt _ (binds_In _ _ _ _ HX)); exact HxShape).
    assert (Hbx1 : binds X1 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
    assert (Hbx2 : binds X2 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
    pose proof (binds_In _ _ _ _ HX) as Hentry.
    destruct (queue_after_arrow_alias _ _ _ _ _ _ _ Hw HG Hsplit Hbx1 Hbx2 ltac:(fsetdec) ltac:(fsetdec) Hmx) as (HR & HM & HQ).
    assert (HgoalQueue : chosen_queue g W = (work_sub (typ_arrow CV DV) (typ_arrow A B) at_env E then_queue K)).
    { unfold W. cbn [chosen_queue chosen_environment map_work].
      rewrite Henv, HE, Hq, HK, (ground_type_agreement (typ_arrow C D) _ g f Hother Hpt).
      now rewrite image_typ_arrow, HC, HD, image_typ_var_f, (Hpt _ Hentry), HxShape. }
    rewrite HgoalQueue in HQ.
    unfold W in Hsplit. apply substitute_work_first in Hsplit as [R ->].
    cbn [subst_typ_in_aworklist subst_typ_in_work awl_app] in HR, HM, HQ |- *.
    rewrite ground_arrow_alias_variable in HR, HM, HQ |- *.
    destruct (substitute_an_arrow (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C D) as (U & V & Hsub).
    rewrite Hsub in HR, HM, HQ |- *. eauto using ready_arrow_subtype.
Qed.

Local Lemma execute_check_lambda_alias : forall E Γ K f e ev X A B LL,
  scoped_worklist (work_check (exp_abs e) (typ_var_f X) ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  ground_exp f e = ev -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  f X = typ_arrow A B -> d_mono_typ E A -> d_mono_typ E B ->
  (forall x, x `notin` LL -> executable_queue
    (work_check (term_open_view ev x) B at_env (x ~ dbind_typ A ++ E) then_queue K)) ->
  a_wl_red (work_check (exp_abs e) (typ_var_f X) ⫤ᵃ Γ).
Proof.
  intros E Γ K f e ev X A B LL Hsc Hmod HE HK He HX HxShape HA HB IH.
  simpl in Hsc. destruct Hsc as (Hnr & [Hbody _] & Hsc).
  apply a_wl_red__chk_absetvar with (L := union LL (dom (awl_to_aenv Γ))); auto.
  intros x Hx X1 H1 X2 H2 P S Hsplit.
  destruct (fresh_arrow_assignments Γ f X1 X2 A B Hsc Hmod ltac:(fsetdec) ltac:(fsetdec)
    ltac:(now rewrite HE) ltac:(now rewrite HE)) as (g & HG & Hg1 & Hg2 & Hpt & Henv & Hq).
  set (W := work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2)
      ⫤ᵃ x ~ᵃ typ_var_f X1 ;ᵃ X2 ~ᵃ ⬒ ;ᵃ X1 ~ᵃ ⬒ ;ᵃ Γ) in *.
  assert (Hw : scoped_worklist W) by (unfold W; fresh_work_scope).
  assert (Hmx : g X = typ_arrow (g X1) (g X2)) by
    (rewrite Hg1, Hg2, (Hpt _ (binds_In _ _ _ _ HX)); exact HxShape).
  assert (Hbx1 : binds X1 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
  assert (Hbx2 : binds X2 abind_etvar_empty (awl_to_aenv W)) by (unfold W; simpl; auto using binds_cons_2, binds_cons_3).
  pose proof (binds_In _ _ _ _ HX) as Hentry.
  destruct (queue_after_arrow_alias _ _ _ _ _ _ _ Hw HG Hsplit Hbx1 Hbx2 ltac:(fsetdec) ltac:(fsetdec) Hmx) as (HR & HM & HQ).
  eapply (IH x ltac:(fsetdec)) with (f := g); [exact HR|exact HM|].
  rewrite HQ. unfold W. cbn [chosen_queue chosen_environment map_work].
  rewrite Henv, Hq, HE, HK. rewrite ground_term_open, (ground_exp_agreement e _ g f Hbody Hpt), He.
  now rewrite !image_typ_var_f, Hg1, Hg2.
Qed.

Local Lemma execute_single_continuation : forall Γ f E K cs C A B w,
  scoped_worklist (work_applys cs A ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  map_conts (ground_type f) (ground_exp f) cs = C -> ground_type f A = B ->
  apply_conts C B w -> executable_queue (w at_env E then_queue K) ->
  a_wl_red (work_applys cs A ⫤ᵃ Γ).
Proof.
  intros Γ f E K cs C A B w Hsc HS HE HK HC HA Happ IH.
  assert (Hraw : exists v, apply_conts cs A v) by (destruct cs; eexists; constructor).
  destruct Hraw as [v Hv].
  assert (Hground : apply_conts C B (map_work (ground_type f) (ground_exp f) v)).
  { rewrite <- HC, <- HA. destruct Hv; constructor. }
  assert (Himage : map_work (ground_type f) (ground_exp f) v = w).
  { destruct Hground; inversion Happ; subst; reflexivity. }
  eapply a_wl_red__applys; [exact Hv|].
  eapply IH with (f := f).
  - destruct Hv; simpl in *; tauto.
  - exact HS.
  - cbn [chosen_queue]. now rewrite HE, HK, Himage.
Qed.

Local Lemma execute_double_continuation : forall Γ f E K cd C A B AV BV w,
  scoped_worklist (work_applyd cd A B ⫤ᵃ Γ) -> well_chosen f Γ ->
  chosen_environment f Γ = E -> chosen_queue f Γ = K ->
  map_contd (ground_type f) (ground_exp f) cd = C -> ground_type f A = AV -> ground_type f B = BV ->
  apply_contd C AV BV w -> executable_queue (w at_env E then_queue K) ->
  a_wl_red (work_applyd cd A B ⫤ᵃ Γ).
Proof.
  intros Γ f E K cd C A B AV BV w Hsc HS HE HK HC HA HB Happ IH.
  assert (Hraw : exists v, apply_contd cd A B v) by (destruct cd; eexists; constructor).
  destruct Hraw as [v Hv].
  assert (Hground : apply_contd C AV BV (map_work (ground_type f) (ground_exp f) v)).
  { rewrite <- HC, <- HA, <- HB. destruct Hv; constructor. }
  assert (Himage : map_work (ground_type f) (ground_exp f) v = w).
  { destruct Hground; inversion Happ; subst; reflexivity. }
  eapply a_wl_red__applyd; [exact Hv|].
  eapply IH with (f := f).
  - destruct Hv; simpl in *; tauto.
  - exact HS.
  - cbn [chosen_queue]. now rewrite HE, HK, Himage.
Qed.

Local Lemma declarative_name_dec : forall (E : denv) (X : atom),
  sumbool (d_mono_typ E (typ_var_f X)) (~ d_mono_typ E (typ_var_f X)).
Proof.
  intros E X.
  assert (H : sumbool (binds X dbind_tvar_empty E) (~ binds X dbind_tvar_empty E)).
  { induction E as [|[y b] E IH].
    - right. intro H. inversion H.
    - destruct IH as [H|H].
      + left. apply binds_cons_3. exact H.
      + destruct b; try solve [right; intro Hb; apply binds_cons_1 in Hb as [[_ Hd]|Hb]; congruence].
        destruct (@eq_dec atom _ X y) as [->|Hne].
        * left. apply binds_cons_2; reflexivity.
        * right. intro Hb. apply binds_cons_1 in Hb as [[He _]|Hb]; congruence. }
  destruct H as [H|H]; [left; auto using d_mono_typ__tvar|right; intro HM; inversion HM; contradiction].
Qed.

Local Ltac expose_queue_head Γ w f Hscope Hmodel Hq :=
  let Hfull := fresh "Hfull" in
  let Henv := fresh "Henv" in
  let Hwork := fresh "Hwork" in
  let HK := fresh "HK" in
  let Hnr := fresh "Hnr" in
  let Hbody := fresh "Hbody" in
  pose proof Hscope as Hfull;
  destruct (queue_head_components _ _ _ _ _ _ Hq) as (Henv & Hwork & HK);
  clear Hq; cbn [scope_work scoped_worklist] in Hscope;
  change (well_chosen f Γ) in Hmodel;
  destruct Hscope as (Hnr & Hbody & Hscope);
  destruct w; cbn [map_work scope_work] in Hwork, Hbody; try discriminate Hwork;
  injection Hwork; clear Hwork; intros;
  split_context_conjunctions.

Local Ltac exclude_nonmono_variable f :=
  match goal with
  | H : f ?X = _, HS : well_chosen f ?Γ, HA : scoped_a_type (awl_to_aenv ?Γ) (typ_var_f ?X) |- _ =>
    let E := fresh in let M := fresh in
    destruct (well_chosen_variable_shape _ _ _ HS HA) as [E|[_ M]];
    [rewrite E in H; discriminate H|rewrite H in M; inversion M]
  end.

Local Ltac raw_type_matching f :=
  repeat match goal with
  | H : ground_type f ?A = typ_top |- _ => is_var A; destruct A; simplify_shapes;
        try discriminate H; try (cbn [ground_type view_typ map_type_names] in H; discriminate H);
        try (exclude_nonmono_variable f); try clear H
  | H : ground_type f ?A = typ_bot |- _ => is_var A; destruct A; simplify_shapes;
        try discriminate H; try (cbn [ground_type view_typ map_type_names] in H; discriminate H);
        try (exclude_nonmono_variable f); try clear H
  | H : ground_type f ?A = typ_intersection _ _ |- _ => is_var A; destruct A; simplify_shapes;
        try discriminate H; try (cbn [ground_type view_typ map_type_names] in H; discriminate H);
        try (exclude_nonmono_variable f); try (injection H; clear H; intros)
  | H : ground_type f ?A = typ_union _ _ |- _ => is_var A; destruct A; simplify_shapes;
        try discriminate H; try (cbn [ground_type view_typ map_type_names] in H; discriminate H);
        try (exclude_nonmono_variable f); try (injection H; clear H; intros)
  end.

Local Ltac raw_expression_matching f :=
  repeat match goal with
  | H : ground_exp f ?e = exp_abs _ |- _ => is_var e; destruct e; simplify_shapes;
        try discriminate H; try (cbn [ground_exp view_exp map_exp_names] in H; discriminate H);
        try (injection H; clear H; intros)
  | H : ground_exp f ?e = exp_app _ _ |- _ => is_var e; destruct e; simplify_shapes;
        try discriminate H; try (cbn [ground_exp view_exp map_exp_names] in H; discriminate H);
        try (injection H; clear H; intros)
  | H : ground_exp f ?e = exp_anno _ _ |- _ => is_var e; destruct e; simplify_shapes;
        try discriminate H; try (cbn [ground_exp view_exp map_exp_names] in H; discriminate H);
        try (injection H; clear H; intros)
  | H : ground_exp f ?e = exp_tapp _ _ |- _ => is_var e; destruct e; simplify_shapes;
        try discriminate H; try (cbn [ground_exp view_exp map_exp_names] in H; discriminate H);
        try (injection H; clear H; intros)
  | H : ground_exp f ?e = exp_var_f _ |- _ => is_var e; destruct e; simplify_shapes;
        try discriminate H; try (cbn [ground_exp view_exp map_exp_names] in H; discriminate H);
        try (injection H; clear H; intros)
  | H : ground_exp f ?e = exp_unit |- _ => is_var e; destruct e; simplify_shapes;
        try discriminate H; try (cbn [ground_exp view_exp map_exp_names] in H; discriminate H);
        try clear H
  end.

Local Ltac execute_next_jobs IH f Hmodel :=
  eapply IH with (f := f);
  [fresh_work_scope;
    try solve [split; assumption | eauto using scoped_term_binding]
  |exact Hmodel|
    cbn [chosen_queue chosen_environment map_work map_conts map_contd]; simplify_shapes; congruence].

Local Ltac execute_flat_case rule IH f Hmodel :=
  eapply rule; execute_next_jobs IH f Hmodel.

Local Lemma executable_declarative_queue : forall K,
  declarative_queue K -> executable_queue K.
Proof.
  intros K H; induction H;
    apply queue_execution_by_head; intros Γ job f Hscope Hmodel Hq;
    try solve [inversion Hq].
  all: expose_queue_head Γ job f Hscope Hmodel Hq.
  all: raw_expression_matching f; raw_type_matching f.
  all: try solve
    [execute_flat_case a_wl_red__sub_top IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_bot IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_intersection1 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_intersection2 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_intersection3 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_union1 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_union2 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__sub_union3 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__chk_sub IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__chk_inter IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__chk_union1 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__chk_union2 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inf_anno IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inf_unit IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inf_tapp IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__infapp IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__infabs_arr IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__infabs_inter1 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__infabs_inter2 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__infabs_union IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__infabsunion IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__unioninfabs IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inftapp_bot IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inftapp_inter1 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inftapp_inter2 IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inftapp_union IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__inftappunion IHdeclarative_queue f Hmodel
    |execute_flat_case a_wl_red__unioninftapp IHdeclarative_queue f Hmodel].

  all: try solve [
    match goal with HM : d_mono_typ ?E ?A, IH : executable_queue ?K |- _ =>
      eapply (execute_mono_comparison E A HM K IH) with (f := f);
      [exact Hfull|exact Hmodel|cbn [chosen_queue map_work]; congruence]
    end].
  all: try solve [
    match goal with HL : ground_type ?ff ?U = typ_var_f ?z, HR : ground_type ?ff ?V = typ_var_f ?z,
      IH : executable_queue ?K |- a_wl_red (work_sub ?U ?V ⫤ᵃ ?Γ) =>
      destruct (declarative_name_dec (chosen_environment f Γ) z) as [Hmono|Hmono];
      [eapply (execute_mono_comparison _ _ Hmono K IH) with (f := f);
       [exact Hfull|exact Hmodel|cbn [chosen_queue map_work]; congruence]|
       destruct (ground_variable_shape Γ f U z ltac:(assumption) HL) as (XU & -> & HXU);
       destruct (ground_variable_shape Γ f V z ltac:(assumption) HR) as (XV & -> & HXV);
       destruct (well_chosen_variable_shape _ f XU Hmodel ltac:(assumption)) as [Hs|[_ Hs]];
       [|rewrite HXU in Hs; contradiction];
       destruct (well_chosen_variable_shape _ f XV Hmodel ltac:(assumption)) as [Ht|[_ Ht]];
       [|rewrite HXV in Ht; contradiction];
       assert (Heq : XU = XV) by congruence; rewrite Heq;
       apply a_wl_red__sub_tvar; exact (IH Γ f Hscope Hmodel HK)]
    end].
  all: try solve [
    match goal with HL : ground_type ?ff ?U = typ_arrow ?AV ?BV, HR : ground_type ?ff ?V = typ_arrow ?CV ?DV,
      Hn : ~d_mono_typ ?E (typ_arrow ?AV ?BV) \/ ~d_mono_typ ?E (typ_arrow ?CV ?DV),
      IH : executable_queue _ |- a_wl_red (work_sub ?U ?V ⫤ᵃ ?Γ) =>
      destruct (ground_arrow_shape Γ f U AV BV ltac:(assumption) Hmodel HL)
        as [(U1 & U2 & -> & HU1 & HU2)|(Xu & -> & HXu & HAu & HBu)];
      destruct (ground_arrow_shape Γ f V CV DV ltac:(assumption) Hmodel HR)
        as [(V1 & V2 & -> & HV1 & HV2)|(Xv & -> & HXv & HAv & HBv)];
      [ eapply ready_arrow_subtype with (f := f); [exact Hfull|exact Hmodel| | exact IH];
        cbn [chosen_queue map_work]; congruence
      | eapply (execute_subtype_arrow_alias_right Γ f Xv U1 U2 CV DV AV BV E) with (K := _) ; try eassumption;
        try solve [exact Hfull|now rewrite <- image_typ_var_f|now rewrite <- Henv];
        destruct Hn as [Hn|Hn]; auto; exfalso; apply Hn; rewrite <- Henv; auto using d_mono_typ__arrow
      | eapply (execute_subtype_arrow_alias_left Γ f Xu V1 V2 AV BV CV DV E) with (K := _) ; try eassumption;
        try solve [exact Hfull|now rewrite <- image_typ_var_f|now rewrite <- Henv];
        destruct Hn as [Hn|Hn]; auto; exfalso; apply Hn; rewrite <- Henv; auto using d_mono_typ__arrow
      | exfalso; destruct Hn as [Hn|Hn]; apply Hn; rewrite <- Henv; auto using d_mono_typ__arrow]
    end].
  all: try solve [
    match goal with HL : ground_type ?ff ?U = typ_all binder_label ?AV,
                    HR : ground_type ?ff ?V = typ_all binder_label ?BV
      |- a_wl_red (work_sub ?U ?V ⫤ᵃ ?Γ) =>
      destruct (ground_all_shape Γ f U AV ltac:(assumption) Hmodel HL) as (a & A0 & -> & HA);
      destruct (ground_all_shape Γ f V BV ltac:(assumption) Hmodel HR) as (b & B0 & -> & HB);
      eapply execute_sub_two_alls; eassumption
    end].
  all: try solve [
    match goal with HL : ground_type ?ff ?U = typ_all binder_label ?AV
      |- a_wl_red (work_sub ?U ?V ⫤ᵃ ?Γ) =>
      destruct (ground_all_shape Γ f U AV ltac:(assumption) Hmodel HL) as (a & A0 & -> & HA);
      eapply execute_sub_all_left; eassumption
    end].
  all: try solve [
    match goal with HR : ground_type ?ff ?U = typ_arrow ?AV ?BV,
      He : ground_exp ?ff ?ev = ?ec |- a_wl_red (work_check (exp_abs ?ev) ?U ⫤ᵃ ?Γ) =>
      destruct (ground_arrow_shape Γ f U AV BV ltac:(assumption) Hmodel HR)
        as [(U1 & U2 & -> & HU1 & HU2)|(Xu & -> & HXu & HAu & HBu)];
      [eapply execute_check_lambda; eassumption|
       eapply execute_check_lambda_alias; try eassumption; eauto;
       try solve [now rewrite <- image_typ_var_f|now rewrite <- Henv]]
    end].
  all: try solve [eapply execute_check_lambda_top; eassumption].
  all: try solve [
    match goal with HX : ground_exp ?ff ?v = exp_tabs binder_label (exp_anno ?ev ?AV)
      |- a_wl_red (work_infer ?v _ ⫤ᵃ ?Γ) =>
      destruct (ground_tabs_shape (awl_to_aenv Γ) f v ev AV ltac:(assumption) HX)
        as (b & body & A0 & -> & He & Ht);
      eapply execute_infer_tabs; eassumption
    end].
  all: try solve [
    match goal with
    | MH : d_mono_typ ?E ?A, NH : d_mono_typ ?E ?B,
      HI : forall x, x `notin` ?L -> executable_queue
        (work_check (term_open_view ?e x) ?B at_env _ then_queue
          work_applys ?cs (typ_arrow ?A ?B) at_env ?E then_queue ?K)
      |- a_wl_red (work_infer (exp_abs ?v) ?C ⫤ᵃ ?G) =>
      apply (execute_infer_lambda E G K f v e C cs A B L); assumption
    end].
  all: try solve [
    match goal with HA : ground_type ?ff ?U = typ_arrow ?AV ?BV, HC : map_contd _ _ ?cd = ?cdV,
      IH : executable_queue _ |- a_wl_red (work_infabs ?U ?cd ⫤ᵃ ?Γ) =>
      destruct (ground_arrow_shape Γ f U AV BV ltac:(assumption) Hmodel HA) as
        [(U1 & U2 & -> & HU1 & HU2)|(Xu & -> & HX & HAu & HBu)];
      [eapply ready_arrow_match with (f := f); [exact Hfull|exact Hmodel| |exact IH];
       cbn [chosen_queue map_work]; congruence|
       eapply execute_match_arrow_from_existential; try eassumption;
       try solve [exact Hfull|now rewrite <- image_typ_var_f|now rewrite <- Henv]]
    end].
  all: try solve [apply a_wl_red__infabs_bot, a_wl_red__infabs_arr; execute_next_jobs IHdeclarative_queue f Hmodel].
  all: try solve [
    match goal with HA : ground_type ?ff ?U = typ_all binder_label ?AV
      |- a_wl_red (work_inftapp ?U _ _ ⫤ᵃ ?Γ) =>
      destruct (ground_all_shape Γ f U AV ltac:(assumption) Hmodel HA) as (a & A0 & -> & Hb);
      eapply execute_tapp_all; eassumption
    end].
  all: try solve [eapply execute_single_continuation; eassumption].
  all: try solve [eapply execute_double_continuation; eassumption].
  all: try solve [
    match goal with
    | H : scoped_a_exp ?E (exp_app ?e1 ?e2) |- _ =>
      change (scoped_a_exp E e1 /\ scoped_a_exp E e2) in H; destruct H;
      execute_flat_case a_wl_red__inf_app IHdeclarative_queue f Hmodel
    end].
  - subst x0.
    rewrite <- Henv in H.
    destruct (chosen_inverse_term_binding Γ f x A H) as (B & Hb & Hg).
    apply (a_wl_red__inf_var Γ x cs0 B Hb).
    eapply IHdeclarative_queue with (f := f).
    + change (no_rigid_bindings (awl_to_aenv Γ) /\
        (scoped_single (awl_to_aenv Γ) cs0 /\ scoped_a_type (awl_to_aenv Γ) B) /\ scoped_worklist Γ).
      pose proof (scoped_term_binding Γ x B Hscope Hb). tauto.
    + exact Hmodel.
    + cbn [chosen_queue map_work]. now rewrite Henv, HK, H1, Hg.
  - destruct (ground_all_shape Γ f A0 A H3 Hmodel H2) as (b & A' & -> & HE).
    exact (execute_match_all E Γ K f b A' cd0 A cd T Hfull Hmodel Henv HK HE H1 H IHdeclarative_queue).
Qed.

Local Definition embed_declarative_binding (b : dbind) : abind :=
  match b with
  | dbind_typ A => abind_var_typ A
  | dbind_tvar_empty => abind_tvar_empty
  | dbind_stvar_empty => abind_stvar_empty
  end.

Local Lemma declarative_type_is_algorithmic : forall Ψ A,
  d_wf_typ Ψ A -> a_wf_typ (map embed_declarative_binding Ψ) A.
Proof.
  intros Ψ A H. induction H;
    eauto using a_wf_typ__unit, a_wf_typ__bot, a_wf_typ__top,
      a_wf_typ__arrow, a_wf_typ__union, a_wf_typ__intersection.
  - apply a_wf_typ__tvar. exact (binds_map _ _ embed_declarative_binding _ _ _ H).
  - apply a_wf_typ__stvar. exact (binds_map _ _ embed_declarative_binding _ _ _ H).
  - apply a_wf_typ__all with (L := L); auto.
Qed.

Local Lemma declarative_exp_is_algorithmic : forall Ψ e,
  d_wf_exp Ψ e -> a_wf_exp (map embed_declarative_binding Ψ) e.
Proof.
  intros Ψ e H. induction H;
    eauto using a_wf_exp__unit, a_wf_exp__app, a_wf_exp__anno, a_wf_exp__tapp,
      declarative_type_is_algorithmic.
  - eapply a_wf_exp__var. exact (binds_map _ _ embed_declarative_binding _ _ _ H).
  - eapply a_wf_exp__abs with (L := L); eauto using declarative_type_is_algorithmic.
  - eapply a_wf_exp__tabs with (L := L); eauto.
Qed.

Local Lemma chosen_solution_reduces : forall Γ f,
  scoped_worklist Γ -> chosen_solution f Γ -> a_wl_red Γ.
Proof.
  intros Γ f Hscope Hmodel.
  exact (executable_declarative_queue _ (solution_schedules_worklist _ _ Hmodel)
    Γ f Hscope (chosen_is_well_chosen _ _ Hmodel) eq_refl).
Qed.

Theorem a_wl_red_chk_completeness : forall e A,
  nil ᵉ⊢ᵈ e ->
  nil ᵗ⊢ᵈ A ->
  nil ⊢ e ⇐ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof.
  intros e A He HA Hcheck.
  pose proof (declarative_exp_is_algorithmic nil e He) as He'.
  pose proof (declarative_type_is_algorithmic nil A HA) as HA'.
  destruct (proj2 (closed_checking_model e A He' HA') Hcheck) as [f Hmodel].
  apply (chosen_solution_reduces _ f); [|exact Hmodel].
  change (no_rigid_bindings nil /\ (scoped_a_exp nil e /\ scoped_a_type nil A) /\ True).
  split; [intros x H; inversion H|].
  exact (conj (conj (algorithmic_annotation_scope nil e He') (algorithmic_type_scope nil A HA')) I).
Qed.

Theorem a_wl_red_inf_completeness : forall e A,
  nil ᵉ⊢ᵈ e ->
  nil ⊢ e ⇒ A ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof.
  intros e A He Hinf.
  pose proof (declarative_exp_is_algorithmic nil e He) as He'.
  destruct (proj2 (closed_inference_model e He') (ex_intro _ A Hinf)) as [f Hmodel].
  apply (chosen_solution_reduces _ f); [|exact Hmodel].
  change (no_rigid_bindings nil /\ (scoped_a_exp nil e /\ True) /\ True).
  split; [intros x H; inversion H|].
  exact (conj (conj (algorithmic_annotation_scope nil e He') I) I).
Qed.
