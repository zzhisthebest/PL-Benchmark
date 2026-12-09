Require Import String Arith Lia Bool List Nat Datatypes.

Require Import terms types subtypes derive.

Set Default Proof Using "Type".

Lemma derive_subtype :
  forall gamma M s t, derive gamma M s -> subtype s t -> derive gamma M t.
Proof.
  intros gamma M s t H. revert t.
  induction H as [gamma x u s Hget Hsub | gamma s Hsub |
                  gamma M N s u HM IH_M HN IH_N]; intros t Hst.
  - eapply derive_ref; [exact Hget | eapply sub_trans; eassumption].
  - apply derive_node. eapply sub_trans; eassumption.
  - eapply derive_app; [|exact HN].
    apply IH_M, sub_funty; [apply sub_zero | exact Hst].
Qed.

Lemma derive_application_inv :
  forall gamma M N t, derive gamma (M @ N) t ->
  exists s, derive gamma M (Funty s t) /\ derive gamma N s.
Proof.
  intros gamma M N t H. inversion H; subst. eauto.
Qed.

Lemma derive_generalize :
  forall gamma M ty x,
    Forall (fun entry => free x (snd entry) = false) gamma ->
    derive gamma M ty -> derive gamma M (All x ty).
Proof.
  intros gamma M ty x Hgamma H.
  induction H as [gamma y u ty Hget Hsub | gamma ty Hsub |
                  gamma M N ty u HM IH_M HN IH_N].
  - assert (Hfree : free x u = false).
    { induction Hgamma as [| [z s] gamma Hs Hgamma IH];
        cbn in Hget; [discriminate |].
      destruct (String.eqb z y); [now inversion Hget; subst | now apply IH]. }
    eapply derive_ref; [exact Hget |].
    apply (sub_trans u (All x u)); [now apply sub_lift | now apply sub_quant].
  - apply derive_node. apply (sub_trans Leaf (All x Leaf)); [apply sub_lift; reflexivity |].
    now apply sub_quant.
  - eapply derive_app; [|now apply IH_N].
    eapply derive_subtype; [now apply IH_M | apply sub_dist].
Qed.

Lemma subtype_asf_arrow :
  forall s a b, subtype s (Funty a b) -> subtype (Asf s) (Funty a b).
Proof.
  intros s a b H. apply (sub_trans _ (Asf (Funty a b))).
  - now apply sub_asf.
  - apply sub_from_asf.
Qed.

Lemma subtype_fork_stem_arrow :
  forall x y a b c,
    subtype x (Funty a (Funty b c)) -> subtype y (Funty a b) ->
    subtype (Fork (Stem x) y) (Funty a c).
Proof.
  intros x y a b c Hx Hy.
  apply (sub_trans _ (Fork (Stem (Funty a (Funty b c))) (Funty a b))).
  - now apply sub_fork; [apply sub_stem |].
  - apply sub_fork_stem.
Qed.

Lemma subtype_eval_arrow :
  forall t, subtype eval_ty (Funty t (Asf t)).
Proof.
  intro t. unfold eval_ty.
  change (subtype (All 0 (Funty (Var 0) (Asf (Var 0))))
                  (replace 0 t (Funty (Var 0) (Asf (Var 0))))).
  apply sub_inst.
Qed.

Lemma subtype_bfff_aug_arrow :
  forall s a b c,
    subtype s (Funty a (Funty b c)) ->
    subtype (bfff_aug s) (Funty a (Funty b c)).
Proof.
  intros s a b c H. unfold bfff_aug.
  apply (sub_trans _ (Funty a (Asf (Funty b c)))).
  - apply (subtype_fork_stem_arrow _ _ a (Funty b c)).
    + apply (sub_trans _ (Funty a eval_ty)).
      * apply sub_fork_leaf.
      * apply sub_funty; [apply sub_zero | apply subtype_eval_arrow].
    + now apply subtype_asf_arrow.
  - apply sub_funty; [apply sub_zero | apply sub_from_asf].
Qed.

Lemma derive_application_left :
  forall M M',
    (forall gamma ty, derive gamma M ty -> derive gamma M' ty) ->
    forall gamma N ty, derive gamma (M @ N) ty -> derive gamma (M' @ N) ty.
Proof.
  intros M M' H gamma N ty Hty.
  apply derive_application_inv in Hty as [u [HM HN]].
  exact (derive_app gamma M' N ty u (H _ _ HM) HN).
Qed.

Lemma derive_application_right :
  forall N N',
    (forall gamma ty, derive gamma N ty -> derive gamma N' ty) ->
    forall gamma M ty, derive gamma (M @ N) ty -> derive gamma (M @ N') ty.
Proof.
  intros N N' H gamma M ty Hty.
  apply derive_application_inv in Hty as [u [HM HN]].
  exact (derive_app gamma M N' ty u HM (H _ _ HN)).
Qed.

Lemma resolve_in_range :
  forall env x y, resolve x env = Some y -> In y (map snd env).
Proof.
  induction env as [| [a b] env IH]; intros x y H; cbn in *.
  - discriminate.
  - destruct (Nat.eqb x a).
    + now inversion H; left.
    + right. now apply (IH x).
Qed.

Lemma same_var_resolved :
  forall env x y,
    NoDup (map snd env) -> resolve x env = Some y ->
    same_var (map (fun p => (snd p, fst p)) env) y x = true.
Proof.
  induction env as [| [a b] env IH]; intros x y Hdup Hres; cbn in *.
  - discriminate.
  - inversion Hdup as [| ? ? Hnotin Htail]; subst.
    destruct (Nat.eqb x a) eqn:Heq.
    + injection Hres as <-. now rewrite Nat.eqb_refl.
    + assert (Hneq : Nat.eqb y b = false).
      { apply Nat.eqb_neq. intro E. subst y.
        apply Hnotin. now apply (resolve_in_range env x). }
      rewrite Hneq. now apply IH.
Qed.

Lemma same_var_unresolved :
  forall env x,
    Forall (fun p => x < snd p) env -> resolve x env = None ->
    same_var (map (fun p => (snd p, fst p)) env) x x = true.
Proof.
  induction env as [| [a b] env IH]; intros x Hfresh Hres; cbn in *.
  - apply Nat.eqb_refl.
  - inversion Hfresh as [| ? ? Hlt Htail]; subst. cbn in Hlt.
    destruct (Nat.eqb x a) eqn:Heq; [discriminate |].
    assert (Hneq : Nat.eqb x b = false) by (apply Nat.eqb_neq; lia).
    rewrite Hneq. now apply IH.
Qed.

Lemma free_above_ceiling : forall t x, ceiling t <= x -> free x t = false.
Proof.
  induction t; intros y Hy; cbn in *; try reflexivity;
    try (apply IHt; lia);
    try (apply Nat.eqb_neq; lia);
    try (rewrite IHt1, IHt2 by lia; reflexivity).
  change (Nat.max (S x) (ceiling t) <= y) in Hy.
  rewrite IHt by lia. apply Bool.andb_false_r.
Qed.

Lemma replace_at_unused_alpha :
  forall t env next x u,
    Forall (fun p => ceiling t <= snd p < next) env ->
    ceiling t <= next -> NoDup (map snd env) ->
    (free x t = false \/ resolve x env <> None \/ u = Var x) ->
    alpha_at (map (fun p => (snd p, fst p)) env) (replace_at env next x u t) t = true.
Proof.
  induction t; intros env next key u Henv Hnext Hdup Hfree; cbn in *.
  - destruct (resolve x env) as [y|] eqn:Hres; cbn.
    + now apply same_var_resolved.
    + destruct (Nat.eqb x key) eqn:Heq.
      * apply Nat.eqb_eq in Heq. subst key.
        destruct Hfree as [H | [H | ->]].
        -- now rewrite Nat.eqb_refl in H.
        -- contradiction.
        -- cbn. apply same_var_unresolved; [|exact Hres].
           eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
      * apply same_var_unresolved; [|exact Hres].
        eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
  - change (Nat.max (S x) (ceiling t) <= next) in Hnext.
    change (Forall (fun p => Nat.max (S x) (ceiling t) <= snd p < next) env) in Henv.
    apply (IHt ((x, next) :: env) (S next) key u).
    + constructor; [cbn; lia |].
      eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
    + lia.
    + constructor; [|exact Hdup].
      change (~ In next (map snd env)).
      rewrite in_map_iff. intros [p [Hp Hin]].
      rewrite Forall_forall in Henv. specialize (Henv p Hin). lazy beta in Henv. lia.
    + change (free key t = false \/
              (if Nat.eqb key x then Some next else resolve key env) <> None \/ u = Var key).
      destruct (Nat.eqb key x) eqn:Heq; [right; left; discriminate |].
      destruct Hfree as [H | H]; [left | now right].
      now simpl in H.
  - apply Bool.andb_true_iff. split.
    + apply IHt1; try assumption; [|lia |].
      * eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
      * destruct Hfree as [H | H]; [left | now right]. now apply Bool.orb_false_iff in H as [].
    + apply IHt2; try assumption; [|lia |].
      * eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
      * destruct Hfree as [H | H]; [left | now right]. now apply Bool.orb_false_iff in H as [].
  - reflexivity.
  - now apply IHt.
  - apply Bool.andb_true_iff. split.
    + apply IHt1; try assumption; [|lia |].
      * eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
      * destruct Hfree as [H | H]; [left | now right]. now apply Bool.orb_false_iff in H as [].
    + apply IHt2; try assumption; [|lia |].
      * eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp; lia.
      * destruct Hfree as [H | H]; [left | now right]. now apply Bool.orb_false_iff in H as [].
  - now apply IHt.
Qed.

Lemma replace_at_fresh_alpha :
  forall t next x u, ceiling t <= next -> ceiling t <= x ->
    alpha (replace_at nil next x u t) t.
Proof.
  intros t next x u Hnext Hkey. unfold alpha.
  apply (replace_at_unused_alpha t nil next x u).
  - constructor.
  - exact Hnext.
  - constructor.
  - left. now apply free_above_ceiling.
Qed.

Lemma alpha_at_reflexive :
  forall t names, alpha_at (map (fun x => (x, x)) names) t t = true.
Proof.
  induction t; intro names; cbn.
  - induction names as [| y names IH]; cbn; [apply Nat.eqb_refl |].
    now destruct (Nat.eqb x y).
  - apply (IHt (x :: names)).
  - now rewrite IHt1, IHt2.
  - reflexivity.
  - apply IHt.
  - now rewrite IHt1, IHt2.
  - apply IHt.
Qed.

Lemma subtype_eager_arrow :
  forall a b, subtype eager_ty (Funty (Funty a b) (Funty a b)).
Proof.
  intros a b. unfold eager_ty.
  set (body := Funty (Funty (Var 1) (Var 0)) (Funty (Var 1) (Var 0))).
  apply (sub_trans _ (replace 0 b (All 1 body))); [apply sub_inst |].
  set (name := Nat.max (ceiling b) 2).
  set (instance := Funty (Funty (Var name) b) (Funty (Var name) b)).
  change (subtype (All name instance) (Funty (Funty a b) (Funty a b))).
  apply (sub_trans _ (replace name a instance)); [apply sub_inst |].
  set (next := Nat.max (ceiling a) (ceiling instance)).
  set (b' := replace_at nil next name a b).
  change (subtype (Funty (Funty (if Nat.eqb name name then a else Var name) b')
                         (Funty (if Nat.eqb name name then a else Var name) b'))
                  (Funty (Funty a b) (Funty a b))).
  rewrite Nat.eqb_refl. apply sub_alpha.
  assert (Ha : alpha_at nil a a = true) by exact (alpha_at_reflexive a nil).
  assert (Hb : alpha b' b).
  { unfold b'. apply replace_at_fresh_alpha.
    - unfold next, instance.
      change (ceiling b <= Nat.max (ceiling a)
              (Nat.max (Nat.max (S name) (ceiling b)) (Nat.max (S name) (ceiling b)))).
      lia.
    - unfold name. lia. }
  unfold alpha in *. cbn -[alpha_at].
  change ((alpha_at nil a a && alpha_at nil b' b) &&
          (alpha_at nil a a && alpha_at nil b' b) = true).
  now rewrite Ha, Hb.
Qed.

Lemma subtype_bffs_aug_arrow :
  forall s a b c,
    subtype s (Funty a (Funty b c)) ->
    subtype (bffs_aug s) (Funty a (Funty b c)).
Proof.
  intros s a b c H. unfold bffs_aug.
  apply (subtype_fork_stem_arrow _ _ a (Funty b c)).
  - apply (sub_trans _ (Funty a eager_ty)).
    + apply sub_fork_leaf.
    + apply sub_funty; [apply sub_zero | apply subtype_eager_arrow].
  - now apply subtype_bfff_aug_arrow.
Qed.

Lemma reduction_preserves_typing_from_head_steps :
  (forall gamma y z ty,
      derive gamma (Node @ Node @ y @ z) ty -> derive gamma y ty) ->
  (forall gamma x y z ty,
      derive gamma (Node @ (Node @ x) @ y @ z) ty ->
      derive gamma (x @ z @ (y @ z)) ty) ->
  (forall gamma w x y ty,
      derive gamma (Node @ (Node @ w @ x) @ y @ Node) ty -> derive gamma w ty) ->
  (forall gamma w x y z ty,
      derive gamma (Node @ (Node @ w @ x) @ y @ (Node @ z)) ty ->
      derive gamma (x @ z) ty) ->
  (forall gamma w x y z1 z2 ty,
      derive gamma (Node @ (Node @ w @ x) @ y @ (Node @ z1 @ z2)) ty ->
      derive gamma (y @ z1 @ z2) ty) ->
  forall M N, t_red1 M N -> forall gamma ty, derive gamma M ty -> derive gamma N ty.
Proof.
  intros Hk Hs Hleaf Hstem Hfork M N Hred.
  induction Hred; intros gamma ty Hty.
  - eapply Hk; exact Hty.
  - now apply Hs.
  - eapply Hleaf; exact Hty.
  - eapply Hstem; exact Hty.
  - eapply Hfork; exact Hty.
  - eapply derive_application_left; eassumption.
  - eapply derive_application_right; eassumption.
Qed.

Lemma subtype_bind_many_body : forall xs t, subtype (bind_many xs t) t.
Proof.
  induction xs as [| x xs IH]; intro t; cbn [bind_many].
  - apply sub_zero.
  - apply (sub_trans _ (bind_many xs t)); [|apply IH].
    apply (sub_trans _ (replace x (Var x) (bind_many xs t))); [apply sub_inst |].
    apply sub_alpha. unfold replace, alpha.
    apply (replace_at_unused_alpha (bind_many xs t) nil _ x (Var x)).
    + constructor.
    + apply Nat.le_max_r.
    + constructor.
    + now right; right.
Qed.

Lemma free_bind_many : forall xs x t, In x xs -> free x (bind_many xs t) = false.
Proof.
  induction xs as [| y xs IH]; intros x t Hin; [contradiction |].
  cbn in *. destruct Hin as [<- | Hin].
  - now rewrite Nat.eqb_refl.
  - now rewrite IH by exact Hin; rewrite Bool.andb_false_r.
Qed.

Lemma subtype_bind_many_result :
  forall xs s a b c,
    (forall x, In x xs -> free x s = false /\ free x a = false /\ free x b = false) ->
    subtype s (Funty a (Funty b c)) -> subtype s (Funty a (Funty b (bind_many xs c))).
Proof.
  induction xs as [| x xs IH]; intros s a b c Hfree Hsub; [exact Hsub |].
  pose proof (Hfree x (or_introl eq_refl)) as [Hs [Ha Hb]].
  assert (Htail : subtype s (Funty a (Funty b (bind_many xs c)))).
  { apply IH; [intros y Hy; now apply Hfree; right | exact Hsub]. }
  set (r := bind_many xs c). cbn [bind_many].
  apply (sub_trans _ (All x (Funty a (Funty b r)))).
  - apply (sub_trans _ (All x s)); [now apply sub_lift | now apply sub_quant].
  - apply (sub_trans _ (Funty (All x a) (All x (Funty b r)))); [apply sub_dist |].
    apply sub_funty; [now apply sub_lift |].
    apply (sub_trans _ (Funty (All x b) (All x r))); [apply sub_dist |].
    apply sub_funty; [now apply sub_lift | apply sub_zero].
Qed.

Lemma subtype_k_result : forall t a b, subtype t b -> subtype (Fork Leaf t) (Funty a b).
Proof.
  intros t a b H. apply (sub_trans _ (Funty a t)).
  - apply sub_fork_leaf.
  - apply sub_funty; [apply sub_zero | exact H].
Qed.

Lemma subtype_stem_result :
  forall t a b, subtype (Fork t a) b -> subtype (Stem t) (Funty a b).
Proof.
  intros t a b H. apply (sub_trans _ (Funty a (Fork t a))).
  - apply sub_stem_fun.
  - apply sub_funty; [apply sub_zero | exact H].
Qed.

Lemma subtype_leaf_result : forall a b, subtype (Stem a) b -> subtype Leaf (Funty a b).
Proof.
  intros a b H. apply (sub_trans _ (Funty a (Stem a))).
  - apply sub_leaf_fun.
  - apply sub_funty; [apply sub_zero | exact H].
Qed.

Ltac type_omega_combinators :=
  first [ apply sub_zero
        | lazymatch goal with
          | |- subtype Leaf (Funty _ _) =>
              apply subtype_leaf_result; type_omega_combinators
          | |- subtype (Stem _) (Funty _ _) =>
              apply subtype_stem_result; type_omega_combinators
          | |- subtype (Fork Leaf _) (Funty _ _) =>
              apply subtype_k_result; type_omega_combinators
          | |- subtype (Fork (Stem _) _) (Funty _ _) =>
              eapply subtype_fork_stem_arrow; [idtac | type_omega_combinators];
              type_omega_combinators
          | |- subtype (Funty _ _) (Funty _ _) =>
              apply sub_funty; type_omega_combinators
          end
        | idtac ].

Lemma subtype_omega21_arrow :
  forall p,
    subtype omega21_ty (Funty omega2_ty (Funty (Funty (Funty p p) p) (Funty (Funty p p) p))).
Proof.
  intro p. cbv [omega21_ty program_type omega21 K I S1].
  type_omega_combinators.
Qed.

Lemma subtype_omega22_arrow :
  forall xs a b, NoDup xs ->
  let p := bind_many xs (Funty a b) in
  subtype omega22_ty (Funty omega2_ty (Funty (Funty p p) p)).
Proof.
  intros xs a b Hdup p.
  change (subtype omega22_ty (Funty omega2_ty (Funty (Funty p p) (bind_many xs (Funty a b))))).
  apply subtype_bind_many_result.
  - intros x Hx. repeat split; try reflexivity.
    unfold p. cbn [free]. now rewrite (free_bind_many xs x (Funty a b) Hx).
  - cbv [omega22_ty program_type omega22 star occurs wait2 I S1 K orb String.eqb Ascii.eqb Bool.eqb].
    type_omega_combinators.
    apply (sub_trans _ (Funty omega2_ty (Funty (Funty p p) p))).
    + exact (sub_recursion xs a b Hdup).
    + apply sub_funty; [apply sub_zero |].
      apply sub_funty; [apply sub_zero | apply subtype_bind_many_body].
Qed.

(* A representation in which bound indices and free names are distinct. *)
Inductive scoped_type : Set :=
| st_bound : nat -> scoped_type
| st_free : nat -> scoped_type
| st_all : scoped_type -> scoped_type
| st_arrow : scoped_type -> scoped_type -> scoped_type
| st_leaf : scoped_type
| st_stem : scoped_type -> scoped_type
| st_fork : scoped_type -> scoped_type -> scoped_type
| st_asf : scoped_type -> scoped_type.

Fixpoint binder_index (x : nat) (names : list nat) : option nat :=
  match names with
  | nil => None
  | y :: ys => if Nat.eqb x y then Some 0 else option_map S (binder_index x ys)
  end.

Fixpoint scope_type (names : list nat) (t : dtype) : scoped_type :=
  match t with
  | Var x => match binder_index x names with Some i => st_bound i | None => st_free x end
  | All x t => st_all (scope_type (x :: names) t)
  | Funty a b => st_arrow (scope_type names a) (scope_type names b)
  | Leaf => st_leaf
  | Stem t => st_stem (scope_type names t)
  | Fork a b => st_fork (scope_type names a) (scope_type names b)
  | Asf t => st_asf (scope_type names t)
  end.

Fixpoint scoped_substitute (x : nat) (u t : scoped_type) : scoped_type :=
  match t with
  | st_free y => if Nat.eqb y x then u else t
  | st_all t => st_all (scoped_substitute x u t)
  | st_arrow a b => st_arrow (scoped_substitute x u a) (scoped_substitute x u b)
  | st_stem t => st_stem (scoped_substitute x u t)
  | st_fork a b => st_fork (scoped_substitute x u a) (scoped_substitute x u b)
  | st_asf t => st_asf (scoped_substitute x u t)
  | _ => t
  end.

Fixpoint scoped_open (i : nat) (u t : scoped_type) : scoped_type :=
  match t with
  | st_bound j => if Nat.eqb j i then u else t
  | st_all t => st_all (scoped_open (S i) u t)
  | st_arrow a b => st_arrow (scoped_open i u a) (scoped_open i u b)
  | st_stem t => st_stem (scoped_open i u t)
  | st_fork a b => st_fork (scoped_open i u a) (scoped_open i u b)
  | st_asf t => st_asf (scoped_open i u t)
  | _ => t
  end.

Lemma binder_index_none : forall xs x, binder_index x xs = None <-> ~ In x xs.
Proof.
  induction xs as [|y ys IH]; intro x; cbn; [tauto |].
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. intuition discriminate.
  - apply Nat.eqb_neq in E.
    assert (Hmap : option_map S (binder_index x ys) = None <-> binder_index x ys = None).
    { destruct (binder_index x ys); cbn; intuition discriminate. }
    rewrite Hmap, IH. intuition congruence.
Qed.

Lemma binder_index_app : forall xs ys x,
  binder_index x (xs ++ ys) =
  match binder_index x xs with
  | Some i => Some i
  | None => option_map (Nat.add (List.length xs)) (binder_index x ys)
  end.
Proof.
  induction xs as [|y xs IH]; intros ys x; cbn.
  - now destruct (binder_index x ys).
  - destruct (Nat.eqb x y); [reflexivity |].
    rewrite IH. now destruct (binder_index x xs), (binder_index x ys).
Qed.

Lemma binder_index_some_lt : forall xs x i,
  binder_index x xs = Some i -> i < List.length xs.
Proof.
  induction xs as [|y xs IH]; intros x i H; cbn in *; [discriminate |].
  destruct (Nat.eqb x y); [now inversion H; lia |].
  destruct (binder_index x xs) as [j|] eqn:E; [|discriminate].
  injection H as <-. pose proof (IH x j E). lia.
Qed.

Lemma scope_type_append_fresh : forall t names suffix,
  Forall (fun y => ceiling t <= y) suffix ->
  scope_type (names ++ suffix) t = scope_type names t.
Proof.
  induction t; intros names suffix Hfresh; cbn; try reflexivity.
  - rewrite binder_index_app. destruct (binder_index x names); [reflexivity |].
    assert (Hnone : binder_index x suffix = None).
    { apply binder_index_none. intro Hin.
      rewrite Forall_forall in Hfresh. specialize (Hfresh x Hin). cbn in Hfresh. lia. }
    now rewrite Hnone.
  - f_equal. apply (IHt (x :: names) suffix).
    eapply Forall_impl; [|exact Hfresh]. intros y Hy.
    change (Nat.max (S x) (ceiling t) <= y) in Hy. lia.
  - f_equal.
    + apply IHt1. eapply Forall_impl; [|exact Hfresh]. intros y Hy. lazy beta in Hy. cbn in Hy. lia.
    + apply IHt2. eapply Forall_impl; [|exact Hfresh]. intros y Hy. lazy beta in Hy. cbn in Hy. lia.
  - now f_equal; apply IHt.
  - f_equal.
    + apply IHt1. eapply Forall_impl; [|exact Hfresh]. intros y Hy. lazy beta in Hy. cbn in Hy. lia.
    + apply IHt2. eapply Forall_impl; [|exact Hfresh]. intros y Hy. lazy beta in Hy. cbn in Hy. lia.
  - now f_equal; apply IHt.
Qed.

Lemma scope_type_open : forall t names x u,
  scoped_open (List.length names) u (scope_type (names ++ x :: nil) t) =
  scoped_substitute x u (scope_type names t).
Proof.
  induction t; intros names key u; cbn; try reflexivity.
  - rewrite binder_index_app. destruct (binder_index x names) as [i|] eqn:E; cbn.
    + pose proof (binder_index_some_lt _ _ _ E) as Hlt.
      now rewrite (proj2 (Nat.eqb_neq i (List.length names)) (ltac:(lia))).
    + destruct (Nat.eqb x key); cbn; now rewrite ?Nat.add_0_r, ?Nat.eqb_refl.
  - f_equal. apply (IHt (x :: names)).
  - now rewrite IHt1, IHt2.
  - now rewrite IHt.
  - now rewrite IHt1, IHt2.
  - now rewrite IHt.
Qed.

Definition scope_variable names x := scope_type names (Var x).

Lemma same_var_scope : forall env x y,
  same_var env x y = true <->
  scope_variable (map fst env) x = scope_variable (map snd env) y.
Proof.
  unfold scope_variable.
  induction env as [| [a b] env IH]; intros x y; cbn.
  - rewrite Nat.eqb_eq. intuition congruence.
  - destruct (Nat.eqb x a), (Nat.eqb y b); cbn; try tauto.
    + split; [discriminate |].
      destruct (binder_index y (map snd env)); discriminate.
    + split; [discriminate |].
      destruct (binder_index x (map fst env)); discriminate.
    + rewrite IH. cbn [scope_type]. destruct (binder_index x (map fst env)), (binder_index y (map snd env));
        cbn; intuition congruence.
Qed.

Lemma alpha_at_scope : forall s t env,
  alpha_at env s t = true <-> scope_type (map fst env) s = scope_type (map snd env) t.
Proof.
  induction s; destruct t; intro env; cbn;
    try solve [split; [discriminate | intro H;
      repeat match type of H with
      | context [binder_index ?x ?names] => destruct (binder_index x names) in H
      end; discriminate]].
  - apply same_var_scope.
  - rewrite (IHs t ((x, x0) :: env)). cbn. intuition congruence.
  - rewrite Bool.andb_true_iff, IHs1, IHs2. intuition congruence.
  - tauto.
  - rewrite IHs. intuition congruence.
  - rewrite Bool.andb_true_iff, IHs1, IHs2. intuition congruence.
  - rewrite IHs. intuition congruence.
Qed.

Lemma alpha_scope : forall s t, alpha s t <-> scope_type nil s = scope_type nil t.
Proof. intros s t. exact (alpha_at_scope s t nil). Qed.

Lemma binder_index_resolve : forall env x,
  binder_index x (map fst env) = None <-> resolve x env = None.
Proof.
  induction env as [|[a b] env IH]; intro x; cbn; [tauto |].
  destruct (Nat.eqb x a); [split; discriminate |].
  rewrite <- (IH x). destruct (binder_index x (map fst env)); cbn;
    split; intro H; (discriminate || reflexivity).
Qed.

Lemma binder_index_renamed : forall env x y,
  NoDup (map snd env) -> resolve x env = Some y ->
  binder_index y (map snd env) = binder_index x (map fst env).
Proof.
  induction env as [|[a b] env IH]; intros x y Hdup Hres; cbn in *; [discriminate |].
  inversion Hdup as [| ? ? Hfresh Htail]; subst.
  destruct (Nat.eqb x a).
  - injection Hres as <-. now rewrite Nat.eqb_refl.
  - assert (Hneq : Nat.eqb y b = false).
    { apply Nat.eqb_neq. intro E. subst y.
      apply Hfresh. now apply (resolve_in_range env x). }
    rewrite Hneq, (IH x y Htail Hres). reflexivity.
Qed.

Lemma scope_replace_at : forall t env next x u,
  Forall (fun p => Nat.max (ceiling t) (ceiling u) <= snd p < next) env ->
  Nat.max (ceiling t) (ceiling u) <= next -> NoDup (map snd env) ->
  scope_type (map snd env) (replace_at env next x u t) =
  scoped_substitute x (scope_type nil u) (scope_type (map fst env) t).
Proof.
  induction t; intros env next key u Henv Hnext Hdup; cbn [replace_at scope_type].
  - destruct (resolve x env) as [y|] eqn:E.
    + cbn [scope_type]. rewrite (binder_index_renamed _ _ _ Hdup E).
      destruct (binder_index x (map fst env)) as [i|] eqn:Ei; [reflexivity |].
      apply binder_index_resolve in Ei. congruence.
    + apply binder_index_resolve in E. rewrite E. cbn [scoped_substitute].
      destruct (Nat.eqb x key).
      * apply (scope_type_append_fresh u nil (map snd env)).
        rewrite Forall_forall in *. intros y Hin.
        apply in_map_iff in Hin as [p [<- Hin]]. specialize (Henv p Hin).
        lazy beta in Henv. lia.
      * change (scope_type (nil ++ map snd env) (Var x) = scope_type nil (Var x)).
        apply scope_type_append_fresh. rewrite Forall_forall in *.
        intros y Hin. apply in_map_iff in Hin as [p [<- Hin]]. specialize (Henv p Hin).
        lazy beta in Henv. lia.
  - cbn [scope_type scoped_substitute]. f_equal.
    apply (IHt ((x, next) :: env) (S next) key u).
    + constructor.
      * change (Nat.max (ceiling t) (ceiling u) <= next < S next).
        change (Nat.max (Nat.max (S x) (ceiling t)) (ceiling u) <= next) in Hnext.
        lia.
      * eapply Forall_impl; [|exact Henv]. intros p Hp.
        change (Nat.max (Nat.max (S x) (ceiling t)) (ceiling u) <= snd p < next) in Hp.
        lia.
    + change (Nat.max (Nat.max (S x) (ceiling t)) (ceiling u) <= next) in Hnext. lia.
    + change (NoDup (next :: map snd env)). constructor; [|exact Hdup].
      rewrite in_map_iff. intros [p [Hp Hin]].
      rewrite Forall_forall in Henv. specialize (Henv p Hin). lazy beta in Henv. lia.
  - cbn [scope_type scoped_substitute]. f_equal.
    + apply IHt1; [|cbn in Hnext; lia | exact Hdup].
      eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp. cbn in Hp. lia.
    + apply IHt2; [|cbn in Hnext; lia | exact Hdup].
      eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp. cbn in Hp. lia.
  - reflexivity.
  - cbn [scope_type scoped_substitute]. f_equal. now apply IHt.
  - cbn [scope_type scoped_substitute]. f_equal.
    + apply IHt1; [|cbn in Hnext; lia | exact Hdup].
      eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp. cbn in Hp. lia.
    + apply IHt2; [|cbn in Hnext; lia | exact Hdup].
      eapply Forall_impl; [|exact Henv]. intros p Hp. lazy beta in Hp. cbn in Hp. lia.
  - cbn [scope_type scoped_substitute]. f_equal. now apply IHt.
Qed.

Lemma scope_replace : forall t x u,
  scope_type nil (replace x u t) = scoped_open 0 (scope_type nil u) (scope_type (x :: nil) t).
Proof.
  intros t x u.
  pose proof (scope_type_open t nil x (scope_type nil u)) as Hopen.
  cbn in Hopen. rewrite Hopen. unfold replace.
  apply (scope_replace_at t nil); [constructor | lia | constructor].
Qed.

Fixpoint scoped_closed (depth : nat) (t : scoped_type) : Prop :=
  match t with
  | st_bound i => i < depth
  | st_all t => scoped_closed (S depth) t
  | st_arrow a b | st_fork a b => scoped_closed depth a /\ scoped_closed depth b
  | st_stem t | st_asf t => scoped_closed depth t
  | _ => True
  end.

Fixpoint scoped_names (t : scoped_type) : list nat :=
  match t with
  | st_free x => x :: nil
  | st_all t | st_stem t | st_asf t => scoped_names t
  | st_arrow a b | st_fork a b => scoped_names a ++ scoped_names b
  | _ => nil
  end.

Fixpoint scoped_map (f : nat -> scoped_type) (t : scoped_type) : scoped_type :=
  match t with
  | st_free x => f x
  | st_all t => st_all (scoped_map f t)
  | st_arrow a b => st_arrow (scoped_map f a) (scoped_map f b)
  | st_stem t => st_stem (scoped_map f t)
  | st_fork a b => st_fork (scoped_map f a) (scoped_map f b)
  | st_asf t => st_asf (scoped_map f t)
  | _ => t
  end.

Definition override_type (f : nat -> scoped_type) (x : nat) (u : scoped_type) :=
  fun y => if Nat.eqb y x then u else f y.

Fixpoint fresh_name (names : list nat) : nat :=
  match names with nil => 0 | x :: names => Nat.max (S x) (fresh_name names) end.

Lemma fresh_name_gt : forall xs x, In x xs -> x < fresh_name xs.
Proof.
  induction xs as [|y ys IH]; cbn; intros x H; [contradiction |].
  change (x < Nat.max (S y) (fresh_name ys)).
  destruct H as [<- | H]; [lia | specialize (IH x H); lia].
Qed.

Lemma scoped_map_ext : forall t f g,
  (forall x, In x (scoped_names t) -> f x = g x) -> scoped_map f t = scoped_map g t.
Proof.
  induction t; intros f g H; cbn in *; try reflexivity;
    try (f_equal; now apply IHt);
    try (f_equal; [apply IHt1 | apply IHt2]; intros x Hx; apply H;
         apply in_or_app; tauto).
  now apply H; left.
Qed.

Lemma scoped_map_id : forall t, scoped_map st_free t = t.
Proof. induction t; cbn; now f_equal. Qed.

Lemma scoped_map_compose : forall t f g,
  scoped_map f (scoped_map g t) = scoped_map (fun x => scoped_map f (g x)) t.
Proof. induction t; intros; cbn; now f_equal. Qed.

Lemma scoped_substitute_map : forall t x u,
  scoped_substitute x u t = scoped_map (override_type st_free x u) t.
Proof. induction t; intros; cbn; now f_equal. Qed.

Lemma scoped_closed_mono : forall t i j,
  i <= j -> scoped_closed i t -> scoped_closed j t.
Proof.
  induction t; intros i j Hle Hcl; cbn in *; try tauto;
    try (eapply IHt; [|eassumption]; lia); try lia;
    destruct Hcl; split; eauto.
Qed.

Lemma scoped_closed_map : forall t i f,
  scoped_closed i t -> (forall x, scoped_closed 0 (f x)) -> scoped_closed i (scoped_map f t).
Proof.
  induction t; intros i f Hcl Hf; cbn in *; try tauto;
    try (now apply IHt);
    try (destruct Hcl; split; auto).
  eapply scoped_closed_mono; [|apply Hf]. lia.
Qed.

Lemma scoped_closed_open_id : forall t i u,
  scoped_closed i t -> scoped_open i u t = t.
Proof.
  induction t; intros i u H; cbn in *; try reflexivity; try (f_equal; auto);
    try (destruct H as [H1 H2]; f_equal; auto).
  now rewrite (proj2 (Nat.eqb_neq n i) (ltac:(lia))).
Qed.

Lemma scoped_open_map : forall t i u f,
  (forall x, scoped_closed 0 (f x)) ->
  scoped_map f (scoped_open i u t) = scoped_open i (scoped_map f u) (scoped_map f t).
Proof.
  induction t; intros i u f Hf; cbn; try reflexivity; try (f_equal; auto).
  - now destruct (Nat.eqb n i).
  - symmetry. apply scoped_closed_open_id.
    eapply scoped_closed_mono; [|apply Hf]. lia.
Qed.

Lemma scoped_open_closed : forall t i u,
  scoped_closed (S i) t -> scoped_closed 0 u -> scoped_closed i (scoped_open i u t).
Proof.
  induction t; intros i u H Hcl; cbn in *; try tauto; try (now apply IHt);
    try (destruct H as [H1 H2]; split; auto).
  destruct (Nat.eqb n i) eqn:E.
  - eapply scoped_closed_mono; [|exact Hcl]. lia.
  - apply Nat.eqb_neq in E. cbn. lia.
Qed.

Lemma scope_type_closed : forall t names, scoped_closed (List.length names) (scope_type names t).
Proof.
  induction t; intro names; cbn; try tauto; try apply IHt;
    try (split; auto using IHt1, IHt2).
  - destruct (binder_index x names) eqn:E; cbn; [eapply binder_index_some_lt; eassumption | constructor].
  - apply (IHt (x :: names)).
Qed.

Lemma name_scope_free : forall t names x,
  In x (scoped_names (scope_type names t)) <-> free x t = true /\ ~ In x names.
Proof.
  induction t; intros names key; cbn; try now intuition discriminate.
  - destruct (binder_index x names) eqn:E; cbn.
    + rewrite Nat.eqb_eq. split; [tauto |]. intros [<- Hnot].
      apply binder_index_none in Hnot. congruence.
    + apply binder_index_none in E.
      rewrite Nat.eqb_eq. intuition congruence.
  - rewrite (IHt (x :: names)), andb_true_iff, negb_true_iff, Nat.eqb_neq. cbn. intuition congruence.
  - rewrite in_app_iff, IHt1, IHt2, orb_true_iff. tauto.
  - apply IHt.
  - rewrite in_app_iff, IHt1, IHt2, orb_true_iff. tauto.
  - apply IHt.
Qed.

Fixpoint render_scoped (names : list nat) (next : nat) (t : scoped_type) : dtype :=
  match t with
  | st_bound i => Var (nth i names 0)
  | st_free x => Var x
  | st_all t => All next (render_scoped (next :: names) (S next) t)
  | st_arrow a b => Funty (render_scoped names next a) (render_scoped names next b)
  | st_leaf => Leaf
  | st_stem t => Stem (render_scoped names next t)
  | st_fork a b => Fork (render_scoped names next a) (render_scoped names next b)
  | st_asf t => Asf (render_scoped names next t)
  end.

Lemma binder_index_nth : forall names i,
  NoDup names -> i < List.length names -> binder_index (nth i names 0) names = Some i.
Proof.
  induction names as [| x names IH]; intros i Hdup Hlt; [cbn in Hlt; lia |].
  inversion Hdup as [| ? ? Hnot Htail]; subst.
  destruct i as [|i]; cbn.
  - now rewrite Nat.eqb_refl.
  - assert (Hlt' : i < List.length names) by (cbn in Hlt; lia).
    assert (E : Nat.eqb (nth i names 0) x = false).
    { apply Nat.eqb_neq. intro E. apply Hnot. rewrite <- E. now apply nth_In. }
    now rewrite E, (IH i Htail Hlt').
Qed.

Lemma scope_render : forall t names next,
  scoped_closed (List.length names) t ->
  NoDup names -> (forall x, In x names -> x < next) ->
  (forall x, In x (scoped_names t) -> x < next /\ ~ In x names) ->
  scope_type names (render_scoped names next t) = t.
Proof.
  induction t; intros names next Hcl Hdup Hnames Hfree; cbn [render_scoped scope_type scoped_closed scoped_names] in *;
    try reflexivity; try (f_equal; now apply IHt).
  - now rewrite binder_index_nth.
  - assert (E : binder_index n names = None) by (apply binder_index_none; apply (Hfree n); now left).
    now rewrite E.
  - f_equal. apply (IHt (next :: names) (S next)); [exact Hcl | | |].
    + constructor; [intro Hin; specialize (Hnames next Hin); lia | exact Hdup].
    + intros x [<- | Hin]; [lia | specialize (Hnames x Hin); lia].
    + intros x Hx. specialize (Hfree x Hx). cbn. intuition lia.
  - f_equal.
    + apply IHt1; try tauto. intros x Hx. apply Hfree. apply in_or_app; tauto.
    + apply IHt2; try tauto. intros x Hx. apply Hfree. apply in_or_app; tauto.
  - f_equal.
    + apply IHt1; try tauto. intros x Hx. apply Hfree. apply in_or_app; tauto.
    + apply IHt2; try tauto. intros x Hx. apply Hfree. apply in_or_app; tauto.
Qed.

Lemma scope_representative : forall t, scoped_closed 0 t -> exists u, scope_type nil u = t.
Proof.
  intros t Hcl. exists (render_scoped nil (fresh_name (scoped_names t)) t).
  apply scope_render; [exact Hcl | constructor | intros; contradiction |].
  intros x Hx. split; [now apply fresh_name_gt | tauto].
Qed.

Fixpoint scoped_close (i x : nat) (t : scoped_type) : scoped_type :=
  match t with
  | st_free y => if Nat.eqb y x then st_bound i else t
  | st_all t => st_all (scoped_close (S i) x t)
  | st_arrow a b => st_arrow (scoped_close i x a) (scoped_close i x b)
  | st_stem t => st_stem (scoped_close i x t)
  | st_fork a b => st_fork (scoped_close i x a) (scoped_close i x b)
  | st_asf t => st_asf (scoped_close i x t)
  | _ => t
  end.

Lemma scoped_close_open : forall t i x,
  ~ In x (scoped_names t) -> scoped_close i x (scoped_open i (st_free x) t) = t.
Proof.
  induction t; intros i x H; cbn in *; try reflexivity; try now (f_equal; apply IHt).
  - destruct (Nat.eqb n i) eqn:E; [apply Nat.eqb_eq in E; subst; cbn; now rewrite Nat.eqb_refl | reflexivity].
  - destruct (Nat.eqb n x) eqn:E; [apply Nat.eqb_eq in E; tauto | reflexivity].
  - f_equal; [apply IHt1 | apply IHt2]; rewrite in_app_iff in H; tauto.
  - f_equal; [apply IHt1 | apply IHt2]; rewrite in_app_iff in H; tauto.
Qed.

Lemma scoped_open_own : forall t x,
  scoped_open 0 (st_free x) (scope_type (x :: nil) t) = scope_type nil t.
Proof.
  intros t x. pose proof (scope_type_open t nil x (st_free x)) as H. cbn in H.
  rewrite H, scoped_substitute_map. transitivity (scoped_map st_free (scope_type nil t)); [|apply scoped_map_id].
  apply scoped_map_ext. intros y Hy. unfold override_type.
  destruct (Nat.eqb y x) eqn:E; [apply Nat.eqb_eq in E; now subst | reflexivity].
Qed.

Lemma scope_all_intro : forall t x a,
  ~ In x (scoped_names t) -> scope_type nil a = scoped_open 0 (st_free x) t ->
  scope_type nil (All x a) = st_all t.
Proof.
  intros t x a Hfresh Ha. cbn. f_equal.
  pose proof (scoped_open_own a x) as Hopen.
  rewrite Ha in Hopen. apply (f_equal (scoped_close 0 x)) in Hopen.
  rewrite (scoped_close_open t 0 x Hfresh) in Hopen.
  rewrite scoped_close_open in Hopen; [exact Hopen |].
  rewrite name_scope_free. intros [_ Hbound]. apply Hbound. now left.
Qed.

Lemma scope_map_all : forall a f x u,
  (forall y, scoped_closed 0 (f y)) -> scoped_closed 0 u ->
  scoped_open 0 u (scoped_map f (scope_type (x :: nil) a)) =
  scoped_map (override_type f x u) (scope_type nil a).
Proof.
  intros a f x u Hf Hu.
  (* Opening with [st_free x] recovers the original body. *)
  pose proof (scoped_open_own a x) as Hopen.
  set (g := override_type f x u).
  rewrite <- Hopen, scoped_open_map by (intro y; unfold g, override_type; destruct (Nat.eqb y x); auto).
  - cbn [scoped_map]. unfold g, override_type. rewrite Nat.eqb_refl. f_equal.
    apply scoped_map_ext. intros y Hy.
    destruct (Nat.eqb y x) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst. apply name_scope_free in Hy. cbn in Hy. tauto.
Qed.

Definition scoped_subtype (s t : scoped_type) : Prop :=
  exists a b, scope_type nil a = s /\ scope_type nil b = t /\ subtype a b.

Lemma scoped_subtype_read : forall s t a b,
  scoped_subtype s t -> scope_type nil a = s -> scope_type nil b = t -> subtype a b.
Proof.
  intros s t a b [a' [b' [Ha' [Hb' Hsub]]]] Ha Hb.
  apply (sub_trans _ a').
  - apply sub_alpha, alpha_scope. congruence.
  - apply (sub_trans _ b'); [exact Hsub | apply sub_alpha, alpha_scope; congruence].
Qed.

Lemma scoped_subtype_trans : forall s t u,
  scoped_subtype s t -> scoped_subtype t u -> scoped_subtype s u.
Proof.
  intros s t u [a [b [Ha [Hb Hab]]]] Hbc.
  destruct Hbc as [b' [c [Hb' [Hc Hbc]]]].
  exists a, c; repeat split; try assumption.
  apply (sub_trans _ b); [exact Hab |].
  apply (sub_trans _ b'); [apply sub_alpha, alpha_scope; congruence | exact Hbc].
Qed.

Lemma scoped_subtype_quant : forall s t x,
  ~ In x (scoped_names s) -> ~ In x (scoped_names t) ->
  scoped_subtype (scoped_open 0 (st_free x) s) (scoped_open 0 (st_free x) t) ->
  scoped_subtype (st_all s) (st_all t).
Proof.
  intros s t x Hs Ht [a [b [Ha [Hb Hsub]]]].
  exists (All x a), (All x b). repeat split.
  - now apply scope_all_intro.
  - now apply scope_all_intro.
  - now apply sub_quant.
Qed.

Lemma scoped_subtype_lift : forall s x,
  ~ In x (scoped_names s) -> scoped_closed 0 s -> scoped_subtype s (st_all s).
Proof.
  intros s x Hx Hcl. destruct (scope_representative s Hcl) as [a Ha].
  exists a, (All x a); repeat split; try assumption.
  - apply scope_all_intro; [exact Hx | now rewrite scoped_closed_open_id].
  - apply sub_lift. destruct (free x a) eqn:E; [|reflexivity].
    exfalso. apply Hx. rewrite <- Ha, name_scope_free. intuition.
Qed.

Lemma scoped_subtype_inst : forall s u,
  scoped_closed 1 s -> scoped_closed 0 u -> scoped_subtype (st_all s) (scoped_open 0 u s).
Proof.
  intros s u Hs Hu.
  destruct (scope_representative (st_all s) Hs) as [a Ha].
  destruct (scope_representative u Hu) as [v Hv].
  destruct a; cbn in Ha; try discriminate.
  - injection Ha as Ha. exists (All x a), (replace x v a). repeat split.
    + cbn. now rewrite Ha.
    + now rewrite scope_replace, Ha, Hv.
    + apply sub_inst.
Qed.

Lemma scoped_subtype_all_shape : forall a b,
  scoped_closed 1 a -> scoped_closed 1 b ->
  scoped_subtype (st_all (st_arrow a b)) (st_arrow (st_all a) (st_all b)) /\
  scoped_subtype (st_all (st_fork a b)) (st_fork (st_all a) (st_all b)).
Proof.
  intros a b Ha Hb.
  set (x := fresh_name (scoped_names a ++ scoped_names b)).
  assert (Hx : ~ In x (scoped_names a ++ scoped_names b)).
  { intro H. apply fresh_name_gt in H. unfold x in *. lia. }
  assert (Hxa : ~ In x (scoped_names a)).
  { rewrite in_app_iff in Hx. tauto. }
  assert (Hxb : ~ In x (scoped_names b)).
  { rewrite in_app_iff in Hx. tauto. }
  destruct (scope_representative (scoped_open 0 (st_free x) a)) as [s Hs]; [now apply scoped_open_closed |].
  destruct (scope_representative (scoped_open 0 (st_free x) b)) as [t Ht]; [now apply scoped_open_closed |].
  pose proof (scope_all_intro a x s Hxa Hs) as Hsa.
  pose proof (scope_all_intro b x t Hxb Ht) as Htb.
  split.
  - exists (All x (Funty s t)), (Funty (All x s) (All x t)). repeat split.
    + cbn in Hsa, Htb |- *. now injection Hsa as Ea; injection Htb as Eb; rewrite Ea, Eb.
    + cbn in Hsa, Htb |- *. now injection Hsa as Ea; injection Htb as Eb; rewrite Ea, Eb.
    + apply sub_dist.
  - exists (All x (Fork s t)), (Fork (All x s) (All x t)). repeat split.
    + cbn in Hsa, Htb |- *. now injection Hsa as Ea; injection Htb as Eb; rewrite Ea, Eb.
    + cbn in Hsa, Htb |- *. now injection Hsa as Ea; injection Htb as Eb; rewrite Ea, Eb.
    + apply sub_quant_fork.
Qed.

Lemma scoped_subtype_all_unary : forall a,
  scoped_closed 1 a ->
  scoped_subtype (st_all (st_stem a)) (st_stem (st_all a)) /\
  scoped_subtype (st_all (st_asf a)) (st_asf (st_all a)).
Proof.
  intros a Ha. destruct (scope_representative (st_all a) Ha) as [s Hs].
  destruct s; cbn in Hs; try discriminate.
  - injection Hs as <-. split.
    + exists (All x (Stem s)), (Stem (All x s)). repeat split. apply sub_quant_stem.
    + exists (All x (Asf s)), (Asf (All x s)). repeat split. apply sub_quant_asf.
Qed.

Lemma scoped_map_fresh : forall t f x,
  (forall y, In y (scoped_names t) -> ~ In x (scoped_names (f y))) ->
  ~ In x (scoped_names (scoped_map f t)).
Proof.
  induction t; intros f x H; cbn in *; try tauto; try apply IHt; try exact H.
  - apply H. tauto.
  - rewrite in_app_iff. intros [Hx | Hx].
    + eapply IHt1; [|exact Hx]. intros y Hy. apply H, in_or_app. tauto.
    + eapply IHt2; [|exact Hx]. intros y Hy. apply H, in_or_app. tauto.
  - rewrite in_app_iff. intros [Hx | Hx].
    + eapply IHt1; [|exact Hx]. intros y Hy. apply H, in_or_app. tauto.
    + eapply IHt2; [|exact Hx]. intros y Hy. apply H, in_or_app. tauto.
Qed.

Lemma scoped_map_no_names : forall t f, scoped_names t = nil -> scoped_map f t = t.
Proof.
  intros t f H. transitivity (scoped_map st_free t); [|apply scoped_map_id].
  apply scoped_map_ext. rewrite H. contradiction.
Qed.

Lemma mapped_type_closed : forall t f names,
  (forall x, scoped_closed 0 (f x)) ->
  scoped_closed (List.length names) (scoped_map f (scope_type names t)).
Proof. intros. apply scoped_closed_map; [apply scope_type_closed | assumption]. Qed.

Lemma map_recursion_type : forall xs a b f,
  (forall x, scoped_closed 0 (f x)) ->
  exists ys c d,
    NoDup ys /\ scope_type nil (bind_many ys (Funty c d)) = scoped_map f (scope_type nil (bind_many xs (Funty a b))).
Proof.
  intros xs a b f Hf.
  pose proof (mapped_type_closed (bind_many xs (Funty a b)) f nil Hf) as Hcl.
  set (t := scoped_map f (scope_type nil (bind_many xs (Funty a b)))) in *.
  exists (seq (fresh_name (scoped_names t)) (List.length xs)).
  assert (Hshape : forall src dst n,
      exists c d, render_scoped dst n (scoped_map f (scope_type src (bind_many xs (Funty a b)))) =
        bind_many (seq n (List.length xs)) (Funty c d)).
  { clear t Hcl. induction xs as [| x xs IH]; intros src dst n; cbn [bind_many scope_type scoped_map render_scoped seq List.length].
    - eexists _, _. reflexivity.
    - destruct (IH (x :: src) (n :: dst) (S n)) as [c [d Hcd]].
      exists c, d. f_equal. exact Hcd. }
  destruct (Hshape nil nil (fresh_name (scoped_names t))) as [c [d Hcd]].
  exists c, d. split; [apply seq_NoDup |].
  rewrite <- Hcd. fold t. apply scope_render; try assumption; try solve [constructor | contradiction].
  intros x Hx. split; [now apply fresh_name_gt | tauto].
Qed.

Fixpoint scoped_positive (p : bool) (x : nat) (t : scoped_type) : bool :=
  match t with
  | st_free y => if Nat.eqb x y then p else true
  | st_arrow a b => scoped_positive (negb p) x a && scoped_positive p x b
  | st_fork a b => scoped_positive p x a && scoped_positive p x b
  | st_all t | st_stem t | st_asf t => scoped_positive p x t
  | _ => true
  end.

Lemma scope_positive : forall t names x p,
  scoped_positive p x (scope_type names t) =
  match binder_index x names with Some _ => true | None => positive p x t end.
Proof.
  induction t; intros names key p; cbn; try reflexivity.
  - destruct (Nat.eqb key x) eqn:E.
    + apply Nat.eqb_eq in E. subst. destruct (binder_index x names); cbn; now rewrite ?Nat.eqb_refl.
    + destruct (binder_index x names), (binder_index key names); cbn; now rewrite ?E.
  - rewrite (IHt (x :: names)). cbn.
    destruct (Nat.eqb key x), (binder_index key names); reflexivity.
  - rewrite IHt1, IHt2. now destruct (binder_index key names).
  - now destruct (binder_index key names).
  - apply IHt.
  - rewrite IHt1, IHt2. now destruct (binder_index key names).
  - apply IHt.
Qed.

Lemma scoped_positive_absent : forall t x p,
  ~ In x (scoped_names t) -> scoped_positive p x t = true.
Proof.
  induction t; intros x p H; cbn in *; try reflexivity; try now apply IHt.
  - destruct (Nat.eqb x n) eqn:E; [apply Nat.eqb_eq in E; intuition congruence | reflexivity].
  - rewrite in_app_iff in H. apply Bool.andb_true_iff; split; [apply IHt1 | apply IHt2]; tauto.
  - rewrite in_app_iff in H. apply Bool.andb_true_iff; split; [apply IHt1 | apply IHt2]; tauto.
Qed.

Lemma scoped_positive_map : forall t x y f p,
  (forall z, In z (scoped_names t) -> z <> x -> ~ In y (scoped_names (f z))) ->
  scoped_positive p x t = true ->
  scoped_positive p y (scoped_map (override_type f x (st_free y)) t) = true.
Proof.
  induction t; intros x y f p Hf Hpos; cbn in *; try reflexivity; try now apply IHt.
  - unfold override_type. destruct (Nat.eqb n x) eqn:E.
    + apply Nat.eqb_eq in E. subst. cbn. now rewrite !Nat.eqb_refl in *.
    + apply scoped_positive_absent, Hf; [now left | now apply Nat.eqb_neq].
  - apply Bool.andb_true_iff in Hpos as [H1 H2]. apply Bool.andb_true_iff; split.
    + apply IHt1; [|exact H1]. intros z Hz. apply Hf, in_or_app. tauto.
    + apply IHt2; [|exact H2]. intros z Hz. apply Hf, in_or_app. tauto.
  - apply Bool.andb_true_iff in Hpos as [H1 H2]. apply Bool.andb_true_iff; split.
    + apply IHt1; [|exact H1]. intros z Hz. apply Hf, in_or_app. tauto.
    + apply IHt2; [|exact H2]. intros z Hz. apply Hf, in_or_app. tauto.
Qed.

Lemma scoped_map_absent : forall t f x u,
  ~ In x (scoped_names t) -> scoped_map (override_type f x u) t = scoped_map f t.
Proof.
  intros. apply scoped_map_ext. intros y Hy. unfold override_type.
  destruct (Nat.eqb y x) eqn:E; [apply Nat.eqb_eq in E; subst; contradiction | reflexivity].
Qed.

Lemma scoped_map_identity_override : forall t x u,
  ~ In x (scoped_names t) -> scoped_map (override_type st_free x u) t = t.
Proof. intros. now rewrite scoped_map_absent, scoped_map_id. Qed.

Lemma mapped_replace : forall t f x u,
  (forall y, scoped_closed 0 (f y)) ->
  scoped_map f (scope_type nil (replace x u t)) =
  scoped_map (override_type f x (scoped_map f (scope_type nil u))) (scope_type nil t).
Proof.
  intros. rewrite scope_replace, scoped_open_map by assumption.
  apply scope_map_all; [assumption | now apply (mapped_type_closed u f nil)].
Qed.

Lemma scoped_named_replace : forall t x u,
  scope_type nil (replace x u t) =
  scoped_map (override_type st_free x (scope_type nil u)) (scope_type nil t).
Proof.
  intros. pose proof (mapped_replace t st_free x u (fun _ => Logic.I)) as H.
  now rewrite !scoped_map_id in H.
Qed.

Lemma mapped_override_fusion : forall t f x X u,
  (forall y, In y (scoped_names t) -> y <> x -> ~ In X (scoped_names (f y))) ->
  scoped_map (override_type st_free X u) (scoped_map (override_type f x (st_free X)) t) =
  scoped_map (override_type f x u) t.
Proof.
  intros t f x X u Hfresh. rewrite scoped_map_compose. apply scoped_map_ext.
  intros y Hy. unfold override_type at 2 3. destruct (Nat.eqb y x) eqn:E.
  - cbn [scoped_map]. unfold override_type. now rewrite Nat.eqb_refl.
  - apply scoped_map_identity_override, Hfresh; [exact Hy | now apply Nat.eqb_neq].
Qed.

Lemma scope_all_equate : forall a b k,
  ~ In k (scoped_names a) -> ~ In k (scoped_names b) ->
  scoped_open 0 (st_free k) a = scoped_open 0 (st_free k) b -> a = b.
Proof.
  intros a b k Ha Hb E. apply (f_equal (scoped_close 0 k)) in E.
  now rewrite !scoped_close_open in E.
Qed.

Lemma scoped_open_name : forall t i u x,
  In x (scoped_names (scoped_open i u t)) ->
  In x (scoped_names t) \/ In x (scoped_names u).
Proof.
  induction t; intros i u x H; cbn in *; try tauto;
    try (now apply IHt in H).
  - destruct (Nat.eqb n i); cbn in H; tauto.
  - rewrite in_app_iff in H |- *. destruct H as [H | H]; [apply IHt1 in H | apply IHt2 in H]; tauto.
  - rewrite in_app_iff in H |- *. destruct H as [H | H]; [apply IHt1 in H | apply IHt2 in H]; tauto.
Qed.

Lemma scoped_names_fresh_image : forall t f x,
  ~ In x (scoped_names (scoped_map f t)) ->
  forall y, In y (scoped_names t) -> ~ In x (scoped_names (f y)).
Proof.
  induction t; intros f x H y Hy; cbn in *; try contradiction; try (eapply IHt; eassumption).
  - destruct Hy as [<- | []]. exact H.
  - rewrite in_app_iff in H, Hy. destruct Hy; [eapply IHt1 | eapply IHt2]; tauto.
  - rewrite in_app_iff in H, Hy. destruct Hy; [eapply IHt1 | eapply IHt2]; tauto.
Qed.

Definition tree_stem_branch x b t := All b (Funty (Var b) (replace x (Stem (Var b)) t)).
Definition tree_fork_branch x a b t := All a (All b (Funty (Var a) (Funty (Var b)
  (replace x (Fork (Var a) (Var b)) t)))).
Definition tree_match_type x a b t :=
  Fork (Fork (replace x Leaf t) (tree_stem_branch x b t)) (tree_fork_branch x a b t).

Definition tree_stem_body x b t :=
  scope_type (b :: nil) (Funty (Var b) (replace x (Stem (Var b)) t)).

Definition tree_fork_body x a b t :=
  scope_type (a :: nil) (All b (Funty (Var a) (Funty (Var b)
    (replace x (Fork (Var a) (Var b)) t)))).

Lemma override_closed : forall f x u,
  (forall y, scoped_closed 0 (f y)) -> scoped_closed 0 u ->
  forall y, scoped_closed 0 (override_type f x u y).
Proof. intros. unfold override_type. now destruct (Nat.eqb y x). Qed.

Lemma mapped_stem_branch_open : forall t f x b u,
  (forall y, scoped_closed 0 (f y)) -> scoped_closed 0 u -> b <> x -> free b t = false ->
  scoped_open 0 u (scoped_map f (tree_stem_body x b t)) =
  st_arrow u (scoped_map (override_type f x (st_stem u)) (scope_type nil t)).
Proof.
  intros t f x b u Hf Hu Hbx Hfree. unfold tree_stem_body.
  rewrite scope_map_all by assumption. cbn [scope_type scoped_map].
  rewrite mapped_replace by (now apply override_closed).
  cbn [scope_type scoped_map binder_index].
  assert (E : override_type f b u b = u) by (unfold override_type; now rewrite Nat.eqb_refl).
  rewrite E. f_equal. apply scoped_map_ext.
  intros y Hy. unfold override_type at 1 3. destruct (Nat.eqb y x); [reflexivity |].
  unfold override_type. destruct (Nat.eqb y b) eqn:Eyb; [|reflexivity].
  apply Nat.eqb_eq in Eyb. subst y. apply name_scope_free in Hy. intuition congruence.
Qed.

Lemma mapped_fork_branch_open : forall t f x a b u v,
  (forall y, scoped_closed 0 (f y)) -> scoped_closed 0 u -> scoped_closed 0 v ->
  a <> x -> b <> x -> a <> b -> free a t = false -> free b t = false ->
  exists body,
    scoped_open 0 u (scoped_map f (tree_fork_body x a b t)) = st_all body /\
    scoped_open 0 v body = st_arrow u (st_arrow v
      (scoped_map (override_type f x (st_fork u v)) (scope_type nil t))).
Proof.
  intros t f x a b u v Hf Hu Hv Hax Hbx Hab Hfa Hfb. unfold tree_fork_body.
  rewrite scope_map_all by assumption. cbn [scope_type scoped_map].
  eexists. split; [reflexivity |].
  change (scoped_open 0 v (scoped_map (override_type f a u)
    (scope_type (b :: nil) (Funty (Var a) (Funty (Var b) (replace x (Fork (Var a) (Var b)) t))))) =
    st_arrow u (st_arrow v (scoped_map (override_type f x (st_fork u v)) (scope_type nil t)))).
  rewrite scope_map_all by (assumption || now apply override_closed).
  cbn [scope_type scoped_map].
  rewrite mapped_replace by (repeat apply override_closed; assumption).
  cbn [scope_type scoped_map binder_index].
  assert (Ea : override_type (override_type f a u) b v a = u).
  { unfold override_type. rewrite (proj2 (Nat.eqb_neq a b) Hab), Nat.eqb_refl. reflexivity. }
  assert (Eb : override_type (override_type f a u) b v b = v) by (unfold override_type; now rewrite Nat.eqb_refl).
  rewrite Ea, Eb. f_equal. f_equal. apply scoped_map_ext.
  intros y Hy. unfold override_type at 1 4. destruct (Nat.eqb y x); [reflexivity |].
  unfold override_type. destruct (Nat.eqb y b) eqn:Eyb, (Nat.eqb y a) eqn:Eya; try reflexivity;
    (apply Nat.eqb_eq in Eyb; subst y; apply name_scope_free in Hy; intuition congruence) ||
    (apply Nat.eqb_eq in Eya; subst y; apply name_scope_free in Hy; intuition congruence).
Qed.

Lemma scope_tree_substitution : forall x a b t u f,
  a <> x -> b <> x -> a <> b -> free a t = false -> free b t = false -> positive true x t = true ->
  (forall y, scoped_closed 0 (f y)) ->
  exists X A B T U,
    A <> X /\ B <> X /\ A <> B /\ free A T = false /\ free B T = false /\ positive true X T = true /\
    scope_type nil (tree_match_type X A B T) = scoped_map f (scope_type nil (tree_match_type x a b t)) /\
    scope_type nil (Funty U (replace X U T)) = scoped_map f (scope_type nil (Funty u (replace x u t))).
Proof.
  intros x a b t u f Hax Hbx Hab Hfa Hfb Hpos Hf.
  set (s := scope_type nil t).
  set (s' := scoped_map f s).
  set (stem := scoped_map f (tree_stem_body x b t)).
  set (fork := scoped_map f (tree_fork_body x a b t)).
  set (X := fresh_name (scoped_names s' ++ scoped_names stem ++ scoped_names fork)).
  set (A := S X). set (B := S A).
  assert (Hfresh : forall y, X <= y ->
    ~ In y (scoped_names s') /\ ~ In y (scoped_names stem) /\ ~ In y (scoped_names fork)).
  { intros y Hy. assert (Hnot : ~ In y (scoped_names s' ++ scoped_names stem ++ scoped_names fork)).
    { intro Hin. apply fresh_name_gt in Hin. unfold X in Hy. lia. }
    rewrite !in_app_iff in Hnot. tauto. }
  set (g := override_type f x (st_free X)).
  assert (Hg : forall y, scoped_closed 0 (g y)) by (apply override_closed; [exact Hf | constructor]).
  assert (Himg : forall y k, In y (scoped_names s) -> X <= k -> ~ In k (scoped_names (f y))).
  { intros y k Hy Hk. eapply scoped_names_fresh_image; [|exact Hy]. apply Hfresh; exact Hk. }
  destruct (scope_representative (scoped_map g s)) as [T HT].
  { unfold s. now apply (mapped_type_closed t g nil). }
  destruct (scope_representative (scoped_map f (scope_type nil u))) as [U HU].
  { now apply (mapped_type_closed u f nil). }
  assert (fAf : ~ In A (scoped_names (scope_type nil T))).
  { rewrite HT. apply scoped_map_fresh. intros y Hy. unfold g, override_type.
    destruct (Nat.eqb y x); [cbn; unfold A; intuition lia | eapply Himg; [eassumption | unfold A; lia]]. }
  assert (fBf : ~ In B (scoped_names (scope_type nil T))).
  { rewrite HT. apply scoped_map_fresh. intros y Hy. unfold g, override_type.
    destruct (Nat.eqb y x); [cbn; unfold B, A; intuition lia | eapply Himg; [eassumption | unfold B, A; lia]]. }
  assert (HTa : free A T = false).
  { destruct (free A T) eqn:E; [|reflexivity]. exfalso. apply fAf, name_scope_free. tauto. }
  assert (HTb : free B T = false).
  { destruct (free B T) eqn:E; [|reflexivity]. exfalso. apply fBf, name_scope_free. tauto. }
  assert (HTp : positive true X T = true).
  { pose proof (scope_positive T nil X true) as E. cbn in E. rewrite <- E.
    rewrite HT. unfold g. apply scoped_positive_map.
    - intros y Hy _. eapply Himg; [eassumption | lia].
    - unfold s. now rewrite scope_positive. }
  assert (Hreplace : forall W,
      scope_type nil (replace X W T) =
      scoped_map (override_type f x (scope_type nil W)) s).
  { intro W. pose proof (mapped_replace T st_free X W (fun _ => Logic.I)) as E.
    rewrite !scoped_map_id in E. rewrite E, HT. unfold g. apply mapped_override_fusion.
    intros y Hy _. eapply Himg; [eassumption | lia]. }
  exists X, A, B, T, U.
  repeat split; try assumption; try (unfold B, A; lia).
  - unfold tree_match_type. cbn [scope_type scoped_map]. f_equal.
    + f_equal.
      * rewrite Hreplace, mapped_replace by exact Hf. reflexivity.
      * change (st_all (tree_stem_body X B T) = st_all stem). f_equal.
        apply (scope_all_equate _ _ B).
        -- unfold tree_stem_body. rewrite name_scope_free. intros [_ Hbound]. apply Hbound. now left.
        -- apply Hfresh. unfold B, A. lia.
        -- unfold stem. rewrite mapped_stem_branch_open by (assumption || constructor).
           pose proof (mapped_stem_branch_open T st_free X B (st_free B)) as H.
           rewrite scoped_map_id in H. rewrite H by (assumption || constructor || (unfold B, A; lia)).
           f_equal. pose proof (Hreplace (Stem (Var B))) as E.
           rewrite scoped_named_replace in E.
           exact E.
    + change (st_all (tree_fork_body X A B T) = st_all fork). f_equal.
      apply (scope_all_equate _ _ A).
      * unfold tree_fork_body. rewrite name_scope_free. intros [_ Hbound]. apply Hbound. now left.
      * apply Hfresh. unfold A. lia.
      * unfold fork.
        destruct (mapped_fork_branch_open t f x a b (st_free A) (st_free B)) as [body [Ebody Eold]];
          try assumption; try constructor.
        destruct (mapped_fork_branch_open T st_free X A B (st_free A) (st_free B)) as [body' [Ebody' Enew]];
          try assumption; try constructor; try (unfold B, A; lia).
        rewrite scoped_map_id in Ebody'. rewrite Ebody, Ebody'. f_equal.
        apply (scope_all_equate _ _ B).
        -- assert (EnewBody : body' = scope_type (B :: nil) (Funty (Var A) (Funty (Var B)
                            (replace X (Fork (Var A) (Var B)) T)))).
           { unfold tree_fork_body in Ebody'.
             rewrite scoped_open_own in Ebody'. now injection Ebody' as <-. }
           rewrite EnewBody, name_scope_free. intros [_ Hbound]. apply Hbound. now left.
        -- intro Hin. change (In B (scoped_names (st_all body))) in Hin.
           rewrite <- Ebody in Hin. apply scoped_open_name in Hin as [Hin | Hin].
           ++ eapply (proj2 (proj2 (Hfresh B (ltac:(unfold B, A; lia))))). exact Hin.
           ++ cbn in Hin. destruct Hin as [Hin | []]. unfold B in Hin. lia.
        -- rewrite Enew, Eold. f_equal. f_equal.
           pose proof (Hreplace (Fork (Var A) (Var B))) as E.
           rewrite scoped_named_replace in E.
           exact E.
  - cbn [scope_type scoped_map]. f_equal; [exact HU |].
    rewrite Hreplace, HU, mapped_replace by exact Hf. reflexivity.
Qed.

Lemma scope_type_append_unbound : forall t names more,
  (forall x, In x more -> free x t = false \/ In x names) ->
  scope_type (names ++ more) t = scope_type names t.
Proof.
  induction t; intros names more H; cbn [scope_type]; try reflexivity.
  - rewrite binder_index_app. destruct (binder_index x names) eqn:E; [reflexivity |].
    assert (En : binder_index x more = None).
    { apply binder_index_none. intro Hin. specialize (H x Hin). apply binder_index_none in E.
      cbn in H. rewrite Nat.eqb_refl in H. intuition discriminate. }
    now rewrite En.
  - f_equal. apply (IHt (x :: names)). intros y Hy. specialize (H y Hy).
    cbn in H |- *. destruct (Nat.eqb y x) eqn:E.
    + apply Nat.eqb_eq in E. intuition congruence.
    + cbn in H. tauto.
  - f_equal; [apply IHt1 | apply IHt2]; intros y Hy; specialize (H y Hy);
      cbn in H; destruct H as [H | H]; try apply Bool.orb_false_iff in H; tauto.
  - f_equal. now apply IHt.
  - f_equal; [apply IHt1 | apply IHt2]; intros y Hy; specialize (H y Hy);
      cbn in H; destruct H as [H | H]; try apply Bool.orb_false_iff in H; tauto.
  - f_equal. now apply IHt.
Qed.

(* A cast is still valid after substituting types for its free variables. *)
Lemma subtype_mapped : forall s t, subtype s t -> forall f,
  (forall x, scoped_closed 0 (f x)) ->
  scoped_subtype (scoped_map f (scope_type nil s)) (scoped_map f (scope_type nil t)).
Proof.
  intros s t H. induction H; intros f Hf.
  - destruct (scope_representative _ (mapped_type_closed ty f nil Hf)) as [a Ea].
    exists a, a. repeat split; auto using sub_zero.
  - eapply scoped_subtype_trans; eauto.
  - destruct (IHsubtype f Hf) as [a [b [Ea [Eb Hab]]]].
    exists (Stem a), (Stem b); cbn [scope_type scoped_map]; repeat split; try now rewrite Ea || rewrite Eb. now apply sub_stem.
  - destruct (IHsubtype1 f Hf) as [a [b [Ea [Eb Hab]]]].
    destruct (IHsubtype2 f Hf) as [c [d [Ec [Ed Hcd]]]].
    exists (Fork a c), (Fork b d); cbn [scope_type scoped_map]; repeat split; try now rewrite ?Ea, ?Eb, ?Ec, ?Ed. now apply sub_fork.
  - destruct (IHsubtype f Hf) as [a [b [Ea [Eb Hab]]]].
    exists (Asf a), (Asf b); cbn [scope_type scoped_map]; repeat split; try now rewrite ?Ea, ?Eb. now apply sub_asf.
  - destruct (IHsubtype1 f Hf) as [a [b [Ea [Eb Hab]]]].
    destruct (IHsubtype2 f Hf) as [c [d [Ec [Ed Hcd]]]].
    exists (Funty b c), (Funty a d); cbn [scope_type scoped_map]; repeat split; try now rewrite ?Ea, ?Eb, ?Ec, ?Ed. now apply sub_funty.
  - apply alpha_scope in H. rewrite H.
    destruct (scope_representative _ (mapped_type_closed t f nil Hf)) as [b Eb].
    exists b, b; repeat split; auto using sub_zero.
  - cbn [scope_type scoped_map].
    set (a := scoped_map f (scope_type (x :: nil) s)).
    set (b := scoped_map f (scope_type (x :: nil) t)).
    set (y := fresh_name (scoped_names a ++ scoped_names b)).
    assert (Hy : ~ In y (scoped_names a ++ scoped_names b)).
    { intro Hin. apply fresh_name_gt in Hin. unfold y in Hin. lia. }
    rewrite in_app_iff in Hy.
    apply (scoped_subtype_quant a b y); try tauto.
    unfold a, b. rewrite !scope_map_all by (assumption || constructor).
    apply IHsubtype. now apply override_closed.
  - cbn [scope_type scoped_map]. apply scoped_subtype_all_unary.
    now apply (mapped_type_closed s f (x :: nil)).
  - cbn [scope_type scoped_map]. apply scoped_subtype_all_shape;
      now apply (mapped_type_closed _ f (x :: nil)).
  - cbn [scope_type scoped_map]. apply scoped_subtype_all_unary.
    now apply (mapped_type_closed s f (x :: nil)).
  - cbn [scope_type scoped_map]. apply scoped_subtype_all_shape;
      now apply (mapped_type_closed _ f (x :: nil)).
  - cbn [scope_type scoped_map]. rewrite scope_replace, scoped_open_map by assumption.
    apply scoped_subtype_inst;
      [now apply (mapped_type_closed t f (x :: nil)) | now apply (mapped_type_closed u f nil)].
  - cbn [scope_type scoped_map].
    set (a := scope_type nil t).
    assert (E : scope_type (x :: nil) t = a).
    { unfold a. apply (scope_type_append_unbound t nil (x :: nil)). intros y [<- | []]. now left. }
    rewrite E. apply (scoped_subtype_lift _ (fresh_name (scoped_names (scoped_map f a)))).
    + intro Hin. apply fresh_name_gt in Hin. lia.
    + unfold a. now apply (mapped_type_closed t f nil).
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    exists Leaf, (Funty a (Stem a)); cbn [scope_type scoped_map]; repeat split;
      try now rewrite Ea. apply sub_leaf_fun.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    exists (Stem a), (Funty b (Fork a b)); cbn [scope_type scoped_map]; repeat split;
      try now rewrite Ea, ?Eb. apply sub_stem_fun.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    exists (Fork Leaf a), (Funty b a); cbn [scope_type scoped_map]; repeat split;
      try now rewrite Ea, ?Eb. apply sub_fork_leaf.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    destruct (scope_representative _ (mapped_type_closed wty f nil Hf)) as [c Ec].
    exists (Fork (Stem (Funty a (Funty b c))) (Funty a b)), (Funty a c).
    cbn [scope_type scoped_map]. repeat split; try now rewrite Ea, ?Eb, Ec. apply sub_fork_stem.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    destruct (scope_representative _ (mapped_type_closed wty f nil Hf)) as [c Ec].
    exists (Fork (Fork a b) c), (Funty Leaf a).
    cbn [scope_type scoped_map]. repeat split; try now rewrite Ea, ?Eb, ?Ec. apply sub_fork_fork_leaf.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty1 f nil Hf)) as [b Eb].
    destruct (scope_representative _ (mapped_type_closed vty2 f nil Hf)) as [c Ec].
    destruct (scope_representative _ (mapped_type_closed wty f nil Hf)) as [d Ed].
    exists (Fork (Fork a (Funty b c)) d), (Funty (Stem b) c).
    cbn [scope_type scoped_map]. repeat split; try now rewrite ?Ea, Eb, Ec, ?Ed. apply sub_fork_fork_stem.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    destruct (scope_representative _ (mapped_type_closed wty1 f nil Hf)) as [c Ec].
    destruct (scope_representative _ (mapped_type_closed wty2 f nil Hf)) as [d Ed].
    destruct (scope_representative _ (mapped_type_closed wty3 f nil Hf)) as [e Ee].
    exists (Fork (Fork a b) (Funty c (Funty d e))), (Funty (Fork c d) e).
    cbn [scope_type scoped_map]. repeat split; try now rewrite ?Ea, ?Eb, Ec, Ed, Ee. apply sub_fork_fork_fork.
  - destruct (map_recursion_type xs uty vty f Hf) as [ys [c [d [Hys Hcd]]]].
    set (p := bind_many ys (Funty c d)).
    exists omega2_ty, (Funty omega2_ty (Funty (Funty p p) p)).
    assert (E : scoped_map f (scope_type nil omega2_ty) = scope_type nil omega2_ty) by (apply scoped_map_no_names; reflexivity).
    split; [symmetry; exact E |]. split.
    + cbn [scope_type scoped_map]. unfold p. now rewrite Hcd, E.
    + now apply sub_recursion.
  - destruct (scope_tree_substitution x a b ty uty f H H0 H1 H2 H3 H4 Hf)
      as [X [A [B [T [U [Ha [Hb [Hab [Hfa [Hfb [Hp [EA EB]]]]]]]]]]]].
    exists (tree_match_type X A B T), (Funty U (replace X U T)).
    repeat split; try assumption. now apply sub_tree.
  - destruct (scope_representative _ (mapped_type_closed ty f nil Hf)) as [a Ea].
    exists a, (Asf a). repeat split; try assumption.
    + cbn [scope_type scoped_map]. now rewrite Ea.
    + apply sub_to_asf.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    exists (Asf (Funty a b)), (Funty a b).
    cbn [scope_type scoped_map]. repeat split; try now rewrite Ea, Eb. apply sub_from_asf.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    exists (Fork (Stem (bffs_aug a)) (Asf b)), (Asf (Fork (Stem a) b)).
    unfold bffs_aug, bfff_aug, eager_ty, eval_ty.
    cbn [scope_type scoped_map binder_index]. repeat split; try now rewrite Ea, Eb. apply sub_bffs.
  - destruct (scope_representative _ (mapped_type_closed uty f nil Hf)) as [a Ea].
    destruct (scope_representative _ (mapped_type_closed vty f nil Hf)) as [b Eb].
    destruct (scope_representative _ (mapped_type_closed wty f nil Hf)) as [c Ec].
    exists (Fork (Fork a (Asf b)) (bfff_aug c)), (Asf (Fork (Fork a b) c)).
    unfold bfff_aug, eval_ty.
    cbn [scope_type scoped_map binder_index]. repeat split; try now rewrite Ea, Eb, Ec. apply sub_bfff.
Qed.

Lemma scoped_subtype_stem : forall a b,
  scoped_subtype a b -> scoped_subtype (st_stem a) (st_stem b).
Proof.
  intros a b [s [t [Es [Et H]]]]. exists (Stem s), (Stem t).
  cbn [scope_type]. repeat split; try congruence. now apply sub_stem.
Qed.

Lemma scoped_subtype_fork : forall a b c d,
  scoped_subtype a b -> scoped_subtype c d -> scoped_subtype (st_fork a c) (st_fork b d).
Proof.
  intros a b c d [s [t [Es [Et H]]]] [u [v [Eu [Ev H']]]].
  exists (Fork s u), (Fork t v). cbn [scope_type]. repeat split; try congruence. now apply sub_fork.
Qed.

Lemma scoped_subtype_reflexive : forall a, scoped_closed 0 a -> scoped_subtype a a.
Proof.
  intros a H. destruct (scope_representative a H) as [t Et].
  exists t, t. repeat split; auto using sub_zero.
Qed.

Lemma scoped_subtype_close : forall s t x,
  scoped_closed 0 s -> ~ In x (scoped_names s) -> ~ In x (scoped_names t) ->
  scoped_subtype s (scoped_open 0 (st_free x) t) -> scoped_subtype s (st_all t).
Proof.
  intros s t x Hcl Hs Ht H.
  eapply scoped_subtype_trans; [exact (scoped_subtype_lift s x Hs Hcl) |].
  apply (scoped_subtype_quant s t x); try assumption.
  now rewrite scoped_closed_open_id.
Qed.

Lemma scoped_subtype_generalize : forall s t,
  scoped_closed 0 s ->
  (forall u, scoped_closed 0 u -> scoped_subtype s (scoped_open 0 u t)) ->
  scoped_subtype s (st_all t).
Proof.
  intros s t Hcl H. set (x := fresh_name (scoped_names s ++ scoped_names t)).
  assert (Hx : ~ In x (scoped_names s ++ scoped_names t)).
  { intro Hin. apply fresh_name_gt in Hin. unfold x in Hin. lia. }
  rewrite in_app_iff in Hx. eapply (scoped_subtype_close s t x); try tauto.
  apply H. constructor.
Qed.

(* The result of applying a leaf or stem retains its constructor shape. *)
Definition constructor_result (stem : option scoped_type) a :=
  match stem with None => st_stem a | Some s => st_fork s a end.

Inductive constructor_cast (head : option scoped_type) : scoped_type -> Prop :=
| cast_leaf : head = None -> constructor_cast head st_leaf
| cast_stem : forall a b, head = Some a -> scoped_subtype a b -> constructor_cast head (st_stem b)
| cast_arrow : forall a b, scoped_subtype (constructor_result head a) b -> constructor_cast head (st_arrow a b)
| cast_modal : forall a, constructor_cast head a -> constructor_cast head (st_asf a)
| cast_quant : forall a, (forall u, scoped_closed 0 u -> constructor_cast head (scoped_open 0 u a)) ->
    constructor_cast head (st_all a).

Lemma constructor_result_subtype : forall head a b,
  (forall p, head = Some p -> scoped_closed 0 p) ->
  scoped_subtype a b -> scoped_subtype (constructor_result head a) (constructor_result head b).
Proof.
  intros [p|] a b Hcl Hab; cbn [constructor_result].
  - apply scoped_subtype_fork; [apply scoped_subtype_reflexive; now apply Hcl | assumption].
  - now apply scoped_subtype_stem.
Qed.

Lemma constructor_result_closed : forall head a,
  (forall p, head = Some p -> scoped_closed 0 p) -> scoped_closed 0 a ->
  scoped_closed 0 (constructor_result head a).
Proof. intros [p|] a Hcl Ha; cbn; auto. Qed.

Lemma constructor_cast_mapped : forall s t, subtype s t -> forall f head,
  (forall x, scoped_closed 0 (f x)) -> (forall p, head = Some p -> scoped_closed 0 p) ->
  constructor_cast head (scoped_map f (scope_type nil s)) ->
  constructor_cast head (scoped_map f (scope_type nil t)).
Proof.
  intros s t H. induction H; intros f head Hf Hhead Hcast;
    cbn [scope_type scoped_map] in Hcast |- *;
    try solve [inversion Hcast]; try assumption.
  - eauto.
  - inversion Hcast; subst. eapply cast_stem; [reflexivity |].
    eapply scoped_subtype_trans; [eassumption | now apply subtype_mapped].
  - inversion Hcast; subst. apply cast_modal. now apply IHsubtype.
  - inversion Hcast as [| | ? ? HC | |]; subst. apply cast_arrow.
    apply (scoped_subtype_trans _ (scoped_map f (scope_type nil vty1))); [| now apply subtype_mapped].
    eapply scoped_subtype_trans; [|exact HC].
    apply constructor_result_subtype; [exact Hhead | now apply subtype_mapped].
  - apply alpha_scope in H. now rewrite <- H.
  - inversion Hcast as [| | | | ? Hopen]; subst. apply cast_quant. intros u Hu.
    rewrite scope_map_all by assumption. apply IHsubtype; [now apply override_closed | exact Hhead |].
    rewrite <- scope_map_all by assumption. now apply Hopen.
  - inversion Hcast as [| | | | ? HC]; subst.
    specialize (HC st_leaf Logic.I) as HC0. cbn [scoped_open] in HC0.
    inversion HC0; subst. eapply cast_stem; [reflexivity |].
    apply scoped_subtype_generalize; [now apply Hhead |].
    intros u Hu. specialize (HC u Hu). cbn [scoped_open] in HC.
    inversion HC; subst; congruence || assumption.
  - inversion Hcast as [| | | | ? HC]; subst. specialize (HC st_leaf Logic.I). inversion HC.
  - inversion Hcast as [| | | | ? HC]; subst. apply cast_modal, cast_quant. intros u Hu.
    specialize (HC u Hu). inversion HC; assumption.
  - inversion Hcast as [| | | | ? HC]; subst. apply cast_arrow, scoped_subtype_generalize.
    + apply constructor_result_closed; [exact Hhead |].
      change (scoped_closed 1 (scoped_map f (scope_type (x :: nil) s))).
      now apply (mapped_type_closed s f (x :: nil)).
    + intros u Hu. specialize (HC u Hu). cbn [scoped_open] in HC.
      inversion HC as [| | ? ? E | |]; subst.
      eapply scoped_subtype_trans; [|exact E].
      apply constructor_result_subtype; [exact Hhead |].
      apply scoped_subtype_inst; [now apply (mapped_type_closed s f (x :: nil)) | exact Hu].
  - inversion Hcast as [| | | | ? HC]; subst.
    rewrite scope_replace, scoped_open_map by assumption.
    apply HC. now apply (mapped_type_closed u f nil).
  - assert (E : scope_type (x :: nil) t = scope_type nil t).
    { apply (scope_type_append_unbound t nil (x :: nil)). intros y [<- | []]. now left. }
    apply cast_quant. intros u Hu. rewrite E, scoped_closed_open_id.
    + exact Hcast.
    + now apply (mapped_type_closed t f nil).
  - inversion Hcast; subst. apply cast_arrow, scoped_subtype_reflexive.
    cbn. now apply (mapped_type_closed uty f nil).
  - inversion Hcast; subst. apply cast_arrow. cbn.
    apply scoped_subtype_fork; [assumption | apply scoped_subtype_reflexive; now apply (mapped_type_closed vty f nil)].
  - now apply cast_modal.
  - inversion Hcast. assumption.
Qed.

Lemma leaf_arrow_inv : forall a b, subtype Leaf (Funty a b) -> subtype (Stem a) b.
Proof.
  intros a b H. pose proof (constructor_cast_mapped _ _ H st_free None (fun _ => Logic.I)
    (ltac:(discriminate)) (cast_leaf None eq_refl)) as HC.
  rewrite scoped_map_id in HC. inversion HC; subst. eapply scoped_subtype_read; [eassumption | reflexivity | reflexivity].
Qed.

Lemma stem_arrow_inv : forall s a b, subtype (Stem s) (Funty a b) -> subtype (Fork s a) b.
Proof.
  intros s a b H. set (p := scope_type nil s).
  assert (Hp : scoped_closed 0 p) by exact (scope_type_closed s nil).
  assert (HC : constructor_cast (Some p) (scoped_map st_free (scope_type nil (Stem s)))).
  { rewrite scoped_map_id. apply (cast_stem (Some p) p p eq_refl). now apply scoped_subtype_reflexive. }
  apply (constructor_cast_mapped _ _ H st_free (Some p) (fun _ => Logic.I)) in HC.
  - rewrite scoped_map_id in HC. inversion HC; subst. eapply scoped_subtype_read; [eassumption | reflexivity | reflexivity].
  - intros q E. now inversion E.
Qed.

Lemma derive_stem_origin : forall gamma x t,
  derive gamma (Node @ x) t -> exists a, derive gamma x a /\ subtype (Stem a) t.
Proof.
  intros gamma x t H. apply derive_application_inv in H as [a [HF Hx]].
  exists a. split; [exact Hx |]. inversion HF; subst. now apply leaf_arrow_inv.
Qed.

Lemma derive_fork_origin : forall gamma x y t,
  derive gamma (Node @ x @ y) t -> exists a b, derive gamma x a /\ derive gamma y b /\ subtype (Fork a b) t.
Proof.
  intros gamma x y t H. apply derive_application_inv in H as [b [HF Hy]].
  apply derive_stem_origin in HF as [a [Hx Hsub]].
  exists a, b. repeat split; try assumption. now apply stem_arrow_inv.
Qed.

Inductive nominal_view (L : Prop) (S : scoped_type -> Prop)
    (F : scoped_type -> scoped_type -> Prop) : scoped_type -> Prop :=
| view_leaf : L -> nominal_view L S F st_leaf
| view_stem : forall a, S a -> nominal_view L S F (st_stem a)
| view_fork : forall a b, F a b -> nominal_view L S F (st_fork a b)
| view_arrow : forall a b, nominal_view L S F (st_arrow a b)
| view_modal : forall a, nominal_view L S F (st_asf a)
| view_quant : forall a,
    (forall u, scoped_closed 0 u -> nominal_view L S F (scoped_open 0 u a)) ->
    nominal_view L S F (st_all a).

Lemma nominal_view_mapped : forall s t, subtype s t -> forall L S F,
  (forall a b, scoped_subtype a b -> S a -> S b) ->
  (forall a b c d, scoped_subtype a c -> scoped_subtype b d -> F a b -> F c d) ->
  (forall a, (forall u, scoped_closed 0 u -> S (scoped_open 0 u a)) -> S (st_all a)) ->
  (forall a b, (forall u, scoped_closed 0 u -> F (scoped_open 0 u a) (scoped_open 0 u b)) -> F (st_all a) (st_all b)) ->
  forall f, (forall x, scoped_closed 0 (f x)) ->
  nominal_view L S F (scoped_map f (scope_type nil s)) ->
  nominal_view L S F (scoped_map f (scope_type nil t)).
Proof.
  intros s t H. induction H; intros L S F HS HF HGS HGF f Hf HV;
    cbn [scope_type scoped_map] in HV |- *;
    try assumption; try solve [apply view_arrow]; try solve [apply view_modal].
  - eauto.
  - inversion HV; subst. apply view_stem. eapply HS; [|eassumption]. now apply subtype_mapped.
  - inversion HV; subst. apply view_fork. eapply HF; [| |eassumption]; now apply subtype_mapped.
  - apply alpha_scope in H. now rewrite <- H.
  - inversion HV as [| | | | | ? Hopen]; subst. apply view_quant. intros u Hu.
    rewrite scope_map_all by assumption.
    apply IHsubtype; try assumption; [now apply override_closed |].
    rewrite <- scope_map_all by assumption. now apply Hopen.
  - inversion HV as [| | | | | ? Hopen]; subst. apply view_stem, HGS.
    intros u Hu. specialize (Hopen u Hu). inversion Hopen; assumption.
  - inversion HV as [| | | | | ? Hopen]; subst. apply view_fork, HGF.
    intros u Hu. specialize (Hopen u Hu). inversion Hopen; assumption.
  - inversion HV as [| | | | | ? Hopen]; subst. rewrite scope_replace, scoped_open_map by assumption.
    apply Hopen. now apply (mapped_type_closed u f nil).
  - assert (E : scope_type (x :: nil) t = scope_type nil t).
    { apply (scope_type_append_unbound t nil (x :: nil)). intros y [<- | []]. now left. }
    apply view_quant. intros u Hu. rewrite E, scoped_closed_open_id.
    + exact HV.
    + now apply (mapped_type_closed t f nil).
Qed.

Definition nominal_origin_view h :=
  nominal_view (h = st_leaf)
    (fun a => exists p, h = st_stem p /\ scoped_subtype p a)
    (fun a b => exists p q, h = st_fork p q /\ scoped_subtype p a /\ scoped_subtype q b).

Lemma nominal_subtype_view : forall a b, subtype a b ->
  nominal_origin_view (scope_type nil a) (scope_type nil a) ->
  nominal_origin_view (scope_type nil a) (scope_type nil b).
Proof.
  intros a b H. unfold nominal_origin_view. set (h := scope_type nil a).
  set (L := h = st_leaf).
  set (S := fun r => exists p, h = st_stem p /\ scoped_subtype p r).
  set (F := fun r s => exists p q, h = st_fork p q /\ scoped_subtype p r /\ scoped_subtype q s).
  rewrite <- (scoped_map_id (scope_type nil b)), <- (scoped_map_id h).
  apply (nominal_view_mapped a b H); unfold L, S, F; try (intros; constructor).
  - intros r s Hrs [p [Ep Hp]]. exists p; split; [exact Ep |]. eapply scoped_subtype_trans; eassumption.
  - intros r s t u Hrt Hsu [p [q [E [Hp Hq]]]]. exists p, q. repeat split; try assumption;
      eapply scoped_subtype_trans; eassumption.
  - intros r Hr. destruct (Hr st_leaf Logic.I) as [p [Hp _]]. exists p; split; [exact Hp |].
    apply scoped_subtype_generalize.
    + pose proof (scope_type_closed a nil) as Hcl. fold h in Hcl. now rewrite Hp in Hcl.
    + intros u Hu. destruct (Hr u Hu) as [p' [E Hsub]]. congruence.
  - intros r s Hrs. destruct (Hrs st_leaf Logic.I) as [p [q [E _]]]. exists p, q. repeat split; try assumption;
      apply scoped_subtype_generalize.
    + pose proof (scope_type_closed a nil) as Hcl. fold h in Hcl. rewrite E in Hcl. exact (proj1 Hcl).
    + intros u Hu. destruct (Hrs u Hu) as [p' [q' [E' [Hp Hq]]]]. congruence.
    + pose proof (scope_type_closed a nil) as Hcl. fold h in Hcl. rewrite E in Hcl. exact (proj2 Hcl).
    + intros u Hu. destruct (Hrs u Hu) as [p' [q' [E' [Hp Hq]]]]. congruence.
Qed.

Inductive tree_shape : Set :=
| shape_leaf
| shape_stem : Tree -> tree_shape
| shape_fork : Tree -> Tree -> tree_shape
| shape_other.

Definition shape_of (M : Tree) :=
  match M with
  | Node => shape_leaf
  | Node @ x => shape_stem x
  | Node @ x @ y => shape_fork x y
  | _ => shape_other
  end.

Lemma shape_of_leaf : forall M, shape_of M = shape_leaf -> M = Node.
Proof. destruct M as [z| | M N]; try discriminate; [reflexivity |]. destruct M; try discriminate. now destruct M1. Qed.

Lemma shape_of_stem : forall M x, shape_of M = shape_stem x -> M = Node @ x.
Proof.
  destruct M as [z| | M N]; try discriminate. destruct M; try discriminate; [cbn [shape_of]; congruence |].
  now destruct M1.
Qed.

Lemma shape_of_fork : forall M x y, shape_of M = shape_fork x y -> M = Node @ x @ y.
Proof.
  destruct M as [z| | M N]; try discriminate. destruct M; try discriminate.
  destruct M1; cbn [shape_of]; intros; congruence.
Qed.

Definition scoped_derive gamma M t := exists a, derive gamma M a /\ scope_type nil a = t.

Lemma scoped_derive_subtype : forall gamma M s t,
  scoped_derive gamma M s -> scoped_subtype s t -> scoped_derive gamma M t.
Proof.
  intros gamma M s t [a [Ha Ea]] Hsub.
  destruct Hsub as [s' [b [Es [Eb Hab]]]]. exists b. split; [|exact Eb].
  eapply derive_subtype; [exact Ha |].
  apply (sub_trans _ s'); [apply sub_alpha, alpha_scope; congruence | exact Hab].
Qed.

Lemma scoped_derive_read : forall gamma M t a,
  scoped_derive gamma M t -> scope_type nil a = t -> derive gamma M a.
Proof.
  intros gamma M t a [b [Hb Eb]] Ha. eapply derive_subtype; [exact Hb |].
  apply sub_alpha, alpha_scope. congruence.
Qed.

Lemma scoped_derive_app : forall gamma M N a b,
  scoped_derive gamma M (st_arrow a b) -> scoped_derive gamma N a -> scoped_derive gamma (M @ N) b.
Proof.
  intros gamma M N a b [t [Ht Et]] HN.
  destruct t; cbn in Et; try discriminate. injection Et as Ea Eb.
  exists t2. split; [|exact Eb]. eapply derive_app; [exact Ht |].
  eapply scoped_derive_read; eassumption.
Qed.

Lemma scoped_derive_concrete : forall gamma M t, derive gamma M t -> scoped_derive gamma M (scope_type nil t).
Proof. intros. exists t. auto. Qed.

Lemma scoped_derive_closed : forall gamma M t, scoped_derive gamma M t -> scoped_closed 0 t.
Proof. intros gamma M t [a [_ <-]]. exact (scope_type_closed a nil). Qed.

Fixpoint context_type_names (gamma : list (string * dtype)) : list nat :=
  match gamma with
  | nil => nil
  | (_, t) :: gamma => scoped_names (scope_type nil t) ++ context_type_names gamma
  end.

Lemma context_fresh : forall gamma x,
  ~ In x (context_type_names gamma) -> Forall (fun entry => free x (snd entry) = false) gamma.
Proof.
  induction gamma as [|[name t] gamma IH]; intros x H; cbn in *; [constructor |].
  rewrite in_app_iff in H. constructor; [|apply IH; tauto].
  cbn. destruct (free x t) eqn:E; [|reflexivity].
  exfalso. apply H. left. apply name_scope_free. tauto.
Qed.

Lemma scoped_derive_close : forall gamma M t x,
  ~ In x (context_type_names gamma) -> ~ In x (scoped_names t) ->
  scoped_derive gamma M (scoped_open 0 (st_free x) t) -> scoped_derive gamma M (st_all t).
Proof.
  intros gamma M t x Hg Ht [a [Ha Ea]]. exists (All x a). split.
  - apply derive_generalize; [now apply context_fresh | exact Ha].
  - now apply scope_all_intro.
Qed.

Lemma scoped_derive_gen : forall gamma M t,
  (forall u, scoped_closed 0 u -> scoped_derive gamma M (scoped_open 0 u t)) ->
  scoped_derive gamma M (st_all t).
Proof.
  intros gamma M t H. set (x := fresh_name (context_type_names gamma ++ scoped_names t)).
  assert (Hx : ~ In x (context_type_names gamma ++ scoped_names t)).
  { intro Hin. apply fresh_name_gt in Hin. unfold x in Hin. lia. }
  rewrite in_app_iff in Hx. apply (scoped_derive_close gamma M t x); try tauto.
  apply H. constructor.
Qed.

Lemma scoped_open_closed_inv : forall t i u,
  scoped_closed i (scoped_open i u t) -> scoped_closed (S i) t.
Proof.
  induction t; intros i u H; cbn in *; try tauto; try now (eapply IHt; eassumption).
  - destruct (Nat.eqb n i) eqn:E; [apply Nat.eqb_eq in E | cbn in H]; lia.
  - destruct H as [Ha Hb]; split; [exact (IHt1 i u Ha) | exact (IHt2 i u Hb)].
  - destruct H as [Ha Hb]; split; [exact (IHt1 i u Ha) | exact (IHt2 i u Hb)].
Qed.

Lemma scoped_subtype_drop : forall t, scoped_closed 0 t -> scoped_subtype (st_all t) t.
Proof.
  intros t Ht. pose proof (scoped_subtype_inst t st_leaf (scoped_closed_mono t 0 1 (ltac:(lia)) Ht) Logic.I) as H.
  now rewrite scoped_closed_open_id in H.
Qed.

(* These wrappers preserve the arrow types used to call an augmented branch. *)
Inductive branch_wrapper := eval_result | eval_fork | eager_fork.

Definition wrapper_named w t :=
  match w with eval_result => Asf t | eval_fork => bfff_aug t | eager_fork => bffs_aug t end.

Definition eval_stem_scoped := scope_type nil (Stem (Fork Leaf eval_ty)).
Definition eager_stem_scoped := scope_type nil (Stem (Fork Leaf eager_ty)).
Definition wrap_eval t := st_fork eval_stem_scoped (st_asf t).

Definition wrapper_scoped w t :=
  match w with eval_result => st_asf t | eval_fork => wrap_eval t
  | eager_fork => st_fork eager_stem_scoped (wrap_eval t) end.

Definition wrap_branch ws t := fold_right wrapper_scoped t ws.

Lemma wrapper_rep : forall w t,
  scope_type nil (wrapper_named w t) = wrapper_scoped w (scope_type nil t).
Proof. now destruct w. Qed.

Lemma wrapper_closed_iff : forall w t n, scoped_closed n (wrapper_scoped w t) <-> scoped_closed n t.
Proof. destruct w; intros; cbn; intuition lia. Qed.

Lemma wrap_branch_closed : forall ws t n, scoped_closed n (wrap_branch ws t) <-> scoped_closed n t.
Proof.
  induction ws as [|w ws IH]; intros t n; [reflexivity |].
  change (scoped_closed n (wrapper_scoped w (wrap_branch ws t)) <-> scoped_closed n t).
  now rewrite wrapper_closed_iff, IH.
Qed.

Lemma wrapper_names : forall w t, scoped_names (wrapper_scoped w t) = scoped_names t.
Proof. now destruct w. Qed.

Lemma wrap_branch_names : forall ws t, scoped_names (wrap_branch ws t) = scoped_names t.
Proof.
  induction ws as [|w ws IH]; intro t; [reflexivity |].
  change (scoped_names (wrapper_scoped w (wrap_branch ws t)) = scoped_names t).
  now rewrite wrapper_names, IH.
Qed.

Lemma wrapper_open : forall w t u n,
  scoped_open n u (wrapper_scoped w t) = wrapper_scoped w (scoped_open n u t).
Proof.
  destruct w; intros; cbn [wrapper_scoped wrap_eval scoped_open]; try reflexivity;
    rewrite ?(scoped_closed_open_id eval_stem_scoped), ?(scoped_closed_open_id eager_stem_scoped);
    try reflexivity; try (eapply scoped_closed_mono; [| exact (scope_type_closed _ nil)]; lia).
Qed.

Lemma wrap_branch_open : forall ws t u n,
  scoped_open n u (wrap_branch ws t) = wrap_branch ws (scoped_open n u t).
Proof.
  induction ws as [|w ws IH]; intros t u n; [reflexivity |].
  change (scoped_open n u (wrapper_scoped w (wrap_branch ws t)) = wrapper_scoped w (wrap_branch ws (scoped_open n u t))).
  now rewrite wrapper_open, IH.
Qed.

Lemma wrapper_monotone : forall w s t, scoped_subtype s t -> scoped_subtype (wrapper_scoped w s) (wrapper_scoped w t).
Proof.
  intros w s t [a [b [Ea [Eb H]]]]. exists (wrapper_named w a), (wrapper_named w b).
  repeat split; try now rewrite wrapper_rep, ?Ea, ?Eb.
  destruct w; cbn [wrapper_named]; unfold bffs_aug, bfff_aug;
    repeat first [apply sub_asf | apply sub_fork | apply sub_zero | exact H].
Qed.

Lemma wrap_branch_monotone : forall ws s t, scoped_subtype s t -> scoped_subtype (wrap_branch ws s) (wrap_branch ws t).
Proof. induction ws; intros; [assumption |]. apply wrapper_monotone. now apply IHws. Qed.

Lemma wrapper_distribute : forall w t, scoped_closed 1 t ->
  scoped_subtype (st_all (wrapper_scoped w t)) (wrapper_scoped w (st_all t)).
Proof.
  assert (Hfork : forall c t, scoped_closed 0 c -> scoped_closed 1 t ->
    scoped_subtype (st_all (st_fork c t)) (st_fork c (st_all t))).
  { intros c t Hc Ht.
    apply (scoped_subtype_trans _ (st_fork (st_all c) (st_all t))).
    - apply scoped_subtype_all_shape; [eapply scoped_closed_mono; [|exact Hc]; lia |exact Ht].
    - apply scoped_subtype_fork; [now apply scoped_subtype_drop | now apply scoped_subtype_reflexive]. }
  intros w t Ht. assert (Hasf : scoped_subtype (st_all (st_asf t)) (st_asf (st_all t))).
  { now apply scoped_subtype_all_unary. }
  assert (Heval : scoped_subtype (st_all (wrap_eval t)) (wrap_eval (st_all t))).
  { unfold wrap_eval. apply (scoped_subtype_trans _ (st_fork eval_stem_scoped (st_all (st_asf t)))).
    - apply Hfork; [exact (scope_type_closed _ nil) | exact Ht].
    - apply scoped_subtype_fork; [apply scoped_subtype_reflexive; exact (scope_type_closed _ nil) | exact Hasf]. }
  destruct w; try assumption. unfold wrapper_scoped.
  apply (scoped_subtype_trans _ (st_fork eager_stem_scoped (st_all (wrap_eval t)))).
  - apply Hfork; [exact (scope_type_closed _ nil) | apply (proj2 (wrapper_closed_iff eval_fork t 1)); exact Ht].
  - apply scoped_subtype_fork; [apply scoped_subtype_reflexive; exact (scope_type_closed _ nil) | exact Heval].
Qed.

Lemma wrap_branch_distribute : forall ws t, scoped_closed 1 t ->
  scoped_subtype (st_all (wrap_branch ws t)) (wrap_branch ws (st_all t)).
Proof.
  induction ws as [|w ws IH]; intros t Ht; [now apply scoped_subtype_reflexive |].
  apply (scoped_subtype_trans _ (wrapper_scoped w (st_all (wrap_branch ws t)))).
  - apply wrapper_distribute. now apply wrap_branch_closed.
  - apply wrapper_monotone. now apply IH.
Qed.

Definition weak_derive gamma M (large : bool) t :=
  exists ws, Forall (fun w => large = true \/ w = eval_result) ws /\ scoped_derive gamma M (wrap_branch ws t).

Lemma weak_derive_plain : forall gamma M k t, scoped_derive gamma M t -> weak_derive gamma M k t.
Proof. intros. exists nil. split; [constructor | assumption]. Qed.

Lemma weak_derive_subtype : forall gamma M k s t,
  scoped_subtype s t -> weak_derive gamma M k s -> weak_derive gamma M k t.
Proof.
  intros gamma M k s t Hsub [ws [Hw HM]]. exists ws. split; [exact Hw |].
  eapply scoped_derive_subtype; [exact HM | now apply wrap_branch_monotone].
Qed.

Lemma weak_derive_unwrap : forall gamma M k w t,
  (k = true \/ w = eval_result) -> weak_derive gamma M k (wrapper_scoped w t) -> weak_derive gamma M k t.
Proof.
  intros gamma M k w t Hallowed [ws [Hws HM]]. exists (ws ++ w :: nil)%list. split.
  - apply Forall_app. split; [exact Hws | constructor; [exact Hallowed | constructor]].
  - unfold wrap_branch in *. now rewrite fold_right_app.
Qed.

Lemma weak_derive_gen : forall gamma M k t,
  (forall u, scoped_closed 0 u -> weak_derive gamma M k (scoped_open 0 u t)) ->
  weak_derive gamma M k (st_all t).
Proof.
  intros gamma M k t H.
  set (x := fresh_name (context_type_names gamma ++ scoped_names t)).
  assert (Hx : ~ In x (context_type_names gamma ++ scoped_names t)).
  { intro Hin. apply fresh_name_gt in Hin. unfold x in Hin. lia. }
  rewrite in_app_iff in Hx.
  destruct (H (st_free x) Logic.I) as [ws [Hw HM]]. exists ws. split; [exact Hw |].
  eapply scoped_derive_subtype with (s := st_all (wrap_branch ws t)).
  - apply (scoped_derive_close gamma M (wrap_branch ws t) x); [tauto | rewrite wrap_branch_names; tauto |].
    now rewrite wrap_branch_open.
  - apply wrap_branch_distribute. apply (scoped_open_closed_inv t 0 (st_free x)).
    apply (proj1 (wrap_branch_closed ws _ 0)). exact (scoped_derive_closed _ _ _ HM).
Qed.

Lemma weak_derive_arrow : forall gamma M a b,
  weak_derive gamma M false (st_arrow a b) -> scoped_derive gamma M (st_arrow a b).
Proof.
  intros gamma M a b [ws [Hw HM]].
  assert (Hconv : forall ws', Forall (fun w => false = true \/ w = eval_result) ws' ->
    scoped_closed 0 (st_arrow a b) -> scoped_subtype (wrap_branch ws' (st_arrow a b)) (st_arrow a b)).
  { induction ws' as [|w ws' IH']; intros Hw' Hcl; [now apply scoped_subtype_reflexive |].
    inversion Hw' as [| ? ? [Hbad | ->] Hrest]; subst; [discriminate |].
    destruct (IH' Hrest Hcl) as [s [t [Es [Et Hsub]]]].
    destruct t; cbn in Et; try discriminate.
    exists (Asf s), (Funty t1 t2). split.
    - cbn [scope_type wrap_branch fold_right wrapper_scoped]. now rewrite Es.
    - split; [exact Et | now apply subtype_asf_arrow]. }
  eapply scoped_derive_subtype; [exact HM |]. apply Hconv.
  - exact Hw.
  - apply (proj1 (wrap_branch_closed ws _ 0)). exact (scoped_derive_closed _ _ _ HM).
Qed.

Lemma weak_derive_two_arrows : forall gamma M a b c,
  weak_derive gamma M true (st_arrow a (st_arrow b c)) -> scoped_derive gamma M (st_arrow a (st_arrow b c)).
Proof.
  intros gamma M a b c [ws [_ HM]].
  assert (Hconv : forall ws', scoped_closed 0 (st_arrow a (st_arrow b c)) ->
    scoped_subtype (wrap_branch ws' (st_arrow a (st_arrow b c))) (st_arrow a (st_arrow b c))).
  { induction ws' as [|w ws' IH]; intros Hcl; [now apply scoped_subtype_reflexive |].
    destruct (IH Hcl) as [s [t [Es [Et Hsub]]]].
    destruct t; cbn in Et; try discriminate. destruct t2; cbn in Et; try discriminate.
    exists (wrapper_named w s), (Funty t1 (Funty t2_1 t2_2)). split.
    - rewrite wrapper_rep. cbn [wrap_branch fold_right]. now rewrite Es.
    - split; [exact Et |]. destruct w; cbn [wrapper_named];
        auto using subtype_asf_arrow, subtype_bfff_aug_arrow, subtype_bffs_aug_arrow. }
  eapply scoped_derive_subtype; [exact HM |]. apply Hconv.
  apply (proj1 (wrap_branch_closed ws _ 0)). exact (scoped_derive_closed _ _ _ HM).
Qed.

Lemma nominal_view_forget : forall L S F L' S' F' t,
  (L -> L') -> (forall a, S a -> S' a) -> (forall a b, F a b -> F' a b) ->
  nominal_view L S F t -> nominal_view L' S' F' t.
Proof. intros L S F L' S' F' t HL HS HF H. induction H; constructor; auto. Qed.

(* Recover the exposed components of a typed tree. An augmented component
   carries the typing needed by its use as a branch. *)
Definition stem_slot gamma sh (weak : bool) t :=
  match sh with shape_stem x =>
      if weak then weak_derive gamma x true t else scoped_derive gamma x t
  | _ => False
  end.

Definition fork_slots gamma sh (weak : bool) a b :=
  match sh with shape_fork x y =>
      scoped_derive gamma x a /\
      if weak then weak_derive gamma y false b else scoped_derive gamma y b
  | _ => False
  end.

Definition tree_slots gamma sh weak t :=
  match sh with
  | shape_other => True
  | _ => nominal_view (sh = shape_leaf) (stem_slot gamma sh weak) (fork_slots gamma sh weak) t
  end.

Lemma tree_slots_typed : forall gamma M t, scoped_derive gamma M t -> tree_slots gamma (shape_of M) false t.
Proof.
  intros gamma M t [a [HT <-]]. destruct (shape_of M) eqn:E; cbn [tree_slots]; [| | |constructor].
  - apply shape_of_leaf in E. subst M.
    assert (Hsub : subtype Leaf a) by (inversion HT; assumption).
    eapply nominal_view_forget; [| | | apply (nominal_subtype_view _ _ Hsub); constructor; reflexivity].
    + intros _. reflexivity.
    + intros b [p [Hp Hpb]]. discriminate.
    + intros b c [p [q [Hq Hpq]]]. discriminate.
  - apply shape_of_stem in E. subst M. apply derive_stem_origin in HT as [b [Hx Hsub]].
    eapply nominal_view_forget; [| | | apply (nominal_subtype_view _ _ Hsub)].
    + discriminate.
    + intros r [p [Hp Hpr]]. cbn [stem_slot]. injection Hp as <-.
      eapply scoped_derive_subtype; [exact (scoped_derive_concrete _ _ _ Hx) | exact Hpr].
    + intros r s [p [q [Hp Hpq]]]. discriminate.
    + eapply view_stem. eexists. split; [reflexivity | apply scoped_subtype_reflexive; exact (scope_type_closed b nil)].
  - apply shape_of_fork in E. subst M. apply derive_fork_origin in HT as [b [c [Hx [Hy Hsub]]]].
    eapply nominal_view_forget; [| | | apply (nominal_subtype_view _ _ Hsub)].
    + discriminate.
    + intros r [p [Hp Hpr]]. discriminate.
    + intros r s [p [q [Hp [Hpr Hqs]]]]. cbn [fork_slots]. injection Hp as <- <-. split.
      * eapply scoped_derive_subtype; [exact (scoped_derive_concrete _ _ _ Hx) | exact Hpr].
      * eapply scoped_derive_subtype; [exact (scoped_derive_concrete _ _ _ Hy) | exact Hqs].
    + eapply view_fork. exists (scope_type nil b), (scope_type nil c). repeat split;
        apply scoped_subtype_reflexive; exact (scope_type_closed _ nil).
Qed.

Lemma tree_slots_weaken : forall gamma sh t, tree_slots gamma sh false t -> tree_slots gamma sh true t.
Proof.
  intros gamma sh t. destruct sh; cbn [tree_slots]; try tauto;
    apply nominal_view_forget; cbn [stem_slot fork_slots]; try tauto; intros.
  - now apply weak_derive_plain.
  - destruct H. split; [assumption | now apply weak_derive_plain].
Qed.

Lemma tree_slots_gen : forall gamma sh k t,
  (forall u, scoped_closed 0 u -> tree_slots gamma sh k (scoped_open 0 u t)) ->
  tree_slots gamma sh k (st_all t).
Proof. intros. destruct sh; try exact Logic.I; apply view_quant; exact H. Qed.

Lemma tree_slots_mapped : forall s t, subtype s t -> forall gamma sh k f,
  (forall x, scoped_closed 0 (f x)) ->
  tree_slots gamma sh k (scoped_map f (scope_type nil s)) ->
  tree_slots gamma sh k (scoped_map f (scope_type nil t)).
Proof.
  intros s t H gamma sh k f Hf. destruct sh; cbn [tree_slots]; try tauto;
    apply (nominal_view_mapped s t H); cbn [stem_slot fork_slots]; try assumption;
    try solve [tauto]; try solve [intros; match goal with
      | Hbad : forall u : scoped_type, scoped_closed 0 u -> False |- False => exact (Hbad st_leaf Logic.I)
      end].
  - destruct k; intros a b Hsub HM; [eapply weak_derive_subtype | eapply scoped_derive_subtype]; eassumption.
  - destruct k; intros a Ha; [now apply weak_derive_gen | now apply scoped_derive_gen].
  - intros a b c d Hac Hbd [Ha Hb]. split.
    + eapply scoped_derive_subtype; eassumption.
    + destruct k; [eapply weak_derive_subtype | eapply scoped_derive_subtype]; eassumption.
  - intros a b Hab. split.
    + apply scoped_derive_gen. intros u Hu. exact (proj1 (Hab u Hu)).
    + destruct k; [apply weak_derive_gen | apply scoped_derive_gen]; intros u Hu; exact (proj2 (Hab u Hu)).
Qed.

Lemma tree_slots_subtype : forall gamma sh k s t,
  scoped_subtype s t -> tree_slots gamma sh k s -> tree_slots gamma sh k t.
Proof.
  intros gamma sh k s t [a [b [<- [<- Hsub]]]].
  pose proof (tree_slots_mapped a b Hsub gamma sh k st_free (fun _ => Logic.I)) as H.
  now rewrite !scoped_map_id in H.
Qed.

Lemma tree_slots_leaf : forall gamma sh k,
  tree_slots gamma sh k st_leaf -> sh = shape_leaf \/ sh = shape_other.
Proof. intros; destruct sh; try tauto; inversion H; tauto || discriminate. Qed.

Lemma tree_slots_stem : forall gamma sh k a,
  tree_slots gamma sh k (st_stem a) -> sh = shape_other \/ stem_slot gamma sh k a.
Proof. intros; destruct sh; try tauto; inversion H; tauto. Qed.

Lemma tree_slots_fork : forall gamma sh k a b,
  tree_slots gamma sh k (st_fork a b) -> sh = shape_other \/ fork_slots gamma sh k a b.
Proof. intros; destruct sh; try tauto; inversion H; tauto. Qed.

Lemma scoped_subtype_arrow : forall a b c d,
  scoped_subtype c a -> scoped_subtype b d -> scoped_subtype (st_arrow a b) (st_arrow c d).
Proof.
  intros a b c d [s [t [Es [Et H]]]] [u [v [Eu [Ev H']]]].
  exists (Funty t u), (Funty s v). cbn [scope_type]. repeat split; try congruence. now apply sub_funty.
Qed.

Lemma scoped_subtype_modal : forall a b,
  scoped_subtype a b -> scoped_subtype (st_asf a) (st_asf b).
Proof.
  intros a b [s [t [Es [Et H]]]]. exists (Asf s), (Asf t).
  cbn [scope_type]. repeat split; try congruence. now apply sub_asf.
Qed.

Lemma scoped_subtype_closed : forall a b,
  scoped_subtype a b -> scoped_closed 0 a /\ scoped_closed 0 b.
Proof. intros a b [s [t [<- [<- H]]]]. split; exact (scope_type_closed _ nil). Qed.

Fixpoint scoped_size t :=
  match t with
  | st_all t | st_stem t | st_asf t => S (scoped_size t)
  | st_arrow a b | st_fork a b => S (scoped_size a + scoped_size b)
  | _ => 1
  end.

Lemma scoped_open_size : forall t i x,
  scoped_size (scoped_open i (st_free x) t) = scoped_size t.
Proof. induction t; intros; cbn; try now rewrite ?IHt, ?IHt1, ?IHt2. now destruct (Nat.eqb n i). Qed.

Lemma scoped_open_positive : forall t i x y p,
  x <> y -> scoped_positive p x (scoped_open i (st_free y) t) = scoped_positive p x t.
Proof.
  induction t; intros; cbn; try now rewrite ?IHt, ?IHt1, ?IHt2.
  destruct (Nat.eqb n i); cbn; [now rewrite (proj2 (Nat.eqb_neq x y) H) | reflexivity].
Qed.

Definition oriented_subtype (p : bool) := if p then scoped_subtype else fun a b => scoped_subtype b a.

Lemma scoped_positive_subtype : forall t x p a b,
  scoped_closed 0 t -> scoped_subtype a b -> scoped_positive p x t = true ->
  oriented_subtype p
    (scoped_map (override_type st_free x a) t)
    (scoped_map (override_type st_free x b) t).
Proof.
  assert (H : forall n t, scoped_size t < n -> forall x p a b,
    scoped_closed 0 t -> scoped_subtype a b -> scoped_positive p x t = true ->
    oriented_subtype p (scoped_map (override_type st_free x a) t) (scoped_map (override_type st_free x b) t)).
  { induction n as [|n IH]; intros t Hsize x p a b Hcl Hsub Hpos; [lia |].
    pose proof (scoped_subtype_closed _ _ Hsub) as [Ha Hb].
    pose proof (override_closed st_free x a (fun _ => Logic.I) Ha) as Hfa.
    pose proof (override_closed st_free x b (fun _ => Logic.I) Hb) as Hfb.
    destruct t; cbn in Hsize, Hcl, Hpos; cbn [scoped_map].
    - lia.
    - unfold override_type. destruct (Nat.eqb n0 x) eqn:E.
      + apply Nat.eqb_eq in E. subst n0. now rewrite Nat.eqb_refl in Hpos; subst p.
      + destruct p; apply scoped_subtype_reflexive; constructor.
    - set (u := scoped_map (override_type st_free x a) t).
      set (v := scoped_map (override_type st_free x b) t).
      set (y := fresh_name (x :: scoped_names u ++ scoped_names v)).
      assert (Hy : ~ In y (x :: scoped_names u ++ scoped_names v)).
      { intro Hin. apply fresh_name_gt in Hin. unfold y in Hin. lia. }
      cbn [In] in Hy. rewrite in_app_iff in Hy.
      assert (Hxy : x <> y) by tauto.
      assert (Hp' : scoped_positive p x (scoped_open 0 (st_free y) t) = true) by (now rewrite scoped_open_positive).
      assert (Hsize' : scoped_size (scoped_open 0 (st_free y) t) < n) by (rewrite scoped_open_size; lia).
      specialize (IH _ Hsize' x p a b (scoped_open_closed t 0 (st_free y) Hcl Logic.I) Hsub Hp').
      rewrite !scoped_open_map in IH by assumption. cbn [scoped_map] in IH.
      unfold override_type at 1 3 in IH. rewrite (proj2 (Nat.eqb_neq y x) (ltac:(congruence))) in IH.
      fold u v in IH.
      destruct p; [apply (scoped_subtype_quant u v y) | apply (scoped_subtype_quant v u y)]; try tauto; exact IH.
    - apply Bool.andb_true_iff in Hpos as [H1 H2]. destruct Hcl as [Hc1 Hc2].
      pose proof (IH t1 (ltac:(lia)) x (negb p) a b Hc1 Hsub H1) as E1.
      pose proof (IH t2 (ltac:(lia)) x p a b Hc2 Hsub H2) as E2.
      destruct p; apply scoped_subtype_arrow; assumption.
    - destruct p; apply scoped_subtype_reflexive; constructor.
    - pose proof (IH t (ltac:(lia)) x p a b Hcl Hsub Hpos) as E.
      destruct p; now apply scoped_subtype_stem.
    - apply Bool.andb_true_iff in Hpos as [H1 H2]. destruct Hcl as [Hc1 Hc2].
      pose proof (IH t1 (ltac:(lia)) x p a b Hc1 Hsub H1) as E1.
      pose proof (IH t2 (ltac:(lia)) x p a b Hc2 Hsub H2) as E2.
      destruct p; apply scoped_subtype_fork; assumption.
    - pose proof (IH t (ltac:(lia)) x p a b Hcl Hsub Hpos) as E.
      destruct p; now apply scoped_subtype_modal. }
  intros t x p a b Hcl Hsub Hpos. apply (H (S (scoped_size t))); try assumption. lia.
Qed.

Lemma scoped_replace_covariant : forall t x a b,
  positive true x t = true -> scoped_subtype a b ->
  scoped_subtype (scoped_map (override_type st_free x a) (scope_type nil t))
    (scoped_map (override_type st_free x b) (scope_type nil t)).
Proof.
  intros. apply (scoped_positive_subtype _ _ true); try assumption.
  - exact (scope_type_closed t nil).
  - now rewrite scope_positive.
Qed.

Definition head_result X Y Z :=
  match shape_of X with
  | shape_leaf => Some Y
  | shape_stem x => Some (x @ Z @ (Y @ Z))
  | shape_fork w x =>
      match shape_of Z with
      | shape_leaf => Some w
      | shape_stem z => Some (x @ z)
      | shape_fork z1 z2 => Some (Y @ z1 @ z2)
      | shape_other => None
      end
  | shape_other => None
  end.

Definition head_arrow gamma X Y a b := forall Z R,
  scoped_derive gamma Z a -> head_result X Y Z = Some R -> scoped_derive gamma R b.

Definition right_slot gamma sh Y t :=
  match sh with
  | shape_leaf => scoped_derive gamma Y t
  | shape_stem _ => weak_derive gamma Y false t
  | shape_fork _ _ => weak_derive gamma Y true t
  | shape_other => True
  end.

Lemma right_slot_plain : forall gamma sh Y t,
  scoped_derive gamma Y t -> right_slot gamma sh Y t.
Proof. intros. destruct sh; cbn [right_slot]; try exact Logic.I; try assumption; now apply weak_derive_plain. Qed.

Lemma right_slot_subtype : forall gamma sh Y a b,
  scoped_subtype a b -> right_slot gamma sh Y a -> right_slot gamma sh Y b.
Proof.
  intros. destruct sh; cbn [right_slot] in *; try exact Logic.I;
    first [eapply scoped_derive_subtype; eassumption | eapply weak_derive_subtype; eassumption].
Qed.

Lemma right_slot_gen : forall gamma sh Y b,
  (forall u, scoped_closed 0 u -> right_slot gamma sh Y (scoped_open 0 u b)) ->
  right_slot gamma sh Y (st_all b).
Proof. intros. destruct sh; cbn [right_slot] in *; try exact Logic.I; now first [apply scoped_derive_gen | apply weak_derive_gen]. Qed.

Lemma head_k : forall gamma X Y a b,
  tree_slots gamma (shape_of X) true st_leaf -> right_slot gamma (shape_of X) Y b ->
  head_arrow gamma X Y a b.
Proof.
  intros gamma X Y a b HX HY Z R HZ E. apply tree_slots_leaf in HX as [HX | HX]; unfold head_result in E;
    rewrite HX in E; [|discriminate]. inversion E; subst. now rewrite HX in HY.
Qed.

Lemma head_s : forall gamma X Y a b c,
  tree_slots gamma (shape_of X) true (st_stem (st_arrow a (st_arrow b c))) ->
  right_slot gamma (shape_of X) Y (st_arrow a b) -> head_arrow gamma X Y a c.
Proof.
  intros gamma X Y a b c HX HY Z R HZ E. apply tree_slots_stem in HX.
  unfold head_result in E. destruct (shape_of X); cbn [stem_slot right_slot] in *; try discriminate;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [HX | HX]; [discriminate |]. inversion E; subst.
  apply (scoped_derive_app _ _ _ b).
  - apply (scoped_derive_app _ _ _ a); [now apply weak_derive_two_arrows | exact HZ].
  - apply (scoped_derive_app _ _ _ a); [now apply weak_derive_arrow | exact HZ].
Qed.

Lemma head_case_leaf : forall gamma X Y a b c,
  tree_slots gamma (shape_of X) true (st_fork a b) ->
  right_slot gamma (shape_of X) Y c -> head_arrow gamma X Y st_leaf a.
Proof.
  intros gamma X Y a b c HX HY Z R HZ E. apply tree_slots_fork in HX.
  unfold head_result in E. destruct (shape_of X); cbn [fork_slots right_slot] in *; try discriminate;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [HX | [Hw Hx]]; [discriminate |].
  apply tree_slots_typed, tree_slots_leaf in HZ as [HZ | HZ]; rewrite HZ in E; [|discriminate].
  now inversion E; subst.
Qed.

Lemma head_case_stem : forall gamma X Y a b c d,
  tree_slots gamma (shape_of X) true (st_fork a (st_arrow b c)) ->
  right_slot gamma (shape_of X) Y d -> head_arrow gamma X Y (st_stem b) c.
Proof.
  intros gamma X Y a b c d HX HY Z R HZ E. apply tree_slots_fork in HX.
  unfold head_result in E. destruct (shape_of X); cbn [fork_slots right_slot] in *; try discriminate;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [HX | [Hw Hx]]; [discriminate |].
  apply tree_slots_typed, tree_slots_stem in HZ.
  destruct (shape_of Z); cbn [stem_slot] in HZ; try discriminate;
    try solve [destruct HZ as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HZ as [HZ | HZ]; [discriminate |]. inversion E; subst.
  apply (scoped_derive_app _ _ _ b); [now apply weak_derive_arrow | exact HZ].
Qed.

Lemma head_case_fork : forall gamma X Y p q a b c,
  tree_slots gamma (shape_of X) true (st_fork p q) ->
  right_slot gamma (shape_of X) Y (st_arrow a (st_arrow b c)) -> head_arrow gamma X Y (st_fork a b) c.
Proof.
  intros gamma X Y p q a b c HX HY Z R HZ E. apply tree_slots_fork in HX.
  unfold head_result in E. destruct (shape_of X); cbn [fork_slots right_slot] in *; try discriminate;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [HX | [Hw Hx]]; [discriminate |].
  apply tree_slots_typed, tree_slots_fork in HZ.
  destruct (shape_of Z); cbn [fork_slots] in HZ; try discriminate;
    try solve [destruct HZ as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HZ as [HZ | [Hz1 Hz2]]; [discriminate |]. inversion E; subst.
  apply (scoped_derive_app _ _ _ b); [|exact Hz2].
  apply (scoped_derive_app _ _ _ a); [now apply weak_derive_two_arrows | exact Hz1].
Qed.

Lemma head_recursion : forall gamma X Y xs a b,
  NoDup xs -> tree_slots gamma (shape_of X) true (st_stem (scope_type nil omega21_ty)) ->
  right_slot gamma (shape_of X) Y (scope_type nil omega22_ty) ->
  let p := scope_type nil (bind_many xs (Funty a b)) in
  head_arrow gamma X Y (scope_type nil omega2_ty) (st_arrow (st_arrow p p) p).
Proof.
  intros gamma X Y xs a b Hdup HX HY p.
  eapply (head_s _ _ _ _ (st_arrow (st_arrow p p) p)).
  - eapply tree_slots_subtype; [|exact HX]. apply scoped_subtype_stem.
    exists omega21_ty, (Funty omega2_ty (Funty (Funty (Funty (bind_many xs (Funty a b)) (bind_many xs (Funty a b)))
      (bind_many xs (Funty a b))) (Funty (Funty (bind_many xs (Funty a b)) (bind_many xs (Funty a b))) (bind_many xs (Funty a b))))).
    repeat split. apply subtype_omega21_arrow.
  - eapply right_slot_subtype; [|exact HY].
    exists omega22_ty, (Funty omega2_ty (Funty (Funty (bind_many xs (Funty a b)) (bind_many xs (Funty a b))) (bind_many xs (Funty a b)))).
    repeat split. now apply subtype_omega22_arrow.
Qed.

Lemma scoped_leaf_origin : forall gamma U,
  scoped_derive gamma Node U -> scoped_subtype st_leaf U.
Proof. intros gamma U [a [Ha <-]]. exists Leaf, a. repeat split. inversion Ha; assumption. Qed.

Lemma scoped_stem_origin : forall gamma z U,
  scoped_derive gamma (Node @ z) U -> exists a, scoped_derive gamma z a /\ scoped_subtype (st_stem a) U.
Proof.
  intros gamma z U [t [Ht <-]]. apply derive_stem_origin in Ht as [a [Ha Hsub]].
  exists (scope_type nil a). split; [now apply scoped_derive_concrete |].
  exists (Stem a), t. repeat split; assumption.
Qed.

Lemma scoped_fork_origin : forall gamma z1 z2 U,
  scoped_derive gamma (Node @ z1 @ z2) U ->
  exists a b, scoped_derive gamma z1 a /\ scoped_derive gamma z2 b /\ scoped_subtype (st_fork a b) U.
Proof.
  intros gamma z1 z2 U [t [Ht <-]]. apply derive_fork_origin in Ht as [a [b [Ha [Hb Hsub]]]].
  exists (scope_type nil a), (scope_type nil b). repeat split; try now apply scoped_derive_concrete.
  exists (Fork a b), t. repeat split; assumption.
Qed.

Lemma weak_stem_branch_instance : forall gamma M t x b a,
  b <> x -> free b t = false -> scoped_closed 0 a ->
  weak_derive gamma M false (scope_type nil (tree_stem_branch x b t)) ->
  scoped_derive gamma M (st_arrow a (scoped_map (override_type st_free x (st_stem a)) (scope_type nil t))).
Proof.
  intros gamma M t x b a Hneq Hfree Hcl H.
  pose proof (mapped_stem_branch_open t st_free x b a (fun _ => Logic.I) Hcl Hneq Hfree) as E.
  rewrite scoped_map_id in E. apply weak_derive_arrow.
  eapply weak_derive_subtype; [|exact H].
  rewrite <- E. apply scoped_subtype_inst; [exact (scope_type_closed _ (b :: nil)) | exact Hcl].
Qed.

Lemma weak_fork_branch_instance : forall gamma M t x a b u v,
  a <> x -> b <> x -> a <> b -> free a t = false -> free b t = false ->
  scoped_closed 0 u -> scoped_closed 0 v ->
  weak_derive gamma M true (scope_type nil (tree_fork_branch x a b t)) ->
  scoped_derive gamma M (st_arrow u (st_arrow v
    (scoped_map (override_type st_free x (st_fork u v)) (scope_type nil t)))).
Proof.
  intros gamma M t x a b u v Hax Hbx Hab Hfa Hfb Hu Hv H.
  destruct (mapped_fork_branch_open t st_free x a b u v (fun _ => Logic.I) Hu Hv Hax Hbx Hab Hfa Hfb)
    as [body [E1 E2]]. rewrite scoped_map_id in E1. apply weak_derive_two_arrows.
  eapply weak_derive_subtype; [|exact H]. rewrite <- E2.
  assert (Hcl : scoped_closed 1 (tree_fork_body x a b t)) by exact (scope_type_closed _ (a :: nil)).
  eapply (scoped_subtype_trans _ (st_all body)).
  - rewrite <- E1. now apply scoped_subtype_inst.
  - apply scoped_subtype_inst; [|exact Hv].
    pose proof (scoped_open_closed _ 0 u Hcl Hu) as Hb'. now rewrite E1 in Hb'.
Qed.

Lemma head_tree_match : forall gamma X Y x a b t U,
  a <> x -> b <> x -> a <> b -> free a t = false -> free b t = false -> positive true x t = true ->
  tree_slots gamma (shape_of X) true (scope_type nil (Fork (replace x Leaf t) (tree_stem_branch x b t))) ->
  right_slot gamma (shape_of X) Y (scope_type nil (tree_fork_branch x a b t)) ->
  head_arrow gamma X Y (scope_type nil U) (scope_type nil (replace x U t)).
Proof.
  intros gamma X Y x a b t U Hax Hbx Hab Hfa Hfb Hpos HX HY Z R HZ E.
  apply tree_slots_fork in HX. unfold head_result in E.
  destruct (shape_of X); cbn [fork_slots right_slot] in *; try discriminate;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [HX | [Hw Hx]]; [discriminate |].
  rewrite scoped_named_replace. destruct (shape_of Z) eqn:EZ; try discriminate; inversion E; subst R.
  - apply shape_of_leaf in EZ. subst Z. apply scoped_leaf_origin in HZ.
    eapply scoped_derive_subtype; [exact Hw |]. rewrite scoped_named_replace.
    now apply scoped_replace_covariant.
  - apply shape_of_stem in EZ. subst Z. apply scoped_stem_origin in HZ as [s [Hs Hsub]].
    eapply scoped_derive_subtype; [|exact (scoped_replace_covariant t x (st_stem s) _ Hpos Hsub)].
    eapply scoped_derive_app; [|exact Hs]. eapply (weak_stem_branch_instance _ _ t x b s); try eassumption.
    exact (scoped_derive_closed _ _ _ Hs).
  - apply shape_of_fork in EZ. subst Z. apply scoped_fork_origin in HZ as [s [r [Hs [Hr Hsub]]]].
    eapply scoped_derive_subtype; [|exact (scoped_replace_covariant t x (st_fork s r) _ Hpos Hsub)].
    eapply scoped_derive_app; [|exact Hr]. eapply scoped_derive_app; [|exact Hs].
    eapply (weak_fork_branch_instance _ _ t x a b s r); try eassumption; eapply scoped_derive_closed; eassumption.
Qed.

Lemma eager_slots : forall gamma sh Y a b,
  tree_slots gamma sh true (st_stem (wrapper_scoped eager_fork a)) ->
  right_slot gamma sh Y (st_asf b) ->
  tree_slots gamma sh true (st_stem a) /\ right_slot gamma sh Y b.
Proof.
  intros gamma sh Y a b HX HY. apply tree_slots_stem in HX.
  destruct sh; cbn [stem_slot right_slot tree_slots] in *; try tauto;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [Hbad | HX]; [discriminate |]. split.
  - apply view_stem. cbn [stem_slot]. exact (weak_derive_unwrap _ _ true eager_fork _ (or_introl eq_refl) HX).
  - exact (weak_derive_unwrap _ _ false eval_result _ (or_intror eq_refl) HY).
Qed.

Lemma eval_slots : forall gamma sh Y a b c,
  tree_slots gamma sh true (st_fork a (st_asf b)) ->
  right_slot gamma sh Y (wrapper_scoped eval_fork c) ->
  tree_slots gamma sh true (st_fork a b) /\ right_slot gamma sh Y c.
Proof.
  intros gamma sh Y a b c HX HY. apply tree_slots_fork in HX.
  destruct sh; cbn [fork_slots right_slot tree_slots] in *; try tauto;
    try solve [destruct HX as [Hbad | Hbad]; [discriminate | contradiction]].
  destruct HX as [Hbad | [Ha Hb]]; [discriminate |]. split.
  - apply view_fork. cbn [fork_slots]. split; [exact Ha |].
    exact (weak_derive_unwrap _ _ false eval_result _ (or_intror eq_refl) Hb).
  - exact (weak_derive_unwrap _ _ true eval_fork _ (or_introl eq_refl) HY).
Qed.

(* At a constructor type we retain branch information. At an arrow type we
   can use it to type the head reduct for each argument of the domain type. *)
Inductive fork_cast gamma X Y : scoped_type -> Prop :=
| fork_cast_data : forall a b,
    tree_slots gamma (shape_of X) true a -> right_slot gamma (shape_of X) Y b ->
    fork_cast gamma X Y (st_fork a b)
| fork_cast_callable : forall a b, head_arrow gamma X Y a b ->
    fork_cast gamma X Y (st_arrow a b)
| fork_cast_modal : forall a, fork_cast gamma X Y a -> fork_cast gamma X Y (st_asf a)
| fork_cast_quant : forall a, (forall u, scoped_closed 0 u -> fork_cast gamma X Y (scoped_open 0 u a)) ->
    fork_cast gamma X Y (st_all a).

Lemma fork_cast_mapped : forall s t, subtype s t -> forall gamma X Y f,
  (forall x, scoped_closed 0 (f x)) ->
  fork_cast gamma X Y (scoped_map f (scope_type nil s)) -> fork_cast gamma X Y (scoped_map f (scope_type nil t)).
Proof.
  intros s t H. induction H; intros gamma X Y f Hf HC;
    cbn [scope_type scoped_map] in HC |- *;
    try solve [inversion HC]; try assumption.
  - eauto.
  - inversion HC; subst. apply fork_cast_data.
    + eapply tree_slots_mapped; eassumption.
    + eapply right_slot_subtype; [|eassumption]. now apply subtype_mapped.
  - inversion HC; subst. apply fork_cast_modal. now apply IHsubtype.
  - inversion HC as [| ? ? Hcall | |]; subst. apply fork_cast_callable.
    intros Z R HZ E. eapply scoped_derive_subtype; [| exact (subtype_mapped _ _ H0 f Hf)].
    eapply Hcall; [|exact E]. eapply scoped_derive_subtype; [exact HZ | exact (subtype_mapped _ _ H f Hf)].
  - apply alpha_scope in H. now rewrite <- H.
  - inversion HC as [| | | ? Hopen]; subst. apply fork_cast_quant. intros u Hu.
    rewrite scope_map_all by assumption. apply IHsubtype; [now apply override_closed |].
    rewrite <- scope_map_all by assumption. now apply Hopen.
  - inversion HC as [| | | ? Hopen]; subst. specialize (Hopen st_leaf Logic.I). inversion Hopen.
  - inversion HC as [| | | ? Hopen]; subst. apply fork_cast_data.
    + apply tree_slots_gen. intros u Hu. specialize (Hopen u Hu). inversion Hopen; assumption.
    + apply right_slot_gen. intros u Hu. specialize (Hopen u Hu). inversion Hopen; assumption.
  - inversion HC as [| | | ? Hopen]; subst. apply fork_cast_modal, fork_cast_quant. intros u Hu.
    specialize (Hopen u Hu). inversion Hopen; assumption.
  - inversion HC as [| | | ? Hopen]; subst. apply fork_cast_callable.
    intros Z R HZ E. apply scoped_derive_gen. intros u Hu.
    specialize (Hopen u Hu). inversion Hopen as [| ? ? Hcall | |]; subst.
    eapply Hcall; [|exact E]. eapply scoped_derive_subtype; [exact HZ |].
    apply scoped_subtype_inst; [now apply (mapped_type_closed s f (x :: nil)) | exact Hu].
  - inversion HC as [| | | ? Hopen]; subst. rewrite scope_replace, scoped_open_map by assumption.
    apply Hopen. now apply (mapped_type_closed u f nil).
  - assert (E : scope_type (x :: nil) t = scope_type nil t).
    { apply (scope_type_append_unbound t nil (x :: nil)). intros y [<- | []]. now left. }
    apply fork_cast_quant. intros u Hu. rewrite E, scoped_closed_open_id.
    + exact HC.
    + now apply (mapped_type_closed t f nil).
  - inversion HC; subst. apply fork_cast_callable. now apply head_k.
  - inversion HC; subst. apply fork_cast_callable. eapply head_s; eassumption.
  - inversion HC; subst. apply fork_cast_callable. eapply head_case_leaf; eassumption.
  - inversion HC; subst. apply fork_cast_callable. eapply head_case_stem; eassumption.
  - inversion HC; subst. apply fork_cast_callable. eapply head_case_fork; eassumption.
  - destruct (map_recursion_type xs uty vty f Hf) as [ys [a [b [Hys Hrepr]]]].
    assert (E21 : scoped_map f (scope_type nil omega21_ty) = scope_type nil omega21_ty) by (apply scoped_map_no_names; reflexivity).
    assert (E22 : scoped_map f (scope_type nil omega22_ty) = scope_type nil omega22_ty) by (apply scoped_map_no_names; reflexivity).
    assert (E2 : scoped_map f (scope_type nil omega2_ty) = scope_type nil omega2_ty) by (apply scoped_map_no_names; reflexivity).
    change (fork_cast gamma X Y (st_fork (st_stem (scoped_map f (scope_type nil omega21_ty)))
      (scoped_map f (scope_type nil omega22_ty)))) in HC.
    rewrite E21, E22 in HC. rewrite E2, <- Hrepr.
    inversion HC; subst. apply fork_cast_callable. eapply (head_recursion _ _ _ ys a b); eassumption.
  - destruct (scope_tree_substitution x a b ty uty f H H0 H1 H2 H3 H4 Hf)
      as [X' [A [B [T [U [Ha [Hb [Hab [Hfa [Hfb [Hp [ES ET]]]]]]]]]]]].
    change (fork_cast gamma X Y (scoped_map f (scope_type nil (tree_match_type x a b ty)))) in HC.
    change (fork_cast gamma X Y (scoped_map f (scope_type nil (Funty uty (replace x uty ty))))).
    rewrite <- ES in HC. rewrite <- ET. inversion HC; subst. apply fork_cast_callable.
    eapply (head_tree_match _ _ _ X' A B T U); eassumption.
  - now apply fork_cast_modal.
  - inversion HC. assumption.
  - change (fork_cast gamma X Y
      (st_fork (st_stem (wrapper_scoped eager_fork (scoped_map f (scope_type nil uty))))
       (st_asf (scoped_map f (scope_type nil vty))))) in HC.
    inversion HC as [? ? HX HY | | |]; subst.
    destruct (eager_slots _ _ _ _ _ HX HY) as [HX' HY'].
    now apply fork_cast_modal, fork_cast_data.
  - change (fork_cast gamma X Y
      (st_fork (st_fork (scoped_map f (scope_type nil uty)) (st_asf (scoped_map f (scope_type nil vty))))
       (wrapper_scoped eval_fork (scoped_map f (scope_type nil wty))))) in HC.
    inversion HC as [? ? HX HY | | |]; subst.
    destruct (eval_slots _ _ _ _ _ _ HX HY) as [HX' HY'].
    now apply fork_cast_modal, fork_cast_data.
Qed.

Lemma derive_head_reduct : forall gamma X Y Z R t,
  derive gamma (Node @ X @ Y @ Z) t -> head_result X Y Z = Some R -> derive gamma R t.
Proof.
  intros gamma X Y Z R t H E. apply derive_application_inv in H as [a [HXY HZ]].
  apply derive_fork_origin in HXY as [b [c [HX [HY Hsub]]]].
  assert (HC : fork_cast gamma X Y (scoped_map st_free (scope_type nil (Fork b c)))).
  { rewrite scoped_map_id. apply fork_cast_data.
    - apply tree_slots_weaken, tree_slots_typed. now apply scoped_derive_concrete.
    - apply right_slot_plain. now apply scoped_derive_concrete. }
  apply (fork_cast_mapped _ _ Hsub _ _ _ st_free (fun _ => Logic.I)) in HC.
  rewrite scoped_map_id in HC. inversion HC as [| ? ? Hcall | |]; subst.
  eapply scoped_derive_read; [|reflexivity]. eapply Hcall; [|exact E]. now apply scoped_derive_concrete.
Qed.

Theorem reduction_preserves_typing:
  forall gamma M ty, derive gamma M ty -> forall N, t_red1 M N -> derive gamma N ty.
Proof.
  intros gamma M ty Hty N Hred.
  refine (reduction_preserves_typing_from_head_steps _ _ _ _ _ M N Hred gamma ty Hty).
  all: intros; (eapply derive_head_reduct; [eassumption | reflexivity]).
Qed.
